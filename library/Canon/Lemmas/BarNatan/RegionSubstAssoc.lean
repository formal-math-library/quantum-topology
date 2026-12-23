/-
Placing planar arc diagrams into holes in two stages: the regions.
-/
import Canon.Lemmas.BarNatan.OrientedSubstExists
import Canon.Lemmas.BarNatan.OrientedPlanarArcDiagram
import Canon.Lemmas.BarNatan.SubstAssoc

/-!
# Placing diagrams into holes in two stages: the regions

Let records `E i` be placed into the holes of a record `D`, with result `F`, and records `G i j`
into the holes of the `E i`, with results `H i`; and let `K` be a result of placing the `H i`
into the holes of `D`.  This file shows that the regions of `K` are the regions of `F` and of the
`G i j` glued along the boundaries of the holes of `F`: all the conditions of
`BarNatan.PlanarArcCode.IsGluing` but the one on the closed arcs.

## Main results

* `BarNatan.PlanarArcCode.IsGluing.apply_eq_of_seam`: a function on the regions of a record and
  of the records placed into its holes that agrees across every seam takes one value on regions
  that are glued.
* `BarNatan.PlanarArcCode.IsAssocGlue`: a map from the regions of `F` and of the `G i j` to the
  regions of `K` that is compatible with the three gluings.
* `BarNatan.PlanarArcCode.IsGluing.exists_isAssocGlue`: there is such a map.
* `BarNatan.PlanarArcCode.IsAssocGlue.isGluing`: such a map glues the regions of `F` and of the
  `G i j` to the regions of `K`, as soon as the closed arcs of `K` are those of `F`, those of the
  `G i j` and the closed curves through the seams of `F`.
* `BarNatan.PlanarArcCode.IsSubst.toArcDiagram_assoc`: the wiring diagram of `K` is the
  composition of the wiring diagrams of `F` and of the `G i j`.
-/

namespace BarNatan

open ArcDiagram

namespace ArcDiagram

/-- Renaming the holes of a wiring diagram along the identity changes nothing. -/
theorem reindex_refl {ι : Type*} {ks : ι → ℕ} {k : ℕ} (D : ArcDiagram ι ks k) :
    D.reindex (Equiv.refl ι) = D := by
  refine eq_of_pair_eq (fun x => ?_) rfl
  have h1 : ∀ y : ArcEnd ι ks k, reindexEnd (Equiv.refl ι) y = y := by
    rintro (q | ⟨i, p⟩) <;> rfl
  have h2 : reindexEndSymm (ks := ks) (Equiv.refl ι) x = x := by
    rcases x with q | ⟨i, p⟩ <;> rfl
  exact (h1 _).trans (congrArg D.pair h2)

end ArcDiagram

namespace PlanarArcCode

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ}
  {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] {ls : ∀ i, κ i → ℕ}
  {ι' : Type} [Fintype ι'] [DecidableEq ι']

/-- A function on the regions of `D` and of the records `E i` that agrees across every seam takes
one value on regions that a gluing glues: regions are glued only along the seams. -/
theorem IsGluing.apply_eq_of_seam {D : PlanarArcCode ι ks k}
    {E : ∀ i, PlanarArcCode (κ i) (ls i) (ks i)} {τ : (Σ i, κ i) ≃ ι'}
    {F : PlanarArcCode ι' (fun c => ls (τ.symm c).1 (τ.symm c).2) k}
    {J : SubstRegion D E → Fin F.regions} (g : IsGluing D E τ F J) {β : Type*}
    (f : SubstRegion D E → β)
    (hseam : ∀ i p, f (Sum.inl (D.region (Sum.inr ⟨i, p⟩))) =
      f (Sum.inr ⟨i, (E i).region (ArcDiagram.rotPerm (κ i) (ls i) (ks i) (Sum.inl p))⟩))
    (hbase : ∀ i, f (Sum.inl (D.base (some i))) = f (Sum.inr ⟨i, (E i).base none⟩))
    {u v : SubstRegion D E} (huv : J u = J v) : f u = f v := by
  classical
  have h := g.exact (fun w => decide (f w = f u))
    (fun i p => congrArg (fun r => decide (r = f u)) (hseam i p))
    (fun i => congrArg (fun r => decide (r = f u)) (hbase i)) u v huv
  have h' : decide (f u = f u) = decide (f v = f u) := h
  rw [decide_eq_true rfl] at h'
  exact (of_decide_eq_true h'.symm).symm

section Assoc

variable {μ : ∀ i, κ i → Type} [∀ i j, Fintype (μ i j)] [∀ i j, DecidableEq (μ i j)]
  {ms : ∀ i j, μ i j → ℕ}
  {D : PlanarArcCode ι ks k} {E : ∀ i, PlanarArcCode (κ i) (ls i) (ks i)}
  {G : ∀ i j, PlanarArcCode (μ i j) (ms i j) (ls i j)}
  {F : PlanarArcCode (Σ i, κ i) (fun c => ls c.1 c.2) k}
  {H : ∀ i, PlanarArcCode (Σ j, μ i j) (fun c => ms i c.1 c.2) (ks i)}
  {K : PlanarArcCode (Σ i, Σ j, μ i j) (fun c => ms c.1 c.2.1 c.2.2) k}

/-- The map `J`, from the regions of `F` and of the records `G i j` to the regions of `K`, is
compatible with a gluing `JF` of the regions of `D` and of the `E i` to those of `F`, with
gluings `JH i` of the regions of `E i` and of the `G i j` to those of `H i`, and with a gluing
`JK` of the regions of `D` and of the `H i` to those of `K`: a region of `D`, a region of `E i`
and a region of `G i j` have the same image in the regions of `K` along `JF` and `J` as along the
`JH i` and `JK`. -/
structure IsAssocGlue (JF : SubstRegion D E → Fin F.regions)
    (JH : ∀ i, SubstRegion (E i) (G i) → Fin (H i).regions)
    (JK : SubstRegion D H → Fin K.regions)
    (J : SubstRegion F (fun p : Σ i, κ i => G p.1 p.2) → Fin K.regions) : Prop where
  /-- A region of `D`, as a region of `F` and as a region of `K`. -/
  outer : ∀ a, J (Sum.inl (JF (Sum.inl a))) = JK (Sum.inl a)
  /-- A region of `E i`, as a region of `F` and as a region of `H i`. -/
  middle : ∀ i b, J (Sum.inl (JF (Sum.inr ⟨i, b⟩))) = JK (Sum.inr ⟨i, JH i (Sum.inl b)⟩)
  /-- A region of `G i j`, as a region of `H i`. -/
  inner : ∀ i j b, J (Sum.inr ⟨⟨i, j⟩, b⟩) = JK (Sum.inr ⟨i, JH i (Sum.inr ⟨j, b⟩)⟩)

variable {JF : SubstRegion D E → Fin F.regions}
  {JH : ∀ i, SubstRegion (E i) (G i) → Fin (H i).regions}
  {JK : SubstRegion D H → Fin K.regions}

/-- **The gluing map of the second stage.**  Gluings of the regions of `D` and the `E i` to those
of `F`, of `E i` and the `G i j` to those of `H i`, and of `D` and the `H i` to those of `K`,
have a compatible map from the regions of `F` and of the `G i j` to the regions of `K`: a region
of `F` comes from a region of `D` or of some `E i`, whose image in `K` does not depend on the
choice, because regions of `D` and of the `E i` are glued in `F` only along seams, across which
the images in `K` agree. -/
theorem IsGluing.exists_isAssocGlue (gF : IsGluing D E (Equiv.refl _) F JF)
    (gH : ∀ i, IsGluing (E i) (G i) (Equiv.refl _) (H i) (JH i))
    (gK : IsGluing D H (Equiv.refl _) K JK) :
    ∃ J : SubstRegion F (fun p : Σ i, κ i => G p.1 p.2) → Fin K.regions,
      IsAssocGlue JF JH JK J := by
  let φ : SubstRegion D E → Fin K.regions :=
    Sum.elim (fun a => JK (Sum.inl a)) fun y => JK (Sum.inr ⟨y.1, JH y.1 (Sum.inl y.2)⟩)
  have hφ : ∀ u v, JF u = JF v → φ u = φ v := fun u v huv =>
    gF.apply_eq_of_seam φ
      (fun i p => (gK.seam i p).trans
        (congrArg (fun r => JK (Sum.inr ⟨i, r⟩)) ((gH i).region_outer _)))
      (fun i => (gK.seam_base i).trans
        (congrArg (fun r => JK (Sum.inr ⟨i, r⟩)) (gH i).base_outer)) huv
  choose c hc using gF.surjective
  refine ⟨Sum.elim (fun r => φ (c r))
    fun y => JK (Sum.inr ⟨y.1.1, JH y.1.1 (Sum.inr ⟨y.1.2, y.2⟩)⟩), ?_, ?_, ?_⟩
  · exact fun a => hφ _ _ (hc _)
  · exact fun i b => hφ _ _ (hc _)
  · exact fun i j b => rfl

/-- **The regions of the second stage.**  A map `J` that is compatible with the three gluings
glues the regions of `F` and of the records `G i j` to the regions of `K`, the holes of `K` being
those of the `G i j`: it satisfies all the conditions of a gluing on the regions, and the
condition on the closed arcs is the hypothesis `hsides`.  The seams of `F` are seams of the
`E i`; a colouring of the regions of `F` and of the `G i j` that agrees across these seams gives
colourings of the regions of each `E i` and of the `G i j`, hence of the regions of each `H i`,
and with the regions of `D` a colouring that agrees across the seams of `D`. -/
theorem IsAssocGlue.isGluing
    {J : SubstRegion F (fun p : Σ i, κ i => G p.1 p.2) → Fin K.regions}
    (hJ : IsAssocGlue JF JH JK J) (gF : IsGluing D E (Equiv.refl _) F JF)
    (gH : ∀ i, IsGluing (E i) (G i) (Equiv.refl _) (H i) (JH i))
    (gK : IsGluing D H (Equiv.refl _) K JK)
    (hsides : ∀ e : Sym2 (Fin K.regions), (∃ l, K.sides l = e) ↔
      (∃ l, (F.sides l).map (fun a => J (Sum.inl a)) = e) ∨
      (∃ c l, ((G c.1 c.2).sides l).map (fun b => J (Sum.inr ⟨c, b⟩)) = e) ∨
      ∃ c p, OnSubstLoop F.toArcDiagram (fun c => (G c.1 c.2).toArcDiagram) c p ∧
        s(J (Sum.inl (F.region (Sum.inr ⟨c, p⟩))),
          J (Sum.inl (F.region (F.toArcDiagram.pair (Sum.inr ⟨c, p⟩))))) = e) :
    IsGluing F (fun p : Σ i, κ i => G p.1 p.2) (Equiv.sigmaAssoc fun i j => μ i j) K J := by
  -- every region of `F` and of the `G i j` has the image in `K` of a region of `D` or of `H i`
  have hlift : ∀ w : SubstRegion F (fun p : Σ i, κ i => G p.1 p.2),
      (∃ a, w = Sum.inl (JF (Sum.inl a)) ∧ J w = JK (Sum.inl a)) ∨
      (∃ i b, w = Sum.inl (JF (Sum.inr ⟨i, b⟩)) ∧
        J w = JK (Sum.inr ⟨i, JH i (Sum.inl b)⟩)) ∨
      ∃ i j b, w = Sum.inr ⟨⟨i, j⟩, b⟩ ∧ J w = JK (Sum.inr ⟨i, JH i (Sum.inr ⟨j, b⟩)⟩) := by
    rintro (r | ⟨⟨i, j⟩, b⟩)
    · obtain ⟨a | ⟨i, b⟩, rfl⟩ := gF.surjective r
      · exact Or.inl ⟨a, rfl, hJ.outer a⟩
      · exact Or.inr (Or.inl ⟨i, b, rfl, hJ.middle i b⟩)
    · exact Or.inr (Or.inr ⟨i, j, b, rfl, hJ.inner i j b⟩)
  have hseam : ∀ (c : Σ i, κ i) (p : Fin (ls c.1 c.2)),
      J (Sum.inl (F.region (Sum.inr ⟨c, p⟩))) =
        J (Sum.inr ⟨c, (G c.1 c.2).region
          (ArcDiagram.rotPerm (μ c.1 c.2) (ms c.1 c.2) (ls c.1 c.2) (Sum.inl p))⟩) := by
    rintro ⟨i, j⟩ p
    exact (congrArg (fun r => J (Sum.inl r)) (gF.region_hole ⟨i, j⟩ p)).trans
      ((hJ.middle i _).trans ((congrArg (fun r => JK (Sum.inr ⟨i, r⟩))
        ((gH i).seam j p)).trans (hJ.inner i j _).symm))
  have hbase : ∀ c : Σ i, κ i,
      J (Sum.inl (F.base (some c))) = J (Sum.inr ⟨c, (G c.1 c.2).base none⟩) := by
    rintro ⟨i, j⟩
    exact (congrArg (fun r => J (Sum.inl r)) (gF.base_hole ⟨i, j⟩)).trans
      ((hJ.middle i _).trans ((congrArg (fun r => JK (Sum.inr ⟨i, r⟩))
        ((gH i).seam_base j)).trans (hJ.inner i j _).symm))
  refine ⟨?_, hseam, hbase, ?_, ?_, ?_, ?_, ?_, hsides⟩
  · -- every region of `K` comes from a region of `F` or of some `G i j`
    intro r
    obtain ⟨a | ⟨i, h⟩, rfl⟩ := gK.surjective r
    · exact ⟨Sum.inl (JF (Sum.inl a)), hJ.outer a⟩
    · obtain ⟨b | ⟨j, b⟩, rfl⟩ := (gH i).surjective h
      · exact ⟨Sum.inl (JF (Sum.inr ⟨i, b⟩)), hJ.middle i b⟩
      · exact ⟨Sum.inr ⟨⟨i, j⟩, b⟩, hJ.inner i j b⟩
  · -- regions are glued only along the seams
    intro f hf hf' u v huv
    -- the colouring of the regions of `E i` and of the `G i j`
    let fi : ∀ i, SubstRegion (E i) (G i) → Bool := fun i =>
      Sum.elim (fun b => f (Sum.inl (JF (Sum.inr ⟨i, b⟩)))) fun y => f (Sum.inr ⟨⟨i, y.1⟩, y.2⟩)
    have hfi : ∀ i (x y : SubstRegion (E i) (G i)), JH i x = JH i y → fi i x = fi i y :=
      fun i x y hxy => (gH i).apply_eq_of_seam (fi i)
        (fun j p => (congrArg (fun r => f (Sum.inl r)) (gF.region_hole ⟨i, j⟩ p).symm).trans
          (hf ⟨i, j⟩ p))
        (fun j => (congrArg (fun r => f (Sum.inl r)) (gF.base_hole ⟨i, j⟩).symm).trans
          (hf' ⟨i, j⟩)) hxy
    choose c hc using fun i => (gH i).surjective
    -- the colouring of the regions of `D` and of the `H i`
    let f' : SubstRegion D H → Bool :=
      Sum.elim (fun a => f (Sum.inl (JF (Sum.inl a)))) fun y => fi y.1 (c y.1 y.2)
    have hf'c : ∀ i (x : SubstRegion (E i) (G i)), f' (Sum.inr ⟨i, JH i x⟩) = fi i x :=
      fun i x => hfi i _ _ (hc i _)
    have key : ∀ x y : SubstRegion D H, JK x = JK y → f' x = f' y := fun x y hxy =>
      gK.apply_eq_of_seam f'
        (fun i p => (congrArg (fun r => f (Sum.inl r)) (gF.seam i p)).trans
          ((hf'c i (Sum.inl _)).symm.trans
            (congrArg (fun r => f' (Sum.inr ⟨i, r⟩)) ((gH i).region_outer _).symm)))
        (fun i => (congrArg (fun r => f (Sum.inl r)) (gF.seam_base i)).trans
          ((hf'c i (Sum.inl _)).symm.trans
            (congrArg (fun r => f' (Sum.inr ⟨i, r⟩)) (gH i).base_outer.symm))) hxy
    -- a region of `F` or of some `G i j` has the colour of its image in `D` and the `H i`
    have hcol : ∀ w : SubstRegion F (fun p : Σ i, κ i => G p.1 p.2),
        ∃ x : SubstRegion D H, J w = JK x ∧ f w = f' x := by
      intro w
      rcases hlift w with ⟨a, rfl, h⟩ | ⟨i, b, rfl, h⟩ | ⟨i, j, b, rfl, h⟩
      · exact ⟨Sum.inl a, h, rfl⟩
      · exact ⟨Sum.inr ⟨i, JH i (Sum.inl b)⟩, h, (hf'c i (Sum.inl b)).symm⟩
      · exact ⟨Sum.inr ⟨i, JH i (Sum.inr ⟨j, b⟩)⟩, h, (hf'c i (Sum.inr ⟨j, b⟩)).symm⟩
    obtain ⟨x, hx, hx'⟩ := hcol u
    obtain ⟨y, hy, hy'⟩ := hcol v
    exact hx'.trans ((key x y (hx.symm.trans (huv.trans hy))).trans hy'.symm)
  · -- the regions at the marked points of the outer circle
    intro q
    exact (gK.region_outer q).trans ((hJ.outer _).symm.trans
      (congrArg (fun r => J (Sum.inl r)) (gF.region_outer q).symm))
  · -- the regions at the marked points of the holes
    rintro ⟨i, j, m⟩ p
    exact (gK.region_hole ⟨i, j, m⟩ p).trans
      ((congrArg (fun r => JK (Sum.inr ⟨i, r⟩)) ((gH i).region_hole ⟨j, m⟩ p)).trans
        (hJ.inner i j _).symm)
  · -- the region at the base point of the outer circle
    exact gK.base_outer.trans ((hJ.outer _).symm.trans
      (congrArg (fun r => J (Sum.inl r)) gF.base_outer.symm))
  · -- the regions at the base points of the holes
    rintro ⟨i, j, m⟩
    exact (gK.base_hole ⟨i, j, m⟩).trans
      ((congrArg (fun r => JK (Sum.inr ⟨i, r⟩)) ((gH i).base_hole ⟨j, m⟩)).trans
        (hJ.inner i j _).symm)

/-- **The wiring diagram of the second stage.**  If `F` is a result of placing the `E i` into
the holes of `D`, the `H i` are results of placing the `G i j` into the holes of the `E i`, and
`K` is a result of placing the `H i` into the holes of `D`, then the wiring diagram of `K` is
the composition of the wiring diagrams of `F` and of the `G i j`, with the holes renamed:
composition of wiring diagrams is associative. -/
theorem IsSubst.toArcDiagram_assoc (hF : D.IsSubst E (Equiv.refl _) F)
    (hH : ∀ i, (E i).IsSubst (G i) (Equiv.refl _) (H i)) (hK : D.IsSubst H (Equiv.refl _) K) :
    K.toArcDiagram = (F.toArcDiagram.subst fun p : Σ i, κ i => (G p.1 p.2).toArcDiagram).reindex
      (Equiv.sigmaAssoc fun i j => μ i j) := by
  have h1 : K.toArcDiagram = D.toArcDiagram.subst fun i => (H i).toArcDiagram :=
    hK.1.trans (ArcDiagram.reindex_refl _)
  have h2 : ∀ i, (H i).toArcDiagram =
      (E i).toArcDiagram.subst fun j => (G i j).toArcDiagram :=
    fun i => (hH i).1.trans (ArcDiagram.reindex_refl _)
  have h3 : F.toArcDiagram = D.toArcDiagram.subst fun i => (E i).toArcDiagram :=
    hF.1.trans (ArcDiagram.reindex_refl _)
  rw [h1, h3, funext h2]
  exact (ArcDiagram.subst_assoc D.toArcDiagram (fun i => (E i).toArcDiagram)
    fun i j => (G i j).toArcDiagram).symm

end Assoc

end PlanarArcCode

end BarNatan
