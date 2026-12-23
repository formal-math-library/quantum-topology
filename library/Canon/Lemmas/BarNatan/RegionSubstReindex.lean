/-
Placing planar arc diagrams into holes and renaming the holes.
-/
import Canon.Lemmas.BarNatan.OrientedSubstAssoc

/-!
# Placing diagrams into holes and renaming the holes

A record of the result of placing records of planar arc diagrams into the holes of a record
remains one when holes are renamed: the holes of the result, the holes of the records placed, or
the holes of the record into which they are placed, the result being renamed accordingly.  The
same holds for records of oriented planar arc diagrams.

## Main definitions

* `BarNatan.OrientedPlanarArcCode.reindex`: a record of an oriented planar arc diagram with its
  holes renamed.

## Main results

* `BarNatan.closed_map_iff`: an injective map of systems of curves carries closed curves to
  closed curves.
* `BarNatan.PlanarArcCode.IsSubst.reindex`, `BarNatan.OrientedPlanarArcCode.IsSubst.reindex`:
  renaming the holes of the result.
* `BarNatan.PlanarArcCode.IsSubst.reindex_right`,
  `BarNatan.OrientedPlanarArcCode.IsSubst.reindex_right`: renaming the holes of the records
  placed into the holes.
* `BarNatan.PlanarArcCode.IsSubst.reindex_left`,
  `BarNatan.OrientedPlanarArcCode.IsSubst.reindex_left`: renaming the holes into which the
  records are placed.
* `BarNatan.OrientedPlanarArcCode.IsSubst.exists_iso_reindex_of_assoc`: placing records of
  oriented diagrams into holes in two stages, with the holes of every result renamed.
-/

namespace BarNatan

open ArcDiagram

section Map

variable {Y Z : Type*} {c d : Y → Y} {a b : Z → Z} {j : Y → Z}

/-- An injective map of systems of curves carries closed curves to closed curves: the curve
through a point has no free end exactly when the curve through its image has none. -/
theorem closed_map_iff [Finite Y] [Finite Z] (hc : Function.Involutive c)
    (hd : Function.Involutive d) (ha : Function.Involutive a) (hb : Function.Involutive b)
    (hj : Function.Injective j) (hjc : ∀ y, j (c y) = a (j y)) (hjd : ∀ y, j (d y) = b (j y))
    (y : Y) :
    (∀ x, (curveSetoid hc hd).r y x → d x ≠ x) ↔
      ∀ z, (curveSetoid ha hb).r (j y) z → b z ≠ z := by
  constructor
  · intro h z hz hbz
    obtain ⟨y', rfl, hy'⟩ := exists_of_curveSetoid_map hc hd ha hb hjc hjd hz
    exact h y' hy' (hj ((hjd y').trans hbz))
  · intro h x hx hdx
    exact h (j x) (curveSetoid_map hc hd ha hb hjc hjd hx) (by rw [← hjd, hdx])

end Map

namespace PlanarArcCode

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ}
  {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] {ls : ∀ i, κ i → ℕ}

omit [DecidableEq ι] [∀ i, DecidableEq (κ i)] in
/-- A marked point of a hole lies on a closed curve made of arcs of a diagram and of diagrams
with renamed holes placed into its holes exactly when it does so before the renaming. -/
theorem onSubstLoop_reindex_right {κ' : ι → Type} [∀ i, Fintype (κ' i)]
    [∀ i, DecidableEq (κ' i)] (g : ∀ i, κ i ≃ κ' i) (D : ArcDiagram ι ks k)
    (X : ∀ i, ArcDiagram (κ i) (ls i) (ks i)) (i : ι) (p : Fin (ks i)) :
    OnSubstLoop D (fun i => (X i).reindex (g i)) i p ↔ OnSubstLoop D X i p :=
  closed_map_iff (substArc_involutive D fun i => (X i).reindex (g i)) substSeam_involutive
    (substArc_involutive D X) substSeam_involutive (substReindexEndSymm_injective g)
    (substReindexEndSymm_substArc g D X) (substReindexEndSymm_substSeam g)
    (Sum.inl (Sum.inr ⟨i, p⟩))

omit [DecidableEq ι] [∀ i, DecidableEq (κ i)] in
/-- A marked point of a hole lies on a closed curve made of arcs of a diagram with renamed holes
and of the diagrams placed into its holes exactly when it does so before the renaming. -/
theorem onSubstLoop_reindex_left {ι₂ : Type} [Fintype ι₂] [DecidableEq ι₂] (f : ι ≃ ι₂)
    (D : ArcDiagram ι ks k) (X : ∀ i, ArcDiagram (κ i) (ls i) (ks i)) (c : ι₂)
    (p : Fin (ks (f.symm c))) :
    OnSubstLoop (D.reindex f) (fun c => X (f.symm c)) c p ↔ OnSubstLoop D X (f.symm c) p :=
  closed_map_iff (substArc_involutive (D.reindex f) fun c => X (f.symm c)) substSeam_involutive
    (substArc_involutive D X) substSeam_involutive (reindexSubstEndSymm_injective f)
    (reindexSubstEndSymm_substArc f D X) (reindexSubstEndSymm_substSeam f)
    (Sum.inl (Sum.inr ⟨c, p⟩))

variable {D : PlanarArcCode ι ks k} {E : ∀ i, PlanarArcCode (κ i) (ls i) (ks i)}
  {F : PlanarArcCode (Σ i, κ i) (fun c => ls c.1 c.2) k}

/-- Renaming the holes of the result: the regions of the renamed record are glued in the same
way. -/
theorem IsGluing.reindex {ι' : Type} [Fintype ι'] [DecidableEq ι']
    {J : SubstRegion D E → Fin F.regions} (g : IsGluing D E (Equiv.refl _) F J)
    (τ : (Σ i, κ i) ≃ ι') : IsGluing D E τ (F.reindex τ) J :=
  ⟨g.surjective, g.seam, g.seam_base, g.2.2.2.1, fun q => g.region_outer q,
    fun c p => g.region_hole (τ.symm c) p, g.base_outer, fun c => g.base_hole (τ.symm c),
    g.sides⟩

/-- **Renaming the holes of the result.**  If `F` is a record of the result of placing the
records `E i` into the holes of `D`, then `F` with its holes renamed along `τ` is a record of the
result with its holes renamed along `τ`. -/
theorem IsSubst.reindex {ι' : Type} [Fintype ι'] [DecidableEq ι']
    (h : D.IsSubst E (Equiv.refl _) F) (τ : (Σ i, κ i) ≃ ι') : D.IsSubst E τ (F.reindex τ) := by
  obtain ⟨hw, J, g⟩ := h
  exact ⟨congrArg (ArcDiagram.reindex τ) (hw.trans (ArcDiagram.reindex_refl _)), J,
    g.reindex τ⟩

/-- Renaming the holes of the records placed into the holes: the regions are glued in the same
way. -/
theorem IsGluing.reindex_right {κ' : ι → Type} [∀ i, Fintype (κ' i)] [∀ i, DecidableEq (κ' i)]
    {J : SubstRegion D E → Fin F.regions} (g : IsGluing D E (Equiv.refl _) F J)
    (r : ∀ i, κ i ≃ κ' i) :
    IsGluing D (fun i => (E i).reindex (r i)) (Equiv.refl _)
      (F.reindex (Equiv.sigmaCongrRight r)) J := by
  refine ⟨g.surjective, g.seam, g.seam_base, g.2.2.2.1, fun q => g.region_outer q,
    fun c p => g.region_hole ((Equiv.sigmaCongrRight r).symm c) p, g.base_outer,
    fun c => g.base_hole ((Equiv.sigmaCongrRight r).symm c), fun e => ?_⟩
  refine (g.sides e).trans (or_congr Iff.rfl (or_congr Iff.rfl ?_))
  exact exists_congr fun i => exists_congr fun p => and_congr
    (onSubstLoop_reindex_right r D.toArcDiagram (fun i => (E i).toArcDiagram) i p).symm Iff.rfl

/-- **Renaming the holes of the records placed into the holes.**  If `F` is a record of the
result of placing the records `E i` into the holes of `D`, then `F` with its holes renamed is a
record of the result of placing the records `E i` with their holes renamed along `r i`. -/
theorem IsSubst.reindex_right {κ' : ι → Type} [∀ i, Fintype (κ' i)] [∀ i, DecidableEq (κ' i)]
    (h : D.IsSubst E (Equiv.refl _) F) (r : ∀ i, κ i ≃ κ' i) :
    IsSubst D (fun i => (E i).reindex (r i)) (Equiv.refl _)
      (F.reindex (Equiv.sigmaCongrRight r)) := by
  obtain ⟨hw, J, g⟩ := h
  exact ⟨(congrArg (ArcDiagram.reindex (Equiv.sigmaCongrRight r))
      (hw.trans (ArcDiagram.reindex_refl _))).trans
    ((ArcDiagram.subst_reindex r D.toArcDiagram fun i => (E i).toArcDiagram).symm.trans
      (ArcDiagram.reindex_refl _).symm), J, g.reindex_right r⟩

/-- A region of a record with renamed holes or of a record placed into one of its holes, as a
region before the renaming. -/
def reindexRegion {ι₂ : Type} [Fintype ι₂] [DecidableEq ι₂] (f : ι ≃ ι₂)
    (D : PlanarArcCode ι ks k) (E : ∀ i, PlanarArcCode (κ i) (ls i) (ks i)) :
    SubstRegion (D.reindex f) (fun c => E (f.symm c)) → SubstRegion D E :=
  Sum.map id fun y => ⟨f.symm y.1, y.2⟩

/-- The regions after the renaming of the holes are the regions before the renaming. -/
theorem reindexRegion_bijective {ι₂ : Type} [Fintype ι₂] [DecidableEq ι₂] (f : ι ≃ ι₂)
    (D : PlanarArcCode ι ks k) (E : ∀ i, PlanarArcCode (κ i) (ls i) (ks i)) :
    Function.Bijective (reindexRegion f D E) := by
  constructor
  · rintro (a | ⟨c, b⟩) (a' | ⟨c', b'⟩) h
    · exact congrArg Sum.inl (Sum.inl_injective h)
    · cases h
    · cases h
    · have h1 : (⟨f.symm c, b⟩ : Σ i, Fin (E i).regions) = ⟨f.symm c', b'⟩ :=
        Sum.inr_injective h
      obtain rfl : c = c' := f.symm.injective (Sigma.mk.inj h1).1
      obtain rfl : b = b' := eq_of_heq (Sigma.mk.inj h1).2
      rfl
  · rintro (a | ⟨i, b⟩)
    · exact ⟨Sum.inl a, rfl⟩
    · obtain ⟨c, rfl⟩ := f.symm.surjective i
      exact ⟨Sum.inr ⟨c, b⟩, rfl⟩

/-- Renaming the holes into which the records are placed: the regions, named as before the
renaming, are glued in the same way. -/
theorem IsGluing.reindex_left {ι₂ : Type} [Fintype ι₂] [DecidableEq ι₂]
    {J : SubstRegion D E → Fin F.regions} (g : IsGluing D E (Equiv.refl _) F J) (f : ι ≃ ι₂) :
    IsGluing (D.reindex f) (fun c => E (f.symm c)) (Equiv.refl _)
      (F.reindex (Equiv.sigmaCongrLeft' f)) fun w => J (reindexRegion f D E w) := by
  have hφ := reindexRegion_bijective f D E
  refine ⟨?_, fun c p => g.seam (f.symm c) p, fun c => g.seam_base (f.symm c), ?_,
    fun q => g.region_outer q, fun c p => g.region_hole ((Equiv.sigmaCongrLeft' f).symm c) p,
    g.base_outer, fun c => g.base_hole ((Equiv.sigmaCongrLeft' f).symm c), fun e => ?_⟩
  · intro r
    obtain ⟨u, rfl⟩ := g.surjective r
    obtain ⟨w, rfl⟩ := hφ.2 u
    exact ⟨w, rfl⟩
  · intro col hseam hbase u v huv
    have hψ := Function.leftInverse_surjInv hφ
    have key := g.apply_eq_of_seam (fun w => col (Function.surjInv hφ.2 w)) (fun i p => ?_)
      (fun i => ?_) huv
    · rwa [hψ, hψ] at key
    · obtain ⟨c, rfl⟩ := f.symm.surjective i
      exact (congrArg col (hψ (Sum.inl ((D.reindex f).region (Sum.inr ⟨c, p⟩))))).trans
        ((hseam c p).trans (congrArg col (hψ (Sum.inr ⟨c, _⟩))).symm)
    · obtain ⟨c, rfl⟩ := f.symm.surjective i
      exact (congrArg col (hψ (Sum.inl ((D.reindex f).base (some c))))).trans
        ((hbase c).trans (congrArg col (hψ (Sum.inr ⟨c, _⟩))).symm)
  · refine (g.sides e).trans (or_congr Iff.rfl (or_congr ?_ ?_))
    · constructor
      · rintro ⟨i, l, h⟩
        obtain ⟨c, rfl⟩ := f.symm.surjective i
        exact ⟨c, l, h⟩
      · rintro ⟨c, l, h⟩
        exact ⟨f.symm c, l, h⟩
    · have hpair : ∀ (c : ι₂) (p : Fin (ks (f.symm c))),
          (D.reindex f).region ((D.reindex f).toArcDiagram.pair (Sum.inr ⟨c, p⟩)) =
            D.region (D.toArcDiagram.pair (Sum.inr ⟨f.symm c, p⟩)) := fun c p =>
        congrArg D.region (reindexEndSymm_reindexEnd f _)
      constructor
      · rintro ⟨i, p, hO, h⟩
        obtain ⟨c, rfl⟩ := f.symm.surjective i
        exact ⟨c, p, (onSubstLoop_reindex_left f _ _ c p).2 hO,
          (congrArg (fun a => s(J (Sum.inl (D.region (Sum.inr ⟨f.symm c, p⟩))), J (Sum.inl a)))
            (hpair c p)).trans h⟩
      · rintro ⟨c, p, hO, h⟩
        exact ⟨f.symm c, p, (onSubstLoop_reindex_left f _ _ c p).1 hO,
          (congrArg (fun a => s(J (Sum.inl (D.region (Sum.inr ⟨f.symm c, p⟩))), J (Sum.inl a)))
            (hpair c p)).symm.trans h⟩

/-- **Renaming the holes into which the records are placed.**  If `F` is a record of the result
of placing the records `E i` into the holes of `D`, then `F` with its holes renamed is a record
of the result of placing the same records into the holes of `D` renamed along `f`. -/
theorem IsSubst.reindex_left {ι₂ : Type} [Fintype ι₂] [DecidableEq ι₂]
    (h : D.IsSubst E (Equiv.refl _) F) (f : ι ≃ ι₂) :
    IsSubst (D.reindex f) (fun c => E (f.symm c)) (Equiv.refl _)
      (F.reindex (Equiv.sigmaCongrLeft' f)) := by
  obtain ⟨hw, J, g⟩ := h
  exact ⟨(congrArg (ArcDiagram.reindex (Equiv.sigmaCongrLeft' f))
      (hw.trans (ArcDiagram.reindex_refl _))).trans
    ((ArcDiagram.reindex_subst f D.toArcDiagram fun i => (E i).toArcDiagram).symm.trans
      (ArcDiagram.reindex_refl _).symm), _, g.reindex_left f⟩

end PlanarArcCode

namespace OrientedPlanarArcCode

open PlanarArcCode (OnSubstLoop SubstRegion IsGluing reindexRegion)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ss : ι → List Bool} {s : List Bool}
  {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] {ts : ∀ i, κ i → List Bool}

/-- The same record of an oriented planar arc diagram with its holes renamed along a
bijection. -/
def reindex {ι' : Type} [Fintype ι'] [DecidableEq ι'] (e : ι ≃ ι')
    (P : OrientedPlanarArcCode ι ss s) : OrientedPlanarArcCode ι' (fun j => ss (e.symm j)) s :=
  mk (P.toPlanarArcCode.reindex e) P.left P.left_mem (P.oriented.reindex e)

variable {D : OrientedPlanarArcCode ι ss s} {E : ∀ i, OrientedPlanarArcCode (κ i) (ts i) (ss i)}
  {F : OrientedPlanarArcCode (Σ i, κ i) (fun c => ts c.1 c.2) s}

/-- **Renaming the holes of the result.**  If `F` is a record of the result of placing the
records `E i` of oriented diagrams into the holes of `D`, then `F` with its holes renamed along
`τ` is a record of the result with its holes renamed along `τ`. -/
theorem IsSubst.reindex {ι' : Type} [Fintype ι'] [DecidableEq ι']
    (h : D.IsSubst E (Equiv.refl _) F) (τ : (Σ i, κ i) ≃ ι') : D.IsSubst E τ (F.reindex τ) := by
  obtain ⟨hw, J, g, l⟩ := h
  exact ⟨congrArg (ArcDiagram.reindex τ) (hw.trans (ArcDiagram.reindex_refl _)), J,
    g.reindex τ, fun e r => l e r⟩

/-- **Renaming the holes of the records placed into the holes.**  If `F` is a record of the
result of placing the records `E i` of oriented diagrams into the holes of `D`, then `F` with
its holes renamed is a record of the result of placing the records `E i` with their holes
renamed along `r i`. -/
theorem IsSubst.reindex_right {κ' : ι → Type} [∀ i, Fintype (κ' i)] [∀ i, DecidableEq (κ' i)]
    (h : D.IsSubst E (Equiv.refl _) F) (r : ∀ i, κ i ≃ κ' i) :
    IsSubst D (fun i => (E i).reindex (r i)) (Equiv.refl _)
      (F.reindex (Equiv.sigmaCongrRight r)) := by
  obtain ⟨hw, J, g, l⟩ := h
  refine ⟨(congrArg (ArcDiagram.reindex (Equiv.sigmaCongrRight r))
      (hw.trans (ArcDiagram.reindex_refl _))).trans
    ((ArcDiagram.subst_reindex r D.toArcDiagram fun i => (E i).toArcDiagram).symm.trans
      (ArcDiagram.reindex_refl _).symm), J, g.reindex_right r, fun e r' => ?_⟩
  refine (l e r').trans (or_congr Iff.rfl (or_congr Iff.rfl ?_))
  exact exists_congr fun i => exists_congr fun p => and_congr
    (PlanarArcCode.onSubstLoop_reindex_right r D.toArcDiagram (fun i => (E i).toArcDiagram)
      i p).symm Iff.rfl

/-- **Renaming the holes into which the records are placed.**  If `F` is a record of the result
of placing the records `E i` of oriented diagrams into the holes of `D`, then `F` with its holes
renamed is a record of the result of placing the same records into the holes of `D` renamed
along `f`. -/
theorem IsSubst.reindex_left {ι₂ : Type} [Fintype ι₂] [DecidableEq ι₂]
    (h : D.IsSubst E (Equiv.refl _) F) (f : ι ≃ ι₂) :
    IsSubst (D.reindex f) (fun c => E (f.symm c)) (Equiv.refl _)
      (F.reindex (Equiv.sigmaCongrLeft' f)) := by
  obtain ⟨hw, J, g, l⟩ := h
  refine ⟨(congrArg (ArcDiagram.reindex (Equiv.sigmaCongrLeft' f))
      (hw.trans (ArcDiagram.reindex_refl _))).trans
    ((ArcDiagram.reindex_subst f D.toArcDiagram fun i => (E i).toArcDiagram).symm.trans
      (ArcDiagram.reindex_refl _).symm), _, g.reindex_left f, fun e r => ?_⟩
  refine (l e r).trans (or_congr Iff.rfl (or_congr ?_ ?_))
  · constructor
    · rintro ⟨i, l', h⟩
      obtain ⟨c, rfl⟩ := f.symm.surjective i
      exact ⟨c, l', h⟩
    · rintro ⟨c, l', h⟩
      exact ⟨f.symm c, l', h⟩
  · have hpair : ∀ (c : ι₂) (p : Fin (ss (f.symm c)).length),
        (D.toPlanarArcCode.reindex f).region
            ((D.toPlanarArcCode.reindex f).toArcDiagram.pair (Sum.inr ⟨c, p⟩)) =
          D.toPlanarArcCode.region (D.toArcDiagram.pair (Sum.inr ⟨f.symm c, p⟩)) := fun c p =>
      congrArg D.toPlanarArcCode.region (reindexEndSymm_reindexEnd f _)
    constructor
    · rintro ⟨i, p, hO, hst, h, h'⟩
      obtain ⟨c, rfl⟩ := f.symm.surjective i
      exact ⟨c, p, (PlanarArcCode.onSubstLoop_reindex_left f D.toArcDiagram
        (fun i => (E i).toArcDiagram) c p).2 hO, hst,
        (congrArg (fun a => s(J (Sum.inl (D.toPlanarArcCode.region (Sum.inr ⟨f.symm c, p⟩))),
          J (Sum.inl a))) (hpair c p)).trans h,
        (congrArg (fun a => J (Sum.inl a)) (hpair c p)).trans h'⟩
    · rintro ⟨c, p, hO, hst, h, h'⟩
      exact ⟨f.symm c, p, (PlanarArcCode.onSubstLoop_reindex_left f D.toArcDiagram
        (fun i => (E i).toArcDiagram) c p).1 hO, hst,
        (congrArg (fun a => s(J (Sum.inl (D.toPlanarArcCode.region (Sum.inr ⟨f.symm c, p⟩))),
          J (Sum.inl a))) (hpair c p)).symm.trans h,
        (congrArg (fun a => J (Sum.inl a)) (hpair c p)).symm.trans h'⟩

/-- Renaming the holes twice gives a record of the same diagram as renaming them once. -/
theorem reindex_reindex_iso {ι' ι'' : Type} [Fintype ι'] [DecidableEq ι'] [Fintype ι'']
    [DecidableEq ι''] (a : ι ≃ ι') (b : ι' ≃ ι'') (P : OrientedPlanarArcCode ι ss s) :
    Iso ((P.reindex a).reindex b) (P.reindex (a.trans b)) := by
  have h1 : ∀ y : ArcEnd ι (fun i => (ss i).length) s.length,
      reindexEnd b (reindexEnd a y) = reindexEnd (ks := fun i => (ss i).length) (a.trans b) y := by
    rintro (q | ⟨i, p⟩) <;> rfl
  have h2 : ∀ x : ArcEnd ι'' (fun j => (ss (a.symm (b.symm j))).length) s.length,
      reindexEndSymm a (reindexEndSymm b x) =
        reindexEndSymm (ks := fun i => (ss i).length) (a.trans b) x := by
    rintro (q | ⟨c, p⟩) <;> rfl
  refine ⟨Equiv.refl _, Equiv.refl _, ⟨fun x => ?_, fun x => ?_, fun c => ?_,
    fun l => (congrFun Sym2.map_id' _).symm⟩, fun _ => rfl⟩
  · exact ((h1 _).trans (congrArg (fun w => reindexEnd (a.trans b)
      (P.toArcDiagram.pair w)) (h2 x))).symm
  · exact (congrArg P.toPlanarArcCode.region (h2 x)).symm
  · rcases c with _ | c <;> rfl

section Assoc

variable {μ : ∀ i, κ i → Type} [∀ i j, Fintype (μ i j)] [∀ i j, DecidableEq (μ i j)]
  {us : ∀ i j, μ i j → List Bool}
  {ιF : Type} [Fintype ιF] [DecidableEq ιF] {ιH : ι → Type} [∀ i, Fintype (ιH i)]
  [∀ i, DecidableEq (ιH i)] {ιK : Type} [Fintype ιK] [DecidableEq ιK]
  {ιW : Type} [Fintype ιW] [DecidableEq ιW]

/-- **Placing records of oriented diagrams into holes in two stages, with the holes renamed.**
Let `F` be a result of placing the records `E i` into the holes of `D`, its holes renamed along
`τF`; let the `H i` be results of placing the records `G i j` into the holes of the `E i`, their
holes renamed along `τH i`; let `K` be a result of placing the `H i` into the holes of `D`, its
holes renamed along `τK`; and let `W` be a result of placing the `G i j` into the holes of `F`,
its holes renamed along `τW`.  Then `K` and `W` are, up to the numbering of the closed arcs and
of the regions, one record `L` whose holes are those of the `G i j`, with these holes renamed in
two ways. -/
theorem IsSubst.exists_iso_reindex_of_assoc {D : OrientedPlanarArcCode ι ss s}
    {E : ∀ i, OrientedPlanarArcCode (κ i) (ts i) (ss i)}
    {G : ∀ i j, OrientedPlanarArcCode (μ i j) (us i j) (ts i j)}
    {τF : (Σ i, κ i) ≃ ιF} {τH : ∀ i, (Σ j, μ i j) ≃ ιH i} {τK : (Σ i, ιH i) ≃ ιK}
    {τW : (Σ c : ιF, μ (τF.symm c).1 (τF.symm c).2) ≃ ιW}
    {F : OrientedPlanarArcCode ιF (fun c => ts (τF.symm c).1 (τF.symm c).2) s}
    {H : ∀ i, OrientedPlanarArcCode (ιH i)
      (fun c => us i ((τH i).symm c).1 ((τH i).symm c).2) (ss i)}
    {K : OrientedPlanarArcCode ιK (fun c => us (τK.symm c).1
      ((τH (τK.symm c).1).symm (τK.symm c).2).1 ((τH (τK.symm c).1).symm (τK.symm c).2).2) s}
    {W : OrientedPlanarArcCode ιW (fun c => us (τF.symm (τW.symm c).1).1
      (τF.symm (τW.symm c).1).2 (τW.symm c).2) s}
    (hF : D.IsSubst E τF F) (hH : ∀ i, (E i).IsSubst (G i) (τH i) (H i))
    (hK : D.IsSubst H τK K)
    (hW : F.IsSubst (fun c => G (τF.symm c).1 (τF.symm c).2) τW W) :
    ∃ L : OrientedPlanarArcCode (Σ p : Σ i, κ i, μ p.1 p.2) (fun x => us x.1.1 x.1.2 x.2) s,
      W.Iso (L.reindex ((Equiv.sigmaCongrLeft' τF).trans τW)) ∧
      K.Iso (L.reindex ((Equiv.sigmaAssoc fun i j => μ i j).trans
        ((Equiv.sigmaCongrRight τH).trans τK))) := by
  obtain ⟨F₀, hF₀⟩ := D.exists_isSubst E (Equiv.refl _)
  choose H₀ hH₀ using fun i => (E i).exists_isSubst (G i) (Equiv.refl _)
  obtain ⟨L, hL⟩ := F₀.exists_isSubst (fun p : Σ i, κ i => G p.1 p.2) (Equiv.refl _)
  obtain ⟨K₀, hK₀⟩ := D.exists_isSubst H₀ (Equiv.refl _)
  -- the two ways of placing the records in two stages, without renaming
  have hK₁ : D.IsSubst H₀ (Equiv.refl _) (L.reindex (Equiv.sigmaAssoc fun i j => μ i j)) :=
    IsSubst.of_iso_right ((IsSubst.assoc hF₀ hH₀ hK₀).iso (hL.reindex _)) hK₀
  refine ⟨L, ?_, ?_⟩
  · -- the holes of the first stage renamed
    have h1 : F.Iso (F₀.reindex τF) := hF.iso (hF₀.reindex τF)
    have h2 := (hL.reindex_left τF).reindex τW
    have h3 := IsSubst.of_iso h1 (fun c => Iso.refl _) hW
    exact (h3.iso h2).trans (reindex_reindex_iso _ _ _)
  · -- the holes of the second stage renamed
    have h1 : ∀ i, (H i).Iso ((H₀ i).reindex (τH i)) := fun i =>
      (hH i).iso ((hH₀ i).reindex (τH i))
    have h2 := (hK₁.reindex_right τH).reindex τK
    have h3 := IsSubst.of_iso (Iso.refl D) h1 hK
    exact ((h3.iso h2).trans (reindex_reindex_iso _ _ _)).trans (reindex_reindex_iso _ _ _)

end Assoc

end OrientedPlanarArcCode

end BarNatan
