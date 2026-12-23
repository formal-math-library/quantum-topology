/-
Placing planar arc diagrams into holes in two stages: the closed arcs.
-/
import Canon.Lemmas.BarNatan.RegionSubstAssoc

/-!
# Placing diagrams into holes in two stages: the closed arcs

Let diagrams `E i` be placed into the holes of a diagram `D`, and diagrams `G i j` into the holes
of the `E i`.  The closed curves that appear are the same whichever stage comes first: the new
closed curves of `D` and the `E i` together with those of the result and the `G i j` are the new
closed curves of the `E i` and the `G i j` together with those of `D` and the results.  This file
proves this with a value attached to every curve, and deduces that placing records of planar arc
diagrams into holes in two stages gives a record of the result of the second stage.

## Main results

* `BarNatan.IsSeamContraction.exists_closed_iff`: a value that is constant along the curves
  through two seams is taken on a closed curve exactly when it is taken on a closed curve through
  the first seam or on a closed curve of the contracted system.
* `BarNatan.ArcDiagram.exists_onSubstLoop_assoc`: the values taken on the closed curves of the
  two ways of placing diagrams into holes in two stages.
* `BarNatan.PlanarArcCode.assocRegion`: the region of the result at a marked point of one of the
  three levels, which changes sides across the two seams.
* `BarNatan.PlanarArcCode.IsAssocGlue.sides`: the closed arcs of the result of the second stage.
* `BarNatan.PlanarArcCode.IsSubst.assoc`: placing records into holes in two stages.
-/

namespace BarNatan

open ArcDiagram

section Contraction

variable {Z Z' : Type*} [Fintype Z] [DecidableEq Z] [Fintype Z'] {a b₁ b₂ b : Z → Z}
  {a' b' : Z' → Z'} {incl : Z' → Z}

/-- **Values on the closed curves through two seams.**  A function that is constant along the
arcs and across the seam takes a value on a closed curve of the system exactly when it takes it
on a closed curve through the first seam or on a closed curve of the contracted system. -/
theorem IsSeamContraction.exists_closed_iff (h : IsSeamContraction a b₁ b₂ b a' b' incl)
    {β : Type*} (v : Z → β) (hva : ∀ z, v (a z) = v z) (hvb : ∀ z, v (b z) = v z) (e : β) :
    (∃ z, (∀ x, (curveSetoid h.arc_involutive h.seam_involutive).r z x → b x ≠ x) ∧ v z = e) ↔
      (∃ z, (∀ x, (curveSetoid h.arc_involutive h.seamOne_involutive).r z x → b₁ x ≠ x) ∧
        v z = e) ∨
      ∃ y, (∀ x, (curveSetoid h.contracted_arc_involutive h.contracted_seam_involutive).r y x →
        b' x ≠ x) ∧ v (incl y) = e := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    by_cases hex : ∃ y, (curveSetoid h.arc_involutive h.seam_involutive).r z (incl y)
    · obtain ⟨y, hy⟩ := hex
      refine Or.inr ⟨y, fun x hx hbx => ?_,
        (apply_eq_of_curveSetoid _ _ v hva hvb hy).symm⟩
      exact hz (incl x) ((curveSetoid _ _).trans hy (h.curveSetoid_incl hx)) (h.seam_incl hbx)
    · refine Or.inl ⟨z, fun x hx hbx => ?_, rfl⟩
      obtain ⟨y, rfl⟩ := (h.seamOne_eq_iff x).1 hbx
      exact hex ⟨y, h.curveSetoid_of_seamOne hx⟩
  · rintro (⟨z, hz, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact ⟨z, h.seam_ne_of_closed hz, rfl⟩
    · exact ⟨incl y, h.seam_ne_of_contracted_closed hy, rfl⟩

end Contraction

namespace ArcDiagram

section AssocLoops

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ}
  {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] {ls : ∀ i, κ i → ℕ}
  {μ : ∀ i, κ i → Type} [∀ i j, Fintype (μ i j)] [∀ i j, DecidableEq (μ i j)]
  {ms : ∀ i j, μ i j → ℕ}
  (D : ArcDiagram ι ks k) (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i))
  (G : ∀ i j, ArcDiagram (μ i j) (ms i j) (ls i j))

open PlanarArcCode (OnSubstLoop)

omit [DecidableEq ι] [∀ i, DecidableEq (κ i)] [∀ i j, DecidableEq (μ i j)] in
set_option synthInstance.maxSize 1024 in
/-- A value that is constant along the arcs of the three levels and across the outer seam is
taken on a closed curve through the outer seam exactly when it is taken at a marked point of a
hole of `D` that lies on a closed curve of `D` and the `E i`. -/
theorem exists_closed_assocOuterSeam_iff {β : Type*} (v : AssocEnd ι ks k κ ls μ ms → β)
    (hva : ∀ z, v (assocArc D E G z) = v z) (hvo : ∀ z, v (assocOuterSeam z) = v z) (e : β) :
    (∃ z, (∀ x, (curveSetoid (assocArc_involutive D E G) assocOuterSeam_involutive).r z x →
        assocOuterSeam x ≠ x) ∧ v z = e) ↔
      ∃ i p, OnSubstLoop D E i p ∧ v (Sum.inl (Sum.inl (Sum.inr ⟨i, p⟩))) = e := by
  have hmap : ∀ {w w' : SubstEnd ι ks k κ ls},
      (curveSetoid (substArc_involutive D E) substSeam_involutive).r w w' →
      (curveSetoid (assocArc_involutive D E G) (assocOuterSeam_involutive (ms := ms))).r
        (Sum.inl w) (Sum.inl w') := fun h =>
    curveSetoid_map (substArc_involutive D E) substSeam_involutive (assocArc_involutive D E G)
      assocOuterSeam_involutive (j := Sum.inl) (fun _ => rfl) (fun _ => rfl) h
  constructor
  · rintro ⟨z, hz, rfl⟩
    rcases z with w | u
    · have hw : substSeam w ≠ w := fun h =>
        hz (Sum.inl w) ((curveSetoid _ _).refl _) (congrArg Sum.inl h)
      obtain ⟨i, p, hr⟩ := exists_curveSetoid_hole D E hw
      refine ⟨i, p, fun x hx h => ?_, apply_eq_of_curveSetoid _ _ v hva hvo (hmap hr)⟩
      exact hz (Sum.inl x) ((curveSetoid _ _).trans ((curveSetoid _ _).symm (hmap hr)) (hmap hx))
        (congrArg Sum.inl h)
    · exact absurd rfl (hz (Sum.inr u) ((curveSetoid _ _).refl _))
  · rintro ⟨i, p, hO, rfl⟩
    refine ⟨Sum.inl (Sum.inl (Sum.inr ⟨i, p⟩)), fun x hx => ?_, rfl⟩
    obtain ⟨y', rfl, hy'⟩ := exists_of_curveSetoid_map (substArc_involutive D E)
      substSeam_involutive (assocArc_involutive D E G) assocOuterSeam_involutive (j := Sum.inl)
      (fun _ => rfl) (fun _ => rfl) hx
    exact fun h => hO y' hy' (Sum.inl_injective h)

omit [DecidableEq ι] [∀ i, DecidableEq (κ i)] [∀ i j, DecidableEq (μ i j)] in
set_option synthInstance.maxSize 1024 in
/-- A value that is constant along the arcs of the three levels and across the inner seam is
taken on a closed curve through the inner seam exactly when it is taken at a marked point of a
hole of some `E i` that lies on a closed curve of `E i` and the `G i j`. -/
theorem exists_closed_assocInnerSeam_iff {β : Type*} (v : AssocEnd ι ks k κ ls μ ms → β)
    (hva : ∀ z, v (assocArc D E G z) = v z) (hvi : ∀ z, v (assocInnerSeam z) = v z) (e : β) :
    (∃ z, (∀ x, (curveSetoid (assocArc_involutive D E G) assocInnerSeam_involutive).r z x →
        assocInnerSeam x ≠ x) ∧ v z = e) ↔
      ∃ i j p, OnSubstLoop (E i) (G i) j p ∧
        v (Sum.inl (Sum.inr ⟨i, Sum.inr ⟨j, p⟩⟩)) = e := by
  have hmap : ∀ {i : ι} {w w' : SubstEnd (κ i) (ls i) (ks i) (μ i) (ms i)},
      (curveSetoid (substArc_involutive (E i) (G i)) substSeam_involutive).r w w' →
      (curveSetoid (assocArc_involutive D E G) (assocInnerSeam_involutive (ks := ks) (k := k))).r
        (assocPiece i w) (assocPiece i w') := fun {i} _ _ h =>
    curveSetoid_map (substArc_involutive (E i) (G i)) substSeam_involutive
      (assocArc_involutive D E G) assocInnerSeam_involutive (j := assocPiece i)
      (assocPiece_substArc D E G i) (assocPiece_substSeam i) h
  have hinj : ∀ (i : ι) {y y' : SubstEnd (κ i) (ls i) (ks i) (μ i) (ms i)},
      (assocPiece i y : AssocEnd ι ks k κ ls μ ms) = assocPiece i y' → y = y' := fun i y y' h =>
    eq_of_heq (Sigma.mk.inj (assocPiece_injective (ks := ks) (k := k) (a₁ := ⟨i, y⟩)
      (a₂ := ⟨i, y'⟩) h)).2
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hex : ∃ i y, (assocPiece i y : AssocEnd ι ks k κ ls μ ms) = z := by
      rcases z with (x | ⟨i, u⟩) | ⟨⟨i, j⟩, w⟩
      · exact absurd rfl (hz _ ((curveSetoid _ _).refl _))
      · exact ⟨i, Sum.inl u, rfl⟩
      · exact ⟨i, Sum.inr ⟨j, w⟩, rfl⟩
    obtain ⟨i, y, rfl⟩ := hex
    have hy : substSeam y ≠ y := fun h =>
      hz (assocPiece i y) ((curveSetoid _ _).refl _) (by rw [← assocPiece_substSeam, h])
    obtain ⟨j, p, hr⟩ := exists_curveSetoid_hole (E i) (G i) hy
    refine ⟨i, j, p, fun x hx h => ?_, apply_eq_of_curveSetoid _ _ v hva hvi (hmap hr)⟩
    exact hz (assocPiece i x)
      ((curveSetoid _ _).trans ((curveSetoid _ _).symm (hmap hr)) (hmap hx))
      (by rw [← assocPiece_substSeam, h])
  · rintro ⟨i, j, p, hO, rfl⟩
    refine ⟨assocPiece i (Sum.inl (Sum.inr ⟨j, p⟩)), fun x hx => ?_, rfl⟩
    obtain ⟨y', rfl, hy'⟩ := exists_of_curveSetoid_map (substArc_involutive (E i) (G i))
      substSeam_involutive (assocArc_involutive D E G) assocInnerSeam_involutive
      (j := assocPiece i) (assocPiece_substArc D E G i) (assocPiece_substSeam i) hx
    exact fun h => hO y' hy' (hinj i (by rw [assocPiece_substSeam, h]))

set_option synthInstance.maxSize 1024 in
/-- A value that is constant along the curves through the two seams is taken on a closed curve
of `D.subst E` and the `G i j` exactly when it is taken at a marked point of a hole of
`D.subst E` that lies on such a closed curve. -/
theorem exists_closed_substOuter_iff {β : Type*} (v : AssocEnd ι ks k κ ls μ ms → β)
    (hva : ∀ z, v (assocArc D E G z) = v z) (hvs : ∀ z, v (assocSeam z) = v z) (e : β) :
    (∃ y : SubstEnd (Σ i, κ i) (fun x => ls x.1 x.2) k (fun p => μ p.1 p.2)
        (fun p => ms p.1 p.2),
        (∀ x, (curveSetoid (substArc_involutive (D.subst E) fun p => G p.1 p.2)
          substSeam_involutive).r y x → substSeam x ≠ x) ∧ v (assocOuterIncl y) = e) ↔
      ∃ (c : Σ i, κ i) (p : Fin (ls c.1 c.2)),
        OnSubstLoop (D.subst E) (fun c => G c.1 c.2) c p ∧
          v (Sum.inl (Sum.inr ⟨c.1, Sum.inr ⟨c.2, p⟩⟩)) = e := by
  have hO := isSeamContraction_assocOuterIncl D E G
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨c, p, hr⟩ := exists_curveSetoid_hole (D.subst E) (fun c => G c.1 c.2)
      (hy y ((curveSetoid _ _).refl _))
    exact ⟨c, p, fun x hx => hy x ((curveSetoid _ _).trans ((curveSetoid _ _).symm hr) hx),
      apply_eq_of_curveSetoid hO.arc_involutive hO.seam_involutive v hva hvs
        (hO.curveSetoid_incl hr)⟩
  · rintro ⟨c, p, hc, rfl⟩
    exact ⟨Sum.inl (Sum.inr ⟨c, p⟩), hc, rfl⟩

set_option synthInstance.maxSize 1024 in
/-- A value that is constant along the curves through the two seams is taken on a closed curve
of `D` and the diagrams `(E i).subst (G i)` exactly when it is taken at a marked point of a hole
of `D` that lies on such a closed curve. -/
theorem exists_closed_substInner_iff {β : Type*} (v : AssocEnd ι ks k κ ls μ ms → β)
    (hva : ∀ z, v (assocArc D E G z) = v z) (hvs : ∀ z, v (assocSeam z) = v z) (e : β) :
    (∃ y : SubstEnd ι ks k (fun i => Σ j, μ i j) (fun i x => ms i x.1 x.2),
        (∀ x, (curveSetoid (substArc_involutive D fun i => (E i).subst (G i))
          substSeam_involutive).r y x → substSeam x ≠ x) ∧ v (assocInnerIncl y) = e) ↔
      ∃ i p, OnSubstLoop D (fun i => (E i).subst (G i)) i p ∧
        v (Sum.inl (Sum.inl (Sum.inr ⟨i, p⟩))) = e := by
  have hI := isSeamContraction_assocInnerIncl D E G
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨i, p, hr⟩ := exists_curveSetoid_hole D (fun i => (E i).subst (G i))
      (hy y ((curveSetoid _ _).refl _))
    exact ⟨i, p, fun x hx => hy x ((curveSetoid _ _).trans ((curveSetoid _ _).symm hr) hx),
      apply_eq_of_curveSetoid hI.arc_involutive hI.seam_involutive v hva hvs
        (hI.curveSetoid_incl hr)⟩
  · rintro ⟨i, p, hc, rfl⟩
    exact ⟨Sum.inl (Sum.inr ⟨i, p⟩), hc, rfl⟩

set_option synthInstance.maxSize 1024 in
/-- **The closed curves of the two stages.**  Let a value be attached to every marked point of
`D`, of the `E i` and of the `G i j`, constant along the arcs and across the two seams.  The
values at the new closed curves of `D` and the `E i` and at those of `D.subst E` and the `G i j`
are the values at the new closed curves of the `E i` and the `G i j` and at those of `D` and the
diagrams `(E i).subst (G i)`: both are the values at the closed curves through the two seams. -/
theorem exists_onSubstLoop_assoc {β : Type*} (v : AssocEnd ι ks k κ ls μ ms → β)
    (hva : ∀ z, v (assocArc D E G z) = v z) (hvo : ∀ z, v (assocOuterSeam z) = v z)
    (hvi : ∀ z, v (assocInnerSeam z) = v z) (e : β) :
    ((∃ i p, OnSubstLoop D E i p ∧ v (Sum.inl (Sum.inl (Sum.inr ⟨i, p⟩))) = e) ∨
      ∃ (c : Σ i, κ i) (p : Fin (ls c.1 c.2)),
        OnSubstLoop (D.subst E) (fun c => G c.1 c.2) c p ∧
          v (Sum.inl (Sum.inr ⟨c.1, Sum.inr ⟨c.2, p⟩⟩)) = e) ↔
    ((∃ i j p, OnSubstLoop (E i) (G i) j p ∧
        v (Sum.inl (Sum.inr ⟨i, Sum.inr ⟨j, p⟩⟩)) = e) ∨
      ∃ i p, OnSubstLoop D (fun i => (E i).subst (G i)) i p ∧
        v (Sum.inl (Sum.inl (Sum.inr ⟨i, p⟩))) = e) := by
  have hvs : ∀ z, v (assocSeam z) = v z := fun z => (hvo _).trans (hvi z)
  rw [← exists_closed_assocOuterSeam_iff D E G v hva hvo e,
    ← exists_closed_substOuter_iff D E G v hva hvs e,
    ← exists_closed_assocInnerSeam_iff D E G v hva hvi e,
    ← exists_closed_substInner_iff D E G v hva hvs e]
  exact ((isSeamContraction_assocOuterIncl D E G).exists_closed_iff v hva hvs e).symm.trans
    ((isSeamContraction_assocInnerIncl D E G).exists_closed_iff v hva hvs e)

end AssocLoops

end ArcDiagram

namespace PlanarArcCode

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ}
  {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] {ls : ∀ i, κ i → ℕ}

/-- A function on the regions of `D` and of the records `E i` that agrees across every seam
takes the same value at the region named by the point across a seam point and at the region on
the other side of the arc. -/
theorem apply_endRegion_substSeam (D : PlanarArcCode ι ks k)
    (E : ∀ i, PlanarArcCode (κ i) (ls i) (ks i)) {β : Type*} (f : SubstRegion D E → β)
    (hseam : ∀ i p, f (Sum.inl (D.region (Sum.inr ⟨i, p⟩))) =
      f (Sum.inr ⟨i, (E i).region (ArcDiagram.rotPerm (κ i) (ls i) (ks i) (Sum.inl p))⟩))
    (hbase : ∀ i, f (Sum.inl (D.base (some i))) = f (Sum.inr ⟨i, (E i).base none⟩))
    {w : SubstEnd ι ks k κ ls} (hw : substSeam w ≠ w) :
    f (endRegion D E (substSeam w)) =
      f (endRegion D E (substArc D.toArcDiagram (fun i => (E i).toArcDiagram) w)) := by
  obtain ⟨g, hg⟩ := exists_apply_glue_eq D E f hseam hbase
  rw [← hg, ← hg]
  exact congrArg g (nearRegion_substSeam D E hw)

/-- The closed arcs of a result of placing records into holes, each known by the images under
a map `f` of the two regions that it separates: those of the closed arcs of `D`, those of the
closed arcs of the `E i`, and those of the closed curves through the seams. -/
theorem IsGluing.exists_map_sides_eq_iff {ι' : Type} [Fintype ι'] [DecidableEq ι']
    {D : PlanarArcCode ι ks k} {E : ∀ i, PlanarArcCode (κ i) (ls i) (ks i)}
    {τ : (Σ i, κ i) ≃ ι'} {F : PlanarArcCode ι' (fun c => ls (τ.symm c).1 (τ.symm c).2) k}
    {J : SubstRegion D E → Fin F.regions} (g : IsGluing D E τ F J) {β : Type*}
    (f : Fin F.regions → β) (e : Sym2 β) :
    (∃ l, (F.sides l).map f = e) ↔
      (∃ l, (D.sides l).map (fun a => f (J (Sum.inl a))) = e) ∨
      (∃ i l, ((E i).sides l).map (fun b => f (J (Sum.inr ⟨i, b⟩))) = e) ∨
      ∃ i p, OnSubstLoop D.toArcDiagram (fun i => (E i).toArcDiagram) i p ∧
        s(f (J (Sum.inl (D.region (Sum.inr ⟨i, p⟩)))),
          f (J (Sum.inl (D.region (D.toArcDiagram.pair (Sum.inr ⟨i, p⟩)))))) = e := by
  constructor
  · rintro ⟨l, rfl⟩
    rcases (g.sides _).1 ⟨l, rfl⟩ with ⟨l', h⟩ | ⟨i, l', h⟩ | ⟨i, p, hO, h⟩
    · exact Or.inl ⟨l', by rw [← h, Sym2.map_map]; rfl⟩
    · exact Or.inr (Or.inl ⟨i, l', by rw [← h, Sym2.map_map]; rfl⟩)
    · exact Or.inr (Or.inr ⟨i, p, hO, by rw [← h, Sym2.map_mk]⟩)
  · rintro (⟨l', rfl⟩ | ⟨i, l', rfl⟩ | ⟨i, p, hO, rfl⟩)
    · obtain ⟨l, hl⟩ := (g.sides _).2 (Or.inl ⟨l', rfl⟩)
      exact ⟨l, by rw [hl, Sym2.map_map]; rfl⟩
    · obtain ⟨l, hl⟩ := (g.sides _).2 (Or.inr (Or.inl ⟨i, l', rfl⟩))
      exact ⟨l, by rw [hl, Sym2.map_map]; rfl⟩
    · obtain ⟨l, hl⟩ := (g.sides _).2 (Or.inr (Or.inr ⟨i, p, hO, rfl⟩))
      exact ⟨l, by rw [hl, Sym2.map_mk]⟩

section Assoc

variable {μ : ∀ i, κ i → Type} [∀ i j, Fintype (μ i j)] [∀ i j, DecidableEq (μ i j)]
  {ms : ∀ i j, μ i j → ℕ}
  {D : PlanarArcCode ι ks k} {E : ∀ i, PlanarArcCode (κ i) (ls i) (ks i)}
  {G : ∀ i j, PlanarArcCode (μ i j) (ms i j) (ls i j)}
  {F : PlanarArcCode (Σ i, κ i) (fun c => ls c.1 c.2) k}
  {H : ∀ i, PlanarArcCode (Σ j, μ i j) (fun c => ms i c.1 c.2) (ks i)}
  {K : PlanarArcCode (Σ i, Σ j, μ i j) (fun c => ms c.1 c.2.1 c.2.2) k}

/-- The region of `K` at a marked point of `D`, of a record `E i` or of a record `G i j`, along
gluings `JH i` of the regions of `E i` and of the `G i j` to those of `H i` and a gluing `JK` of
the regions of `D` and of the `H i` to those of `K`. -/
def assocRegion (JH : ∀ i, SubstRegion (E i) (G i) → Fin (H i).regions)
    (JK : SubstRegion D H → Fin K.regions) : AssocEnd ι ks k κ ls μ ms → Fin K.regions :=
  Sum.elim
    (Sum.elim (fun x => JK (Sum.inl (D.region x)))
      fun y => JK (Sum.inr ⟨y.1, JH y.1 (Sum.inl ((E y.1).region y.2))⟩))
    fun w => JK (Sum.inr ⟨w.1.1, JH w.1.1 (Sum.inr ⟨w.1.2, (G w.1.1 w.1.2).region w.2⟩)⟩)

variable {JF : SubstRegion D E → Fin F.regions}
  {JH : ∀ i, SubstRegion (E i) (G i) → Fin (H i).regions}
  {JK : SubstRegion D H → Fin K.regions}

/-- Crossing the outer seam exchanges the two sides: the region of `K` named by the point across
a point of the outer seam is the region at the other end of the arc. -/
theorem assocRegion_assocOuterSeam
    (gH : ∀ i, IsGluing (E i) (G i) (Equiv.refl _) (H i) (JH i))
    (gK : IsGluing D H (Equiv.refl _) K JK) {z : AssocEnd ι ks k κ ls μ ms}
    (hz : assocOuterSeam z ≠ z) :
    assocRegion JH JK (assocOuterSeam z) = assocRegion JH JK (assocArc D.toArcDiagram
      (fun i => (E i).toArcDiagram) (fun i j => (G i j).toArcDiagram) z) := by
  rcases z with w | u
  · have hw : substSeam w ≠ w := fun h => hz (congrArg Sum.inl h)
    have key : ∀ w' : SubstEnd ι ks k κ ls, assocRegion JH JK (Sum.inl w') =
        Sum.elim (fun a => JK (Sum.inl a)) (fun y => JK (Sum.inr ⟨y.1, JH y.1 (Sum.inl y.2)⟩))
          (endRegion D E w') := by
      rintro (x | ⟨i, y⟩) <;> rfl
    show assocRegion JH JK (Sum.inl (substSeam w)) = assocRegion JH JK (Sum.inl
      (substArc D.toArcDiagram (fun i => (E i).toArcDiagram) w))
    rw [key, key]
    exact apply_endRegion_substSeam D E _
      (fun i p => (gK.seam i p).trans
        (congrArg (fun r => JK (Sum.inr ⟨i, r⟩)) ((gH i).region_outer _)))
      (fun i => (gK.seam_base i).trans
        (congrArg (fun r => JK (Sum.inr ⟨i, r⟩)) (gH i).base_outer)) hw
  · exact absurd rfl hz

/-- Crossing the outer seam exchanges the two sides: the region of `K` at the other end of the
arc at the point across a point of the outer seam is the region named by the point. -/
theorem assocRegion_assocArc_assocOuterSeam
    (gH : ∀ i, IsGluing (E i) (G i) (Equiv.refl _) (H i) (JH i))
    (gK : IsGluing D H (Equiv.refl _) K JK) {z : AssocEnd ι ks k κ ls μ ms}
    (hz : assocOuterSeam z ≠ z) :
    assocRegion JH JK (assocArc D.toArcDiagram (fun i => (E i).toArcDiagram)
      (fun i j => (G i j).toArcDiagram) (assocOuterSeam z)) = assocRegion JH JK z := by
  have hz' : assocOuterSeam (assocOuterSeam z) ≠ assocOuterSeam z := fun h =>
    hz (by rw [assocOuterSeam_involutive z] at h; exact h.symm)
  have h := assocRegion_assocOuterSeam gH gK hz'
  rw [assocOuterSeam_involutive z] at h
  exact h.symm

/-- Crossing the inner seam exchanges the two sides: the region of `K` named by the point across
a point of the inner seam is the region at the other end of the arc. -/
theorem assocRegion_assocInnerSeam
    (gH : ∀ i, IsGluing (E i) (G i) (Equiv.refl _) (H i) (JH i))
    {z : AssocEnd ι ks k κ ls μ ms} (hz : assocInnerSeam z ≠ z) :
    assocRegion JH JK (assocInnerSeam z) = assocRegion JH JK (assocArc D.toArcDiagram
      (fun i => (E i).toArcDiagram) (fun i j => (G i j).toArcDiagram) z) := by
  have key : ∀ (i : ι) (y : SubstEnd (κ i) (ls i) (ks i) (μ i) (ms i)),
      assocRegion JH JK (assocPiece i y) =
        JK (Sum.inr ⟨i, JH i (endRegion (E i) (G i) y)⟩) := by
    rintro i (x | ⟨j, w⟩) <;> rfl
  have main : ∀ (i : ι) (y : SubstEnd (κ i) (ls i) (ks i) (μ i) (ms i)),
      assocInnerSeam (assocPiece (ks := ks) (k := k) i y) ≠ assocPiece i y →
      assocRegion JH JK (assocInnerSeam (assocPiece i y)) = assocRegion JH JK
        (assocArc D.toArcDiagram (fun i => (E i).toArcDiagram) (fun i j => (G i j).toArcDiagram)
          (assocPiece i y)) := by
    intro i y hy
    have hy' : substSeam y ≠ y := fun h => hy (by rw [← assocPiece_substSeam, h])
    rw [← assocPiece_substSeam, ← assocPiece_substArc, key, key]
    exact apply_endRegion_substSeam (E i) (G i) (fun u => JK (Sum.inr ⟨i, JH i u⟩))
      (fun j p => congrArg (fun r => JK (Sum.inr ⟨i, r⟩)) ((gH i).seam j p))
      (fun j => congrArg (fun r => JK (Sum.inr ⟨i, r⟩)) ((gH i).seam_base j)) hy'
  rcases z with (x | ⟨i, u⟩) | ⟨⟨i, j⟩, w⟩
  · exact absurd rfl hz
  · exact main i (Sum.inl u) hz
  · exact main i (Sum.inr ⟨j, w⟩) hz

/-- Crossing the inner seam exchanges the two sides: the region of `K` at the other end of the
arc at the point across a point of the inner seam is the region named by the point. -/
theorem assocRegion_assocArc_assocInnerSeam
    (gH : ∀ i, IsGluing (E i) (G i) (Equiv.refl _) (H i) (JH i))
    {z : AssocEnd ι ks k κ ls μ ms} (hz : assocInnerSeam z ≠ z) :
    assocRegion JH JK (assocArc D.toArcDiagram (fun i => (E i).toArcDiagram)
      (fun i j => (G i j).toArcDiagram) (assocInnerSeam z)) = assocRegion JH JK z := by
  have hz' : assocInnerSeam (assocInnerSeam z) ≠ assocInnerSeam z := fun h =>
    hz (by rw [assocInnerSeam_involutive z] at h; exact h.symm)
  have h := assocRegion_assocInnerSeam (JK := JK) gH hz'
  rw [assocInnerSeam_involutive z] at h
  exact h.symm

/-- The two regions of `K` on the two sides of the arc at a marked point of `D`, of a record
`E i` or of a record `G i j`. -/
def assocSides (JH : ∀ i, SubstRegion (E i) (G i) → Fin (H i).regions)
    (JK : SubstRegion D H → Fin K.regions) (z : AssocEnd ι ks k κ ls μ ms) :
    Sym2 (Fin K.regions) :=
  s(assocRegion JH JK z, assocRegion JH JK (assocArc D.toArcDiagram
    (fun i => (E i).toArcDiagram) (fun i j => (G i j).toArcDiagram) z))

/-- The two ends of an arc have the same two sides. -/
theorem assocSides_assocArc (z : AssocEnd ι ks k κ ls μ ms) :
    assocSides JH JK (assocArc D.toArcDiagram (fun i => (E i).toArcDiagram)
      (fun i j => (G i j).toArcDiagram) z) = assocSides JH JK z := by
  rw [assocSides, assocArc_involutive, assocSides, Sym2.eq_swap]

/-- The arcs on the two sides of a point of the outer seam have the same two sides. -/
theorem assocSides_assocOuterSeam
    (gH : ∀ i, IsGluing (E i) (G i) (Equiv.refl _) (H i) (JH i))
    (gK : IsGluing D H (Equiv.refl _) K JK) (z : AssocEnd ι ks k κ ls μ ms) :
    assocSides JH JK (assocOuterSeam z) = assocSides JH JK z := by
  by_cases hz : assocOuterSeam z = z
  · rw [hz]
  · rw [assocSides, assocRegion_assocOuterSeam gH gK hz,
      assocRegion_assocArc_assocOuterSeam gH gK hz, assocSides, Sym2.eq_swap]

/-- The arcs on the two sides of a point of the inner seam have the same two sides. -/
theorem assocSides_assocInnerSeam
    (gH : ∀ i, IsGluing (E i) (G i) (Equiv.refl _) (H i) (JH i))
    (z : AssocEnd ι ks k κ ls μ ms) :
    assocSides JH JK (assocInnerSeam z) = assocSides JH JK z := by
  by_cases hz : assocInnerSeam z = z
  · rw [hz]
  · rw [assocSides, assocRegion_assocInnerSeam gH hz,
      assocRegion_assocArc_assocInnerSeam gH hz, assocSides, Sym2.eq_swap]

variable {J : SubstRegion F (fun p : Σ i, κ i => G p.1 p.2) → Fin K.regions}

/-- The region of `K` that comes from the region of `F` at a marked point is the region of `K`
at this marked point of `D` or of a record `E i`. -/
theorem IsAssocGlue.apply_region (hJ : IsAssocGlue JF JH JK J)
    (gF : IsGluing D E (Equiv.refl _) F JF)
    (x : ArcEnd (Σ i, κ i) (fun c => ls c.1 c.2) k) :
    J (Sum.inl (F.region x)) = assocRegion JH JK (Sum.inl (substIncl x)) := by
  rcases x with q | ⟨⟨i, j⟩, p⟩
  · exact (congrArg (fun r => J (Sum.inl r)) (gF.region_outer q)).trans (hJ.outer _)
  · exact (congrArg (fun r => J (Sum.inl r)) (gF.region_hole ⟨i, j⟩ p)).trans (hJ.middle i _)

/-- The region of `K` that comes from the region of `F` at the other end of the arc of the
composition at a marked point is the region of `K` at the other end of the arc of `D` or of
`E i` at this marked point. -/
theorem IsAssocGlue.apply_region_pair (hJ : IsAssocGlue JF JH JK J)
    (gF : IsGluing D E (Equiv.refl _) F JF)
    (gH : ∀ i, IsGluing (E i) (G i) (Equiv.refl _) (H i) (JH i))
    (gK : IsGluing D H (Equiv.refl _) K JK)
    (x : ArcEnd (Σ i, κ i) (fun c => ls c.1 c.2) k) :
    J (Sum.inl (F.region ((D.toArcDiagram.subst fun i => (E i).toArcDiagram).pair x))) =
      assocRegion JH JK (assocArc D.toArcDiagram (fun i => (E i).toArcDiagram)
        (fun i j => (G i j).toArcDiagram) (Sum.inl (substIncl x))) := by
  rw [hJ.apply_region gF, substIncl_subst_pair]
  exact apply_through_eq (fun w => assocRegion JH JK (Sum.inl w))
    (fun w hw => assocRegion_assocArc_assocOuterSeam gH gK (z := Sum.inl w)
      (fun h => hw (Sum.inl_injective h))) (substIncl x)

set_option synthInstance.maxSize 1024 in
/-- **The closed arcs of the second stage.**  Let `F` be a result of placing the `E i` into the
holes of `D`, let the `H i` be results of placing the `G i j` into the holes of the `E i`, and
let `K` be a result of placing the `H i` into the holes of `D`.  Along a map `J` that is
compatible with the three gluings, the closed arcs of `K`, each known by the two regions that it
separates, are the closed arcs of `F`, the closed arcs of the `G i j`, and the closed curves made
of arcs of `F` and of the `G i j` joined along the seams. -/
theorem IsAssocGlue.sides (hJ : IsAssocGlue JF JH JK J)
    (hF : F.toArcDiagram = D.toArcDiagram.subst fun i => (E i).toArcDiagram)
    (hH : ∀ i, (H i).toArcDiagram = (E i).toArcDiagram.subst fun j => (G i j).toArcDiagram)
    (gF : IsGluing D E (Equiv.refl _) F JF)
    (gH : ∀ i, IsGluing (E i) (G i) (Equiv.refl _) (H i) (JH i))
    (gK : IsGluing D H (Equiv.refl _) K JK) (e : Sym2 (Fin K.regions)) :
    (∃ l, K.sides l = e) ↔
      (∃ l, (F.sides l).map (fun a => J (Sum.inl a)) = e) ∨
      (∃ c l, ((G c.1 c.2).sides l).map (fun b => J (Sum.inr ⟨c, b⟩)) = e) ∨
      ∃ c p, OnSubstLoop F.toArcDiagram (fun c => (G c.1 c.2).toArcDiagram) c p ∧
        s(J (Sum.inl (F.region (Sum.inr ⟨c, p⟩))),
          J (Sum.inl (F.region (F.toArcDiagram.pair (Sum.inr ⟨c, p⟩))))) = e := by
  -- the closed curves of the two stages
  have hW := ArcDiagram.exists_onSubstLoop_assoc D.toArcDiagram (fun i => (E i).toArcDiagram)
    (fun i j => (G i j).toArcDiagram) (assocSides JH JK) assocSides_assocArc
    (assocSides_assocOuterSeam gH gK) (assocSides_assocInnerSeam gH) e
  -- the new closed curves of `F` and the `G i j`
  have hT3 : (∃ c p, OnSubstLoop F.toArcDiagram (fun c => (G c.1 c.2).toArcDiagram) c p ∧
      s(J (Sum.inl (F.region (Sum.inr ⟨c, p⟩))),
        J (Sum.inl (F.region (F.toArcDiagram.pair (Sum.inr ⟨c, p⟩))))) = e) ↔
      ∃ (c : Σ i, κ i) (p : Fin (ls c.1 c.2)),
        OnSubstLoop (D.toArcDiagram.subst fun i => (E i).toArcDiagram)
          (fun c => (G c.1 c.2).toArcDiagram) c p ∧
          assocSides JH JK (Sum.inl (Sum.inr ⟨c.1, Sum.inr ⟨c.2, p⟩⟩)) = e := by
    rw [hF]
    refine exists_congr fun ⟨i, j⟩ => exists_congr fun p => and_congr_right fun _ => ?_
    rw [hJ.apply_region gF, hJ.apply_region_pair gF gH gK]
    rfl
  -- the new closed curves of `D` and the `H i`
  have hK5 : (∃ i p, OnSubstLoop D.toArcDiagram (fun i => (H i).toArcDiagram) i p ∧
      s(JK (Sum.inl (D.region (Sum.inr ⟨i, p⟩))),
        JK (Sum.inl (D.region (D.toArcDiagram.pair (Sum.inr ⟨i, p⟩))))) = e) ↔
      ∃ i p, OnSubstLoop D.toArcDiagram
        (fun i => (E i).toArcDiagram.subst fun j => (G i j).toArcDiagram) i p ∧
        assocSides JH JK (Sum.inl (Sum.inl (Sum.inr ⟨i, p⟩))) = e := by
    rw [funext hH]
    rfl
  -- the new closed curves of `D` and the `E i`
  have hT1c : (∃ i p, OnSubstLoop D.toArcDiagram (fun i => (E i).toArcDiagram) i p ∧
      s(J (Sum.inl (JF (Sum.inl (D.region (Sum.inr ⟨i, p⟩))))),
        J (Sum.inl (JF (Sum.inl (D.region (D.toArcDiagram.pair (Sum.inr ⟨i, p⟩))))))) = e) ↔
      ∃ i p, OnSubstLoop D.toArcDiagram (fun i => (E i).toArcDiagram) i p ∧
        assocSides JH JK (Sum.inl (Sum.inl (Sum.inr ⟨i, p⟩))) = e := by
    refine exists_congr fun i => exists_congr fun p => and_congr_right fun _ => ?_
    rw [hJ.outer, hJ.outer]
    rfl
  refine (gK.sides e).trans ?_
  refine Iff.trans ?_ (or_congr ((gF.exists_map_sides_eq_iff (fun a => J (Sum.inl a)) e).trans
    (or_congr Iff.rfl (or_congr Iff.rfl hT1c))) (or_congr Iff.rfl hT3)).symm
  refine Iff.trans (or_congr Iff.rfl (or_congr (exists_congr fun i =>
    (gH i).exists_map_sides_eq_iff (fun r => JK (Sum.inr ⟨i, r⟩)) e) hK5)) ?_
  constructor
  · rintro (⟨l, rfl⟩ | ⟨i, ⟨l, rfl⟩ | ⟨j, l, rfl⟩ | h4⟩ | h5)
    · exact Or.inl (Or.inl ⟨l, congrArg (fun f => Sym2.map f (D.sides l))
        (funext fun a => hJ.outer a)⟩)
    · exact Or.inl (Or.inr (Or.inl ⟨i, l, by simp only [hJ.middle]⟩))
    · exact Or.inr (Or.inl ⟨⟨i, j⟩, l, by simp only [hJ.inner]⟩)
    · rcases hW.2 (Or.inl ⟨i, h4⟩) with h | h
      · exact Or.inl (Or.inr (Or.inr h))
      · exact Or.inr (Or.inr h)
    · rcases hW.2 (Or.inr h5) with h | h
      · exact Or.inl (Or.inr (Or.inr h))
      · exact Or.inr (Or.inr h)
  · rintro ((⟨l, rfl⟩ | ⟨i, l, rfl⟩ | h) | ⟨⟨i, j⟩, l, rfl⟩ | h)
    · exact Or.inl ⟨l, congrArg (fun f => Sym2.map f (D.sides l))
        (funext fun a => (hJ.outer a).symm)⟩
    · exact Or.inr (Or.inl ⟨i, Or.inl ⟨l, by simp only [hJ.middle]⟩⟩)
    · rcases hW.1 (Or.inl h) with ⟨i, h4⟩ | h5
      · exact Or.inr (Or.inl ⟨i, Or.inr (Or.inr h4)⟩)
      · exact Or.inr (Or.inr h5)
    · exact Or.inr (Or.inl ⟨i, Or.inr (Or.inl ⟨j, l, by simp only [hJ.inner]⟩)⟩)
    · rcases hW.1 (Or.inr h) with ⟨i, h4⟩ | h5
      · exact Or.inr (Or.inl ⟨i, Or.inr (Or.inr h4)⟩)
      · exact Or.inr (Or.inr h5)

/-- **Placing records into holes in two stages.**  If `F` is a result of placing the records
`E i` into the holes of `D`, the `H i` are results of placing the records `G i j` into the holes
of the `E i`, and `K` is a result of placing the `H i` into the holes of `D`, then `K` is a
result of placing the `G i j` into the holes of `F`, its holes being those of the `G i j`. -/
theorem IsSubst.assoc (hF : D.IsSubst E (Equiv.refl _) F)
    (hH : ∀ i, (E i).IsSubst (G i) (Equiv.refl _) (H i)) (hK : D.IsSubst H (Equiv.refl _) K) :
    F.IsSubst (fun p : Σ i, κ i => G p.1 p.2) (Equiv.sigmaAssoc fun i j => μ i j) K := by
  obtain ⟨JF, gF⟩ := hF.2
  choose JH gH using fun i => (hH i).2
  obtain ⟨JK, gK⟩ := hK.2
  obtain ⟨J, hJ⟩ := gF.exists_isAssocGlue gH gK
  exact ⟨IsSubst.toArcDiagram_assoc hF hH hK, J, hJ.isGluing gF gH gK
    (hJ.sides (hF.1.trans (ArcDiagram.reindex_refl _))
      (fun i => (hH i).1.trans (ArcDiagram.reindex_refl _)) gF gH gK)⟩

end Assoc

end PlanarArcCode

end BarNatan
