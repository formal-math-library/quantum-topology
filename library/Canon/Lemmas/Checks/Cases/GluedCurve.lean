/-
Two affine curves glued along inverse functions: a smooth projective curve.
-/
import Canon.ClassicalLanglands.Curve
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.ProjectiveLineOverlap
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-!
# Curves glued from two affine pieces

Let `A 0` and `A 1` be algebras over a field with functions `t 0` and `t 1`, and `B` a localisation
of both, in which the two functions become inverse to each other.  The two affine schemes glued
along `Spec B` cover the projective line.  If the pieces are integral, smooth of dimension one and
finite over the polynomials in their functions, the result is a smooth projective curve.

## Main results

* `Checks.GluedCurve.isSmoothProjectiveCurve`: the glued scheme is a smooth projective curve.
* `Checks.GluedCurve.specMap_piece_eq_iff`: when points of the two pieces agree.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

noncomputable section

namespace Checks.GluedCurve

variable {k : Type u} [Field k] (A : Fin 2 → Type u) (B : Type u) [∀ i, CommRing (A i)]
  [CommRing B] [∀ i, Algebra (A i) B]

/-- The common part, in an affine piece. -/
abbrev overlapMap (i : Fin 2) : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of (A i)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (A i) B))

variable [∀ i, IsOpenImmersion (overlapMap A B i)]

/-- The two affine schemes glued along their common part. -/
def scheme : Scheme.{u} := pushout (overlapMap A B 0) (overlapMap A B 1)

/-- The affine pieces. -/
def piece : ∀ i, Spec (CommRingCat.of (A i)) ⟶ scheme A B
  | 0 => pushout.inl _ _
  | 1 => pushout.inr _ _

/-- The pieces agree on the common part. -/
theorem overlapMap_piece : overlapMap A B 0 ≫ piece A B 0 = overlapMap A B 1 ≫ piece A B 1 :=
  pushout.condition

/-- A morphism from the glued scheme, from its values on the pieces. -/
def desc {Y : Scheme.{u}} (g : ∀ i, Spec (CommRingCat.of (A i)) ⟶ Y)
    (h : overlapMap A B 0 ≫ g 0 = overlapMap A B 1 ≫ g 1) : scheme A B ⟶ Y :=
  pushout.desc (g 0) (g 1) h

/-- The values of a morphism from the glued scheme on the pieces. -/
theorem piece_desc {Y : Scheme.{u}} (g : ∀ i, Spec (CommRingCat.of (A i)) ⟶ Y)
    (h : overlapMap A B 0 ≫ g 0 = overlapMap A B 1 ≫ g 1) (i : Fin 2) :
    piece A B i ≫ desc A B g h = g i := by
  fin_cases i
  · exact pushout.inl_desc _ _ _
  · exact pushout.inr_desc _ _ _

/-- Morphisms from the glued scheme are determined on the pieces. -/
theorem hom_ext {Y : Scheme.{u}} {g g' : scheme A B ⟶ Y}
    (h : ∀ i, piece A B i ≫ g = piece A B i ≫ g') : g = g' :=
  pushout.hom_ext (h 0) (h 1)

/-- The pieces are open. -/
instance isOpenImmersion_piece (i : Fin 2) : IsOpenImmersion (piece A B i) := by
  fin_cases i
  · exact inferInstanceAs (IsOpenImmersion
      (colimit.ι (span (overlapMap A B 0) (overlapMap A B 1)) WalkingSpan.left))
  · exact inferInstanceAs (IsOpenImmersion
      (colimit.ι (span (overlapMap A B 0) (overlapMap A B 1)) WalkingSpan.right))

/-- The pieces cover. -/
theorem exists_piece (z : scheme A B) : ∃ i y, piece A B i y = z := by
  obtain ⟨i, x, rfl⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective
    (span (overlapMap A B 0) (overlapMap A B 1)) z
  rcases i with _ | _ | _
  · refine ⟨0, overlapMap A B 0 x, ?_⟩
    exact congr($(colimit.w (span (overlapMap A B 0) (overlapMap A B 1)) WalkingSpan.Hom.fst) x)
  · exact ⟨0, x, rfl⟩
  · exact ⟨1, x, rfl⟩

/-- A point of the common part lies in both pieces. -/
theorem piece_overlapMap (i j : Fin 2) (w : Spec (CommRingCat.of B)) :
    piece A B i (overlapMap A B i w) = piece A B j (overlapMap A B j w) := by
  have h : piece A B 0 (overlapMap A B 0 w) = piece A B 1 (overlapMap A B 1 w) :=
    congr($(overlapMap_piece A B) w)
  fin_cases i <;> fin_cases j
  · rfl
  · exact h
  · exact h.symm
  · rfl

variable (k) [∀ i, Algebra k (A i)] [Algebra k B] [∀ i, IsScalarTower k (A i) B]

/-- The structure map. -/
def structureMap : scheme A B ⟶ Spec (CommRingCat.of k) :=
  desc A B (fun i => Spec.map (CommRingCat.ofHom (algebraMap k (A i)))) (by
    have h : ∀ i, overlapMap A B i ≫ Spec.map (CommRingCat.ofHom (algebraMap k (A i))) =
        Spec.map (CommRingCat.ofHom (algebraMap k B)) := fun i => by
      rw [← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (IsScalarTower.algebraMap_eq k (A i) B).symm)
    rw [h, h])

/-- The structure map on a piece. -/
theorem piece_structureMap (i : Fin 2) :
    piece A B i ≫ structureMap k A B = Spec.map (CommRingCat.ofHom (algebraMap k (A i))) :=
  piece_desc A B _ _ i

variable {k}

/-- The map to the affine line given by a function. -/
def coordMap {R : Type u} [CommRing R] [Algebra k R] (a : R) :
    Spec (CommRingCat.of R) ⟶ Spec (.of (MvPolynomial (Fin 1) k)) :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := k) fun _ : Fin 1 => a).toRingHom)

/-- The coordinate vanishes at the image of a point where the function does. -/
theorem mem_coordMap_iff {R : Type u} [CommRing R] [Algebra k R] (a : R)
    (y : Spec (CommRingCat.of R)) :
    (MvPolynomial.X 0 : MvPolynomial (Fin 1) k) ∈ (coordMap a y).asIdeal ↔ a ∈ y.asIdeal := by
  change MvPolynomial.aeval (R := k) (fun _ : Fin 1 => a) (MvPolynomial.X 0) ∈ y.asIdeal ↔ _
  rw [MvPolynomial.aeval_X]

variable {A B} {t : ∀ i, A i} (h : algebraMap (A 0) B (t 0) * algebraMap (A 1) B (t 1) = 1)

/-- The cover of the projective line by inverse functions on the two pieces. -/
def cover : scheme A B ⟶ (projectiveLine k).left :=
  desc A B (fun i => coordMap (t i) ≫ projectiveLine.chart k i) (by
    have hcomp : ∀ i, overlapMap A B i ≫ coordMap (k := k) (t i) =
        Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := k)
          fun _ : Fin 1 => algebraMap (A i) B (t i)).toRingHom) := fun i => by
      rw [coordMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      refine congrArg Spec.map (congrArg CommRingCat.ofHom
        (MvPolynomial.ringHom_ext (fun c => ?_) fun i => ?_))
      · simp [← IsScalarTower.algebraMap_apply]
      · simp
    rw [← Category.assoc, ← Category.assoc, hcomp, hcomp]
    exact projectiveLine.map_chart_eq_map_chart h)

/-- The cover on a piece. -/
theorem piece_cover (i : Fin 2) :
    piece A B i ≫ cover h = coordMap (k := k) (t i) ≫ projectiveLine.chart k i :=
  piece_desc A B _ _ i

/-- The cover is a morphism over the field. -/
theorem cover_structureMap : cover h ≫ (projectiveLine k).hom = structureMap k A B := by
  refine hom_ext A B fun i => ?_
  rw [← Category.assoc, piece_cover, Category.assoc, projectiveLine.chart_hom, piece_structureMap,
    coordMap, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun c =>
    (MvPolynomial.aeval (R := k) fun _ : Fin 1 => t i).commutes c))

/-- A piece lies over the affine line of the same number. -/
theorem preimage_opensRange_chart [∀ i, IsLocalization.Away (t i) B] (i : Fin 2) :
    cover h ⁻¹ᵁ (projectiveLine.chart k i).opensRange = (piece A B i).opensRange := by
  have hc : ∀ (j : Fin 2) (y : Spec (CommRingCat.of (A j))), cover h (piece A B j y) =
      projectiveLine.chart k j (coordMap (k := k) (t j) y) := fun j y => congr($(piece_cover h j) y)
  ext z
  constructor
  · intro hz
    obtain ⟨j, y, rfl⟩ := exists_piece A B z
    by_cases hij : i = j
    · subst hij
      exact ⟨y, rfl⟩
    · have hz' : projectiveLine.chart k j (coordMap (k := k) (t j) y) ∈
          (projectiveLine.chart k i).opensRange := by
        rw [← hc]; exact hz
      rw [projectiveLine.chart_mem_opensRange_iff (by omega), mem_coordMap_iff] at hz'
      obtain ⟨w, rfl⟩ := (PrimeSpectrum.localization_away_comap_range B (t j)).ge hz'
      exact ⟨overlapMap A B i w, piece_overlapMap A B i j w⟩
  · rintro ⟨y, rfl⟩
    exact ⟨coordMap (k := k) (t i) y, (hc i y).symm⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- The cover is finite when the pieces are finite over the polynomials in the functions. -/
theorem isFinite_cover [∀ i, IsLocalization.Away (t i) B]
    (hfin : ∀ i, (Polynomial.aeval (R := k) (t i)).toRingHom.Finite) :
    IsFinite (cover (k := k) h) := by
  rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @IsFinite.{u})
    (fun i : Fin 2 => (projectiveLine.chart k i).opensRange)
    (projectiveLine.iSup_opensRange_chart k)]
  intro i
  have hcoord : IsFinite (coordMap (k := k) (t i)) := by
    rw [coordMap, IsFinite.SpecMap_iff]
    let e := MvPolynomial.uniqueAlgEquiv k (Fin 1)
    have he : (MvPolynomial.aeval (R := k) fun _ : Fin 1 => t i).toRingHom =
        (Polynomial.aeval (R := k) (t i)).toRingHom.comp e.toRingEquiv.toRingHom :=
      MvPolynomial.ringHom_ext (fun c => by simp [e]) fun j => by simp [e]
    change (MvPolynomial.aeval (R := k) fun _ : Fin 1 => t i).toRingHom.Finite
    rw [he]
    exact (hfin i).comp (.of_surjective _ e.surjective)
  have hp := IsOpenImmersion.isPullback (coordMap (k := k) (t i)) (piece A B i)
    (projectiveLine.chart k i) (cover h) (piece_cover h i) (preimage_opensRange_chart h i)
  refine (MorphismProperty.arrow_mk_iso_iff @IsFinite.{u} ?_).2 hcoord
  exact morphismRestrictOpensRange (cover h) (projectiveLine.chart k i) ≪≫
    Arrow.isoMk' _ _ hp.flip.isoPullback.symm (Iso.refl _) (by simp)

include h in
/-- **Two affine curves glued along inverse functions form a smooth projective curve.** -/
theorem isSmoothProjectiveCurve [∀ i, IsLocalization.Away (t i) B] [Nontrivial B]
    [∀ i, IsDomain (A i)] (hfin : ∀ i, (Polynomial.aeval (R := k) (t i)).toRingHom.Finite)
    (hsm : ∀ i, RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1)
      (algebraMap k (A i))) :
    IsSmoothProjectiveCurve (structureMap k A B) := by
  have hproper : IsProper (structureMap k A B) := by
    have := isFinite_cover h hfin
    rw [← cover_structureMap h]; infer_instance
  have : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{u} 1) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
      (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1))
  have haff : ∀ i, SmoothOfRelativeDimension 1
      (Spec.map (CommRingCat.ofHom (algebraMap k (A i)))) := fun i => by
    rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)
      (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1))]
    exact hsm i
  refine { toSmoothOfRelativeDimension := ?_, toIsProper := hproper,
           connectedSpace := connectedSpace_iff_univ.2 ?_ }
  · have hcov : ⨆ i, (piece A B i).opensRange = ⊤ := top_le_iff.1 fun z _ => by
      obtain ⟨i, y, hy⟩ := exists_piece A B z
      exact TopologicalSpace.Opens.mem_iSup.2 ⟨i, y, hy⟩
    refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @SmoothOfRelativeDimension 1) _ hcov
      fun i => ?_
    rw [← (piece A B i).isoOpensRange_inv_comp, Category.assoc, piece_structureMap]
    exact IsZariskiLocalAtSource.comp (P := @SmoothOfRelativeDimension.{u} 1) (haff i) _
  · obtain ⟨w⟩ : Nonempty (Spec (CommRingCat.of B)) := inferInstance
    have huniv : Set.range (piece A B 0) ∪ Set.range (piece A B 1) = Set.univ :=
      Set.eq_univ_of_forall fun z => by
        obtain ⟨i, y, hy⟩ := exists_piece A B z
        fin_cases i
        · exact Or.inl ⟨y, hy⟩
        · exact Or.inr ⟨y, hy⟩
    exact huniv ▸ (isConnected_range (piece A B 0).continuous).union
      ⟨_, ⟨overlapMap A B 0 w, rfl⟩, overlapMap A B 1 w, piece_overlapMap A B 1 0 w⟩
      (isConnected_range (piece A B 1).continuous)

variable (k) [∀ i, IsLocalization.Away (t i) B]

include k h

/-- A point of a piece lies in the other one where the function is invertible. -/
theorem piece_mem_opensRange_iff {i j : Fin 2} (hij : i ≠ j) (y : Spec (CommRingCat.of (A i))) :
    piece A B i y ∈ (piece A B j).opensRange ↔ t i ∉ y.asIdeal := by
  rw [← preimage_opensRange_chart (k := k) h j, Scheme.Hom.mem_preimage,
    show cover (k := k) h (piece A B i y) =
      projectiveLine.chart k i (coordMap (k := k) (t i) y) from congr($(piece_cover h i) y),
    projectiveLine.chart_mem_opensRange_iff (by omega),
    mem_coordMap_iff]

/-- **Points of the two pieces agree when they come from a point of the common part.** -/
theorem specMap_piece_eq_iff {K : Type u} [Field K] (φ : A 0 →+* K) (ψ : A 1 →+* K) :
    Spec.map (CommRingCat.ofHom φ) ≫ piece A B 0 = Spec.map (CommRingCat.ofHom ψ) ≫ piece A B 1 ↔
      ∃ χ : B →+* K, χ.comp (algebraMap (A 0) B) = φ ∧ χ.comp (algebraMap (A 1) B) = ψ := by
  have hχ : ∀ (χ : B →+* K) (i : Fin 2),
      Spec.map (CommRingCat.ofHom (χ.comp (algebraMap (A i) B))) =
        Spec.map (CommRingCat.ofHom χ) ≫ overlapMap A B i := fun χ i => by
    rw [CommRingCat.ofHom_comp, Spec.map_comp]
  constructor
  · intro e
    have hu : IsUnit (φ (t 0)) := by
      refine isUnit_iff_ne_zero.2 fun h0 => ?_
      let w : Spec (CommRingCat.of K) := default
      have hw : piece A B 0 (Spec.map (CommRingCat.ofHom φ) w) ∈ (piece A B 1).opensRange :=
        ⟨Spec.map (CommRingCat.ofHom ψ) w, congr($e w).symm⟩
      refine (piece_mem_opensRange_iff k h (show (0 : Fin 2) ≠ 1 by decide) _).1 hw ?_
      change φ (t 0) ∈ w.asIdeal
      rw [h0]
      exact zero_mem _
    let χ : B →+* K := IsLocalization.Away.lift (t 0) hu
    have h0 : χ.comp (algebraMap (A 0) B) = φ := IsLocalization.Away.lift_comp _ hu
    refine ⟨χ, h0, ?_⟩
    rw [← h0, hχ, Category.assoc, overlapMap_piece, ← Category.assoc, ← hχ, cancel_mono] at e
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective e)
  · rintro ⟨χ, rfl, rfl⟩
    rw [hχ, hχ, Category.assoc, Category.assoc, overlapMap_piece]

end Checks.GluedCurve
