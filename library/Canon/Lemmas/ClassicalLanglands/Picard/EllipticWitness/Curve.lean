import Canon.ClassicalLanglands.Curve
import Canon.Lemmas.ClassicalLanglands.Picard.EllipticWitness.Ring
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.ProjectiveLineOverlap
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-!
# The projective cubic `ω² = t³ - t`

Two copies of the affine cubic, glued where `t` is invertible by `t ↦ -1/t`, `ω ↦ ω/t²`, form a
double cover of the projective line: a smooth projective connected curve. Its second copy has one
point outside the first, the point at infinity.

## Main results

* `AlgebraicGeometry.EllipticWitness.isSmoothProjectiveCurve`.
* `AlgebraicGeometry.EllipticWitness.infinity_notMem_opensRange`.
-/

universe u

open CategoryTheory Limits MvPolynomial HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

namespace AlgebraicGeometry.EllipticWitness

open projectiveLine (chart)

variable (k : Type u) [Field k]

/-- The ring of the overlap. -/
abbrev overlapRing : Type u := Localization.Away (coordT k)

/-- The inverse of `t`. -/
abbrev invT : overlapRing k := IsLocalization.Away.invSelf (coordT k)

theorem mul_invT : algebraMap (coordRing k) (overlapRing k) (coordT k) * invT k = 1 :=
  IsLocalization.Away.mul_invSelf _

/-- The transition `t ↦ -1/t`, `ω ↦ ω/t²`. -/
def transition : coordRing k →ₐ[k] overlapRing k :=
  lift (-invT k) (algebraMap (coordRing k) _ (coordW k) * invT k ^ 2) (by
    have h := congrArg (algebraMap (coordRing k) (overlapRing k)) (coordW_sq (k := k))
    simp only [map_mul, map_sub, map_pow] at h
    have hv := mul_invT k
    set T := algebraMap (coordRing k) (overlapRing k) (coordT k)
    set v := invT k
    linear_combination v ^ 4 * h + (v * ((T * v) ^ 2 + T * v + 1) - v ^ 3) * hv)

theorem isUnit_transition : IsUnit (transition k (coordT k)) := by
  rw [transition, lift_coordT, IsUnit.neg_iff]
  exact IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans (mul_invT k))

/-- The involution of the overlap. -/
def flip : overlapRing k →ₐ[k] overlapRing k :=
  IsLocalization.Away.liftAlgHom (coordT k) (f := transition k) (isUnit_transition k)

theorem flip_algebraMap (z : coordRing k) :
    flip k (algebraMap (coordRing k) _ z) = transition k z :=
  IsLocalization.Away.lift_eq _ (isUnit_transition k) z

theorem flip_comp_flip : (flip k).comp (flip k) = AlgHom.id k _ := by
  have hv : flip k (invT k) = -algebraMap (coordRing k) _ (coordT k) := by
    have h := congrArg (flip k) (mul_invT k)
    rw [map_mul, map_one, flip_algebraMap, transition, lift_coordT] at h
    linear_combination (-algebraMap (coordRing k) (overlapRing k) (coordT k)) * h +
      (-flip k (invT k)) * mul_invT k
  apply AlgHom.coe_ringHom_injective
  refine IsLocalization.ringHom_ext (Submonoid.powers (coordT k)) ?_
  refine RingHom.ext fun z => ?_
  change flip k (flip k (algebraMap (coordRing k) _ z)) = algebraMap (coordRing k) _ z
  rw [flip_algebraMap]
  refine AlgHom.congr_fun (algHom_ext (f := (flip k).comp (transition k))
    (g := IsScalarTower.toAlgHom k (coordRing k) (overlapRing k)) ?_ ?_) z
  · simp [transition, lift_coordT, hv]
  · have h := mul_invT k
    simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', transition, lift_coordW, map_mul,
      map_pow, hv, flip_algebraMap]
    linear_combination (algebraMap (coordRing k) (overlapRing k) (coordW k) *
      (algebraMap (coordRing k) (overlapRing k) (coordT k) * invT k + 1)) * h

/-- The affine cubic. -/
abbrev affine : Scheme.{u} := Spec (CommRingCat.of (coordRing k))

/-- The overlap. -/
abbrev overlap : Scheme.{u} := Spec (CommRingCat.of (overlapRing k))

/-- The overlap in the first copy. -/
abbrev leftMap : overlap k ⟶ affine k :=
  Spec.map (CommRingCat.ofHom (algebraMap (coordRing k) (overlapRing k)))

/-- The overlap in the second copy. -/
abbrev rightMap : overlap k ⟶ affine k :=
  Spec.map (CommRingCat.ofHom (transition k).toRingHom)

instance : IsOpenImmersion (leftMap k) :=
  IsOpenImmersion.of_isLocalization (coordT k)

instance : IsOpenImmersion (rightMap k) := by
  let e := (AlgEquiv.ofAlgHom (flip k) (flip k) (flip_comp_flip k)
    (flip_comp_flip k)).toRingEquiv.toCommRingCatIso
  have : rightMap k = Spec.map e.hom ≫ leftMap k := by
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun z => (flip_algebraMap k z).symm))
  rw [this]
  infer_instance

/-- The glued cubic. -/
def scheme : Scheme.{u} := pushout (leftMap k) (rightMap k)

/-- The first copy. -/
def first : affine k ⟶ scheme k := pushout.inl _ _

/-- The second copy. -/
def second : affine k ⟶ scheme k := pushout.inr _ _

instance : IsOpenImmersion (first k) :=
  inferInstanceAs (IsOpenImmersion (colimit.ι (span (leftMap k) (rightMap k)) WalkingSpan.left))

instance : IsOpenImmersion (second k) :=
  inferInstanceAs (IsOpenImmersion (colimit.ι (span (leftMap k) (rightMap k)) WalkingSpan.right))

theorem mem_or_mem (z : scheme k) : z ∈ (first k).opensRange ∨ z ∈ (second k).opensRange := by
  obtain ⟨i, x, rfl⟩ :=
    Scheme.IsLocallyDirected.ι_jointly_surjective (span (leftMap k) (rightMap k)) z
  rcases i with _ | _ | _
  · refine Or.inl ⟨leftMap k x, ?_⟩
    exact congr($(colimit.w (span (leftMap k) (rightMap k)) WalkingSpan.Hom.fst) x)
  · exact Or.inl ⟨x, rfl⟩
  · exact Or.inr ⟨x, rfl⟩

/-- The structure morphism. -/
def structureMap : scheme k ⟶ Spec (CommRingCat.of k) :=
  pushout.desc (Spec.map (CommRingCat.ofHom (algebraMap k (coordRing k))))
    (Spec.map (CommRingCat.ofHom (algebraMap k (coordRing k)))) (by
      rw [← Spec.map_comp, ← Spec.map_comp]
      refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun c => ?_))
      exact (IsScalarTower.algebraMap_apply k (coordRing k) (overlapRing k) c).symm.trans
        ((transition k).commutes c).symm)

theorem first_structureMap :
    first k ≫ structureMap k = Spec.map (CommRingCat.ofHom (algebraMap k (coordRing k))) :=
  pushout.inl_desc ..

theorem second_structureMap :
    second k ≫ structureMap k = Spec.map (CommRingCat.ofHom (algebraMap k (coordRing k))) :=
  pushout.inr_desc ..

/-- The coordinate of the first copy. -/
def coordMap (a : coordRing k) : affine k ⟶ Spec (.of (MvPolynomial (Fin 1) k)) :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := k) fun _ : Fin 1 => a).toRingHom)

/-- The double cover of the projective line by `t`. -/
def cover : scheme k ⟶ (projectiveLine k).left :=
  pushout.desc (coordMap k (coordT k) ≫ chart k 0) (coordMap k (-coordT k) ≫ chart k 1) (by
    rw [← Category.assoc, ← Category.assoc, coordMap, coordMap, ← Spec.map_comp, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    have hcomp : ∀ (f : coordRing k →ₐ[k] overlapRing k) (a : coordRing k),
        f.toRingHom.comp (MvPolynomial.aeval (R := k) fun _ : Fin 1 => a).toRingHom =
          (MvPolynomial.aeval (R := k) fun _ : Fin 1 => f a).toRingHom := fun f a =>
      MvPolynomial.ringHom_ext (fun c => by simp) fun i => by simp
    rw [show (algebraMap (coordRing k) (overlapRing k)) =
      (IsScalarTower.toAlgHom k (coordRing k) (overlapRing k)).toRingHom from rfl, hcomp, hcomp]
    refine projectiveLine.map_chart_eq_map_chart ?_
    rw [IsScalarTower.coe_toAlgHom', map_neg, transition, lift_coordT, neg_neg]
    exact mul_invT k)

theorem finite_coordMap {a : coordRing k} (ha : a = coordT k ∨ a = -coordT k) :
    IsFinite (coordMap k a) := by
  rw [coordMap, IsFinite.SpecMap_iff]
  let γ : MvPolynomial (Fin 1) k →ₐ[k] coordRing k := MvPolynomial.aeval fun _ : Fin 1 => a
  obtain ⟨q, hq⟩ : ∃ q, γ q = coordT k := by
    rcases ha with rfl | rfl
    · exact ⟨X 0, MvPolynomial.aeval_X _ _⟩
    · exact ⟨-X 0, by rw [map_neg, MvPolynomial.aeval_X, neg_neg]⟩
  have hsurj : ∀ p : Polynomial k, ∃ r, γ r = algebraMap (Polynomial k) (coordRing k) p := by
    refine fun p => ⟨Polynomial.aeval q p, ?_⟩
    rw [← Polynomial.aeval_algHom_apply, hq]
    conv_rhs => rw [← Polynomial.aeval_X_left_apply p, ← Polynomial.aeval_algebraMap_apply]
    rfl
  change γ.toRingHom.Finite
  algebraize [γ.toRingHom]
  obtain ⟨s, hs⟩ := (Module.Finite.iff_fg.mp inferInstance : (⊤ : Submodule (Polynomial k)
    (coordRing k)).FG)
  refine ⟨⟨s, eq_top_iff.2 fun z h => ?_⟩⟩
  clear h
  have hz : z ∈ Submodule.span (Polynomial k) (s : Set (coordRing k)) := hs ▸ trivial
  induction hz using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact zero_mem _
  | add y y' _ _ hy hy' => exact add_mem hy hy'
  | smul p y _ hy =>
    obtain ⟨r, hr⟩ := hsurj p
    rw [Algebra.smul_def, ← hr]
    exact Submodule.smul_mem _ r hy

theorem preimage_opensRange_chart :
    cover k ⁻¹ᵁ (chart k 0).opensRange = (first k).opensRange ∧
      cover k ⁻¹ᵁ (chart k 1).opensRange = (second k).opensRange := by
  have hl : first k ≫ cover k = coordMap k (coordT k) ≫ chart k 0 := pushout.inl_desc ..
  have hr : second k ≫ cover k = coordMap k (-coordT k) ≫ chart k 1 := pushout.inr_desc ..
  have hmem : ∀ (a : coordRing k) (y : affine k),
      (X 0 : MvPolynomial (Fin 1) k) ∈ (coordMap k a y).asIdeal ↔ a ∈ y.asIdeal := fun a y => by
    change MvPolynomial.aeval (R := k) (fun _ : Fin 1 => a) (X 0) ∈ y.asIdeal ↔ _
    rw [MvPolynomial.aeval_X]
  have hloc : Set.range (leftMap k) = {y | coordT k ∉ y.asIdeal} :=
    PrimeSpectrum.localization_away_comap_range _ (coordT k)
  have hout : ∀ y : affine k, coordT k ∉ y.asIdeal →
      first k y ∈ (second k).opensRange ∧ second k y ∈ (first k).opensRange := fun y hy => by
    obtain ⟨w, rfl⟩ := hloc.ge hy
    refine ⟨⟨rightMap k w, congr($(pushout.condition (f := leftMap k) (g := rightMap k)) w).symm⟩,
      ?_⟩
    let e := (AlgEquiv.ofAlgHom (flip k) (flip k) (flip_comp_flip k)
      (flip_comp_flip k)).toRingEquiv.toCommRingCatIso
    have he : rightMap k = Spec.map e.hom ≫ leftMap k := by
      rw [← Spec.map_comp]
      exact congrArg Spec.map
        (CommRingCat.hom_ext (RingHom.ext fun z => (flip_algebraMap k z).symm))
    obtain ⟨w', rfl⟩ := (Spec.map e.hom).surjective w
    refine ⟨leftMap k w', ?_⟩
    rw [show leftMap k (Spec.map e.hom w') = rightMap k w' from congr($he.symm w')]
    exact congr($(pushout.condition (f := leftMap k) (g := rightMap k)) w')
  constructor <;> ext z
  · refine ⟨fun hz => ?_, ?_⟩
    · rcases mem_or_mem k z with h | ⟨y, rfl⟩
      · exact h
      · refine (hout y fun hy => ?_).2
        have hz' : chart k 1 (coordMap k (-coordT k) y) ∈ (chart k 0).opensRange := by
          have := congr($hr y)
          simp only [Scheme.Hom.comp_apply] at this
          rw [← this]; exact hz
        rw [projectiveLine.chart_mem_opensRange_iff (by decide), hmem, neg_mem_iff] at hz'
        exact hz' hy
    · rintro ⟨y, rfl⟩
      exact ⟨coordMap k (coordT k) y, congr($hl y).symm⟩
  · refine ⟨fun hz => ?_, ?_⟩
    · rcases mem_or_mem k z with ⟨y, rfl⟩ | h
      · refine (hout y fun hy => ?_).1
        have hz' : chart k 0 (coordMap k (coordT k) y) ∈ (chart k 1).opensRange := by
          have := congr($hl y)
          simp only [Scheme.Hom.comp_apply] at this
          rw [← this]; exact hz
        rw [projectiveLine.chart_mem_opensRange_iff (by decide), hmem] at hz'
        exact hz' hy
      · exact h
    · rintro ⟨y, rfl⟩
      exact ⟨coordMap k (-coordT k) y, congr($hr y).symm⟩

set_option backward.isDefEq.respectTransparency.types false in
instance isFinite_cover : IsFinite (cover k) := by
  rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @IsFinite.{u})
    (fun i : Fin 2 => (chart k i).opensRange) (projectiveLine.iSup_opensRange_chart k)]
  have key : ∀ (i : Fin 2) (a : coordRing k) (j : affine k ⟶ scheme k) [IsOpenImmersion j],
      (a = coordT k ∨ a = -coordT k) → j ≫ cover k = coordMap k a ≫ chart k i →
      cover k ⁻¹ᵁ (chart k i).opensRange = j.opensRange →
      IsFinite (cover k ∣_ (chart k i).opensRange) := by
    intro i a j _ ha h hr
    have hp := IsOpenImmersion.isPullback (coordMap k a) j (chart k i) (cover k) h hr
    refine (MorphismProperty.arrow_mk_iso_iff @IsFinite.{u} ?_).2 (finite_coordMap k ha)
    exact morphismRestrictOpensRange (cover k) (chart k i) ≪≫
      Arrow.isoMk' _ _ hp.flip.isoPullback.symm (Iso.refl _) (by simp)
  intro i
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · exact key 0 _ (first k) (Or.inl rfl) (pushout.inl_desc ..) (preimage_opensRange_chart k).1
  · exact key 1 _ (second k) (Or.inr rfl) (pushout.inr_desc ..) (preimage_opensRange_chart k).2

theorem cover_structureMap : cover k ≫ (projectiveLine k).hom = structureMap k := by
  have hc : ∀ a, coordMap k a ≫
      Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin 1) k))) =
        Spec.map (CommRingCat.ofHom (algebraMap k (coordRing k))) := fun a => by
    rw [coordMap, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun c =>
      (MvPolynomial.aeval (R := k) fun _ : Fin 1 => a).commutes c))
  refine pushout.hom_ext ?_ ?_
  · change first k ≫ cover k ≫ _ = first k ≫ structureMap k
    rw [← Category.assoc, show first k ≫ cover k = _ from pushout.inl_desc .., Category.assoc,
      projectiveLine.chart_hom, hc, first_structureMap]
  · change second k ≫ cover k ≫ _ = second k ≫ structureMap k
    rw [← Category.assoc, show second k ≫ cover k = _ from pushout.inr_desc .., Category.assoc,
      projectiveLine.chart_hom, hc, second_structureMap]

/-- The glued cubic is a smooth projective connected curve. -/
theorem isSmoothProjectiveCurve [CharZero k] : IsSmoothProjectiveCurve (structureMap k) := by
  have hproper : IsProper (structureMap k) := by
    rw [← cover_structureMap]; infer_instance
  have : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{u} 1) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
      (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1))
  have haff : SmoothOfRelativeDimension 1
      (Spec.map (CommRingCat.ofHom (algebraMap k (coordRing k)))) := by
    rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)
      (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1))]
    exact isStandardSmooth_locally k
  refine { toSmoothOfRelativeDimension := ?_, toIsProper := hproper,
           connectedSpace := connectedSpace_iff_univ.2 ?_ }
  · have (i : Bool) : IsOpenImmersion (bif i then first k else second k) := by
      cases i <;> dsimp only [cond_true, cond_false] <;> infer_instance
    have hcov : ⨆ i : Bool, (bif i then first k else second k :
        affine k ⟶ scheme k).opensRange = ⊤ := top_le_iff.1 fun z _ => by
      rcases mem_or_mem k z with h | h
      · exact TopologicalSpace.Opens.mem_iSup.2 ⟨true, h⟩
      · exact TopologicalSpace.Opens.mem_iSup.2 ⟨false, h⟩
    refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @SmoothOfRelativeDimension 1) _ hcov
      fun i => ?_
    cases i
    · change SmoothOfRelativeDimension 1 ((second k).opensRange.ι ≫ structureMap k)
      rw [← (second k).isoOpensRange_inv_comp, Category.assoc, second_structureMap]
      exact IsZariskiLocalAtSource.comp (P := @SmoothOfRelativeDimension.{u} 1) haff _
    · change SmoothOfRelativeDimension 1 ((first k).opensRange.ι ≫ structureMap k)
      rw [← (first k).isoOpensRange_inv_comp, Category.assoc, first_structureMap]
      exact IsZariskiLocalAtSource.comp (P := @SmoothOfRelativeDimension.{u} 1) haff _
  · have hne : Nonempty (overlap k) := by
      have : Nontrivial (overlapRing k) :=
        (IsLocalization.injective (overlapRing k) (M := Submonoid.powers (coordT k))
          (powers_le_nonZeroDivisors_of_noZeroDivisors fun h => by
            simpa using congrArg QuadraticAlgebra.re h)).nontrivial
      infer_instance
    obtain ⟨w⟩ := hne
    have huniv : Set.range (first k) ∪ Set.range (second k) = Set.univ :=
      Set.eq_univ_of_forall fun z => mem_or_mem k z
    exact huniv ▸ (isConnected_range (first k).continuous).union
      ⟨first k (leftMap k w), ⟨_, rfl⟩, rightMap k w,
        congr($(pushout.condition (f := leftMap k) (g := rightMap k)) w).symm⟩
      (isConnected_range (second k).continuous)

/-- The point `(1, 0)` of the first copy. -/
def pointOne : Spec (CommRingCat.of k) ⟶ scheme k :=
  Spec.map (CommRingCat.ofHom (evalOne k).toRingHom) ≫ first k

/-- The point at infinity. -/
def infinity : Spec (CommRingCat.of k) ⟶ scheme k :=
  Spec.map (CommRingCat.ofHom (lift (0 : k) (0 : k) (by simp) : coordRing k →ₐ[k] k).toRingHom) ≫
    second k

theorem map_comp_structure (f : coordRing k →ₐ[k] k) :
    Spec.map (CommRingCat.ofHom f.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k (coordRing k))) = 𝟙 _ := by
  rw [← Spec.map_comp, ← Spec.map_id]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun c => f.commutes c))

theorem pointOne_structureMap : pointOne k ≫ structureMap k = 𝟙 _ := by
  rw [pointOne, Category.assoc, first_structureMap, map_comp_structure]

theorem infinity_structureMap : infinity k ≫ structureMap k = 𝟙 _ := by
  rw [infinity, Category.assoc, second_structureMap, map_comp_structure]

/-- The point at infinity is outside the first copy. -/
theorem infinity_notMem_opensRange (q : Spec (CommRingCat.of k)) :
    infinity k q ∉ (first k).opensRange := by
  let f : coordRing k →ₐ[k] k := lift (0 : k) (0 : k) (by simp)
  let y : affine k := Spec.map (CommRingCat.ofHom f.toRingHom) q
  have hy : coordT k ∈ y.asIdeal := by
    change f (coordT k) ∈ q.asIdeal
    rw [lift_coordT]
    exact q.asIdeal.zero_mem
  rintro ⟨z, hz⟩
  have h0 : cover k (first k z) ∈ (chart k 0).opensRange :=
    (preimage_opensRange_chart k).1.ge ⟨z, rfl⟩
  rw [hz] at h0
  change cover k (second k y) ∈ _ at h0
  rw [← Scheme.Hom.comp_apply, show second k ≫ cover k = coordMap k (-coordT k) ≫ chart k 1 from
    pushout.inr_desc .., Scheme.Hom.comp_apply,
    projectiveLine.chart_mem_opensRange_iff (by decide)] at h0
  refine h0 ?_
  change MvPolynomial.aeval (R := k) (fun _ : Fin 1 => -coordT k) (X 0) ∈ y.asIdeal
  rw [MvPolynomial.aeval_X]
  exact neg_mem hy

end AlgebraicGeometry.EllipticWitness
