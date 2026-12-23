import Canon.Lemmas.ClassicalLanglands.Picard.Functor.ChartIndex
import Mathlib.RingTheory.RingHom.OpenImmersion

/-!
# Classifying families of line bundles

A family of line bundles on a curve, over the points of an affine scheme, is classifying if it is
universal near each of its points. The base of such a family is smooth, and finitely many line
bundles over the ground field are members of one.

## Main definitions

* `ClassicalLanglands.Picard.TwoChartCurve.BundleClass.pullback`: pullback along a map of algebras.
* `ClassicalLanglands.Picard.TwoChartCurve.IsClassifying`: classifying families.

## Main results

* `TwoChartCurve.exists_isClassifying`: classifying families exist.
* `TwoChartCurve.IsClassifying.formallySmooth`: their bases are smooth.
* `TwoChartCurve.IsClassifying.of_isStandardOpenImmersion`: they restrict to basic opens.
-/

noncomputable section

open TensorProduct

universe u

namespace ClassicalLanglands.Picard.TwoChartCurve

variable {k : Type u} [Field k] {C : TwoChartCurve k} {R R₁ R₂ B : Type u} [CommRing R]
  [Algebra k R] [CommRing R₁] [Algebra k R₁] [CommRing R₂] [Algebra k R₂] [CommRing B] [Algebra k B]

namespace BundleClass

/-- The pullback of a class along a map of algebras. -/
def pullback (χ : R →ₐ[k] R₁) : C.BundleClass R →* C.BundleClass R₁ :=
  letI := χ.toRingHom.toAlgebra
  haveI : IsScalarTower k R R₁ := .of_algebraMap_eq fun a ↦ (χ.commutes a).symm
  baseChange R₁

/-- Pullbacks compose. -/
theorem pullback_pullback (χ : R →ₐ[k] R₁) (ψ : R₁ →ₐ[k] R₂) (a : C.BundleClass R) :
    pullback ψ (pullback χ a) = pullback (ψ.comp χ) a := by
  obtain ⟨L, rfl⟩ := mk_surjective a
  exact mk_eq_mk_iff.2 (L.nonempty_iso_pullback_comp χ ψ)

/-- The pullback of a change of base. -/
theorem pullback_baseChange [Algebra R R₁] [IsScalarTower k R R₁] (χ : R₁ →ₐ[k] R₂)
    (a : C.BundleClass R) :
    pullback χ (baseChange R₁ a) = pullback (χ.comp (IsScalarTower.toAlgHom k R R₁)) a := by
  let := χ.toRingHom.toAlgebra
  have : IsScalarTower k R₁ R₂ := .of_algebraMap_eq fun a ↦ (χ.commutes a).symm
  let := (χ.comp (IsScalarTower.toAlgHom k R R₁)).toRingHom.toAlgebra
  have : IsScalarTower k R R₂ := .of_algebraMap_eq fun a ↦
    ((χ.comp (IsScalarTower.toAlgHom k R R₁)).commutes a).symm
  have : IsScalarTower R R₁ R₂ := .of_algebraMap_eq fun _ ↦ rfl
  exact baseChange_baseChange R₁ R₂ a

/-- Pullbacks of constant families are constant. -/
theorem pullback_constant (χ : R →ₐ[k] R₁) (ξ : C.BundleClass k) :
    pullback χ (baseChange R ξ) = baseChange R₁ ξ := by
  let := χ.toRingHom.toAlgebra
  have : IsScalarTower k R R₁ := .of_algebraMap_eq fun a ↦ (χ.commutes a).symm
  exact baseChange_baseChange R R₁ ξ

end BundleClass

/-- A family of classes over `B` is *classifying* if it is universal near its points: maps out of
`B` are determined by the pullbacks of the classes, and deformations of the pullbacks are
pullbacks. -/
structure IsClassifying {ι : Type*} (a : ι → C.BundleClass B) : Prop where
  /-- Maps are determined by the pullbacks. -/
  algHom_ext : ∀ ⦃R : Type u⦄ [CommRing R] [Algebra k R] {χ χ' : B →ₐ[k] R},
    (∀ i, BundleClass.pullback χ (a i) = .pullback χ' (a i)) → χ = χ'
  /-- Deformations of pullbacks are pullbacks. -/
  exists_lift : ∀ ⦃R R₀ : Type u⦄ [CommRing R] [Algebra k R] [CommRing R₀] [Algebra k R₀]
    {f : R →ₐ[k] R₀}, Function.Surjective f → RingHom.ker f ≤ nilradical R →
      ∀ (m : ι → C.BundleClass R) (χ : B →ₐ[k] R₀),
        (∀ i, BundleClass.pullback f (m i) = .pullback χ (a i)) →
          ∃ χ' : B →ₐ[k] R, ∀ i, m i = .pullback χ' (a i)

/-- The class of a chart is classifying. -/
theorem ChartIndex.isClassifying [IsAlgClosed k] {d : ℤ} (i : ChartIndex C d) :
    IsClassifying fun _ : Unit ↦ i.cls := by
  let D := divisorBundle (chartUniversalTable i.b i.ring)
  have hcls {R : Type u} [CommRing R] [Algebra k R] (χ : i.ring →ₐ[k] R) :
      BundleClass.pullback χ i.cls = .mk (D.pullback χ) * .baseChange R i.twist :=
    (map_mul (BundleClass.pullback χ) _ _).trans (congrArg _ (BundleClass.pullback_constant χ _))
  have hgen := i.isGeneratingLocus.chart
  refine ⟨fun R _ _ χ χ' h ↦ ?_, fun R R₀ _ _ _ _ f hf hnil m χ h ↦ ?_⟩
  · replace h := h ()
    rw [hcls, hcls, mul_left_inj, BundleClass.mk_eq_mk_iff] at h
    exact algHom_ext_of_iso_pullback (.powers i.f) hgen χ χ' h.some
  · obtain ⟨L, hL⟩ := BundleClass.mk_surjective (m () * (BundleClass.baseChange R i.twist)⁻¹)
    have h₀ : BundleClass.mk (L.pullback f) = .mk (D.pullback χ) := by
      refine (congrArg (BundleClass.pullback f) hL).trans ?_
      rw [map_mul, map_inv, BundleClass.pullback_constant, h, hcls, mul_inv_cancel_right]
    obtain ⟨χ', h'⟩ := exists_iso_pullback_of_nilpotent (.powers i.f) hgen f hf hnil L χ
      (BundleClass.mk_eq_mk_iff.1 h₀).some
    exact ⟨χ', fun _ ↦ by
      rw [hcls, ← BundleClass.mk_eq_mk_iff.2 h', hL, inv_mul_cancel_right]⟩

/-- **Finitely many line bundles are members of a classifying family** over an algebra of finite
type. -/
theorem exists_isClassifying [IsAlgClosed k] {n : ℕ} (a₀ : Fin n → C.BundleClass k) :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra k B) (z : B →ₐ[k] k) (a : Fin n → C.BundleClass B),
      Algebra.FiniteType k B ∧ IsClassifying a ∧ ∀ i, .pullback z (a i) = a₀ i := by
  induction n with
  | zero =>
    exact ⟨k, inferInstance, inferInstance, .id k k, Fin.elim0, inferInstance,
      ⟨fun _ _ _ _ _ _ ↦ Subsingleton.elim _ _,
        fun R _ _ _ _ _ _ _ _ _ _ _ ↦ ⟨Algebra.ofId k R, fun i ↦ i.elim0⟩⟩, fun i ↦ i.elim0⟩
  | succ n ih =>
    obtain ⟨B, _, _, z, a, hB, ha, hz⟩ := ih fun i ↦ a₀ i.succ
    obtain ⟨i, hi⟩ := exists_chartIndex ((a₀ 0).euler - (1 : C.BundleClass k).euler) (a := a₀ 0)
      (by ring)
    obtain ⟨w, hw⟩ := (inChartClass_iff_exists_algHom i.isGeneratingLocus).1 hi
    let l : i.ring →ₐ[k] i.ring ⊗[k] B := Algebra.TensorProduct.includeLeft
    let r : B →ₐ[k] i.ring ⊗[k] B := Algebra.TensorProduct.includeRight
    refine ⟨i.ring ⊗[k] B, inferInstance, inferInstance, Algebra.TensorProduct.productMap w z,
      Fin.cons (.pullback l i.cls) fun j ↦ .pullback r (a j), ?_, ⟨?_, ?_⟩, ?_⟩
    · have := C.finiteType
      have := CoordRing.finiteType (k := k) (b := i.b)
      have : Algebra.FiniteType (CoordRing k i.b) i.ring :=
        IsLocalization.finiteType_of_monoid_fg (.powers i.f) _
      have : Algebra.FiniteType k i.ring := .trans (S := CoordRing k i.b) ‹_› ‹_›
      exact .trans (S := i.ring) ‹_› inferInstance
    · refine fun R _ _ χ χ' h ↦ Algebra.TensorProduct.ext (i.isClassifying.algHom_ext fun _ ↦ ?_)
        (ha.algHom_ext fun j ↦ ?_)
      · simpa only [Fin.cons_zero, BundleClass.pullback_pullback] using h 0
      · replace h := h j.succ
        simp only [Fin.cons_succ, BundleClass.pullback_pullback] at h
        exact h
    · intro R R₀ _ _ _ _ f hf hnil m χ h
      obtain ⟨χ₁, h₁⟩ := i.isClassifying.exists_lift hf hnil (fun _ ↦ m 0) (χ.comp l) fun _ ↦ by
        simpa only [Fin.cons_zero, BundleClass.pullback_pullback] using h 0
      obtain ⟨χ₂, h₂⟩ := ha.exists_lift hf hnil (fun j ↦ m j.succ) (χ.comp r) fun j ↦ by
        simpa only [Fin.cons_succ, BundleClass.pullback_pullback] using h j.succ
      refine ⟨Algebra.TensorProduct.productMap χ₁ χ₂, Fin.cases ?_ fun j ↦ ?_⟩
      · rw [Fin.cons_zero, BundleClass.pullback_pullback, Algebra.TensorProduct.productMap_left]
        exact h₁ ()
      · rw [Fin.cons_succ, BundleClass.pullback_pullback, Algebra.TensorProduct.productMap_right]
        exact h₂ j
    · refine Fin.cases ?_ fun j ↦ ?_
      · rw [Fin.cons_zero, BundleClass.pullback_pullback, Algebra.TensorProduct.productMap_left]
        exact hw
      · rw [Fin.cons_succ, BundleClass.pullback_pullback, Algebra.TensorProduct.productMap_right]
        exact hz j

namespace IsClassifying

variable {ι : Type*} {a : ι → C.BundleClass B} (ha : IsClassifying a)
include ha

/-- Deformations of pullbacks are pullbacks along deformations. -/
theorem exists_comp_eq {R R₀ : Type u} [CommRing R] [Algebra k R] [CommRing R₀] [Algebra k R₀]
    {f : R →ₐ[k] R₀} (hf : Function.Surjective f) (hnil : RingHom.ker f ≤ nilradical R)
    (m : ι → C.BundleClass R) {χ : B →ₐ[k] R₀}
    (h : ∀ i, BundleClass.pullback f (m i) = .pullback χ (a i)) :
    ∃ χ' : B →ₐ[k] R, f.comp χ' = χ ∧ ∀ i, m i = .pullback χ' (a i) := by
  obtain ⟨χ', h'⟩ := ha.exists_lift hf hnil m χ h
  exact ⟨χ', ha.algHom_ext fun i ↦ by rw [← BundleClass.pullback_pullback, ← h', h], h'⟩

/-- **The base of a classifying family is formally smooth.** -/
theorem formallySmooth : Algebra.FormallySmooth k B := by
  refine Algebra.FormallySmooth.of_comp_surjective fun R _ _ I hI χ ↦ ?_
  have hnil : RingHom.ker (Ideal.Quotient.mkₐ k I) ≤ nilradical R := fun x hx ↦ by
    replace hx : x ∈ I := Ideal.Quotient.eq_zero_iff_mem.1 hx
    exact mem_nilradical.2 ⟨2, Ideal.mem_bot.1 (hI ▸ Ideal.pow_mem_pow hx 2)⟩
  have hm (i) : ∃ m : C.BundleClass R,
      BundleClass.pullback (Ideal.Quotient.mkₐ k I) m = .pullback χ (a i) := by
    obtain ⟨L₀, h₀⟩ := BundleClass.mk_surjective (BundleClass.pullback χ (a i))
    obtain ⟨L, g, g₀, g₁, h⟩ := Bundle.exists_lift_baseChange (R' := R)
      Ideal.Quotient.mk_surjective hnil L₀
    exact ⟨.mk L, (BundleClass.mk_eq_mk_iff.2 ⟨⟨.ofBijective g.map₀ g₀, .ofBijective g.map₁ g₁,
      .ofBijective g.map h, g.map_ι₀, g.map_ι₁⟩⟩).trans h₀⟩
  choose m hm using hm
  obtain ⟨χ', h, -⟩ := ha.exists_comp_eq Ideal.Quotient.mk_surjective hnil m hm
  exact ⟨χ', h⟩

/-- Classifying families restrict to basic opens. -/
theorem of_isStandardOpenImmersion {l : B →ₐ[k] R₁} (hl : l.toRingHom.IsStandardOpenImmersion) :
    IsClassifying fun i ↦ BundleClass.pullback l (a i) := by
  let := l.toRingHom.toAlgebra
  have : IsScalarTower k B R₁ := .of_algebraMap_eq fun a ↦ (l.commutes a).symm
  obtain ⟨g, _⟩ := hl
  refine ⟨fun R _ _ χ χ' h ↦ ?_, fun R R₀ _ _ _ _ f hf hnil m χ h ↦ ?_⟩
  · simp only [BundleClass.pullback_pullback] at h
    exact IsLocalization.algHom_ext (.powers g) (ha.algHom_ext h)
  · simp only [BundleClass.pullback_pullback] at h
    obtain ⟨χ', hχ, h'⟩ := ha.exists_comp_eq hf hnil m h
    have hu : IsUnit (χ' g) := by
      have h₁ : IsUnit (f (χ' g)) := by
        rw [← AlgHom.comp_apply, hχ]
        exact (IsLocalization.Away.algebraMap_isUnit g).map χ
      obtain ⟨v, hv⟩ := hf ↑h₁.unit⁻¹
      have hn : IsNilpotent (χ' g * v - 1) := mem_nilradical.1 <| hnil <| by
        rw [RingHom.mem_ker, map_sub, map_mul, hv, map_one, IsUnit.mul_val_inv, sub_self]
      exact isUnit_of_mul_isUnit_left (y := v) (by simpa using hn.isUnit_add_one)
    have hψ : (IsLocalization.Away.liftAlgHom g hu : R₁ →ₐ[k] R).comp l = χ' :=
      AlgHom.ext (IsLocalization.Away.lift_eq g hu)
    exact ⟨_, fun i ↦ by rw [BundleClass.pullback_pullback, hψ, h']⟩

end IsClassifying

end ClassicalLanglands.Picard.TwoChartCurve
