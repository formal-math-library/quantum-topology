import Canon.Lemmas.ClassicalLanglands.Picard.EtalePoints
import Canon.Lemmas.ClassicalLanglands.Picard.Functor.Classifying
import Canon.Lemmas.ClassicalLanglands.Picard.OneCurve.GeneralPoints

/-!
# Families of line bundles given by moving points

Near each value of the parameters, a family of line bundles on a curve is, after an étale change of
the parameters, a fixed line bundle with the sum of as many moving points as the genus.

## Main definition

* `ClassicalLanglands.Picard.TwoChartCurve.IsGeneral`: disjoint points with a table in a generating
  locus.

## Main results

* `TwoChartCurve.exists_isGeneral_injective`: general points exist.
* `TwoChartCurve.exists_etale_forall_eq_prod_ofPoint`: **families of line bundles are given by
  moving points**.
-/

noncomputable section

universe u

namespace ClassicalLanglands.Picard

variable {k : Type u} [Field k]

section Table

variable {A : Type u} [CommRing A] [Algebra k A] {ι : Type u} [Fintype ι] [DecidableEq ι]
  {b : ι → A} {R : Type u} [CommRing R] [Algebra k R] {φ ψ : CoordTable (k := k) b R}
  {x : ι → A →ₐ[k] R}

/-- The table of the functions at disjoint points is determined by the points. -/
theorem CoordTable.IsAt.unique (h : φ.IsAt x) (h' : ψ.IsAt x) : φ = ψ := by
  refine CoordTable.ext (LinearMap.ext fun a ↦
    Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 h.isUnit_det) ?_)
  have key {χ : CoordTable (k := k) b R} (h : χ.IsAt x) :
      (Matrix.of fun i l ↦ x i (b l)).mulVec (χ.toLinearMap a) = fun i ↦ x i a :=
    funext fun i ↦ (Finset.sum_congr rfl fun l _ ↦ mul_comm _ _).trans (h.sum_eq a i)
  exact (key h).trans (key h').symm

/-- Disjoint points are different. -/
theorem CoordTable.IsAt.injective [Nontrivial R] (h : φ.IsAt x) : Function.Injective x :=
  fun _ _ hij ↦ by_contra fun hne ↦ h.isUnit_det.ne_zero <|
    Matrix.det_zero_of_row_eq hne (funext fun l ↦ DFunLike.congr_fun hij (b l))

end Table

namespace TwoChartCurve

variable [IsAlgClosed k] {C : TwoChartCurve k} {R R' : Type u} [CommRing R] [Algebra k R]
  [CommRing R'] [Algebra k R']

/-- The pullback of the class of a point. -/
theorem BundleClass.pullback_ofPoint (χ : R →ₐ[k] R') (x : C.A →ₐ[k] R) :
    pullback χ (ofPoint C (.inl (x.comp C.i₁))) = ofPoint C (.inl ((χ.comp x).comp C.i₁)) := by
  let := χ.toRingHom.toAlgebra
  have : IsScalarTower k R R' := .of_algebraMap_eq fun a ↦ (χ.commutes a).symm
  exact baseChange_ofPoint R' _

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- The line bundle of the table of disjoint points is that of their sum. -/
theorem mk_divisorBundle_of_isAt {b : ι → C.A} {φ : CoordTable (k := k) b R} {x : ι → C.A →ₐ[k] R}
    (h : φ.IsAt x) :
    BundleClass.mk (divisorBundle φ) = ∏ i, .ofPoint C (.inl ((x i).comp C.i₁)) := by
  obtain ⟨L, c, hc, hL, ht⟩ := exists_isDivisorSection_of_points x h.isUnit_det
  obtain ⟨e, -⟩ := hc.exists_iso_divisorBundle
  rw [← hL, BundleClass.mk_eq_mk_iff, h.unique ht]
  exact ⟨e.symm⟩

variable (C) in
/-- Disjoint points are *general* if their functions are a member of a generating locus: near them,
effective divisors are determined by their classes. -/
def IsGeneral (x : ι → C.A →ₐ[k] k) : Prop :=
  ∃ (b : ι → C.A) (f : CoordRing k b) (φ : CoordTable (k := k) b k),
    IsGeneratingLocus f ∧ IsUnit (CoordRing.lift φ f) ∧ φ.IsAt x

variable (C) in
/-- There are finitely many disjoint families of general points, each as many as the genus. -/
theorem exists_isGeneral_injective (n : ℕ) :
    ∃ x : Fin n → ULift.{u} (Fin (Bundle.trivial C k).h1) → C.A →ₐ[k] k,
      (∀ i, IsGeneral C (x i)) ∧ Function.Injective fun p : _ × _ ↦ x p.1 p.2 := by
  obtain ⟨x, hx, h⟩ := exists_seq_of_forall_finset_exists (IsGeneral C)
    (fun x y : ULift.{u} (Fin (Bundle.trivial C k).h1) → C.A →ₐ[k] k ↦ ∀ i j, x i ≠ y j)
    fun s _ ↦ by
      obtain ⟨b, f, φ, y, hf, hφ, hy, hs⟩ := exists_isGeneratingLocus_isAt C
        (⋃ x ∈ s, Set.range x) (s.finite_toSet.biUnion fun x _ ↦ Set.finite_range x)
      exact ⟨y, ⟨b, f, φ, hf, hφ, hy⟩, fun x hx i j hij ↦
        hs j (Set.mem_biUnion hx ⟨i, hij⟩)⟩
  refine ⟨fun i ↦ x i, fun i ↦ hx i, fun p q hpq ↦ ?_⟩
  obtain hlt | heq | hlt := lt_trichotomy p.1 q.1
  · exact (h _ _ hlt _ _ hpq).elim
  · obtain ⟨b, f, φ, -, -, hp⟩ := hx p.1
    exact Prod.ext heq (hp.injective (hpq.trans (by rw [heq])))
  · exact (h _ _ hlt _ _ hpq.symm).elim

/-- The pullback of the bundle of a table in a generating locus. -/
theorem pullback_mk_divisorBundle {b : ι → C.A} {f : CoordRing k b} (hf : IsGeneratingLocus f)
    {φ : CoordTable (k := k) b R} (hφ : IsUnit (CoordRing.lift φ f)) (χ : R →ₐ[k] R') :
    BundleClass.pullback χ (.mk (divisorBundle φ)) = .mk (divisorBundle (φ.map χ)) := by
  let := χ.toRingHom.toAlgebra
  have : IsScalarTower k R R' := .of_algebraMap_eq fun a ↦ (χ.commutes a).symm
  exact BundleClass.mk_eq_mk_iff.2 (exists_iso_divisorBundle_map R' (hf R φ hφ))

/-- **A family of line bundles is one of moving points** near a value of the parameters, up to a
fixed line bundle and an étale change of the parameters. -/
theorem IsGeneral.exists_etale {x₀ : ι → C.A →ₐ[k] k} (h : IsGeneral C x₀) (z : R →ₐ[k] k)
    (a : C.BundleClass R) :
    ∃ (T : Type u) (_ : CommRing T) (_ : Algebra k T) (f : R →ₐ[k] T) (z' : T →ₐ[k] k)
      (ξ : C.BundleClass k) (x : ι → C.A →ₐ[k] T), f.toRingHom.Etale ∧ z'.comp f = z ∧
        (∀ i, z'.comp (x i) = x₀ i) ∧
        BundleClass.pullback f a =
          .baseChange T ξ * ∏ i, .ofPoint C (.inl ((x i).comp C.i₁)) := by
  obtain ⟨b, f₀, φ₀, hf₀, hφ₀, h₀⟩ := h
  let ξ : C.BundleClass k := BundleClass.pullback z a / BundleClass.mk (divisorBundle φ₀)
  have hξ : BundleClass.baseChange k ξ = ξ := by
    refine (map_div (BundleClass.pullback (.id k k)) _ _).trans
      (congrArg₂ _ (BundleClass.pullback_pullback z _ a) ?_)
    rw [mk_divisorBundle_of_isAt h₀, map_prod]
    exact Finset.prod_congr rfl fun i _ ↦ BundleClass.pullback_ofPoint (.id k k) (x₀ i)
  let := z.toRingHom.toAlgebra
  have : IsScalarTower k R k := .of_algebraMap_eq fun a ↦ (z.commutes a).symm
  obtain ⟨r, hr, φ, hφ, ha⟩ := inChartClass_near (R := R) (K := k) (a := a) (ξ := ξ) hf₀
    ⟨φ₀, hφ₀, by rw [hξ]; exact (mul_div_cancel _ _).symm⟩
  let l := IsScalarTower.toAlgHom k R (Localization.Away r)
  have hr : IsUnit (z r) := isUnit_iff_ne_zero.2 hr
  let z₁ : Localization.Away r →ₐ[k] k := IsLocalization.Away.liftAlgHom r hr
  have hz₁ : z₁.comp l = z := AlgHom.ext (IsLocalization.Away.lift_eq r hr)
  have key {T : Type u} [CommRing T] [Algebra k T] (χ : Localization.Away r →ₐ[k] T) :
      BundleClass.pullback (χ.comp l) a =
        .mk (divisorBundle (φ.map χ)) * .baseChange T ξ := by
    rw [← BundleClass.pullback_baseChange, ha, map_mul, pullback_mk_divisorBundle hf₀ hφ,
      BundleClass.pullback_constant]
  have hφz : φ.map z₁ = φ₀ := by
    refine table_unique_class hf₀ (ξ := ξ) ?_ hφ₀ ?_
    · rw [coordRing_lift_map]
      exact hφ.map z₁
    · rw [← key, hz₁, hξ]
      exact (mul_div_cancel _ _).symm
  obtain ⟨T, _, _, f, z', x, hf, hz', hx, hx₀⟩ := (hφz ▸ h₀ : (φ.map z₁).IsAt x₀).exists_etale
  refine ⟨T, inferInstance, inferInstance, f.comp l, z', ξ, x, ?_, ?_, hx₀, ?_⟩
  · exact RingHom.Etale.stableUnderComposition _ _
      (RingHom.etale_algebraMap.2 (.of_isLocalizationAway r)) hf
  · rw [← AlgHom.comp_assoc, hz', hz₁]
  · rw [key, mk_divisorBundle_of_isAt hx, mul_comm]

/-- **Finitely many families of line bundles are given by moving points** near a value of the
parameters, up to fixed line bundles and an étale change of the parameters. -/
theorem exists_etale_forall_eq_prod_ofPoint {n : ℕ} {x₀ : Fin n → ι → C.A →ₐ[k] k}
    (h : ∀ i, IsGeneral C (x₀ i)) (z : R →ₐ[k] k) (a : Fin n → C.BundleClass R) :
    ∃ (T : Type u) (_ : CommRing T) (_ : Algebra k T) (f : R →ₐ[k] T) (z' : T →ₐ[k] k)
      (ξ : Fin n → C.BundleClass k) (x : Fin n → ι → C.A →ₐ[k] T), f.toRingHom.Etale ∧
        z'.comp f = z ∧ (∀ i j, z'.comp (x i j) = x₀ i j) ∧ ∀ i, BundleClass.pullback f (a i) =
          .baseChange T (ξ i) * ∏ j, .ofPoint C (.inl ((x i j).comp C.i₁)) := by
  induction n generalizing R with
  | zero => exact ⟨R, inferInstance, inferInstance, .id k R, z, Fin.elim0, Fin.elim0,
      .of_bijective Function.bijective_id, rfl, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ n ih =>
    obtain ⟨T₁, _, _, f₁, z₁, ξ₁, x₁, hf₁, rfl, hx₁, h₁⟩ := (h 0).exists_etale z (a 0)
    obtain ⟨T, _, _, f, z', ξ, x, hf, rfl, hx, h'⟩ :=
      ih (fun i ↦ h i.succ) z₁ fun i ↦ .pullback f₁ (a i.succ)
    refine ⟨T, inferInstance, inferInstance, f.comp f₁, z', Fin.cons ξ₁ ξ,
      Fin.cons (fun j ↦ f.comp (x₁ j)) x, RingHom.Etale.stableUnderComposition _ _ hf₁ hf, rfl,
      Fin.cases hx₁ hx, Fin.cases ?_ fun i ↦ ?_⟩
    · rw [← BundleClass.pullback_pullback, h₁, map_mul, map_prod, BundleClass.pullback_constant]
      simp_rw [BundleClass.pullback_ofPoint]
      rfl
    · rw [← BundleClass.pullback_pullback]
      exact h' i

end TwoChartCurve

end ClassicalLanglands.Picard
