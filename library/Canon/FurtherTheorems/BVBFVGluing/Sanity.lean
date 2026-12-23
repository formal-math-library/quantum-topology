/-
Tests for BF-like theories on glued manifolds.
-/
import Canon.FieldTheory.BVBFV.InteractingTheory.Sanity
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.ConsequentExistence
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.GluedCharge
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.IntervalGluing
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.OffSeam
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.RedshirtCharge
import Canon.Lemmas.FurtherNotions.BVBFV.ResidualFunctions
import Canon.FurtherTheorems.BVBFVGluing
import Canon.Models.FurtherTheorems.BVBFVGluing.Trivial

/-!
# Tests for BF-like theories on glued manifolds

A manifold is glued from two pieces along a part of their boundaries.  The tests compute the fields
and the propagator of a consequent gauge fixing: on general pieces their restrictions and charges,
on two intervals their values, on a piece and the empty manifold the forms of the piece.
-/

noncomputable section

namespace FurtherTheorems.BVBFVGluing.Sanity

open scoped Manifold ContDiff
open Module Set BVBFV Manifold

set_option maxSynthPendingDepth 3

/-! ### Integrals over one factor -/

section Fibre

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type} [TopologicalSpace X] [ChartedSpace H X] {n q : ℕ}
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin n)) S]
  [IsManifold (𝓡 n) ∞ S] [T2Space S] [CompactSpace S]

/-- The integral over the slice at a point of `X`. -/
theorem fibreIntegral_eq_slice (o : Manifold.Orientation (𝓡 n) S)
    (Θ : (p : X × S) → TangentSpace (I.prod (𝓡 n)) p [⋀^Fin (n + q)]→L[ℝ] ℝ) (x : X)
    (u : Fin q → TangentSpace I x) : fibreIntegral I o Θ x u =
      (-1) ^ (n * q) * integral (𝓡 n) o (sliceRight Θ (Nat.add_comm q n) x u) :=
  congrArg (fun θ => (-1 : ℝ) ^ (n * q) * integral (𝓡 n) o θ)
    (iteratedCurryLeft_eq_sliceRight Θ x u)

/-- **The integral of a product** of a form on `S` and a form on `X`, in this order. -/
theorem fibreIntegral_product (o : Manifold.Orientation (𝓡 n) S)
    (β : (s : S) → TangentSpace (𝓡 n) s [⋀^Fin n]→L[ℝ] ℝ)
    (α : (x : X) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ) (x : X) (u : Fin q → TangentSpace I x) :
    fibreIntegral I o (wedgeForms (pullback (I.prod (𝓡 n)) (𝓡 n) Prod.snd β)
      (pullback (I.prod (𝓡 n)) I Prod.fst α)) x u = integral (𝓡 n) o β * α x u := by
  have h : (-1 : ℝ) ^ (n * q) * (-1) ^ (n * q) = 1 := by rw [← mul_pow]; norm_num
  rw [fibreIntegral_eq_slice, sliceRight_wedgeForms,
    integral_smul_top o finrank_euclideanSpace_fin.symm]
  linear_combination (integral (𝓡 n) o β * α x u) * h

/-- The integral of the product of a form with a function is the integral with a weight. -/
theorem fibreIntegral_function (o : Manifold.Orientation (𝓡 n) S)
    (A : (p : X × S) → TangentSpace (I.prod (𝓡 n)) p [⋀^Fin n]→L[ℝ] ℝ)
    (f : (p : X × S) → TangentSpace (I.prod (𝓡 n)) p [⋀^Fin 0]→L[ℝ] ℝ) (x : X)
    (u : Fin 0 → TangentSpace I x) : fibreIntegral I o (wedgeForms A f) x u =
      integral (𝓡 n) o fun s =>
        f (x, s) ![] • pullback (𝓡 n) (I.prod (𝓡 n)) (fun s => (x, s)) A s := by
  rw [fibreIntegral_eq_slice, sliceRight_wedgeForms_function, mul_zero, pow_zero, one_mul]

end Fibre

section Gluing

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P) (g₁ : GaugeFixing P₁)
  (g₂ : GaugeFixing P₂)

/-! ### Existence -/

/-- **Gauge fixings of the pieces have a consequent gauge fixing.** -/
theorem exists_consequentGaugeFixing : Nonempty (ConsequentGaugeFixing G g₁ g₂) := by
  obtain ⟨c₁⟩ := QuantisationTheory.BVBFV.nonempty_residualBases g₁
  obtain ⟨c₂⟩ := QuantisationTheory.BVBFV.nonempty_residualBases g₂
  exact nonempty_consequentGaugeFixing G c₁ c₂

/-- **Every two residual fields and the propagators can be glued**, with one result off the seam. -/
theorem exists_glued {p q : ℕ} (a₁ : P₁.cohomologyA p) (a₂ : P₂.cohomologyA p)
    (b₁ : P₁.cohomologyB q) (b₂ : P₂.cohomologyB q) :
    (∃ χ, IsGluedFieldA G g₁ g₂ a₁ a₂ χ ∧
      ∀ χ', IsGluedFieldA G g₁ g₂ a₁ a₂ χ' → ∀ z ∉ range G.seam, χ' z = χ z) ∧
    (∃ χ, IsGluedFieldB G g₁ g₂ b₁ b₂ χ ∧
      ∀ χ', IsGluedFieldB G g₁ g₂ b₁ b₂ χ' → ∀ z ∉ range G.seam, χ' z = χ z) ∧
    ∃ η, IsGluedPropagator G g₁ g₂ η ∧ ∀ η', IsGluedPropagator G g₁ g₂ η' →
      ∀ z ∉ range G.seam, ∀ z' ∉ range G.seam, η' (z, z') = η (z, z') := by
  obtain ⟨c₁⟩ := QuantisationTheory.BVBFV.nonempty_residualBases g₁
  obtain ⟨c₂⟩ := QuantisationTheory.BVBFV.nonempty_residualBases g₂
  obtain ⟨chi, chiDual, eta, hJ⟩ := QuantisationTheory.BVBFV.exists_isJoinedForms G c₁ c₂
  exact ⟨⟨_, isGluedFieldA_combination hJ a₁ a₂, fun χ' h z hz =>
      h.eq_offSeam (isGluedFieldA_combination hJ a₁ a₂) hz⟩,
    ⟨_, isGluedFieldB_combination hJ b₁ b₂, fun χ' h z hz =>
      h.eq_offSeam (isGluedFieldB_combination hJ b₁ b₂) hz⟩,
    ⟨eta, isGluedPropagator_joined hJ, fun η' h z hz z' hz' =>
      h.eq_offSeam (isGluedPropagator_joined hJ) hz hz'⟩⟩

/-! ### Representatives on the pieces where they are restricted -/

variable {G g₁ g₂} in
/-- **Residual fields are restricted**: the representative of an `a` is on the first piece that of
its restriction, and the representative of a `b` is so on the second. -/
theorem rep_restriction (k : ConsequentGaugeFixing G g₁ g₂) {p : ℕ} :
    (∀ (α : P.closedA p) (α₁ : P₁.closedA p),
      α₁.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α.1.1 →
      ∀ x, G.fold (Sum.inl x) ∉ range G.seam →
        pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) (k.repA p (P.classA p α)) x =
          (g₁.repA p (P₁.classA p α₁)).1.1 x) ∧
    ∀ (β : P.closedB p) (β₂ : P₂.closedB p),
      β₂.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) β.1.1 →
      ∀ x, G.fold (Sum.inr x) ∉ range G.seam →
        pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) (k.repB p (P.classB p β)) x =
          (g₂.repB p (P₂.classB p β₂)).1.1 x := by
  obtain ⟨b₁, b₂, b, -, -, -, hΦ⟩ := k.isCompatible
  refine ⟨fun α α₁ h x hx => ?_, fun β β₂ h x hx => ?_⟩
  · rw [← (hΦ.2.2.2.1 p α α₁ h).1]
    exact (k.isGluedFieldA_repA p (P.classA p α)).1 x hx
  · rw [← (hΦ.2.2.2.2 p β β₂ h).1]
    exact (k.isGluedFieldB_repB p (P.classB p β)).1 x hx

variable {G g₁ g₂} in
/-- **Residual fields that are functions** keep their values there. -/
theorem rep_function (k : ConsequentGaugeFixing G g₁ g₂) :
    (∀ (α : P.closedA 0) x, G.fold (Sum.inl x) ∉ range G.seam →
      k.repA 0 (P.classA 0 α) (G.fold (Sum.inl x)) = α.1.1 (G.fold (Sum.inl x))) ∧
    ∀ (β : P.closedB 0) x, G.fold (Sum.inr x) ∉ range G.seam →
      k.repB 0 (P.classB 0 β) (G.fold (Sum.inr x)) = β.1.1 (G.fold (Sum.inr x)) := by
  refine ⟨fun α x hx => ?_, fun β x hx => ?_⟩
  · obtain ⟨res, -, h, -⟩ := G.exists_restrictionA 0
    refine G.eq_of_pullback_inl (((rep_restriction k).1 α (res α) (h α) x hx).trans ?_)
    rw [FurtherNotions.BVBFV.repA_zero, h]
  · obtain ⟨res, -, h, -⟩ := G.exists_restrictionB 0
    refine G.eq_of_pullback_inr (((rep_restriction k).2 β (res β) (h β) x hx).trans ?_)
    rw [FurtherNotions.BVBFV.repB_zero, h]

/-! ### The constant one across the seam -/

/-- **The constant one continues as the constant one** to a second piece that is in the
`A`-representation on the seam and nowhere else. -/
theorem gluedFieldA_one (hs : P₂.aPart ⊆ range G.seam₂) [Subsingleton (P₂.cohomologyA 0)]
    {a : P₁.cohomologyA 0} (ha : ∀ y, (g₁.repA 0 a).1.1 y ![] = 1) {χ : Form P 0}
    (hχ : IsGluedFieldA G g₁ g₂ a 0 χ) {x : P₂.M} (hx : (𝓡∂ (n + 1)).IsInteriorPoint x) :
    χ (G.fold (Sum.inr x)) ![] = 1 := by
  have h := hχ.2 x (G.fold_inr_notMem hx) ![]
  rw [map_zero, fibreIntegral_eq_slice] at h
  refine (pullback_function (G.fold ∘ Sum.inr) χ x).symm.trans (h.trans ((zero_add _).trans
    ((congrArg (fun t => (-1) ^ n * ((-1) ^ (n * 0) * t))
      (G.integral_extensionA_one g₂ hs ha hx _)).trans ?_)))
  rw [mul_zero, pow_zero, one_mul, ← mul_pow]
  norm_num

/-- **The constant one continues as the constant one** to a first piece that is in the
`B`-representation on the seam and nowhere else. -/
theorem gluedFieldB_one (hs : P₁.bPart ⊆ range G.seam₁) [Subsingleton (P₁.cohomologyB 0)]
    {b : P₂.cohomologyB 0} (hb : ∀ x, (g₂.repB 0 b).1.1 x ![] = 1) {χ : Form P 0}
    (hχ : IsGluedFieldB G g₁ g₂ 0 b χ) {y : P₁.M} (hy : (𝓡∂ (n + 1)).IsInteriorPoint y) :
    χ (G.fold (Sum.inl y)) ![] = 1 := by
  have h := hχ.2 y (G.fold_inl_notMem hy) ![]
  rw [map_zero, fibreIntegral_eq_slice] at h
  refine (pullback_function (G.fold ∘ Sum.inl) χ y).symm.trans (h.trans ((zero_add _).trans
    ((congrArg ((-1) ^ (n * 0) * ·) (G.integral_extensionB_one g₁ hs hb hy _)).trans ?_)))
  rw [mul_zero, pow_zero, one_mul]

/-! ### The charge of the glued propagator -/

/-- **The glued propagator has the charge of a propagator.** -/
theorem gluedPropagator_charge (hs : P₂.aPart ⊆ range G.seam₂) [Subsingleton (P₁.cohomologyA 0)]
    [Subsingleton (P₂.cohomologyA 0)] {η : P.PairForm n} (hη : IsGluedPropagator G g₁ g₂ η)
    {x : P₂.M} (hx : (𝓡∂ (n + 1)).IsInteriorPoint x)
    {θ : (y : P₁.N) → TangentSpace (𝓡 n) y [⋀^Fin n]→L[ℝ] ℝ}
    (hθ : ∀ y ∈ P₁.aPart, θ y = pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (fun y => (G.fold (Sum.inr x), G.fold (Sum.inl (P₁.incl y)))) η y)
    (hθ' : ∀ y ∉ P₁.aPart, θ y = 0) :
    integral (𝓡 n) P₁.boundaryOrientation θ = (-1) ^ (n + 1) := by
  have h2 : (-1 : ℝ) ^ n * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
  have hodd : (-1 : ℝ) ^ (n * n) = (-1) ^ n := neg_one_pow_congr (by simp [Nat.even_mul])
  refine (G.integral_joined g₁ g₂ hs hx (c := (-1) ^ n * (-1) ^ (n * n)) (fun y hy u => ?_) hθ
    hθ').trans ?_
  · have h := hη.2.2.2 x (P₁.incl y) (G.fold_inr_notMem hx)
      (G.fold_inl_incl_notMem fun h => G.seam₁_spec.2.2.2.2 h hy) u
    rw [fibreIntegral_eq_slice] at h
    exact h.trans (mul_assoc _ _ _).symm
  · rw [hodd, h2, one_mul, pow_succ, mul_neg_one]

/-! ### The charge carried by the redshirts -/

/-- **The redshirts carry the charge of a propagator from the first piece to the second**, when the
first is connected with `∂₁M₁` empty and some `b` on the second has an integral over the seam. -/
theorem redshirts_charge [PreconnectedSpace P₁.M] {one : P₁.closedA 0}
    (hone : ∀ y, one.1.1 y ![] = 1) {b : P₂.cohomologyB n}
    (hb : seamProduct G g₁ g₂ b (P₁.classA 0 one) ≠ 0) :
    Nonempty (ConsequentGaugeFixing G g₁ g₂) ∧ ∀ (k : ConsequentGaugeFixing G g₁ g₂) (x : P₁.M),
      G.fold (Sum.inl x) ∉ range G.seam → ∀ θ : (y : P₂.N) → TangentSpace (𝓡 n) y [⋀^Fin n]→L[ℝ] ℝ,
      (∀ y ∈ P₂.aPart \ range G.seam₂, θ y = pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (fun y => (G.fold (Sum.inl x), G.fold (Sum.inr (P₂.incl y)))) k.propagator y) →
      (∀ y ∉ P₂.aPart \ range G.seam₂, θ y = 0) →
        integral (𝓡 n) P₂.boundaryOrientation θ = (-1) ^ (n + 1) := by
  refine ⟨exists_consequentGaugeFixing G g₁ g₂, fun k x hx θ hθ hθ' => ?_⟩
  obtain ⟨η, χ, χ', hη, hχ, hχ', hk⟩ := k.isGlued_propagator
  let _ := k.fintypeRedshirt
  have hs : ∀ {p q : ℕ} (b : P₂.cohomologyB q) (a : P₁.cohomologyA p),
      seamProduct G g₁ g₂ b a = G.classSeamPairing p q b a := fun b a =>
    (G.classSeamPairing_eq_integral g₁ g₂ b a).symm
  refine G.integral_redshirtForms g₁ g₂ hone k.redshirtA k.redshirtB
    (fun j => (hs _ _).symm.trans ((k.dual j j).1 rfl)) (b := b) (hs b _ ▸ hb) ?_
    (fun j => (hχ j).1 x hx) (fun j y hy => (hχ' j).1 (P₂.incl y) (G.fold_inr_incl_notMem hy.2))
    (c := fun j => -(-1) ^ (n * (k.deg j + 1))) (fun j hj => ?_) (fun y hy u => ?_) hθ hθ'
  · exact (hs _ _).symm.trans ((k.complete _ _).trans (Finset.sum_congr rfl fun j _ =>
      congrArg₂ (· * ·) (hs _ _) (hs _ _)))
  · rw [hj, zero_add, mul_one, pow_succ, mul_neg_one]
  · refine (hk _ u).trans ((congrArg₂ (· - ·) (DFunLike.congr_fun (hη.2.2.1 x (P₂.incl y) hx
      (G.fold_inr_incl_notMem hy.2)) u) rfl).trans ((zero_sub _).trans ?_))
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => (neg_mul _ _).symm

end Gluing

/-! ### Curves glued at a point -/

section Curves

variable {P₁ P₂ P : PolarisedManifold 0} {G : BoundaryGluing P₁ P₂ P} {s : G.S}
  (hs : ∀ β : (s : G.S) → TangentSpace (𝓡 0) s [⋀^Fin 0]→L[ℝ] ℝ,
    integral (𝓡 0) G.seamOrientation β = β s ![]) {g₁ : GaugeFixing P₁}
  {g₂ : GaugeFixing P₂}

include hs

/-- **Over a seam of one point** the extension of a function is its value there times the
propagator. -/
theorem gluedFieldA_point {a₁ : P₁.cohomologyA 0} {a₂ : P₂.cohomologyA 0} {χ : Form P 0}
    (h : IsGluedFieldA G g₁ g₂ a₁ a₂ χ) :
    (∀ x, G.fold (Sum.inl x) ∉ range G.seam →
      χ (G.fold (Sum.inl x)) ![] = (g₁.repA 0 a₁).1.1 x ![]) ∧
    ∀ x, G.fold (Sum.inr x) ∉ range G.seam → χ (G.fold (Sum.inr x)) ![] =
      (g₂.repA 0 a₂).1.1 x ![] + g₂.propagator (x, P₂.incl (G.seam₂ s)) ![] *
        (g₁.repA 0 a₁).1.1 (P₁.incl (G.seam₁ s)) ![] := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · refine Eq.trans ?_ (DFunLike.congr_fun (h.1 x hx) ![])
    exact (pullback_function (G.fold ∘ Sum.inl) χ x).symm
  · have h := h.2 x hx ![]
    rw [fibreIntegral_function, hs] at h
    refine Eq.trans ?_ (h.trans (congrArg (_ + ·) ?_))
    · exact (pullback_function (G.fold ∘ Sum.inr) χ x).symm
    · rw [pow_zero, one_mul]
      refine (mul_comm _ _).trans (congrArg₂ (· * ·) ?_ ?_)
      · exact (pullback_function _ _ _).trans (pullback_function _ _ _)
      · exact pullback_function _ _ _

/-- The same for a function of the second piece. -/
theorem gluedFieldB_point {b₁ : P₁.cohomologyB 0} {b₂ : P₂.cohomologyB 0} {χ : Form P 0}
    (h : IsGluedFieldB G g₁ g₂ b₁ b₂ χ) :
    (∀ x, G.fold (Sum.inr x) ∉ range G.seam →
      χ (G.fold (Sum.inr x)) ![] = (g₂.repB 0 b₂).1.1 x ![]) ∧
    ∀ y, G.fold (Sum.inl y) ∉ range G.seam → χ (G.fold (Sum.inl y)) ![] =
      (g₁.repB 0 b₁).1.1 y ![] + g₁.propagator (P₁.incl (G.seam₁ s), y) ![] *
        (g₂.repB 0 b₂).1.1 (P₂.incl (G.seam₂ s)) ![] := by
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · refine Eq.trans ?_ (DFunLike.congr_fun (h.1 x hx) ![])
    exact (pullback_function (G.fold ∘ Sum.inr) χ x).symm
  · have h := h.2 y hy ![]
    rw [fibreIntegral_function, hs] at h
    refine Eq.trans ?_ (h.trans (congrArg (_ + ·) ?_))
    · exact (pullback_function (G.fold ∘ Sum.inl) χ y).symm
    · refine (mul_comm _ _).trans (congrArg₂ (· * ·) ?_ ?_)
      · exact (pullback_function _ _ _).trans (pullback_function _ _ _)
      · exact pullback_function _ _ _

/-- **Over a seam of one point** the propagator from the second piece to the first is a product. -/
theorem gluedPropagator_point {η : P.PairForm 0} (h : IsGluedPropagator G g₁ g₂ η) :
    (∀ x y, G.fold (Sum.inl x) ∉ range G.seam → G.fold (Sum.inl y) ∉ range G.seam →
      η (G.fold (Sum.inl x), G.fold (Sum.inl y)) ![] = g₁.propagator (x, y) ![]) ∧
    (∀ x y, G.fold (Sum.inr x) ∉ range G.seam → G.fold (Sum.inr y) ∉ range G.seam →
      η (G.fold (Sum.inr x), G.fold (Sum.inr y)) ![] = g₂.propagator (x, y) ![]) ∧
    (∀ x y, G.fold (Sum.inl x) ∉ range G.seam → G.fold (Sum.inr y) ∉ range G.seam →
      η (G.fold (Sum.inl x), G.fold (Sum.inr y)) ![] = 0) ∧
    ∀ x y, G.fold (Sum.inr x) ∉ range G.seam → G.fold (Sum.inl y) ∉ range G.seam →
      η (G.fold (Sum.inr x), G.fold (Sum.inl y)) ![] = g₂.propagator (x, P₂.incl (G.seam₂ s)) ![] *
        g₁.propagator (P₁.incl (G.seam₁ s), y) ![] := by
  refine ⟨fun x y hx hy => ?_, fun x y hx hy => ?_, fun x y hx hy => ?_, fun x y hx hy => ?_⟩
  · refine Eq.trans ?_ (DFunLike.congr_fun (h.1 x y hx hy) ![])
    exact (pullback_function (Prod.map (G.fold ∘ Sum.inl) (G.fold ∘ Sum.inl)) η (x, y)).symm
  · refine Eq.trans ?_ (DFunLike.congr_fun (h.2.1 x y hx hy) ![])
    exact (pullback_function (Prod.map (G.fold ∘ Sum.inr) (G.fold ∘ Sum.inr)) η (x, y)).symm
  · exact DFunLike.congr_fun (h.2.2.1 x y hx hy) ![]
  · have h := h.2.2.2 x y hx hy ![]
    rw [fibreIntegral_function, hs] at h
    refine Eq.trans ?_ (h.trans ?_)
    · exact (pullback_function (Prod.map (G.fold ∘ Sum.inr) (G.fold ∘ Sum.inl)) η (x, y)).symm
    · rw [pow_zero, one_mul]
      refine (mul_comm _ _).trans (congrArg₂ (· * ·) ?_ ?_)
      · exact (pullback_function _ _ _).trans (pullback_function _ _ _)
      · exact pullback_function _ _ _

/-- The product on the seam of two functions. -/
theorem seamProduct_point (b : P₂.cohomologyB 0) (a : P₁.cohomologyA 0) : seamProduct G g₁ g₂ b a =
    (g₂.repB 0 b).1.1 (P₂.incl (G.seam₂ s)) ![] * (g₁.repA 0 a).1.1 (P₁.incl (G.seam₁ s)) ![] := by
  refine (hs _).trans ((LocalCohomology.wedgeAt_degree_zero (E := EuclideanSpace ℝ (Fin 0)) _ _
    _).trans (congrArg₂ (· * ·) ?_ ?_))
  · exact congrArg ((g₂.repB 0 b).1.1 (P₂.incl (G.seam₂ s))) (Subsingleton.elim _ _)
  · exact congrArg ((g₁.repA 0 a).1.1 (P₁.incl (G.seam₁ s))) (Subsingleton.elim _ _)

/-- A residual function of a connected first piece is continued like its value times one. -/
theorem gluedFieldA_value [PreconnectedSpace P₁.M] {one : P₁.closedA 0}
    (h₁ : ∀ x, one.1.1 x ![] = 1) {χ : Form P 0}
    (hχ : IsGluedFieldA G g₁ g₂ (P₁.classA 0 one) 0 χ) {a : P₁.cohomologyA 0}
    {ψ : Form P 0} (hψ : IsGluedFieldA G g₁ g₂ a 0 ψ) {z : P.M} (hz : z ∉ range G.seam) :
    ψ z ![] = (g₁.repA 0 a).1.1 (P₁.incl (G.seam₁ s)) ![] * χ z ![] := by
  have hv := gluedFieldA_point hs hψ
  have hv' := gluedFieldA_point hs hχ
  rw [FurtherNotions.BVBFV.repA_zero] at hv'
  obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := exists_fold_eq (G := G) z
  · rw [hv.1 x hz, hv'.1 x hz, h₁, mul_one]
    exact eq_of_extDeriv_eq_zero (g₁.repA 0 a).1.2.1 (LinearMap.mem_ker.1 (g₁.repA 0 a).2) _ _
  · have h0 : (g₂.repA 0 0).1.1 x ![] = 0 := by rw [map_zero]; rfl
    refine (hv.2 x hz).trans (Eq.trans ?_ (congrArg (_ * ·) (hv'.2 x hz)).symm)
    linear_combination (1 - (g₁.repA 0 a).1.1 (P₁.incl (G.seam₁ s)) ![]) * h0 -
      (g₁.repA 0 a).1.1 (P₁.incl (G.seam₁ s)) ![] *
        g₂.propagator (x, P₂.incl (G.seam₂ s)) ![] * h₁ (P₁.incl (G.seam₁ s))

/-- A residual function of a connected second piece is continued like its value times one. -/
theorem gluedFieldB_value [PreconnectedSpace P₂.M] {one : P₂.closedB 0}
    (h₂ : ∀ x, one.1.1 x ![] = 1) {χ : Form P 0}
    (hχ : IsGluedFieldB G g₁ g₂ 0 (P₂.classB 0 one) χ) {b : P₂.cohomologyB 0}
    {ψ : Form P 0} (hψ : IsGluedFieldB G g₁ g₂ 0 b ψ) {z : P.M} (hz : z ∉ range G.seam) :
    ψ z ![] = (g₂.repB 0 b).1.1 (P₂.incl (G.seam₂ s)) ![] * χ z ![] := by
  have hv := gluedFieldB_point hs hψ
  have hv' := gluedFieldB_point hs hχ
  rw [FurtherNotions.BVBFV.repB_zero] at hv'
  obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := exists_fold_eq (G := G) z
  · have h0 : (g₁.repB 0 0).1.1 x ![] = 0 := by rw [map_zero]; rfl
    refine (hv.2 x hz).trans (Eq.trans ?_ (congrArg (_ * ·) (hv'.2 x hz)).symm)
    linear_combination (1 - (g₂.repB 0 b).1.1 (P₂.incl (G.seam₂ s)) ![]) * h0 -
      (g₂.repB 0 b).1.1 (P₂.incl (G.seam₂ s)) ![] *
        g₁.propagator (P₁.incl (G.seam₁ s), x) ![] * h₂ (P₂.incl (G.seam₂ s))
  · rw [hv.1 x hz, hv'.1 x hz, h₂, mul_one]
    exact eq_of_extDeriv_eq_zero (g₂.repB 0 b).1.2.1 (LinearMap.mem_ker.1 (g₂.repB 0 b).2) _ _

/-- The products of the redshirts are one product. -/
theorem propagator_eq_sub [PreconnectedSpace P₁.M] [PreconnectedSpace P₂.M] {one₁ : P₁.closedA 0}
    (h₁ : ∀ x, one₁.1.1 x ![] = 1) {one₂ : P₂.closedB 0} (h₂ : ∀ x, one₂.1.1 x ![] = 1)
    (k : ConsequentGaugeFixing G g₁ g₂) {η : P.PairForm 0} (hη : IsGluedPropagator G g₁ g₂ η)
    {χ χ' : Form P 0} (hχ : IsGluedFieldA G g₁ g₂ (P₁.classA 0 one₁) 0 χ)
    (hχ' : IsGluedFieldB G g₁ g₂ 0 (P₂.classB 0 one₂) χ') {z w : P.M} (hz : z ∉ range G.seam)
    (hw : w ∉ range G.seam) :
    k.propagator (z, w) ![] = η (z, w) ![] - χ z ![] * χ' w ![] := by
  have hdeg : k.deg = fun _ => 0 := funext fun j => Nat.le_zero.1 (deg_redshirt_le j)
  obtain ⟨_, _, J, deg, e, f, _, hcomplete, _, _, _, _, _, _, propagator, η', ψ, ψ', hη', hψ, hψ',
    hk⟩ := k
  obtain rfl : deg = fun _ => 0 := hdeg
  refine (hk _ _).trans ?_
  rw [hη'.eq_offSeam hη hz hw]
  refine congrArg (_ - ·) ?_
  have ha : (g₁.repA 0 (P₁.classA 0 one₁)).1.1 (P₁.incl (G.seam₁ s)) ![] = 1 := by
    rw [FurtherNotions.BVBFV.repA_zero]
    exact h₁ _
  have hb : (g₂.repB 0 (P₂.classB 0 one₂)).1.1 (P₂.incl (G.seam₂ s)) ![] = 1 := by
    rw [FurtherNotions.BVBFV.repB_zero]
    exact h₂ _
  have h : seamProduct G g₁ g₂ (P₂.classB 0 one₂) (P₁.classA 0 one₁) = 1 :=
    (seamProduct_point hs _ _).trans ((congrArg₂ (· * ·) hb ha).trans (one_mul 1))
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) ((Finset.sum_mul _ _ _).symm.trans
    ((congrArg (· * (χ z ![] * χ' w ![])) ((hcomplete _ _).symm.trans h)).trans (one_mul _)))
  have hA := gluedFieldA_value hs h₁ hχ (hψ j) hz
  have hB := gluedFieldB_value hs h₂ hχ' (hψ' j) hw
  have h₃ := (seamProduct_point hs (g₁ := g₁) (P₂.classB 0 one₂) (e j)).trans
    (congrArg (· * _) hb)
  have h₄ := (seamProduct_point hs (g₂ := g₂) (f j) (P₁.classA 0 one₁)).trans
    (congrArg (_ * ·) ha)
  refine Eq.trans ?_ (congrArg₂ (fun r t => r * t * (χ z ![] * χ' w ![])) h₃ h₄).symm
  refine (congrArg (_ * ·) ((crossValue_functions _ _ _).trans (congrArg₂ (· * ·) hA hB))).trans ?_
  ring

/-- **The redshirts of two connected curves** glued at a point, with no `A`-end on the first and no
`B`-end on the second: the glued propagator. -/
theorem propagator_point [PreconnectedSpace P₁.M] [PreconnectedSpace P₂.M] {one₁ : P₁.closedA 0}
    (h₁ : ∀ x, one₁.1.1 x ![] = 1) {one₂ : P₂.closedB 0} (h₂ : ∀ x, one₂.1.1 x ![] = 1)
    (k : ConsequentGaugeFixing G g₁ g₂) :
    (∀ x y, G.fold (Sum.inl x) ∉ range G.seam → G.fold (Sum.inl y) ∉ range G.seam →
      k.propagator (G.fold (Sum.inl x), G.fold (Sum.inl y)) ![] =
        g₁.propagator (x, y) ![] - g₁.propagator (P₁.incl (G.seam₁ s), y) ![]) ∧
    (∀ x y, G.fold (Sum.inr x) ∉ range G.seam → G.fold (Sum.inr y) ∉ range G.seam →
      k.propagator (G.fold (Sum.inr x), G.fold (Sum.inr y)) ![] =
        g₂.propagator (x, y) ![] - g₂.propagator (x, P₂.incl (G.seam₂ s)) ![]) ∧
    (∀ x y, G.fold (Sum.inl x) ∉ range G.seam → G.fold (Sum.inr y) ∉ range G.seam →
      k.propagator (G.fold (Sum.inl x), G.fold (Sum.inr y)) ![] = -1) ∧
    ∀ x y, G.fold (Sum.inr x) ∉ range G.seam → G.fold (Sum.inl y) ∉ range G.seam →
      k.propagator (G.fold (Sum.inr x), G.fold (Sum.inl y)) ![] = 0 := by
  obtain ⟨⟨χ, hχ, -⟩, ⟨χ', hχ', -⟩, η, hη, -⟩ :=
    exists_glued G g₁ g₂ (P₁.classA 0 one₁) 0 0 (P₂.classB 0 one₂)
  have hk := fun {z w : P.M} (hz : z ∉ range G.seam) (hw : w ∉ range G.seam) =>
    propagator_eq_sub hs h₁ h₂ k hη hχ hχ' hz hw
  have hA := gluedFieldA_point hs hχ
  have hB := gluedFieldB_point hs hχ'
  have hP := gluedPropagator_point hs hη
  rw [FurtherNotions.BVBFV.repA_zero] at hA
  rw [FurtherNotions.BVBFV.repB_zero] at hB
  have hA₁ := fun x hx => (hA.1 x hx).trans (h₁ x)
  have hB₂ := fun x hx => (hB.1 x hx).trans (h₂ x)
  have hA₂ : ∀ x, G.fold (Sum.inr x) ∉ range G.seam →
      χ (G.fold (Sum.inr x)) ![] = g₂.propagator (x, P₂.incl (G.seam₂ s)) ![] := fun x hx => by
    have h0 : (g₂.repA 0 0).1.1 x ![] = 0 := by rw [map_zero]; rfl
    refine (hA.2 x hx).trans ((congrArg₂ (· + ·) h0 (congrArg (_ * ·) (h₁ _))).trans ?_)
    rw [zero_add, mul_one]
  have hB₁ : ∀ y, G.fold (Sum.inl y) ∉ range G.seam →
      χ' (G.fold (Sum.inl y)) ![] = g₁.propagator (P₁.incl (G.seam₁ s), y) ![] := fun y hy => by
    have h0 : (g₁.repB 0 0).1.1 y ![] = 0 := by rw [map_zero]; rfl
    refine (hB.2 y hy).trans ((congrArg₂ (· + ·) h0 (congrArg (_ * ·) (h₂ _))).trans ?_)
    rw [zero_add, mul_one]
  refine ⟨fun x y hx hy => ?_, fun x y hx hy => ?_, fun x y hx hy => ?_, fun x y hx hy => ?_⟩
  · rw [hk hx hy, hP.1 x y hx hy, hA₁ x hx, hB₁ y hy, one_mul]
  · rw [hk hx hy, hP.2.1 x y hx hy, hA₂ x hx, hB₂ y hy, mul_one]
  · rw [hk hx hy, hP.2.2.1 x y hx hy, hA₁ x hx, hB₂ y hy, one_mul, zero_sub]
  · rw [hk hx hy, hP.2.2.2 x y hx hy, hA₂ x hx, hB₁ y hy, sub_self]

end Curves

/-! ### Intervals -/

section Intervals

open QuantisationTheory.CutInterval IntervalModel IntervalPropagator

/-- **Two intervals without residual fields** have the step as glued propagator. -/
theorem mixed_intervals :
    Nonempty (ConsequentGaugeFixing cutInterval mixedGauge mixedGauge) ∧
    ∀ (k : ConsequentGaugeFixing cutInterval mixedGauge mixedGauge) (x y : unitInterval),
      x ≠ middle → y ≠ middle → k.propagator (x, y) ![] = if y < x then 1 else 0 := by
  refine ⟨exists_consequentGaugeFixing _ _ _, fun k x y hx hy => ?_⟩
  obtain ⟨η, χ, χ', hη, -, -, hk⟩ := k.isGlued_propagator
  have hempty : IsEmpty k.Redshirt := ⟨fun j => by
    have := (subsingleton_left (k.deg j)).1
    have h := (k.dual j j).1 rfl
    rw [Subsingleton.elim (k.redshirtA j) 0, seamProduct_eq, map_zero] at h
    exact zero_ne_one h⟩
  have hp := gluedPropagator_point (s := (0 : EuclideanSpace ℝ (Fin 0)))
    Manifold.integral_euclidean_zero hη
  rw [hk, Finset.sum_of_isEmpty, sub_zero]
  obtain ⟨x, hx', rfl⟩ | ⟨x, hx', rfl⟩ := exists_half hx <;>
    obtain ⟨y, hy', rfl⟩ | ⟨y, hy', rfl⟩ := exists_half hy
  · refine ((hp.1 x y (lower_notMem_seam _ _ hx') (lower_notMem_seam _ _ hy')).trans
      (kernel_apply leftEnd 0 0 0 x y)).trans ?_
    simp [lower_lt_lower_iff]
  · refine (hp.2.2.1 x y (lower_notMem_seam _ _ hx') (upper_notMem_seam _ _ hy')).trans ?_
    exact (if_neg (lower_le_upper x y).not_gt).symm
  · refine ((hp.2.2.2 x y (upper_notMem_seam _ _ hx') (lower_notMem_seam _ _ hy')).trans
      (congrArg₂ (· * ·) (kernel_apply leftEnd 0 0 0 x 0)
        (kernel_apply leftEnd 0 0 0 1 y))).trans ?_
    rw [if_pos (lower_lt_upper hy' x), if_pos (unitInterval.pos_iff_ne_zero.2 hx'),
      if_pos (unitInterval.lt_one_iff_ne_one.2 hy')]
    norm_num
  · refine ((hp.2.1 x y (upper_notMem_seam _ _ hx') (upper_notMem_seam _ _ hy')).trans
      (kernel_apply leftEnd 0 0 0 x y)).trans ?_
    simp [upper_lt_upper_iff]

/-- **Two intervals with redshirts**: the first is in the `B`-representation at both ends, the
second in the `A`-representation. -/
theorem redshirt_intervals :
    Nonempty (ConsequentGaugeFixing cutConstants IntervalModel.gauge gaugeA) ∧
    ∀ (k : ConsequentGaugeFixing cutConstants IntervalModel.gauge gaugeA) (x y : unitInterval),
      x ≠ middle → y ≠ middle → k.propagator (x, y) ![] = if y < x then 0 else -1 := by
  refine ⟨exists_consequentGaugeFixing _ _ _, fun k x y hx hy => ?_⟩
  have : PreconnectedSpace (interval ∅).M := inferInstanceAs (PreconnectedSpace unitInterval)
  have : PreconnectedSpace (interval univ).M := inferInstanceAs (PreconnectedSpace unitInterval)
  have hp := propagator_point (s := (0 : EuclideanSpace ℝ (Fin 0))) Manifold.integral_euclidean_zero
    (one₁ := Manifold.IntervalForms.closedOne rfl) (fun _ => rfl)
    (one₂ := Manifold.IntervalForms.closedOne compl_univ) (fun _ => rfl) k
  obtain ⟨x, hx', rfl⟩ | ⟨x, hx', rfl⟩ := exists_half hx <;>
    obtain ⟨y, hy', rfl⟩ | ⟨y, hy', rfl⟩ := exists_half hy
  · refine (hp.1 x y (lower_notMem_seam _ _ hx') (lower_notMem_seam _ _ hy')).trans
      ((congrArg₂ (· - ·) (gauge_apply x y) (gauge_apply 1 y)).trans ?_)
    rw [if_pos (unitInterval.lt_one_iff_ne_one.2 hy')]
    by_cases h : y < x <;> simp [h, lower_lt_lower_iff]
  · refine (hp.2.2.1 x y (lower_notMem_seam _ _ hx') (upper_notMem_seam _ _ hy')).trans ?_
    exact (if_neg (lower_le_upper x y).not_gt).symm
  · refine (hp.2.2.2 x y (upper_notMem_seam _ _ hx') (lower_notMem_seam _ _ hy')).trans ?_
    exact (if_pos (lower_lt_upper hy' x)).symm
  · refine (hp.2.1 x y (upper_notMem_seam _ _ hx') (upper_notMem_seam _ _ hy')).trans
      ((congrArg₂ (· - ·) (gaugeA_apply x y) (gaugeA_apply x 0)).trans ?_)
    rw [if_pos (unitInterval.pos_iff_ne_zero.2 hx')]
    by_cases h : y < x
    · simp [h, upper_lt_upper_iff]
    · rw [if_neg h, if_neg (upper_lt_upper_iff.not.2 h)]
      ring

end Intervals

section Pieces

open BVBFV.EmptyModel FieldTheoryResults.BVBFV.EmptyPieceModel

/-! ### Interactions on a piece -/

section Pullback

variable {n : ℕ} {M M' M'' : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M] [TopologicalSpace M']
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M'] [IsManifold (𝓡∂ (n + 1)) ∞ M']
  [TopologicalSpace M''] [ChartedSpace (EuclideanHalfSpace (n + 1)) M'']
  [IsManifold (𝓡∂ (n + 1)) ∞ M''] {ι : Type}

/-- **BF theory of a Lie algebra restricts to itself.** -/
theorem pullback_bf {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [Fintype ι]
    (b : Module.Basis ι ℝ 𝔤) (f : C^∞⟮𝓡∂ (n + 1), M'; 𝓡∂ (n + 1), M⟯) :
    pullbackInteraction (Interaction.bf n M b) f = Interaction.bf n M' b :=
  pullbackInteraction_bf b f

/-- Restriction is functorial. -/
theorem pullback_id_comp (V : Interaction n M ι) (f : C^∞⟮𝓡∂ (n + 1), M'; 𝓡∂ (n + 1), M⟯)
    (f' : C^∞⟮𝓡∂ (n + 1), M''; 𝓡∂ (n + 1), M'⟯) : pullbackInteraction V ContMDiffMap.id = V ∧
      pullbackInteraction V (f.comp f') = pullbackInteraction (pullbackInteraction V f) f' :=
  ⟨pullbackInteraction_id V, pullbackInteraction_comp V f f'⟩

/-- **The master equation and unimodularity restrict.** -/
theorem pullback_satisfiesCME [Fintype ι] [DecidableEq ι] {V : Interaction n M ι}
    (f : C^∞⟮𝓡∂ (n + 1), M'; 𝓡∂ (n + 1), M⟯) :
    (V.SatisfiesCME → (pullbackInteraction V f).SatisfiesCME) ∧
      (V.IsUnimodular → (pullbackInteraction V f).IsUnimodular) :=
  ⟨fun h => satisfiesCME_pullbackInteraction h f, fun h => isUnimodular_pullbackInteraction h f⟩

end Pullback

open QuantisationTheory.BVBFV.SecondGauge (lengthVertex)
open BVBFV.IntervalModel

/-- **The interaction `∫ dt B A` has half its coefficient on each half of the interval.** -/
theorem coeff_lengthVertex_half (a : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    (pullbackInteraction lengthVertex (intervalMap (contMDiff_halfMap a ha))).coeff () =
      (1 / 2 : ℝ) • Manifold.IntervalForms.dt :=
  coeff_pullbackInteraction_halfMap a ha

/-! ### A manifold glued from the empty one and itself -/

section EmptyPiece

variable {n : ℕ} {P : PolarisedManifold n} {g₁ : GaugeFixing (emptyPiece n)} {g : GaugeFixing P}

/-- **The glued fields are those of the piece.** -/
theorem isGluedField_emptyGluing_iff {p q : ℕ} (a₁ : (emptyPiece n).cohomologyA p)
    (a₂ : P.cohomologyA p) (b₁ : (emptyPiece n).cohomologyB q) (b₂ : P.cohomologyB q)
    (χ : Form P p) (χ' : Form P q) :
    (IsGluedFieldA (emptyGluing P) g₁ g a₁ a₂ χ ↔ χ = (g.repA p a₂).1.1) ∧
      (IsGluedFieldB (emptyGluing P) g₁ g b₁ b₂ χ' ↔ χ' = (g.repB q b₂).1.1) :=
  ⟨isGluedFieldA_emptyGluing_iff, isGluedFieldB_emptyGluing_iff⟩

/-- **The glued propagator is that of the piece.** -/
theorem isGluedPropagator_emptyGluing (η : P.PairForm n) :
    IsGluedPropagator (emptyGluing P) g₁ g η ↔ η = g.propagator :=
  isGluedPropagator_emptyGluing_iff

/-- **There is a consequent gauge fixing, and each has the forms of the given one.** -/
theorem consequent_emptyGluing : Nonempty (ConsequentGaugeFixing (emptyGluing P) g₁ g) ∧
    ∀ k : ConsequentGaugeFixing (emptyGluing P) g₁ g, k.propagator = g.propagator ∧
      (∀ p x, k.repA p x = (g.repA p x).1.1) ∧ ∀ q y, k.repB q y = (g.repB q y).1.1 :=
  ⟨nonempty_emptyGluing, fun k => ⟨propagator_emptyGluing k, repA_emptyGluing k,
    repB_emptyGluing k⟩⟩

/-- **The state of the glued manifold is its normalised state** for the given gauge fixing. -/
theorem isState_iff_isNormalisedFeynmanState {ι : Type} [Fintype ι] [DecidableEq ι]
    (k : ConsequentGaugeFixing (emptyGluing P) g₁ g) {g' : GaugeFixing P} (c : ResidualBases g')
    (c' : ResidualBases g) (V : Interaction n P.M ι)
    (Ψ : List (c.gaugeData.variables ι).Point → PowerSeries (LaurentPolynomial ℂ)) :
    k.IsState c V Ψ ↔ QuantisationTheory.BVBFV.IsNormalisedFeynmanState V c c' Ψ :=
  isState_emptyGluing k c c' V Ψ

end EmptyPiece

section State

open QuantisationTheory.BVBFV

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} {G : BoundaryGluing P₁ P₂ P}
  {g₁ : GaugeFixing P₁} {g₂ : GaugeFixing P₂} (k : ConsequentGaugeFixing G g₁ g₂)
  {g : GaugeFixing P} {c : ResidualBases g} {ι : Type} [Fintype ι] [DecidableEq ι]
  {V : Interaction n P.M ι}

/-- **A state is determined by the consequent gauge fixing.** -/
theorem isState_unique {Ψ Ψ' : List (c.gaugeData.variables ι).Point → StateRing}
    (h : k.IsState c V Ψ) (h' : k.IsState c V Ψ') : Ψ = Ψ' := by
  obtain ⟨e, z, hκ, rfl⟩ := h
  obtain ⟨e', z', hκ', rfl⟩ := h'
  have hne : z ≠ 0 := fun hz =>
    FieldTheoryResults.BVBFV.TorsionFactorSanity.isTorsionFactor_ne_zero hκ (by rw [hz, map_zero])
  have h1 := congrArg (fun s : LaurentSeries ℂ => s.coeff e)
    (FieldTheoryResults.BVBFV.TorsionFactorSanity.isTorsionFactor_unique hκ hκ')
  rw [HahnSeries.coeff_single_same] at h1
  obtain rfl : e = e' := by
    by_contra hee
    exact hne (h1.trans (HahnSeries.coeff_single_of_ne hee))
  rw [HahnSeries.coeff_single_same] at h1
  rw [h1]

/-- **Non-example:** zero is no state. -/
theorem not_isState_zero : ¬ k.IsState c V 0 := by
  rintro ⟨e, z, hκ, h⟩
  have h0 := congrArg (PowerSeries.coeff 0) (congrFun h [])
  rw [Pi.smul_apply, smul_eq_mul] at h0
  have h1 := h0.trans (BoundaryOperatorSanity.coeff_zero_constantCoefficient_mul _ _ _)
  rw [coeff_zero_feynmanState_nil, mul_one] at h1
  refine InteractingTheorySanity.hbarMonomial_ne_zero (fun hz => ?_) e (h1.symm.trans (map_zero _))
  exact FieldTheoryResults.BVBFV.TorsionFactorSanity.isTorsionFactor_ne_zero hκ (by rw [hz, map_zero])

/-- **The values on the seam play no part**: gauge fixings that agree off the seam have the same
states. -/
theorem isState_congr_offSeam {k k' : ConsequentGaugeFixing G g₁ g₂}
    (hA : ∀ p x, ∀ z ∉ range G.seam, k.repA p x z = k'.repA p x z)
    (hB : ∀ q y, ∀ z ∉ range G.seam, k.repB q y z = k'.repB q y z)
    (h : ∀ z z', z ∉ range G.seam → z' ∉ range G.seam →
      k.propagator (z, z') = k'.propagator (z, z'))
    (Ψ : List (c.gaugeData.variables ι).Point → PowerSeries (LaurentPolynomial ℂ)) :
    k.IsState c V Ψ ↔ k'.IsState c V Ψ := by
  have e := (feynmanState_congr_offSeam (G := G) (D := { c.gaugeData with
        chi := fun r => k'.repA r.1 (c.basisA r.1 r.2)
        chiDual := fun r => k'.repB _ (c.basisB r.1 r.2)
        eta := k'.propagator }) (eta := k.propagator)
      (chi := fun r => k.repA r.1 (c.basisA r.1 r.2))
      (chiDual := fun r => k.repB _ (c.basisB r.1 r.2)) h (fun r => hA _ _) (fun r => hB _ _) rfl V).2
  exact exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ => by
    rw [← e]

open FieldTheoryResults.BVBFV.FreeModel in
/-- **Without interaction the state is the torsion factor**, at no points of the boundary. -/
theorem isState_free {Ψ : List (c.gaugeData.variables ι).Point → StateRing}
    (h : k.IsState c (freeFamily n ι P) Ψ) :
    ∃ (e : ℤ) (z : ℂ), FieldTheoryResults.BVBFV.IsTorsionFactor c (Fintype.card ι) (HahnSeries.single e z) ∧
      Ψ [] = constantCoefficient z e := by
  obtain ⟨e, z, hκ, rfl⟩ := h
  refine ⟨e, z, hκ, (congrArg (constantCoefficient z e * ·) (PowerSeries.ext fun j => ?_)).trans
    (mul_one _)⟩
  rcases j with _ | j
  · rw [coeff_zero_feynmanState_nil, PowerSeries.coeff_zero_one]
  · rw [coeff_feynmanState_succ, PowerSeries.coeff_one, if_neg j.succ_ne_zero]

end State

open QuantisationTheory.BVBFV
open FieldTheoryResults.BVBFV.IntervalWitness (bases basesTwo)

/-- **The state belongs to the consequent gauge fixing**, not to that of the coordinates: for
`∫ dt B A` with two `A`-ends they differ. -/
theorem isState_sees_gauge {g₁ : GaugeFixing (emptyPiece 0)}
    (k : ConsequentGaugeFixing (emptyGluing (interval Set.univ)) g₁ SecondGauge.gauge)
    {Ψ Ψ' : List (basesTwo.gaugeData.variables Unit).Point → PowerSeries (LaurentPolynomial ℂ)}
    (h : k.IsState basesTwo lengthVertex Ψ)
    (h' : IsNormalisedFeynmanState lengthVertex basesTwo basesTwo Ψ') : Ψ ≠ Ψ' :=
  InteractingTheorySanity.normalisedState_sees_gauge h'
    ((isState_emptyGluing k basesTwo SecondGauge.bases lengthVertex Ψ).1 h)

/-- **It starts with the torsion factor:** on the interval the phase times `|a|⁻¹` in the coordinate
of `a`. -/
theorem isState_coeff_zero {g₁ : GaugeFixing (emptyPiece 0)}
    (k : ConsequentGaugeFixing (emptyGluing (interval ∅)) g₁ gauge) (a : ℝˣ)
    {Ψ : List ((bases a).gaugeData.variables Unit).Point → PowerSeries (LaurentPolynomial ℂ)}
    (h : k.IsState (bases a) (FieldTheoryResults.BVBFV.FreeModel.freeFamily 0 Unit free) Ψ) :
    PowerSeries.coeff 0 (Ψ []) =
      hbarMonomial (phase 1 1 IntervalEdge.bettiNone * ((|(a : ℝ)|⁻¹ : ℝ) : ℂ)) 0 :=
  InteractingTheorySanity.interval_coeff_zero a 1
    ((isState_emptyGluing k (bases a) (bases 1) _ Ψ).1 h)

end Pieces

end FurtherTheorems.BVBFVGluing.Sanity

end
