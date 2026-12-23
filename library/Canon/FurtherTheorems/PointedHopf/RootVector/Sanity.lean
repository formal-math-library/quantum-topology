/-
Tests for the root vectors of the Hopf algebras `U(D, λ)`.
-/
import Canon.Lemmas.FurtherTheorems.PointedHopf.OrderThree
import Canon.Lemmas.FurtherTheorems.PointedHopf.TypeATwo
import Canon.Lemmas.RootSystem.LongestWords
import Canon.Lemmas.RootSystem.TypeAFinite
import Canon.FurtherTheorems.PointedHopf.Datum.Sanity
import Canon.FurtherTheorems.PointedHopf.RootVector

/-!
# Tests for `Canon.FurtherTheorems.PointedHopf.RootVector`

The root vectors do not depend on the elements of the free algebra that represent them.  The one of
a simple root `α_i` is `x_i`, and in type `A₂` the third one is a multiple of a braided commutator,
not zero: the example is a datum over a finite group, at a root of unity.
-/

noncomputable section

open FreeAlgebra QuantumGroup
open GarsideBaxter.FiniteGeneration.Pointed

namespace FurtherTheorems.PointedHopf.RootVectorSanity

open LinkedHopfAlgebra FiniteCartanDatum

variable {θ : ℕ} {Γ k : Type*} [CommGroup Γ] [Field k]

/-- **Type `A₂`**: the braided commutator `[x_1, x_2]`, divided by `χ_2(g_1) ζ`, gives the root
vector of `α_1 + α_2`.  Here `ζ` has odd order and the square `χ_1(g_1)`. -/
theorem isRootVector_typeA2 (D : FiniteCartanDatum 2 Γ k)
    (hD : D.toCartanDatum = CartanDatum.typeA 2) {ζ : kˣ} (hodd : Odd (orderOf ζ))
    (hζ : ∀ i, D.χ i (D.g i) = ζ ^ 2) :
    D.IsRootVector [0, 1, 0] (1 : Fin 3) ((((D.χ 1 (D.g 0) * ζ)⁻¹ : kˣ) : k) •
      (ι k 0 * ι k 1 - (D.χ 1 (D.g 0) : k) • (ι k 1 * ι k 0))) :=
  isRootVector_typeATwo hD hodd hζ

/-! ### The order three -/

section OrderThree

variable (D : FiniteCartanDatum θ Γ k)

/-- **The hypothesis on the order three** says that a double bond with this order is a component of
its own: its ends have no further neighbour. -/
theorem forall_ne_three_iff :
    (∀ i j m, D.cartan i j = -2 → m ≠ i → m ≠ j → D.component m = D.component i →
      orderOf (D.χ i (D.g i)) ≠ 3) ↔
    ∀ i j m, D.cartan i j = -2 → m ≠ i → m ≠ j → D.cartan i m ≠ 0 ∨ D.cartan j m ≠ 0 →
      orderOf (D.χ i (D.g i)) ≠ 3 := by
  refine ⟨fun h i j m hij hi hj hm => h i j m hij hi hj ?_, fun h i j m hij hi hj hm h0 => ?_⟩
  · have hc : D.component i = D.component j :=
      CartanDatum.component_eq_of_cartan_ne_zero (by rw [hij]; decide)
    exact hm.elim (fun hm => (CartanDatum.component_eq_of_cartan_ne_zero hm).symm) fun hm =>
      (CartanDatum.component_eq_of_cartan_ne_zero hm).symm.trans hc.symm
  · have key (a b : Fin θ) (hab : D.cartan a b ≠ 0) (ha : a = i ∨ a = j) : b = i ∨ b = j := by
      by_contra! hb
      refine h i j b hij hb.1 hb.2 ?_ h0
      obtain rfl | rfl := ha
      exacts [Or.inl hab, Or.inr hab]
    have h1 := congrArg (Quot.lift (fun a => a = i ∨ a = j) fun a b hab => propext
      ⟨key a b hab, key b a ((D.cartan_eq_zero_iff a b).not.1 hab)⟩) hm
    exact not_or.2 ⟨hi, hj⟩ (h1.mpr (Or.inl rfl))

variable {D} [D.HasOddOrders] {lam : D.LinkingParameters}

/-- **The hypothesis on the order three is needed**: where it fails, no choice of elements `x_β` of
degree `β` makes the quotient of `U(D, 0)` by the powers `x_β ^ N_β` finite-dimensional. -/
theorem not_finite_of_not_forall_ne_three (h : ¬ ∀ i j m, D.cartan i j = -2 → m ≠ i → m ≠ j →
      D.component m = D.component i → orderOf (D.χ i (D.g i)) ≠ 3) (hlam : lam.scalar = 0)
    {w : List (Fin θ)} {x : Fin w.length → FreeAlgebra k (Fin θ)}
    (hx : ∀ r, x r ∈ freePiece k (D.wordRoot w r)) :
    ¬ Module.Finite k (LinkedHopfAlgebra lam ⧸ (TwoSidedIdeal.span (Set.range fun r =>
      FreeAlgebra.lift k (LinkedHopfAlgebra.x lam) (x r) ^ D.rootOrder w r)).asIdeal) := by
  rw [forall_ne_three_iff] at h
  push Not at h
  obtain ⟨i, j, m, hij, hi, hj, hm, h3⟩ := h
  exact not_finite_of_orderOf_eq_three h3 hij hi hj hm hlam hx

/-- **The order three in type `B`**: the hypothesis allows it for `B₂` and excludes it for `B₃`. -/
theorem exists_typeB {q : kˣ} (hq : IsPrimitiveRoot q 3) :
    (∃ D : FiniteCartanDatum 2 (Multiplicative (Fin 2 → ZMod 3)) k,
      D.toCartanDatum = CartanDatum.FiniteTypes.typeB 2 ∧ (∀ i, orderOf (D.χ i (D.g i)) = 3) ∧
        ∀ i j m, D.cartan i j = -2 → m ≠ i → m ≠ j → D.component m = D.component i →
          orderOf (D.χ i (D.g i)) ≠ 3) ∧
    ∃ D : FiniteCartanDatum 3 (Multiplicative (Fin 3 → ZMod 3)) k,
      D.toCartanDatum = CartanDatum.FiniteTypes.typeB 3 ∧ D.HasOddOrders ∧
        ¬ ∀ i j m, D.cartan i j = -2 → m ≠ i → m ≠ j → D.component m = D.component i →
          orderOf (D.χ i (D.g i)) ≠ 3 := by
  refine ⟨?_, ?_⟩
  · obtain ⟨D, hD, h⟩ := DatumSanity.exists_orderOf_eq (CartanDatum.FiniteTypes.typeB 2)
      ⟨CartanDatum.FiniteTypes.isFiniteType_typeB 2, by decide⟩ (by decide) hq (by decide)
    have h2 : ∀ i j m : Fin 2, (CartanDatum.FiniteTypes.typeB 2).cartan i j + 2 ≠ 0 ∨ m = i ∨
      m = j := by decide
    rw [← hD] at h2
    exact ⟨D, hD, h, fun i j m hij hi hj _ => by simpa [hij, hi, hj] using h2 i j m⟩
  · obtain ⟨D, hD, h, hD'⟩ := DatumSanity.exists_typeB3_hasOddOrders (k := k) hq
    have hc (i j : Fin 3) (hij : (CartanDatum.FiniteTypes.typeB 3).cartan i j ≠ 0) :
        D.component i = D.component j := CartanDatum.component_eq_of_cartan_ne_zero (hD ▸ hij)
    exact ⟨D, hD, hD', fun h3 => h3 2 1 0 (by rw [hD]; decide) (by decide) (by decide)
      ((hc 0 1 (by decide)).trans (hc 1 2 (by decide))) (h 2)⟩

end OrderThree

section RootVector

variable [IsAlgClosed k] [CharZero k] {D : FiniteCartanDatum θ Γ k} [D.HasOddOrders]
  (h3 : ∀ i j m, D.cartan i j = -2 → m ≠ i → m ≠ j → D.component m = D.component i →
    orderOf (D.χ i (D.g i)) ≠ 3)
  (lam : D.LinkingParameters) {w : List (Fin θ)} (hw : D.IsLongestWord w)

/-- **The root vectors do not depend on the choice** of the element of the free algebra. -/
theorem rootVector_eq_lift {r : Fin w.length} {u : FreeAlgebra k (Fin θ)}
    (hu : D.IsRootVector w r u) : rootVector h3 lam hw r = FreeAlgebra.lift k (x lam) u :=
  (hu.lift_eq_rootVector h3 lam hw).symm

/-- **The root vector of a simple root** `α_i` is `x_i`. -/
theorem rootVector_eq_x {r : Fin w.length} {i : Fin θ} (hi : D.wordRoot w r = Finsupp.single i 1) :
    rootVector h3 lam hw r = x lam i :=
  rootVector_of_simple h3 lam hw hi

/-- **Type `A₂`**: the root vector of `α_1 + α_2` is the braided commutator `[x_1, x_2]`, divided by
`χ_2(g_1) ζ`. -/
theorem rootVector_typeA2 {D : FiniteCartanDatum 2 Γ k} [D.HasOddOrders]
    (h3 : ∀ i j m, D.cartan i j = -2 → m ≠ i → m ≠ j → D.component m = D.component i →
      orderOf (D.χ i (D.g i)) ≠ 3)
    (hD : D.toCartanDatum = CartanDatum.typeA 2) (lam : D.LinkingParameters)
    (hw : D.IsLongestWord [0, 1, 0]) {ζ : kˣ} (hodd : Odd (orderOf ζ))
    (hζ : ∀ i, D.χ i (D.g i) = ζ ^ 2) : rootVector h3 lam hw (1 : Fin 3) =
      (((D.χ 1 (D.g 0) * ζ)⁻¹ : kˣ) : k) • D.ad (x lam) (group lam) 0 (x lam 1) := by
  rw [rootVector_eq_lift h3 lam hw (isRootVector_typeA2 D hD hodd hζ), ad, group_mul_x_mul_group]
  simp

/-- Three characters as diagonal matrices. -/
def diagonalHom (χ : Fin 3 → Γ →* kˣ) : Γ →* Matrix (Fin 3) (Fin 3) k where
  toFun a := Matrix.diagonal fun i => (χ i a : k)
  map_one' := by simp [Matrix.diagonal_one]
  map_mul' a b := by rw [Matrix.diagonal_mul_diagonal]; simp

omit [IsAlgClosed k] [CharZero k] in
/-- In type `A₂` the braided commutator `[x_1, x_2]` is not zero: it acts on a module of dimension
three. -/
theorem ad_x_ne_zero {D : FiniteCartanDatum 2 Γ k} (hD : D.toCartanDatum = CartanDatum.typeA 2)
    (lam : D.LinkingParameters) : D.ad (x lam) (group lam) 0 (x lam 1) ≠ 0 := by
  let y : Fin 2 → Matrix (Fin 3) (Fin 3) k := ![Matrix.single 0 1 1, Matrix.single 1 2 1]
  let K := diagonalHom ![D.χ 0 * D.χ 1, D.χ 1, 1]
  have h (i j : Fin 2) (hij : i ≠ j) : D.cartan i j = -1 := by
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
    all_goals rw [hD]; decide
  let f : LinkedHopfAlgebra lam →ₐ[k] Matrix (Fin 3) (Fin 3) k :=
    LinkedHopfAlgebra.lift y K
      (fun a i => by
        ext b c
        fin_cases i <;> fin_cases b <;> fin_cases c <;> simp [K, y, diagonalHom, Matrix.single])
      (fun i j hij _ => by
        rw [CartanDatum.serreExp, h i j hij]
        change D.ad y K i (D.ad y K i (y j)) = 0
        obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
        all_goals
          ext b c
          fin_cases b <;> fin_cases c <;>
            simp [ad, K, y, diagonalHom, Matrix.single, Matrix.mul_apply, Fin.sum_univ_three])
      fun i j hij hc => absurd (Quot.sound (by rw [h i j hij.ne]; decide)) hc
  intro h0
  have h1 := congrFun (congrFun (congrArg f h0) 0) 2
  simp [f, ad, K, y, diagonalHom, Matrix.single, Matrix.mul_apply, Fin.sum_univ_three] at h1

/-- **An example**: over the group `(ℤ/l)²` there is a datum of type `A₂` at a root of unity of
order `l`, for every odd `l > 1` prime to three, and its root vector of `α_1 + α_2` is a multiple of
`[x_1, x_2]` and not zero. -/
theorem exists_typeA2_rootVector_ne_zero {l : ℕ} (h1 : l ≠ 1) (hodd : Odd l) (hl : l.Coprime 3)
    {q : kˣ} (hq : IsPrimitiveRoot q l) :
    ∃ (D : FiniteCartanDatum 2 (Multiplicative (Fin 2 → ZMod l)) k) (_ : D.HasOddOrders)
      (h3 : ∀ i j m, D.cartan i j = -2 → m ≠ i → m ≠ j → D.component m = D.component i →
        orderOf (D.χ i (D.g i)) ≠ 3)
      (lam : D.LinkingParameters) (hw : D.IsLongestWord [0, 1, 0]) (c : k),
      rootVector h3 lam hw (1 : Fin 3) = c • D.ad (x lam) (group lam) 0 (x lam 1) ∧
        rootVector h3 lam hw (1 : Fin 3) ≠ 0 := by
  obtain ⟨D, hD, hD'⟩ := DatumSanity.exists_hasOddOrders (CartanDatum.typeA 2)
    ⟨CartanDatum.isFiniteType_typeA 2, by decide⟩ h1 hodd hl hq
  have h2 : ∀ i j : Fin 2, (CartanDatum.typeA 2).cartan i j + 2 ≠ 0 := by decide
  have h3 : ∀ i j m, D.cartan i j = -2 → m ≠ i → m ≠ j → D.component m = D.component i →
      orderOf (D.χ i (D.g i)) ≠ 3 := fun i j _ h => (h2 i j (by rw [← hD, h]; rfl)).elim
  have hw : D.IsLongestWord [0, 1, 0] := hD ▸ CartanDatum.isLongestWord_typeA_two
  obtain ⟨ζ, hζ, hj⟩ := D.isOddCartanType.exists_root 0
  have h0 : D.χ 0 (D.g 0) = ζ ^ 2 := (hj 0 rfl).trans (by rw [hD]; rfl)
  have e := rootVector_typeA2 h3 hD ⟨0, by simp⟩ hw (hζ ▸ HasOddOrders.odd 0) fun i => by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    exacts [h0, (χ_typeATwo hD).1.trans h0]
  exact ⟨D, hD', h3, _, hw, _, e, e ▸ smul_ne_zero (Units.ne_zero _) (ad_x_ne_zero hD _)⟩

omit [IsAlgClosed k] [CharZero k] in
/-- **The group acts on a root vector** by the character of the root. -/
theorem group_mul_rootVector_mul_group (r : Fin w.length) (a : Γ) :
    group lam a * rootVector h3 lam hw r * group lam a⁻¹ =
      (D.characterAt (D.wordRoot w r) a : k) • rootVector h3 lam hw r := by
  have hu := (D.exists_isRootVector r h3 hw).choose_spec
  have key (v : FreeAlgebra k (Fin θ)) : group lam a * lift k (x lam) v * group lam a⁻¹ =
      lift k (x lam) (scaleHom (fun i => (D.χ i a : k)) v) := by
    induction v using FreeAlgebra.induction with
    | grade0 c =>
      rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, ← Algebra.commutes, mul_assoc,
        ← map_mul, mul_inv_cancel, map_one, mul_one]
    | grade1 i => rw [lift_ι_apply, group_mul_x_mul_group, scaleHom_ι, map_smul, lift_ι_apply]
    | add v v' hv hv' => rw [map_add, mul_add, add_mul, hv, hv', map_add, map_add]
    | mul v v' hv hv' =>
      rw [map_mul, map_mul, map_mul, ← hv, ← hv']
      simp only [mul_assoc]
      rw [← mul_assoc (group lam a⁻¹) (group lam a), ← map_mul, inv_mul_cancel, map_one, one_mul]
  rw [rootVector, key, scaleHom_of_mem _ hu.1, map_smul, characterAt, MonoidHom.finsetProd_apply]
  simp [Units.coe_prod, MonoidHom.zpow_apply]

end RootVector

end FurtherTheorems.PointedHopf.RootVectorSanity

end
