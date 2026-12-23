import Canon.AlgebraicGeometry.AffineGrassmannian.Schubert
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.AffineCocycle
import Canon.Lemmas.ClassicalLanglands.SquareRoot.Tangent
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.Smooth.AdicCompletion
import Mathlib.RingTheory.Smooth.Kaehler

/-!
# Descent one-cocycles of arcs

Let `G = Spec H` be a smooth affine group over `k` and `B` a faithfully flat algebra over a
`k`-algebra `A`. The arcs of `G` are filtered by the arcs that are the unit modulo a power of the
variable, and the steps of positive order are tangent vectors at the unit. So a one-cocycle of arcs
over `B ⊗[A] B` that is the unit at the origin is a coboundary: one removes its coefficients
one after the other.

## Main results

* `HopfAlgebra.exists_tangentSpace_lift`: tangent vectors at the unit of a smooth group lift.
* `AlgebraicGeometry.ArcGroup.exists_coeff_eq`: a tangent vector is the first coefficient of an arc
  of any given order.
* `AlgebraicGeometry.ArcGroup.exists_eq_inv_mul_of_isCocycle`: cocycles of arcs that are the unit at
  the origin are coboundaries.
-/

noncomputable section

open Coalgebra TensorProduct
open scoped PowerSeries

namespace HopfAlgebra

variable {k H R S : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H]
  [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

/-- Points that are the unit along an ideal add modulo its square. -/
theorem Points.toAlgHom_mul_sub_mem_sq {J : Ideal R} {z z' : Points k H R}
    (hz : ∀ x, z.toAlgHom x - algebraMap k R (counit x) ∈ J)
    (hz' : ∀ x, z'.toAlgHom x - algebraMap k R (counit x) ∈ J) (x : H) :
    (z * z').toAlgHom x - (z.toAlgHom x + z'.toAlgHom x - algebraMap k R (counit x)) ∈ J ^ 2 := by
  have h : (z * z').toConvForm - (z.toConvForm + z'.toConvForm - 1) =
      (z.toConvForm - 1) * (z'.toConvForm - 1) := by
    rw [toConvForm_mul, sub_mul, mul_sub, one_mul, mul_one]
    abel
  have hx := congrArg (fun f => f.ofConv x) h
  refine (congrArg (· ∈ J ^ 2) hx).mpr ?_
  rw [(ℛ k x).convMul_apply, sq]
  exact sum_mem fun i _ => Ideal.mul_mem_mul (hz _) (hz' _)

/-- For a smooth group tangent vectors lift along linear maps. -/
theorem exists_tangentSpace_lift [Algebra.FormallySmooth k H] (f : R →ₗ[k] S)
    {δ : H →ₗ[k] S} (hδ : δ ∈ tangentSpace k H S) (hf : ∀ x, δ x ∈ LinearMap.range f) :
    ∃ η ∈ tangentSpace k H R, ∀ x, f (η x) = δ x := by
  let ε : H →+* k := (Bialgebra.counitAlgHom k H).toRingHom
  let _ : Module H R := Module.compHom R ε
  let _ : Module H (LinearMap.range f) := Module.compHom _ ε
  have hε : ∀ (r : k) (x : H), ε (r • x) = r * ε x := map_smul (Bialgebra.counitAlgHom k H)
  have : IsScalarTower k H R := ⟨fun r x m => by
    change ε (r • x) • m = r • ε x • m
    rw [hε, mul_smul]⟩
  have : IsScalarTower k H (LinearMap.range f) := ⟨fun r x m => by
    change ε (r • x) • m = r • ε x • m
    rw [hε, mul_smul]⟩
  let D : Derivation k H (LinearMap.range f) := Derivation.mk' (δ.codRestrict _ hf) fun x y =>
    Subtype.ext <| by
      refine (hδ x y).trans ?_
      change _ = ε x • δ y + ε y • δ x
      rw [Algebra.smul_def, Algebra.smul_def, mul_comm (δ x)]
      rfl
  let f' : R →ₗ[H] LinearMap.range f :=
    { f.rangeRestrict with map_smul' := fun x m => map_smul f.rangeRestrict (ε x) m }
  obtain ⟨g, hg⟩ := Module.projective_lifting_property f' D.liftKaehlerDifferential
    f.surjective_rangeRestrict
  refine ⟨(g.compDer (KaehlerDifferential.D k H)).toLinearMap, fun x y => ?_, fun x => ?_⟩
  · refine ((g.compDer (KaehlerDifferential.D k H)).leibniz x y).trans ?_
    change ε x • (_ : R) + ε y • (_ : R) = _
    rw [Algebra.smul_def, Algebra.smul_def, mul_comm (algebraMap k R (ε y))]
    rfl
  · have h1 := LinearMap.congr_fun hg (KaehlerDifferential.D k H x)
    exact congrArg Subtype.val (h1.trans (D.liftKaehlerDifferential_comp_D x))

end HopfAlgebra

namespace AlgebraicGeometry.ArcGroup

open HopfAlgebra PowerSeries

variable {k H R S : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H]
  [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

variable (k H R) in
/-- The arcs that are the unit modulo the `n`-th power of the variable. -/
def level (n : ℕ) : Subgroup (ArcGroup k H R) :=
  (pointsMap k H (Ideal.Quotient.mkₐ k (Ideal.span {(X : R⟦X⟧) ^ n}))).ker

/-- The quotient of two arcs is in the `n`-th level if they agree modulo `X ^ n`. -/
theorem mul_inv_mem_level_iff {n : ℕ} {g g' : ArcGroup k H R} :
    g * g'⁻¹ ∈ level k H R n ↔ ∀ x, (X : R⟦X⟧) ^ n ∣ g.toAlgHom x - g'.toAlgHom x := by
  rw [level, MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one,
    ← Points.toAlgHom_injective.eq_iff, AlgHom.ext_iff]
  exact forall_congr' fun x => Ideal.Quotient.eq.trans Ideal.mem_span_singleton

/-- An arc is in the `n`-th level if it agrees with the unit modulo `X ^ n`. -/
theorem mem_level_iff {n : ℕ} {g : ArcGroup k H R} : g ∈ level k H R n ↔
    ∀ x, (X : R⟦X⟧) ^ n ∣ g.toAlgHom x - algebraMap k R⟦X⟧ (counit x) := by
  rw [← mul_one g, ← inv_one, mul_inv_mem_level_iff, inv_one, mul_one]
  rfl

/-- The levels are natural. -/
theorem map_mem_level (φ : R →ₐ[k] S) {n : ℕ} {g : ArcGroup k H R} (hg : g ∈ level k H R n) :
    ArcGroup.map k H φ g ∈ level k H S n := by
  rw [mem_level_iff] at hg ⊢
  intro x
  have h := map_dvd (mapAlgHom φ) (hg x)
  rwa [map_sub, AlgHom.commutes, map_pow, mapAlgHom_apply, map_X] at h

/-- The coefficients of the image of an arc. -/
theorem coeff_toAlgHom_map (φ : R →ₐ[k] S) (g : ArcGroup k H R) (x : H) (n : ℕ) :
    coeff n ((ArcGroup.map k H φ g).toAlgHom x) = φ (coeff n (g.toAlgHom x)) :=
  coeff_map _ _ _

/-- Compatible arcs have a limit. -/
theorem exists_forall_mul_inv_mem_level (g : ℕ → ArcGroup k H R)
    (hg : ∀ n, g (n + 1) * (g n)⁻¹ ∈ level k H R (n + 1)) :
    ∃ l : ArcGroup k H R, ∀ n, l * (g n)⁻¹ ∈ level k H R (n + 1) := by
  simp only [mul_inv_mem_level_iff, X_pow_dvd_iff, map_sub, sub_eq_zero, Nat.lt_succ_iff] at hg ⊢
  have hc : ∀ x i n, i ≤ n → coeff i ((g n).toAlgHom x) = coeff i ((g i).toAlgHom x) := by
    intro x i n hn
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact (hg n x i hn).trans ih
  let l : H →ₐ[k] R⟦X⟧ :=
    { toFun := fun x => PowerSeries.mk fun i => coeff i ((g i).toAlgHom x)
      map_one' := by ext i; simp
      map_mul' := fun x y => by
        ext i
        rw [coeff_mk, map_mul, coeff_mul, coeff_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
        rw [coeff_mk, coeff_mk, hc x p.1 i (by omega), hc y p.2 i (by omega)]
      map_zero' := by ext i; simp
      map_add' := fun x y => by ext i; simp
      commutes' := fun r => by ext i; simp }
  refine ⟨Points.ofAlgHom k H l, fun n x i hi => ?_⟩
  rw [Points.toAlgHom_ofAlgHom, hc x i n hi]
  exact coeff_mk i fun i => coeff i ((g i).toAlgHom x)

/-- The first coefficients of the arcs of a level add. -/
theorem coeff_toAlgHom_mul {n : ℕ} (hn : 0 < n) {g g' : ArcGroup k H R}
    (hg : g ∈ level k H R n) (hg' : g' ∈ level k H R n) (x : H) :
    coeff n ((g * g').toAlgHom x) = coeff n (g.toAlgHom x) + coeff n (g'.toAlgHom x) := by
  have h := Points.toAlgHom_mul_sub_mem_sq (J := Ideal.span {(X : R⟦X⟧) ^ n})
    (fun y => Ideal.mem_span_singleton.2 (mem_level_iff.1 hg y))
    (fun y => Ideal.mem_span_singleton.2 (mem_level_iff.1 hg' y)) x
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, ← pow_mul, X_pow_dvd_iff] at h
  have h' := h n (by omega)
  simpa [sub_eq_zero, PowerSeries.algebraMap_apply, coeff_C, hn.ne'] using h'

/-- The first coefficient of an arc of a level is a tangent vector at the unit. -/
theorem coeff_mem_tangentSpace {n : ℕ} (hn : 0 < n) {g : ArcGroup k H R}
    (hg : g ∈ level k H R n) :
    (coeff n : R⟦X⟧ →ₗ[R] R).restrictScalars k ∘ₗ g.toAlgHom.toLinearMap ∈ tangentSpace k H R := by
  intro x y
  have h := mul_dvd_mul (mem_level_iff.1 hg x) (mem_level_iff.1 hg y)
  rw [← pow_add, X_pow_dvd_iff] at h
  have h' := h n (by omega)
  simp only [sub_mul, mul_sub, map_sub, PowerSeries.algebraMap_apply, coeff_C_mul, coeff_mul_C,
    coeff_C, hn.ne', if_false] at h'
  simpa [sub_eq_zero, sub_sub] using h'

/-- For a smooth group every tangent vector is the first coefficient of an arc of each level. -/
theorem exists_coeff_eq [Algebra.FormallySmooth k H] {n : ℕ} (hn : 0 < n) {η : H →ₗ[k] R}
    (hη : η ∈ tangentSpace k H R) :
    ∃ g ∈ level k H R n, ∀ x, coeff n (g.toAlgHom x) = η x := by
  let I : Ideal R⟦X⟧ := Ideal.span {X} ^ (n + 1)
  have hI : ∀ {p : R⟦X⟧}, p ∈ I ↔ X ^ (n + 1) ∣ p := fun {p} => by
    rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow]
  have : IsAdicComplete I R⟦X⟧ := by
    let _ : WithIdeal R⟦X⟧ := ⟨Ideal.span {X}⟩
    have h := IsAdic.isAdicComplete_iff (R := R⟦X⟧) (I := Ideal.span {X}) rfl
    exact (is_ideal_adic_pow rfl n.succ_pos).isAdicComplete_iff.2 (h.1 inferInstance)
  let T : H →ₗ[k] R⟦X⟧ :=
    Algebra.linearMap k R⟦X⟧ ∘ₗ counit + (monomial n).restrictScalars k ∘ₗ η
  have hT : ∀ x, T x = algebraMap k R⟦X⟧ (counit x) + X ^ n * C (η x) := fun x => by
    rw [X_pow_eq, ← monomial_zero_eq_C_apply, monomial_mul_monomial, add_zero, one_mul]
    rfl
  have hη₁ : η 1 = 0 := tangentSpace_apply_one ⟨η, hη⟩
  have hTmul : ∀ x y, X ^ (n + 1) ∣ T (x * y) - T x * T y := fun x y => by
    refine ⟨- (X ^ (n - 1) * C (η x) * C (η y)), ?_⟩
    have h2 : (X : R⟦X⟧) ^ n * X ^ n = X ^ (n + 1) * X ^ (n - 1) := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    rw [hT, hT, hT, hη, Bialgebra.counit_mul]
    simp only [PowerSeries.algebraMap_apply, map_mul, map_add]
    linear_combination (-C (η x) * C (η y)) * h2
  obtain ⟨g, hg⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete
    (AlgHom.ofLinearMap ((Ideal.Quotient.mkₐ k I).toLinearMap ∘ₗ T)
      ((congrArg (Ideal.Quotient.mk I) (by simp [hT, hη₁])).trans (map_one _)) fun x y =>
        (Ideal.Quotient.eq.2 (hI.2 (hTmul x y))).trans (map_mul (Ideal.Quotient.mk I) _ _))
  have hg' : ∀ x, X ^ (n + 1) ∣ g x - T x := fun x => hI.1 (Ideal.Quotient.eq.1 congr($hg x))
  refine ⟨Points.ofAlgHom k H g, mem_level_iff.2 fun x => ?_, fun x => ?_⟩
  · rw [Points.toAlgHom_ofAlgHom]
    have h := dvd_add ((pow_dvd_pow X n.le_succ).trans (hg' x)) (dvd_mul_right (X ^ n) (C (η x)))
    rwa [hT, sub_add_eq_sub_sub, sub_add_cancel] at h
  · rw [Points.toAlgHom_ofAlgHom]
    have h := X_pow_dvd_iff.1 (hg' x) n n.lt_succ_self
    rw [map_sub, sub_eq_zero] at h
    simpa [hT, PowerSeries.algebraMap_apply, coeff_C, hn.ne', coeff_X_pow_mul'] using h

section Cocycle

variable {A B : Type*} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [Algebra A B]
  [IsScalarTower k A B]

open Algebra.TensorProduct

variable (k H A B) in
/-- The pullback of arcs along the first projection. -/
abbrev pullLeft : ArcGroup k H B →* ArcGroup k H (B ⊗[A] B) :=
  ArcGroup.map k H ((includeLeft : B →ₐ[A] B ⊗[A] B).restrictScalars k)

variable (k H A B) in
/-- The pullback of arcs along the second projection. -/
abbrev pullRight : ArcGroup k H B →* ArcGroup k H (B ⊗[A] B) :=
  ArcGroup.map k H ((includeRight : B →ₐ[A] B ⊗[A] B).restrictScalars k)

variable (A) in
/-- The one-cocycles of arcs for the descent from `B` to `A`. -/
def IsCocycle (g : ArcGroup k H (B ⊗[A] B)) : Prop :=
  ArcGroup.map k H ((coface₁₃ A B).restrictScalars k) g =
    ArcGroup.map k H ((coface₁₂ A B).restrictScalars k) g *
      ArcGroup.map k H ((coface₂₃ A B).restrictScalars k) g

/-- A cocycle that is twisted stays a cocycle. -/
theorem IsCocycle.twist {g : ArcGroup k H (B ⊗[A] B)} (hc : IsCocycle A g)
    (e : ArcGroup k H B) :
    IsCocycle A (pullLeft k H A B e * g * (pullRight k H A B e)⁻¹) := by
  refine MonoidHom.cocycle_twist (pullLeft k H A B) (pullRight k H A B) _ _ _ ?_ ?_ ?_ hc e <;>
  · refine fun h => Points.toAlgHom_injective (AlgHom.ext fun x => PowerSeries.ext fun n => ?_)
    simp only [coeff_toAlgHom_map]
    rfl

/-- A cocycle of the `n`-th level can be twisted into the next one. -/
theorem exists_twist_mem_level [Algebra.FormallySmooth k H] [Module.FaithfullyFlat A B] {n : ℕ}
    (hn : 0 < n) {g : ArcGroup k H (B ⊗[A] B)} (hg : g ∈ level k H (B ⊗[A] B) n)
    (hc : IsCocycle A g) :
    ∃ e ∈ level k H B n, pullLeft k H A B e * g * (pullRight k H A B e)⁻¹ ∈
      level k H (B ⊗[A] B) (n + 1) := by
  let f : B →ₗ[k] B ⊗[A] B :=
    ((includeRight : B →ₐ[A] B ⊗[A] B).restrictScalars k).toLinearMap -
      ((includeLeft : B →ₐ[A] B ⊗[A] B).restrictScalars k).toLinearMap
  obtain ⟨η, hη, hf⟩ := exists_tangentSpace_lift f (coeff_mem_tangentSpace hn hg) fun x => by
    refine exists_sub_eq_of_amitsur_cocycle ?_
    have h := congrArg (fun u => coeff n (Points.toAlgHom u x)) hc
    simp only [coeff_toAlgHom_mul hn (map_mem_level _ hg) (map_mem_level _ hg),
      coeff_toAlgHom_map] at h
    exact h
  obtain ⟨e, he, hen⟩ := exists_coeff_eq hn hη
  have hl := mul_mem (map_mem_level ((includeLeft : B →ₐ[A] B ⊗[A] B).restrictScalars k) he) hg
  have hr := map_mem_level ((includeRight : B →ₐ[A] B ⊗[A] B).restrictScalars k) he
  refine ⟨e, he, mul_inv_mem_level_iff.2 fun x => X_pow_dvd_iff.2 fun i hi => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
  · exact X_pow_dvd_iff.1 (mul_inv_mem_level_iff.1 (mul_mem hl (inv_mem hr)) x) i hi
  · rw [map_sub, coeff_toAlgHom_mul hn (map_mem_level _ he) hg, coeff_toAlgHom_map,
      coeff_toAlgHom_map, hen]
    refine sub_eq_zero.2 (eq_sub_iff_add_eq'.1 (hf x).symm)

/-- **A one-cocycle of arcs of a smooth group that is the unit at the origin is a coboundary.** -/
theorem exists_eq_inv_mul_of_isCocycle [Algebra.FormallySmooth k H] [Module.FaithfullyFlat A B]
    {g : ArcGroup k H (B ⊗[A] B)} (hg : g ∈ level k H (B ⊗[A] B) 1) (hc : IsCocycle A g) :
    ∃ e : ArcGroup k H B, g = (pullLeft k H A B e)⁻¹ * pullRight k H A B e := by
  let P (n : ℕ) (e : ArcGroup k H B) : Prop :=
    pullLeft k H A B e * g * (pullRight k H A B e)⁻¹ ∈ level k H (B ⊗[A] B) (n + 1)
  have step : ∀ n e, P n e → ∃ e', P (n + 1) e' ∧ e' * e⁻¹ ∈ level k H B (n + 1) := by
    intro n e he
    obtain ⟨u, hu, hu'⟩ := exists_twist_mem_level n.succ_pos he (hc.twist e)
    refine ⟨u * e, ?_, by rwa [mul_inv_cancel_right]⟩
    simpa only [P, map_mul, mul_inv_rev, mul_assoc] using hu'
  choose! F hF hF' using step
  let s : ℕ → ArcGroup k H B := fun n => Nat.rec 1 F n
  have hs : ∀ n, P n (s n) := fun n => by
    induction n with
    | zero => simpa [P, s] using hg
    | succ n ih => exact hF n (s n) ih
  obtain ⟨e, he⟩ := exists_forall_mul_inv_mem_level s fun n => hF' n (s n) (hs n)
  refine ⟨e, eq_inv_mul_of_mul_eq (Points.toAlgHom_injective (AlgHom.ext fun x =>
    PowerSeries.ext fun n => ?_))⟩
  have h : pullLeft k H A B e * g * (pullRight k H A B e)⁻¹ ∈ level k H (B ⊗[A] B) (n + 1) := by
    have := mul_mem (mul_mem (map_mem_level ((includeLeft : B →ₐ[A] B ⊗[A] B).restrictScalars k)
      (he n)) (hs n)) (inv_mem (map_mem_level
        ((includeRight : B →ₐ[A] B ⊗[A] B).restrictScalars k) (he n)))
    simpa [mul_assoc] using this
  rw [← sub_eq_zero, ← map_sub]
  exact X_pow_dvd_iff.1 (mul_inv_mem_level_iff.1 h x) n n.lt_succ_self

end Cocycle

end AlgebraicGeometry.ArcGroup

end
