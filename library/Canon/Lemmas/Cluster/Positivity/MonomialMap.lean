/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.Positivity.PushDegree
import Mathlib.Data.Finsupp.Interval

/-!
# Automorphisms of a completed torus given by multiplicative maps

A skew form on degrees consists of an exponent `P u` and a linear form `ν u` for every degree `u`,
with `ν u (P v) = -ν v (P u)`.  A monomial map gives to each exponent `m` a series `F m` with
constant term one, multiplicatively; it stands for the automorphism `z ^ m ↦ z ^ m * F m`, which
sends `X ^ u` to `X ^ u * F (P u)`.  These maps form a monoid in which `F * G` applies `F` first.

## Main definitions

* `Cluster.Positivity.SkewForm`, `Cluster.Positivity.MonomialMap`;
* `Cluster.Positivity.MonomialMap.act`: the action on series;
* `Cluster.Positivity.MonomialMap.pull`: pulling back along maps of degrees and exponents.
-/

namespace Cluster.Positivity

open Finset

/-- An exponent and a linear form for every degree, additive and skew with respect to each
other. -/
structure SkewForm (σ V : Type*) [AddCommGroup V] where
  /-- The exponent of a degree. -/
  expo : (σ →₀ ℕ) →+ V
  /-- The linear form of a degree. -/
  normal : (σ →₀ ℕ) →+ V →+ ℚ
  /-- The pairing is skew. -/
  normal_expo : ∀ u v, normal u (expo v) = -normal v (expo u)

variable {σ τ V W : Type*} [AddCommGroup V] [AddCommGroup W]

namespace SkewForm

/-- A degree pairs to zero with itself. -/
theorem normal_expo_self (S : SkewForm σ V) (u : σ →₀ ℕ) : S.normal u (S.expo u) = 0 := by
  linarith [S.normal_expo u u]

end SkewForm

/-- The finite part of a series on a finite set of degrees. -/
noncomputable def seriesPart (s : Finset (σ →₀ ℕ)) (f : MvPowerSeries σ ℚ) : MvPowerSeries σ ℚ :=
  ∑ p ∈ s, MvPowerSeries.monomial p (MvPowerSeries.coeff p f)

/-- The finite part agrees with the series on its degrees. -/
theorem seriesAgree_seriesPart (s : Finset (σ →₀ ℕ)) (f : MvPowerSeries σ ℚ) :
    SeriesAgree (s : Set (σ →₀ ℕ)) (seriesPart s f) f := by
  classical
  intro ν hν
  rw [seriesPart, map_sum, Finset.sum_eq_single ν]
  · rw [MvPowerSeries.coeff_monomial_same]
  · intro p _ hp
    rw [MvPowerSeries.coeff_monomial_ne (Ne.symm hp)]
  · exact fun h => absurd (Finset.mem_coe.1 hν) h

/-- An automorphism `z ^ m ↦ z ^ m * F m` of the completed torus of a skew form. -/
structure MonomialMap (S : SkewForm σ V) where
  /-- The series of an exponent. -/
  toFun : V → MvPowerSeries σ ℚ
  /-- The exponent zero is fixed. -/
  map_zero' : toFun 0 = 1
  /-- The map is multiplicative. -/
  map_add' : ∀ a b, toFun (a + b) = toFun a * toFun b
  /-- The constant terms are one. -/
  constantCoeff' : ∀ m, MvPowerSeries.constantCoeff (toFun m) = 1

namespace MonomialMap

variable {S : SkewForm σ V}

/-- A monomial map is determined by its series. -/
theorem ext {F G : MonomialMap S} (h : ∀ m, F.toFun m = G.toFun m) : F = G := by
  cases F
  cases G
  simp only [mk.injEq]
  exact funext h

/-- The constant term of a series of a monomial map. -/
theorem coeff_zero (F : MonomialMap S) (m : V) : MvPowerSeries.coeff 0 (F.toFun m) = 1 := by
  rw [MvPowerSeries.coeff_zero_eq_constantCoeff]
  exact F.constantCoeff' m

/-- The coefficients of the image of a series. -/
noncomputable def actFun (F : MonomialMap S) (f : MvPowerSeries σ ℚ) : MvPowerSeries σ ℚ :=
  fun ν => open Classical in ∑ p ∈ antidiagonal ν,
    MvPowerSeries.coeff p.1 f * MvPowerSeries.coeff p.2 (F.toFun (S.expo p.1))

/-- The coefficient of the image of a series. -/
theorem coeff_actFun [DecidableEq σ] (F : MonomialMap S) (f : MvPowerSeries σ ℚ) (ν : σ →₀ ℕ) :
    MvPowerSeries.coeff ν (F.actFun f) = ∑ p ∈ antidiagonal ν,
      MvPowerSeries.coeff p.1 f * MvPowerSeries.coeff p.2 (F.toFun (S.expo p.1)) := by
  simp only [actFun, MvPowerSeries.coeff_apply]
  exact Finset.sum_congr (by ext; simp) fun _ _ => rfl

/-- The image of a monomial. -/
theorem actFun_monomial (F : MonomialMap S) (p : σ →₀ ℕ) (c : ℚ) :
    F.actFun (MvPowerSeries.monomial p c) =
      MvPowerSeries.monomial p c * F.toFun (S.expo p) := by
  classical
  ext ν
  rw [coeff_actFun, MvPowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hq : q.1 = p
  · rw [hq]
  · rw [MvPowerSeries.coeff_monomial_ne hq, zero_mul, zero_mul]

/-- The image of a sum. -/
theorem actFun_add (F : MonomialMap S) (f g : MvPowerSeries σ ℚ) :
    F.actFun (f + g) = F.actFun f + F.actFun g := by
  classical
  ext ν
  simp only [coeff_actFun, map_add, add_mul, Finset.sum_add_distrib]

/-- The image of zero. -/
theorem actFun_zero (F : MonomialMap S) : F.actFun 0 = 0 := by
  classical
  ext ν
  simp [coeff_actFun]

/-- The image of a finite sum. -/
theorem actFun_sum {κ : Type*} (F : MonomialMap S) (s : Finset κ)
    (f : κ → MvPowerSeries σ ℚ) : F.actFun (∑ i ∈ s, f i) = ∑ i ∈ s, F.actFun (f i) :=
  map_sum (⟨⟨F.actFun, F.actFun_zero⟩, F.actFun_add⟩ :
    MvPowerSeries σ ℚ →+ MvPowerSeries σ ℚ) f s

/-- The images of agreeing series by agreeing maps agree. -/
theorem seriesAgree_actFun {D : Set (σ →₀ ℕ)} (hD : IsLowerSet D) {F G : MonomialMap S}
    (hFG : ∀ m, SeriesAgree D (F.toFun m) (G.toFun m)) {f g : MvPowerSeries σ ℚ}
    (hfg : SeriesAgree D f g) : SeriesAgree D (F.actFun f) (G.actFun g) := by
  classical
  intro ν hν
  rw [coeff_actFun, coeff_actFun]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [mem_antidiagonal] at hp
  rw [hfg p.1 (hD (hp ▸ le_self_add) hν), hFG _ p.2 (hD (hp ▸ le_add_self) hν)]

/-- The image of a product of two finite parts. -/
theorem actFun_seriesPart_mul (F : MonomialMap S) (s : Finset (σ →₀ ℕ))
    (f g : MvPowerSeries σ ℚ) :
    F.actFun (seriesPart s f * seriesPart s g) =
      F.actFun (seriesPart s f) * F.actFun (seriesPart s g) := by
  simp only [seriesPart, Finset.sum_mul, Finset.mul_sum, actFun_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  simp only [MvPowerSeries.monomial_mul_monomial, actFun_monomial, map_add, F.map_add']
  rw [← MvPowerSeries.monomial_mul_monomial]
  ring

/-- The automorphism of series of a monomial map. -/
noncomputable def act (F : MonomialMap S) : MvPowerSeries σ ℚ →+* MvPowerSeries σ ℚ where
  toFun := F.actFun
  map_zero' := F.actFun_zero
  map_add' := F.actFun_add
  map_one' := by
    show F.actFun 1 = 1
    rw [← MvPowerSeries.monomial_zero_one, F.actFun_monomial, map_zero, F.map_zero', mul_one]
  map_mul' f g := by
    classical
    ext ν
    have hD : IsLowerSet ((Finset.Iic ν : Finset (σ →₀ ℕ)) : Set (σ →₀ ℕ)) := by
      rw [Finset.coe_Iic]
      exact isLowerSet_Iic ν
    have hf := seriesAgree_seriesPart (Finset.Iic ν) f
    have hg := seriesAgree_seriesPart (Finset.Iic ν) g
    have hFF : ∀ m, SeriesAgree ((Finset.Iic ν : Finset (σ →₀ ℕ)) : Set (σ →₀ ℕ))
        (F.toFun m) (F.toFun m) := fun m => SeriesAgree.refl _
    have hν : ν ∈ ((Finset.Iic ν : Finset (σ →₀ ℕ)) : Set (σ →₀ ℕ)) := by simp
    rw [seriesAgree_actFun hD hFF (SeriesAgree.mul hD hf hg).symm ν hν, actFun_seriesPart_mul]
    exact SeriesAgree.mul hD (seriesAgree_actFun hD hFF hf) (seriesAgree_actFun hD hFF hg) ν hν

/-- The coefficient of the image of a series. -/
theorem coeff_act [DecidableEq σ] (F : MonomialMap S) (f : MvPowerSeries σ ℚ) (ν : σ →₀ ℕ) :
    MvPowerSeries.coeff ν (F.act f) = ∑ p ∈ antidiagonal ν,
      MvPowerSeries.coeff p.1 f * MvPowerSeries.coeff p.2 (F.toFun (S.expo p.1)) :=
  F.coeff_actFun f ν

/-- The image of a monomial. -/
theorem act_monomial (F : MonomialMap S) (p : σ →₀ ℕ) (c : ℚ) :
    F.act (MvPowerSeries.monomial p c) = MvPowerSeries.monomial p c * F.toFun (S.expo p) :=
  F.actFun_monomial p c

/-- The constant term of an image. -/
theorem constantCoeff_act (F : MonomialMap S) (f : MvPowerSeries σ ℚ) :
    MvPowerSeries.constantCoeff (F.act f) = MvPowerSeries.constantCoeff f := by
  classical
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_act]
  simp [F.constantCoeff']

/-- Agreement on a set of degrees. -/
def Agree (D : Set (σ →₀ ℕ)) (F G : MonomialMap S) : Prop :=
  ∀ m, SeriesAgree D (F.toFun m) (G.toFun m)

/-- The images of agreeing series by agreeing maps agree. -/
theorem Agree.act {D : Set (σ →₀ ℕ)} (hD : IsLowerSet D) {F G : MonomialMap S}
    (hFG : Agree D F G) {f g : MvPowerSeries σ ℚ} (hfg : SeriesAgree D f g) :
    SeriesAgree D (F.act f) (G.act g) :=
  seriesAgree_actFun hD hFG hfg

noncomputable instance : One (MonomialMap S) :=
  ⟨⟨fun _ => 1, rfl, fun _ _ => (mul_one 1).symm, fun _ => map_one _⟩⟩

/-- The series of the identity. -/
theorem one_toFun (m : V) : (1 : MonomialMap S).toFun m = 1 := rfl

/-- The identity fixes every series. -/
theorem act_one (f : MvPowerSeries σ ℚ) : (1 : MonomialMap S).act f = f := by
  classical
  ext ν
  rw [coeff_act, Finset.sum_eq_single (ν, 0)]
  · simp [one_toFun]
  · intro p hp hne
    rw [one_toFun, MvPowerSeries.coeff_one, if_neg, mul_zero]
    intro h0
    rw [mem_antidiagonal, h0, add_zero] at hp
    exact hne (Prod.ext hp h0)
  · exact fun h => absurd (mem_antidiagonal.2 (add_zero ν)) h

/-- The composite applies the left factor first. -/
noncomputable instance : Mul (MonomialMap S) :=
  ⟨fun F G =>
    { toFun := fun m => G.toFun m * G.act (F.toFun m)
      map_zero' := by simp [F.map_zero', G.map_zero']
      map_add' := fun a b => by
        rw [G.map_add', F.map_add', map_mul]
        ring
      constantCoeff' := fun m => by
        rw [map_mul, G.constantCoeff', constantCoeff_act, F.constantCoeff', one_mul] }⟩

/-- The series of a composite. -/
theorem mul_toFun (F G : MonomialMap S) (m : V) :
    (F * G).toFun m = G.toFun m * G.act (F.toFun m) := rfl

/-- The action of a composite. -/
theorem act_mul (F G : MonomialMap S) (f : MvPowerSeries σ ℚ) :
    (F * G).act f = G.act (F.act f) := by
  classical
  ext ν
  have hD : IsLowerSet ((Finset.Iic ν : Finset (σ →₀ ℕ)) : Set (σ →₀ ℕ)) := by
    rw [Finset.coe_Iic]
    exact isLowerSet_Iic ν
  have hf := (seriesAgree_seriesPart (Finset.Iic ν) f).symm
  have hν : ν ∈ ((Finset.Iic ν : Finset (σ →₀ ℕ)) : Set (σ →₀ ℕ)) := by simp
  rw [Agree.act hD (F := F * G) (G := F * G) (fun _ => SeriesAgree.refl _) hf ν hν,
    Agree.act hD (F := G) (G := G) (fun _ => SeriesAgree.refl _)
      (Agree.act hD (F := F) (G := F) (fun _ => SeriesAgree.refl _) hf) ν hν]
  simp only [seriesPart, map_sum, act_monomial, map_mul, mul_toFun]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mul_assoc]

noncomputable instance : Monoid (MonomialMap S) where
  mul_assoc F G H := ext fun m => by
    simp only [mul_toFun, act_mul, map_mul]
    ring
  one_mul G := ext fun m => by simp [mul_toFun, one_toFun]
  mul_one F := ext fun m => by simp [mul_toFun, one_toFun, act_one]

namespace Agree

variable {D : Set (σ →₀ ℕ)} {F G H F' G' : MonomialMap S}

/-- Agreement is reflexive. -/
theorem refl (F : MonomialMap S) : Agree D F F := fun _ => SeriesAgree.refl _

/-- Agreement is symmetric. -/
theorem symm (h : Agree D F G) : Agree D G F := fun m => (h m).symm

/-- Agreement is transitive. -/
theorem trans (h : Agree D F G) (h' : Agree D G H) : Agree D F H := fun m => (h m).trans (h' m)

/-- Agreement passes to composites. -/
theorem mul (hD : IsLowerSet D) (h : Agree D F F') (h' : Agree D G G') :
    Agree D (F * G) (F' * G') := fun m => by
  simp only [mul_toFun]
  exact SeriesAgree.mul hD (h' m) (Agree.act hD h' (h m))

/-- Agreement restricts to smaller sets. -/
theorem mono {D' : Set (σ →₀ ℕ)} (hsub : D' ⊆ D) (h : Agree D F G) : Agree D' F G :=
  fun m ν hν => h m ν (hsub hν)

end Agree

/-! ### Pulling back -/

variable {T : SkewForm τ W} {π : (τ →₀ ℕ) →+ (σ →₀ ℕ)} (hπ : Function.Injective π)
  (Λ : V →+ W) (hΛ : ∀ u, Λ (S.expo (π u)) = T.expo u)

/-- The pullback of a monomial map along maps of degrees and of exponents. -/
noncomputable def pull (F : MonomialMap T) : MonomialMap S where
  toFun m := pushDegree hπ (F.toFun (Λ m))
  map_zero' := by rw [map_zero, F.map_zero', map_one]
  map_add' a b := by rw [map_add, F.map_add', map_mul]
  constantCoeff' m := by
    have h := coeff_pushDegree hπ (F.toFun (Λ m)) 0
    rw [map_zero, F.coeff_zero] at h
    rwa [MvPowerSeries.coeff_zero_eq_constantCoeff] at h

include hΛ in
/-- The action of a pullback on pushed series. -/
theorem act_pull (F : MonomialMap T) (f : MvPowerSeries τ ℚ) :
    (F.pull (S := S) hπ Λ).act (pushDegree hπ f) = pushDegree hπ (F.act f) := by
  classical
  ext ν
  set s : Finset (τ →₀ ℕ) := (Finset.Iic ν).preimage π hπ.injOn
  have hs : (s : Set (τ →₀ ℕ)) = π ⁻¹' Set.Iic ν := by
    ext u
    simp [s]
  have hlow : IsLowerSet (π ⁻¹' Set.Iic ν) := fun a b hba (ha : π a ≤ ν) => by
    obtain ⟨c, rfl⟩ := exists_add_of_le hba
    exact (le_self_add.trans (map_add π b c).ge).trans ha
  have hf : SeriesAgree (π ⁻¹' Set.Iic ν) f (seriesPart s f) :=
    hs ▸ (seriesAgree_seriesPart s f).symm
  have hν : ν ∈ Set.Iic ν := Set.self_mem_Iic
  rw [Agree.act (isLowerSet_Iic ν) (F := F.pull (S := S) hπ Λ) (G := F.pull hπ Λ) (Agree.refl _)
      (hf.pushDegree hπ) ν hν,
    (Agree.act hlow (F := F) (G := F) (Agree.refl _) hf).pushDegree hπ ν hν]
  simp only [seriesPart, map_sum, act_monomial, map_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hmono : pushDegree hπ (MvPowerSeries.monomial u (MvPowerSeries.coeff u f)) =
      MvPowerSeries.monomial (π u) (MvPowerSeries.coeff u f) := by
    ext w
    by_cases h : ∃ a, π a = w
    · obtain ⟨a, rfl⟩ := h
      rw [coeff_pushDegree, MvPowerSeries.coeff_monomial, MvPowerSeries.coeff_monomial]
      simp only [hπ.eq_iff]
    · push Not at h
      rw [coeff_pushDegree_of_notMem hπ _ h, MvPowerSeries.coeff_monomial, if_neg (h u).symm]
  rw [hmono, act_monomial]
  rw [show (F.pull (S := S) hπ Λ).toFun (S.expo (π u)) = pushDegree hπ (F.toFun (T.expo u)) by
    rw [← hΛ]; rfl]

include hΛ in
/-- Pulling back respects composites. -/
theorem pull_mul (F G : MonomialMap T) :
    (F * G).pull (S := S) hπ Λ = F.pull hπ Λ * G.pull hπ Λ := ext fun m => by
  show pushDegree hπ ((F * G).toFun (Λ m)) = _ * (G.pull hπ Λ).act (pushDegree hπ (F.toFun (Λ m)))
  rw [act_pull hπ Λ hΛ, mul_toFun, map_mul]
  rfl

/-- The pullback of the identity. -/
theorem pull_one : (1 : MonomialMap T).pull (S := S) hπ Λ = 1 :=
  ext fun _ => map_one (pushDegree hπ)

include hΛ in
/-- Pulling back respects products of lists. -/
theorem pull_list_prod {κ : Type*} (f : κ → MonomialMap T) (l : List κ) :
    ((l.map f).prod).pull (S := S) hπ Λ = (l.map fun x => (f x).pull hπ Λ).prod := by
  induction l with
  | nil => simp [pull_one]
  | cons a l ih => rw [List.map_cons, List.prod_cons, pull_mul hπ Λ hΛ, ih, List.map_cons,
      List.prod_cons]

/-- Pulling back keeps agreement. -/
theorem Agree.pull {D : Set (σ →₀ ℕ)} {F G : MonomialMap T} (h : Agree (π ⁻¹' D) F G) :
    Agree D (F.pull (S := S) hπ Λ) (G.pull hπ Λ) :=
  fun m => (h (Λ m)).pushDegree hπ

end MonomialMap

end Cluster.Positivity
