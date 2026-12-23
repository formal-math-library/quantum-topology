/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Checks.BrokenLinePaths
import Canon.Lemmas.Cluster.LatticeScattering.Consistent

/-!
# Theta functions in the coordinates of the exponents and of the walls

The broken lines of `Cluster.LatticeBrokenLine`, in the coordinates of the exponents, scale to those
of `Cluster.MultiplierBrokenLine`, and so the theta functions agree.

## Main definition

* `Cluster.LatticeBrokenLine.scaleEquiv`: the correspondence of the broken lines.

## Main statement

* `Cluster.theta_eq_multiplierTheta`.
-/

open Matrix Set

noncomputable section

namespace Cluster

variable {ι : Type*} [Fintype ι] {ex : Finset ι} {d : ex → ℕ+} {e : ι → ℕ+} {B : Matrix ι ex ℤ}
  {k : Type*} [CommRing k] {𝔇 : LatticeDiagram d k}

/-- A product over no elements. -/
private theorem finprod_eq_one_of_forall_not {α M : Type*} [CommMonoid M] {P : α → Prop}
    (hP : ∀ a, ¬P a) (f : α → M) : ∏ᶠ (a) (_ : P a), f a = 1 := by
  simp [hP]

/-- The product of the functions at a point whose walls all have functions in `ŷ ^ n` is a series in
`ŷ ^ n`, that of the scaled walls. -/
theorem finprod_subst_eq (h : IsWallScaling d e B) {n : ex →₀ ℕ} (hn : n ≠ 0) {x : ι → ℝ}
    (hx : ∀ W ∈ 𝔇.walls, x ∈ W.support → W.exponent = n) (g : ι → ℤ) (N : ℕ) :
    (∏ᶠ (W : LatticeWall d k) (_ : W ∈ 𝔇.walls ∧ x ∈ W.support ∧ W.IsNontrivial (N + 1)),
        PowerSeries.subst (MvPowerSeries.monomial W.exponent (1 : k))
          (W.series ^ (W.normal ⬝ᵥ g).natAbs)) =
      PowerSeries.subst (MvPowerSeries.monomial n (1 : k)) (∏ᶠ (V : Wall (scaledMatrix e B) k)
        (_ : V ∈ (latticeDiagramEquiv h 𝔇).walls ∧ wallPoint e x ∈ V.support ∧ V.NontrivialAt N),
        V.series ^ (dualNormalPairing e n (dualBasisPoint e g)).natAbs) := by
  obtain ⟨L, hL⟩ := h.exists_mul_eq
  set S : Set (LatticeWall d k) := {W | W ∈ 𝔇.walls ∧ x ∈ W.support ∧ W.IsNontrivial (N + 1)}
  have hS : S.Finite := (𝔇.finite_isNontrivial (N + 1)).subset fun W hW => ⟨hW.1, hW.2.2⟩
  have hS' : {V : Wall (scaledMatrix e B) k | V ∈ (latticeDiagramEquiv h 𝔇).walls ∧
      wallPoint e x ∈ V.support ∧ V.NontrivialAt N} = latticeWallEquiv h '' S := by
    ext V
    obtain ⟨W, rfl⟩ := (latticeWallEquiv h).surjective V
    rw [(latticeWallEquiv h).injective.mem_set_image]
    simp only [S, mem_ofPred_eq, mem_scaled_walls, wallPoint_mem_wall,
      nontrivialAt_latticeWallEquiv]
  change (∏ᶠ W ∈ S, _) = PowerSeries.subst _ (∏ᶠ V ∈
    {V : Wall (scaledMatrix e B) k | V ∈ (latticeDiagramEquiv h 𝔇).walls ∧
      wallPoint e x ∈ V.support ∧ V.NontrivialAt N}, _)
  have hs := PowerSeries.HasSubst.monomial hn (1 : k)
  have hmap (f : LatticeWall d k → PowerSeries k) :
      PowerSeries.subst (MvPowerSeries.monomial n (1 : k)) (∏ᶠ W ∈ S, f W) =
        ∏ᶠ W ∈ S, PowerSeries.subst (MvPowerSeries.monomial n (1 : k)) (f W) := by
    rw [← PowerSeries.coe_substAlgHom hs]
    exact MonoidHom.map_finprod_mem f (MonoidHomClass.toMonoidHom (PowerSeries.substAlgHom hs)) hS
  rw [hS', finprod_mem_image (latticeWallEquiv h).injective.injOn, hmap]
  refine finprod_mem_congr rfl fun W hW => ?_
  obtain rfl := hx W hW.1 hW.2.1
  rw [latticeWallEquiv_series, W.dualNormalPairing_dualBasisPoint hL]

/-- The terms of another exponent at a point off the singular locus scale to the bends of the
library. -/
theorem isMultiplierBend_wallPoint_iff (h : IsWallScaling d e B) {x : ι → ℝ}
    (hx : x ∉ 𝔇.singularLocus) {p p' : k × (ι → ℤ)} (hne : p'.2 ≠ p.2) :
    (latticeDiagramEquiv h 𝔇).IsMultiplierBend e (wallPoint e x) p.1 (dualBasisPoint e p.2) p'.1
      (dualBasisPoint e p'.2) ↔ 𝔇.IsTerm B x p p' := by
  have hexp (n : ex →₀ ℕ) (j : ℕ) :
      dualBasisPoint e p.2 + j • wallExponent (scaledMatrix e B) n =
        dualBasisPoint e (p.2 + wallExponent B (j • n)) := by
    rw [dualBasisPoint_add, ← wallExponent_scaledMatrix, wallExponent_nsmul]
  classical
  constructor
  · rintro ⟨n, hn, j, hj, hm, hc, hc0⟩
    by_cases hw : ∃ W ∈ 𝔇.walls, x ∈ W.support
    · have hn' (W : LatticeWall d k) (hW : W ∈ 𝔇.walls) (hxW : x ∈ W.support) :
          W.exponent = n :=
        hn (latticeWallEquiv h W) ((mem_scaled_walls h 𝔇 W).2 hW)
          ((wallPoint_mem_wall h W x).2 hxW)
      obtain ⟨W, hW, hxW⟩ := hw
      have hn0 : n ≠ 0 := hn' W hW hxW ▸ ne_zero_of_gcd_eq_one W.exponent_primitive
      refine ⟨j • n, dualBasisHom_injective e (hm.trans (hexp n j)), hc0, ?_⟩
      rw [finprod_subst_eq h hn0 hn', coeff_subst_monomial_nsmul hn0, map_nsmul, smul_eq_mul]
      exact hc
    · refine (hc0 ?_).elim
      rw [hc, finprod_eq_one_of_forall_not fun V hV => hw ((wallPoint_mem_support h 𝔇 x).1
        (mem_biUnion hV.1 hV.2.1)), PowerSeries.coeff_one, if_neg hj.ne', mul_zero]
  · rintro ⟨ν, hν, hc0, hc⟩
    have hν0 : ν ≠ 0 := fun h0 => hne (by rw [hν, h0, wallExponent_zero, add_zero])
    obtain ⟨W, hW, hxW⟩ : ∃ W ∈ 𝔇.walls, x ∈ W.support := by
      by_contra hw
      refine hc0 ?_
      rw [hc, finprod_eq_one_of_forall_not fun V hV => hw ⟨V, hV.1, hV.2.1⟩,
        MvPowerSeries.coeff_one, if_neg hν0, mul_zero]
    have hn0 := ne_zero_of_gcd_eq_one W.exponent_primitive
    have hn (V : Wall (scaledMatrix e B) k) (hV : V ∈ (latticeDiagramEquiv h 𝔇).walls)
        (hxV : wallPoint e x ∈ V.support) : V.normal = W.exponent :=
      ScatteringDiagram.normal_eq_of_notMem ((wallPoint_mem_singularLocus h 𝔇 x).not.2 hx)
        ((mem_scaled_walls h 𝔇 W).2 hW) hV ((wallPoint_mem_wall h W x).2 hxW) hxV
    have hn' (V : LatticeWall d k) (hV : V ∈ 𝔇.walls) (hxV : x ∈ V.support) :
        V.exponent = W.exponent :=
      hn (latticeWallEquiv h V) ((mem_scaled_walls h 𝔇 V).2 hV)
        ((wallPoint_mem_wall h V x).2 hxV)
    rw [finprod_subst_eq h hn0 hn'] at hc
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, ν = j • W.exponent := by
      by_contra! hj
      rw [coeff_subst_monomial_eq_zero hn0 _ hj, mul_zero] at hc
      exact hc0 hc
    refine ⟨W.exponent, hn, j, Nat.pos_of_ne_zero fun h0 => hν0 (by rw [h0, zero_smul]), ?_, ?_,
      hc0⟩
    · rw [hexp, ← hν]
    · rw [coeff_subst_monomial_nsmul hn0, map_nsmul, smul_eq_mul] at hc
      exact hc

variable {g : ι → ℤ} {Q : ι → ℝ}

/-- A scaled exponent is zero only for the exponent zero. -/
theorem dualBasisPoint_eq_zero_iff (e : ι → ℕ+) (g : ι → ℤ) : dualBasisPoint e g = 0 ↔ g = 0 :=
  map_eq_zero_iff (dualBasisHom e) (dualBasisHom_injective e)

/-- The path of a broken line scales to a proper map. -/
theorem LatticeBrokenLine.isProperMap (γ : LatticeBrokenLine 𝔇 B g Q) (e : ι → ℕ+) :
    IsProperMap fun t => wallPoint e (γ.path t) := by
  obtain ⟨a, ha⟩ : ∃ a : ℝ, ∀ r ∈ insert 0 γ.breaks, a ≤ r := (insert 0 γ.breaks).bddBelow
  have ha0 : a ≤ 0 := ha 0 (Finset.mem_insert_self ..)
  have har (r : ℝ) (hr : r ∈ γ.breaks) : a ≤ r := ha r (Finset.mem_insert_of_mem hr)
  have hmin (t : Iic (0 : ℝ)) : (⟨min (t : ℝ) 0, min_le_right (t : ℝ) 0⟩ : Iic (0 : ℝ)) = t :=
    Subtype.ext (min_eq_left t.2)
  have key := Checks.BrokenLinePath.isProperMap_of_velocity
    (P := fun t => wallPoint e (γ.path ⟨min (t : ℝ) 0, min_le_right (t : ℝ) 0⟩))
    ((wallPoint e).continuous.comp (γ.continuous.comp
      ((continuous_id.min continuous_const).subtype_mk _)))
    (v := wallPoint e fun i => (g i : ℝ)) (a := a) (fun h0 => γ.exponent_ne_zero ?_) fun t ht => ?_
  · simpa only [hmin] using key
  · rw [map_eq_zero_iff _ (wallPoint e).injective] at h0
    exact funext fun i => Int.cast_eq_zero.1 (congrFun h0 i)
  · have hv := γ.velocity ⟨a, ha0⟩ ⟨t, ht.trans ha0⟩ fun r hr =>
      iff_of_false (not_lt.2 (har r hr)) (not_lt.2 (ht.trans (har r hr)))
    rw [γ.monomial_first ⟨t, ht.trans ha0⟩ fun r hr => ht.trans (har r hr)] at hv
    have h1 : (⟨min (t : ℝ) 0, min_le_right (t : ℝ) 0⟩ : Iic (0 : ℝ)) = ⟨t, ht.trans ha0⟩ :=
      hmin ⟨t, ht.trans ha0⟩
    have h2 : (⟨min a 0, min_le_right a 0⟩ : Iic (0 : ℝ)) = ⟨a, ha0⟩ := hmin ⟨a, ha0⟩
    rw [h1, h2, ← map_smul, ← map_add, sub_eq_iff_eq_add.1 hv]
    congr 1
    module

open Checks.BrokenLinePath in
/-- The scaled broken line. -/
def LatticeBrokenLine.scale (h : IsWallScaling d e B) (hQ : ∀ W ∈ 𝔇.walls, Q ∉ W.support)
    (γ : LatticeBrokenLine 𝔇 B g Q) :
    PathLine (latticeDiagramEquiv h 𝔇) e (dualBasisPoint e g) (wallPoint e Q) where
  path t := wallPoint e (γ.path t)
  breaks := γ.breaks
  monomial t := ((γ.monomial t).1, dualBasisPoint e (γ.monomial t).2)
  hasMultipliers := h.hasMultipliers
  initial_mem := isMultiplierExponent_dualBasisPoint e g
  initial_ne_zero := (dualBasisPoint_eq_zero_iff e g).not.2 γ.exponent_ne_zero
  endpoint_notMem := fun hmem => by
    obtain ⟨W, hW, hQW⟩ := (wallPoint_mem_support h 𝔇 Q).1 hmem
    exact hQ W hW hQW
  breaks_neg := γ.breaks_neg
  isProperMap := γ.isProperMap e
  avoids_singularLocus t := (wallPoint_mem_singularLocus h 𝔇 _).not.2 (γ.notMem_singularLocus t)
  monomial_eq s t hst := by rw [γ.monomial_eq s t hst]
  path_zero := by rw [γ.path_zero]
  monomial_first t ht := by rw [γ.monomial_first t ht]
  velocity s t hst := by
    rw [← map_sub, γ.velocity s t hst, map_smul, wallPoint_intCast]
  bend s t hs hst hr := by
    have hne := γ.exponent_ne s t hs hst hr
    exact ⟨(dualBasisHom_injective e).ne hne, (isMultiplierBend_wallPoint_iff h
      (γ.notMem_singularLocus s) hne).2 (γ.isTerm s t hs hst hr)⟩

/-- A scaled broken line determines the broken line. -/
theorem LatticeBrokenLine.scale_injective (h : IsWallScaling d e B)
    (hQ : ∀ W ∈ 𝔇.walls, Q ∉ W.support) :
    Function.Injective (LatticeBrokenLine.scale h hQ : LatticeBrokenLine 𝔇 B g Q → _) := by
  intro γ γ' hγ
  have h1 := congrArg Checks.BrokenLinePath.PathLine.path hγ
  have h2 := congrArg Checks.BrokenLinePath.PathLine.monomial hγ
  refine LatticeBrokenLine.ext (funext fun t => (wallPoint e).injective (congrFun h1 t))
    (congrArg Checks.BrokenLinePath.PathLine.breaks hγ :) (funext fun t => ?_)
  exact Prod.ext (congrArg Prod.fst (congrFun h2 t) :)
    (dualBasisHom_injective e (congrArg Prod.snd (congrFun h2 t) :))

open Checks.BrokenLinePath in
/-- The exponents of a broken line of the library lie in `M°`. -/
theorem isMultiplierExponent_monomial (h : IsWallScaling d e B) {m₀ : ι → ℤ} {P : ι → ℝ}
    {𝔇 : ScatteringDiagram (scaledMatrix e B) k} (x : PathLine 𝔇 e m₀ P) (t : Iic (0 : ℝ)) :
    IsMultiplierExponent e (x.monomial t).2 := by
  induction hn : (x.breaks.filter (· < (t : ℝ))).card using Nat.strong_induction_on
    generalizing t with
  | _ n ih =>
    rcases (x.breaks.filter (· < (t : ℝ))).eq_empty_or_nonempty with hempty | hne
    · rw [x.monomial_first t fun r hr => not_lt.1 fun hlt =>
        Finset.notMem_empty r (hempty ▸ Finset.mem_filter.2 ⟨hr, hlt⟩)]
      exact x.initial_mem
    · obtain ⟨s, hs, hmax⟩ := (x.breaks.filter (· < (t : ℝ))).exists_max_image id hne
      obtain ⟨hsb, hst⟩ := Finset.mem_filter.1 hs
      obtain ⟨-, n, -, j, -, hm, -⟩ := x.bend ⟨s, (x.breaks_neg s hsb).le⟩ t hsb hst fun r hr =>
        (lt_or_ge r t).imp_left fun hrt => hmax r (Finset.mem_filter.2 ⟨hr, hrt⟩)
      rw [hm, ← wallExponent_nsmul]
      refine h.hasMultipliers.add_wallExponent (ih _ ?_ _ rfl) _
      rw [← hn]
      refine Finset.card_lt_card ⟨fun r hr => ?_, fun hsub => ?_⟩
      · obtain ⟨hrb, hrs⟩ := Finset.mem_filter.1 hr
        exact Finset.mem_filter.2 ⟨hrb, hrs.trans hst⟩
      · exact lt_irrefl s (Finset.mem_filter.1 (hsub hs)).2

/-- Every broken line of the library is a scaled one. -/
theorem LatticeBrokenLine.scale_surjective (h : IsWallScaling d e B)
    (hQ : ∀ W ∈ 𝔇.walls, Q ∉ W.support) :
    Function.Surjective (LatticeBrokenLine.scale h hQ : LatticeBrokenLine 𝔇 B g Q → _) := by
  intro x
  choose m hm using fun t => (isMultiplierExponent_monomial h x t).exists_dualBasisPoint_eq
  have hpath (t : Iic (0 : ℝ)) : wallPoint e ((wallPoint e).symm (x.path t)) = x.path t :=
    (wallPoint e).apply_symm_apply _
  have hsing (t : Iic (0 : ℝ)) : (wallPoint e).symm (x.path t) ∉ 𝔇.singularLocus := by
    rw [← wallPoint_mem_singularLocus h, hpath]
    exact x.avoids_singularLocus t
  have hne (s t : Iic (0 : ℝ)) (hs : (s : ℝ) ∈ x.breaks) (hst : s < t)
      (hr : ∀ r ∈ x.breaks, r ≤ s ∨ t ≤ r) : m t ≠ m s := fun h0 =>
    (x.bend s t hs hst hr).1 (by rw [← hm, ← hm, h0])
  refine ⟨{ path := fun t => (wallPoint e).symm (x.path t)
            breaks := x.breaks
            monomial := fun t => ((x.monomial t).1, m t)
            exponent_ne_zero := (dualBasisPoint_eq_zero_iff e g).not.1 x.initial_ne_zero
            breaks_neg := x.breaks_neg
            continuous := (wallPoint e).symm.continuous.comp x.isProperMap.continuous
            path_zero := by rw [x.path_zero, ContinuousLinearEquiv.symm_apply_apply]
            notMem_singularLocus := hsing
            monomial_eq := fun s t hst => ?_
            monomial_first := fun t ht => ?_
            velocity := fun s t hst => ?_
            exponent_ne := hne
            isTerm := fun s t hs hst hr => ?_ }, ?_⟩
  · have hst' := x.monomial_eq s t hst
    exact Prod.ext (congrArg Prod.fst hst' :)
      (dualBasisHom_injective e ((hm s).trans ((congrArg Prod.snd hst').trans (hm t).symm)))
  · have ht' := x.monomial_first t ht
    exact Prod.ext (congrArg Prod.fst ht' :)
      (dualBasisHom_injective e ((hm t).trans (congrArg Prod.snd ht')))
  · refine (wallPoint e).injective ?_
    rw [map_sub, hpath, hpath, x.velocity s t hst, map_smul, wallPoint_intCast, hm]
  · refine (isMultiplierBend_wallPoint_iff h (hsing s) (hne s t hs hst hr)).1 ?_
    rw [hpath, hm, hm]
    exact (x.bend s t hs hst hr).2
  · exact Checks.BrokenLinePath.PathLine.ext (funext hpath) rfl
      (funext fun t => Prod.ext rfl (hm t))

/-- The broken lines of the two coordinates correspond. -/
def LatticeBrokenLine.scaleEquiv (h : IsWallScaling d e B) (hQ : ∀ W ∈ 𝔇.walls, Q ∉ W.support) :
    LatticeBrokenLine 𝔇 B g Q ≃
      MultiplierBrokenLine (latticeDiagramEquiv h 𝔇) e (dualBasisPoint e g) (wallPoint e Q) :=
  (Equiv.ofBijective _ ⟨scale_injective h hQ, scale_surjective h hQ⟩).trans
    (Equiv.ofBijective _ Checks.BrokenLinePath.bijective_ofBends).symm

/-- The last monomial of a scaled broken line. -/
theorem LatticeBrokenLine.finalMonomial_scaleEquiv (h : IsWallScaling d e B)
    (hQ : ∀ W ∈ 𝔇.walls, Q ∉ W.support) (γ : LatticeBrokenLine 𝔇 B g Q) :
    (scaleEquiv h hQ γ).finalCoeff = (γ.monomial ⟨0, self_mem_Iic⟩).1 ∧
      (scaleEquiv h hQ γ).finalExponent =
        dualBasisPoint e (γ.monomial ⟨0, self_mem_Iic⟩).2 := by
  have hφ : Checks.BrokenLinePath.ofBends (scaleEquiv h hQ γ) = γ.scale h hQ :=
    (Equiv.ofBijective _ Checks.BrokenLinePath.bijective_ofBends).apply_symm_apply _
  have h0 := Checks.BrokenLinePath.monomial_zero (scaleEquiv h hQ γ)
  rw [hφ] at h0
  exact ⟨(congrArg Prod.fst h0).symm, (congrArg Prod.snd h0).symm⟩

/-- **The theta functions of the two coordinates agree.** The coefficient of `x ^ b` in the theta
function of `g` at a point `Q` off the walls is the coefficient of the library at the scaled
exponents and the scaled point. -/
theorem theta_eq_multiplierTheta [DecidableEq ι] (h : IsWallScaling d e B)
    (𝔇 : LatticeDiagram d k) {Q : ι → ℝ} (hQ : ∀ W ∈ 𝔇.walls, Q ∉ W.support) (g b : ι → ℤ) :
    𝔇.theta B Q g b = (latticeDiagramEquiv h 𝔇).multiplierTheta e (wallPoint e Q)
      (dualBasisPoint e g) (dualBasisPoint e b) := by
  rw [LatticeDiagram.theta, ScatteringDiagram.multiplierTheta]
  simp only [dualBasisPoint_eq_zero_iff]
  refine if_congr Iff.rfl rfl (finsum_eq_of_bijective (LatticeBrokenLine.scaleEquiv h hQ)
    (LatticeBrokenLine.scaleEquiv h hQ).bijective fun γ => ?_)
  obtain ⟨h1, h2⟩ := γ.finalMonomial_scaleEquiv h hQ
  rw [h1, h2]
  exact if_congr (dualBasisHom_injective e).eq_iff.symm rfl rfl

end Cluster
