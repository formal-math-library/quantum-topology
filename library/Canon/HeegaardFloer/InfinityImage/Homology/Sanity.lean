/-
Tests for the plus and the infinity homology of a diagram and for the signed counts.
-/
import Canon.HeegaardFloer.InfinityImage.Homology
import Canon.HeegaardFloer.InfinityImage.Witnesses.TwoBigons
import Canon.HeegaardFloer.InfinityImage.Witnesses.TwoWaves
import Canon.HeegaardFloer.IntegralHomology.Sanity
import Canon.Lemmas.FloerAnalysis.Flavours.LevelExact
import Canon.Lemmas.FurtherNotions.EquivalentOrientations
import Mathlib.Tactic

/-!
# Tests for the homology over the integers

* `HF⁺` is the homology of the pairs `[x, i]` with `i ≥ 0` and `HF^∞` that of all pairs.  On `HF⁺`
  the action of `U` is locally nilpotent, on `HF^∞` it is bijective.  The complex of `ĤF` is the
  kernel of `U` on that of `HF⁺`, and the two exact triangles of the flavours hold.
* Equivalent systems of orientations give isomorphic modules.
* The integral counts vanish at negative multiplicity, reduce to those modulo two, and count a
  single rigid disk with its sign; in the plane the bigon is counted from `-1` to `1` at its
  multiplicity, with its sign and not backwards, and no disk from a point to itself is counted.
* `HF⁺(S³)` and `HF^∞(S³)` are the modules of the source, on a diagram with three generators where
  one disk is counted off the basepoint and one through it.
* On a diagram of `S² × S¹` the signs of two disks cancel for one system of orientations, which
  gives the modules of the source, and add up for another, for which two kills the homology.
-/

noncomputable section

namespace FloerAnalysis

namespace InfinityImageSanity

open HeegaardFloer HeegaardFloer.PolynomialHomology FlavourLevels
open scoped Manifold ContDiff Polynomial LaurentPolynomial

section LevelShift

variable {R : Type*} [CommRing R] {G : Type*} {L L' : Set ℤ} {c : G → G → ℤ → R}

variable (R G) in
open Classical in
/-- The map that sends `[x, i]` to `[x, i + e]`, or to zero when that is no level of the target. -/
private noncomputable def levelShift (e : ℤ) (L L' : Set ℤ) : (G × L →₀ R) →ₗ[R] (G × L' →₀ R) :=
  Finsupp.linearCombination R fun p : G × L =>
    if h : (p.2 : ℤ) + e ∈ L' then Finsupp.single (p.1, ⟨(p.2 : ℤ) + e, h⟩) 1 else 0

open Classical in
/-- A coordinate of a shifted chain. -/
private theorem levelShift_apply (e : ℤ) (v : G × L →₀ R) (x : G) (k : L') :
    levelShift R G e L L' v (x, k) =
      if h : (k : ℤ) - e ∈ L then v (x, ⟨(k : ℤ) - e, h⟩) else 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, Finsupp.add_apply, ha, hb]; split_ifs <;> simp
  | single p r =>
    obtain ⟨u, i⟩ := p
    simp only [levelShift, Finsupp.linearCombination_single]
    by_cases he : (i : ℤ) + e = k
    · have hk : (k : ℤ) - e ∈ L := by rw [← he, add_sub_cancel_right]; exact i.2
      have hi : (i : ℤ) + e ∈ L' := he ▸ k.2
      have e₁ : (⟨(i : ℤ) + e, hi⟩ : L') = k := Subtype.ext he
      have e₂ : (⟨(k : ℤ) - e, hk⟩ : L) = i := Subtype.ext (show (k : ℤ) - e = i by omega)
      rw [dif_pos hi, dif_pos hk, e₁, e₂, Finsupp.smul_single, smul_eq_mul, mul_one]
      simp [Finsupp.single_apply]
    · have hL : (if h : (k : ℤ) - e ∈ L then Finsupp.single (u, i) r (x, ⟨(k : ℤ) - e, h⟩)
          else 0) = 0 := by
        split_ifs with h
        · refine Finsupp.single_eq_of_ne fun h' => he ?_
          have : (k : ℤ) - e = i := congrArg (fun p : G × L => (p.2 : ℤ)) h'
          omega
        · rfl
      rw [hL]
      split_ifs with h
      · rw [Finsupp.smul_single, Finsupp.single_eq_of_ne]
        exact fun h' => he (congrArg (fun p : G × L' => (p.2 : ℤ)) h').symm
      · simp

open Classical in
/-- A coordinate of a chain shifted twice. -/
private theorem levelShift_levelShift_apply {L'' : Set ℤ} (e e' : ℤ) (v : G × L →₀ R) (x : G)
    (k : L'') :
    levelShift R G e' L' L'' (levelShift R G e L L' v) (x, k) =
      if (k : ℤ) - e' ∈ L' then
        if h : (k : ℤ) - e' - e ∈ L then v (x, ⟨(k : ℤ) - e' - e, h⟩) else 0
      else 0 := by
  rw [levelShift_apply]
  by_cases h : (k : ℤ) - e' ∈ L'
  · rw [dif_pos h, if_pos h]
    exact levelShift_apply _ _ _ _
  · rw [dif_neg h, if_neg h]

/-- `U` is the shift by minus one. -/
private theorem lowerLevel_eq : lowerLevel R G L = levelShift R G (-1) L L := by
  refine Finsupp.lhom_ext fun p r => ?_
  simp only [lowerLevel, levelShift, Finsupp.linearCombination_single]
  by_cases h : (p.2 : ℤ) - 1 ∈ L
  · rw [dif_pos h, dif_pos (show (p.2 : ℤ) + -1 ∈ L by rwa [← sub_eq_add_neg])]
    rfl
  · rw [dif_neg h, dif_neg (show (p.2 : ℤ) + -1 ∉ L by rwa [← sub_eq_add_neg])]

/-- A coordinate of the differential on a generator. -/
private theorem levelDifferential_single_apply [Finite G]
    (hfin : ∀ x y, ∀ i ∈ L, {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite) (x : G) (i : L) (r : R)
    (y : G) (k : L) :
    levelDifferential c L (Finsupp.single (x, i) r) (y, k) = r * c x y ((i : ℤ) - k) := by
  have hs : (Function.support fun p : G × L =>
      Finsupp.single p (c x p.1 ((i : ℤ) - p.2))).Finite := by
    refine Set.Finite.subset ((((Set.finite_univ (α := G)).prod
      (Set.finite_iUnion fun y => hfin x y i i.2))).preimage
        (f := fun p : G × L => (p.1, (p.2 : ℤ))) ?_) fun p hp =>
      ⟨trivial, Set.mem_iUnion.2 ⟨p.1, p.2.2, fun e => hp (by simp [e])⟩⟩
    exact fun p _ q _ e => Prod.ext (congrArg Prod.fst e :) (Subtype.ext (congrArg Prod.snd e :))
  simp only [levelDifferential, Finsupp.linearCombination_single, Finsupp.smul_apply, smul_eq_mul]
  congr 1
  have := (Finsupp.applyAddHom (y, k)).map_finsum hs
  simp only [Finsupp.applyAddHom_apply] at this
  rw [this, finsum_eq_single _ (y, k) fun p hp => Finsupp.single_eq_of_ne hp.symm,
    Finsupp.single_eq_same]

/-- On levels bounded below the sums of the differential are finite. -/
private theorem finite_of_bddBelow (hneg : ∀ x y n, n < 0 → c x y n = 0) (hL : BddBelow L)
    (x y : G) (i : ℤ) : {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite := by
  obtain ⟨m, hm⟩ := hL
  refine (Set.finite_Icc m i).subset fun k hk => ⟨hm hk.1, ?_⟩
  by_contra h
  exact hk.2 (hneg x y _ (by omega))

open Classical in
/-- A shift is a chain map when no arrow runs from a discarded level to a kept one. -/
private theorem levelShift_levelDifferential [Finite G]
    (hfin : ∀ x y, ∀ i ∈ L, {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite)
    (hfin' : ∀ x y, ∀ i ∈ L', {k | k ∈ L' ∧ c x y (i - k) ≠ 0}.Finite)
    (hneg : ∀ x y n, n < 0 → c x y n = 0) (e : ℤ)
    (h : ∀ i ∈ L, ∀ k ∈ L', k ≤ i + e → i + e ∈ L' ∧ k - e ∈ L) (v : G × L →₀ R) :
    levelShift R G e L L' (levelDifferential c L v) =
      levelDifferential c L' (levelShift R G e L L' v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single p r =>
    obtain ⟨x, i⟩ := p
    refine Finsupp.ext fun ⟨y, k⟩ => ?_
    have hs : levelShift R G e L L' (Finsupp.single (x, i) r) =
        if h : (i : ℤ) + e ∈ L' then Finsupp.single (x, ⟨(i : ℤ) + e, h⟩) r else 0 := by
      simp only [levelShift, Finsupp.linearCombination_single]
      split_ifs <;> simp
    rw [levelShift_apply, hs]
    by_cases hki : (k : ℤ) ≤ (i : ℤ) + e
    · obtain ⟨hi, hk⟩ := h i i.2 k k.2 hki
      rw [dif_pos hk, dif_pos hi, levelDifferential_single_apply hfin,
        levelDifferential_single_apply hfin']
      exact congrArg (fun n => r * c x y n)
        (show (i : ℤ) - ((k : ℤ) - e) = (i : ℤ) + e - k by omega)
    · refine Eq.trans (b := 0) ?_ (Eq.symm ?_)
      · by_cases hk : (k : ℤ) - e ∈ L
        · rw [dif_pos hk, levelDifferential_single_apply hfin]
          exact mul_eq_zero_of_right r
            (hneg x y _ (show (i : ℤ) - ((k : ℤ) - e) < 0 by omega))
        · exact dif_neg hk
      · by_cases hi : (i : ℤ) + e ∈ L'
        · rw [dif_pos hi, levelDifferential_single_apply hfin']
          exact mul_eq_zero_of_right r
            (hneg x y _ (show (i : ℤ) + e - (k : ℤ) < 0 by omega))
        · rw [dif_neg hi, map_zero, Finsupp.zero_apply]

end LevelShift

section Diagram

variable {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

/-- `HF⁺` is the homology of the complex of the pairs `[x, i]` with `i ≥ 0`, and `HF^∞` that of the
complex of all pairs, with the integral coefficients. -/
theorem homology_eq_levelHomology {D : AnalyticDiagram o} (or : D.Orientations)
    (J : D.StructurePath) (G : Set D.Generator) :
    plusHomology or J G = levelHomology (integralCoefficients or J G) (Set.Ici 0) ∧
      infinityHomology or J G = levelHomology (integralCoefficients or J G) Set.univ :=
  ⟨rfl, rfl⟩

/-- They vanish at negative multiplicity. -/
theorem integralCoefficients_of_neg {D : AnalyticDiagram o} (or : D.Orientations)
    (J : D.StructurePath) (G : Set D.Generator) (x y : G) {n : ℤ} (hn : n < 0) :
    integralCoefficients or J G x y n = 0 :=
  if_pos hn

/-- Modulo two they are the counts over the field with two elements, when each disk has a sign
and finitely many classes have disks. -/
theorem integralCoefficients_cast {D : AnalyticDiagram o} (or : D.Orientations)
    (J : D.StructurePath) (G : Set D.Generator) (x y : G) (n : ℤ)
    (hs : ∀ φ, ∀ O ∈ unparametrizedModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J
      (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper)) (x.1 : D.SymProduct) y.1 φ,
      CoherentOrientation.diskSign or (x := x.1) (y := y.1) J φ O = 1 ∨
        CoherentOrientation.diskSign or (x := x.1) (y := y.1) J φ O = -1)
    (hfin : {φ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper))
      (x.1 : D.SymProduct) y.1 | (unparametrizedModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J
        (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper)) (x.1 : D.SymProduct) y.1
        φ).Nonempty}.Finite) :
    (integralCoefficients or J G x y n : ZMod 2) =
      levelCount SymmetricProductSpace.mk (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.basepoint J
        (x.1 : D.SymProduct) y.1 n :=
  IntegralHomologySanity.count_cast_eq_levelCount or J x.1 y.1 n hs hfin

/-- The source's count.  If one class `φ₀` from `x` to `y` has holomorphic disks, of Maslov index
one and multiplicity `k`, and they form one orbit, then the coefficient is the sign of this disk
at `n = k`, not its negative, and zero at every other `n`. -/
theorem integralCoefficients_of_unique_disk {D : AnalyticDiagram o} (or : D.Orientations)
    (J : D.StructurePath) (G : Set D.Generator) (x y : G)
    (φ₀ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper))
      (x.1 : D.SymProduct) y.1)
    (O : Set C(Metric.closedBall (0 : ℂ) 1, D.SymProduct)) {k : ℤ} (hk : 0 ≤ k)
    (hμ : ∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk (Set.range ∘ D.lower)
      (Set.range ∘ D.upper) φ₀ μ ↔ μ = 1)
    (hm : ∀ m, HasClassMultiplicity SymmetricProductSpace.mk (Set.range ∘ D.lower)
      (Set.range ∘ D.upper) D.basepoint φ₀ m ↔ m = k)
    (hO : unparametrizedModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J (torus (Set.range ∘ D.lower))
      (torus (Set.range ∘ D.upper)) (x.1 : D.SymProduct) y.1 φ₀ = {O})
    (h : ∀ φ, φ ≠ φ₀ → unparametrizedModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J
      (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper)) (x.1 : D.SymProduct) y.1 φ = ∅)
    (n : ℤ) :
    integralCoefficients or J G x y n =
      if n = k then CoherentOrientation.diskSign or (x := x.1) (y := y.1) J φ₀ O else 0 := by
  unfold integralCoefficients integralCoefficients.model AnalyticDiagram.integralHomology.count
  by_cases hn : n < 0
  · rw [if_pos hn, if_neg (by omega)]
  rw [if_neg hn]
  refine (finsum_eq_single _ φ₀ fun φ hφ => ?_).trans ?_
  · split_ifs
    · exact (finsum_mem_congr (h φ hφ) fun _ _ => rfl).trans finsum_mem_empty
    · rfl
  · have e : AnalyticDiagram.integralHomology.IsCounted SymmetricProductSpace.mk
        (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.basepoint φ₀ n ↔ n = k :=
      ⟨fun hc => ((hc.2 k).1 ((hm k).2 rfl)).symm, fun hc => hc ▸ ⟨hμ, hm⟩⟩
    by_cases hnk : n = k
    · rw [if_pos hnk, if_pos (e.2 hnk)]
      exact (finsum_mem_congr hO fun _ _ => rfl).trans finsum_mem_singleton
    · rw [if_neg hnk, if_neg fun hc => hnk (e.1 hc)]

/-- Some power of `U` kills each class of `HF⁺`, while `U` is bijective on `HF^∞`. -/
theorem X_smul_homology {D : AnalyticDiagram o} (or : D.Orientations) (J : D.StructurePath)
    (G : Set D.Generator) [Finite G]
    (hf : ∀ x y, {n | integralCoefficients or J G x y n ≠ 0}.Finite) :
    (∀ g : plusHomology or J G, ∃ n : ℕ, (Polynomial.X : ℤ[X]) ^ n • g = 0) ∧
      Function.Bijective fun h : infinityHomology or J G => (Polynomial.X : ℤ[X]) • h :=
  ⟨exists_pow_smul_eq_zero bddBelow_Ici, X_smul_bijective_infinity (G := G) hf
    fun x y _ hn => integralCoefficients_of_neg or J G x y hn⟩

/-- Without generators both are zero. -/
theorem subsingleton_homology_empty {D : AnalyticDiagram o} (or : D.Orientations)
    (J : D.StructurePath) :
    Subsingleton (plusHomology or J ∅) ∧ Subsingleton (infinityHomology or J ∅) :=
  ⟨IntegralHomologySanity.model_empty _ _ _ _ J _ Flavour.plus,
    IntegralHomologySanity.model_empty _ _ _ _ J _ Flavour.infinity⟩

/-- `[x, 0] ↦ [x, 0]` embeds the complex of `ĤF` in that of `HF⁺` as the kernel of `U`. -/
theorem hat_eq_ker {D : AnalyticDiagram o} (or : D.Orientations) (J : D.StructurePath)
    (G : Set D.Generator) [Finite G] :
    Function.Injective (levelShift ℤ G 0 {0} (Set.Ici 0)) ∧
      LinearMap.range (levelShift ℤ G 0 {0} (Set.Ici 0)) =
        LinearMap.ker (lowerLevel ℤ G (Set.Ici 0)) ∧
      ∀ v, levelDifferential (integralCoefficients or J G) (Set.Ici 0) (levelShift ℤ G 0 _ _ v) =
        levelShift ℤ G 0 _ _ (levelDifferential (integralCoefficients or J G) {0} v) := by
  have hn : ∀ (x y : G) (n : ℤ), n < 0 → integralCoefficients or J G x y n = 0 :=
    fun x y n hn => if_pos hn
  refine ⟨fun v w h => Finsupp.ext fun ⟨x, k, hk⟩ => ?_, le_antisymm ?_ fun w hw => ?_, fun v => ?_⟩
  · obtain rfl : k = 0 := hk
    have h' := DFunLike.congr_fun h (x, ⟨0, Set.mem_Ici.2 le_rfl⟩)
    simpa [levelShift_apply] using h'
  · rintro _ ⟨v, rfl⟩
    refine LinearMap.mem_ker.2 (Finsupp.ext fun ⟨x, k, hk⟩ => ?_)
    have hk' : (0 : ℤ) ≤ k := hk
    rw [lowerLevel_eq, levelShift_levelShift_apply]
    simp only [Set.mem_singleton_iff, Finsupp.coe_zero, Pi.zero_apply]
    split_ifs <;> first | rfl | omega
  · refine ⟨levelShift ℤ G 0 _ _ w, Finsupp.ext fun ⟨x, k, hk⟩ => ?_⟩
    have hk' : (0 : ℤ) ≤ k := hk
    rw [levelShift_levelShift_apply]
    by_cases h0 : k = 0
    · subst h0
      simp
    · have h1 := DFunLike.congr_fun (LinearMap.mem_ker.1 hw)
        (x, ⟨k - 1, show (0 : ℤ) ≤ k - 1 by omega⟩)
      rw [lowerLevel_eq, levelShift_apply,
        dif_pos (show k - 1 - -1 ∈ Set.Ici (0 : ℤ) by simpa using hk')] at h1
      simpa [h0] using h1.symm
  · exact (levelShift_levelDifferential
      (fun x y i _ => finite_of_bddBelow hn bddBelow_singleton x y i)
      (fun x y i _ => finite_of_bddBelow hn bddBelow_Ici x y i) hn 0
      (fun i hi k hk _ => by
        simp only [Set.mem_singleton_iff, Set.mem_Ici] at hi hk ⊢; omega) v).symm

/-- The exact triangle of `ĤF`, `HF⁺` and `U`, if the differential of `CF⁺` squares to zero. -/
theorem exists_exact_hat {D : AnalyticDiagram o} (or : D.Orientations) (J : D.StructurePath)
    (G : Set D.Generator) [Finite G]
    (hsq : levelDifferential (integralCoefficients or J G) (Set.Ici 0) ∘ₗ
      levelDifferential (integralCoefficients or J G) (Set.Ici 0) = 0) :
    ∃ (i : D.integralHomology or J .hat G →ₗ[ℤ[X]] plusHomology or J G)
      (k : plusHomology or J G →ₗ[ℤ[X]] D.integralHomology or J .hat G),
      Function.Exact i (fun g => (Polynomial.X : ℤ[X]) • g) ∧
        Function.Exact (fun g => (Polynomial.X : ℤ[X]) • g) k ∧ Function.Exact k i :=
  exists_exact_hat_plus (G := G) (fun x y _ hn => integralCoefficients_of_neg or J G x y hn) hsq

/-- The exact triangle of `HF⁻`, `HF^∞` and `HF⁺`, if the differential of `CF^∞` squares to
zero. -/
theorem exists_exact_minus {D : AnalyticDiagram o} (or : D.Orientations) (J : D.StructurePath)
    (G : Set D.Generator) [Finite G]
    (hf : ∀ x y, {n | integralCoefficients or J G x y n ≠ 0}.Finite)
    (hsq : levelDifferential (integralCoefficients or J G) Set.univ ∘ₗ
      levelDifferential (integralCoefficients or J G) Set.univ = 0) :
    ∃ (i : D.integralHomology or J .minus G →ₗ[ℤ[X]] infinityHomology or J G)
      (p : infinityHomology or J G →ₗ[ℤ[X]] plusHomology or J G)
      (k : plusHomology or J G →ₗ[ℤ[X]] D.integralHomology or J .minus G),
      Function.Exact i p ∧ Function.Exact p k ∧ Function.Exact k i :=
  exists_exact_infinity (G := G) hf (fun x y _ hn => integralCoefficients_of_neg or J G x y hn) hsq

/-- Equivalent systems of orientations give isomorphic modules. -/
theorem nonempty_homology_equiv_of_areEquivalent {D : AnalyticDiagram o} (hg : 0 < D.genus)
    {or or' : D.Orientations} {G : Set D.Generator} (h : D.AreEquivalent or or' G)
    (J : D.StructurePath) :
    Nonempty (plusHomology or J G ≃ₗ[ℤ[X]] plusHomology or' J G) ∧
      Nonempty (infinityHomology or J G ≃ₗ[ℤ[X]] infinityHomology or' J G) :=
  ⟨FurtherNotions.nonempty_integralHomology_equiv hg h J .plus,
    FurtherNotions.nonempty_integralHomology_equiv hg h J .infinity⟩

end Diagram

section Values

open PlaneModel Complex IntegralHomologySanity in
/-- Value: in the plane, with the real axis, the punctured circle and the basepoint off the bigon,
the coefficient from `-1` to `1` at multiplicity zero is the weight of the bigon with its sign, and
the one in the other direction is zero. -/
theorem integralCoefficients_model_bigon :
    integralCoefficients.model (fun p : Fin 1 → ℂ => p) axisFamily circleFamily (2 * I)
        standardStructure (fun _ _ _ _ => -5) Set.univ ⟨genMinus, trivial⟩ ⟨genPlus, trivial⟩ 0 =
        -5 ∧
      integralCoefficients.model (fun p : Fin 1 → ℂ => p) axisFamily circleFamily (2 * I)
        standardStructure (fun _ _ _ _ => -5) Set.univ ⟨genPlus, trivial⟩ ⟨genMinus, trivial⟩ 0 =
        0 :=
  ⟨(count_bigon (2 * I) le_rfl
      (fun _ => hasClassMultiplicity_bigonClass_iff_of_off (Or.inr (by norm_num)))
      (fun _ _ _ _ => -5) 0).trans (if_pos rfl),
    count_reversed (2 * I) (fun _ _ _ _ => -5) 0⟩

open PlaneModel Complex IntegralHomologySanity in
/-- Value: with the basepoint inside the bigon, which has the multiplicity one there, it is the
coefficient at one, and the coefficient at zero is zero. -/
theorem integralCoefficients_model_inside :
    integralCoefficients.model (fun p : Fin 1 → ℂ => p) axisFamily circleFamily (I / 2)
        standardStructure (fun _ _ _ _ => -5) Set.univ ⟨genMinus, trivial⟩ ⟨genPlus, trivial⟩ 1 =
        -5 ∧
      integralCoefficients.model (fun p : Fin 1 → ℂ => p) axisFamily circleFamily (I / 2)
        standardStructure (fun _ _ _ _ => -5) Set.univ ⟨genMinus, trivial⟩ ⟨genPlus, trivial⟩ 0 =
        0 := by
  have h := count_bigon (I / 2) zero_le_one
    (fun _ => hasClassMultiplicity_bigonClass_iff_of_im_pos (by norm_num) (by norm_num))
    (fun _ _ _ _ => -5)
  exact ⟨(h 1).trans (if_pos rfl), (h 0).trans (if_neg zero_ne_one)⟩

open PlaneModel Complex IntegralHomologySanity in
/-- Value: no disk from a point to itself is counted, whatever its weight: those of the plane have
index zero, as the constant disk. -/
theorem integralCoefficients_model_same (w : PlaneSigns) (x : PlaneGen) (n : ℤ) :
    integralCoefficients.model (fun p : Fin 1 → ℂ => p) axisFamily circleFamily (2 * I)
      standardStructure w Set.univ ⟨x, trivial⟩ ⟨x, trivial⟩ n = 0 :=
  count_same _ x w n

/-- Value: on the diagram of genus zero of the sphere, with one generator and no disk of index
one, every coefficient is zero. -/
theorem integralCoefficients_sphereDiagram :
    ∀ (or : SphereDiagram.analyticDiagram.Orientations)
      (J : SphereDiagram.analyticDiagram.StructurePath)
      (G : Set SphereDiagram.analyticDiagram.Generator) (x y : G) (n : ℤ),
      integralCoefficients or J G x y n = 0 :=
  fun or J _ x y n => IntegralHomologySanity.count_sphereDiagram or J x.1 y.1 n

open FloerTheory.GenusOneExample (analyticDiagram generator) in
/-- Value: on the diagram of the three-sphere with three generators one rigid disk runs from the
middle one to the third off the basepoint and one to the first through the basepoint.  Each counts
with its sign, and nothing else is counted. -/
theorem integralCoefficients_threeGenerators (or : analyticDiagram.Orientations) :
    ∃ ε δ : ℤˣ, ∀ (i j : Fin 3) (n : ℤ), integralCoefficients or TwoWaves.path Set.univ
      ⟨generator i, trivial⟩ ⟨generator j, trivial⟩ n =
        if i = 1 ∧ j = 2 ∧ n = 0 then (ε : ℤ)
        else if i = 1 ∧ j = 0 ∧ n = 1 then (δ : ℤ) else 0 := by
  obtain ⟨ε, δ, h⟩ := TwoWaves.exists_integralCoefficients or
  exact ⟨ε, δ, fun i j n => h _ i j _ _ n⟩

open FloerTheory.GenusOneExample (analyticDiagram) in
/-- Value: read on this diagram `HF⁺(S³)` is `ℤ[U, U⁻¹] / U ℤ[U]` and `HF^∞(S³)` is
`ℤ[U, U⁻¹]`. -/
theorem homology_threeGenerators (or : analyticDiagram.Orientations) :
    Nonempty (plusHomology or TwoWaves.path Set.univ ≃ₗ[ℤ[X]]
      ℤ[T;T⁻¹] ⧸ Submodule.span ℤ[X] {(LaurentPolynomial.T 1 : ℤ[T;T⁻¹])}) ∧
    Nonempty (infinityHomology or TwoWaves.path Set.univ ≃ₗ[ℤ[X]] ℤ[T;T⁻¹]) :=
  TwoWaves.nonempty_homology_equiv or fun _ => trivial

/-- Value: so on some diagram of the three-sphere these are the two modules, and they come from the
generators: without any the homology is zero. -/
theorem exists_homology_sphere :
    ∃ (D : AnalyticDiagram (Manifold.sphereOrientation 3)) (or : D.Orientations)
      (J : D.StructurePath),
      Nonempty (plusHomology or J Set.univ ≃ₗ[ℤ[X]]
        ℤ[T;T⁻¹] ⧸ Submodule.span ℤ[X] {(LaurentPolynomial.T 1 : ℤ[T;T⁻¹])}) ∧
      Nonempty (infinityHomology or J Set.univ ≃ₗ[ℤ[X]] ℤ[T;T⁻¹]) ∧
      Subsingleton (plusHomology or J ∅) ∧ Subsingleton (infinityHomology or J ∅) := by
  obtain ⟨or⟩ := FloerTheory.GenusOneExample.analyticDiagram.nonempty_orientations
  exact ⟨_, or, TwoWaves.path, (homology_threeGenerators or).1, (homology_threeGenerators or).2,
    subsingleton_homology_empty or _⟩

section SphereCircle

open FloerTheory.SphereCircleVertex (torusDiagram)

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

/-- Value: on a diagram of `S² × S¹` with two crossings two rigid disks run from one crossing to the
other off the basepoint.  One system of orientations gives them opposite signs, so that every
coefficient is zero, and another the same sign, so that one coefficient is `2` or `-2`. -/
theorem integralCoefficients_sphereCircle :
    ∃ (D : AnalyticDiagram SphereCircleModel.orientation) (or or' : D.Orientations)
      (x y : D.Generator) (ε : ℤˣ),
      let J : D.StructurePath := complexStructurePath D.SymProduct
      (∀ z, z = x ∨ z = y) ∧
      (∀ u v n, integralCoefficients or J Set.univ u v n = 0) ∧
      integralCoefficients or' J Set.univ ⟨x, trivial⟩ ⟨y, trivial⟩ 0 = 2 * (ε : ℤ) ∧
      ∀ u v n, ¬ (u.1 = x ∧ v.1 = y ∧ n = 0) →
        integralCoefficients or' J Set.univ u v n = 0 := by
  obtain ⟨P⟩ := TwoBigons.nonempty_bigonPair_diagram
  obtain ⟨or, or', ε, h⟩ := TwoBigons.exists_orientations P
  obtain ⟨H, H'⟩ := h (G := Set.univ) fun _ => trivial
  refine ⟨torusDiagram, or, or', P.start, P.finish, ε, P.eq_or_eq, fun u v n => ?_, H'.count_eq,
    fun u v n hn =>
      H'.eq_zero u v n fun h => hn ⟨congrArg Subtype.val h.1, congrArg Subtype.val h.2.1, h.2.2⟩⟩
  by_cases hn : u = ⟨P.start, trivial⟩ ∧ v = ⟨P.finish, trivial⟩ ∧ n = 0
  · obtain ⟨rfl, rfl, rfl⟩ := hn
    exact H.count_eq
  · exact H.eq_zero u v n hn

/-- Value: with the first of these systems `HF⁺(S² × S¹)` and `HF^∞(S² × S¹)` are two copies of
those of the three-sphere, as in the source; with the second they are killed by two. -/
theorem homology_sphereCircle :
    ∃ (D : AnalyticDiagram SphereCircleModel.orientation) (or or' : D.Orientations)
      (J : D.StructurePath),
      Nonempty (plusHomology or J Set.univ ≃ₗ[ℤ[X]]
        (Fin 2 → ℤ[T;T⁻¹] ⧸ Submodule.span ℤ[X] {(LaurentPolynomial.T 1 : ℤ[T;T⁻¹])})) ∧
      Nonempty (infinityHomology or J Set.univ ≃ₗ[ℤ[X]] (Fin 2 → ℤ[T;T⁻¹])) ∧
      (∀ g : plusHomology or' J Set.univ, (2 : ℤ[X]) • g = 0) ∧
      ∀ h : infinityHomology or' J Set.univ, (2 : ℤ[X]) • h = 0 := by
  obtain ⟨P⟩ := TwoBigons.nonempty_bigonPair_diagram
  obtain ⟨or, or', ε, h⟩ := TwoBigons.exists_orientations P
  obtain ⟨H, H'⟩ := h (G := Set.univ) fun _ => trivial
  have h2 : (2 : ℤ[X]) = Polynomial.C (ε : ℤ) * Polynomial.C (2 * (ε : ℤ)) := by
    rw [← map_mul, mul_left_comm, ← Units.val_mul, Int.units_mul_self]
    simp
  have hm : 2 * (ε : ℤ) ≠ 0 := mul_ne_zero two_ne_zero ε.ne_zero
  have key : ∀ (F : Flavour)
      (x : levelHomology (integralCoefficients or' TwoBigons.path Set.univ) F.levels),
      (2 : ℤ[X]) • x = 0 := fun F x => by
    rw [h2, mul_smul, H'.C_smul_eq_zero hm F x, smul_zero]
  exact ⟨torusDiagram, or, or', TwoBigons.path, (H.nonempty_equiv rfl).1, (H.nonempty_equiv rfl).2,
    key Flavour.plus, key Flavour.infinity⟩

end SphereCircle

end Values

end InfinityImageSanity

end FloerAnalysis

end
