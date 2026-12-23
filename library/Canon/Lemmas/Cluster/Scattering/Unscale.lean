/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Cluster.Scattering.ClusterDiagram
import Canon.Lemmas.Cluster.Scattering.Cells
import Canon.Lemmas.Cluster.Scattering.FamilyDiagram
import Canon.Lemmas.Cluster.Scattering.Rescale
import Canon.Lemmas.Cluster.Scattering.SignConstant

/-!
# A cluster diagram with multipliers from a family at the parameter one

The powers `f ^ (D / c)` of the functions of a consistent family at the parameter `1`, with the
initial functions `(1 + X) ^ (d i / D)` and trivial far along `p*(n)` on the other hyperplanes,
are the wall functions of a cluster scattering diagram for the multipliers.

## Main statements

* `Cluster.IsConsistentFamily.exists_isClusterDiagram`;
* `Cluster.ScatteringDiagram.isConsistent_of_isQuantumConsistent_rescale`.
-/

noncomputable section

namespace Cluster

open Matrix Finset

/-! ### Powers of series -/

section Power

variable {k : Type*} [Field k] [CharZero k]

/-- The coefficients of a power up to a degree depend on those of the series up to it. -/
theorem coeff_ratPower_congr {f g : PowerSeries k} (hf : PowerSeries.constantCoeff f = 1)
    (hg : PowerSeries.constantCoeff g = 1) (r : ℚ) {j : ℕ}
    (h : ∀ i ≤ j, PowerSeries.coeff i f = PowerSeries.coeff i g) :
    PowerSeries.coeff j (ratPower f r) = PowerSeries.coeff j (ratPower g r) := by
  have hdvd : PowerSeries.X ^ (j + 1) ∣ f - g := PowerSeries.X_pow_dvd_iff.2 fun i hi => by
    rw [map_sub, h i (Nat.lt_succ_iff.1 hi), sub_self]
  rw [ratPower, ratPower, PowerSeries.coeff_subst' (hasSubst_sub_one hf),
    PowerSeries.coeff_subst' (hasSubst_sub_one hg)]
  refine finsum_congr fun e => ?_
  congr 1
  have he : PowerSeries.X ^ (j + 1) ∣ (f - 1) ^ e - (g - 1) ^ e := by
    refine dvd_trans ?_ (sub_dvd_pow_sub_pow _ _ e)
    rwa [sub_sub_sub_cancel_right]
  have := PowerSeries.X_pow_dvd_iff.1 he j (Nat.lt_succ_self j)
  rwa [map_sub, sub_eq_zero] at this

/-- A power of a finite product is the product of the powers. -/
theorem ratPower_prod {α : Type*} (s : Finset α) {f : α → PowerSeries k}
    (hf : ∀ x ∈ s, PowerSeries.constantCoeff (f x) = 1) (a b : ℕ) (hb : b ≠ 0) :
    ratPower (∏ x ∈ s, f x) ((a : ℚ) / b) = ∏ x ∈ s, ratPower (f x) ((a : ℚ) / b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [one_ratPower]
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx,
      ratPower_mul_left (hf x (Finset.mem_insert_self x s))
        (by rw [map_prod]; exact Finset.prod_eq_one fun y hy => hf y (Finset.mem_insert_of_mem hy))
        a b hb, ih fun y hy => hf y (Finset.mem_insert_of_mem hy)]

end Power

variable {ι : Type*} [Fintype ι] {ex : Finset ι} {B : Matrix ι ex ℤ}

section Family

variable [DecidableEq ι] {k : Type*} [CommRing k] {q : kˣ}
  {F F' : (ex →₀ ℕ) → (ι → ℝ) → PowerSeries k}

/-- A family that agrees with a consistent family at the generic points is consistent. -/
theorem IsConsistentFamily.congr (hF : IsConsistentFamily B q F)
    (h0 : ∀ n y, PowerSeries.constantCoeff (F' n y) = 1)
    (h : ∀ n : ex →₀ ℕ, Finset.univ.gcd n = 1 → ∀ y : ι → ℝ, IsGenericOn (wallNormal n) y →
      ∀ j, PowerSeries.coeff j (F n y) = PowerSeries.coeff j (F' n y)) :
    IsConsistentFamily B q F' := by
  refine ⟨h0, fun γ γ' hγ hγ' e0 e1 ν ts ts' n n' hts hts' m => ?_⟩
  have key : ∀ (γ : ℝ → ι → ℝ) (ts : List ℝ) (n : ℝ → ex →₀ ℕ), IsGenericPath γ →
      IsCrossingTimes γ ν.degree ts n →
      ts.map (crossingEvent F' γ n) = ts.map (crossingEvent F γ n) := by
    intro γ ts n hγ hts
    refine List.map_congr_left fun t ht => ?_
    obtain ⟨⟨ht0, ht1⟩, hp, -, hz⟩ := hts.2.1 t ht
    have hgen := (hγ.2.2.2.2 t ⟨ht0.le, ht1.le⟩ _
      (wallNormal_ne_zero (ne_zero_of_gcd_eq_one hp)) hz).1
    simp only [crossingEvent, Prod.mk.injEq, true_and, and_true]
    exact PowerSeries.ext fun j => (h _ hp _ hgen j).symm
  rw [key γ ts n hγ hts, key γ' ts' n' hγ' hts']
  exact hF.2 γ γ' hγ hγ' e0 e1 ν ts ts' n n' hts hts' m

end Family

variable {k : Type*} [Field k] [CharZero k] {d : ι → ℕ+}

namespace ScatteringDiagram

variable (𝔇 : ScatteringDiagram B k)

/-- The product of the functions of a rescaled diagram at a point whose walls share one normal. -/
theorem wallProductAt_rescale (N : ℕ) (y : ι → ℝ) {n : ex →₀ ℕ}
    (h : ∀ W ∈ 𝔇.wallsAt N y, W.normal = n) :
    (𝔇.rescale d).wallProductAt N y = ratPower (𝔇.wallProductAt N y) (rescaleExponent d n) := by
  classical
  have hset : (𝔇.rescale d).wallsAt N y = (𝔇.wallsAt N y).image (Wall.rescale d) := by
    ext W
    rw [mem_wallsAt, Finset.mem_image]
    constructor
    · rintro ⟨⟨V, hV, rfl⟩, h2, h3⟩
      exact ⟨V, mem_wallsAt.2 ⟨hV, h2, (V.nontrivialAt_rescale_iff d N).1 h3⟩, rfl⟩
    · rintro ⟨V, hV, rfl⟩
      obtain ⟨h1, h2, h3⟩ := mem_wallsAt.1 hV
      exact ⟨⟨V, h1, rfl⟩, h2, (V.nontrivialAt_rescale_iff d N).2 h3⟩
  rw [wallProductAt, hset, Finset.prod_image fun a _ b _ e => Wall.rescale_injective d e,
    wallProductAt, rescaleExponent,
    ratPower_prod _ (fun W _ => W.series_constantCoeff) _ _ (multiplierLcm_ne_zero d)]
  refine Finset.prod_congr rfl fun W hW => ?_
  rw [Wall.rescale_series, h W hW, rescaleExponent]

variable [DecidableEq ι] {𝔇}

omit [DecidableEq ι] in
/-- A crossing list gives one of the rescaled diagram. -/
theorem IsCrossingList.rescale {γ : ℝ → ι → ℝ} {N : ℕ} {l : List (ℝ × Wall B k)}
    (hl : 𝔇.IsCrossingList γ N l) :
    (𝔇.rescale d).IsCrossingList γ N (l.map fun x => (x.1, x.2.rescale d)) := by
  obtain ⟨hnd, hord, hmem⟩ := hl
  have hinj : Function.Injective fun x : ℝ × Wall B k => (x.1, x.2.rescale d) := fun x y h =>
    Prod.ext (congrArg Prod.fst h :) (Wall.rescale_injective d (congrArg Prod.snd h :))
  refine ⟨hnd.map hinj, List.pairwise_map.2 hord, fun x => ?_⟩
  rw [List.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨h0, h1, h2, h3, h4⟩ := (hmem y).1 hy
    exact ⟨h0, h1, ⟨y.2, h2, rfl⟩, (y.2.nontrivialAt_rescale_iff d N).2 h3, h4⟩
  · rintro ⟨h0, h1, ⟨V, hV, hVx⟩, h3, h4⟩
    refine ⟨(x.1, V), (hmem _).2 ⟨h0, h1, hV, ?_, ?_⟩, Prod.ext rfl hVx⟩
    · exact (V.nontrivialAt_rescale_iff d N).1 (hVx ▸ h3)
    · rw [← hVx] at h4
      exact h4

/-- A diagram is consistent when its rescaled diagram is consistent at the parameter `1`. -/
theorem isConsistent_of_isQuantumConsistent_rescale (hd : HasMultipliers B d)
    (h : (𝔇.rescale d).IsQuantumConsistent 1) : 𝔇.IsConsistent d := by
  intro γ γ' hγ hγ' h0 h1 ν l l' hl hl' m hm
  have htr : ∀ (δ : ℝ → ι → ℝ) (L : List (ℝ × Wall B k)), 𝔇.IsAdmissiblePath δ →
      𝔇.IsCrossingList δ ν.degree L →
      ∀ x ∈ L, intPairing (wallNormal x.2.normal) (deriv δ x.1) ≠ 0 := by
    intro δ L hδ hL x hx
    obtain ⟨ht0, ht1, hW, -, hmem⟩ := (hL.2.2 x).1 hx
    exact hδ.2.2.2.2.2 _ ⟨ht0.le, ht1.le⟩ _ hW hmem
  rw [classicalPathOrderedProduct_eq hd γ l (htr γ l hγ hl) m hm,
    classicalPathOrderedProduct_eq hd γ' l' (htr γ' l' hγ' hl') m hm]
  exact h γ γ' ((isAdmissiblePath_rescale_iff 𝔇 d γ).2 hγ)
    ((isAdmissiblePath_rescale_iff 𝔇 d γ').2 hγ') h0 h1 ν _ _ hl.rescale hl'.rescale m

end ScatteringDiagram

variable [DecidableEq ι]

/-- A consistent family at the parameter `1` with the rescaled initial functions and no other
incoming part gives a cluster diagram for the multipliers. -/
theorem IsConsistentFamily.exists_isClusterDiagram (hd : HasMultipliers B d)
    (hB : ∀ i j : ex, B i j = -B j i) (hinj : Function.Injective (wallExponent B))
    {F : (ex →₀ ℕ) → (ι → ℝ) → PowerSeries k} (hF : IsConsistentFamily B 1 F)
    (hinit : ∀ (i : ex) (y : ι → ℝ), IsGenericOn (wallNormal (Finsupp.single i 1 : ex →₀ ℕ)) y →
      F (Finsupp.single i 1) y =
        ratPower (1 + PowerSeries.X) (rescaleExponent d (Finsupp.single i 1 : ex →₀ ℕ)))
    (hout : ∀ n : ex →₀ ℕ, Finset.univ.gcd n = 1 → (∀ i : ex, n ≠ Finsupp.single i 1) →
      ∀ y : ι → ℝ, IsGenericOn (wallNormal n) y → ∀ j : ℕ, 0 < j → ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
        IsGenericOn (wallNormal n) (y + T • fun i => (wallExponent B n i : ℝ)) →
          PowerSeries.coeff j (F n (y + T • fun i => (wallExponent B n i : ℝ))) = 0) :
    ∃ 𝔇 : ScatteringDiagram B k, 𝔇.IsClusterDiagram d := by
  classical
  set r : (ex →₀ ℕ) → ℚ := fun n => (multiplierLcm d : ℚ) / (normalMultiplier d n : ℚ) with hr
  have hcancel : ∀ n, r n * rescaleExponent d n = 1 := fun n => by
    rw [hr, rescaleExponent, div_mul_div_comm, mul_comm]
    exact div_self (mul_ne_zero (Nat.cast_ne_zero.2 (normalMultiplier_ne_zero d n))
      (Nat.cast_ne_zero.2 (multiplierLcm_ne_zero d)))
  have hone : ∀ n y, PowerSeries.constantCoeff (ratPower (F n y) (r n)) = 1 := fun n y =>
    constantCoeff_ratPower (hF.1 n y) _
  obtain ⟨𝔇, hi, ho, hwall⟩ := exists_scatteringDiagram_of_wallFunctions hB hinj
    (fun n y => ratPower (F n y) (r n)) (fun n _ y _ => hone n y)
    (fun n hn y y' hy hy' j hs => coeff_ratPower_congr (hF.1 n y) (hF.1 n y') (r n) fun i hi =>
      hF.coeff_eq_of_sign_eq hn hy hy' (fun ν hν => (hs ν hν).symm) (Nat.mul_le_mul_right _ hi))
    (fun i y hy => by
      have h1 : PowerSeries.constantCoeff (1 + PowerSeries.X : PowerSeries k) = 1 := by simp
      rw [hinit i y hy, ratPower_ratPower h1, mul_comm, hcancel]
      simpa using ratPower_natCast h1 1)
    (fun n hn hunit y hy j hj => by
      choose T₀ hT₀ using fun i : ℕ => hout n hn hunit y hy (i + 1) (Nat.succ_pos i)
      refine ⟨(Finset.range j).sup' ⟨0, Finset.mem_range.2 hj⟩ T₀, fun T hT hgen => ?_⟩
      refine coeff_ratPower_eq_zero (hF.1 _ _) (J := j) (fun i hi hij => ?_) _ hj le_rfl
      obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      exact hT₀ i T (le_trans (Finset.le_sup' T₀ (Finset.mem_range.2 hij)) hT) hgen)
  refine ⟨𝔇, hd, 𝔇.isConsistent_of_isQuantumConsistent_rescale hd ?_, hi, ho⟩
  refine ScatteringDiagram.isQuantumConsistent_of_isConsistentFamily hB
    (hF.congr (fun n y => (𝔇.rescale d).constantCoeff_wallFunctionAt n y) fun n hn y hy j => ?_)
  set N := j * n.degree
  rw [(𝔇.rescale d).coeff_wallFunctionAt hn hy (le_refl N),
    𝔇.wallProductAt_rescale N y fun W hW => hy.normal_eq hn W.normal_primitive
      (W.intPairing_eq_zero (ScatteringDiagram.mem_wallsAt.1 hW).2.1),
    coeff_ratPower_congr (g := ratPower (F n y) (r n)) (𝔇.constantCoeff_wallProductAt N y)
      (hone n y) _ fun i hi => hwall n hn y hy N i (Nat.mul_le_mul_right _ hi),
    ratPower_ratPower (hF.1 n y), hcancel]
  rw [show ratPower (F n y) (1 : ℚ) = F n y by simpa using ratPower_natCast (hF.1 n y) 1]

end Cluster
