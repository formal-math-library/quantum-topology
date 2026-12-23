/-
The exact triangle of the plus complexes of an ordered pair of maps with multiplicities.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.Truncated
import Canon.Lemmas.FloerAnalysis.SURG.TriangleOrdered

/-!
# The exact triangle of `+` of an ordered pair

Coefficients with multiplicities give three differentials on `+`, two chain maps and a homotopy
from their composite to zero.  When their parts of multiplicity zero are triangular for an order
of the generators, as in the surgery triangle, the map to the cone of the second chain map is
bijective on hat homology, hence an isomorphism of `HF⁺`, and the cone gives the exact triangle.

## Main definitions

* `FloerAnalysis.Surgery.Plus.sumCoeff f H`: the map into a cone.
* `FloerAnalysis.Surgery.Plus.OrderedData`: the identities and the triangularity.

## Main results

* `FloerAnalysis.Surgery.Plus.OrderedData.isHatBijective`: bijectivity on hat homology.
* `FloerAnalysis.Surgery.Plus.OrderedData.exists_exact_triangle`: the exact triangle of `HF⁺`;
  `exists_exact_triangle_apply` gives its first map on cycles.
-/

open HeegaardFloer HeegaardFloer.PolynomialHomology FloerAnalysis.FlavourLevels
open scoped Polynomial

noncomputable section

namespace FloerAnalysis.Surgery.Plus

/-- A map into the cone of `f₂` that is homotopic to an inclusion onto the kernel of `f₂` is
bijective on homology. -/
theorem bijective_cone_of_shortExact {A B C : Type*} [AddCommGroup A] [Module (ZMod 2) A]
    [AddCommGroup B] [Module (ZMod 2) B] [AddCommGroup C] [Module (ZMod 2) C]
    {dA : A →ₗ[ZMod 2] A} {dB : B →ₗ[ZMod 2] B} {dC : C →ₗ[ZMod 2] C} {f₁ : A →ₗ[ZMod 2] B}
    {f₂ : B →ₗ[ZMod 2] C} {H : A →ₗ[ZMod 2] C} {R : C →ₗ[ZMod 2] B}
    (hA : ∀ a, dA (dA a) = 0) (hB : ∀ b, dB (dB b) = 0) (h₁ : ∀ a, f₁ (dA a) = dB (f₁ a))
    (h₂ : ∀ b, f₂ (dB b) = dC (f₂ b))
    (hR : ∀ c, f₂ (R c) = c) (hinj : Function.Injective (f₁ + dB ∘ₗ R ∘ₗ H + R ∘ₗ H ∘ₗ dA))
    (hex : Function.Exact (f₁ + dB ∘ₗ R ∘ₗ H + R ∘ₗ H ∘ₗ dA) f₂) :
    (∀ a, dA a = 0 → ∀ b c, dB b = f₁ a → f₂ b + dC c = H a → a ∈ LinearMap.range dA) ∧
      ∀ b c, dB b = 0 → f₂ b + dC c = 0 → ∃ a, dA a = 0 ∧
        ∃ b' c', dB b' = f₁ a + b ∧ f₂ b' + dC c' = H a + c := by
  set g₁ := f₁ + dB ∘ₗ R ∘ₗ H + R ∘ₗ H ∘ₗ dA
  have hg₁ : ∀ a, g₁ a = f₁ a + dB (R (H a)) + R (H (dA a)) := fun a => rfl
  have hg : ∀ a, g₁ (dA a) = dB (g₁ a) := fun a => by
    simp only [hg₁, map_add, hA, hB, h₁, map_zero, add_zero]
  refine ⟨fun a ha b c hb hc => ?_, fun b c hb hc => ?_⟩
  · set b'' := b + R (H a) + dB (R c)
    have hb'' : dB b'' = g₁ a := by
      simp only [b'', map_add, hB, hb, hg₁, ha, map_zero, add_zero]
    have hfb : f₂ b'' = 0 := by
      simp only [b'', map_add, h₂, hR, ← hc]
      rw [← add_assoc (f₂ b), ZModModule.add_self, zero_add, ZModModule.add_self]
    obtain ⟨a', ha'⟩ := (hex b'').1 hfb
    exact ⟨a', hinj (by rw [hg, ha', hb''])⟩
  · obtain ⟨a, ha⟩ := (hex (b + dB (R c))).1 (by rw [map_add, h₂, hR, hc])
    have ha0 : dA a = 0 := hinj (by rw [hg, ha, map_add, hB, hb, add_zero, map_zero])
    refine ⟨a, ha0, R (c + H a), 0, ?_, by rw [hR, map_zero, add_zero, add_comm]⟩
    have : f₁ a + (b + dB (R c)) = dB (R (H a)) := by
      rw [← ha, hg₁, ha0, map_zero, map_zero, add_zero, ← add_assoc, ZModModule.add_self, zero_add]
    rw [map_add, map_add, ← this]
    rw [show dB (R c) + (f₁ a + (b + dB (R c))) = f₁ a + b + (dB (R c) + dB (R c)) by abel,
      ZModModule.add_self, add_zero]

variable {G G' G'' : Type*}

/-- On the levels of a flavour `U` commutes with the differential. -/
private theorem commute_lowerLevel [Finite G] {c : G → G → ℤ → ZMod 2} (f : Flavour)
    (hs : IsSummable c f.levels) (hc : ∀ x y n, n < 0 → c x y n = 0) :
    Commute (lowerLevel (ZMod 2) G f.levels) (levelDifferential c f.levels) := by
  refine LinearMap.ext fun v => ?_
  change lowerLevel (ZMod 2) G f.levels (levelMap c f.levels v) =
    levelMap c f.levels (lowerLevel (ZMod 2) G f.levels v)
  exact lowerLevel_levelMap f hs hc v

/-- The hat chains are the combinations of the generators. -/
def hatEquiv (G : Type*) : (G × Flavour.hat.levels →₀ ZMod 2) ≃ₗ[ZMod 2] (G →₀ ZMod 2) :=
  Finsupp.domLCongr
    { toFun := Prod.fst
      invFun := fun x => (x, ⟨0, rfl⟩)
      left_inv := fun p => Prod.ext rfl (Subtype.ext p.2.2.symm)
      right_inv := fun _ => rfl }

/-- The part of multiplicity zero of coefficients, as a map of combinations of generators. -/
def hatMap (a : G → G' → ℤ → ZMod 2) : (G →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2) :=
  (hatEquiv G').toLinearMap ∘ₗ levelMap a Flavour.hat.levels ∘ₗ (hatEquiv G).symm.toLinearMap

/-- The matrix of the part of multiplicity zero. -/
theorem hatMap_single {a : G → G' → ℤ → ZMod 2} [Finite G'] (ha : ∀ x y n, n < 0 → a x y n = 0)
    (x : G) (y : G') : hatMap a (Finsupp.single x 1) y = a x y 0 := by
  simp [hatMap, hatEquiv, levelMap_single_apply (isSummable_hat_plus ha).1]

/-- The hat map on a chain of hat. -/
theorem hatMap_hatEquiv (a : G → G' → ℤ → ZMod 2) (v : G × Flavour.hat.levels →₀ ZMod 2) :
    hatMap a (hatEquiv G v) = hatEquiv G' (levelMap a Flavour.hat.levels v) := by
  simp [hatMap]

/-- Composites of the parts of multiplicity zero. -/
theorem hatMap_hatMap [Finite G'] [Finite G''] {a : G → G' → ℤ → ZMod 2}
    {b : G' → G'' → ℤ → ZMod 2} (ha : ∀ x y n, n < 0 → a x y n = 0)
    (hb : ∀ x y n, n < 0 → b x y n = 0) (v : G →₀ ZMod 2) :
    hatMap b (hatMap a v) = hatMap (convolve a b) v := by
  have := LinearMap.congr_fun (levelMap_comp_hat_plus ha hb).1 ((hatEquiv G).symm v)
  simp only [LinearMap.comp_apply] at this
  simp [hatMap, this]

/-- Sums of coefficients give sums of maps of multiplicity zero. -/
theorem hatMap_add [Finite G'] {a b : G → G' → ℤ → ZMod 2} (ha : ∀ x y n, n < 0 → a x y n = 0)
    (hb : ∀ x y n, n < 0 → b x y n = 0) : hatMap (a + b) = hatMap a + hatMap b :=
  Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun y => by
    simp [hatMap_single ha, hatMap_single hb,
      hatMap_single (a := a + b) fun x y n hn => by simp [ha x y n hn, hb x y n hn]])

variable {GA GB GC : Type*}

/-- The map into a cone given by coefficients to either summand. -/
def sumCoeff (f : GA → GB → ℤ → ZMod 2) (H : GA → GC → ℤ → ZMod 2) : GA → GB ⊕ GC → ℤ → ZMod 2
  | x, .inl y, n => f x y n
  | x, .inr y, n => H x y n

/-- The parts of the map into a cone. -/
theorem sumCoeff_parts [Finite GB] [Finite GC] {f : GA → GB → ℤ → ZMod 2}
    {H : GA → GC → ℤ → ZMod 2} (hf : ∀ x y n, n < 0 → f x y n = 0)
    (hH : ∀ x y n, n < 0 → H x y n = 0) (v : GA × Flavour.hat.levels →₀ ZMod 2) :
    coneFst (ZMod 2) GB GC _ (levelMap (sumCoeff f H) Flavour.hat.levels v) =
        levelMap f Flavour.hat.levels v ∧
      coneSnd (ZMod 2) GB GC _ (levelMap (sumCoeff f H) Flavour.hat.levels v) =
        levelMap H Flavour.hat.levels v := by
  have hs : ∀ x y n, n < 0 → sumCoeff f H x y n = 0 := by
    rintro x (y | y) n hn
    exacts [hf x y n hn, hH x y n hn]
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha.1, hb.1, ha.2, hb.2, and_self]
  | single p r =>
    constructor <;> ext ⟨y, k⟩ <;>
      simp [levelMap_single_apply (isSummable_hat_plus hs).1,
        levelMap_single_apply (isSummable_hat_plus hf).1,
        levelMap_single_apply (isSummable_hat_plus hH).1, sumCoeff]

/-- Three differentials, two chain maps and a homotopy of their composite, given by coefficients,
whose parts of multiplicity zero are triangular for an order. -/
structure OrderedData (cA : GA → GA → ℤ → ZMod 2) (cB : GB → GB → ℤ → ZMod 2)
    (cC : GC → GC → ℤ → ZMod 2) (f : GA → GB → ℤ → ZMod 2) (g : GB → GC → ℤ → ZMod 2)
    (H : GA → GC → ℤ → ZMod 2) (e : GA ⊕ GC ≃ GB) (lt : GA ⊕ GC → GA ⊕ GC → Prop) : Prop where
  /-- No negative multiplicities in the first differential. -/
  cA_neg : ∀ x y n, n < 0 → cA x y n = 0
  /-- No negative multiplicities in the middle differential. -/
  cB_neg : ∀ x y n, n < 0 → cB x y n = 0
  /-- No negative multiplicities in the third differential. -/
  cC_neg : ∀ x y n, n < 0 → cC x y n = 0
  /-- No negative multiplicities in the first map. -/
  f_neg : ∀ x y n, n < 0 → f x y n = 0
  /-- No negative multiplicities in the second map. -/
  g_neg : ∀ x y n, n < 0 → g x y n = 0
  /-- No negative multiplicities in the homotopy. -/
  H_neg : ∀ x y n, n < 0 → H x y n = 0
  /-- The first differential squares to zero. -/
  cA_sq : convolve cA cA = 0
  /-- The middle differential squares to zero. -/
  cB_sq : convolve cB cB = 0
  /-- The third differential squares to zero. -/
  cC_sq : convolve cC cC = 0
  /-- The first map is a chain map. -/
  f_comm : convolve cA f = convolve f cB
  /-- The second map is a chain map. -/
  g_comm : convolve cB g = convolve g cC
  /-- The composite is null homotopic. -/
  null : convolve cA H + convolve H cC = convolve f g
  /-- The first map on the copies. -/
  f_diag : ∀ x, f x (e (Sum.inl x)) 0 = 1
  /-- The first map lowers elsewhere. -/
  f_lower : ∀ x x', x' ≠ x → f x (e (Sum.inl x')) 0 ≠ 0 → lt (Sum.inl x') (Sum.inl x)
  /-- The second map on the copies. -/
  g_diag : ∀ y, g (e (Sum.inr y)) y 0 = 1
  /-- The second map lowers elsewhere. -/
  g_lower : ∀ y y', y' ≠ y → g (e (Sum.inr y)) y' 0 ≠ 0 → lt (Sum.inr y') (Sum.inr y)
  /-- The middle differential lowers. -/
  cB_lower : ∀ y x, cB (e (Sum.inr y)) (e (Sum.inl x)) 0 ≠ 0 → lt (Sum.inl x) (Sum.inr y)
  /-- The homotopy lowers. -/
  H_lower : ∀ x y, H x y 0 ≠ 0 → lt (Sum.inr y) (Sum.inl x)

namespace OrderedData

variable {cA : GA → GA → ℤ → ZMod 2} {cB : GB → GB → ℤ → ZMod 2} {cC : GC → GC → ℤ → ZMod 2}
  {f : GA → GB → ℤ → ZMod 2} {g : GB → GC → ℤ → ZMod 2} {H : GA → GC → ℤ → ZMod 2}
  {e : GA ⊕ GC ≃ GB} {lt : GA ⊕ GC → GA ⊕ GC → Prop} [Finite GA] [Finite GB] [Finite GC]

/-- Coefficients of square zero square to zero on hat and `+`. -/
theorem levelMap_sq {G : Type*} [Finite G] {c : G → G → ℤ → ZMod 2}
    (hc : ∀ x y n, n < 0 → c x y n = 0) (h : convolve c c = 0) :
    (∀ v, levelMap c Flavour.plus.levels (levelMap c Flavour.plus.levels v) = 0) ∧
      ∀ v : G →₀ ZMod 2, hatMap c (hatMap c v) = 0 := by
  have h0 : levelMap (0 : G → G → ℤ → ZMod 2) Flavour.plus.levels = 0 :=
    Finsupp.lhom_ext fun p r => by ext q; simp [levelMap_single_apply
      (show IsSummable (0 : G → G → ℤ → ZMod 2) Flavour.plus.levels by intro x y i _; simp)]
  refine ⟨fun v => ?_, fun v => ?_⟩
  · rw [← LinearMap.comp_apply, (levelMap_comp_hat_plus hc hc).2, h, h0, LinearMap.zero_apply]
  · rw [hatMap_hatMap hc hc, h]
    have : hatMap (0 : G → G → ℤ → ZMod 2) = 0 :=
      Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun y => by
        simp [hatMap_single (a := (0 : G → G → ℤ → ZMod 2)) fun _ _ _ _ => rfl])
    rw [this, LinearMap.zero_apply]

variable [IsStrictOrder (GA ⊕ GC) lt]

/-- **Bijectivity on hat homology** of the map into the cone of the second map. -/
theorem isHatBijective (D : OrderedData cA cB cC f g H e lt) :
    IsHatBijective cA (coneCoeff cB cC g) (sumCoeff f H) := by
  have h₁ : ∀ v, hatMap f (hatMap cA v) = hatMap cB (hatMap f v) := fun v => by
    rw [hatMap_hatMap D.cA_neg D.f_neg, hatMap_hatMap D.f_neg D.cB_neg, D.f_comm]
  have h₂ : ∀ v, hatMap g (hatMap cB v) = hatMap cC (hatMap g v) := fun v => by
    rw [hatMap_hatMap D.cB_neg D.g_neg, hatMap_hatMap D.g_neg D.cC_neg, D.g_comm]
  have hH : ∀ v, hatMap g (hatMap f v) + hatMap cC (hatMap H v) + hatMap H (hatMap cA v) = 0 :=
    fun v => by
    rw [hatMap_hatMap D.H_neg D.cC_neg, hatMap_hatMap D.cA_neg D.H_neg,
      hatMap_hatMap D.f_neg D.g_neg, ← D.null, hatMap_add (fun x y _ => convolve_of_neg cA H x y)
        (fun x y _ => convolve_of_neg H cC x y), LinearMap.add_apply, add_right_comm,
      add_assoc, ZModModule.add_self]
  obtain ⟨R, hR, hinj, hex⟩ := exists_shortExact_of_ordered e lt (hatMap f) (hatMap g) (hatMap H)
    (LinearMap.ext h₂ : hatMap g ∘ₗ hatMap cB = hatMap cC ∘ₗ hatMap g)
    (LinearMap.ext hH : hatMap g ∘ₗ hatMap f + hatMap cC ∘ₗ hatMap H + hatMap H ∘ₗ hatMap cA = 0)
    (fun x => by rw [hatMap_single D.f_neg, D.f_diag]; exact isUnit_one)
    (fun x x' h h' => D.f_lower x x' h (by rwa [hatMap_single D.f_neg] at h'))
    (fun y => by rw [hatMap_single D.g_neg, D.g_diag]; exact isUnit_one)
    (fun y y' h h' => D.g_lower y y' h (by rwa [hatMap_single D.g_neg] at h'))
    (fun y x h => D.cB_lower y x (by rwa [hatMap_single D.cB_neg] at h))
    (fun x y h => D.H_lower x y (by rwa [hatMap_single D.H_neg] at h))
  obtain ⟨hI, hS⟩ := bijective_cone_of_shortExact (levelMap_sq D.cA_neg D.cA_sq).2
    (levelMap_sq D.cB_neg D.cB_sq).2 h₁ h₂ hR hinj hex
  obtain ⟨hBs, hCs, hgs⟩ := And.intro (isSummable_hat_plus D.cB_neg).1
    (And.intro (isSummable_hat_plus D.cC_neg).1 (isSummable_hat_plus D.g_neg).1)
  have hneg : ∀ {G : Type _} (v : G × Flavour.hat.levels →₀ ZMod 2), -v = v := fun v =>
    ZModModule.neg_eq_self v
  refine ⟨fun v hv ⟨u, hu⟩ => ?_, fun w hw => ?_⟩
  · obtain ⟨d₁, d₂⟩ := cone_differential hBs hCs hgs u
    rw [hu, (sumCoeff_parts D.f_neg D.H_neg v).1, hneg] at d₁
    rw [hu, (sumCoeff_parts D.f_neg D.H_neg v).2] at d₂
    obtain ⟨a, ha⟩ := hI (hatEquiv GA v) (by rw [hatMap_hatEquiv, hv, map_zero])
      (hatEquiv GB (coneFst _ GB GC _ u)) (hatEquiv GC (coneSnd _ GB GC _ u))
      (by rw [hatMap_hatEquiv, hatMap_hatEquiv, d₁])
      (by rw [hatMap_hatEquiv, hatMap_hatEquiv, hatMap_hatEquiv, d₂, map_add])
    refine ⟨(hatEquiv GA).symm a, (hatEquiv GA).injective ?_⟩
    rw [← ha, hatMap]
    simp
  · obtain ⟨d₁, d₂⟩ := cone_differential hBs hCs hgs w
    rw [hw, map_zero, hneg] at d₁
    rw [hw, map_zero] at d₂
    obtain ⟨a, ha, b', c', hb', hc'⟩ := hS (hatEquiv GB (coneFst _ GB GC _ w))
      (hatEquiv GC (coneSnd _ GB GC _ w)) (by rw [hatMap_hatEquiv, ← d₁, map_zero])
      (by rw [hatMap_hatEquiv, hatMap_hatEquiv, ← map_add, ← d₂, map_zero])
    obtain ⟨v, rfl⟩ := (hatEquiv GA).surjective a
    obtain ⟨b, rfl⟩ := (hatEquiv GB).surjective b'
    obtain ⟨c, rfl⟩ := (hatEquiv GC).surjective c'
    simp only [hatMap_hatEquiv, ← map_add, LinearEquiv.map_eq_zero_iff,
      EmbeddingLike.apply_eq_iff_eq] at ha hb' hc'
    refine ⟨v, ha, coneInl _ GB GC _ b + coneInr _ GB GC _ c, cone_ext ?_ ?_⟩
    · simp only [(cone_differential hBs hCs hgs _).1, map_add, cone_proj_incl.1,
        cone_proj_incl.2.2.1, map_zero, add_zero, hneg, hb', (sumCoeff_parts D.f_neg D.H_neg v).1,
        ZModModule.sub_eq_add]
    · simp only [(cone_differential hBs hCs hgs _).2, map_add, cone_proj_incl.1,
        cone_proj_incl.2.1, cone_proj_incl.2.2.1, cone_proj_incl.2.2.2, map_zero, add_zero,
        zero_add, hc', (sumCoeff_parts D.f_neg D.H_neg v).2, ZModModule.sub_eq_add]

/-- The exact triangle of `HF⁺`, with its first map given on cycles by the first coefficients. -/
theorem exists_exact_triangle_apply (D : OrderedData cA cB cC f g H e lt) :
    ∃ (u : levelHomology cA Flavour.plus.levels →ₗ[(ZMod 2)[X]]
          levelHomology cB Flavour.plus.levels)
      (v : levelHomology cB Flavour.plus.levels →ₗ[(ZMod 2)[X]]
          levelHomology cC Flavour.plus.levels)
      (w : levelHomology cC Flavour.plus.levels →ₗ[(ZMod 2)[X]]
          levelHomology cA Flavour.plus.levels),
      Function.Exact u v ∧ Function.Exact v w ∧ Function.Exact w u ∧
        ∀ x hx hx', u (PolynomialHomology.cycleClass
            (commute_lowerLevel Flavour.plus (isSummable_hat_plus D.cA_neg).2 D.cA_neg) x hx) =
          PolynomialHomology.cycleClass
            (commute_lowerLevel Flavour.plus (isSummable_hat_plus D.cB_neg).2 D.cB_neg)
            (levelMap f Flavour.plus.levels x) hx' := by
  have hK := coneCoeff_neg D.cB_neg D.cC_neg D.g_neg
  have hs : ∀ x y n, n < 0 → sumCoeff f H x y n = 0 := by
    rintro x (y | y) n hn
    exacts [D.f_neg x y n hn, D.H_neg x y n hn]
  have hA := (levelMap_sq D.cA_neg D.cA_sq).1
  have hB := (levelMap_sq D.cB_neg D.cB_sq).1
  have hC := (levelMap_sq D.cC_neg D.cC_sq).1
  have hg : ∀ v, levelMap cC Flavour.plus.levels (levelMap g Flavour.plus.levels v) =
      levelMap g Flavour.plus.levels (levelMap cB Flavour.plus.levels v) := fun v => by
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, (levelMap_comp_hat_plus D.g_neg D.cC_neg).2,
      (levelMap_comp_hat_plus D.cB_neg D.g_neg).2, D.g_comm]
  obtain ⟨i, p, k, hip, hpk, hki, hp⟩ := exists_exact_cone_apply Flavour.plus D.cB_neg D.cC_neg
    D.g_neg (isSummable_hat_plus D.cB_neg).2 (isSummable_hat_plus D.cC_neg).2
    (isSummable_hat_plus D.g_neg).2 hB hC hg
  have hconv : convolve (sumCoeff f H) (coneCoeff cB cC g) = convolve cA (sumCoeff f H) := by
    refine funext₃ fun x z n => ?_
    rcases z with y | y
    · rw [show convolve cA (sumCoeff f H) x (Sum.inl y) n = convolve cA f x y n from rfl, D.f_comm]
      simp only [convolve]
      have := Fintype.ofFinite GB
      have := Fintype.ofFinite GC
      rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
      simp [Fintype.sum_sum_type, sumCoeff, coneCoeff, ZModModule.neg_eq_self]
    · have := congrFun (congrFun (congrFun D.null x) y) n
      rw [show convolve cA (sumCoeff f H) x (Sum.inr y) n = convolve cA H x y n from rfl]
      simp only [convolve, Pi.add_apply] at this ⊢
      have := Fintype.ofFinite GA
      have := Fintype.ofFinite GB
      have := Fintype.ofFinite GC
      simp only [finsum_eq_sum_of_fintype] at *
      simp [Fintype.sum_sum_type, sumCoeff, coneCoeff]
      rw [← this, add_assoc, ZModModule.add_self, add_zero]
  have hcA := (isSummable_hat_plus D.cA_neg).2
  have hsL := (isSummable_hat_plus hs).2
  have hKsq := cone_sq (isSummable_hat_plus D.cB_neg).2 (isSummable_hat_plus D.cC_neg).2
    (isSummable_hat_plus D.g_neg).2 hB hC hg
  have hchain : ∀ v, levelMap (coneCoeff cB cC g) Flavour.plus.levels
      (levelMap (sumCoeff f H) Flavour.plus.levels v) =
      levelMap (sumCoeff f H) Flavour.plus.levels (levelMap cA Flavour.plus.levels v) := fun v => by
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, (levelMap_comp_hat_plus hs hK).2,
      (levelMap_comp_hat_plus D.cA_neg hs).2, hconv]
  have hU := commute_lowerLevel Flavour.plus hcA D.cA_neg
  have hU' := commute_lowerLevel Flavour.plus (isSummable_hat_plus hK).2 hK
  obtain ⟨Φ, hΦ⟩ := PolynomialHomology.exists_map hU hU'
    (levelMap (sumCoeff f H) Flavour.plus.levels)
    (fun v hv => (hchain v).trans (by
      rw [show levelMap cA Flavour.plus.levels v = 0 from hv, map_zero]))
    (fun v => ⟨_, hchain v⟩)
    (fun v _ => by rw [lowerLevel_levelMap _ hsL hs, sub_self]; exact zero_mem _)
  obtain ⟨hi, hsur⟩ := quasiIso_of_hat (by exact ⟨0, fun _ h => h⟩) D.cA_neg hK hs hA hKsq hchain
    (levelMap_hat_comp_eq hs hK D.cA_neg hs hchain) D.isHatBijective.1 D.isHatBijective.2
  let E := LinearEquiv.ofBijective Φ ⟨(injective_iff_map_eq_zero Φ).2 fun a ha => by
      obtain ⟨v, hv, rfl⟩ := exists_cycleClass_eq hU a
      rw [hΦ] at ha
      exact (cycleClass_eq_zero hU).2 (hi v hv ((cycleClass_eq_zero hU').1 ha)),
    fun b => by
      obtain ⟨w, hw, rfl⟩ := exists_cycleClass_eq hU' b
      obtain ⟨v, hv, hvw⟩ := hsur w hw
      exact ⟨cycleClass hU v hv, (hΦ _ _).trans (cycleClass_eq hU' hvw)⟩⟩
  have hfst : ∀ v, coneFst (ZMod 2) GB GC _ (levelMap (sumCoeff f H) Flavour.plus.levels v) =
      levelMap f Flavour.plus.levels v := fun v => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single p r =>
      ext ⟨y, j⟩
      simp [levelMap_single_apply hsL, levelMap_single_apply (isSummable_hat_plus D.f_neg).2,
        sumCoeff]
  refine ⟨p ∘ₗ E.toLinearMap, k, E.symm.toLinearMap ∘ₗ i, fun y => ?_, fun y => ?_, fun y => ?_,
    fun v hv hv' => ?_⟩
  · rw [hpk y]
    exact ⟨fun ⟨z, hz⟩ => ⟨E.symm z, (congrArg p (E.apply_symm_apply z)).trans hz⟩,
      fun ⟨z, hz⟩ => ⟨E z, hz⟩⟩
  · show E.symm (i y) = 0 ↔ _
    exact E.symm.map_eq_zero_iff.trans (hki y)
  · show p (E y) = 0 ↔ _
    rw [hip (E y)]
    exact ⟨fun ⟨z, hz⟩ => ⟨z, (congrArg E.symm hz).trans (E.symm_apply_apply y)⟩,
      fun ⟨z, hz⟩ => ⟨z, (E.apply_symm_apply (i z)).symm.trans (congrArg E hz)⟩⟩
  · show p (Φ _) = _
    refine (congrArg p (hΦ v hv)).trans ((hp _ _ ?_).trans ?_)
    · rw [hfst]; exact hv'
    · exact cycleClass_eq _ (by rw [hfst, sub_self]; exact zero_mem _)

/-- **The exact triangle of `HF⁺`.** -/
theorem exists_exact_triangle (D : OrderedData cA cB cC f g H e lt) :
    ∃ (u : levelHomology cA Flavour.plus.levels →ₗ[(ZMod 2)[X]]
          levelHomology cB Flavour.plus.levels)
      (v : levelHomology cB Flavour.plus.levels →ₗ[(ZMod 2)[X]]
          levelHomology cC Flavour.plus.levels)
      (w : levelHomology cC Flavour.plus.levels →ₗ[(ZMod 2)[X]]
          levelHomology cA Flavour.plus.levels),
      Function.Exact u v ∧ Function.Exact v w ∧ Function.Exact w u := by
  obtain ⟨u, v, w, h₁, h₂, h₃, -⟩ := D.exists_exact_triangle_apply
  exact ⟨u, v, w, h₁, h₂, h₃⟩

end OrderedData

end FloerAnalysis.Surgery.Plus
