import Canon.AlgebraicTopology.Chromatic.AdamsNovikov
import Mathlib.CategoryTheory.Monoidal.Preadditive

universe v u

open CategoryTheory Limits MonoidalCategory MonObj

namespace CategoryTheory.Pretriangulated.AdamsNovikovSanity

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ] [MonoidalCategory C]

/-- Filtration `≥ 1` is Hopkins' factorization of length one: `f` is zero on `E_k` for every
degree `k ∈ ℤ` (not only in degree `0`). -/
theorem hasAdamsFiltrationGE_one_iff (E : C) {X Y : C} (f : X ⟶ Y) :
    HasAdamsFiltrationGE E 1 f ↔ ∀ (k : ℤ) (x : (𝟙_ C)⟦k⟧ ⟶ E ⊗ X), x ≫ E ◁ f = 0 := by
  constructor
  · rintro ⟨Z, g, h, -, hh, rfl⟩ k x
    rw [MonoidalCategory.whiskerLeft_comp, ← Category.assoc]
    exact hh k _
  · intro hf
    exact ⟨X, 𝟙 X, f, trivial, hf, Category.id_comp f⟩

/-- For `E = 𝕊`, an element `f ∈ π_k 𝕊` has `𝕊`-Adams filtration `≥ 1` iff `f = 0`. -/
theorem sphere_hasAdamsFiltrationGE_one_iff [MonoidalPreadditive C] {k : ℤ}
    (f : (𝟙_ C)⟦k⟧ ⟶ 𝟙_ C) : HasAdamsFiltrationGE (𝟙_ C) 1 f ↔ f = 0 := by
  constructor
  · rintro ⟨Z, g, h, -, hh, rfl⟩
    have := hh k ((λ_ ((𝟙_ C)⟦k⟧)).inv ≫ 𝟙_ C ◁ g)
    rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ← leftUnitor_inv_naturality] at this
    exact (cancel_mono (λ_ (𝟙_ C)).inv).1 (by rw [this, zero_comp])
  · rintro rfl
    exact ⟨_, 𝟙 _, 0, trivial,
      fun k x => by rw [MonoidalPreadditive.whiskerLeft_zero, comp_zero], Category.id_comp _⟩

/-- The zero map has every `E`-Adams filtration: `adamsFiltration E 0 = ⊤`. -/
theorem adamsFiltration_zero [MonoidalPreadditive C] (E X Y : C) :
    adamsFiltration E (0 : X ⟶ Y) = ⊤ := by
  have h : ∀ s : ℕ, HasAdamsFiltrationGE E s (0 : X ⟶ Y) := by
    intro s
    induction s with
    | zero => trivial
    | succ s ih =>
      exact ⟨Y, 0, 0, ih,
        fun k x => by rw [MonoidalPreadditive.whiskerLeft_zero, comp_zero], comp_zero⟩
  apply top_le_iff.1
  rw [← ENat.iSup_natCast]
  unfold adamsFiltration
  exact iSup_mono fun s => le_iSup (fun _ : HasAdamsFiltrationGE E s (0 : X ⟶ Y) => (s : ℕ∞)) (h s)

/-- For `E = 𝕊`, every non-zero element of `π_k 𝕊` has `𝕊`-Adams filtration exactly `0`. -/
theorem sphere_adamsFiltration_of_ne_zero {k : ℤ} (f : (𝟙_ C)⟦k⟧ ⟶ 𝟙_ C) (hf : f ≠ 0) :
    adamsFiltration (𝟙_ C) f = 0 := by
  refine le_antisymm (iSup₂_le fun s hs => ?_) zero_le
  cases s with
  | zero => exact Nat.cast_zero.le
  | succ s =>
    obtain ⟨Z, g, h, -, hh, rfl⟩ := hs
    exfalso
    apply hf
    have := hh k ((λ_ ((𝟙_ C)⟦k⟧)).inv ≫ 𝟙_ C ◁ g)
    rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ← leftUnitor_inv_naturality] at this
    exact (cancel_mono (λ_ (𝟙_ C)).inv).1 (by rw [this, zero_comp])

/-- Degenerate case: where `π_k 𝕊 = 0` the vanishing curve is `⊥` (no non-zero element). -/
theorem vanishingCurve_eq_bot (E : C) (k : ℤ) (h : ∀ f : (𝟙_ C)⟦k⟧ ⟶ 𝟙_ C, f = 0) :
    vanishingCurve E k = ⊥ :=
  le_bot_iff.1 (iSup₂_le fun f hf => absurd (h f) hf)

/-- For `E = 𝕊`, the vanishing curve is `0` wherever `π_k 𝕊 ≠ 0`. -/
theorem sphere_vanishingCurve {k : ℤ} (f₀ : (𝟙_ C)⟦k⟧ ⟶ 𝟙_ C) (hf₀ : f₀ ≠ 0) :
    vanishingCurve (𝟙_ C) k = ((0 : ℕ∞) : WithBot ℕ∞) :=
  le_antisymm (iSup₂_le fun f hf => by rw [sphere_adamsFiltration_of_ne_zero f hf])
    (le_iSup₂_of_le f₀ hf₀ (by rw [sphere_adamsFiltration_of_ne_zero f₀ hf₀]))

section Resolution

variable [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Each tower map `a : Y_{s+1} → Y_s` (`s ≥ 0`) of an `E`-Adams resolution is zero on `E_k`
for every `k`. -/
theorem eAdamsResolution_a_zero_on_homology [MonoidalPreadditive C] {E X : C} [MonObj E]
    (A : EAdamsResolution E X) (s₀ s₁ : ℤ) (h : s₀ + 1 = s₁) (hs : 0 ≤ s₀) (k : ℤ)
    (x : (𝟙_ C)⟦k⟧ ⟶ E ⊗ A.Y s₁) : x ≫ E ◁ A.a s₀ s₁ h = 0 := by
  apply A.monic s₀ hs k
  have h0 : A.a s₀ s₁ h ≫ A.b s₀ = 0 := comp_distTriang_mor_zero₁₂ _ (A.distinguished s₀ s₁ h)
  rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, h0,
    MonoidalPreadditive.whiskerLeft_zero, comp_zero]

/-- The cofibres `K_s`, `s < 0`, of an `E`-Adams resolution are zero, so `E_1^{s,t} = 0`. -/
theorem eAdamsResolution_isZero_K {E X : C} [MonObj E] (A : EAdamsResolution E X) (s : ℤ)
    (hs : s < 0) : IsZero (A.K s) :=
  Triangle.isZero₃_of_isIso₁ _ (A.distinguished s (s + 1) rfl) (A.isIso_of_neg s (s + 1) rfl hs)

/-- `E_r^{s,t}` is a subquotient of `E_1^{s,t} = π_{t-s}(K_s) = [𝕊, K_s⟦s-t⟧]`: it vanishes when
that homotopy group does. -/
theorem eAdamsResolution_page_subsingleton {E X : C} [MonObj E] (A : EAdamsResolution E X)
    (r : ℕ+) (s t : ℤ) (hK : ∀ f : 𝟙_ C ⟶ (A.K s)⟦s - t⟧, f = 0) :
    Subsingleton (A.page r s t) := by
  have hE : Subsingleton (𝟙_ C ⟶ (A.K s)⟦s - t⟧) := ⟨fun x y => (hK x).trans (hK y).symm⟩
  have key : ∀ {G : Type v} [AddCommGroup G] (Z : AddSubgroup G) (N : AddSubgroup Z),
      Subsingleton G → Subsingleton (Z ⧸ N) := by
    intro G _ Z N h
    refine ⟨fun a b => ?_⟩
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨z', rfl⟩ := QuotientAddGroup.mk_surjective b
    rw [show z = z' from Subtype.ext (h.elim _ _)]
  exact key _ _ hE

/-- The composite `Y_s → Y_{s-1} → ⋯ → Y_0 ≅ X` of the tower maps. -/
def resolutionToX {E X : C} [MonObj E] (A : EAdamsResolution E X) : ∀ s : ℕ, A.Y s ⟶ X
  | 0 => A.base.hom
  | s + 1 => A.a (s : ℤ) ((s + 1 : ℕ) : ℤ) (by omega) ≫ resolutionToX A s

/-- An element of `π_* X` lifting to `Y_s` has `E`-Adams filtration `≥ s`: the composite
`Y_s → X` does (the spectral sequence filters `π_* X` by the `E`-Adams filtration). -/
theorem hasAdamsFiltrationGE_resolutionToX [MonoidalPreadditive C] {E X : C} [MonObj E]
    (A : EAdamsResolution E X) (s : ℕ) : HasAdamsFiltrationGE E s (resolutionToX A s) := by
  have key : ∀ (m : ℕ) {W Z V : C} (u : W ⟶ Z) (v : Z ⟶ V), IsZeroOnHomology E u →
      HasAdamsFiltrationGE E m v → HasAdamsFiltrationGE E (m + 1) (u ≫ v) := by
    intro m
    induction m with
    | zero =>
      intro W Z V u v hu _
      exact ⟨W, 𝟙 W, u ≫ v, trivial, fun k x => by
        rw [MonoidalCategory.whiskerLeft_comp, ← Category.assoc, hu k x, zero_comp],
        Category.id_comp _⟩
    | succ m ih =>
      intro W Z V u v hu hv
      obtain ⟨Z', g, h, hg, hh, rfl⟩ := hv
      exact ⟨Z', u ≫ g, h, ih u g hu hg, hh, Category.assoc _ _ _⟩
  induction s with
  | zero => trivial
  | succ s ih =>
    show HasAdamsFiltrationGE E (s + 1)
      (A.a (s : ℤ) ((s + 1 : ℕ) : ℤ) (by omega) ≫ resolutionToX A s)
    exact key s _ _ (fun k x => eAdamsResolution_a_zero_on_homology A _ _ _ (by omega) k x) ih

end Resolution

noncomputable section StandardEAdams

open ZeroObject

namespace StandardResolution

theorem ofNat_not_neg (n : ℕ) : ¬ Int.ofNat n < 0 := by
  simp only [Int.ofNat_eq_natCast]; omega

theorem ofNat_add_one_ne (n m : ℕ) : Int.ofNat n + 1 ≠ Int.negSucc m := by
  simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega

theorem negSucc_add_one_ne (k m : ℕ) : Int.negSucc k + 1 ≠ Int.ofNat (m + 1) := by
  simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega

theorem negSucc_not_nonneg (k : ℕ) : ¬ 0 ≤ Int.negSucc k := by
  simp only [Int.negSucc_eq]; omega

theorem eq_add_one_of_ofNat {n m : ℕ} (h : Int.ofNat n + 1 = Int.ofNat m) : m = n + 1 := by
  simp only [Int.ofNat_eq_natCast] at h; omega

variable (E : C) [MonObj E]

/-- The unit map `Y ≅ 𝟙_ C ⊗ Y ⟶ E ⊗ Y`. -/
def unitMap (Y : C) : Y ⟶ E ⊗ Y := (λ_ Y).inv ≫ η[E] ▷ Y

omit [Preadditive C] [HasShift C ℤ] in
/-- `E ◁ unitMap E Y` is split by the multiplication of `E` (right unit law). -/
theorem whiskerLeft_unitMap_retraction (Y : C) :
    E ◁ unitMap E Y ≫ (α_ E E Y).inv ≫ μ[E] ▷ Y = 𝟙 _ := by
  simp only [unitMap, MonoidalCategory.whiskerLeft_comp, ← triangle_assoc_comp_right_inv,
    Category.assoc]
  rw [associator_inv_naturality_middle_assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight,
    ← comp_whiskerRight, MonObj.mul_one, Iso.inv_hom_id, id_whiskerRight]

omit [HasShift C ℤ] in
/-- `E ◁ unitMap E Y` is a split monomorphism, so a map killed by it is zero. -/
theorem whiskerLeft_unitMap_eq_zero (Y : C) {W : C} (x : W ⟶ E ⊗ Y)
    (hx : x ≫ E ◁ unitMap E Y = 0) : x = 0 := by
  rw [← Category.comp_id x, ← whiskerLeft_unitMap_retraction E Y, ← Category.assoc, hx,
    zero_comp]

omit [Preadditive C] [HasShift C ℤ] in
/-- `E ⊗ Y` is `E`-injective: `η ▷ (E ⊗ Y)` is split by the multiplication (left unit law). -/
theorem unitMap_tensor_retraction (Y : C) :
    (λ_ (E ⊗ Y)).inv ≫ η[E] ▷ (E ⊗ Y) ≫ (α_ E E Y).inv ≫ μ[E] ▷ Y = 𝟙 _ := by
  rw [leftUnitor_tensor_inv, Category.assoc, associator_inv_naturality_left_assoc,
    Iso.hom_inv_id_assoc, ← comp_whiskerRight, ← comp_whiskerRight, MonObj.one_mul,
    Iso.inv_hom_id, id_whiskerRight]

variable [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The fibre `F ⟶ Y` of the unit map `Y ⟶ E ⊗ Y` (a chosen distinguished triangle). -/
def fib (Y : C) : C := (distinguished_cocone_triangle₁ (unitMap E Y)).choose

/-- The map `F ⟶ Y` from the fibre of the unit map. -/
def fibMap (Y : C) : fib E Y ⟶ Y :=
  (distinguished_cocone_triangle₁ (unitMap E Y)).choose_spec.choose

/-- The connecting map `E ⊗ Y ⟶ F⟦1⟧` of the fibre triangle of the unit map. -/
def fibDelta (Y : C) : E ⊗ Y ⟶ (fib E Y)⟦(1 : ℤ)⟧ :=
  (distinguished_cocone_triangle₁ (unitMap E Y)).choose_spec.choose_spec.choose

theorem fib_distinguished (Y : C) :
    Triangle.mk (fibMap E Y) (unitMap E Y) (fibDelta E Y) ∈ distTriang C :=
  (distinguished_cocone_triangle₁ (unitMap E Y)).choose_spec.choose_spec.choose_spec

end StandardResolution

variable [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

namespace StandardResolution

variable (E : C) [MonObj E] (X : C)

/-- `Y_n`, `n ∈ ℕ`: `Y_0 = X` and `Y_{n+1}` the fibre of the unit map `Y_n ⟶ E ⊗ Y_n`. -/
def towerNat : ℕ → C
  | 0 => X
  | n + 1 => fib E (towerNat n)

/-- `Y_s`, `s ∈ ℤ`: `Y_s = X` for `s < 0`. -/
def towerY : ℤ → C
  | Int.ofNat n => towerNat E X n
  | Int.negSucc _ => X

/-- `K_s = E ⊗ Y_s` for `s ≥ 0`, and `0` for `s < 0`. -/
def towerK : ℤ → C
  | Int.ofNat n => E ⊗ towerNat E X n
  | Int.negSucc _ => 0

/-- `a : Y_{s+1} ⟶ Y_s`: the fibre map for `s ≥ 0`, the identity of `X` for `s < 0`. -/
def towerA : ∀ s₀ s₁ : ℤ, s₀ + 1 = s₁ → (towerY E X s₁ ⟶ towerY E X s₀)
  | Int.ofNat n, Int.ofNat m, h =>
      ((eqToHom (congrArg (towerNat E X) (eq_add_one_of_ofNat h)) :
        towerNat E X m ⟶ towerNat E X (n + 1)) ≫ fibMap E (towerNat E X n) :
          towerNat E X m ⟶ towerNat E X n)
  | Int.ofNat n, Int.negSucc m, h => absurd h (ofNat_add_one_ne n m)
  | Int.negSucc _, Int.ofNat 0, _ => 𝟙 X
  | Int.negSucc k, Int.ofNat (m + 1), h => absurd h (negSucc_add_one_ne k m)
  | Int.negSucc _, Int.negSucc _, _ => 𝟙 X

/-- `b : Y_s ⟶ K_s`: the unit map for `s ≥ 0`. -/
def towerB : ∀ s : ℤ, towerY E X s ⟶ towerK E X s
  | Int.ofNat n => unitMap E (towerNat E X n)
  | Int.negSucc _ => 0

/-- `c : K_s ⟶ Y_{s+1}⟦1⟧`: the connecting map of the fibre triangle for `s ≥ 0`. -/
def towerC : ∀ s₀ s₁ : ℤ, s₀ + 1 = s₁ → (towerK E X s₀ ⟶ (towerY E X s₁)⟦(1 : ℤ)⟧)
  | Int.ofNat n, Int.ofNat m, h =>
      (fibDelta E (towerNat E X n) ≫
        (shiftFunctor C (1 : ℤ)).map
          (eqToHom (congrArg (towerNat E X) (eq_add_one_of_ofNat h)).symm :
            towerNat E X (n + 1) ⟶ towerNat E X m) :
              E ⊗ towerNat E X n ⟶ (towerNat E X m)⟦(1 : ℤ)⟧)
  | Int.ofNat n, Int.negSucc m, h => absurd h (ofNat_add_one_ne n m)
  | Int.negSucc _, _, _ => 0

theorem tower_distinguished : ∀ s₀ s₁ (h : s₀ + 1 = s₁),
    Triangle.mk (towerA E X s₀ s₁ h) (towerB E X s₀) (towerC E X s₀ s₁ h) ∈ distTriang C
  | Int.ofNat n, Int.ofNat m, h => by
      obtain rfl := eq_add_one_of_ofNat h
      simp only [towerA, towerB, towerC, eqToHom_refl]
      erw [Category.id_comp, Functor.map_id, Category.comp_id]
      exact fib_distinguished E (towerNat E X n)
  | Int.ofNat n, Int.negSucc m, h => absurd h (ofNat_add_one_ne n m)
  | Int.negSucc _, Int.ofNat 0, _ => contractible_distinguished X
  | Int.negSucc k, Int.ofNat (m + 1), h => absurd h (negSucc_add_one_ne k m)
  | Int.negSucc _, Int.negSucc _, _ => contractible_distinguished X

theorem tower_isIso_of_neg : ∀ s₀ s₁ (h : s₀ + 1 = s₁), s₀ < 0 → IsIso (towerA E X s₀ s₁ h)
  | Int.ofNat n, _, _, hs => absurd hs (ofNat_not_neg n)
  | Int.negSucc _, Int.ofNat 0, _, _ => inferInstanceAs (IsIso (𝟙 X))
  | Int.negSucc k, Int.ofNat (m + 1), h, _ => absurd h (negSucc_add_one_ne k m)
  | Int.negSucc _, Int.negSucc _, _, _ => inferInstanceAs (IsIso (𝟙 X))

theorem tower_injective : ∀ s : ℤ, 0 ≤ s → ∃ q : E ⊗ towerK E X s ⟶ towerK E X s,
    (λ_ (towerK E X s)).inv ≫ η[E] ▷ towerK E X s ≫ q = 𝟙 _
  | Int.ofNat n, _ => ⟨(α_ E E _).inv ≫ μ[E] ▷ _, unitMap_tensor_retraction E (towerNat E X n)⟩
  | Int.negSucc k, hs => absurd hs (negSucc_not_nonneg k)

theorem tower_monic : ∀ s : ℤ, 0 ≤ s → ∀ (k : ℤ) (x : (𝟙_ C)⟦k⟧ ⟶ E ⊗ towerY E X s),
    x ≫ E ◁ towerB E X s = 0 → x = 0
  | Int.ofNat n, _, _, x, hx => whiskerLeft_unitMap_eq_zero E (towerNat E X n) x hx
  | Int.negSucc k, hs, _, _, _ => absurd hs (negSucc_not_nonneg k)

end StandardResolution

/-- The *standard `E`-Adams resolution* of `X`, for any monoid `E` in `C`: `Y_0 = X`, `Y_{s+1}`
the fibre of the unit map `Y_s ⟶ E ⊗ Y_s`, and `K_s = E ⊗ Y_s` (`E`-injective through the
multiplication of `E`), with `Y_s = X`, `K_s = 0` for `s < 0`. It is the canonical resolution
of Hopkins §3.4 (for `E = MU`, the canonical Adams–Novikov resolution): `K_0 = E ⊗ X` is the
free `E`-module on `X`, not zero in general.
Catalogue: ht-con-adams-novikov-spectral-sequence. -/
def standardEAdamsResolution {E X : C} [MonObj E] : EAdamsResolution E X where
  Y := StandardResolution.towerY E X
  K := StandardResolution.towerK E X
  a := StandardResolution.towerA E X
  b := StandardResolution.towerB E X
  c := StandardResolution.towerC E X
  distinguished := StandardResolution.tower_distinguished E X
  base := Iso.refl X
  isIso_of_neg := StandardResolution.tower_isIso_of_neg E X
  injective := StandardResolution.tower_injective E X
  monic := StandardResolution.tower_monic E X

/-- In the standard resolution, `b_0 : Y_0 = X ⟶ K_0 = E ⊗ X` is the unit map of `E` on `X`. -/
theorem standardEAdamsResolution_b_zero {E X : C} [MonObj E] :
    (standardEAdamsResolution (E := E) (X := X)).b 0 = (λ_ X).inv ≫ η[E] ▷ X :=
  rfl

end StandardEAdams

end CategoryTheory.Pretriangulated.AdamsNovikovSanity
