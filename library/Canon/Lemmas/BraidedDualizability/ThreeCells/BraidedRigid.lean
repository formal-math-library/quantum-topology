/-
A zigzag in a braided linear monoidal category of bounded growth is invertible.
-/
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# Invertibility of zigzags in braided categories of bounded growth

In a braided preadditive monoidal category let `η : 𝟙 ⟶ x ⊗ G` and `ε : G ⊗ x ⟶ 𝟙` be such
that every `𝟙 ⟶ x ⊗ G` comes from `η`, every morphism `G ⊗ x ⟶ 𝟙` is regular and
`e ↦ x ◁ (G ◁ e ≫ ε)` detects zero. If `e` followed by the zigzag is zero and `u = s ≫ ε'` is
the idempotent scalar of a regular inverse `s` of `ε' = G ◁ e ≫ ε`, then for suitable `Z` on
which `u` is nonzero the part of `Z` supported by `u` occurs `n` times, triangularly, in
`G ⊗ (x ⊗ Z)`. A linear bound on the growth of `Z ↦ G ⊗ (x ⊗ Z)` thus forces `e = 0`, and the
zigzag is invertible when `End x` is finite-dimensional.
-/

namespace BraidedDualizability.ThreeCells

open CategoryTheory MonoidalCategory Category Limits

universe v u

/-- An endomorphism of a finite-dimensional object which only kills zero from the left is
invertible. -/
theorem isIso_of_left_regular {k : Type*} [Field k] {E : Type*} [Category E] [Preadditive E]
    [Linear k E] {x : E}
    [FiniteDimensional k (x ⟶ x)] (z : x ⟶ x) (h : ∀ e : x ⟶ x, e ≫ z = 0 → e = 0) :
    IsIso z := by
  have hinj : Function.Injective (Linear.rightComp k x z) :=
    (injective_iff_map_eq_zero _).2 h
  obtain ⟨w, hw : w ≫ z = 𝟙 x⟩ := LinearMap.injective_iff_surjective.1 hinj (𝟙 x)
  refine ⟨w, hinj ?_, hw⟩
  change (z ≫ w) ≫ z = 𝟙 x ≫ z
  rw [assoc, hw, comp_id, id_comp]

/-- An endomorphism of a finite-dimensional object which only kills zero from the right is
invertible. -/
theorem isIso_of_right_regular {k : Type*} [Field k] {E : Type*} [Category E] [Preadditive E]
    [Linear k E] {x : E}
    [FiniteDimensional k (x ⟶ x)] (z : x ⟶ x) (h : ∀ e : x ⟶ x, z ≫ e = 0 → e = 0) :
    IsIso z := by
  have hinj : Function.Injective (Linear.leftComp k x z) :=
    (injective_iff_map_eq_zero _).2 h
  obtain ⟨w, hw : z ≫ w = 𝟙 x⟩ := LinearMap.injective_iff_surjective.1 hinj (𝟙 x)
  refine ⟨w, hw, hinj ?_⟩
  change z ≫ w ≫ z = z ≫ 𝟙 x
  rw [reassoc_of% hw, comp_id]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- An endomorphism of the unit, acting on an object. -/
def scalar (c : 𝟙_ C ⟶ 𝟙_ C) (Z : C) : Z ⟶ Z :=
  (λ_ Z).inv ≫ c ▷ Z ≫ (λ_ Z).hom

/-- Scalars are natural. -/
theorem scalar_naturality (c : 𝟙_ C ⟶ 𝟙_ C) {Z Z' : C} (f : Z ⟶ Z') :
    scalar c Z ≫ f = f ≫ scalar c Z' := by
  simp only [scalar, assoc, leftUnitor_inv_naturality_assoc, ← leftUnitor_naturality,
    whisker_exchange_assoc]

/-- Scalars compose. -/
theorem scalar_comp (c d : 𝟙_ C ⟶ 𝟙_ C) (Z : C) :
    scalar c Z ≫ scalar d Z = scalar (c ≫ d) Z := by
  simp [scalar]

section Braided

variable [BraidedCategory C] {x G : C}

/-- In a braided category a scalar acts on a product through the second factor. -/
theorem scalar_tensor (c : 𝟙_ C ⟶ 𝟙_ C) (A Z : C) : scalar c (A ⊗ Z) = A ◁ scalar c Z := by
  have h : c ▷ A ≫ (β_ (𝟙_ C) A).hom = (β_ (𝟙_ C) A).hom ≫ A ◁ c :=
    BraidedCategory.braiding_naturality_left c A
  have hA : (λ_ A).inv ≫ c ▷ A ≫ (λ_ A).hom = (ρ_ A).inv ≫ A ◁ c ≫ (ρ_ A).hom := by
    rw [braiding_tensorUnit_left] at h
    simp only [assoc] at h
    calc _ = (λ_ A).inv ≫ (c ▷ A ≫ (λ_ A).hom ≫ (ρ_ A).inv) ≫ (ρ_ A).hom := by simp
      _ = _ := by rw [h]; simp
  calc scalar c (A ⊗ Z) = ((λ_ A).inv ≫ c ▷ A ≫ (λ_ A).hom) ▷ Z := by
        simp only [scalar]; monoidal
    _ = A ◁ scalar c Z := by rw [hA]; simp only [scalar]; monoidal

/-- The interchange `x ⊗ (G ⊗ Z) ≅ G ⊗ (x ⊗ Z)` of a braided category. -/
def interchange (x G Z : C) : x ⊗ (G ⊗ Z) ≅ G ⊗ (x ⊗ Z) :=
  (α_ x G Z).symm ≪≫ whiskerRightIso (β_ G x).symm Z ≪≫ α_ G x Z

/-- The braiding carries the insertion of `η` to the left of `x` to its insertion to the
right. -/
theorem unit_whiskerRight_braiding (η : 𝟙_ C ⟶ x ⊗ G) :
    (λ_ x).inv ≫ η ▷ x ≫ (α_ x G x).hom ≫ x ◁ (β_ G x).hom =
      (ρ_ x).inv ≫ x ◁ η ≫ (α_ x x G).inv ≫ (β_ x x).inv ▷ G ≫ (α_ x x G).hom := by
  have h := BraidedCategory.braiding_naturality_left η x
  rw [BraidedCategory.braiding_tensor_left_hom, braiding_tensorUnit_left] at h
  rw [← cancel_mono ((α_ x x G).inv ≫ (β_ x x).hom ▷ G ≫ (α_ x x G).hom)]
  calc _ = (λ_ x).inv ≫ η ▷ x ≫ (α_ x G x).hom ≫ x ◁ (β_ G x).hom ≫ (α_ x x G).inv ≫
        (β_ x x).hom ▷ G ≫ (α_ x x G).hom := by simp only [assoc]
    _ = (λ_ x).inv ≫ ((λ_ x).hom ≫ (ρ_ x).inv) ≫ x ◁ η := congrArg ((λ_ x).inv ≫ ·) h
    _ = _ := by simp

variable [Preadditive C] [MonoidalPreadditive C]

/-- A triangular family of `m` copies of the part of `Z` supported by the scalar `c`, in
`G ⊗ (x ⊗ Z)`, whose projections are annihilated by `η`. -/
def HasTriangularFamily (η : 𝟙_ C ⟶ x ⊗ G) (c : 𝟙_ C ⟶ 𝟙_ C) (m : ℕ) (Z : C) : Prop :=
  ∃ (i : Fin m → (Z ⟶ G ⊗ (x ⊗ Z))) (p : Fin m → (G ⊗ (x ⊗ Z) ⟶ Z)),
    (∀ j, i j ≫ p j = scalar c Z) ∧ (∀ j l, j < l → i j ≫ p l = 0) ∧
      ∀ l, (λ_ (x ⊗ Z)).inv ≫ η ▷ (x ⊗ Z) ≫ (α_ x G (x ⊗ Z)).hom ≫ x ◁ p l = 0

variable {η : 𝟙_ C ⟶ x ⊗ G} {ε : G ⊗ x ⟶ 𝟙_ C}

/-- A triangular family at `Z` gives one with one more member at `x ⊗ Z`, when the zigzag
vanishes. -/
theorem HasTriangularFamily.succ
    (hz : (λ_ x).inv ≫ η ▷ x ≫ (α_ x G x).hom ≫ x ◁ ε ≫ (ρ_ x).hom = 0)
    (s : 𝟙_ C ⟶ G ⊗ x)
    (hη : ∀ φ : 𝟙_ C ⟶ x ⊗ G, ∃ e : x ⟶ x, η ≫ e ▷ G = φ) {m : ℕ} {Z : C}
    (h : HasTriangularFamily η (s ≫ ε) m Z) :
    HasTriangularFamily η (s ≫ ε) (m + 1) (x ⊗ Z) := by
  obtain ⟨i, p, hdiag, hzero, hq⟩ := h
  have hfirst : (λ_ (x ⊗ (x ⊗ Z))).inv ≫ η ▷ (x ⊗ (x ⊗ Z)) ≫
      (α_ x G (x ⊗ (x ⊗ Z))).hom ≫
        x ◁ ((α_ G x (x ⊗ Z)).inv ≫ ε ▷ (x ⊗ Z) ≫ (λ_ (x ⊗ Z)).hom) = 0 := by
    calc _ = ((λ_ x).inv ≫ η ▷ x ≫ (α_ x G x).hom ≫ x ◁ ε ≫ (ρ_ x).hom) ▷ (x ⊗ Z) := by
          monoidal
      _ = 0 := by rw [hz, MonoidalPreadditive.zero_whiskerRight]
  have key : ∀ l, (λ_ (x ⊗ Z)).inv ≫ s ▷ (x ⊗ Z) ≫ (α_ G x (x ⊗ Z)).hom ≫
      (interchange x G (x ⊗ Z)).inv ≫ x ◁ p l = 0 := by
    intro l
    obtain ⟨e, he⟩ := hη (s ≫ (β_ G x).hom)
    calc _ = (λ_ (x ⊗ Z)).inv ≫ (s ≫ (β_ G x).hom) ▷ (x ⊗ Z) ≫ (α_ x G (x ⊗ Z)).hom ≫
          x ◁ p l := by simp [interchange]
      _ = (λ_ (x ⊗ Z)).inv ≫ η ▷ (x ⊗ Z) ≫ (α_ x G (x ⊗ Z)).hom ≫
          e ▷ (G ⊗ (x ⊗ Z)) ≫ x ◁ p l := by rw [← he]; simp
      _ = ((λ_ (x ⊗ Z)).inv ≫ η ▷ (x ⊗ Z) ≫ (α_ x G (x ⊗ Z)).hom ≫ x ◁ p l) ≫ e ▷ Z := by
          rw [← whisker_exchange]; simp only [assoc]
      _ = 0 := by rw [hq, zero_comp]
  refine ⟨Fin.cons ((λ_ _).inv ≫ s ▷ (x ⊗ Z) ≫ (α_ G x _).hom)
      fun l => x ◁ i l ≫ (interchange x G _).hom,
    Fin.cons ((α_ G x _).inv ≫ ε ▷ (x ⊗ Z) ≫ (λ_ _).hom)
      fun l => (interchange x G _).inv ≫ x ◁ p l, ?_, ?_, ?_⟩
  · intro j
    cases j using Fin.cases with
    | zero => simp [scalar]
    | succ j =>
      simp only [Fin.cons_succ, assoc, Iso.hom_inv_id_assoc,
        ← MonoidalCategory.whiskerLeft_comp, hdiag, scalar_tensor]
  · intro j l hjl
    cases l using Fin.cases with
    | zero => exact absurd hjl (Fin.not_lt_zero j)
    | succ l =>
      cases j using Fin.cases with
      | zero => simpa only [Fin.cons_zero, Fin.cons_succ, assoc] using key l
      | succ j =>
        simp only [Fin.cons_succ, assoc, Iso.hom_inv_id_assoc,
          ← MonoidalCategory.whiskerLeft_comp, hzero j l (Fin.succ_lt_succ_iff.1 hjl),
          MonoidalPreadditive.whiskerLeft_zero]
  · intro l
    cases l using Fin.cases with
    | zero => simpa only [Fin.cons_zero] using hfirst
    | succ l =>
      simp only [Fin.cons_succ, interchange, Iso.trans_inv, Iso.symm_inv,
        whiskerRightIso_inv]
      calc _ = 𝟙 _ ⊗≫ ((λ_ x).inv ≫ η ▷ x ≫ (α_ x G x).hom ≫ x ◁ (β_ G x).hom) ▷ (x ⊗ Z) ⊗≫
            x ◁ x ◁ p l := by monoidal
        _ = 𝟙 _ ⊗≫ x ◁ η ▷ (x ⊗ Z) ⊗≫
            ((β_ x x).inv ▷ (G ⊗ (x ⊗ Z)) ≫ (x ⊗ x) ◁ p l) ⊗≫ 𝟙 _ := by
          rw [unit_whiskerRight_braiding η]; monoidal
        _ = 𝟙 _ ⊗≫ x ◁ ((λ_ (x ⊗ Z)).inv ≫ η ▷ (x ⊗ Z) ≫ (α_ x G (x ⊗ Z)).hom ≫ x ◁ p l) ⊗≫
            (β_ x x).inv ▷ Z ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; monoidal
        _ = 0 := by
          rw [hq l, MonoidalPreadditive.whiskerLeft_zero]
          simp [monoidalComp]

/-- In a braided category of bounded growth only zero followed by the zigzag of a universal
unit and counit is zero. -/
theorem eq_zero_of_comp_zigzag_eq_zero
    (hη : ∀ φ : 𝟙_ C ⟶ x ⊗ G, ∃ e : x ⟶ x, η ≫ e ▷ G = φ)
    (hreg : ∀ φ : G ⊗ x ⟶ 𝟙_ C, ∃ s, φ ≫ s ≫ φ = φ)
    (hε : ∀ e : x ⟶ x, x ◁ (G ◁ e ≫ ε) = 0 → e = 0)
    {k : Type*} [Field k] (F : C ⥤ ModuleCat k) [F.Additive] [F.Faithful]
    [∀ Z, FiniteDimensional k (F.obj Z)] (c : ℕ)
    (hc : ∀ (Z : C) (f : Z ⟶ Z), f ≫ f = f →
      Module.finrank k (LinearMap.range (F.map (G ◁ x ◁ f)).hom) ≤
        c * Module.finrank k (LinearMap.range (F.map f).hom))
    (e : x ⟶ x)
    (he : e ≫ (λ_ x).inv ≫ η ▷ x ≫ (α_ x G x).hom ≫ x ◁ ε ≫ (ρ_ x).hom = 0) : e = 0 := by
  by_contra hne
  obtain ⟨s₀, hs₀⟩ := hreg (G ◁ e ≫ ε)
  set ε' := G ◁ e ≫ ε
  have hz : (λ_ x).inv ≫ η ▷ x ≫ (α_ x G x).hom ≫ x ◁ ε' ≫ (ρ_ x).hom = 0 := by
    calc _ = 𝟙 _ ⊗≫ (η ▷ x ≫ (x ⊗ G) ◁ e) ⊗≫ x ◁ ε ⊗≫ 𝟙 _ := by
          simp only [ε']; monoidal
      _ = 0 := by rw [← whisker_exchange, ← he]; monoidal
  let s := s₀ ≫ ε' ≫ s₀
  have hsε : s ≫ ε' = s₀ ≫ ε' := by simp only [s, assoc, hs₀]
  let u := s ≫ ε'
  have hus : u ≫ s = s := by
    simp only [u, hsε]; simp only [s, assoc, reassoc_of% hs₀]
  have huu : u ≫ u = u := by
    conv_lhs => arg 2; simp only [u]
    rw [reassoc_of% hus]
  have hεu : ε' ≫ u = ε' := by simp only [u, hsε, hs₀]
  have h₀ : scalar u x ≠ 0 := by
    intro h
    have h1 : scalar u (𝟙_ C) = u := by simp only [scalar]; monoidal
    have hn := scalar_naturality u (ρ_ x).hom
    rw [h, comp_zero, scalar_tensor, h1] at hn
    have hx : x ◁ u = 0 := by
      rw [← cancel_mono (ρ_ x).hom, hn, zero_comp]
    exact hne (hε e (by
      change x ◁ ε' = 0
      rw [← hεu, MonoidalCategory.whiskerLeft_comp, hx, comp_zero]))
  have hins : ∀ Z, scalar u (x ⊗ Z) = 0 → scalar u Z = 0 := by
    intro Z hZ
    have h1 : ((λ_ Z).inv ≫ s ▷ Z ≫ (α_ G x Z).hom) =
        ((λ_ Z).inv ≫ s ▷ Z ≫ (α_ G x Z).hom) ≫ G ◁ scalar u (x ⊗ Z) := by
      rw [← scalar_tensor, ← scalar_naturality]
      conv_lhs => rw [← hus]
      simp [scalar]
    have h2 : (λ_ Z).inv ≫ s ▷ Z ≫ (α_ G x Z).hom = 0 := by
      rw [h1, hZ, MonoidalPreadditive.whiskerLeft_zero, comp_zero]
    calc scalar u Z = ((λ_ Z).inv ≫ s ▷ Z ≫ (α_ G x Z).hom) ≫
          (α_ G x Z).inv ≫ ε' ▷ Z ≫ (λ_ Z).hom := by simp [scalar, u]
      _ = 0 := by rw [h2, zero_comp]
  have h : ∀ m : ℕ, ∃ Z, scalar u Z ≠ 0 ∧ HasTriangularFamily η u m Z := by
    intro m
    induction m with
    | zero =>
      exact ⟨x, h₀, Fin.elim0, Fin.elim0,
        fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
    | succ m ih =>
      obtain ⟨Z, hZ, hm⟩ := ih
      exact ⟨x ⊗ Z, fun h0 => hZ (hins Z h0), hm.succ hz s hη⟩
  obtain ⟨Z, hZ, i, p, hdiag, hzero, -⟩ := h (c + 1)
  let P := LinearMap.range (F.map (scalar u Z)).hom
  let Q := LinearMap.range (F.map (G ◁ x ◁ scalar u Z)).hom
  have hP : ∀ v : P, (F.map (scalar u Z)).hom v = v := by
    rintro ⟨_, w, rfl⟩
    change ((F.map (scalar u Z)) ≫ F.map (scalar u Z)).hom w = _
    rw [← F.map_comp, scalar_comp, huu]
  have hmem : ∀ (j : Fin (c + 1)) (v : P), (F.map (i j)).hom v ∈ Q := by
    intro j v
    refine ⟨(F.map (i j)).hom v, ?_⟩
    calc (F.map (G ◁ x ◁ scalar u Z)).hom ((F.map (i j)).hom v)
        = (F.map (scalar u Z ≫ i j)).hom v := by
          rw [scalar_naturality, scalar_tensor, scalar_tensor, F.map_comp]; rfl
      _ = (F.map (i j)).hom ((F.map (scalar u Z)).hom v) := by rw [F.map_comp]; rfl
      _ = _ := by rw [hP]
  let L : (Fin (c + 1) → P) →ₗ[k] Q :=
    ∑ j, (((F.map (i j)).hom ∘ₗ P.subtype).codRestrict Q (hmem j)) ∘ₗ LinearMap.proj j
  have hL : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    funext j
    induction j using (inferInstance : WellFoundedGT (Fin (c + 1))).wf.induction with
    | h j ih =>
      have h1 : (F.map (p j)).hom (L v : F.obj _) = 0 := by rw [hv]; simp
      have h2 : (F.map (p j)).hom (L v : F.obj _) = (v j : F.obj Z) := by
        rw [show (L v : F.obj _) = ∑ l, (F.map (i l)).hom (v l) by
          simp only [L, LinearMap.sum_apply, AddSubmonoidClass.coe_finsetSum]
          rfl, map_sum,
          Finset.sum_eq_single j]
        · change (F.map (i j) ≫ F.map (p j)).hom (v j : F.obj Z) = _
          rw [← F.map_comp, hdiag, hP]
        · intro l _ hlj
          rcases lt_or_gt_of_ne hlj with hlt | hgt
          · change (F.map (i l) ≫ F.map (p j)).hom (v l : F.obj Z) = 0
            rw [← F.map_comp, hzero l j hlt, F.map_zero]
            rfl
          · rw [ih l hgt]; simp
        · simp
      exact Subtype.ext (h2.symm.trans h1)
  have h1 := LinearMap.finrank_le_finrank_of_injective hL
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at h1
  have h3 : 0 < Module.finrank k P := by
    refine Nat.pos_of_ne_zero fun hb => hZ (F.map_injective ?_)
    rw [F.map_zero]
    exact ModuleCat.hom_ext (LinearMap.range_eq_bot.1 (Submodule.finrank_eq_zero.1 hb))
  have h4 : Module.finrank k Q ≤ c * Module.finrank k P :=
    hc Z (scalar u Z) (by rw [scalar_comp, huu])
  nlinarith

/-- In a braided linear category of bounded growth the zigzag of a universal unit and counit is
invertible. -/
theorem isIso_zigzag_of_bounded_growth {k : Type*} [Field k] [Linear k C]
    [FiniteDimensional k (x ⟶ x)]
    (hη : ∀ φ : 𝟙_ C ⟶ x ⊗ G, ∃ e : x ⟶ x, η ≫ e ▷ G = φ)
    (hreg : ∀ φ : G ⊗ x ⟶ 𝟙_ C, ∃ s, φ ≫ s ≫ φ = φ)
    (hε : ∀ e : x ⟶ x, x ◁ (G ◁ e ≫ ε) = 0 → e = 0)
    (F : C ⥤ ModuleCat k) [F.Additive] [F.Faithful]
    [∀ Z, FiniteDimensional k (F.obj Z)] (c : ℕ)
    (hc : ∀ (Z : C) (f : Z ⟶ Z), f ≫ f = f →
      Module.finrank k (LinearMap.range (F.map (G ◁ x ◁ f)).hom) ≤
        c * Module.finrank k (LinearMap.range (F.map f).hom)) :
    IsIso ((λ_ x).inv ≫ η ▷ x ≫ (α_ x G x).hom ≫ x ◁ ε ≫ (ρ_ x).hom) :=
  isIso_of_left_regular (k := k) _ fun e he =>
    eq_zero_of_comp_zigzag_eq_zero hη hreg hε F c hc e he

end Braided

end BraidedDualizability.ThreeCells
