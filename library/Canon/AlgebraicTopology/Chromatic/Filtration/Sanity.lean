import Canon.AlgebraicTopology.Chromatic.Filtration
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.CategoryTheory.Localization.Bousfield
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Monoidal.Preadditive

universe w

open CategoryTheory Limits MonoidalCategory ZeroObject

namespace CategoryTheory

section Filtrations

variable {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ] [MonoidalCategory C]

/-- If `η : 𝟙 ⟶ L` is the `L_n`-localization of the unit (`L` is `E(n)`-local and `η` induces
bijections into every `E(n)`-local object), then `C_n π_k S⁰ = ker(f ↦ f ≫ η)`. -/
theorem chromaticFiltration_mem_iff_comp_eq_zero (K : ℕ∞ → C) (n : ℕ) {L : C}
    (hL : (ObjectProperty.rightOrthogonal fun W =>
      ∀ i : ℕ, i ≤ n → (i : ℕ∞) ∉ chromaticSupport K W) L) (η : 𝟙_ C ⟶ L)
    (hη : (ObjectProperty.rightOrthogonal fun W =>
      ∀ i : ℕ, i ≤ n → (i : ℕ∞) ∉ chromaticSupport K W).isLocal η)
    {k : ℤ} (f : (𝟙_ C)⟦k⟧ ⟶ 𝟙_ C) :
    f ∈ chromaticFiltration K n k ↔ f ≫ η = 0 := by
  constructor
  · intro hf
    exact hf hL η
  · intro hf
    show ∀ ⦃Y : C⦄, _ → ∀ g : 𝟙_ C ⟶ Y, f ≫ g = 0
    intro Y hY g
    obtain ⟨g', rfl⟩ := (hη Y hY).2 g
    rw [← Category.assoc, hf, zero_comp]

/-- If `K(0), …, K(n)` are all zero, every object is `L_n`-acyclic, `L_n S⁰ = 0` and
`C_n π_k S⁰` is all of `π_k S⁰`. -/
theorem chromaticFiltration_eq_top_of_isZero [MonoidalPreadditive C] (K : ℕ∞ → C) (n : ℕ)
    (hK : ∀ i : ℕ, i ≤ n → IsZero (K i)) (k : ℤ) : chromaticFiltration K n k = ⊤ := by
  rw [eq_top_iff]
  intro f _
  show ∀ ⦃Y : C⦄, _ → ∀ g : 𝟙_ C ⟶ Y, f ≫ g = 0
  intro Y hY g
  have hacyc : ∀ i : ℕ, i ≤ n → (i : ℕ∞) ∉ chromaticSupport K Y := by
    rintro i hi ⟨m, h, hh⟩
    apply hh
    have hz : IsZero (K i ⊗ Y) := by
      rw [IsZero.iff_id_eq_zero, ← id_whiskerRight, (hK i hi).eq_of_src (𝟙 _) 0,
        MonoidalPreadditive.zero_whiskerRight]
    exact hz.eq_of_tgt _ _
  have h1 : 𝟙 Y = 0 := hY (𝟙 Y) hacyc
  rw [← Category.comp_id g, h1, comp_zero, comp_zero]

/-- If `K(n)` is the unit and `π_*` detects zero objects (the unit is a weak generator), the only
`L_n`-acyclic objects are zero, so `L_n` is the identity and `C_n π_k S⁰ = 0`. -/
theorem chromaticFiltration_eq_bot_of_iso_unit [HasZeroObject C] (K : ℕ∞ → C) (n : ℕ)
    (hG : IsWeakGenerator (𝟙_ C)) (e : K n ≅ 𝟙_ C) (k : ℤ) : chromaticFiltration K n k = ⊥ := by
  rw [eq_bot_iff]
  intro f hf
  have hloc : ∀ Y : C, (ObjectProperty.rightOrthogonal fun W =>
      ∀ i : ℕ, i ≤ n → (i : ℕ∞) ∉ chromaticSupport K W) Y := by
    intro Y W g hW
    have hπ : ∀ (m : ℤ) (x : (𝟙_ C)⟦m⟧ ⟶ W), x = 0 := by
      intro m x
      have h0 : x ≫ (whiskerRightIso e W ≪≫ λ_ W).inv = 0 := by
        by_contra hne
        exact hW n le_rfl ⟨m, _, hne⟩
      rw [← Category.comp_id x, ← (whiskerRightIso e W ≪≫ λ_ W).inv_hom_id, ← Category.assoc, h0,
        zero_comp]
    have : IsIso (0 : W ⟶ 0) := hG _ (by
      rintro G ⟨m⟩ h
      exact ⟨0, (isZero_zero C).eq_of_tgt _ _, fun y _ => hπ m y⟩)
    exact ((isZero_zero C).of_iso (asIso (0 : W ⟶ 0))).eq_of_src _ _
  have h : f ≫ 𝟙 (𝟙_ C) = 0 := hf (hloc _) (𝟙 _)
  rw [Category.comp_id] at h
  exact (AddSubgroup.mem_bot).2 h

/-- The chromatic filtration is descending: `C_{n+1} π_k S⁰ ⊆ C_n π_k S⁰`. -/
theorem chromaticFiltration_succ_le (K : ℕ∞ → C) (n : ℕ) (k : ℤ) :
    chromaticFiltration K (n + 1) k ≤ chromaticFiltration K n k := by
  intro f hf
  show ∀ ⦃Y : C⦄, _ → ∀ g : 𝟙_ C ⟶ Y, f ≫ g = 0
  intro Y hY g
  exact hf (fun W x hW => hY x fun i hi => hW i (hi.trans n.le_succ)) g

/-- If `KU` is zero, every object is `KU`-acyclic, so the K-local objects are the zero objects. -/
theorem isKLocal_iff_isZero [MonoidalPreadditive C] {KU : C} (hKU : IsZero KU) (X : C) :
    isKLocal KU X ↔ IsZero X := by
  constructor
  · intro hX
    rw [IsZero.iff_id_eq_zero]
    refine hX (𝟙 X) fun m f => ?_
    have hz : IsZero (KU ⊗ X) := by
      rw [IsZero.iff_id_eq_zero, ← id_whiskerRight, hKU.eq_of_src (𝟙 _) 0,
        MonoidalPreadditive.zero_whiskerRight]
    exact hz.eq_of_tgt _ _
  · intro hX W f _
    exact hX.eq_of_tgt _ _

/-- If `KU` is the unit and the unit is a weak generator, the only `KU`-acyclics are zero, so
every object is K-local. -/
theorem isKLocal_of_iso_unit [HasZeroObject C] {KU : C} (hG : IsWeakGenerator (𝟙_ C))
    (e : KU ≅ 𝟙_ C) (X : C) : isKLocal KU X := by
  intro W g hW
  have hπ : ∀ (m : ℤ) (x : (𝟙_ C)⟦m⟧ ⟶ W), x = 0 := by
    intro m x
    have h0 : x ≫ (whiskerRightIso e W ≪≫ λ_ W).inv = 0 := hW m _
    rw [← Category.comp_id x, ← (whiskerRightIso e W ≪≫ λ_ W).inv_hom_id, ← Category.assoc, h0,
      zero_comp]
  have : IsIso (0 : W ⟶ 0) := hG _ (by
    rintro G ⟨m⟩ h
    exact ⟨0, (isZero_zero C).eq_of_tgt _ _, fun y _ => hπ m y⟩)
  exact ((isZero_zero C).of_iso (asIso (0 : W ⟶ 0))).eq_of_src _ _

/-- K-local objects are closed under subobjects: if `Y ⟶ X` is a monomorphism and `X` is
K-local, so is `Y`. (A left orthogonal class, ⸢K-colocal⸣, is instead closed under quotients.) -/
theorem isKLocal_of_mono {KU X Y : C} (m : Y ⟶ X) [Mono m] (hX : isKLocal KU X) :
    isKLocal KU Y := by
  intro W g hW
  rw [← cancel_mono m, zero_comp]
  exact hX (g ≫ m) hW

variable [HasZeroObject C] [∀ n : ℤ, Functor.Additive (shiftFunctor C n)] [Pretriangulated C]

/-- If `η : 𝟙 ⟶ L` is the `L^f_n`-localization of the unit (`L` is right orthogonal to
`Loc(C_{n+1})` and `η` induces bijections into every such object), then
`C^f_n π_k S⁰ = ker(f ↦ f ≫ η)`. -/
theorem geometricFiltration_mem_iff_comp_eq_zero (F : ObjectProperty C) (K : ℕ∞ → C) (n : ℕ)
    {L : C}
    (hL : (ObjectProperty.localizingClosure.{w} (chromaticThickSubcategory F K (n + 1))).rightOrthogonal L)
    (η : 𝟙_ C ⟶ L)
    (hη : (ObjectProperty.localizingClosure.{w}
      (chromaticThickSubcategory F K (n + 1))).rightOrthogonal.isLocal η)
    {k : ℤ} (f : (𝟙_ C)⟦k⟧ ⟶ 𝟙_ C) :
    f ∈ geometricFiltration.{w} F K n k ↔ f ≫ η = 0 := by
  constructor
  · intro hf
    exact hf hL η
  · intro hf
    show ∀ ⦃Y : C⦄, _ → ∀ g : 𝟙_ C ⟶ Y, f ≫ g = 0
    intro Y hY g
    obtain ⟨g', rfl⟩ := (hη Y hY).2 g
    rw [← Category.assoc, hf, zero_comp]

/-- If the unit is itself a finite object of type `≥ n + 1`, then `L^f_n S⁰ = 0` and
`C^f_n π_k S⁰` is all of `π_k S⁰`. -/
theorem geometricFiltration_eq_top_of_unit_mem (F : ObjectProperty C) (K : ℕ∞ → C) (n : ℕ)
    (h1 : chromaticThickSubcategory F K (n + 1) (𝟙_ C)) (k : ℤ) :
    geometricFiltration.{w} F K n k = ⊤ := by
  rw [eq_top_iff]
  intro f _
  show ∀ ⦃Y : C⦄, _ → ∀ g : 𝟙_ C ⟶ Y, f ≫ g = 0
  intro Y hY g
  rw [hY g (fun Q _ hS => hS _ h1), comp_zero]

/-- The geometric filtration is descending: `C^f_{n+1} π_k S⁰ ⊆ C^f_n π_k S⁰`. -/
theorem geometricFiltration_succ_le (F : ObjectProperty C) (K : ℕ∞ → C) (n : ℕ) (k : ℤ) :
    geometricFiltration.{w} F K (n + 1) k ≤ geometricFiltration.{w} F K n k := by
  intro f hf
  show ∀ ⦃Y : C⦄, _ → ∀ g : 𝟙_ C ⟶ Y, f ≫ g = 0
  intro Y hY g
  refine hf (fun W x hW => hY x fun Q hQ hS => hW Q hQ fun X hX => hS X ⟨hX.1, ?_⟩) g
  exact hX.2.trans (Set.Ici_subset_Ici.2 (by exact_mod_cast Nat.le_succ (n + 1)))

end Filtrations

section LocalizedTensor

/-- The identity of `Discrete (FreeMonoid Bool)` as a (trivially) reflective subcategory. -/
instance : Reflective (𝟭 (Discrete (FreeMonoid Bool))) where
  L := 𝟭 _
  adj := Adjunction.id

/-- In the non-commutative monoidal category `Discrete (FreeMonoid Bool)`, with `L = id`, the
localized smash product of `a` and `b` is `a * b`, not `b * a`. -/
theorem localizedTensor_discrete_freeMonoid :
    (⟨FreeMonoid.of true⟩ : Discrete (FreeMonoid Bool)) ⊗̂[𝟭 _] ⟨FreeMonoid.of false⟩ =
      ⟨FreeMonoid.ofList [true, false]⟩ :=
  rfl

/-- If `ι X ⊗ ι Y` is already local, `ι X ⊗ ι Y ≅ ι Z`, then `X ⊗̂ Y ≅ Z`. -/
theorem localizedTensor_iso_of_tensor_iso {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory D] (ι : C ⥤ D) [Reflective ι] {X Y Z : C}
    (e : ι.obj X ⊗ ι.obj Y ≅ ι.obj Z) : Nonempty (X ⊗̂[ι] Y ≅ Z) :=
  ⟨(reflector ι).mapIso e ≪≫ (asIso (reflectorAdjunction ι).counit).app Z⟩

end LocalizedTensor

end CategoryTheory
