import Canon.AlgebraicTopology.Chromatic.ChromaticSplitting
import Mathlib.Algebra.Homology.BifunctorHomotopy
import Mathlib.Algebra.Homology.HomotopyCategory.HomologicalFunctor
import Mathlib.Algebra.Homology.Localization
import Mathlib.Algebra.Homology.Monoidal
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.CategoryTheory.Localization.Monoidal.Basic
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.RingTheory.ZMod.UnitsCyclic

noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite Pretriangulated

namespace ChromaticSplittingSanity

/-- In a monoidal preadditive category a monoid object with zero unit is zero:
`λ_X = (η ▷ X) ≫ μ = 0`. -/
theorem isZero_of_one_eq_zero {D : Type*} [Category* D] [Preadditive D] [MonoidalCategory D]
    [MonoidalPreadditive D] {X : D} [MonObj X] (h : (MonObj.one : 𝟙_ D ⟶ X) = 0) : IsZero X := by
  have hl : (λ_ X).hom = 0 := by
    rw [← MonObj.one_mul X, h, MonoidalPreadditive.zero_whiskerRight, zero_comp]
  rw [IsZero.iff_id_eq_zero, ← (λ_ X).inv_hom_id, hl, comp_zero]

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
  [MonoidalPreadditive C] {p : ℕ} [Fact p.Prime] {hfp : (Subgroup ℤ_[p]ˣ)ᵒᵖ ⥤ C} {g : ℤ_[p]ˣ}
  (F : HeightOneFiberSequence hfp g)

local notation "Kμ" => hfp.obj (op (CommGroup.torsion ℤ_[p]ˣ))
local notation "ιL" => hfp.map (Quiver.Hom.op (homOfLE (le_top : CommGroup.torsion ℤ_[p]ˣ ≤ ⊤)))
local notation "ψg" => HeightOneFiberSequence.adams F g

/-- Characterisation (exactness of (4.4) on `π₀`): a class `x ∈ π₀K^{hμ}` fixed by `ψ^g` comes
from `π₀L_{K(1)}S⁰`. -/
theorem exists_lift_of_comp_adams (x : 𝟙_ C ⟶ Kμ) (hx : x ≫ ψg = x) :
    ∃ y : 𝟙_ C ⟶ hfp.obj (op ⊤), x = y ≫ ιL := by
  have h : x ≫ (ψg - 𝟙 _) = 0 := by
    rw [Preadditive.comp_sub, hx, Category.comp_id, sub_self]
  obtain ⟨y, hy⟩ : ∃ y : 𝟙_ C ⟶ hfp.obj (op ⊤), x = y ≫ ιL :=
    Triangle.coyoneda_exact₂ _ F.distinguished x h
  exact ⟨y, hy⟩

/-- Characterisation: the unit `η : S⁰ → K^{hμ}` comes from `π₀L_{K(1)}S⁰` (it is fixed by
`ψ^g`, so (4.4) lifts it), as the unit of `L_{K(1)}S⁰` followed by the ring map to `K^{hμ}`. -/
theorem exists_lift_one : ∃ y : 𝟙_ C ⟶ hfp.obj (op ⊤), F.monObj.one = y ≫ ιL :=
  exists_lift_of_comp_adams F _ (F.one_comp_adams g)

/-- When `ψ^g` acts trivially on `π₀K^{hμ}`, the map `ζ₁ : S⁰ → ΣL_{K(1)}S⁰` vanishes
exactly when `K^{hμ}` is zero; so `ζ₁ ≠ 0` for every nonzero `K^{hμ}`. -/
theorem zetaMap_eq_zero_iff (hψ : ∀ x : 𝟙_ C ⟶ Kμ, x ≫ ψg = x) :
    F.zetaMap = 0 ↔ IsZero Kμ := by
  constructor
  · intro h
    obtain ⟨y, hy⟩ : ∃ y : 𝟙_ C ⟶ Kμ, F.monObj.one = y ≫ (ψg - 𝟙 _) :=
      Triangle.coyoneda_exact₃ _ F.distinguished _ h
    have h0 : F.monObj.one = 0 := by
      rw [hy, Preadditive.comp_sub, hψ y, Category.comp_id, sub_self]
    let _ := F.monObj
    exact isZero_of_one_eq_zero h0
  · intro h
    rw [HeightOneFiberSequence.zetaMap, h.eq_of_tgt F.monObj.one 0, zero_comp]

/-- Characterisation: `ζ₁` is `δ` of the class of the unit in `coker(ψ^g - 1)` on `π₀K^{hμ}`;
changing the unit by an element of the image of `ψ^g - 1` does not change it. -/
theorem add_comp_δ_eq_zetaMap (y : 𝟙_ C ⟶ Kμ) :
    (F.monObj.one + y ≫ (ψg - 𝟙 _)) ≫ F.δ = F.zetaMap := by
  have h : (ψg - 𝟙 _) ≫ F.δ = 0 := comp_distTriang_mor_zero₂₃ _ F.distinguished
  rw [Preadditive.add_comp, Category.assoc y, h, comp_zero, add_zero,
    HeightOneFiberSequence.zetaMap]

/-- Characterisation: `ζ₁` dies in `π₋₁K^{hμ}`, `S⁰ → ΣL_{K(1)}S⁰ → ΣK^{hμ}` is zero. -/
theorem zetaMap_comp_shift_map : F.zetaMap ≫ ιL⟦(1 : ℤ)⟧' = 0 := by
  have h : F.δ ≫ ιL⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ F.distinguished
  rw [HeightOneFiberSequence.zetaMap, Category.assoc, h, comp_zero]

/-- Agreement: suspending `ζ₁ ∈ π₋₁L_{K(1)}S⁰` gives back the composite
`S⁰ → K^{hμ} → ΣL_{K(1)}S⁰`, through `𝟙 ≅ 𝟙⟦-1⟧⟦1⟧`. -/
theorem shiftNegShift_inv_comp_shift_zeta :
    (shiftNegShift (𝟙_ C) (1 : ℤ)).inv ≫ F.zeta⟦(1 : ℤ)⟧' = F.zetaMap := by
  have e : (shiftShiftNeg (hfp.obj (op ⊤)) (1 : ℤ)).hom⟦(1 : ℤ)⟧' =
      (shiftNegShift ((hfp.obj (op ⊤))⟦(1 : ℤ)⟧) (1 : ℤ)).hom := by
    rw [← cancel_epi ((shiftShiftNeg (hfp.obj (op ⊤)) (1 : ℤ)).inv⟦(1 : ℤ)⟧'),
      shift_equiv_triangle, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id]
    exact CategoryTheory.Functor.map_id _ _
  have n : F.zetaMap⟦(-1 : ℤ)⟧'⟦(1 : ℤ)⟧' ≫
      (shiftNegShift ((hfp.obj (op ⊤))⟦(1 : ℤ)⟧) (1 : ℤ)).hom =
        (shiftNegShift (𝟙_ C) (1 : ℤ)).hom ≫ F.zetaMap :=
    (shiftEquiv C (1 : ℤ)).counit.naturality F.zetaMap
  rw [HeightOneFiberSequence.zeta, CategoryTheory.Functor.map_comp, e, n, Iso.inv_hom_id_assoc]

/-- When `ψ^g` acts trivially on `π₀K^{hμ}`, `ζ₁ ∈ π₋₁L_{K(1)}S⁰` is zero exactly when
`K^{hμ}` is zero; so `ζ₁ ≠ 0` for every nonzero `K^{hμ}`. -/
theorem zeta_eq_zero_iff (hψ : ∀ x : 𝟙_ C ⟶ Kμ, x ≫ ψg = x) :
    F.zeta = 0 ↔ IsZero Kμ := by
  rw [← zetaMap_eq_zero_iff F hψ]
  constructor
  · intro h
    rw [← shiftNegShift_inv_comp_shift_zeta F, h, CategoryTheory.Functor.map_zero, comp_zero]
  · intro h
    rw [HeightOneFiberSequence.zeta, h, CategoryTheory.Functor.map_zero, zero_comp]

end ChromaticSplittingSanity

namespace ChromaticSplittingSanity.PrepModel

open PadicInt

/-- `4` generates the kernel of `(ℤ/3ⁿ⁺¹)ˣ → (ℤ/3)ˣ`. -/
theorem zpowers_four_eq_ker (n : ℕ) (v : (ZMod (3 ^ (n + 1)))ˣ)
    (hv : (v : ZMod (3 ^ (n + 1))) = 4) :
    Subgroup.zpowers v =
      (ZMod.unitsMap (pow_dvd_pow 3 (Nat.le_add_left 1 n) : 3 ^ 1 ∣ 3 ^ (n + 1))).ker := by
  have hord : orderOf v = 3 ^ n := by
    rw [← orderOf_injective _ Units.coeHom_injective v, Units.coeHom_apply, hv]
    have := ZMod.orderOf_one_add_prime Nat.prime_three (by norm_num) n
    norm_num at this
    exact this
  have hle : Subgroup.zpowers v ≤
      (ZMod.unitsMap (pow_dvd_pow 3 (Nat.le_add_left 1 n) : 3 ^ 1 ∣ 3 ^ (n + 1))).ker := by
    rw [Subgroup.zpowers_le, MonoidHom.mem_ker, Units.ext_iff]
    simp only [ZMod.unitsMap, Units.coe_map, MonoidHom.coe_coe, ZMod.castHom_apply, hv,
      Units.val_one]
    rw [show (4 : ZMod (3 ^ (n + 1))) = ((4 : ℕ) : ZMod _) by norm_num, ZMod.cast_natCast
      (pow_dvd_pow 3 (Nat.le_add_left 1 n))]
    decide
  refine Subgroup.eq_of_le_of_card_ge hle ?_
  rw [Nat.card_zpowers, hord]
  have hsurj :=
    ZMod.unitsMap_surjective (pow_dvd_pow 3 (Nat.le_add_left 1 n) : 3 ^ 1 ∣ 3 ^ (n + 1))
  have hidx := (ZMod.unitsMap (pow_dvd_pow 3 (Nat.le_add_left 1 n) :
    3 ^ 1 ∣ 3 ^ (n + 1))).ker.card_mul_index
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj, Subgroup.card_top,
    Nat.card_eq_fintype_card (α := (ZMod (3 ^ 1))ˣ),
    Nat.card_eq_fintype_card (α := (ZMod (3 ^ (n + 1)))ˣ), ZMod.card_units_eq_totient,
    ZMod.card_units_eq_totient, Nat.totient_prime_pow Nat.prime_three (Nat.succ_pos n),
    Nat.totient_prime_pow Nat.prime_three one_pos] at hidx
  have h3 : 3 ^ (n + 1 - 1) * (3 - 1) = 3 ^ n * 2 := by rw [Nat.add_sub_cancel]
  rw [h3] at hidx
  have h1 : 3 ^ (1 - 1) * (3 - 1) = 2 := rfl
  rw [h1] at hidx
  omega

/-- Membership in `U`: `u ≡ 1` mod `4` (`p = 2`) or mod `p`. -/
theorem mem_principalUnits_iff {p : ℕ} [Fact p.Prime] (u : ℤ_[p]ˣ) :
    u ∈ principalUnits p ↔ toZModPow (if p = 2 then 2 else 1) (u : ℤ_[p]) = 1 := by
  rw [principalUnits, MonoidHom.mem_ker, Units.ext_iff]
  rfl

/-- `U` is closed in `ℤ_pˣ` at `p = 3`: it is the preimage of the closed ball `‖x - 1‖ ≤ 3⁻¹`. -/
theorem principalUnits_three_eq_preimage :
    (principalUnits 3 : Set ℤ_[3]ˣ) =
      Units.val ⁻¹' Metric.closedBall (1 : ℤ_[3]) ((3 : ℝ) ^ (-1 : ℤ)) := by
  ext u
  rw [SetLike.mem_coe, mem_principalUnits_iff, Set.mem_preimage, Metric.mem_closedBall,
    dist_eq_norm]
  have h := norm_le_pow_iff_mem_span_pow ((u : ℤ_[3]) - 1) 1
  rw [Nat.cast_one, Nat.cast_ofNat] at h
  rw [h, ← ker_toZModPow, RingHom.mem_ker, map_sub, map_one, sub_eq_zero]
  rfl

/-- `4 = 1 + 3` is a topological generator of `U = 1 + 3ℤ₃`. -/
theorem isTopologicalGenerator_four (ψ : ℤ_[3]ˣ) (hψ : (ψ : ℤ_[3]) = 4) :
    IsTopologicalGenerator 3 ψ := by
  have hemb : Topology.IsInducing (Units.val : ℤ_[3]ˣ → ℤ_[3]) :=
    Units.isOpenEmbedding_val.isInducing
  have hψU : ψ ∈ principalUnits 3 := by
    rw [mem_principalUnits_iff, hψ, map_ofNat]
    decide
  apply Set.Subset.antisymm
  · have hcl : IsClosed (principalUnits 3 : Set ℤ_[3]ˣ) := by
      rw [principalUnits_three_eq_preimage]
      exact Metric.isClosed_closedBall.preimage Units.continuous_val
    exact closure_minimal ((Subgroup.zpowers_le.mpr hψU : _)) hcl
  · intro u hu
    rw [hemb.closure_eq_preimage_closure_image, Set.mem_preimage, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 3 : ℝ) < 1)
    let v : (ZMod (3 ^ (n + 1)))ˣ := Units.map (toZModPow (n + 1) : ℤ_[3] →+* _).toMonoidHom ψ
    have hv : (v : ZMod (3 ^ (n + 1))) = 4 := by
      simp only [v, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, hψ, map_ofNat]
    let w : (ZMod (3 ^ (n + 1)))ˣ := Units.map (toZModPow (n + 1) : ℤ_[3] →+* _).toMonoidHom u
    have hw : w ∈ Subgroup.zpowers v := by
      rw [zpowers_four_eq_ker n v hv, MonoidHom.mem_ker, Units.ext_iff]
      have hu' := (mem_principalUnits_iff u).mp hu
      change toZModPow 1 (u : ℤ_[3]) = 1 at hu'
      simp only [ZMod.unitsMap, w, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe,
        Units.val_one]
      rw [← RingHom.comp_apply, zmod_cast_comp_toZModPow 1 (n + 1) (Nat.le_add_left 1 n), hu']
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hw
    refine ⟨((ψ ^ k : ℤ_[3]ˣ) : ℤ_[3]), ⟨ψ ^ k, Subgroup.zpow_mem_zpowers ψ k, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    have hker :
        (u : ℤ_[3]) - ((ψ ^ k : ℤ_[3]ˣ) : ℤ_[3]) ∈ Ideal.span {(3 : ℤ_[3]) ^ (n + 1)} := by
      rw [show (3 : ℤ_[3]) = ((3 : ℕ) : ℤ_[3]) from rfl, ← ker_toZModPow, RingHom.mem_ker,
        map_sub, sub_eq_zero]
      have := congrArg Units.val hk
      simp only [v, w, ← map_zpow, Units.coe_map, RingHom.toMonoidHom_eq_coe,
        MonoidHom.coe_coe] at this
      exact this.symm
    have hle := (norm_le_pow_iff_mem_span_pow _ (n + 1)).mpr hker
    calc _ ≤ (3 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) := by exact_mod_cast hle
      _ < (1 / 3 : ℝ) ^ n := by
        rw [zpow_neg, zpow_natCast, one_div, inv_pow]
        gcongr
        · norm_num
        · omega
      _ < ε := hn

/-- `4 ∈ ℤ₃ˣ` (`‖4‖ = 1`, as `3 ∤ 4`). -/
theorem isUnit_four : IsUnit (4 : ℤ_[3]) := by
  rw [isUnit_iff, show (4 : ℤ_[3]) = ((4 : ℕ) : ℤ_[3]) by norm_num]
  exact norm_natCast_eq_one_iff.mpr (by norm_num)

/-- `4 ∈ ℤ₃ˣ`. -/
def four : ℤ_[3]ˣ := isUnit_four.unit

theorem val_four : (four : ℤ_[3]) = 4 := isUnit_four.unit_spec

/-- `4` has infinite order in `ℤ₃ˣ`: `μ = torsion ℤ₃ˣ` is a proper subgroup. -/
theorem four_not_mem_torsion : four ∉ CommGroup.torsion ℤ_[3]ˣ := by
  rw [CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
  rintro ⟨n, hn, h⟩
  have h' : ((4 ^ n : ℕ) : ℤ_[3]) = ((1 : ℕ) : ℤ_[3]) := by
    have := congrArg Units.val h
    rw [Units.val_pow_eq_pow_val, val_four, Units.val_one] at this
    push_cast
    exact this
  have h'' := Nat.cast_injective h'
  rw [Nat.pow_eq_one] at h''
  omega

theorem torsion_ne_top : CommGroup.torsion ℤ_[3]ˣ ≠ ⊤ := fun h =>
  four_not_mem_torsion (h ▸ Subgroup.mem_top four)

/-- `ℤ₃`-modules. -/
abbrev V : Type 1 := ModuleCat.{0} ℤ_[3]

/-- Cochain complexes of `ℤ₃`-modules (Mathlib's monoidal structure and shift). -/
abbrev Ch : Type 1 := CochainComplex V ℤ

/-- `- ⊗ Z` preserves colimits of `ℤ₃`-modules: through the symmetry it is `Z ⊗ -`, a left
adjoint. (Supplies `GradedObject.HasGoodTensor₁₂Tensor` for the tensor product of complexes.) -/
instance preservesColimits_tensor_flip (Z : V) :
    PreservesColimitsOfSize.{0, 0} ((curriedTensor V).flip.obj Z) :=
  preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight Z)

/-- Graded `ℤ₃`-modules have tensor products. -/
instance hasTensor_gradedObject (X₁ X₂ : GradedObject ℤ V) :
    GradedObject.HasTensor X₁ X₂ := fun _ => inferInstance

/-- `K(ℤ₃)`, cochain complexes of `ℤ₃`-modules up to homotopy. -/
abbrev KR : Type 1 := HomotopyCategory V (ComplexShape.up ℤ)

/-- The quotient functor `Ch(ℤ₃) → K(ℤ₃)`. -/
abbrev Q : Ch ⥤ KR := HomotopyCategory.quotient _ _

/-- Homotopy equivalences of complexes of `ℤ₃`-modules. -/
abbrev hEq : MorphismProperty Ch := HomologicalComplex.homotopyEquivalences _ _

/-- Left whiskering by a complex preserves homotopies. -/
def whiskerLeftHomotopy (K : Ch) {L L' : Ch} {f g : L ⟶ L'} (h : Homotopy f g) :
    Homotopy (K ◁ f) (K ◁ g) :=
  HomologicalComplex.mapBifunctorMapHomotopy₂ (𝟙 K) h _ _

/-- Right whiskering by a complex preserves homotopies. -/
def whiskerRightHomotopy {L L' : Ch} {f g : L ⟶ L'} (h : Homotopy f g) (K : Ch) :
    Homotopy (f ▷ K) (g ▷ K) :=
  HomologicalComplex.mapBifunctorMapHomotopy₁ h (𝟙 K) _ _

/-- Homotopy equivalences are stable under tensoring with a complex. -/
instance isMonoidal_hEq : hEq.IsMonoidal where
  whiskerLeft K _ _ g := by
    rintro ⟨e, rfl⟩
    exact ⟨{ hom := K ◁ e.hom
             inv := K ◁ e.inv
             homotopyHomInvId := (Homotopy.ofEq (whiskerLeft_comp _ _ _).symm).trans
               ((whiskerLeftHomotopy K e.homotopyHomInvId).trans
                 (Homotopy.ofEq (whiskerLeft_id _ _)))
             homotopyInvHomId := (Homotopy.ofEq (whiskerLeft_comp _ _ _).symm).trans
               ((whiskerLeftHomotopy K e.homotopyInvHomId).trans
                 (Homotopy.ofEq (whiskerLeft_id _ _))) }, rfl⟩
  whiskerRight _ := by
    rintro ⟨e, rfl⟩ K
    exact ⟨{ hom := e.hom ▷ K
             inv := e.inv ▷ K
             homotopyHomInvId := (Homotopy.ofEq (comp_whiskerRight _ _ _).symm).trans
               ((whiskerRightHomotopy e.homotopyHomInvId K).trans
                 (Homotopy.ofEq (id_whiskerRight _ _)))
             homotopyInvHomId := (Homotopy.ofEq (comp_whiskerRight _ _ _).symm).trans
               ((whiskerRightHomotopy e.homotopyInvHomId K).trans
                 (Homotopy.ofEq (id_whiskerRight _ _))) }, rfl⟩

/-- `Ch(ℤ₃) → K(ℤ₃)` inverts exactly the homotopy equivalences. -/
instance isLocalization_Q : Q.IsLocalization hEq :=
  (ComplexShape.up ℤ).quotient_isLocalization (fun j => ⟨j - 1, by simp⟩) V

/-- The tensor product of complexes over `ℤ₃` descended to `K(ℤ₃)`, unit `ℤ₃[0]`. -/
instance monoidalKR : MonoidalCategory KR :=
  inferInstanceAs (MonoidalCategory (LocalizedMonoidal Q hEq (Iso.refl (Q.obj (𝟙_ Ch)))))

/-- The comparison `Q X ⊗ Q Y ≅ Q (X ⊗ Y)`. -/
abbrev μQ (X Y : Ch) : Q.obj X ⊗ Q.obj Y ≅ Q.obj (X ⊗ Y) :=
  Localization.Monoidal.μ Q hEq (Iso.refl (Q.obj (𝟙_ Ch))) X Y

/-- The summand inclusion `K^i ⊗ L^j → (K ⊗ L)^n`. -/
abbrev ι2 (K L : Ch) (i j n : ℤ) (h : i + j = n) : K.X i ⊗ L.X j ⟶ (K ⊗ L).X n :=
  HomologicalComplex.ιMapBifunctor K L (curriedTensor V) (ComplexShape.up ℤ) i j n h

@[reassoc]
theorem ι_whiskerRight {K K' : Ch} (f : K ⟶ K') (L : Ch) (i j n : ℤ) (h : i + j = n) :
    ι2 K L i j n h ≫ (f ▷ L).f n = (f.f i ▷ L.X j) ≫ ι2 K' L i j n h := by
  change ι2 K L i j n h ≫ (HomologicalComplex.mapBifunctorMap f (𝟙 L) _ _).f n = _
  rw [HomologicalComplex.ι_mapBifunctorMap]
  simp

@[reassoc]
theorem ι_whiskerLeft (K : Ch) {L L' : Ch} (g : L ⟶ L') (i j n : ℤ) (h : i + j = n) :
    ι2 K L i j n h ≫ (K ◁ g).f n = (K.X i ◁ g.f j) ≫ ι2 K L' i j n h := by
  change ι2 K L i j n h ≫ (HomologicalComplex.mapBifunctorMap (𝟙 K) g _ _).f n = _
  rw [HomologicalComplex.ι_mapBifunctorMap]
  simp

/-- Cochain complexes of `ℤ₃`-modules are monoidal preadditive. -/
instance monoidalPreadditiveCh : MonoidalPreadditive Ch where
  whiskerLeft_zero := by
    intros
    refine HomologicalComplex.hom_ext _ _ (fun n => ?_)
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro i j h
    simp [ι_whiskerLeft]
  zero_whiskerRight := by
    intros
    refine HomologicalComplex.hom_ext _ _ (fun n => ?_)
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro i j h
    simp [ι_whiskerRight]
  whiskerLeft_add := by
    intros
    refine HomologicalComplex.hom_ext _ _ (fun n => ?_)
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro i j h
    simp [ι_whiskerLeft]
  add_whiskerRight := by
    intros
    refine HomologicalComplex.hom_ext _ _ (fun n => ?_)
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro i j h
    simp [ι_whiskerRight]

theorem wr_Q {X₁ X₂ : Ch} (f : X₁ ⟶ X₂) (Y : Ch) :
    Q.map f ▷ Q.obj Y = (μQ X₁ Y).hom ≫ Q.map (f ▷ Y) ≫ (μQ X₂ Y).inv := by
  rw [← Category.assoc, Iso.eq_comp_inv]
  exact Localization.Monoidal.μ_natural_left Q hEq (Iso.refl (Q.obj (𝟙_ Ch))) f Y

theorem wl_Q (X : Ch) {Y₁ Y₂ : Ch} (g : Y₁ ⟶ Y₂) :
    Q.obj X ◁ Q.map g = (μQ X Y₁).hom ≫ Q.map (X ◁ g) ≫ (μQ X Y₂).inv := by
  rw [← Category.assoc, Iso.eq_comp_inv]
  exact Localization.Monoidal.μ_natural_right Q hEq (Iso.refl (Q.obj (𝟙_ Ch))) X g

/-- `K(ℤ₃)` is monoidal preadditive: the tensor product is additive in each variable. -/
instance monoidalPreadditiveKR : MonoidalPreadditive KR where
  whiskerLeft_zero {X Y Z} := by
    obtain ⟨X⟩ := X
    obtain ⟨Y⟩ := Y
    obtain ⟨Z⟩ := Z
    change Q.obj X ◁ (0 : Q.obj Y ⟶ Q.obj Z) = 0
    rw [← Q.map_zero, wl_Q, MonoidalPreadditive.whiskerLeft_zero, Q.map_zero, zero_comp,
      comp_zero]
  zero_whiskerRight {X Y Z} := by
    obtain ⟨X⟩ := X
    obtain ⟨Y⟩ := Y
    obtain ⟨Z⟩ := Z
    change (0 : Q.obj Y ⟶ Q.obj Z) ▷ Q.obj X = 0
    rw [← Q.map_zero, wr_Q, MonoidalPreadditive.zero_whiskerRight, Q.map_zero, zero_comp,
      comp_zero]
  whiskerLeft_add {X Y Z} f g := by
    obtain ⟨X⟩ := X
    obtain ⟨Y⟩ := Y
    obtain ⟨Z⟩ := Z
    obtain ⟨f, rfl⟩ := Q.map_surjective (show Q.obj Y ⟶ Q.obj Z from f)
    obtain ⟨g, rfl⟩ := Q.map_surjective (show Q.obj Y ⟶ Q.obj Z from g)
    change Q.obj X ◁ (Q.map f + Q.map g) = Q.obj X ◁ Q.map f + Q.obj X ◁ Q.map g
    rw [← Q.map_add, wl_Q, wl_Q, wl_Q, MonoidalPreadditive.whiskerLeft_add, Q.map_add,
      Preadditive.add_comp, Preadditive.comp_add]
  add_whiskerRight {X Y Z} f g := by
    obtain ⟨X⟩ := X
    obtain ⟨Y⟩ := Y
    obtain ⟨Z⟩ := Z
    obtain ⟨f, rfl⟩ := Q.map_surjective (show Q.obj Y ⟶ Q.obj Z from f)
    obtain ⟨g, rfl⟩ := Q.map_surjective (show Q.obj Y ⟶ Q.obj Z from g)
    change (Q.map f + Q.map g) ▷ Q.obj X = Q.map f ▷ Q.obj X + Q.map g ▷ Q.obj X
    rw [← Q.map_add, wr_Q, wr_Q, wr_Q, MonoidalPreadditive.add_whiskerRight, Q.map_add,
      Preadditive.add_comp, Preadditive.comp_add]

/-- `M ↦ M[0]`: a `ℤ₃`-module as a complex concentrated in degree `0`, in `K(ℤ₃)`. -/
def heart : V ⥤ KR :=
  HomologicalComplex.single V (ComplexShape.up ℤ) 0 ⋙ Q

/-- `H⁰ : K(ℤ₃) ⥤ Mod(ℤ₃)`, degree-`0` cohomology. -/
abbrev homology0 : KR ⥤ V :=
  HomotopyCategory.homologyFunctor V (ComplexShape.up ℤ) 0

/-- `H⁰(M[0]) ≅ M`, naturally in `M`. -/
def heartHomologyIso : heart ⋙ homology0 ≅ 𝟭 _ :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (HomotopyCategory.homologyFunctorFactors _ _ 0) ≪≫
      HomologicalComplex.homologyFunctorSingleIso _ _ _

/-- The sphere `S⁰ = ℤ₃[0]` of `K(ℤ₃)` is not zero: its `H⁰` is `ℤ₃`. -/
theorem not_isZero_unit : ¬ IsZero (𝟙_ KR) := by
  intro h
  have h₁ : IsZero (homology0.obj (heart.obj (𝟙_ V))) := homology0.map_isZero h
  have h₂ : IsZero (𝟙_ V) := h₁.of_iso (heartHomologyIso.app (𝟙_ V)).symm
  rw [ModuleCat.isZero_iff_subsingleton] at h₂
  exact zero_ne_one (Subsingleton.elim (0 : ℤ_[3]) 1)

/-- The mapping-cone triangle of `ψ^g - 1 = 0 : ℤ₃[0] → ℤ₃[0]`. -/
def coneTriangle : Triangle KR := CochainComplex.mappingCone.triangleh (0 : 𝟙_ Ch ⟶ 𝟙_ Ch)

/-- `K^{hμ} = ℤ₃[0]`, the unit of `K(ℤ₃)`: `coneTriangle.obj₁`. -/
def Kμ : KR := 𝟙_ KR

/-- `L_{K(1)}S⁰ = fib(ψ^g - 1) = Cone(0)⟦-1⟧`. -/
def L : KR := coneTriangle.obj₃⟦(-1 : ℤ)⟧

/-- `L_{K(1)}S⁰ → K^{hμ}`: the first map of the rotated mapping-cone triangle. -/
def ι : L ⟶ Kμ := coneTriangle.invRotate.mor₁

/-- The connecting map `K^{hμ} → ΣL_{K(1)}S⁰`. -/
def δ₀ : Kμ ⟶ L⟦(1 : ℤ)⟧ := coneTriangle.invRotate.mor₃

/-- `op H ↦ 0` if `H = ⊤`, else `1`. -/
def subgroupIndex : (Subgroup ℤ_[3]ˣ)ᵒᵖ ⥤ Fin 2 where
  obj H := by classical exact if H.unop = ⊤ then 0 else 1
  map {H H'} f := homOfLE (by
    have h : H'.unop ≤ H.unop := leOfHom f.unop
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact Fin.zero_le _
    · exact absurd (top_le_iff.mp (h2 ▸ h)) h1
    · exact le_rfl)

theorem subgroupIndex_top : subgroupIndex.obj (op ⊤) = 0 := by
  simp [subgroupIndex]

theorem subgroupIndex_torsion : subgroupIndex.obj (op (CommGroup.torsion ℤ_[3]ˣ)) = 1 := by
  simp [subgroupIndex, torsion_ne_top]

/-- `F ↦ K^{hF}`: `L_{K(1)}S⁰` at `⊤`, `K^{hμ}` at every proper subgroup, `ι` between them. -/
def hfp : (Subgroup ℤ_[3]ˣ)ᵒᵖ ⥤ KR := subgroupIndex ⋙ ComposableArrows.mk₁ ι

theorem hfp_top : hfp.obj (op ⊤) = L := by
  simp only [hfp, Functor.comp_obj, subgroupIndex_top]
  rfl

theorem hfp_torsion : hfp.obj (op (CommGroup.torsion ℤ_[3]ˣ)) = Kμ := by
  simp only [hfp, Functor.comp_obj, subgroupIndex_torsion]
  rfl

/-- A functor out of `Fin 2` on a morphism `0 ⟶ 1`, up to `eqToHom`. -/
theorem fin_two_map_eq {D : Type*} [Category* D] (G : Fin 2 ⥤ D) {a b : Fin 2} (ha : a = 0)
    (hb : b = 1) (φ : a ⟶ b) :
    G.map φ = eqToHom (congrArg G.obj ha) ≫ G.map (homOfLE (Fin.zero_le (1 : Fin 2))) ≫
      eqToHom (congrArg G.obj hb).symm := by
  subst ha hb
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact congrArg G.map (Subsingleton.elim _ _)

theorem hfp_map :
    hfp.map (homOfLE (le_top : CommGroup.torsion ℤ_[3]ˣ ≤ ⊤)).op =
      eqToHom hfp_top ≫ ι ≫ eqToHom hfp_torsion.symm := by
  change (ComposableArrows.mk₁ ι).map
    (subgroupIndex.map (homOfLE (le_top : CommGroup.torsion ℤ_[3]ˣ ≤ ⊤)).op) = _
  rw [fin_two_map_eq _ subgroupIndex_top subgroupIndex_torsion]
  rfl

/-- The connecting map `δ : K^{hμ} → ΣL_{K(1)}S⁰` on `hfp`. -/
def δ : hfp.obj (op (CommGroup.torsion ℤ_[3]ˣ)) ⟶ (hfp.obj (op ⊤))⟦(1 : ℤ)⟧ :=
  eqToHom hfp_torsion ≫ δ₀ ≫ (eqToHom hfp_top.symm)⟦(1 : ℤ)⟧'

theorem id_sub_id_comp {X Y : KR} (f : X ⟶ Y) : (𝟙 X - 𝟙 X) ≫ f = 0 := by
  rw [sub_self, zero_comp]

/-- (4.4) `L_{K(1)}S⁰ → K^{hμ} --ψ^g - 1--> K^{hμ} --δ--> ΣL_{K(1)}S⁰` is distinguished, with
every `ψ^u` the identity. -/
theorem distinguished :
    Triangle.mk (hfp.map (homOfLE (le_top : CommGroup.torsion ℤ_[3]ˣ ≤ ⊤)).op)
      (𝟙 _ - 𝟙 _) δ ∈ distTriang KR := by
  refine isomorphic_distinguished _ (inv_rot_of_distTriang _
    (HomotopyCategory.mappingCone_triangleh_distinguished (0 : 𝟙_ Ch ⟶ 𝟙_ Ch))) _
    (Triangle.isoMk _ _ (eqToIso hfp_top) (eqToIso hfp_torsion) (eqToIso hfp_torsion) ?_ ?_ ?_)
  · change hfp.map (homOfLE (le_top : CommGroup.torsion ℤ_[3]ˣ ≤ ⊤)).op ≫ eqToHom hfp_torsion =
      eqToHom hfp_top ≫ ι
    rw [hfp_map, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  · exact (id_sub_id_comp _).trans ((comp_zero (f := (eqToIso hfp_torsion).hom)).symm.trans
      (congrArg _ (Q.map_zero (𝟙_ Ch) (𝟙_ Ch)).symm))
  · change δ ≫ (eqToHom hfp_top)⟦(1 : ℤ)⟧' = eqToHom hfp_torsion ≫ δ₀
    rw [δ, Category.assoc, Category.assoc, ← Functor.map_comp, eqToHom_trans, eqToHom_refl,
      CategoryTheory.Functor.map_id, Category.comp_id]

/-- The ring structure of `K^{hμ} = ℤ₃[0]`: the unit monoid of `K(ℤ₃)`, unit `η = id`. -/
abbrev monKμ : MonObj (hfp.obj (op (CommGroup.torsion ℤ_[3]ˣ))) :=
  cast (congrArg MonObj hfp_torsion.symm) (inferInstanceAs (MonObj (𝟙_ KR)))

/-- The fibre sequence (4.4) of Barthel–Beaudry, Remark 4.16, at `p = 3`, `g = 4`, in `K(ℤ₃)`
(degree-`0` form): `L_{K(1)}S⁰ = fib(ψ^g - 1)` for the ring `K^{hμ} = ℤ₃[0]` with `ℤ₃ˣ` acting
trivially (as on `π₀K^{hμ} = ℤ₃`), so `π₀L = π₋₁L = ℤ₃`; `δ` the connecting map of the mapping
cone.
Catalogue: ht-con-zeta-class-chromatic-splitting-element. -/
def model_prepWitness : HeightOneFiberSequence hfp four where
  isTopologicalGenerator := isTopologicalGenerator_four four val_four
  monObj := monKμ
  adams _ := 𝟙 _
  adams_mul _ _ := (Category.id_comp _).symm
  adams_eq_id _ _ := rfl
  map_comp_adams _ := Category.comp_id _
  one_comp_adams _ := Category.comp_id _
  δ := δ
  distinguished := distinguished

/-- Non-degeneracy of `model_prepWitness`: its `ζ₁ ∈ π₋₁L_{K(1)}S⁰` is not zero, since
`K^{hμ} = ℤ₃[0]` is not zero.
Catalogue: ht-con-zeta-class-chromatic-splitting-element. -/
theorem model_prepWitness_zeta_ne_zero : model_prepWitness.zeta ≠ 0 := by
  rw [Ne, zeta_eq_zero_iff model_prepWitness (fun x => Category.comp_id x), hfp_torsion]
  exact not_isZero_unit

end ChromaticSplittingSanity.PrepModel
