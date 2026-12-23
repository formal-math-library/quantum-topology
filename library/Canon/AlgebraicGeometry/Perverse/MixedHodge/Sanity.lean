import Canon.AlgebraicGeometry.Perverse.MixedHodge
import Canon.RingTheory.KTheory.Bloch
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Subobject
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.ObjectProperty.Extensions

universe w

open CategoryTheory Limits Opposite
open scoped TensorProduct

noncomputable section

/-- Complex conjugation on `ℂ ⊗[ℚ] ℚ`, as in the module. -/
local notation "σ" =>
  TensorProduct.map (AlgHom.toLinearMap (RingHom.toRatAlgHom (starRingEnd ℂ)))
    (LinearMap.id : ℚ →ₗ[ℚ] ℚ)

namespace MixedHodgeStructure

instance : Nontrivial (ℂ ⊗[ℚ] ℚ) :=
  (TensorProduct.rid ℚ ℂ).symm.injective.nontrivial

private theorem conj_conj (x : ℂ ⊗[ℚ] ℚ) : σ (σ x) = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a v => simp [RingHom.toRatAlgHom_apply]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

private theorem span_conj_top : Submodule.span ℂ (Set.range σ) = ⊤ :=
  eq_top_iff.2 fun x _ => Submodule.subset_span ⟨σ x, conj_conj x⟩

/-- The Tate structure `ℚ(0)` (`W` jumps at `0`, `F` jumps at `0`) is a mixed Hodge structure.
Catalogue: rt-def-mixed-hodge-structure. -/
theorem exists_tate : ∃ h : MixedHodgeStructure ℚ,
    h.weight = (fun k => if 0 ≤ k then ⊤ else ⊥) ∧ h.hodge = (fun p => if p ≤ 0 then ⊤ else ⊥) :=
  ⟨{  weight := fun k => if 0 ≤ k then ⊤ else ⊥
      weight_mono := fun a b h => by
        dsimp only
        split_ifs <;> first | exact le_rfl | exact le_top | exact bot_le | (exfalso; omega)
      weight_finite := ⟨-1, 0, by simp, by simp⟩
      hodge := fun p => if p ≤ 0 then ⊤ else ⊥
      hodge_anti := fun a b h => by
        dsimp only
        split_ifs <;> first | exact le_rfl | exact le_top | exact bot_le | (exfalso; omega)
      hodge_finite := ⟨0, 1, by simp, by simp⟩
      opposed_sup := fun k p => by
        split_ifs <;> first | (exfalso; omega) |
          simp [Submodule.baseChange_top, Submodule.baseChange_bot, span_conj_top]
      opposed_inf := fun k p => by
        split_ifs <;> first | (exfalso; omega) |
          simp [Submodule.baseChange_top, Submodule.baseChange_bot, span_conj_top] },
    rfl, rfl⟩

/-- `ℚ` with weight `0` and Hodge filtration of type `(1,1)` (`F^1 = V_ℂ`, `F^2 = 0`) is not a
mixed Hodge structure: the Hodge type must have `p + q` equal to the weight.
Catalogue: rt-def-mixed-hodge-structure. -/
theorem not_weight_zero_hodge_one : ¬ ∃ h : MixedHodgeStructure ℚ,
    h.weight = (fun k => if 0 ≤ k then ⊤ else ⊥) ∧ h.hodge = (fun p => if p ≤ 1 then ⊤ else ⊥) := by
  rintro ⟨h, hW, hF⟩
  have := h.opposed_inf 0 1
  rw [hW, hF] at this
  simp [Submodule.baseChange_top, Submodule.baseChange_bot, span_conj_top] at this

/-- The Tate structure `ℚ(n)`: `V = ℚ`, pure of weight `-2n` and Hodge type `(-n,-n)` (`W` jumps
at `-2n`, `F` jumps at `-n`).
Catalogue: rt-def-mixed-hodge-structure. -/
def tate (n : ℤ) : MixedHodgeStructure ℚ where
  weight k := if -2 * n ≤ k then ⊤ else ⊥
  weight_mono a b h := by
    dsimp only
    split_ifs <;> first | exact le_rfl | exact le_top | exact bot_le | (exfalso; omega)
  weight_finite := ⟨-2 * n - 1, -2 * n, by simp, by simp⟩
  hodge p := if p ≤ -n then ⊤ else ⊥
  hodge_anti a b h := by
    dsimp only
    split_ifs <;> first | exact le_rfl | exact le_top | exact bot_le | (exfalso; omega)
  hodge_finite := ⟨-n, -n + 1, by simp, by simp⟩
  opposed_sup k p := by
    split_ifs <;> first | (exfalso; omega) |
      simp [Submodule.baseChange_top, Submodule.baseChange_bot, span_conj_top]
  opposed_inf k p := by
    split_ifs <;> first | (exfalso; omega) |
      simp [Submodule.baseChange_top, Submodule.baseChange_bot, span_conj_top]

/-- The mixed Hodge structure of `H¹(𝔾_m(ℂ), ℚ) = H¹(ℂˣ, ℚ) ≅ ℚ(-1)`: the line `ℚ`, in cohomological
degree `1` but of weight `2` (`W_1 = 0`, `W_2 = V`) and Hodge type `(1,1)` (`F^1 = V_ℂ`,
`F^2 = 0`) — the basic example of a non-compact variety whose weights exceed the degree.
Catalogue: rt-def-mixed-hodge-structure. -/
def hOneMultiplicativeGroup : MixedHodgeStructure ℚ := tate (-1)

theorem hOneMultiplicativeGroup_weight (k : ℤ) :
    hOneMultiplicativeGroup.weight k = if 2 ≤ k then ⊤ else ⊥ := by
  simp [hOneMultiplicativeGroup, tate]

theorem hOneMultiplicativeGroup_hodge (p : ℤ) :
    hOneMultiplicativeGroup.hodge p = if p ≤ 1 then ⊤ else ⊥ := by
  simp [hOneMultiplicativeGroup, tate]

/-- Test (de Cataldo–Migliorini §1.3): `H¹(ℂˣ, ℚ) ≅ ℚ(-1)` has `W_0 = W_1 = 0` and `W_2 = V`
(pure of weight `2` in degree `1`) and Hodge type `(1,1)` (`F^1 = V_ℂ`, `F^2 = 0`).
Catalogue: rt-def-mixed-hodge-structure. -/
theorem hOneMultiplicativeGroup_test :
    hOneMultiplicativeGroup.weight 0 = ⊥ ∧ hOneMultiplicativeGroup.weight 1 = ⊥ ∧
      hOneMultiplicativeGroup.weight 2 = ⊤ ∧ hOneMultiplicativeGroup.hodge 1 = ⊤ ∧
        hOneMultiplicativeGroup.hodge 2 = ⊥ := by
  simp only [hOneMultiplicativeGroup_weight, hOneMultiplicativeGroup_hodge]
  exact ⟨if_neg (by omega), if_neg (by omega), if_pos (by omega), if_pos (by omega),
    if_neg (by omega)⟩

end MixedHodgeStructure

namespace Module.End

/-- For `N = 0` the monodromy weight filtration is concentrated in weight `0`.
Catalogue: rt-def-monodromy-weight-filtration. -/
theorem isMonodromyWeightFiltration_zero {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] :
    (0 : Module.End R M).IsMonodromyWeightFiltration (fun l => if 0 ≤ l then ⊤ else ⊥) := by
  refine ⟨fun a b h => ?_, ⟨0, by simp, by simp⟩, fun l => by simp [Submodule.map_zero], ?_⟩
  · dsimp only
    split_ifs <;> first | exact le_rfl | exact le_top | exact bot_le | (exfalso; omega)
  · rintro (_ | l)
    · simp [Module.End.one_eq_id]
    · simp only [pow_succ, mul_zero, Submodule.map_zero, Submodule.comap_zero]
      split_ifs <;> first | omega | simp_all

/-- For `N = 0` on `ℚ`, the filtration concentrated in weight `1` is not the monodromy weight
filtration (`Gr_1 = ℚ` would have to be isomorphic to `Gr_(-1) = 0`).
Catalogue: rt-def-monodromy-weight-filtration. -/
theorem not_isMonodromyWeightFiltration_zero_one :
    ¬ (0 : Module.End ℚ ℚ).IsMonodromyWeightFiltration (fun l => if 1 ≤ l then ⊤ else ⊥) := by
  rintro ⟨-, -, -, h⟩
  have := (h 1).2
  simp at this

end Module.End

universe u v

namespace ModuleCat

variable {R : Type u} [Ring R] {M N : ModuleCat.{v} R}

/-- Under `Subobject M ≃o Submodule R M`, the image `∃_f` of subobjects is `Submodule.map f`. -/
theorem subobjectModule_exists_obj (f : M ⟶ N) (x : Subobject M) :
    subobjectModule N ((Subobject.exists f).obj x) = (subobjectModule M x).map f.hom := by
  let F := Subobject.imageFactorisation f x
  have hm : F.F.m = ((Subobject.exists f).obj x).arrow := Subobject.imageFactorisation_F_m f x
  have key : (subobjectModule M x).map f.hom = LinearMap.range (x.arrow ≫ f).hom := by
    rw [hom_comp, LinearMap.range_comp]
    rfl
  rw [key]
  change LinearMap.range _ = _
  apply le_antisymm
  · let K := LinearMap.range (x.arrow ≫ f).hom
    have : Mono (ofHom K.subtype) := (mono_iff_injective _).2 K.injective_subtype
    let G : MonoFactorisation (x.arrow ≫ f) :=
      { I := ModuleCat.of R K, m := ofHom K.subtype
        e := ofHom (x.arrow ≫ f).hom.rangeRestrict, fac := rfl }
    rw [← hm, ← F.isImage.lift_fac G]
    rintro _ ⟨z, rfl⟩
    exact ((F.isImage.lift G).hom z).2
  · rw [← F.F.fac, hom_comp, LinearMap.range_comp, hm]
    exact LinearMap.map_le_range

/-- Under `Subobject M ≃o Submodule R M`, the pullback `f^*` of subobjects is
`Submodule.comap f` (both are right adjoint to the image). -/
theorem subobjectModule_pullback_obj (f : M ⟶ N) (y : Subobject N) :
    subobjectModule M ((Subobject.pullback f).obj y) = (subobjectModule N y).comap f.hom := by
  refine eq_of_forall_le_iff fun T => ?_
  obtain ⟨x, rfl⟩ := (subobjectModule M).surjective T
  rw [OrderIso.le_iff_le, ← Submodule.map_le_iff_le_comap, ← subobjectModule_exists_obj,
    OrderIso.le_iff_le]
  exact ⟨fun h => leOfHom (((Subobject.existsPullbackAdj f).homEquiv x y).symm (homOfLE h)),
    fun h => leOfHom ((Subobject.existsPullbackAdj f).homEquiv x y (homOfLE h))⟩

end ModuleCat

namespace Module.End

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]

/-- The abelian monodromy weight filtration of `ModuleCat.ofHom N`, for a filtration of
`ModuleCat.of R M` by subobjects, is the submodule one of `N` under `Subobject ≃o Submodule`. -/
theorem isMonodromyWeightFiltration_iff_subobject (N : Module.End R M)
    (G : ℤ → Subobject (ModuleCat.of R M)) :
    CategoryTheory.IsMonodromyWeightFiltration (ModuleCat.ofHom N) G ↔
      N.IsMonodromyWeightFiltration fun l => ModuleCat.subobjectModule _ (G l) := by
  set φ := ModuleCat.subobjectModule (ModuleCat.of R M)
  have hpow : ∀ l : ℕ,
      ((show CategoryTheory.End (ModuleCat.of R M) from ModuleCat.ofHom N) ^ l).hom = N ^ l :=
    fun l => map_pow (ModuleCat.endRingEquiv _) _ l
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
  · exact ⟨fun h a b hab => φ.monotone (h hab), fun h a b hab => φ.le_iff_le.1 (h hab)⟩
  · refine exists_congr fun n => and_congr ?_ ?_
    · rw [← φ.injective.eq_iff, φ.map_bot]
    · rw [← φ.injective.eq_iff, φ.map_top]
  · refine forall_congr' fun l => ?_
    rw [← φ.le_iff_le, ModuleCat.subobjectModule_exists_obj, ModuleCat.hom_ofHom]
  · refine forall_congr' fun l => and_congr ?_ ?_
    · rw [← φ.injective.eq_iff, φ.map_sup, ModuleCat.subobjectModule_exists_obj, hpow]
    · rw [← φ.injective.eq_iff, φ.map_inf, ModuleCat.subobjectModule_pullback_obj, hpow]

/-- The module version is the specialisation of the abelian one to `ModuleCat.of R M`: `F` is
the monodromy weight filtration of `N` iff the corresponding subobjects are that of
`ModuleCat.ofHom N`.
Catalogue: rt-def-monodromy-weight-filtration. -/
theorem isMonodromyWeightFiltration_iff (N : Module.End R M) (F : ℤ → Submodule R M) :
    N.IsMonodromyWeightFiltration F ↔ CategoryTheory.IsMonodromyWeightFiltration
      (ModuleCat.ofHom N) fun l => (ModuleCat.subobjectModule (ModuleCat.of R M)).symm (F l) := by
  rw [isMonodromyWeightFiltration_iff_subobject]
  simp only [OrderIso.apply_symm_apply]

end Module.End

namespace CategoryTheory

/-- `subobjectModule` sends the step subobject `if c then ⊤ else ⊥` to the step submodule. -/
theorem subobjectModule_ite {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]
    (c : Prop) [Decidable c] :
    ModuleCat.subobjectModule (ModuleCat.of R M) (if c then ⊤ else ⊥) = if c then ⊤ else ⊥ := by
  split_ifs <;> simp only [OrderIso.map_top, OrderIso.map_bot]

/-- In `ModuleCat R`, for `N = 0` the monodromy weight filtration by subobjects is concentrated
in weight `0`.
Catalogue: rt-def-monodromy-weight-filtration. -/
theorem isMonodromyWeightFiltration_zero_moduleCat {R : Type u} {M : Type v} [Ring R]
    [AddCommGroup M] [Module R M] :
    IsMonodromyWeightFiltration (0 : ModuleCat.of R M ⟶ ModuleCat.of R M)
      (fun l => if 0 ≤ l then ⊤ else ⊥) := by
  have h : (fun l : ℤ => ModuleCat.subobjectModule (ModuleCat.of R M)
      (if 0 ≤ l then ⊤ else ⊥)) = fun l => if 0 ≤ l then ⊤ else ⊥ :=
    funext fun l => subobjectModule_ite _
  rw [show (0 : ModuleCat.of R M ⟶ ModuleCat.of R M) = ModuleCat.ofHom 0 from rfl,
    Module.End.isMonodromyWeightFiltration_iff_subobject, h]
  exact Module.End.isMonodromyWeightFiltration_zero (R := R) (M := M)

/-- In `ModuleCat ℚ`, for `N = 0` on `ℚ` the filtration by subobjects concentrated in weight `1`
is not the monodromy weight filtration.
Catalogue: rt-def-monodromy-weight-filtration. -/
theorem not_isMonodromyWeightFiltration_zero_one_moduleCat :
    ¬ IsMonodromyWeightFiltration (0 : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ)
      (fun l => if 1 ≤ l then ⊤ else ⊥) := by
  have h : (fun l : ℤ => ModuleCat.subobjectModule (ModuleCat.of ℚ ℚ)
      (if 1 ≤ l then ⊤ else ⊥)) = fun l => if 1 ≤ l then ⊤ else ⊥ :=
    funext fun l => subobjectModule_ite _
  rw [show (0 : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ) = ModuleCat.ofHom 0 from rfl,
    Module.End.isMonodromyWeightFiltration_iff_subobject, h]
  exact Module.End.not_isMonodromyWeightFiltration_zero_one

end CategoryTheory

namespace KaehlerDifferential

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]

/-- `u · d log u = du`.
Catalogue: rt-not-logarithmic-derivative. -/
theorem val_smul_dlogUnits (u : Sˣ) :
    (u : S) • dlogUnits R S (Additive.ofMul u) = D R S u := by
  simp [dlogUnits, smul_smul]

/-- `d log` vanishes on the units of the base ring.
Catalogue: rt-not-logarithmic-derivative. -/
theorem dlogUnits_algebraMap (r : Rˣ) :
    dlogUnits R S (Additive.ofMul (Units.map (algebraMap R S).toMonoidHom r)) = 0 := by
  simp [dlogUnits]

/-- On fields, `dlogUnits` is the field `d log : K* → Ω[K⁄k]` of `Canon.RingTheory.KTheory.Bloch`.
Catalogue: rt-not-logarithmic-derivative. -/
theorem dlogUnits_eq_dlog (k K : Type*) [Field k] [Field K] [Algebra k K] :
    dlogUnits k K = dlog k K :=
  AddMonoidHom.ext fun u => by
    simp only [dlogUnits, dlog, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.mk'_apply,
      Units.val_inv_eq_inv_val]

end KaehlerDifferential

namespace CategoryTheory.IsMixedOfWeightsIn

variable {A : Type*} [Category A] [Abelian A] (P : ℤ → ObjectProperty A)

/-- Mixed objects with weights in `S` are closed under extensions.
Catalogue: rt-def-category-mixed-complexes. -/
theorem isClosedUnderExtensions (S : Set ℤ) :
    ObjectProperty.IsClosedUnderExtensions (IsMixedOfWeightsIn P S) :=
  ⟨fun hT h₁ h₃ => .extension hT h₁ h₃⟩

variable {P}

/-- Weights in `S ⊆ T` are weights in `T`.
Catalogue: rt-def-category-mixed-complexes. -/
theorem mono {S T : Set ℤ} {F : A} (h : IsMixedOfWeightsIn P S F) (hST : S ⊆ T) :
    IsMixedOfWeightsIn P T F := by
  induction h with
  | zero hF => exact .zero hF
  | pure hw hF => exact .pure (hST hw) hF
  | extension hT _ _ ih₁ ih₃ => exact .extension hT ih₁ ih₃
  | ofIso e _ ih => exact .ofIso e ih

/-- A mixed object has pointwise weights `≤ w` for some `w`.
Catalogue: rt-def-category-mixed-complexes. -/
theorem exists_Iic {F : A} (h : IsMixedOfWeightsIn P Set.univ F) :
    ∃ w, IsMixedOfWeightsIn P (Set.Iic w) F := by
  induction h with
  | zero hF => exact ⟨0, .zero hF⟩
  | @pure F w _ hF => exact ⟨w, .pure (Set.mem_Iic.2 le_rfl) hF⟩
  | extension hT _ _ ih₁ ih₃ =>
    obtain ⟨a, ha⟩ := ih₁
    obtain ⟨b, hb⟩ := ih₃
    exact ⟨max a b, .extension hT (ha.mono fun x hx => Set.mem_Iic.2 (le_max_of_le_left hx))
      (hb.mono fun x hx => Set.mem_Iic.2 (le_max_of_le_right hx))⟩
  | ofIso e _ ih =>
    obtain ⟨a, ha⟩ := ih
    exact ⟨a, .ofIso e ha⟩

/-- With no allowed weight only zero objects are mixed: `IsMixedOfWeightsIn P ∅ F → IsZero F`.
Catalogue: rt-def-category-mixed-complexes. -/
theorem isZero_of_empty {F : A} (h : IsMixedOfWeightsIn P ∅ F) : IsZero F := by
  induction h with
  | zero hF => exact hF
  | pure hw _ => exact absurd hw (Set.notMem_empty _)
  | extension hT _ _ ih₁ ih₃ => exact hT.exact.isZero_X₂ (ih₁.eq_of_src _ _) (ih₃.eq_of_tgt _ _)
  | ofIso e _ ih => exact ih.of_iso e.symm

end CategoryTheory.IsMixedOfWeightsIn

namespace DerivedCategory

variable {A : Type*} [Category A] [Abelian A] [HasDerivedCategory.{w} A]
  (P : ℤ → ObjectProperty A)

/-- A zero complex is mixed.
Catalogue: rt-def-category-mixed-complexes. -/
theorem mixed_of_isZero {K : DerivedCategory A} (hK : IsZero K) : mixed P K :=
  ⟨Set.finite_empty.subset fun _ hj => hj (Functor.map_isZero _ hK),
    fun _ => .zero (Functor.map_isZero _ hK)⟩

/-- Every mixed complex lies in `D^{≤w}_m` for some `w`.
Catalogue: rt-def-category-mixed-complexes. -/
theorem exists_weightLE {K : DerivedCategory A} (hK : mixed P K) : ∃ w, weightLE P w K := by
  obtain ⟨hfin, hmix⟩ := hK
  choose v hv using fun j => (hmix j).exists_Iic
  obtain ⟨B, hB⟩ := (hfin.image fun j => v j - j).bddAbove
  refine ⟨B, ⟨hfin, hmix⟩, fun j => ?_⟩
  by_cases hj : IsZero ((homologyFunctor A j).obj K)
  · exact .zero hj
  · have : v j - j ≤ B := hB ⟨j, hj, rfl⟩
    exact (hv j).mono fun x hx => by simp only [Set.mem_Iic] at hx ⊢; omega

/-- `D^{≤w}_m ⊆ D^{≤w'}_m` for `w ≤ w'`.
Catalogue: rt-def-complex-weight-w. -/
theorem weightLE_mono {w w' : ℤ} (h : w ≤ w') {K : DerivedCategory A} (hK : weightLE P w K) :
    weightLE P w' K :=
  ⟨hK.1, fun i => (hK.2 i).mono fun x hx => by simp only [Set.mem_Iic] at hx ⊢; omega⟩

/-- `D^{≤w}_m[1] ⊆ D^{≤w+1}_m` (BBD 5.1.8: `H^i(K[1]) = H^(i+1) K`).
Catalogue: rt-def-complex-weight-w. -/
theorem weightLE_shift {w : ℤ} {K : DerivedCategory A} (hK : weightLE P w K) :
    weightLE P (w + 1) (K⟦(1 : ℤ)⟧) := by
  obtain ⟨⟨hfin, hmix⟩, hwt⟩ := hK
  have e : ∀ j, (homologyFunctor A j).obj (K⟦(1 : ℤ)⟧) ≅ (homologyFunctor A (1 + j)).obj K :=
    fun j => ((homologyFunctor A 0).shiftIso 1 j (1 + j) rfl).app K
  refine ⟨⟨(Set.Finite.preimage (f := fun j : ℤ => 1 + j) (fun a _ b _ h => by simpa using h)
    hfin).subset fun j hj h0 => hj (h0.of_iso (e j)), fun j => .ofIso (e j).symm (hmix _)⟩,
    fun j => .ofIso (e j).symm ((hwt (1 + j)).mono fun x hx => ?_)⟩
  simp only [Set.mem_Iic] at hx ⊢
  omega

/-- `D^{≤w+1}_m ⊆ D^{≤w}_m[1]`: with `weightLE_shift`, `D^{≤w}_m[1] = D^{≤w+1}_m` (BBD 5.1.8).
Catalogue: rt-def-complex-weight-w. -/
theorem weightLE_of_shift {w : ℤ} {K : DerivedCategory A}
    (hK : weightLE P (w + 1) (K⟦(1 : ℤ)⟧)) : weightLE P w K := by
  obtain ⟨⟨hfin, hmix⟩, hwt⟩ := hK
  have e : ∀ i, (homologyFunctor A (i - 1)).obj (K⟦(1 : ℤ)⟧) ≅ (homologyFunctor A i).obj K :=
    fun i => ((homologyFunctor A 0).shiftIso 1 (i - 1) i (by omega)).app K
  refine ⟨⟨(hfin.image fun j => 1 + j).subset fun i hi =>
    ⟨i - 1, fun h0 => hi (h0.of_iso (e i).symm), by dsimp only; omega⟩,
    fun i => .ofIso (e i) (hmix _)⟩, fun i => .ofIso (e i) ((hwt (i - 1)).mono fun x hx => ?_)⟩
  simp only [Set.mem_Iic] at hx ⊢
  omega

/-- `D^{≥w'}_m ⊆ D^{≥w}_m` for `w ≤ w'`.
Catalogue: rt-def-complex-weight-w. -/
theorem weightGE_anti (D : (DerivedCategory A)ᵒᵖ ⥤ DerivedCategory A) {w w' : ℤ} (h : w ≤ w')
    {K : DerivedCategory A} (hK : weightGE P D w' K) : weightGE P D w K :=
  ⟨hK.1, hK.2.1, fun i => (hK.2.2 i).mono fun x hx => by simp only [Set.mem_Iic] at hx ⊢; omega⟩

/-- `D^{≤w}_m` is closed under isomorphisms. -/
theorem weightLE_of_iso {w : ℤ} {K L : DerivedCategory A} (e : K ≅ L) (hK : weightLE P w K) :
    weightLE P w L := by
  obtain ⟨⟨hfin, hmix⟩, hwt⟩ := hK
  have e' : ∀ j, (homologyFunctor A j).obj K ≅ (homologyFunctor A j).obj L :=
    fun j => (homologyFunctor A j).mapIso e
  exact ⟨⟨hfin.subset fun j hj h0 => hj (h0.of_iso (e' j).symm),
    fun j => .ofIso (e' j) (hmix j)⟩,
    fun j => .ofIso (e' j) (hwt j)⟩

/-- `D^{≥w}_m[1] ⊆ D^{≥w+1}_m` (BBD 5.1.8) for a duality with `D(K[1]) ≅ (D K)[-1]`.
Catalogue: rt-def-complex-weight-w. -/
theorem weightGE_shift (D : (DerivedCategory A)ᵒᵖ ⥤ DerivedCategory A)
    (e : ∀ K : DerivedCategory A, D.obj (op (K⟦(1 : ℤ)⟧)) ≅ (D.obj (op K))⟦(-1 : ℤ)⟧) {w : ℤ}
    {K : DerivedCategory A} (hK : weightGE P D w K) : weightGE P D (w + 1) (K⟦(1 : ℤ)⟧) := by
  obtain ⟨hmix, hD⟩ := hK
  obtain ⟨v, hv⟩ := exists_weightLE P hmix
  refine ⟨(weightLE_shift P hv).1, weightLE_of_iso P (e K).symm (weightLE_of_shift P ?_)⟩
  rw [show -(w + 1) + 1 = -w by ring]
  exact weightLE_of_iso P ((shiftFunctorCompIsoId _ (-1 : ℤ) 1 (by omega)).app _).symm hD

/-- Passage to the limit (BBD 3.3.4): over a directed monotone family whose members contain the
zero objects, `K` lies in the limit iff it has finitely many nonzero `H^j K`, each in some `Q i`.
Catalogue: rt-con-extension-3-3-finite-type-schemes-field-passage-limit-algebr. -/
theorem boundedCohomologyInSome_iff_of_directed {ι : Type*} [Preorder ι]
    [IsDirected ι (· ≤ ·)] [Nonempty ι] {Q : ι → ObjectProperty A} (hQ : Monotone Q)
    (hQ0 : ∀ i (X : A), IsZero X → Q i X) (K : DerivedCategory A) :
    boundedCohomologyInSome Q K ↔ {j : ℤ | ¬ IsZero ((homologyFunctor A j).obj K)}.Finite ∧
      ∀ j, ∃ i, Q i ((homologyFunctor A j).obj K) := by
  classical
  refine ⟨fun ⟨i, hfin, hK⟩ => ⟨hfin, fun j => ⟨i, hK j⟩⟩, fun ⟨hfin, hK⟩ => ?_⟩
  choose f hf using hK
  obtain ⟨i, hi⟩ := Finset.exists_le (hfin.toFinset.image f)
  refine ⟨i, hfin, fun j => ?_⟩
  by_cases hj : IsZero ((homologyFunctor A j).obj K)
  · exact hQ0 i _ hj
  · exact hQ (hi _ (Finset.mem_image_of_mem f (hfin.mem_toFinset.2 hj))) _ (hf j)

/-- Over an empty family nothing lies in the limit.
Catalogue: rt-con-extension-3-3-finite-type-schemes-field-passage-limit-algebr. -/
theorem not_boundedCohomologyInSome_of_isEmpty {ι : Type*} [IsEmpty ι]
    (Q : ι → ObjectProperty A) (K : DerivedCategory A) : ¬ boundedCohomologyInSome Q K :=
  fun ⟨i, _⟩ => isEmptyElim i

end DerivedCategory

namespace CategoryTheory.Functor

/-- The identity of a preorder is a cocartesian section of the identity fibration (every arrow of
the identity fibration is cocartesian, isomorphism or not).
Catalogue: rt-def-cartesian-objects-d. -/
theorem isCocartesianSection_id (𝒮 : Type*) [Preorder 𝒮] :
    (𝟭 𝒮).IsCocartesianSection (𝟭 𝒮) := by
  refine ⟨rfl, fun a b f => { universal_property := fun {b'} φ' hφ => ?_ }⟩
  have hb : b' = b := IsHomLift.codomain_eq (𝟭 𝒮) ((𝟭 𝒮).map ((𝟭 𝒮).map f)) φ'
  subst hb
  exact ⟨𝟙 _, ⟨IsHomLift.id rfl, Subsingleton.elim _ _⟩, fun _ _ => Subsingleton.elim _ _⟩

/-- Over a groupoid every section is cocartesian.
Catalogue: rt-def-cartesian-objects-d. -/
theorem isCocartesianSection_of_groupoid {𝒮 𝒳 : Type*} [Groupoid 𝒮] [Category 𝒳] (p : 𝒳 ⥤ 𝒮)
    (s : 𝒮 ⥤ 𝒳) (hs : s ⋙ p = 𝟭 𝒮) : p.IsCocartesianSection s :=
  ⟨hs, fun _ _ _ => inferInstance⟩

/-- The monotone map `Fin 3 → Fin 2`: `0 ↦ 0`, `1, 2 ↦ 1`. -/
def finThreeToTwo : Fin 3 → Fin 2 := fun i => if i = 0 then 0 else 1

/-- The monotone map `Fin 2 → Fin 3`: `0 ↦ 0`, `1 ↦ 2`, a section of `finThreeToTwo`. -/
def finTwoToThree : Fin 2 → Fin 3 := fun i => if i = 0 then 0 else 2

theorem monotone_finThreeToTwo : Monotone finThreeToTwo := by
  unfold Monotone finThreeToTwo; decide

theorem monotone_finTwoToThree : Monotone finTwoToThree := by
  unfold Monotone finTwoToThree; decide

/-- A section (`s ⋙ p = 𝟭`) that is not cocartesian: over `0 ⟶ 1` it picks `0 ⟶ 2`, and the arrow
`0 ⟶ 1` of `Fin 3`, also over `0 ⟶ 1`, does not factor through `2`.
Catalogue: rt-def-cartesian-objects-d. -/
theorem not_isCocartesianSection_fin :
    ¬ monotone_finThreeToTwo.functor.IsCocartesianSection monotone_finTwoToThree.functor := by
  intro h
  let f : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)
  let φ' : monotone_finTwoToThree.functor.obj 0 ⟶ (1 : Fin 3) := homOfLE (by decide)
  have : IsHomLift monotone_finThreeToTwo.functor
      (monotone_finThreeToTwo.functor.map (monotone_finTwoToThree.functor.map f)) φ' :=
    IsHomLift.of_fac _ _ _ rfl (by decide) (Subsingleton.elim _ _)
  obtain ⟨χ, -, -⟩ := (h.2 f).universal_property φ'
  exact absurd (leOfHom χ) (by decide)

end CategoryTheory.Functor
