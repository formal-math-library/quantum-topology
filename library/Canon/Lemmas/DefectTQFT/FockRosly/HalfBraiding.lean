/-
Half braidings of modules past all weight representations.
-/
import Canon.Lemmas.DefectTQFT.FockRosly.Crossing

/-!
# Half braidings

A half braiding of a module `M` over `ℂ⟦X⟧` is an operator on `Y ⊗ M` for each weight
representation `Y`, natural in `Y`, the identity modulo the variable, whose value at a product is
the composite of the values at the factors. A crossing is one; those of `C` and of `M` are half
braidings of `C ⊗ M`, and two that act independently compose.

## Main definitions

* `DefectTQFT.FockRosly.HalfBraiding`: half braidings.
* `DefectTQFT.FockRosly.HalfBraiding.Independent`: two half braidings act independently.
-/

open PowerSeries CategoryTheory MonoidalCategory TensorProduct QuantumGroup
  QuantumGroup.HadicWeightRep

noncomputable section

namespace DefectTQFT.FockRosly

/-- A linear map takes multiples of the variable to multiples of the variable. -/
theorem map_mem_varSubmodule {V W : Type*} [AddCommGroup V] [Module ℂ⟦X⟧ V] [AddCommGroup W]
    [Module ℂ⟦X⟧ W] (f : V →ₗ[ℂ⟦X⟧] W) {x : V} (hx : x ∈ varSubmodule V) :
    f x ∈ varSubmodule W := by
  obtain ⟨y, rfl⟩ := mem_varSubmodule.1 hx
  exact mem_varSubmodule.2 ⟨f y, (map_smul f _ y).symm⟩

/-- A map of the first two slots that is the identity modulo the variable gives one of three. -/
theorem front_sub_mem {Y C M : Type*} [AddCommGroup Y] [Module ℂ⟦X⟧ Y] [AddCommGroup C]
    [Module ℂ⟦X⟧ C] [AddCommGroup M] [Module ℂ⟦X⟧ M] {f : Module.End ℂ⟦X⟧ (Y ⊗[ℂ⟦X⟧] C)}
    (hf : ∀ z, f z - z ∈ varSubmodule (Y ⊗[ℂ⟦X⟧] C)) (z : Y ⊗[ℂ⟦X⟧] (C ⊗[ℂ⟦X⟧] M)) :
    front M f z - z ∈ varSubmodule (Y ⊗[ℂ⟦X⟧] (C ⊗[ℂ⟦X⟧] M)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simpa only [map_add, add_sub_add_comm] using add_mem ha hb
  | tmul y u =>
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simpa only [tmul_add, map_add, add_sub_add_comm] using add_mem ha hb
    | tmul c m =>
      have h := map_mem_varSubmodule ((TensorProduct.assoc ℂ⟦X⟧ Y C M).toLinearMap ∘ₗ
        (TensorProduct.mk ℂ⟦X⟧ (Y ⊗[ℂ⟦X⟧] C) M).flip m) (hf (y ⊗ₜ[ℂ⟦X⟧] c))
      simpa [front_tmul, sub_tmul] using h

/-- A map of the outer slots that is the identity modulo the variable gives one of three. -/
theorem past_sub_mem {Y C M : Type*} [AddCommGroup Y] [Module ℂ⟦X⟧ Y] [AddCommGroup C]
    [Module ℂ⟦X⟧ C] [AddCommGroup M] [Module ℂ⟦X⟧ M] {f : Module.End ℂ⟦X⟧ (Y ⊗[ℂ⟦X⟧] M)}
    (hf : ∀ z, f z - z ∈ varSubmodule (Y ⊗[ℂ⟦X⟧] M)) (z : Y ⊗[ℂ⟦X⟧] (C ⊗[ℂ⟦X⟧] M)) :
    past C f z - z ∈ varSubmodule (Y ⊗[ℂ⟦X⟧] (C ⊗[ℂ⟦X⟧] M)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simpa only [map_add, add_sub_add_comm] using add_mem ha hb
  | tmul y u =>
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simpa only [tmul_add, map_add, add_sub_add_comm] using add_mem ha hb
    | tmul c m =>
      have h := map_mem_varSubmodule ((TensorProduct.leftComm ℂ⟦X⟧ C Y M).toLinearMap ∘ₗ
        TensorProduct.mk ℂ⟦X⟧ C (Y ⊗[ℂ⟦X⟧] M) c) (hf (y ⊗ₜ[ℂ⟦X⟧] m))
      simpa [past_tmul, tmul_sub] using h

section Slots

variable {A A' C M : Type*} [AddCommGroup A] [Module ℂ⟦X⟧ A] [AddCommGroup A'] [Module ℂ⟦X⟧ A']
  [AddCommGroup C] [Module ℂ⟦X⟧ C] [AddCommGroup M] [Module ℂ⟦X⟧ M]

/-- Naturality in the first slot, on three slots, of maps of the first two. -/
private theorem front_natural {f : Module.End ℂ⟦X⟧ (A ⊗[ℂ⟦X⟧] C)}
    {f' : Module.End ℂ⟦X⟧ (A' ⊗[ℂ⟦X⟧] C)} {g : A →ₗ[ℂ⟦X⟧] A'}
    (h : ∀ z, f' (g.rTensor C z) = g.rTensor C (f z)) (z : A ⊗[ℂ⟦X⟧] (C ⊗[ℂ⟦X⟧] M)) :
    front M f' (g.rTensor (C ⊗[ℂ⟦X⟧] M) z) = g.rTensor (C ⊗[ℂ⟦X⟧] M) (front M f z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul y u =>
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
    | tmul c m =>
      rw [LinearMap.rTensor_tmul, front_tmul, front_tmul, ← LinearMap.rTensor_tmul C g c y, h]
      induction f (y ⊗ₜ[ℂ⟦X⟧] c) using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [add_tmul, map_add, ha, hb]
      | tmul y' c' => simp

/-- Naturality in the first slot, on three slots, of maps of the outer two. -/
private theorem past_natural {f : Module.End ℂ⟦X⟧ (A ⊗[ℂ⟦X⟧] M)}
    {f' : Module.End ℂ⟦X⟧ (A' ⊗[ℂ⟦X⟧] M)} {g : A →ₗ[ℂ⟦X⟧] A'}
    (h : ∀ z, f' (g.rTensor M z) = g.rTensor M (f z)) (z : A ⊗[ℂ⟦X⟧] (C ⊗[ℂ⟦X⟧] M)) :
    past C f' (g.rTensor (C ⊗[ℂ⟦X⟧] M) z) = g.rTensor (C ⊗[ℂ⟦X⟧] M) (past C f z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul y u =>
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
    | tmul c m =>
      rw [LinearMap.rTensor_tmul, past_tmul, past_tmul, ← LinearMap.rTensor_tmul M g m y, h]
      induction f (y ⊗ₜ[ℂ⟦X⟧] m) using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
      | tmul y' m' => simp

/-- A map of a product of two first factors, on three slots, when it acts on the first two. -/
private theorem front_factors {f : Module.End ℂ⟦X⟧ ((A ⊗[ℂ⟦X⟧] A') ⊗[ℂ⟦X⟧] C)}
    {a : Module.End ℂ⟦X⟧ (A ⊗[ℂ⟦X⟧] C)} {a' : Module.End ℂ⟦X⟧ (A' ⊗[ℂ⟦X⟧] C)}
    (h : ∀ z, f ((TensorProduct.assoc ℂ⟦X⟧ A A' C).symm z) =
      (TensorProduct.assoc ℂ⟦X⟧ A A' C).symm (past A' a (a'.lTensor A z)))
    (z : A ⊗[ℂ⟦X⟧] (A' ⊗[ℂ⟦X⟧] (C ⊗[ℂ⟦X⟧] M))) :
    front M f ((TensorProduct.assoc ℂ⟦X⟧ A A' (C ⊗[ℂ⟦X⟧] M)).symm z) =
      (TensorProduct.assoc ℂ⟦X⟧ A A' (C ⊗[ℂ⟦X⟧] M)).symm
        (past A' (front M a) ((front M a').lTensor A z)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul y u =>
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
    | tmul y' v =>
      induction v using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
      | tmul c m =>
        rw [assoc_symm_tmul, LinearMap.lTensor_tmul, front_tmul, front_tmul, ← assoc_symm_tmul, h,
          LinearMap.lTensor_tmul]
        induction a' (y' ⊗ₜ[ℂ⟦X⟧] c) using TensorProduct.induction_on with
        | zero => simp
        | add a b ha hb => simp only [tmul_add, add_tmul, map_add, ha, hb]
        | tmul y₁ c₁ =>
          simp only [assoc_tmul, past_tmul, front_tmul]
          induction a (y ⊗ₜ[ℂ⟦X⟧] c₁) using TensorProduct.induction_on with
          | zero => simp
          | add a b ha hb => simp only [add_tmul, tmul_add, map_add, ha, hb]
          | tmul y₂ c₂ => simp

/-- A map of a product of two first factors, on three slots, when it acts on the outer two. -/
private theorem past_factors {f : Module.End ℂ⟦X⟧ ((A ⊗[ℂ⟦X⟧] A') ⊗[ℂ⟦X⟧] M)}
    {a : Module.End ℂ⟦X⟧ (A ⊗[ℂ⟦X⟧] M)} {a' : Module.End ℂ⟦X⟧ (A' ⊗[ℂ⟦X⟧] M)}
    (h : ∀ z, f ((TensorProduct.assoc ℂ⟦X⟧ A A' M).symm z) =
      (TensorProduct.assoc ℂ⟦X⟧ A A' M).symm (past A' a (a'.lTensor A z)))
    (z : A ⊗[ℂ⟦X⟧] (A' ⊗[ℂ⟦X⟧] (C ⊗[ℂ⟦X⟧] M))) :
    past C f ((TensorProduct.assoc ℂ⟦X⟧ A A' (C ⊗[ℂ⟦X⟧] M)).symm z) =
      (TensorProduct.assoc ℂ⟦X⟧ A A' (C ⊗[ℂ⟦X⟧] M)).symm
        (past A' (past C a) ((past C a').lTensor A z)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul y u =>
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
    | tmul y' v =>
      induction v using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
      | tmul c m =>
        rw [assoc_symm_tmul, LinearMap.lTensor_tmul, past_tmul, past_tmul, ← assoc_symm_tmul, h,
          LinearMap.lTensor_tmul]
        induction a' (y' ⊗ₜ[ℂ⟦X⟧] m) using TensorProduct.induction_on with
        | zero => simp
        | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
        | tmul y₁ m₁ =>
          simp only [leftComm_tmul, past_tmul]
          induction a (y ⊗ₜ[ℂ⟦X⟧] m₁) using TensorProduct.induction_on with
          | zero => simp
          | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
          | tmul y₂ m₂ => simp

end Slots

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]

variable (Λ B α) in
/-- A half braiding of a module past all weight representations. -/
structure HalfBraiding (M : Type*) [AddCommGroup M] [Module ℂ⟦X⟧ M] where
  /-- The operator on `Y ⊗ M`. -/
  map : ∀ Y : HadicWeightRep Λ B α, Module.End ℂ⟦X⟧ (Y.M ⊗[ℂ⟦X⟧] M)
  /-- It is natural in the representation. -/
  natural : ∀ {Y Y' : HadicWeightRep Λ B α} (g : Y ⟶ Y') (z : Y.M ⊗[ℂ⟦X⟧] M),
    map Y' (g.hom.rTensor M z) = g.hom.rTensor M (map Y z)
  /-- A product of two factors passes one after the other. -/
  tensor : ∀ (Y Y' : HadicWeightRep Λ B α) (z : Y.M ⊗[ℂ⟦X⟧] (Y'.M ⊗[ℂ⟦X⟧] M)),
    map (Y ⊗ Y') ((TensorProduct.assoc ℂ⟦X⟧ Y.M Y'.M M).symm z) =
      (TensorProduct.assoc ℂ⟦X⟧ Y.M Y'.M M).symm (past Y'.M (map Y) ((map Y').lTensor Y.M z))
  /-- The trivial representation passes by the identity. -/
  map_trivial : map (trivial Λ B α) = LinearMap.id
  /-- It is the identity modulo the variable. -/
  sub_mem : ∀ (Y : HadicWeightRep Λ B α) (z : Y.M ⊗[ℂ⟦X⟧] M), map Y z - z ∈ varSubmodule _

namespace HalfBraiding

variable {M C : Type*} [AddCommGroup M] [Module ℂ⟦X⟧ M] [AddCommGroup C] [Module ℂ⟦X⟧ C]

variable (Λ B α M) in
/-- The half braiding by identities. -/
protected def refl : HalfBraiding Λ B α M where
  map _ := LinearMap.id
  natural _ _ := rfl
  tensor _ _ z := by simp; rfl
  map_trivial := rfl
  sub_mem _ z := by simp

/-- The half braiding of `C` on `C ⊗ M`. -/
def onFirst (K : HalfBraiding Λ B α C) : HalfBraiding Λ B α (C ⊗[ℂ⟦X⟧] M) where
  map Y := front M (K.map Y)
  natural g z := front_natural (K.natural g) z
  tensor Y Y' z := front_factors (K.tensor Y Y') z
  map_trivial := by rw [K.map_trivial, front_id]
  sub_mem Y := front_sub_mem (K.sub_mem Y)

/-- The half braiding of `M` on `C ⊗ M`. -/
def onLast (P : HalfBraiding Λ B α M) : HalfBraiding Λ B α (C ⊗[ℂ⟦X⟧] M) where
  map Y := past C (P.map Y)
  natural g z := past_natural (P.natural g) z
  tensor Y Y' z := past_factors (P.tensor Y Y') z
  map_trivial := by rw [P.map_trivial, past_id]
  sub_mem Y := past_sub_mem (P.sub_mem Y)

/-- Two half braidings act independently: their operators at two factors commute. -/
def Independent (P Q : HalfBraiding Λ B α M) : Prop :=
  ∀ (Y Y' : HadicWeightRep Λ B α) (z : Y.M ⊗[ℂ⟦X⟧] (Y'.M ⊗[ℂ⟦X⟧] M)),
    past Y'.M (P.map Y) ((Q.map Y').lTensor Y.M z) =
      (Q.map Y').lTensor Y.M (past Y'.M (P.map Y) z)

/-- The exchange of two factors turns a map of the inner slots into one of the outer slots. -/
theorem leftComm_lTensor {Y Y' : Type*} [AddCommGroup Y] [Module ℂ⟦X⟧ Y] [AddCommGroup Y']
    [Module ℂ⟦X⟧ Y'] (f : Module.End ℂ⟦X⟧ (Y' ⊗[ℂ⟦X⟧] M))
    (z : Y ⊗[ℂ⟦X⟧] (Y' ⊗[ℂ⟦X⟧] M)) :
    TensorProduct.leftComm ℂ⟦X⟧ Y Y' M (f.lTensor Y z) =
      past Y f (TensorProduct.leftComm ℂ⟦X⟧ Y Y' M z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul y u =>
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
    | tmul y' m => simp [past_tmul]

/-- The exchange of two factors turns a map of the outer slots into one of the inner slots. -/
theorem leftComm_past {Y Y' : Type*} [AddCommGroup Y] [Module ℂ⟦X⟧ Y] [AddCommGroup Y']
    [Module ℂ⟦X⟧ Y'] (f : Module.End ℂ⟦X⟧ (Y ⊗[ℂ⟦X⟧] M))
    (z : Y ⊗[ℂ⟦X⟧] (Y' ⊗[ℂ⟦X⟧] M)) :
    TensorProduct.leftComm ℂ⟦X⟧ Y Y' M (past Y' f z) =
      f.lTensor Y' (TensorProduct.leftComm ℂ⟦X⟧ Y Y' M z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul y u =>
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
    | tmul y' m =>
      rw [past_tmul, leftComm_tmul, LinearMap.lTensor_tmul]
      induction f (y ⊗ₜ[ℂ⟦X⟧] m) using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
      | tmul y₁ m₁ => simp

/-- Independence is symmetric. -/
theorem Independent.symm {P Q : HalfBraiding Λ B α M} (h : Independent P Q) :
    Independent Q P := by
  intro Y Y' z
  obtain ⟨z, rfl⟩ := (TensorProduct.leftComm ℂ⟦X⟧ Y'.M Y.M M).surjective z
  rw [← leftComm_past, ← leftComm_lTensor, ← leftComm_lTensor, ← leftComm_past, h Y' Y]

/-- Half braidings of different factors act independently. -/
theorem independent_onFirst_onLast (K : HalfBraiding Λ B α C) (P : HalfBraiding Λ B α M) :
    Independent (K.onFirst (M := M)) P.onLast := by
  intro Y Y' z
  simp only [onFirst, onLast]
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul y u =>
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
    | tmul y' v =>
      induction v using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
      | tmul c m =>
        let Φ := ((TensorProduct.leftComm ℂ⟦X⟧ C Y'.M M).toLinearMap.lTensor Y.M) ∘ₗ
          (TensorProduct.assoc ℂ⟦X⟧ Y.M C (Y'.M ⊗[ℂ⟦X⟧] M)).toLinearMap
        have hl : ∀ u : Y'.M ⊗[ℂ⟦X⟧] M, past Y'.M (front M (K.map Y))
            (y ⊗ₜ[ℂ⟦X⟧] TensorProduct.leftComm ℂ⟦X⟧ C Y'.M M (c ⊗ₜ[ℂ⟦X⟧] u)) =
              Φ (K.map Y (y ⊗ₜ[ℂ⟦X⟧] c) ⊗ₜ[ℂ⟦X⟧] u) := by
          intro u
          induction u using TensorProduct.induction_on with
          | zero => simp
          | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
          | tmul y₁ m₁ =>
            simp only [leftComm_tmul, past_tmul, front_tmul]
            induction K.map Y (y ⊗ₜ[ℂ⟦X⟧] c) using TensorProduct.induction_on with
            | zero => simp
            | add a b ha hb => simp only [add_tmul, tmul_add, map_add, ha, hb]
            | tmul y₂ c₂ => simp [Φ]
        have hr : ∀ v : Y.M ⊗[ℂ⟦X⟧] C, (past C (P.map Y')).lTensor Y.M
            (TensorProduct.leftComm ℂ⟦X⟧ Y'.M Y.M (C ⊗[ℂ⟦X⟧] M)
              (y' ⊗ₜ[ℂ⟦X⟧] TensorProduct.assoc ℂ⟦X⟧ Y.M C M (v ⊗ₜ[ℂ⟦X⟧] m))) =
              Φ (v ⊗ₜ[ℂ⟦X⟧] P.map Y' (y' ⊗ₜ[ℂ⟦X⟧] m)) := by
          intro v
          induction v using TensorProduct.induction_on with
          | zero => simp
          | add a b ha hb => simp only [tmul_add, add_tmul, map_add, ha, hb]
          | tmul y₂ c₂ => simp [Φ, past_tmul]
        rw [LinearMap.lTensor_tmul, past_tmul, past_tmul, front_tmul, hl, hr]

/-- Independence passes to a product with a further factor. -/
theorem Independent.onLast {P Q : HalfBraiding Λ B α M} (h : Independent P Q) :
    Independent (P.onLast (C := C)) Q.onLast := by
  intro Y Y' z
  simp only [HalfBraiding.onLast]
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul y u =>
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
    | tmul y' v =>
      induction v using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
      | tmul c m =>
        -- both sides are the image of those without the factor `C`
        let R : Y.M ⊗[ℂ⟦X⟧] (Y'.M ⊗[ℂ⟦X⟧] M) →ₗ[ℂ⟦X⟧]
            Y.M ⊗[ℂ⟦X⟧] (Y'.M ⊗[ℂ⟦X⟧] (C ⊗[ℂ⟦X⟧] M)) :=
          ((TensorProduct.mk ℂ⟦X⟧ C M c).lTensor Y'.M).lTensor Y.M
        have hin : ∀ (f : Module.End ℂ⟦X⟧ (Y'.M ⊗[ℂ⟦X⟧] M)) (z), R (f.lTensor Y.M z) =
            (past C f).lTensor Y.M (R z) := by
          intro f z
          induction z using TensorProduct.induction_on with
          | zero => simp
          | add a b ha hb => simp only [map_add, ha, hb]
          | tmul y u =>
            induction u using TensorProduct.induction_on with
            | zero => simp
            | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
            | tmul y' m =>
              simp only [R, LinearMap.lTensor_tmul, TensorProduct.mk_apply, past_tmul]
              induction f (y' ⊗ₜ[ℂ⟦X⟧] m) using TensorProduct.induction_on with
              | zero => simp
              | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
              | tmul y₁ m₁ => simp
        have hout : ∀ (f : Module.End ℂ⟦X⟧ (Y.M ⊗[ℂ⟦X⟧] M)) (z), R (past Y'.M f z) =
            past Y'.M (past C f) (R z) := by
          intro f z
          induction z using TensorProduct.induction_on with
          | zero => simp
          | add a b ha hb => simp only [map_add, ha, hb]
          | tmul y u =>
            induction u using TensorProduct.induction_on with
            | zero => simp
            | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
            | tmul y' m =>
              simp only [R, LinearMap.lTensor_tmul, TensorProduct.mk_apply, past_tmul]
              induction f (y ⊗ₜ[ℂ⟦X⟧] m) using TensorProduct.induction_on with
              | zero => simp
              | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
              | tmul y₁ m₁ => simp
        have e := congrArg R (h Y Y' (y ⊗ₜ[ℂ⟦X⟧] (y' ⊗ₜ[ℂ⟦X⟧] m)))
        rw [hout, hin, hin, hout] at e
        exact e

/-- The composite of two half braidings that act independently. -/
def comp (P Q : HalfBraiding Λ B α M) (h : Independent Q P) : HalfBraiding Λ B α M where
  map Y := P.map Y ∘ₗ Q.map Y
  natural g z := by simp only [LinearMap.comp_apply, Q.natural, P.natural]
  tensor Y Y' z := by
    refine (congrArg (P.map (Y ⊗ Y')) (Q.tensor Y Y' z)).trans ((P.tensor Y Y' _).trans ?_)
    rw [← past_comp_past, LinearMap.lTensor_comp]
    simp only [LinearMap.comp_apply]
    rw [h Y Y']
  map_trivial := by rw [P.map_trivial, Q.map_trivial, LinearMap.id_comp]
  sub_mem Y z := by
    rw [LinearMap.comp_apply, ← sub_add_sub_cancel (P.map Y (Q.map Y z)) (Q.map Y z) z]
    exact add_mem (P.sub_mem Y _) (Q.sub_mem Y z)

/-- A composite is independent of what both factors are independent of. -/
theorem independent_comp {P Q R : HalfBraiding Λ B α M} {h : Independent Q P}
    (hP : Independent P R) (hQ : Independent Q R) : Independent (P.comp Q h) R := by
  intro Y Y' z
  simp only [comp, ← past_comp_past, LinearMap.comp_apply]
  rw [hQ Y Y', hP Y Y']

end HalfBraiding

variable [BraidedCategory (HadicWeightRep Λ B α)]

/-- The half braiding of a representation by inverse crossings. -/
def HalfBraiding.ofRep (hβ : ∀ M N : HadicWeightRep Λ B α, IsRMatrixBraiding (β_ M N).hom)
    (X : HadicWeightRep Λ B α) : HalfBraiding Λ B α X.M where
  map := crossInv X
  natural g z := crossInv_natural (𝟙 X) g z
  tensor := crossInv_tensor_right X
  map_trivial := crossInv_trivial X
  sub_mem Y := crossInv_sub_mem (hβ X Y)

end DefectTQFT.FockRosly
