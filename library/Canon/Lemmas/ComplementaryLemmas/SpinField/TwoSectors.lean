import Canon.Lemmas.ComplementaryLemmas.SpinField.Representation

/-!
# Two sectors of states of two chiralities

A space of states with two sectors `U` and `W`, subspaces of tensor squares of spaces `X` and `Y` of
chiral states. Operators on `X` and `Y` act on the states of each chirality, and maps between the
chiral spaces give operators that exchange the sectors.

## Main definitions

* `ComplementaryLemmas.SpinField.leftOp`, `ComplementaryLemmas.SpinField.rightOp`: operators on one chirality.
* `ComplementaryLemmas.SpinField.crossOp`: operators that exchange the sectors.
-/

open TensorProduct

noncomputable section

namespace ComplementaryLemmas.SpinField

variable {X Y : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

/-- Commuting operators commute on the first factor. -/
theorem rTensor_rTensor_comm {P L : Module.End ℂ X} (h : P * L = L * P) (t : X ⊗[ℂ] X) :
    P.rTensor X (L.rTensor X t) = L.rTensor X (P.rTensor X t) := by
  rw [← LinearMap.rTensor_comp_apply, ← LinearMap.rTensor_comp_apply]
  exact congrArg (fun T => LinearMap.rTensor X T t) h

/-- Commuting operators commute on the second factor. -/
theorem lTensor_lTensor_comm {P L : Module.End ℂ X} (h : P * L = L * P) (t : X ⊗[ℂ] X) :
    P.lTensor X (L.lTensor X t) = L.lTensor X (P.lTensor X t) := by
  rw [← LinearMap.lTensor_comp_apply, ← LinearMap.lTensor_comp_apply]
  exact congrArg (fun T => LinearMap.lTensor X T t) h

/-- Operators on different factors commute. -/
theorem lTensor_rTensor_comm (P L : Module.End ℂ X) (t : X ⊗[ℂ] X) :
    P.lTensor X (L.rTensor X t) = L.rTensor X (P.lTensor X t) := by
  rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor,
    LinearMap.comp_apply]

section Commutator

variable {ℓ : Module.End ℂ X} {κ : Module.End ℂ Y} {φ φ' χ χ' : X →ₗ[ℂ] Y} {c : ℂ}

/-- The commutator of a product of two maps with an operator on the first factor. -/
theorem rTensor_map_sub (h : ∀ v, κ (φ v) - φ (ℓ v) = c • φ' v) (t : X ⊗[ℂ] X) :
    κ.rTensor Y (TensorProduct.map φ χ t) - TensorProduct.map φ χ (ℓ.rTensor X t) =
      c • TensorProduct.map φ' χ t := by
  induction t with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, smul_add, ← hx, ← hy]
    abel
  | tmul v w =>
    simp only [LinearMap.rTensor_tmul, TensorProduct.map_tmul, ← TensorProduct.sub_tmul, h,
      TensorProduct.smul_tmul']

/-- The commutator of a product of two maps with an operator on the second factor. -/
theorem lTensor_map_sub (h : ∀ v, κ (χ v) - χ (ℓ v) = c • χ' v) (t : X ⊗[ℂ] X) :
    κ.lTensor Y (TensorProduct.map φ χ t) - TensorProduct.map φ χ (ℓ.lTensor X t) =
      c • TensorProduct.map φ χ' t := by
  induction t with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, smul_add, ← hx, ← hy]
    abel
  | tmul v w =>
    simp only [LinearMap.lTensor_tmul, TensorProduct.map_tmul, ← TensorProduct.tmul_sub, h,
      TensorProduct.tmul_smul]

end Commutator

/-- The states of two sectors. -/
def TwoSectors (U : Submodule ℂ (X ⊗[ℂ] X)) (W : Submodule ℂ (Y ⊗[ℂ] Y)) : Type _ := U × W

variable {U : Submodule ℂ (X ⊗[ℂ] X)} {W : Submodule ℂ (Y ⊗[ℂ] Y)}

instance : AddCommGroup (TwoSectors U W) := inferInstanceAs (AddCommGroup (U × W))

instance : Module ℂ (TwoSectors U W) := inferInstanceAs (Module ℂ (U × W))

variable (U W) in
/-- The states of the first sector. -/
def inlSector : U →ₗ[ℂ] TwoSectors U W := LinearMap.inl ℂ U W

variable (U W) in
/-- The states of the second sector. -/
def inrSector : W →ₗ[ℂ] TwoSectors U W := LinearMap.inr ℂ U W

/-- The second sector embeds. -/
theorem inrSector_injective : Function.Injective (inrSector U W) := LinearMap.inr_injective

section Chiral

variable (ℓ : ℤ → Module.End ℂ X) (κ : ℤ → Module.End ℂ Y)

/-- The operators `ℓ m` and `κ m` on the first chirality. -/
def leftOp (hU : ∀ m, ∀ t ∈ U, (ℓ m).rTensor X t ∈ U) (hW : ∀ m, ∀ t ∈ W, (κ m).rTensor Y t ∈ W)
    (m : ℤ) : Module.End ℂ (TwoSectors U W) :=
  (((ℓ m).rTensor X).restrict (hU m)).prodMap (((κ m).rTensor Y).restrict (hW m))

/-- The operators `ℓ m` and `κ m` on the second chirality. -/
def rightOp (hU : ∀ m, ∀ t ∈ U, (ℓ m).lTensor X t ∈ U) (hW : ∀ m, ∀ t ∈ W, (κ m).lTensor Y t ∈ W)
    (m : ℤ) : Module.End ℂ (TwoSectors U W) :=
  (((ℓ m).lTensor X).restrict (hU m)).prodMap (((κ m).lTensor Y).restrict (hW m))

variable {ℓ κ} {c : ℂ} (h : VirasoroRelations c ℓ) (h' : VirasoroRelations c κ)
  (hU : ∀ m, ∀ t ∈ U, (ℓ m).rTensor X t ∈ U) (hW : ∀ m, ∀ t ∈ W, (κ m).rTensor Y t ∈ W)
  (hU' : ∀ m, ∀ t ∈ U, (ℓ m).lTensor X t ∈ U) (hW' : ∀ m, ∀ t ∈ W, (κ m).lTensor Y t ∈ W)

/-- The first chirality on the first sector. -/
theorem leftOp_inlSector (m : ℤ) (u : U) :
    leftOp ℓ κ hU hW m (inlSector U W u) = inlSector U W ⟨(ℓ m).rTensor X u, hU m u u.2⟩ :=
  Prod.ext rfl (map_zero (((κ m).rTensor Y).restrict (hW m)))

/-- The first chirality on the second sector. -/
theorem leftOp_inrSector (m : ℤ) (w : W) :
    leftOp ℓ κ hU hW m (inrSector U W w) = inrSector U W ⟨(κ m).rTensor Y w, hW m w w.2⟩ :=
  Prod.ext (map_zero (((ℓ m).rTensor X).restrict (hU m))) rfl

/-- The second chirality on the first sector. -/
theorem rightOp_inlSector (m : ℤ) (u : U) :
    rightOp ℓ κ hU' hW' m (inlSector U W u) = inlSector U W ⟨(ℓ m).lTensor X u, hU' m u u.2⟩ :=
  Prod.ext rfl (map_zero (((κ m).lTensor Y).restrict (hW' m)))

/-- The second chirality on the second sector. -/
theorem rightOp_inrSector (m : ℤ) (w : W) :
    rightOp ℓ κ hU' hW' m (inrSector U W w) = inrSector U W ⟨(κ m).lTensor Y w, hW' m w w.2⟩ :=
  Prod.ext (map_zero (((ℓ m).lTensor X).restrict (hU' m))) rfl

include h h'

/-- The operators on the first chirality satisfy the same relations. -/
theorem virasoroRelations_leftOp : VirasoroRelations c (leftOp ℓ κ hU hW) :=
  (h.rTensor.restrict hU).prodMap (h'.rTensor.restrict hW)

/-- The operators on the second chirality satisfy the same relations. -/
theorem virasoroRelations_rightOp : VirasoroRelations c (rightOp ℓ κ hU' hW') :=
  (h.lTensor.restrict hU').prodMap (h'.lTensor.restrict hW')

omit h h' in
/-- The two chiralities commute. -/
theorem leftOp_mul_rightOp (m n : ℤ) :
    leftOp ℓ κ hU hW m * rightOp ℓ κ hU' hW' n = rightOp ℓ κ hU' hW' n * leftOp ℓ κ hU hW m :=
  LinearMap.ext fun x => Prod.ext (Subtype.ext (lTensor_rTensor_comm _ _ x.1.1).symm)
    (Subtype.ext (lTensor_rTensor_comm _ _ x.2.1).symm)

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The representation of two copies of the Virasoro algebra. -/
def twoSectorsRep : VirasoroAlgebra × VirasoroAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (TwoSectors U W) :=
  (virasoroRelations_leftOp h h' hU hW).pairRep (virasoroRelations_rightOp h h' hU' hW')
    (leftOp_mul_rightOp hU hW hU' hW')

/-- The first copy of the Virasoro algebra acts on the first chirality. -/
theorem twoSectorsRep_L_zero (m : ℤ) :
    twoSectorsRep h h' hU hW hU' hW' (VirasoroAlgebra.L m, 0) = leftOp ℓ κ hU hW m :=
  VirasoroRelations.pairRep_L_zero _ _ _ m

/-- The second copy of the Virasoro algebra acts on the second chirality. -/
theorem twoSectorsRep_zero_L (m : ℤ) :
    twoSectorsRep h h' hU hW hU' hW' (0, VirasoroAlgebra.L m) = rightOp ℓ κ hU' hW' m :=
  VirasoroRelations.pairRep_zero_L _ _ _ m

/-- The first central element acts by its number. -/
theorem twoSectorsRep_C_zero :
    twoSectorsRep h h' hU hW hU' hW' (VirasoroAlgebra.C, 0) = c • 1 :=
  VirasoroRelations.pairRep_C_zero _ _ _

/-- The second central element acts by its number. -/
theorem twoSectorsRep_zero_C :
    twoSectorsRep h h' hU hW hU' hW' (0, VirasoroAlgebra.C) = c • 1 :=
  VirasoroRelations.pairRep_zero_C _ _ _

end Chiral

section Cross

variable (f : X ⊗[ℂ] X →ₗ[ℂ] Y ⊗[ℂ] Y) (g : Y ⊗[ℂ] Y →ₗ[ℂ] X ⊗[ℂ] X) (hf : ∀ t ∈ U, f t ∈ W)
  (hg : ∀ t ∈ W, g t ∈ U)

/-- The operator that exchanges the sectors by the maps `f` and `g`. -/
def crossOp : Module.End ℂ (TwoSectors U W) :=
  LinearMap.prod (g.restrict hg ∘ₗ LinearMap.snd ℂ U W) (f.restrict hf ∘ₗ LinearMap.fst ℂ U W)

/-- The exchange on the first sector. -/
theorem crossOp_inlSector (u : U) :
    crossOp f g hf hg (inlSector U W u) = inrSector U W ⟨f u, hf u u.2⟩ :=
  Prod.ext (map_zero (g.restrict hg)) rfl

/-- The exchange on the second sector. -/
theorem crossOp_inrSector (w : W) :
    crossOp f g hf hg (inrSector U W w) = inlSector U W ⟨g w, hg w w.2⟩ :=
  Prod.ext rfl (map_zero (f.restrict hf))

variable {f g} {f' : X ⊗[ℂ] X →ₗ[ℂ] Y ⊗[ℂ] Y} {g' : Y ⊗[ℂ] Y →ₗ[ℂ] X ⊗[ℂ] X}
  {ℓ : ℤ → Module.End ℂ X} {κ : ℤ → Module.End ℂ Y} {c : ℂ} (hf' : ∀ t ∈ U, f' t ∈ W)
  (hg' : ∀ t ∈ W, g' t ∈ U) {m : ℤ}

/-- The commutators with the operators on the first chirality. -/
theorem leftOp_mul_crossOp_sub (hU : ∀ m, ∀ t ∈ U, (ℓ m).rTensor X t ∈ U)
    (hW : ∀ m, ∀ t ∈ W, (κ m).rTensor Y t ∈ W)
    (h : ∀ t ∈ U, (κ m).rTensor Y (f t) - f ((ℓ m).rTensor X t) = c • f' t)
    (h' : ∀ t ∈ W, (ℓ m).rTensor X (g t) - g ((κ m).rTensor Y t) = c • g' t) :
    leftOp ℓ κ hU hW m * crossOp f g hf hg - crossOp f g hf hg * leftOp ℓ κ hU hW m =
      c • crossOp f' g' hf' hg' :=
  LinearMap.ext fun x => Prod.ext (Subtype.ext (h' x.2.1 x.2.2)) (Subtype.ext (h x.1.1 x.1.2))

/-- The commutators with the operators on the second chirality. -/
theorem rightOp_mul_crossOp_sub (hU : ∀ m, ∀ t ∈ U, (ℓ m).lTensor X t ∈ U)
    (hW : ∀ m, ∀ t ∈ W, (κ m).lTensor Y t ∈ W)
    (h : ∀ t ∈ U, (κ m).lTensor Y (f t) - f ((ℓ m).lTensor X t) = c • f' t)
    (h' : ∀ t ∈ W, (ℓ m).lTensor X (g t) - g ((κ m).lTensor Y t) = c • g' t) :
    rightOp ℓ κ hU hW m * crossOp f g hf hg - crossOp f g hf hg * rightOp ℓ κ hU hW m =
      c • crossOp f' g' hf' hg' :=
  LinearMap.ext fun x => Prod.ext (Subtype.ext (h' x.2.1 x.2.2)) (Subtype.ext (h x.1.1 x.1.2))

end Cross

end ComplementaryLemmas.SpinField
