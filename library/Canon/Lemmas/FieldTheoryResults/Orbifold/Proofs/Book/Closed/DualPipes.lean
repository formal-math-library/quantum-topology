/-
Pipes on isomorphic colours in surgery sums with operators on windows.
-/
import Canon.Lemmas.TensorCat.RibbonDualClass
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Closed.SurgerySum
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.MembersJoined
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Pipe.Adjunction

/-!
# Pipes on isomorphic colours

An isomorphism of colours gives one of their pipes, which carries the endomorphism of the weight.
So the weighted trace of a braid on pipes with operators at windows only depends on the classes of
the colours, and a sum over simple colours of the components may run over their duals.

## Main definitions

* `FieldTheoryResults.Orbifold.pipeMapIso`: the isomorphism of pipes.

## Main results

* `FieldTheoryResults.Orbifold.weightEndo_pipeMapIso`: it carries the endomorphism of the weight.
* `FieldTheoryResults.Orbifold.weightedTrace_braid_conj`: the trace of conjugate operators.
* `FieldTheoryResults.Orbifold.sum_dualPipes`: the sum over duals.
-/

open CategoryTheory MonoidalCategory DefectTQFT DefectTQFT.SpecialOrbifoldDatum TensorCat
open Braid (strandPerm)

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}
  [IsIdempotentComplete C]

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory

variable (D) in
/-- **Isomorphic colours have isomorphic pipes.** -/
def pipeMapIso {S S' : C} (e : S ≅ S') : pipeObject D S ≅ pipeObject D S' where
  hom := (pipeHomEquiv D S' _).symm (pipeHomEquiv D S _ (𝟙 _) ≫ e.hom)
  inv := (pipeHomEquiv D S _).symm (pipeHomEquiv D S' _ (𝟙 _) ≫ e.inv)
  hom_inv_id := (pipeHomEquiv D S _).injective <| by
    rw [pipeHomEquiv_naturality, LinearEquiv.apply_symm_apply, ← Category.assoc,
      ← pipeHomEquiv_naturality, Category.comp_id, LinearEquiv.apply_symm_apply, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  inv_hom_id := (pipeHomEquiv D S' _).injective <| by
    rw [pipeHomEquiv_naturality, LinearEquiv.apply_symm_apply, ← Category.assoc,
      ← pipeHomEquiv_naturality, Category.comp_id, LinearEquiv.apply_symm_apply, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]

/-- **An isomorphism of pipes carries the endomorphism of the weight.** -/
theorem weightEndo_pipeMapIso {S S' : C} (e : S ≅ S') :
    weightEndo (pipeHomEquiv D S) ≫ (pipeMapIso D e).hom =
      (pipeMapIso D e).hom ≫ weightEndo (pipeHomEquiv D S') := by
  refine (pipeHomEquiv D S' _).injective ?_
  rw [map_comp_weightEndo (pipeHomEquiv D S') (fun _ _ u f => pipeHomEquiv_naturality u f),
    pipeHomEquiv_naturality]
  simp only [pipeMapIso, LinearEquiv.apply_symm_apply]
  rw [← Category.assoc, ← pipeHomEquiv_naturality, Category.comp_id, weightEndo,
    LinearEquiv.apply_symm_apply, Category.assoc]

/-- **The weighted trace of a braid with beads and operators** does not change when the colours
and operators are conjugated. -/
theorem weightedTrace_braid_conj {n m : ℕ} (w : List (Fin (n - 1) × Bool))
    (comp : Fin n → Fin m) (base : Fin m → Fin n)
    (hπ : ∀ s, comp ((strandPerm w).symm s) = comp s) {A B : Fin m → D.CrossingObject}
    (u : ∀ j, A j ≅ B j) (h : ∀ j, A j ⟶ A j) (h' : ∀ j, B j ⟶ B j)
    (hh : ∀ j, h j ≫ (u j).hom = (u j).hom ≫ h' j)
    (O : slotsObj (fun s => A (comp s)) ⟶ slotsObj fun s => A (comp s))
    (O' : slotsObj (fun s => B (comp s)) ⟶ slotsObj fun s => B (comp s))
    (hO : O ≫ slotsMap (fun s => (u (comp s)).hom) =
      slotsMap (fun s => (u (comp s)).hom) ≫ O') :
    endScalar k (ribbonTrace θ ((slotsMap (slotBeads (strandPerm w).symm comp base hπ
          fun j => ⟨A j, h j⟩) ≫ slotBraid w (fun s => A (comp s)) ≫ O).1 ≫
        (slotsObj fun s => A (comp s)).weightSq)) =
      endScalar k (ribbonTrace θ ((slotsMap (slotBeads (strandPerm w).symm comp base hπ
          fun j => ⟨B j, h' j⟩) ≫ slotBraid w (fun s => B (comp s)) ≫ O').1 ≫
        (slotsObj fun s => B (comp s)).weightSq)) := by
  classical
  let U := slotsMap fun s => (u (comp s)).hom
  let U' := slotsMap fun s => (u (comp s)).inv
  have hid : U ≫ U' = 𝟙 _ := by
    simp only [U, U']
    rw [slotsMap_comp]
    simp [Iso.hom_inv_id, slotsMap_id]
  let L := slotsMap (slotBeads (strandPerm w).symm comp base hπ fun j => ⟨A j, h j⟩) ≫
    slotBraid w (fun s => A (comp s)) ≫ O
  let L' := slotsMap (slotBeads (strandPerm w).symm comp base hπ fun j => ⟨B j, h' j⟩) ≫
    slotBraid w (fun s => B (comp s)) ≫ O'
  have hbeads : slotsMap (slotBeads (strandPerm w).symm comp base hπ fun j => ⟨A j, h j⟩) ≫
      slotsMap (fun s => (u (comp ((strandPerm w).symm s))).hom) =
      U ≫ slotsMap (slotBeads (strandPerm w).symm comp base hπ fun j => ⟨B j, h' j⟩) := by
    simp only [U]
    rw [slotsMap_comp, slotsMap_comp]
    refine congrArg slotsMap (funext fun s => ?_)
    have key : ∀ {p q : Fin m} (e : p = q) (x : A p ⟶ A p) (y : B p ⟶ B p),
        x ≫ (u p).hom = (u p).hom ≫ y →
        (x ≫ eqToHom (congrArg A e)) ≫ (u q).hom =
          (u p).hom ≫ y ≫ eqToHom (congrArg B e) := fun {p q} e x y hxy => by
      subst e
      simpa using hxy
    by_cases hs : base (comp s) = s
    · simpa [slotBeads, hs] using key (hπ s).symm _ _ (hh (comp s))
    · simpa [slotBeads, hs] using key (hπ s).symm (𝟙 _) (𝟙 _) (by simp)
  have hL : L ≫ U = U ≫ L' := by
    simp only [L, L', Category.assoc, U]
    rw [hO, reassoc_of% slotBraid_naturality w (a := fun s => A (comp s))
      (a' := fun s => B (comp s)) fun s => (u (comp s)).hom]
    exact (reassoc_of% hbeads) _
  change endScalar k (ribbonTrace θ (L.1 ≫ _)) = endScalar k (ribbonTrace θ (L'.1 ≫ _))
  have hLU : L = U ≫ (L' ≫ U') := by rw [← Category.assoc, ← hL, Category.assoc, hid,
    Category.comp_id]
  have hU : U' ≫ U = 𝟙 _ := by
    simp only [U, U']
    rw [slotsMap_comp]
    simp [Iso.inv_hom_id, slotsMap_id]
  conv_lhs => rw [hLU]
  change endScalar k (ribbonTrace θ ((U.1 ≫ (L' ≫ U').1) ≫ _)) = _
  rw [Category.assoc, ribbonTrace_comm, Category.assoc, ← CrossingObject.weightSq_naturality,
    ← Category.assoc]
  change endScalar k (ribbonTrace θ (((L' ≫ U') ≫ U).1 ≫ _)) = _
  rw [Category.assoc, hU, Category.comp_id]

variable [IsMultifusion k C]

/-- **The surgery sums of operators on windows of pipes run over the duals of the colours**: when
for each colour of the windows the operator on the pipes of the duals is conjugate to that on the
pipes, the sums are equal. -/
theorem sum_dualPipes (hθ : TensorCat.IsRibbon θ) [Fintype (TensorCat.SimpleClass C)]
    (e : ∀ a : TensorCat.SimpleClass C, a.out ≅ ((SimpleClass.dual k a).outᘁ : C))
    {n m : ℕ} (w : List (Fin (n - 1) × Bool)) (comp : Fin n → Fin m) (base : Fin m → Fin n)
    (hπ : ∀ s, comp ((strandPerm w).symm s) = comp s) {r : ℕ} (a g m' : Fin r → ℕ)
    (h : ∀ i, m' i + g i + a i = n)
    (K : ∀ i (c : Fin (g i) → TensorCat.SimpleClass C),
      slotsObj (fun j => pipeObject D (c j).out) ⟶ slotsObj fun j => pipeObject D (c j).out)
    (K' : ∀ i (c : Fin (g i) → TensorCat.SimpleClass C),
      slotsObj (fun j => pipeObject D ((c j).outᘁ : C)) ⟶
        slotsObj fun j => pipeObject D ((c j).outᘁ : C))
    (hK : ∀ i c, K i c ≫ slotsMap (fun j => (pipeMapIso D (e (c j))).hom) =
      slotsMap (fun j => (pipeMapIso D (e (c j))).hom) ≫
        K' i fun j => SimpleClass.dual k (c j)) :
    ∑ col : Fin m → TensorCat.SimpleClass C, (∏ j, ribbonScalarDim k θ (col j).out) *
        endScalar k (ribbonTrace θ ((slotsMap (slotBeads (strandPerm w).symm comp base hπ
            fun j => ⟨pipeObject D (col j).out, weightEndo (pipeHomEquiv D (col j).out)⟩) ≫
          slotBraid w (fun s => pipeObject D (col (comp s)).out) ≫
          windowsOp a g m' h (fun s => pipeObject D (col (comp s)).out) fun i =>
            K i fun j => col (comp ⟨j + a i, by have := h i; omega⟩)).1 ≫
          (slotsObj fun s => pipeObject D (col (comp s)).out).weightSq)) =
      ∑ col : Fin m → TensorCat.SimpleClass C, (∏ j, ribbonScalarDim k θ (col j).out) *
        endScalar k (ribbonTrace θ ((slotsMap (slotBeads (strandPerm w).symm comp base hπ
            fun j => ⟨pipeObject D ((col j).outᘁ : C),
              weightEndo (pipeHomEquiv D ((col j).outᘁ : C))⟩) ≫
          slotBraid w (fun s => pipeObject D ((col (comp s)).outᘁ : C)) ≫
          windowsOp a g m' h (fun s => pipeObject D ((col (comp s)).outᘁ : C)) fun i =>
            K' i fun j => col (comp ⟨j + a i, by have := h i; omega⟩)).1 ≫
          (slotsObj fun s => pipeObject D ((col (comp s)).outᘁ : C)).weightSq)) := by
  refine Fintype.sum_equiv (Equiv.piCongrRight fun _ =>
    (SimpleClass.dual_involutive k (C := C)).toPerm) _ _ fun col => ?_
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun j _ =>
    congrArg (endScalar k) (hθ.ribbonDim_dual_out k (col j)).symm) ?_
  exact weightedTrace_braid_conj w comp base hπ (fun j => pipeMapIso D (e (col j))) _ _
    (fun j => weightEndo_pipeMapIso (e (col j))) _ _
    (windowsOp_natural a g m' h (W := fun s => pipeObject D (col (comp s)).out)
      (fun s => (pipeMapIso D (e (col (comp s)))).hom) _ _ fun i => hK i _)

end FieldTheoryResults.Orbifold

end
