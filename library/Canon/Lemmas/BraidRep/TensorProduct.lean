/-
The braid group action on tensor powers of a tensor product of two objects.
-/
import Canon.Lemmas.BraidRep.Basic

/-!
# The braid group action on tensor powers of a tensor product

In a braided monoidal category the tensor power `(U ⊗ V)^{⊗n}` is isomorphic to
`U^{⊗n} ⊗ V^{⊗n}`: the factors `V` are moved to the right, each crossing the factors `U` to its
right.  When the double braiding of `U` and `V` is the identity, this isomorphism intertwines the
action of the braid group on `(U ⊗ V)^{⊗n}` with the tensor product of its actions on `U^{⊗n}`
and on `V^{⊗n}`.

## Main definitions and results

* `BraidRep.tensorPowTensorIso`: the isomorphism `(U ⊗ V)^{⊗n} ≅ U^{⊗n} ⊗ V^{⊗n}`.
* `BraidRep.braiding_comp_tensorμ`: the braiding of `U ⊗ V` with itself is the tensor product
  of the braidings of `U` and of `V` with themselves, when `U` and `V` have trivial double
  braiding.
* `BraidRep.rep_tensor_of_monodromy_eq_id`: the action of a braid on `(U ⊗ V)^{⊗n}` is the
  tensor product of its actions on `U^{⊗n}` and on `V^{⊗n}`.
-/

namespace BraidRep

open CategoryTheory MonoidalCategory

universe v₁ u₁

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]

/-- The isomorphism `(U ⊗ V)^{⊗n} ≅ U^{⊗n} ⊗ V^{⊗n}` that moves the factors `V` to the right,
each `V` crossing over the factors `U` to its right. -/
def tensorPowTensorIso (U V : C) : (n : ℕ) → (tensorPow (U ⊗ V) n ≅ tensorPow U n ⊗ tensorPow V n)
  | 0 => (λ_ (𝟙_ C)).symm
  | n + 1 => whiskerLeftIso (U ⊗ V) (tensorPowTensorIso U V n) ≪≫
      { hom := tensorμ U V (tensorPow U n) (tensorPow V n)
        inv := tensorδ U V (tensorPow U n) (tensorPow V n)
        hom_inv_id := tensorμ_tensorδ _ _ _ _
        inv_hom_id := tensorδ_tensorμ _ _ _ _ }

/-- If the double braiding of `U` and `V` is the identity, the braiding of `U ⊗ V` with itself
is, after the middle factors are exchanged, the tensor product of the braidings of `U` and of `V`
with themselves. -/
theorem braiding_comp_tensorμ (U V : C) (h : (β_ U V).hom ≫ (β_ V U).hom = 𝟙 (U ⊗ V)) :
    (β_ (U ⊗ V) (U ⊗ V)).hom ≫ tensorμ U V U V =
      tensorμ U V U V ≫ ((β_ U U).hom ⊗ₘ (β_ V V).hom) := by
  dsimp only [tensorμ]
  rw [BraidedCategory.braiding_tensor_right_hom, BraidedCategory.braiding_tensor_left_hom,
    BraidedCategory.braiding_tensor_left_hom]
  calc
    _ = 𝟙 _ ⊗≫ U ◁ (β_ V U).hom ▷ V ⊗≫ (β_ U U).hom ▷ V ▷ V ⊗≫ U ◁ U ◁ (β_ V V).hom ⊗≫
          U ◁ ((β_ U V).hom ≫ (β_ V U).hom) ▷ V ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [h, tensorHom_def]; monoidal

/-- The two exchanges of factors that carry `(U ⊗ V) ⊗ ((U ⊗ V) ⊗ (A ⊗ B))` to
`(U ⊗ (U ⊗ A)) ⊗ (V ⊗ (V ⊗ B))`, written with the first two factors `U ⊗ V` exchanged first. -/
private theorem whiskerLeft_tensorμ_comp_tensorμ (U V A B : C) :
    (U ⊗ V) ◁ tensorμ U V A B ≫ tensorμ U V (U ⊗ A) (V ⊗ B) =
      (α_ (U ⊗ V) (U ⊗ V) (A ⊗ B)).inv ≫ tensorμ U V U V ▷ (A ⊗ B) ≫
        tensorμ (U ⊗ U) (V ⊗ V) A B ≫ ((α_ U U A).hom ⊗ₘ (α_ V V B).hom) := by
  rw [tensor_associativity, Iso.inv_hom_id_assoc]

/-- If the double braiding of `U` and `V` is the identity, the braiding of the first two factors
of `(U ⊗ V) ⊗ ((U ⊗ V) ⊗ (A ⊗ B))` becomes, after the factors are sorted, the tensor product of
the braidings of the first two factors of `U ⊗ (U ⊗ A)` and of `V ⊗ (V ⊗ B)`. -/
theorem braidFirst_tensor_comp_tensorμ (U V A B : C)
    (h : (β_ U V).hom ≫ (β_ V U).hom = 𝟙 (U ⊗ V)) :
    (braidFirst (U ⊗ V) (A ⊗ B)).hom ≫ (U ⊗ V) ◁ tensorμ U V A B ≫
        tensorμ U V (U ⊗ A) (V ⊗ B) =
      ((U ⊗ V) ◁ tensorμ U V A B ≫ tensorμ U V (U ⊗ A) (V ⊗ B)) ≫
        ((braidFirst U A).hom ⊗ₘ (braidFirst V B).hom) := by
  rw [whiskerLeft_tensorμ_comp_tensorμ, braidFirst_hom, braidFirst_hom, braidFirst_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← comp_whiskerRight_assoc, braiding_comp_tensorμ U V h, comp_whiskerRight_assoc,
    tensorμ_natural_left_assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
    Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc]

/-- If the double braiding of `U` and `V` is the identity, the isomorphism
`(U ⊗ V)^{⊗(n+1)} ≅ U^{⊗(n+1)} ⊗ V^{⊗(n+1)}` carries each generator of the braid action on the
powers of `U ⊗ V` to the tensor product of the corresponding generators for `U` and for `V`. -/
theorem tensorPowTensorIso_gen (U V : C) (h : (β_ U V).hom ≫ (β_ V U).hom = 𝟙 (U ⊗ V)) :
    ∀ (n : ℕ) (i : Fin n),
      (gen (U ⊗ V) n i).hom ≫ (tensorPowTensorIso U V (n + 1)).hom =
        (tensorPowTensorIso U V (n + 1)).hom ≫ ((gen U n i).hom ⊗ₘ (gen V n i).hom)
  | 0, i => i.elim0
  | n + 1, i => by
    induction i using Fin.cases with
    | zero =>
      change (braidFirst (U ⊗ V) (tensorPow (U ⊗ V) n)).hom ≫
          (U ⊗ V) ◁ ((U ⊗ V) ◁ (tensorPowTensorIso U V n).hom ≫
            tensorμ U V (tensorPow U n) (tensorPow V n)) ≫
          tensorμ U V (U ⊗ tensorPow U n) (V ⊗ tensorPow V n) =
        ((U ⊗ V) ◁ ((U ⊗ V) ◁ (tensorPowTensorIso U V n).hom ≫
            tensorμ U V (tensorPow U n) (tensorPow V n)) ≫
          tensorμ U V (U ⊗ tensorPow U n) (V ⊗ tensorPow V n)) ≫
          ((braidFirst U (tensorPow U n)).hom ⊗ₘ (braidFirst V (tensorPow V n)).hom)
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, braidFirst_naturality_assoc,
        braidFirst_tensor_comp_tensorμ U V _ _ h]
      simp only [Category.assoc]
    | succ j =>
      change (U ⊗ V) ◁ (gen (U ⊗ V) n j).hom ≫
          (U ⊗ V) ◁ (tensorPowTensorIso U V (n + 1)).hom ≫
          tensorμ U V (tensorPow U (n + 1)) (tensorPow V (n + 1)) =
        ((U ⊗ V) ◁ (tensorPowTensorIso U V (n + 1)).hom ≫
          tensorμ U V (tensorPow U (n + 1)) (tensorPow V (n + 1))) ≫
          (U ◁ (gen U n j).hom ⊗ₘ V ◁ (gen V n j).hom)
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, tensorPowTensorIso_gen U V h n j,
        MonoidalCategory.whiskerLeft_comp_assoc, tensorμ_natural_right, Category.assoc]

/-- **The braid group acts on the tensor powers of `U ⊗ V` by the tensor product of its actions
on the tensor powers of `U` and of `V`**, if the double braiding of `U` and `V` is the
identity. -/
theorem rep_tensor_of_monodromy_eq_id (U V : C) (h : (β_ U V).hom ≫ (β_ V U).hom = 𝟙 (U ⊗ V))
    (n : ℕ) (b : Braid.BraidGroup n) :
    (rep (U ⊗ V) n b).hom ≫ (tensorPowTensorIso U V n).hom =
      (tensorPowTensorIso U V n).hom ≫ ((rep U n b).hom ⊗ₘ (rep V n b).hom) := by
  let S : Subgroup (Braid.BraidGroup n) :=
    { carrier := {b | (rep (U ⊗ V) n b).hom ≫ (tensorPowTensorIso U V n).hom =
        (tensorPowTensorIso U V n).hom ≫ ((rep U n b).hom ⊗ₘ (rep V n b).hom)}
      one_mem' := by
        change (rep (U ⊗ V) n 1).hom ≫ (tensorPowTensorIso U V n).hom =
          (tensorPowTensorIso U V n).hom ≫ ((rep U n 1).hom ⊗ₘ (rep V n 1).hom)
        rw [map_one, map_one, map_one]
        change 𝟙 _ ≫ (tensorPowTensorIso U V n).hom =
          (tensorPowTensorIso U V n).hom ≫ (𝟙 _ ⊗ₘ 𝟙 _)
        rw [Category.id_comp, id_tensorHom_id, Category.comp_id]
      mul_mem' := by
        intro b c hb hc
        have hb' : (rep (U ⊗ V) n b).hom ≫ (tensorPowTensorIso U V n).hom =
          (tensorPowTensorIso U V n).hom ≫ ((rep U n b).hom ⊗ₘ (rep V n b).hom) := hb
        have hc' : (rep (U ⊗ V) n c).hom ≫ (tensorPowTensorIso U V n).hom =
          (tensorPowTensorIso U V n).hom ≫ ((rep U n c).hom ⊗ₘ (rep V n c).hom) := hc
        change (rep (U ⊗ V) n (b * c)).hom ≫ (tensorPowTensorIso U V n).hom =
          (tensorPowTensorIso U V n).hom ≫ ((rep U n (b * c)).hom ⊗ₘ (rep V n (b * c)).hom)
        rw [map_mul, map_mul, map_mul]
        change ((rep (U ⊗ V) n c).hom ≫ (rep (U ⊗ V) n b).hom) ≫ (tensorPowTensorIso U V n).hom =
          (tensorPowTensorIso U V n).hom ≫
            (((rep U n c).hom ≫ (rep U n b).hom) ⊗ₘ ((rep V n c).hom ≫ (rep V n b).hom))
        rw [Category.assoc, hb', ← Category.assoc, hc', Category.assoc,
          tensorHom_comp_tensorHom]
      inv_mem' := by
        intro b hb
        have hb' : (rep (U ⊗ V) n b).hom ≫ (tensorPowTensorIso U V n).hom =
          (tensorPowTensorIso U V n).hom ≫ ((rep U n b).hom ⊗ₘ (rep V n b).hom) := hb
        change (rep (U ⊗ V) n b⁻¹).hom ≫ (tensorPowTensorIso U V n).hom =
          (tensorPowTensorIso U V n).hom ≫ ((rep U n b⁻¹).hom ⊗ₘ (rep V n b⁻¹).hom)
        rw [map_inv, map_inv, map_inv]
        exact inv_comp_eq_comp_inv (rep (U ⊗ V) n b) (rep U n b ⊗ᵢ rep V n b) _ hb' }
  have hS : S = ⊤ := by
    rw [eq_top_iff, ← Braid.BraidGroup.closure_range_σ n, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    cases n with
    | zero => exact i.elim0
    | succ n =>
      change (rep (U ⊗ V) (n + 1) (Braid.BraidGroup.σ (n := n + 1) i)).hom ≫
          (tensorPowTensorIso U V (n + 1)).hom =
        (tensorPowTensorIso U V (n + 1)).hom ≫
          ((rep U (n + 1) (Braid.BraidGroup.σ (n := n + 1) i)).hom ⊗ₘ
            (rep V (n + 1) (Braid.BraidGroup.σ (n := n + 1) i)).hom)
      rw [rep_σ (U ⊗ V) n i, rep_σ U n i, rep_σ V n i]
      exact tensorPowTensorIso_gen U V h n i
  have hb : b ∈ S := hS ▸ Subgroup.mem_top b
  exact hb

end BraidRep
