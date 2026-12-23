/-
The Kirby colour of `C_A` at the slots of a closed braid.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.ColourSum
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.SlotTrace

/-!
# Colours of the components of a closed braid in `C_A`

An operator natural in the objects of `C_A` at the slots, with one weight at each component,
takes on the pipes, summed with the dimensions of `C`, `(tr ψ⁴) ^ m` times its surgery sum in
`C_A`.

## Main results

* `FieldTheoryResults.Orbifold.sum_prod_dim_smul_slotTrace_eq`: the identity.
* `FieldTheoryResults.Orbifold.slotTrace_id`: the trace with identity beads.
-/

open CategoryTheory MonoidalCategory DefectTQFT DefectTQFT.SpecialOrbifoldDatum TensorCat

universe v' u' w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- With identity beads the trace is that of the operator. -/
theorem slotTrace_id {𝒞 : Type u} [Category.{v} 𝒞] {E : Type u'} [Category.{v'} E] {V : Type*}
    {n m : ℕ} (π : Equiv.Perm (Fin n)) (F : (Fin n → 𝒞) ⥤ E)
    (R : ∀ W : Fin n → 𝒞, F.obj (fun s => W (π s)) ⟶ F.obj W) (tr : ∀ X : E, (X ⟶ X) → V)
    (comp : Fin n → Fin m) (base : Fin m → Fin n) (hπ : ∀ s, comp (π s) = comp s)
    (x : Fin m → 𝒞) :
    slotTrace π F R tr comp base hπ (fun j => ⟨x j, 𝟙 (x j)⟩) =
      tr _ (eqToHom (congrArg F.obj (funext fun s => congrArg x (hπ s).symm)) ≫
        R fun s => x (comp s)) := by
  have e : slotBeads π comp base hπ (fun j => (⟨x j, 𝟙 (x j)⟩ : Σ A : 𝒞, A ⟶ A)) =
      eqToHom (funext fun s => congrArg x (hπ s).symm) := by
    funext s
    simp only [slotBeads, ite_self, Category.id_comp, Functor.eqToHom_proj]
  rw [slotTrace, e, eqToHom_map]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [IsAlgClosed k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsIdempotentComplete C] [TensorCat.IsFusion k C]
  {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.rightRigidCategory

/-- **The Kirby colour at all components of a closed braid**: for an operator `R` natural in the
objects at the slots, a cyclic linear trace and objects `P a` representing `X ↦ (X.X ⟶ a)`. -/
theorem sum_prod_dim_smul_slotTrace_eq (hC : IsPremodular k θ) (hD : D.IsSimple)
    [Fintype (SimpleClass C)] [Fintype (SimpleClass D.CrossingObject)]
    (P : SimpleClass C → D.CrossingObject)
    (φ : ∀ a (X : D.CrossingObject), (X ⟶ P a) ≃ₗ[k] (X.X ⟶ a.out))
    (hφ : ∀ a (X Y : D.CrossingObject) (u : X ⟶ Y) (f : Y ⟶ P a),
      φ a X (u ≫ f) = u.1 ≫ φ a Y f)
    {E : Type u'} [Category.{v'} E] [Preadditive E] [Linear k E] {V : Type*} [AddCommGroup V]
    [Module k V] {n m : ℕ} (π : Equiv.Perm (Fin n)) (F : (Fin n → D.CrossingObject) ⥤ E)
    (R : ∀ W : Fin n → D.CrossingObject, F.obj (fun s => W (π s)) ⟶ F.obj W)
    (hR : ∀ {W W' : Fin n → D.CrossingObject} (g : W ⟶ W'),
      R W ≫ F.map g = F.map (X := fun s => W (π s)) (Y := fun s => W' (π s)) (fun s => g (π s)) ≫
        R W')
    (hFadd : ∀ (Z : D.CrossingObject) (g : Fin n → End Z) (s : Fin n) (a b : End Z),
      F.map (X := fun _ => Z) (Y := fun _ => Z) (Function.update g s (a + b)) =
        F.map (X := fun _ => Z) (Y := fun _ => Z) (Function.update g s a) +
          F.map (X := fun _ => Z) (Y := fun _ => Z) (Function.update g s b))
    (hFsmul : ∀ (Z : D.CrossingObject) (g : Fin n → End Z) (s : Fin n) (x : k) (a : End Z),
      F.map (X := fun _ => Z) (Y := fun _ => Z) (Function.update g s (x • a)) =
        x • F.map (X := fun _ => Z) (Y := fun _ => Z) (Function.update g s a))
    (tr : ∀ X : E, (X ⟶ X) → V)
    (htr : ∀ {X Y : E} (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))
    (htadd : ∀ (X : E) (a b : X ⟶ X), tr X (a + b) = tr X a + tr X b)
    (htsmul : ∀ (X : E) (x : k) (a : X ⟶ X), tr X (x • a) = x • tr X a)
    (comp : Fin n → Fin m) (base : Fin m → Fin n) (hπ : ∀ s, comp (π s) = comp s)
    (hbase : ∀ j, comp (base j) = j) (hcycle : ∀ s, π.SameCycle (base (comp s)) s) :
    ∑ col : Fin m → SimpleClass C, (∏ j, ribbonScalarDim k θ (col j).out) •
        slotTrace π F R tr comp base hπ (fun j => ⟨P (col j), weightEndo (φ (col j))⟩) =
      endScalar k (ribbonTrace θ (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom)) ^ m •
        ∑ x : Fin m → SimpleClass D.CrossingObject,
          (∏ j, ribbonScalarDim k (orbifoldTwist D) (x j).out) •
            slotTrace π F R tr comp base hπ fun j => ⟨(x j).out, 𝟙 (x j).out⟩ := by
  have := (CrossingObject.hasFiniteBiproducts_and_isIdempotentComplete (D := D)).1
  exact sum_prod_dim_smul_eq_psi_pow_smul hC hD P φ hφ (slotTrace π F R tr comp base hπ)
    (fun p c A a b =>
      slotTrace_update_add π F R tr comp base hπ hR htr hbase hcycle hFadd htadd p c A a b)
    (fun p c A x a =>
      slotTrace_update_smul π F R tr comp base hπ hR htr hbase hcycle hFsmul htsmul p c A x a)
    (slotTrace_update_comm π F R tr comp base hπ hR htr hbase hcycle)

end FieldTheoryResults.Orbifold

end
