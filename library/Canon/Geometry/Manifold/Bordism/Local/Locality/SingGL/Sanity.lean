import Canon.Geometry.Manifold.Bordism.Local.Locality.SingGL
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Logic.Equiv.Fin.Basic

noncomputable section

/-!
# Checks of simplicial sets with an action

A simplicial group acts on itself by left translation; on a constant simplicial group this action
moves simplices, and the equivariant maps between such actions are not all the maps. The equivariant
maps from this action to another one are the vertices of the latter.
-/

open CategoryTheory Opposite Simplicial
open SimplicialGroupAction

namespace SimplicialGroupAction.Sanity

/-- A simplicial group acting on itself by left translation. -/
def leftTranslation (G : SimplicialObject GrpCat.{0}) : SSetWithAction G where
  X := G ⋙ CategoryTheory.forget GrpCat.{0}
  smul n g x := g * (show G.obj n from x)
  one_smul n x := one_mul (show G.obj n from x)
  mul_smul n g h x := mul_assoc g h (show G.obj n from x)
  map_smul _ _ f g x := map_mul (G.map f).hom g x

/-- The constant simplicial group on the permutations of two points. -/
def swaps : SimplicialObject GrpCat.{0} :=
  (Functor.const SimplexCategoryᵒᵖ).obj (GrpCat.of (Equiv.Perm (Fin 2)))

/-- An equivariant map commutes with the actions. -/
theorem hom_comm {G : SimplicialObject GrpCat.{0}} {A B : SSetWithAction G}
    (φ : SSetWithAction.Hom A B) (n : SimplexCategoryᵒᵖ) (g : G.obj n) (x : A.X.obj n) :
    φ.hom.app n (A.smul n g x) = B.smul n g (φ.hom.app n x) :=
  φ.comm n g x

/-- Some action moves a simplex. -/
theorem exists_smul_ne : ∃ (G : SimplicialObject GrpCat.{0}) (A : SSetWithAction G)
    (n : SimplexCategoryᵒᵖ) (g : G.obj n) (x : A.X.obj n), A.smul n g x ≠ x :=
  ⟨swaps, leftTranslation swaps, op ⦋0⦌, Equiv.swap (0 : Fin 2) 1, (1 : Equiv.Perm (Fin 2)),
    fun h => absurd (congrArg (fun p : Equiv.Perm (Fin 2) => p 0)
      (show Equiv.swap (0 : Fin 2) 1 * 1 = 1 from h)) (by decide)⟩

/-- The simplicial operators carry the degenerate simplices on a vertex into each other. -/
theorem map_degenerate (X : SSet.{0}) (x : X.obj (op ⦋0⦌)) {n m : SimplexCategoryᵒᵖ}
    (f : n ⟶ m) :
    X.map f (X.map (SimplexCategory.isTerminalZero.from n.unop).op x) =
      X.map (SimplexCategory.isTerminalZero.from m.unop).op x := by
  rw [← Functor.map_comp_apply]
  exact congrArg (fun a => X.map a x)
    (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))

/-- The orbit map of a vertex: `g` goes to the degenerate simplex on the vertex, moved by `g`. -/
def orbitMap {G : SimplicialObject GrpCat.{0}} (A : SSetWithAction G) (x : A.X.obj (op ⦋0⦌)) :
    SSetWithAction.Hom (leftTranslation G) A where
  hom :=
    { app := fun n => ↾fun g : G.obj n =>
        A.smul n g (A.X.map (SimplexCategory.isTerminalZero.from n.unop).op x)
      naturality := fun n m f => by
        ext g
        exact (congrArg (A.smul m (G.map f (show G.obj n from g)))
          (map_degenerate A.X x f)).symm.trans (A.map_smul f g _).symm }
  comm n g h := A.mul_smul n g h _

/-- A vertex of a simplicial set with an action is the value at the unit of exactly one equivariant
map from the simplicial group. -/
theorem existsUnique_hom_leftTranslation (G : SimplicialObject GrpCat.{0}) (A : SSetWithAction G)
    (x : A.X.obj (op ⦋0⦌)) :
    ∃! φ : SSetWithAction.Hom (leftTranslation G) A,
      φ.hom.app (op ⦋0⦌) (1 : G.obj (op ⦋0⦌)) = x := by
  refine ⟨orbitMap A x, ?_, fun φ h => SSetWithAction.Hom.ext ?_⟩
  · refine (A.one_smul _ _).trans ?_
    exact (congrArg (fun a => A.X.map a x) (Quiver.Hom.unop_inj
      (SimplexCategory.isTerminalZero.hom_ext _ (𝟙 _)))).trans (Functor.map_id_apply A.X _ x)
  · ext n g
    have h₁ : φ.hom.app n (1 : G.obj n) =
        A.X.map (SimplexCategory.isTerminalZero.from n.unop).op x := by
      rw [← h]
      refine Eq.trans ?_ (NatTrans.naturality_apply φ.hom
        (SimplexCategory.isTerminalZero.from n.unop).op (1 : G.obj (op ⦋0⦌)))
      exact congrArg (φ.hom.app n)
        (map_one (G.map (SimplexCategory.isTerminalZero.from n.unop).op).hom).symm
    have h₂ := φ.comm n g (1 : G.obj n)
    exact (congrArg (φ.hom.app n) (mul_one (show G.obj n from g)).symm).trans
      (h₂.trans (congrArg (A.smul n g) h₁))

/-- Some equivariant map is not the identity: the translation from the right by a swap. -/
theorem exists_hom_ne_id : ∃ (G : SimplicialObject GrpCat.{0}) (A : SSetWithAction G) (φ : A ⟶ A),
    φ ≠ 𝟙 A := by
  refine ⟨swaps, leftTranslation swaps,
    orbitMap (leftTranslation swaps) (Equiv.swap (0 : Fin 2) 1), fun h => ?_⟩
  have h₁ : (1 : Equiv.Perm (Fin 2)) * Equiv.swap (0 : Fin 2) 1 = 1 :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg SSetWithAction.Hom.hom h) (op ⦋0⦌))
      (1 : Equiv.Perm (Fin 2))
  exact absurd (congrArg (fun p : Equiv.Perm (Fin 2) => p 0) h₁) (by decide)

/-- Every simplicial set carries an action that fixes all simplices, and all maps are equivariant
for these actions. -/
theorem exists_comp_forget_eq_id (G : SimplicialObject GrpCat.{0}) :
    ∃ T : SSet.{0} ⥤ SSetWithAction G, T ⋙ SSetWithAction.forget = 𝟭 SSet.{0} :=
  ⟨{ obj X := ⟨X, fun _ _ x => x, fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
     map f := ⟨f, fun _ _ _ => rfl⟩ }, rfl⟩

/-- A map of simplicial sets need not be equivariant. -/
theorem exists_not_equivariant : ∃ (G : SimplicialObject GrpCat.{0}) (A : SSetWithAction G)
    (f : A.X ⟶ A.X), ∀ φ : A ⟶ A, SSetWithAction.forget.map φ ≠ f := by
  refine ⟨swaps, leftTranslation swaps,
    { app := fun _ => ↾fun _ => (1 : Equiv.Perm (Fin 2)) }, fun φ h => ?_⟩
  have h₀ := fun x : Equiv.Perm (Fin 2) =>
    ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) x
  have hc := φ.comm (op ⦋0⦌) (Equiv.swap (0 : Fin 2) 1) (1 : Equiv.Perm (Fin 2))
  change φ.hom.app (op ⦋0⦌) _ = _ at hc
  have e : Equiv.swap (0 : Fin 2) 1 * (1 : Equiv.Perm (Fin 2)) = 1 :=
    ((congrArg (fun y : Equiv.Perm (Fin 2) => Equiv.swap (0 : Fin 2) 1 * y) (h₀ 1)).symm.trans
      hc.symm).trans (h₀ _)
  exact absurd (congrArg (fun p : Equiv.Perm (Fin 2) => p 0) e) (by decide)

/-- Equivariant maps are determined by their maps of simplicial sets. -/
theorem forget_faithful (G : SimplicialObject GrpCat.{0}) :
    (SSetWithAction.forget (G := G)).Faithful :=
  ⟨fun h => SSetWithAction.Hom.ext h⟩

/-- Each element acts by a bijection. -/
theorem smul_bijective (G : SimplicialObject GrpCat.{0}) (A : SSetWithAction G)
    (n : SimplexCategoryᵒᵖ) (g : G.obj n) : Function.Bijective (A.smul n g) :=
  Function.bijective_iff_has_inverse.2 ⟨A.smul n g⁻¹,
    fun x => by rw [← A.mul_smul, inv_mul_cancel, A.one_smul],
    fun x => by rw [← A.mul_smul, mul_inv_cancel, A.one_smul]⟩

/-- Every simplicial group acts freely and transitively on a copy of itself, from the left. -/
theorem exists_regular (G : SimplicialObject GrpCat.{0}) :
    ∃ (A : SSetWithAction G) (e : ∀ n, A.X.obj n ≃ G.obj n),
      ∀ (n : SimplexCategoryᵒᵖ) (g : G.obj n) (x : A.X.obj n),
        e n (A.smul n g x) = g * e n x :=
  ⟨leftTranslation G, fun _ => Equiv.refl _, fun _ _ _ => rfl⟩

/-- Simplicial operators carry orbits into orbits. -/
theorem map_mem_orbit (G : SimplicialObject GrpCat.{0}) (A : SSetWithAction G)
    (n m : SimplexCategoryᵒᵖ) (f : n ⟶ m) (g : G.obj n) (x : A.X.obj n) :
    ∃ h : G.obj m, A.smul m h (A.X.map f x) = A.X.map f (A.smul n g x) :=
  ⟨G.map f g, (A.map_smul f g x).symm⟩

/-- An equivariant map carries fixed simplices to fixed simplices. -/
theorem map_fixed (G : SimplicialObject GrpCat.{0}) (A B : SSetWithAction G)
    (φ : SSetWithAction.Hom A B) (n : SimplexCategoryᵒᵖ) (x : A.X.obj n)
    (hx : ∀ g : G.obj n, A.smul n g x = x) (g : G.obj n) :
    B.smul n g (φ.hom.app n x) = φ.hom.app n x := by
  rw [← φ.comm, hx]

end SimplicialGroupAction.Sanity

end
