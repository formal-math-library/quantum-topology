import Canon.DerivedGeometry.HomotopyClasses
import Canon.Lemmas.InfinityCat.MapEdges

/-!
# Components and classes of maps

The connected components of a Kan complex are an invariant that preserves products; constant maps
send them to classes of maps, and evaluation at a vertex sends classes of maps back to them.

## Main definitions

* `DerivedGeometry.constantClasses K`: the classes of constant maps from `K`.
* `DerivedGeometry.evaluateClasses v`: evaluation of classes at a vertex.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry

/-- Connected components take contractible spaces to points and homotopy products to products. -/
theorem isProductInvariant_componentsFunctor :
    IsProductInvariant componentsFunctor.{u} :=
  ⟨isConstantOnEdges_componentsFunctor, fun _ h => nonempty_unique_π₀ h,
    fun _ _ _ _ _ h => bijective_mapπ₀_pair h⟩

variable (K : SSet.{u})

/-- The class of the constant map at a component. -/
def constantClass {X : SSet.{u}} : π₀ X → π₀ (sHom K X) :=
  π₀.lift (fun x => classOf K (SSet.const x)) fun x y e => by
    refine classOf_eq_of_homotopy K (X := X)
      ({ h := snd K Δ[1] ≫ yonedaEquiv.symm e.edge, h₀ := ?_, h₁ := ?_, rel := ?_ } :
        SSet.Homotopy (SSet.const x) (SSet.const y))
    · rw [ι₀_snd_assoc]
      simp only [SSet.const_comp]
      refine congrArg SSet.const ((congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => X.map θ.op e.edge) ?_).trans e.src_eq)
      ext i
      fin_cases i
      rfl
    · rw [ι₁_snd_assoc]
      simp only [SSet.const_comp]
      refine congrArg SSet.const ((congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => X.map θ.op e.edge) ?_).trans e.tgt_eq)
      ext i
      fin_cases i
      rfl
    · ext ⟨⟨n⟩⟩ ⟨⟨x, hx⟩, _⟩
      exact hx.elim

theorem constantClass_map {X Y : SSet.{u}} (f : X ⟶ Y) (c : π₀ X) :
    constantClass K (mapπ₀ f c) = classMap K f (constantClass K c) := by
  induction c using π₀.rec with
  | mk x =>
    exact ((classMap_classOf K f (SSet.const x)).trans
      (congrArg (classOf K) (SSet.const_comp x f))).symm

/-- Classes of constant maps, naturally in the Kan complex. -/
def constantClasses : componentsFunctor.{u} ⟶ homotopyClassesFunctor K where
  app X := ↾(constantClass K (X := X.obj))
  naturality X Y f := by
    ext c
    exact constantClass_map K f.hom c

variable {K} (v : K _⦋0⦌)

/-- The component of the value at `v` of a class of maps. -/
def evaluateClass {X : SSet.{u}} : π₀ (sHom K X) → π₀ X :=
  π₀.lift (fun w => π₀.mk (((homEquiv' K X).symm w).app _ v)) fun a b e => by
    obtain ⟨h, hh⟩ := exists_mapEdge e.edge
    have h₀ : ι₀ ≫ h = (homEquiv' K X).symm a :=
      (homEquiv' K X).eq_symm_apply.2
        ((δ_one_mapEdge h).symm.trans ((congrArg _ hh).trans e.src_eq))
    have h₁ : ι₁ ≫ h = (homEquiv' K X).symm b :=
      (homEquiv' K X).eq_symm_apply.2
        ((δ_zero_mapEdge h).symm.trans ((congrArg _ hh).trans e.tgt_eq))
    have hr := mapπ₀_eq_of_homotopy
      ({ h := h, h₀ := h₀, h₁ := h₁, rel := by ext ⟨⟨n⟩⟩ ⟨⟨x, hx⟩, _⟩; exact hx.elim } :
        SSet.Homotopy ((homEquiv' K X).symm a) ((homEquiv' K X).symm b)) (π₀.mk v)
    exact hr

theorem evaluateClass_classOf {X : SSet.{u}} (g : K ⟶ X) :
    evaluateClass v (classOf K g) = π₀.mk (g.app _ v) :=
  congrArg (fun t : K ⟶ X => π₀.mk (t.app (op ⦋0⦌) v)) ((homEquiv' K X).symm_apply_apply g)

/-- Evaluation of classes at a vertex, naturally in the Kan complex. -/
def evaluateClasses : homotopyClassesFunctor K ⟶ componentsFunctor.{u} where
  app X := ↾(evaluateClass v (X := X.obj))
  naturality X Y f := by
    ext c
    obtain ⟨g, rfl⟩ := classOf_surjective K c
    exact (congrArg (evaluateClass v) (classMap_classOf K f.hom g)).trans
      ((evaluateClass_classOf v _).trans (congrArg (mapπ₀ f.hom) (evaluateClass_classOf v g)).symm)

end DerivedGeometry

end
