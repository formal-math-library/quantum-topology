/-
Homotopic maps conjugate the classes of edges.
-/
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.SameComponent

/-!
# Edges of homotopic maps of diagrams

Two maps in one component of the maps into an injectively fibrant symmetric monoidal Segal space
give to every edge conjugate classes, by isomorphisms which only depend on its ends.

## Main results

* `FusionFieldTheory.Boundary.isIso_pathHom`: paths of objects give isomorphisms.
* `FusionFieldTheory.Boundary.exists_conj_of_π₀_eq`: the conjugation.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionOne
open Canon (mapSpace)

noncomputable section

namespace FusionFieldTheory.Boundary

section Paths

variable {X : NUpleSimplicialSpace.{0} 1} [SSet.KanComplex (X.zeroSlice _⦋1⦌)]
  [SSet.KanComplex (X.zeroSlice _⦋2⦌)]
  [SSet.KanComplex (X.zeroSlice _⦋0⦌ ⊗ X.zeroSlice _⦋0⦌)]
  [SSet.KanComplex (X.zeroSlice _⦋0⦌ ⊗ (X.zeroSlice _⦋0⦌ ⊗ X.zeroSlice _⦋0⦌))]

/-- Paths of objects give isomorphisms. -/
theorem isIso_pathHom (hX : IsSegalSpace X.zeroSlice) {x y : X.Obj}
    (p : Δ[1] ⟶ X.zeroSlice _⦋0⦌) (h₀ : intervalVertex 0 ≫ p = SSet.const (X.objZero x))
    (h₁ : intervalVertex 1 ≫ p = SSet.const (X.objZero y)) : IsIso (pathHom p h₀ h₁) := by
  have hr := pathHom_comp_classHom hX p (SSet.const (X.objZero x)) h₀ h₁ (SSet.comp_const _ _)
    (SSet.comp_const _ _) (SSet.π₀.mk (mapSpace.idPoint X.zeroSlice (X.objZero x)))
  rw [pathHom_const, classHom_idPoint, Category.comp_id] at hr
  let E := mapSpace.pathEquiv X.zeroSlice (SSet.const (X.objZero y)) p (SSet.comp_const _ _)
    (SSet.comp_const _ _) h₀ h₁
  let u := E.symm (SSet.π₀.mk (mapSpace.idPoint X.zeroSlice (X.objZero y)))
  have hl := pathHom_comp_classHom hX (SSet.const (X.objZero y)) p (SSet.comp_const _ _)
    (SSet.comp_const _ _) h₀ h₁ u
  rw [pathHom_const, Category.id_comp] at hl
  change classHom (E u) = _ at hl
  rw [Equiv.apply_symm_apply, classHom_idPoint] at hl
  refine ⟨_, hr, ?_⟩
  have e : classHom u = _ := (Category.comp_id _).symm.trans
    ((congrArg (classHom u ≫ ·) hr.symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) hl.symm).trans (Category.id_comp _))))
  rw [← e]
  exact hl.symm

end Paths

variable {D T : Diagram}

/-- **Homotopic maps give conjugate classes to edges**, by isomorphisms which only depend on the
ends. -/
theorem exists_conj_of_π₀_eq (hT : Canon.IsInjectivelyFibrant T)
    (hG : IsSymmetricMonoidal (levelsOf T)) (m : SegalGamma) {g g' : D ⟶ T}
    (e : SSet.π₀.mk (mapSpace.ofHom g) = SSet.π₀.mk (mapSpace.ofHom g')) :
    ∃ P : ∀ x : ((levelsOf D).obj m).Obj,
        hoCat.mk (objMap ((Functor.curry.map g).app m) x) ≅
          hoCat.mk (objMap ((Functor.curry.map g').app m) x),
      ∀ (a : ((((levelsOf D).obj m).zeroSlice) _⦋1⦌) _⦋0⦌) {x y : ((levelsOf D).obj m).Obj}
        (_ : edgeSource ((levelsOf D).obj m).zeroSlice a = ((levelsOf D).obj m).objZero x)
        (_ : edgeTarget ((levelsOf D).obj m).zeroSlice a = ((levelsOf D).obj m).objZero y)
        {hs ht hs' ht'},
        hoCat.homOfEdge (X := (levelsOf T).obj m)
            (((Bridge.zeroSliceMap ((Functor.curry.map g).app m)).app (op ⦋1⦌)).app (op ⦋0⦌) a)
            hs ht ≫ (P y).hom =
          (P x).hom ≫ hoCat.homOfEdge (X := (levelsOf T).obj m)
            (((Bridge.zeroSliceMap ((Functor.curry.map g').app m)).app (op ⦋1⦌)).app (op ⦋0⦌) a)
            hs' ht' := by
  obtain ⟨H, h₀, h₁⟩ := mapSpace.exists_homotopy_of_π₀_eq hT e
  let X := (levelsOf T).obj m
  have (n : ℕ) : SSet.KanComplex (X.zeroSlice _⦋n⦌) := kanComplex_zeroSlice_levelsOf hT m n
  have hX : IsSegalSpace X.zeroSlice := by
    rw [← slice_first_eq_zeroSlice]
    exact (hG.1 m).1 0 _
  have := kanComplex_tensor (X.zeroSlice _⦋0⦌) (X.zeroSlice _⦋0⦌)
  have := kanComplex_tensor (X.zeroSlice _⦋0⦌) (X.zeroSlice _⦋0⦌ ⊗ X.zeroSlice _⦋0⦌)
  have ends : ∀ {d : Index} (c : (D.obj d) _⦋0⦌),
      intervalVertex 0 ≫ lift (SSet.const c) (𝟙 _) ≫ H.app d =
          SSet.const ((g.app d).app (op ⦋0⦌) c) ∧
        intervalVertex 1 ≫ lift (SSet.const c) (𝟙 _) ≫ H.app d =
          SSet.const ((g'.app d).app (op ⦋0⦌) c) := fun {d} c ↦ by
    refine ⟨?_, ?_⟩
    · rw [← SSet.const_comp, ← h₀ d, ← Category.assoc, ← Category.assoc, comp_lift]
      refine congrArg (· ≫ H.app d) ?_
      rw [SSet.comp_const, Category.comp_id]
      exact SSet.hom_ext fun n ↦ by ext x; rfl
    · rw [← SSet.const_comp, ← h₁ d, ← Category.assoc, ← Category.assoc, comp_lift]
      refine congrArg (· ≫ H.app d) ?_
      rw [SSet.comp_const, Category.comp_id]
      exact SSet.hom_ext fun n ↦ by ext x; rfl
  let p (x : ((levelsOf D).obj m).Obj) : Δ[1] ⟶ X.zeroSlice _⦋0⦌ :=
    lift (SSet.const (((levelsOf D).obj m).objZero x)) (𝟙 _) ≫ H.app _
  have hp₀ : ∀ x, intervalVertex 0 ≫ p x =
      SSet.const (X.objZero (objMap ((Functor.curry.map g).app m) x)) := fun x ↦
    (ends _).1.trans (congrArg SSet.const (app_objZero ((Functor.curry.map g).app m) x))
  have hp₁ : ∀ x, intervalVertex 1 ≫ p x =
      SSet.const (X.objZero (objMap ((Functor.curry.map g').app m) x)) := fun x ↦
    (ends _).2.trans (congrArg SSet.const (app_objZero ((Functor.curry.map g').app m) x))
  refine ⟨fun x ↦ @asIso _ _ _ _ _ (isIso_pathHom hX (p x) (hp₀ x) (hp₁ x)), ?_⟩
  intro a x y hx hy hs ht hs' ht'
  let u (i : Fin 2) : ((m, op ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))) : Index) ⟶
      (m, op ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))) :=
    (𝟙 m, ((consFunctor 0).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ i, 𝟙 (zeroIndex 0)) :
      ((⦋0⦌, zeroIndex 0) : SimplexCategory × (Fin 0 → SimplexCategory)) ⟶
        (⦋1⦌, zeroIndex 0))).op)
  have nat : ∀ i : Fin 2,
      (lift (SSet.const a) (𝟙 _) ≫ H.app _) ≫ T.map (u i) =
        lift (SSet.const ((D.map (u i)).app (op ⦋0⦌) a)) (𝟙 _) ≫ H.app _ := fun i ↦ by
    refine (Category.assoc _ _ _).trans ((congrArg (lift (SSet.const a) (𝟙 _) ≫ ·)
      (H.naturality (u i)).symm).trans ((Category.assoc _ _ _).symm.trans ?_))
    refine congrArg (· ≫ H.app _) ?_
    change lift (SSet.const a) (𝟙 _) ≫ (D.map (u i) ⊗ₘ 𝟙 _) = _
    exact (lift_map _ _ _ _).trans (congrArg₂ lift (SSet.const_comp _ _) (Category.comp_id _))
  refine homOfEdge_comp_pathHom hX
    (lift (SSet.const a) (𝟙 _) ≫ H.app _) (ends a).1 (ends a).2 hs ht hs' ht' (p x) (p y) ?_ ?_
    (hp₀ x) (hp₁ x) (hp₀ y) (hp₁ y)
  · exact ((nat 0).trans (congrArg (fun c ↦ lift (SSet.const c) (𝟙 _) ≫ H.app _) hx)).symm
  · exact ((nat 1).trans (congrArg (fun c ↦ lift (SSet.const c) (𝟙 _) ≫ H.app _) hy)).symm

end FusionFieldTheory.Boundary
