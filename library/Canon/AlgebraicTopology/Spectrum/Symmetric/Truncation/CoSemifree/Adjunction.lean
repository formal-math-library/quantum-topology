import Canon.AlgebraicTopology.Spectrum.Symmetric.Truncation.CoSemifree
import Mathlib.CategoryTheory.Adjunction.Unique


open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial

universe u

namespace SSet.SymmetricSpectrum

theorem eqToHom_iterStructureMap_of_eq_zero (X : SSet.SymmetricSpectrum.{u}) (n : ℕ)
    (j : SimplexCategoryᵒᵖ) (x : (X.X n).obj j) : ∀ (p : ℕ), p = 0 →
    ∀ (e : X.X (n + p) = X.X n) (v : Fin p → (Δ[1] : SSet.{u}).obj j),
    (eqToHom e).app j (iterStructureMap X.σ n j p x v) = x := by
  intro p hp e v
  subst hp
  rfl

theorem coSemifreeLevel_eqToHom_apply (m : ℕ)
    (L : Under (𝟙_ (Action SSet.{u} (Equiv.Perm (Fin m))))) (i i' : SimplexCategoryᵒᵖ) :
    ∀ (n' : ℕ) (e : n' = m) (z : (coSemifreeLevel m L n').obj i)
    (y : (SSet.stdSimplex.obj i.unop : SSet.{u}).obj i') (w : (sphereCube.{u} (m - m)).obj i')
    (w' : (sphereCube.{u} (m - n')).obj i'),
    (((eqToHom (congrArg (coSemifreeLevel m L) e)).app i z) ⟨le_refl m⟩).1.app i' (y, w) =
      (z ⟨e.le⟩).1.app i' (y, w') := by
  intro n' e
  subst e
  intro z y w w'
  exact congrArg (fun v => (z ⟨le_refl _⟩).1.app i' (y, v))
    (funext fun c => (Fin.cast (Nat.sub_self _) c).elim0)

theorem stdSimplex_objEquiv_yonedaEquiv_id (n : SimplexCategory) :
    SSet.stdSimplex.objEquiv (SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.obj n : SSet.{u}))) = 𝟙 n :=
  rfl

theorem stdSimplex_map_objEquiv_id {i j : SimplexCategoryᵒᵖ}
    (y : (SSet.stdSimplex.obj j.unop : SSet.{u}).obj i) :
    (SSet.stdSimplex.map (SSet.stdSimplex.objEquiv y)).app i
      (SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.obj i.unop))) = y :=
  (SSet.yonedaEquiv_comp (𝟙 _) (SSet.stdSimplex.map (SSet.stdSimplex.objEquiv y))).symm.trans
    ((congrArg SSet.yonedaEquiv (Category.id_comp _)).trans
      ((SSet.yonedaEquiv_map _).trans (SSet.stdSimplex.objEquiv.symm_apply_apply y)))

theorem yonedaEquiv_symm_app_id {i : SimplexCategoryᵒᵖ} {Y : SSet.{u}} (t : Y.obj i) :
    (SSet.yonedaEquiv.symm t).app i (SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.obj i.unop))) = t :=
  (congrArg SSet.yonedaEquiv (Category.id_comp (SSet.yonedaEquiv.symm t))).trans
    (SSet.yonedaEquiv.apply_symm_apply t)

theorem coSemifree_left_triangle (m : ℕ)
    (η : 𝟭 SSet.SymmetricSpectrum.{u} ⟶ evaluation m ⋙ coSemifreeFunctor m)
    (ε : coSemifreeFunctor.{u} m ⋙ evaluation m ⟶ 𝟭 _)
    (hη : ∀ (X : SSet.SymmetricSpectrum.{u}) (n : ℕ) (j : SimplexCategoryᵒᵖ) (x : (X.X n).obj j)
      (h : n ≤ m) (i : SimplexCategoryᵒᵖ) (y : (SSet.stdSimplex.obj j.unop : SSet.{u}).obj i)
      (w : (sphereCube.{u} (m - n)).obj i),
      ((((η.app X).app n).app j x) ⟨h⟩).1.app i (y, w) =
        (eqToHom (congrArg X.X (Nat.add_sub_cancel' h))).app i
          (iterStructureMap X.σ n i (m - n) ((X.X n).map (SSet.stdSimplex.objEquiv y).op x) w))
    (hε : ∀ (L : Under (𝟙_ (Action SSet.{u} (Equiv.Perm (Fin m))))) (j : SimplexCategoryᵒᵖ)
      (f : (coSemifreeLevel m L m).obj j),
      (ε.app L).right.hom.app j f = (f ⟨le_refl m⟩).1.app j
        (SSet.yonedaEquiv (𝟙 _), fun c => (Fin.cast (Nat.sub_self m) c).elim0))
    (X : SSet.SymmetricSpectrum.{u}) :
    (evaluation m).map (η.app X) ≫ ε.app ((evaluation m).obj X) = 𝟙 _ := by
  refine Under.UnderMorphism.ext (Action.Hom.ext (NatTrans.ext (funext fun j =>
    ConcreteCategory.hom_ext _ _ fun x => ?_)))
  change (ε.app ((evaluation m).obj X)).right.hom.app j (((η.app X).app m).app j x) = x
  refine (hε _ j _).trans ((hη X m j x (le_refl m) j _ _).trans ?_)
  rw [stdSimplex_objEquiv_yonedaEquiv_id, op_id, CategoryTheory.Functor.map_id]
  exact eqToHom_iterStructureMap_of_eq_zero X m j x (m - m) (Nat.sub_self m) _ _

theorem coSemifree_right_triangle (m : ℕ)
    (η : 𝟭 SSet.SymmetricSpectrum.{u} ⟶ evaluation m ⋙ coSemifreeFunctor m)
    (ε : coSemifreeFunctor.{u} m ⋙ evaluation m ⟶ 𝟭 _)
    (hη : ∀ (X : SSet.SymmetricSpectrum.{u}) (n : ℕ) (j : SimplexCategoryᵒᵖ) (x : (X.X n).obj j)
      (h : n ≤ m) (i : SimplexCategoryᵒᵖ) (y : (SSet.stdSimplex.obj j.unop : SSet.{u}).obj i)
      (w : (sphereCube.{u} (m - n)).obj i),
      ((((η.app X).app n).app j x) ⟨h⟩).1.app i (y, w) =
        (eqToHom (congrArg X.X (Nat.add_sub_cancel' h))).app i
          (iterStructureMap X.σ n i (m - n) ((X.X n).map (SSet.stdSimplex.objEquiv y).op x) w))
    (hε : ∀ (L : Under (𝟙_ (Action SSet.{u} (Equiv.Perm (Fin m))))) (j : SimplexCategoryᵒᵖ)
      (f : (coSemifreeLevel m L m).obj j),
      (ε.app L).right.hom.app j f = (f ⟨le_refl m⟩).1.app j
        (SSet.yonedaEquiv (𝟙 _), fun c => (Fin.cast (Nat.sub_self m) c).elim0))
    (L : Under (𝟙_ (Action SSet.{u} (Equiv.Perm (Fin m))))) :
    η.app ((coSemifreeFunctor m).obj L) ≫ (coSemifreeFunctor m).map (ε.app L) = 𝟙 _ := by
  refine SymmetricSpectrum.Hom.ext (funext fun n => NatTrans.ext (funext fun j =>
    ConcreteCategory.hom_ext _ _ fun f => funext fun h => Subtype.ext (NatTrans.ext
      (funext fun i => ConcreteCategory.hom_ext _ _ fun yw => ?_))))
  obtain ⟨y, w⟩ := yw
  obtain ⟨h⟩ := h
  change (ε.app L).right.hom.app i
    (((((η.app (coSemifreeObj m L)).app n).app j f) ⟨h⟩).1.app i (y, w)) = (f ⟨h⟩).1.app i (y, w)
  rw [hη (coSemifreeObj m L) n j f h i y w]
  refine (hε L i _).trans ?_
  have h' : n + (m - n) ≤ m := by omega
  refine (coSemifreeLevel_eqToHom_apply m L i i (n + (m - n)) (Nat.add_sub_cancel' h) _ _ _
    (fun c => absurd c.2 (by omega))).trans ?_
  refine (coSemifree_iter_apply m L n i (m - n) _ w h' i _ _).trans ?_
  change (f ⟨h⟩).1.app i ((SSet.stdSimplex.map (SSet.stdSimplex.objEquiv y)).app i
    (SSet.yonedaEquiv (𝟙 _)), _) = _
  rw [stdSimplex_map_objEquiv_id]
  refine congrArg (fun v => (f ⟨h⟩).1.app i (y, v)) (funext fun c => ?_)
  exact (dif_pos c.2).trans (yonedaEquiv_symm_app_id (w c))

def evaluationAdjunctionOfUnitCounit (m : ℕ)
    (η : 𝟭 SSet.SymmetricSpectrum.{u} ⟶ evaluation m ⋙ coSemifreeFunctor m)
    (ε : coSemifreeFunctor.{u} m ⋙ evaluation m ⟶ 𝟭 _)
    (hη : ∀ (X : SSet.SymmetricSpectrum.{u}) (n : ℕ) (j : SimplexCategoryᵒᵖ) (x : (X.X n).obj j)
      (h : n ≤ m) (i : SimplexCategoryᵒᵖ) (y : (SSet.stdSimplex.obj j.unop : SSet.{u}).obj i)
      (w : (sphereCube.{u} (m - n)).obj i),
      ((((η.app X).app n).app j x) ⟨h⟩).1.app i (y, w) =
        (eqToHom (congrArg X.X (Nat.add_sub_cancel' h))).app i
          (iterStructureMap X.σ n i (m - n) ((X.X n).map (SSet.stdSimplex.objEquiv y).op x) w))
    (hε : ∀ (L : Under (𝟙_ (Action SSet.{u} (Equiv.Perm (Fin m))))) (j : SimplexCategoryᵒᵖ)
      (f : (coSemifreeLevel m L m).obj j),
      (ε.app L).right.hom.app j f = (f ⟨le_refl m⟩).1.app j
        (SSet.yonedaEquiv (𝟙 _), fun c => (Fin.cast (Nat.sub_self m) c).elim0)) :
    evaluation.{u} m ⊣ coSemifreeFunctor m :=
  Adjunction.mkOfUnitCounit
    { unit := η
      counit := ε
      left_triangle := NatTrans.ext (funext fun X => by
        dsimp
        rw [Category.id_comp]
        exact coSemifree_left_triangle m η ε hη hε X)
      right_triangle := NatTrans.ext (funext fun L => by
        dsimp
        rw [Category.id_comp]
        exact coSemifree_right_triangle m η ε hη hε L) }

theorem evaluation_isLeftAdjoint_of_unitCounit (m : ℕ)
    (η : 𝟭 SSet.SymmetricSpectrum.{u} ⟶ evaluation m ⋙ coSemifreeFunctor m)
    (ε : coSemifreeFunctor.{u} m ⋙ evaluation m ⟶ 𝟭 _)
    (hη : ∀ (X : SSet.SymmetricSpectrum.{u}) (n : ℕ) (j : SimplexCategoryᵒᵖ) (x : (X.X n).obj j)
      (h : n ≤ m) (i : SimplexCategoryᵒᵖ) (y : (SSet.stdSimplex.obj j.unop : SSet.{u}).obj i)
      (w : (sphereCube.{u} (m - n)).obj i),
      ((((η.app X).app n).app j x) ⟨h⟩).1.app i (y, w) =
        (eqToHom (congrArg X.X (Nat.add_sub_cancel' h))).app i
          (iterStructureMap X.σ n i (m - n) ((X.X n).map (SSet.stdSimplex.objEquiv y).op x) w))
    (hε : ∀ (L : Under (𝟙_ (Action SSet.{u} (Equiv.Perm (Fin m))))) (j : SimplexCategoryᵒᵖ)
      (f : (coSemifreeLevel m L m).obj j),
      (ε.app L).right.hom.app j f = (f ⟨le_refl m⟩).1.app j
        (SSet.yonedaEquiv (𝟙 _), fun c => (Fin.cast (Nat.sub_self m) c).elim0)) :
    (evaluation.{u} m).IsLeftAdjoint :=
  (evaluationAdjunctionOfUnitCounit m η ε hη hε).isLeftAdjoint

noncomputable def coSemifreeIsoOfAdjunction (m : ℕ) [(evaluation.{u} m).IsLeftAdjoint]
    (adj : evaluation.{u} m ⊣ coSemifreeFunctor m) : coSemifree m ≅ coSemifreeFunctor m :=
  (Adjunction.ofIsLeftAdjoint (evaluation.{u} m)).rightAdjointUniq adj

theorem coSemifree_level_le_of_adjunction (m : ℕ) [(evaluation.{u} m).IsLeftAdjoint]
    (adj : evaluation.{u} m ⊣ coSemifreeFunctor m)
    (L : Under (𝟙_ (Action SSet.{u} (Equiv.Perm (Fin m))))) (n : ℕ) (h : n ≤ m) :
    Nonempty (((coSemifree m).obj L).X n ≅ equivariantSphereMap L (m - n) (tailPerm h)) :=
  ⟨((Action.forget _ _).mapIso ((Under.forget _).mapIso
      ((evaluation n).mapIso ((coSemifreeIsoOfAdjunction m adj).app L))) : _) ≪≫
    { hom := { app := fun _ => TypeCat.ofHom fun y => y ⟨h⟩ }
      inv := { app := fun _ => TypeCat.ofHom fun x _ => x } }⟩

def coFreeFunctor (m : ℕ) : PointedSSet.{u} ⥤ SSet.SymmetricSpectrum.{u} :=
  coinduced m ⋙ coSemifreeFunctor m

noncomputable def coFreeIsoOfAdjunction (m : ℕ) [(evaluation.{u} m).IsLeftAdjoint]
    (adj : evaluation.{u} m ⊣ coSemifreeFunctor m) : coFree m ≅ coFreeFunctor m :=
  Functor.isoWhiskerLeft (coinduced m) (coSemifreeIsoOfAdjunction m adj)

end SSet.SymmetricSpectrum
