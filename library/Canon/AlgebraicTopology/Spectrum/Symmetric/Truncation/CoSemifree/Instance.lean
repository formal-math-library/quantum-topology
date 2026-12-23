import Canon.AlgebraicTopology.Spectrum.Symmetric.Truncation.CoSemifree.Unit
import Canon.AlgebraicTopology.Spectrum.Symmetric.Truncation.CoSemifree.Adjunction


open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial

universe u

namespace SSet.SymmetricSpectrum

theorem iterStructureMap_hom_app {X Y : SSet.SymmetricSpectrum.{u}} (f : X ⟶ Y) (n : ℕ)
    (j : SimplexCategoryᵒᵖ) (p : ℕ) : ∀ (x : (X.X n).obj j) (v : Fin p → (Δ[1] : SSet.{u}).obj j),
    (f.app (n + p)).app j (iterStructureMap X.σ n j p x v) =
      iterStructureMap Y.σ n j p ((f.app n).app j x) v := by
  induction p with
  | zero => intro _ _; rfl
  | succ p ih =>
    intro x v
    change (f.app (n + p + 1)).app j
        ((X.σ (n + p)).app j ⟨iterStructureMap X.σ n j p x (Fin.init v), v (Fin.last p)⟩) =
      (Y.σ (n + p)).app j
        ⟨iterStructureMap Y.σ n j p ((f.app n).app j x) (Fin.init v), v (Fin.last p)⟩
    rw [← ih x (Fin.init v)]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (f.σ (n + p)) j)
      ⟨iterStructureMap X.σ n j p x (Fin.init v), v (Fin.last p)⟩

theorem levelCast_hom_app {X Y : SSet.SymmetricSpectrum.{u}} (f : X ⟶ Y) {a b : ℕ} (e : a = b)
    (j : SimplexCategoryᵒᵖ) (z : (X.X a).obj j) :
    (eqToHom (congrArg Y.X e)).app j ((f.app a).app j z) =
      (f.app b).app j ((eqToHom (congrArg X.X e)).app j z) := by
  subst e
  rfl

theorem coSemifreeUnit_naturality (m : ℕ) {X Y : SSet.SymmetricSpectrum.{u}} (f : X ⟶ Y) :
    f ≫ coSemifreeUnit Y m =
      coSemifreeUnit X m ≫ (coSemifreeFunctor m).map ((evaluation m).map f) := by
  refine SymmetricSpectrum.Hom.ext (funext fun n => NatTrans.ext (funext fun j =>
    ConcreteCategory.hom_ext _ _ fun x => funext fun h => Subtype.ext (NatTrans.ext
      (funext fun i => ConcreteCategory.hom_ext _ _ fun yw => ?_))))
  obtain ⟨y, w⟩ := yw
  have hy : (SSet.yonedaEquiv.symm ((f.app n).app j x)).app i y =
      (f.app n).app i ((SSet.yonedaEquiv.symm x).app i y) :=
    congrArg (fun g => g.app i y) (SSet.yonedaEquiv_symm_comp (n := j.unop) x (f.app n)).symm
  change (eqToHom (congrArg Y.X (Nat.add_sub_cancel' h.down))).app i
      (iterStructureMap Y.σ n i (m - n) ((SSet.yonedaEquiv.symm ((f.app n).app j x)).app i y) w) =
    (f.app m).app i ((eqToHom (congrArg X.X (Nat.add_sub_cancel' h.down))).app i
      (iterStructureMap X.σ n i (m - n) ((SSet.yonedaEquiv.symm x).app i y) w))
  rw [hy]
  exact (congrArg (fun z => (eqToHom (congrArg Y.X (Nat.add_sub_cancel' h.down))).app i z)
    (iterStructureMap_hom_app f n i (m - n) ((SSet.yonedaEquiv.symm x).app i y) w).symm).trans
      (levelCast_hom_app f (Nat.add_sub_cancel' h.down) i _)

theorem coSemifreeCounit_naturality (m : ℕ)
    {L L' : Under (𝟙_ (Action SSet.{u} (Equiv.Perm (Fin m))))} (φ : L ⟶ L') :
    (evaluation m).map ((coSemifreeFunctor m).map φ) ≫ coSemifreeCounit m L' =
      coSemifreeCounit m L ≫ φ :=
  Under.UnderMorphism.ext (Action.Hom.ext (NatTrans.ext (funext fun _ =>
    ConcreteCategory.hom_ext _ _ fun _ => rfl)))

def coSemifreeUnitTrans (m : ℕ) :
    𝟭 SSet.SymmetricSpectrum.{u} ⟶ evaluation m ⋙ coSemifreeFunctor m where
  app X := coSemifreeUnit X m
  naturality _ _ f := coSemifreeUnit_naturality m f

def coSemifreeCounitTrans (m : ℕ) : coSemifreeFunctor.{u} m ⋙ evaluation m ⟶ 𝟭 _ where
  app L := coSemifreeCounit m L
  naturality _ _ φ := coSemifreeCounit_naturality m φ

theorem coSemifreeUnitTrans_apply (m : ℕ) (X : SSet.SymmetricSpectrum.{u}) (n : ℕ)
    (j : SimplexCategoryᵒᵖ) (x : (X.X n).obj j) (h : n ≤ m) (i : SimplexCategoryᵒᵖ)
    (y : (SSet.stdSimplex.obj j.unop : SSet.{u}).obj i) (w : (sphereCube.{u} (m - n)).obj i) :
    (((((coSemifreeUnitTrans m).app X).app n).app j x) ⟨h⟩).1.app i (y, w) =
      (eqToHom (congrArg X.X (Nat.add_sub_cancel' h))).app i
        (iterStructureMap X.σ n i (m - n) ((X.X n).map (SSet.stdSimplex.objEquiv y).op x) w) :=
  rfl

theorem coSemifreeCounitTrans_apply (m : ℕ) (L : Under (𝟙_ (Action SSet.{u} (Equiv.Perm (Fin m)))))
    (j : SimplexCategoryᵒᵖ) (f : (coSemifreeLevel m L m).obj j) :
    ((coSemifreeCounitTrans m).app L).right.hom.app j f = (f ⟨le_refl m⟩).1.app j
      (SSet.yonedaEquiv (𝟙 _), fun c => (Fin.cast (Nat.sub_self m) c).elim0) :=
  congrArg (fun v => (f ⟨le_refl m⟩).1.app j (SSet.yonedaEquiv (𝟙 _), v))
    (funext fun c => (Fin.cast (Nat.sub_self m) c).elim0)

def evaluationAdjunction (m : ℕ) : evaluation.{u} m ⊣ coSemifreeFunctor m :=
  evaluationAdjunctionOfUnitCounit m (coSemifreeUnitTrans m) (coSemifreeCounitTrans m)
    (coSemifreeUnitTrans_apply m) (coSemifreeCounitTrans_apply m)

instance evaluation_isLeftAdjoint (m : ℕ) : (evaluation.{u} m).IsLeftAdjoint :=
  (evaluationAdjunction m).isLeftAdjoint

noncomputable def coSemifreeIso (m : ℕ) : coSemifree.{u} m ≅ coSemifreeFunctor m :=
  coSemifreeIsoOfAdjunction m (evaluationAdjunction m)

noncomputable def coFreeIso (m : ℕ) : coFree.{u} m ≅ coFreeFunctor m :=
  coFreeIsoOfAdjunction m (evaluationAdjunction m)

theorem coSemifree_level_le (m : ℕ) (L : Under (𝟙_ (Action SSet.{u} (Equiv.Perm (Fin m)))))
    (n : ℕ) (h : n ≤ m) :
    Nonempty (((coSemifree m).obj L).X n ≅ equivariantSphereMap L (m - n) (tailPerm h)) :=
  coSemifree_level_le_of_adjunction m (evaluationAdjunction m) L n h

end SSet.SymmetricSpectrum
