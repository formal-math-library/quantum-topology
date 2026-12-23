import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.GeneralLinear.DiscreteFrames
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.GeneralLinear.FrameFamilies
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.GeneralLinear.FrameLoops
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Translation
import Canon.Lemmas.InfinityCat.TrivialFibrationSpan

/-!
# The family of free modules of the trivial torsors of a group of matrices

Let the points of `G = Spec H` act by invertible matrices, naturally in the algebra.  The trivial
torsors map to algebras with matrices, hence to free modules over resolutions, whose maps then
have invertible matrices: a family of single modules over the trivial torsors.

## Main definitions and results

* `DerivedGeometry.Frame.torsorMatrices`: the functor to algebras with matrices.
* `DerivedGeometry.Frame.exists_torsorFamily`: the family, with its matrices.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  SSet InfinityCat

noncomputable section

namespace DerivedGeometry.Frame

variable {k : Type u} [CommRing k] [Algebra ℚ k] {ι : Type u} [Fintype ι] [DecidableEq ι]
  {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- Natural homomorphisms from the points of a group to invertible matrices. -/
abbrev IsNaturalAction
    (ρ : ∀ R : CommAlgCat.{u} k, (affineGroupFunctor k H).obj R →* (Matrix ι ι R)ˣ) : Prop :=
  ∀ {R S : CommAlgCat.{u} k} (f : R ⟶ S) (g : (affineGroupFunctor k H).obj R),
    (ρ S ((affineGroupFunctor k H).map f g) : Matrix ι ι S) = (ρ R g : Matrix ι ι R).map f.hom

variable (ρ : ∀ R : CommAlgCat.{u} k, (affineGroupFunctor k H).obj R →* (Matrix ι ι R)ˣ)
  (hρ : IsNaturalAction ρ)

/-- Homology in degree zero of the resolution of an algebra is the algebra. -/
abbrev zeroClassIso (C : CommAlgCat.{u} k) : (semifreeZeroHomology k).obj (resolvedObj k C) ≅ C :=
  asIso (resolvedZeroClass C)

/-- A map of trivial torsors, as a map of algebras in homology with a matrix. -/
def torsorMatrix {a b : TrivialTorsors k H} (f : a ⟶ b) :
    (resolvedMatrices k ι).obj a.base ⟶ (resolvedMatrices k ι).obj b.base where
  base := (zeroClassIso a.base).hom ≫ f.base ≫ (zeroClassIso b.base).inv
  entries := (ρ b.base f.elem : Matrix ι ι b.base).map (zeroClassIso b.base).inv.hom

/-- The matrix of a map of trivial torsors is invertible. -/
theorem isUnit_torsorMatrix {a b : TrivialTorsors k H} (f : a ⟶ b) :
    IsUnit (torsorMatrix ρ f).entries :=
  ((ρ b.base f.elem).isUnit).map (zeroClassIso b.base).inv.hom.toRingHom.mapMatrix

include hρ in
/-- Matrices compose as the elements. -/
theorem torsorMatrix_comp {a b c : TrivialTorsors k H} (f : a ⟶ b) (g : b ⟶ c) :
    torsorMatrix ρ (f ≫ g) = torsorMatrix ρ f ≫ torsorMatrix ρ g := by
  refine MatrixAlgebra.Hom.ext ?_ ?_
  · show _ ≫ (f.base ≫ g.base) ≫ _ = (_ ≫ f.base ≫ _) ≫ _ ≫ g.base ≫ _
    exact (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (f.base ≫ ·) (Iso.inv_hom_id_assoc (zeroClassIso b.base) _).symm))).trans
      (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm)
  · show ((ρ c.base (g.elem * (affineGroupFunctor k H).map g.base f.elem) :
        (Matrix ι ι c.base)ˣ) : Matrix ι ι c.base).map (zeroClassIso c.base).inv.hom =
      (ρ c.base g.elem : Matrix ι ι c.base).map (zeroClassIso c.base).inv.hom *
        ((ρ b.base f.elem : Matrix ι ι b.base).map (zeroClassIso b.base).inv.hom).map
          ((zeroClassIso b.base).hom ≫ g.base ≫ (zeroClassIso c.base).inv).hom
    rw [map_mul, Units.val_mul, hρ, Matrix.map_mul, Matrix.map_map, Matrix.map_map]
    congr 2
    ext x
    exact (ConcreteCategory.congr_hom (Iso.inv_hom_id_assoc (zeroClassIso b.base)
      (g.base ≫ (zeroClassIso c.base).inv)) x).symm

/-- **The trivial torsors, as algebras with matrices.** -/
def torsorMatrices : TrivialTorsors k H ⥤ ResolvedArrows k ι where
  obj a := a.base
  map f := InducedCategory.homMk (torsorMatrix ρ f)
  map_id a := InducedCategory.hom_ext <| MatrixAlgebra.Hom.ext
    (show (zeroClassIso a.base).hom ≫ 𝟙 _ ≫ (zeroClassIso a.base).inv = 𝟙 _ by simp)
    (show ((ρ a.base 1 : (Matrix ι ι a.base)ˣ) : Matrix ι ι a.base).map
      (zeroClassIso a.base).inv.hom = 1 by simp)
  map_comp f g := InducedCategory.hom_ext (torsorMatrix_comp ρ hρ f g)

/-- Free modules over resolutions, mapped to algebras with matrices. -/
theorem resolvedInclusion_toMatrices :
    CoherentNerve.mapOfEnriched (resolvedInclusion k ι) ≫ toMatrices k ι =
      toResolvedArrows k ι ≫ nerveMap (inducedFunctor (resolvedMatrices k ι).obj) := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun S => ?_)
  refine Functor.hext (fun _ => rfl) fun i j f => heq_of_eq ?_
  exact congrArg (zeroHomology k ι).map
    (CoherentNerve.underlying_comp_map _ (resolvedInclusion k ι) _)

omit [Algebra ℚ k] in
/-- A matrix of an edge of the nerve is invertible if one of an equal edge is. -/
theorem isUnit_entries_of_mk₁_eq {A B A' B' : MatrixAlgebra k ι} {g : A ⟶ B} {g' : A' ⟶ B'}
    (e : ComposableArrows.mk₁ g = ComposableArrows.mk₁ g') (hg : IsUnit g.entries) :
    IsUnit g'.entries := by
  obtain rfl : A = A' := congrArg (fun X => X.obj 0) e
  obtain rfl : B = B' := congrArg (fun X => X.obj 1) e
  exact mk₁_injective e ▸ hg

/-- **Free modules with invertible matrices on edges form a family of single modules.** -/
theorem exists_moduleValue_of_isUnit {K : SSet.{u + 1}}
    (G : K ⟶ SimplicialNerve (frameModules k ι).Obj)
    (hG : ∀ e : K _⦋1⦌, ∃ (A B : MatrixAlgebra k ι) (g : A ⟶ B), IsUnit g.entries ∧
      (G ≫ toMatrices k ι).app (op ⦋1⦌) e = ComposableArrows.mk₁ g) :
    ∃ F : K ⟶ singleModuleFamilies k, F ≫ moduleValue k = G ≫ toFamily k ι := by
  refine exists_comp_moduleValue_eq (G ≫ toFamily k ι)
    (by rw [Category.assoc, toFamily_toNFin, comp_const]) fun e => ?_
  obtain ⟨R, S, f, hf⟩ := exists_ofNerve_eq (G.app (op ⦋1⦌) e)
  refine (congrArg (fun z => IsCoCartesianEdge (moduleFamilyProj k)
    ((toFamily k ι).app _ z)) hf).mp ((isCoCartesianEdge_toFamily_iff f).2 ?_)
  obtain ⟨A, B, g, hg, he⟩ := hG e
  exact isUnit_entries_of_mk₁_eq (g' := (zeroHomology k ι).map f)
    (he.symm.trans ((congrArg ((toMatrices k ι).app (op ⦋1⦌)) hf).symm.trans (toMatrices_edge f))) hg

include hρ in
/-- A map to free modules over resolutions over the matrices of torsors gives them by their
edges. -/
theorem toMatrices_edge_of_comp_eq
    {L : nerve (TrivialTorsors k H) ⟶ SimplicialNerve (resolvedFrames k ι).Obj}
    (hL : L ≫ toResolvedArrows k ι = nerveMap (torsorMatrices ρ hρ)) {a b : TrivialTorsors k H}
    (g : a ⟶ b) :
    ((L ≫ CoherentNerve.mapOfEnriched (resolvedInclusion k ι)) ≫ toMatrices k ι).app (op ⦋1⦌)
        (ComposableArrows.mk₁ g) = ComposableArrows.mk₁ (torsorMatrix ρ g) := by
  rw [Category.assoc, resolvedInclusion_toMatrices, ← Category.assoc, hL]
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

include hρ in
/-- **The family of free modules of the trivial torsors.** -/
theorem exists_torsorFamily :
    ∃ (L : nerve (TrivialTorsors k H) ⟶ SimplicialNerve (resolvedFrames k ι).Obj)
      (F : nerve (TrivialTorsors k H) ⟶ singleModuleFamilies k),
      L ≫ toResolvedArrows k ι = nerveMap (torsorMatrices ρ hρ) ∧
      F ≫ moduleValue k =
        (L ≫ CoherentNerve.mapOfEnriched (resolvedInclusion k ι)) ≫ toFamily k ι := by
  obtain ⟨s, hs⟩ := exists_section_of_trivialFibrations
    (rlp_monomorphisms_toResolvedArrows (k := k) (ι := ι))
  have hL : (nerveMap (torsorMatrices ρ hρ) ≫ s) ≫ toResolvedArrows k ι =
      nerveMap (torsorMatrices ρ hρ) := by
    rw [Category.assoc, hs, Category.comp_id]
  obtain ⟨F, hF⟩ := exists_moduleValue_of_isUnit
    ((nerveMap (torsorMatrices ρ hρ) ≫ s) ≫ CoherentNerve.mapOfEnriched (resolvedInclusion k ι))
    fun e => by
      obtain ⟨a, b, g, rfl⟩ := ComposableArrows.mk₁_surjective e
      exact ⟨_, _, _, isUnit_torsorMatrix ρ g, toMatrices_edge_of_comp_eq ρ hρ hL g⟩
  exact ⟨_, F, hL, hF⟩

end DerivedGeometry.Frame

end
