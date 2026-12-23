import Canon.HigherCat.DwyerKan.Sanity
import Canon.HigherCat.LoopGamma.Sanity
import Canon.HigherCat.MonoidalFun.Sanity
import Canon.HigherFusion.GappedBoundary.CatCPresentation.Sanity
import Canon.HigherFusion.GappedBoundary.CircleTheory.Sanity
import Canon.HigherFusion.GappedBoundary.FramedCircle.Sanity
import Canon.HigherFusion.GappedBoundary.Scalars.Sanity
import Canon.HigherFusion.GappedBoundary.TruncationInCatC
import Canon.HigherFusion.GappedBoundary.TruncationInCatC.Witnesses.FSCat
import Canon.HigherFusion.GappedBoundary.TruncationInCatC.Witnesses.FullyFaithful
import Canon.HigherFusion.GappedBoundary.TruncationInCatC.Witnesses.KanReplacement
import Canon.HigherFusion.GappedBoundary.TruncationInCatC.Witnesses.SameUniverse
import Canon.HigherFusion.GappedBoundary.TruncationInCatC.Witnesses.TrivialTheory
import Canon.Lemmas.Bordism.Higher.FramedLoopComponents
import Canon.Lemmas.CoendAlgebra.GroupFunctions
import Canon.Lemmas.FurtherTheory.BordismLooping.CoherentMorphism
import Canon.Lemmas.FurtherTheory.FusionLoops.Families.Composition
import Canon.Lemmas.HigherCat.ConstDiscreteObj
import Canon.Lemmas.HigherCat.LoopingPath
import Canon.Lemmas.HigherFusion.GappedBoundary.CircleParity
import Canon.Lemmas.HigherFusion.GappedBoundary.ConjugateLabels
import Canon.Lemmas.HigherFusion.GappedBoundary.SemisimpleEquivalence
import Canon.Lemmas.FurtherProofs.TVRT.Labels.Line
import Canon.Lemmas.FurtherProofs.TVRT.Labels.NumberUnique
import Canon.Lemmas.TensorCat.FiniteModules.Semisimple
import Canon.TensorCat.Basic.Sanity
import Canon.TensorCat.DeligneKelly.Sanity

/-!
# Tests for the Reshetikhin–Turaev theory associated to a Turaev–Viro theory

* The lift of a theory takes the value of the theory at every cell and at the framed point, and
  every theory one universe up between the lifted bordisms and the lifted target is the lift of
  exactly one theory.
* A category belongs to `FSCat` exactly when it is finite semisimple abelian; the modules over an
  algebra do exactly when the algebra is semisimple. The 1-morphisms between two such categories are
  all right exact linear functors, and `FSCat` is closed under the Deligne–Kelly product.
* Two sets, as 2-categories with identities alone, are equivalent exactly when they are in
  bijection.
* The identification of the endomorphisms of the unit of `Fus` with `FSCat` takes the identity to
  the category of vector spaces, every endomorphism to the category of the 1-morphisms from the
  identity to it, and reaches every finite semisimple category. It does not depend on the unit at
  which the endomorphisms are formed, and they are those of the fully dualizable part.
* At the unit of `Fus` and at a unit object of `Cat_ℂ` each endomorphism of the identity of the
  identity, or of the identity, is exactly one complex number, and every number occurs. A linear
  functor takes numbers to the same numbers along every path to the unit. A functor is not linear
  for two presentations of `Cat_ℂ` whose numbers differ, so the complex conjugate of an
  identification is not one.
* The truncation takes at every bordism the image of an endomorphism of the unit that lies over the
  value of the theory there, and does not depend on the Kan replacement. For the universal theory no
  path joins its values at the two circles.
* The values of the associated theory are finite semisimple categories. A trivial theory has the
  category of vector spaces at the bounding circle, and two values there are linearly equivalent.

That the identification exists, and that the associated theory has a Drinfeld centre at the bounding
circle, is the theorem `HigherFusion.turaevViro_reshetikhinTuraev_correspondence`.
-/

noncomputable section

namespace HigherFusion.TruncationInCatCSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace CobordismLurie FurtherNotions Supplements

open TensorCat (IsFiniteAbelian IsSemisimple IsTensorObj IsUnitObj)
open AdditionalLemmas.ConjugateLabels (isNumber_relabel relabel)

universe u

/-- The universal theory: the identity of the bordisms. -/
abbrev bordTheory :
    (symmMonoidalFun (HigherBord.PBordFrGamma 3 3) (HigherBord.PBordFrGamma 3 3)).Obj :=
  symmMonoidalFun.ofNatTrans (𝟙 (HigherBord.PBordFrGamma 3 3))

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- At every cell the lift of a theory takes the value of the theory. -/
theorem evalAt_liftedTheory (T : (symmMonoidalFun (HigherBord.PBordFrGamma 3 3) A).Obj)
    (k : (Fin 3 → SimplexCategory)ᵒᵖ)
    (p : (((HigherBord.PBordFrGamma 3 3).obj (1 : ℕ)).obj k) _⦋0⦌) :
    (symmMonoidalFun.evalAt (A := framedBordThree.{1}) (liftGamma.{1} A) k (ULift.up p)).app
        (op ⦋0⦌) (liftedTheory T) =
      ULift.up ((symmMonoidalFun.evalAt A k p).app (op ⦋0⦌) T) :=
  rfl

/-- At the framed point the lift of a theory takes the value of the theory. -/
theorem liftedEvalPoint_liftedTheory (T : (symmMonoidalFun (HigherBord.PBordFrGamma 3 3) A).Obj) :
    (liftedEvalPoint 3 (liftGamma.{1} A)).app (op ⦋0⦌) (liftedTheory T) =
      ULift.up ((HigherBord.PBordFrGamma.evalPoint 3 A).app (op ⦋0⦌) T) :=
  rfl

/-- The arguments of the maps of a coherent family, raised to the next universe. -/
def raiseArgs {n : ℕ} {F : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    {d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ} {l : Fin n → SimplexCategory}
    {a b : SimplexCategory} {q : SimplexCategoryᵒᵖ}
    (z : ((Functor.uncurry.obj F ⊗ (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
      (NUpleSimplicialSpace.cell.{0} n).obj l)).obj d ⊗
        SSet.stdSimplex.obj a ⊗ SSet.stdSimplex.obj b : SSet.{0}).obj q) :
    ((Functor.uncurry.obj (liftGamma.{1} F) ⊗
      (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
        (NUpleSimplicialSpace.cell.{1} n).obj l)).obj d ⊗
          SSet.stdSimplex.obj a ⊗ SSet.stdSimplex.obj b : SSet.{1}).obj q :=
  ((ULift.up.{1, 0} z.1.1, ULift.up (ULift.down z.1.2)),
    SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv z.2.1),
    SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv z.2.2))

/-- The theories from the lifted bordisms to the lifted target are the lifts of the small theories,
each of exactly one. -/
theorem liftedTheory_bijective : Function.Bijective (liftedTheory (A := A)) := by
  refine Function.bijective_iff_has_inverse.2 ⟨fun Z => ⟨fun m σ =>
    { app := fun q => ↾fun z => ULift.down.{1, 0} ((Z.1 m σ).app q (raiseArgs z))
      naturality := fun _ _ f => ConcreteCategory.hom_ext _ _ fun z =>
        congrArg ULift.down (NatTrans.naturality_apply (Z.1 m σ) f (raiseArgs z)) },
      fun k m θ σ => SSet.hom_ext fun q => ConcreteCategory.hom_ext _ _ fun z =>
        congrArg ULift.down
          (ConcreteCategory.congr_hom (congr_app (Z.2 k m θ σ) q) (raiseArgs z))⟩,
    fun T => rfl, fun Z => rfl⟩

/-- The lift of the theory of a natural transformation. -/
theorem liftedTheory_ofNatTrans (a : HigherBord.PBordFrGamma 3 3 ⟶ A) :
    liftedTheory (symmMonoidalFun.ofNatTrans a) =
      symmMonoidalFun.ofNatTrans
        (Functor.whiskerRight a ((Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{1, 0})) :=
  rfl

variable {T : (symmMonoidalFun (HigherBord.PBordFrGamma 3 3) A).Obj}

/-- The levels of the target of a truncation are Kan complexes. -/
theorem kanComplex_truncationTarget {n : ℕ} {F D : SegalGamma ⥤ NUpleSimplicialSpace.{1} (n + 1)}
    (e : (F.obj (0 : ℕ)).Obj) (Z : (symmMonoidalFun F D).Obj) (m : SegalGamma)
    (k : (Fin n → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex (((truncationTarget e Z).obj m).obj k) :=
  kanComplex_homSpace_obj (fun _ => kanComplex_kanReplacement_obj _) _ _ k

section FSCat

variable {K : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2} (P : CatCPresentation K)

/-- For a labelling that tells the finite semisimple categories from the others, the label of a
category is an object of `FSCat` only if the category is finite semisimple. -/
theorem exists_fsCatObjects_iff : ∃ (X : NUpleSimplicialSpace.{1} 2) (obj : CatCObj → X.Obj),
    ∀ A, obj A ∈ fsCatObjects obj ↔ IsFiniteAbelian ℂ A ∧ IsSemisimple A := by
  refine ⟨NUpleSimplicialSpace.const 2 (discrete.obj (ULift Prop)),
    fun A => ULift.up (IsFiniteAbelian ℂ A ∧ IsSemisimple A), fun A => ⟨?_, fun ⟨h, h'⟩ =>
      ⟨A, h, h', IsEquivalentObj.refl _ _⟩⟩⟩
  rintro ⟨B, h, h', e⟩
  exact (congrArg ULift.down (eq_of_isEquivalentObj_const_discrete e)).mp ⟨h, h'⟩

/-- A category belongs to `FSCat` exactly when it is finite semisimple abelian. -/
theorem exists_obj_iff (A : CatCObj) :
    (∃ x : ((fsCat P).obj (1 : ℕ)).Obj,
      IsEquivalentObj _ (P.obj A) (objMap ((fsCat.ι P).app (1 : ℕ)) x)) ↔
        IsFiniteAbelian ℂ A ∧ IsSemisimple A := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨B, _, _, hB⟩ := ObjectSub.objMap_ι_mem K (fsCatObjects P.obj) x
    obtain ⟨e⟩ := P.isCatC.obj_equiv_iff.1
      (isEquivalentObj_trans_of_isCompleteNFoldSegal (P.monoidal.2 (1 : ℕ)) hB hx.symm)
    obtain ⟨H, _, _, _, -⟩ := CircleTheorySanity.exists_linear_equivalence e
    have : H.asEquivalence.functor.Additive := ‹H.Additive›
    have : H.asEquivalence.functor.Linear ℂ := ‹H.Linear ℂ›
    exact ⟨IsFiniteAbelian.of_equivalence ℂ H.asEquivalence, IsSemisimple.of_isEquivalence H⟩
  · rintro ⟨h, h'⟩
    obtain ⟨x, hx⟩ := exists_obj_of_mem_fsCatObjects P ⟨A, h, h', IsEquivalentObj.refl _ _⟩
    exact ⟨x, hx ▸ IsEquivalentObj.refl _ _⟩

/-- The finitely generated modules over a finite-dimensional algebra, as an object of `Cat_ℂ`. -/
def modules (A : Type) [Ring A] [Algebra ℂ A] [Module.Finite ℂ A] : CatCObj :=
  have : IsNoetherianRing A := IsNoetherianRing.of_finite ℂ A
  { carrier := FGModuleCat.{0} A }

/-- They belong to `FSCat` exactly when the algebra is semisimple. -/
theorem exists_obj_modules_iff (A : Type) [Ring A] [Algebra ℂ A] [Module.Finite ℂ A] :
    (∃ x : ((fsCat P).obj (1 : ℕ)).Obj,
      IsEquivalentObj _ (P.obj (modules A)) (objMap ((fsCat.ι P).app (1 : ℕ)) x)) ↔
        IsSemisimpleRing A :=
  have : IsNoetherianRing A := IsNoetherianRing.of_finite ℂ A
  (exists_obj_iff P _).trans ((and_iff_right (TensorCat.FiniteModules.isFiniteAbelian ℂ A)).trans
    TensorCat.FiniteModules.isSemisimple_iff_isSemisimpleRing)

/-- So the modules over the dual numbers do not belong to it. -/
theorem not_exists_obj_dualNumber [Module.Finite ℂ (DualNumber ℂ)] :
    ¬ ∃ x : ((fsCat P).obj (1 : ℕ)).Obj,
      IsEquivalentObj _ (P.obj (modules (DualNumber ℂ))) (objMap ((fsCat.ι P).app (1 : ℕ)) x) :=
  fun h => TensorCat.FiniteModules.not_isSemisimpleRing_dualNumber ℂ
    ((exists_obj_modules_iff P _).1 h)

/-- The finite-dimensional representations of the infinite product of groups of order two. -/
def signReps : CatCObj :=
  { carrier := FDRep ℂ (ℕ → ℤˣ)
    essentiallySmall := CoendAlgebraLemmas.essentiallySmall_fdRep ℂ _ }

/-- They form a semisimple category, which has infinitely many simple objects and does not belong to
`FSCat`. -/
theorem isSemisimple_signReps_and_not_exists_obj : IsSemisimple signReps ∧
    ¬ ∃ x : ((fsCat P).obj (1 : ℕ)).Obj,
      IsEquivalentObj _ (P.obj signReps) (objMap ((fsCat.ι P).app (1 : ℕ)) x) :=
  ⟨TensorCat.BasicSanity.isSemisimple_fdRep_signs ℂ (by simp), fun h =>
    TensorCat.BasicSanity.not_isFiniteAbelian_fdRep_signs ℂ (by simp) ((exists_obj_iff P _).1 h).1⟩

end FSCat

/-- The 1-morphisms between equivalent objects form equivalent categories. -/
theorem nonempty_equivalence_homSpace {X : NUpleSimplicialSpace.{1} 2}
    (hX : IsCompleteNFoldSegal X) {x x' y y' : X.Obj} (hx : IsEquivalentObj X x x')
    (hy : IsEquivalentObj X y y') :
    Nonempty (hoCat (X.homSpace x y) ≌ hoCat (X.homSpace x' y')) := by
  obtain ⟨γ, γ₀, γ₁⟩ := FurtherTheory.FusionLoops.FusionFieldTheory.Core.exists_pathUple_obj hX hx
  obtain ⟨δ, δ₀, δ₁⟩ := FurtherTheory.FusionLoops.FusionFieldTheory.Core.exists_pathUple_obj hX hy
  have h₀ := FurtherTheory.FusionLoops.FusionFieldTheory.isEquivalence_hoCat_map_homSpaceMapOfEq_ev
    hX 0 γ₀ δ₀
  have h₁ := FurtherTheory.FusionLoops.FusionFieldTheory.isEquivalence_hoCat_map_homSpaceMapOfEq_ev
    hX 1 γ₁ δ₁
  exact ⟨(hoCat.map (homSpaceMapOfEq (pathUple.ev X 0) γ₀ δ₀)).asEquivalence.symm.trans
    (hoCat.map (homSpaceMapOfEq (pathUple.ev X 1) γ₁ δ₁)).asEquivalence⟩

/-- A map that factors through a 2-category with one-point levels takes one value on the arrows
between two objects. -/
theorem objMap_homSpaceMap_comp_eq {X Y Z : NUpleSimplicialSpace.{1} 2}
    (hY : ∀ k, Nonempty (IsTerminal (Y.obj k))) (f : X ⟶ Y) (g : Y ⟶ Z) {x y : X.Obj}
    (a b : (X.homSpace x y).Obj) :
    objMap (homSpaceMap (f ≫ g) x y) a = objMap (homSpaceMap (f ≫ g) x y) b := by
  obtain ⟨i⟩ := nonempty_isTerminal_homSpace_obj Y hY (objMap f x) (objMap f y) (op (zeroIndex 1))
  have e : objMap (homSpaceMap f x y) a = objMap (homSpaceMap f x y) b :=
    SSet.yonedaEquiv.symm.injective (i.hom_ext _ _)
  have h (c : (X.homSpace x y).Obj) : objMap (homSpaceMap (f ≫ g) x y) c =
      objMap (homSpaceMap g _ _) (objMap (homSpaceMap f x y) c) :=
    congrArg (fun t => objMap t c) (homSpaceMap_comp f g x y)
  rw [h, h, e]

/-- In `Cat_ℂ` the 1-morphisms between two categories are the right exact linear functors. -/
theorem nonempty_equivalence_homSpace_catC {K : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2}
    (P : CatCPresentation K) (A B : CatCObj) :
    Nonempty ((A ⟶ B) ≌ hoCat ((K.obj (1 : ℕ)).homSpace (P.obj A) (P.obj B))) := by
  let L : (A ⟶ B) ⥤ hoCat ((K.obj (1 : ℕ)).homSpace (P.obj A) (P.obj B)) :=
    { obj := fun F => hoCat.mk (P.one F)
      map := fun η => hoCat.homMk (P.two η)
      map_id := P.isCatC.two_id
      map_comp := fun η θ => (P.isCatC.two_comp η θ).symm }
  have : L.Faithful := ⟨fun {F G} _ _ h => (P.isCatC.two_bijective F G).1 h⟩
  have : L.Full := ⟨fun {F G} => (P.isCatC.two_bijective F G).2⟩
  have : L.EssSurj := ⟨fun f =>
    let ⟨F, hF⟩ := P.isCatC.one_essSurj f.as
    ⟨F, hoCat.nonempty_iso_of_isEquivalentObj hF⟩⟩
  have : L.IsEquivalence := {}
  exact ⟨L.asEquivalence⟩

/-- In `Cat_ℂ` the 1-morphisms from vector spaces to a category are its objects. -/
theorem nonempty_equivalence_homSpace_catCVect {K : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2}
    (P : CatCPresentation K) (A : CatCObj) :
    Nonempty (A.carrier ≌ hoCat ((K.obj (1 : ℕ)).homSpace (P.obj catCVect) (P.obj A))) :=
  have := FurtherProofs.TVRT.isEquivalence_evalLine A
  let ⟨e⟩ := nonempty_equivalence_homSpace_catC P catCVect A
  ⟨(FurtherProofs.TVRT.evalLine A).asEquivalence.symm.trans e⟩

/-- `FSCat` is full: the 1-morphisms between two categories of it are all right exact linear
functors between them. -/
theorem nonempty_equivalence_homSpace_fsCat {K : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2}
    (P : CatCPresentation K) {A B : CatCObj} {x y : ((fsCat P).obj (1 : ℕ)).Obj}
    (hx : IsEquivalentObj _ (P.obj A) (objMap ((fsCat.ι P).app (1 : ℕ)) x))
    (hy : IsEquivalentObj _ (P.obj B) (objMap ((fsCat.ι P).app (1 : ℕ)) y)) :
    Nonempty ((A ⟶ B) ≌ hoCat (((fsCat P).obj (1 : ℕ)).homSpace x y)) := by
  have hK := P.monoidal.2 (1 : ℕ)
  obtain ⟨e₁⟩ := nonempty_equivalence_homSpace_catC P A B
  obtain ⟨e₂⟩ := nonempty_equivalence_homSpace hK hx hy
  have : (hoCat.map (homSpaceMap ((fsCat.ι P).app (1 : ℕ)) x y)).IsEquivalence :=
    HoCatSanity.hoCat.map_isEquivalence_of_isNFoldSegal
      ((isSymmetricMonoidal_fsCat P).1 (1 : ℕ) |>.homSpace x y)
      (isCompleteNFoldSegal_homSpace hK _ _).1 _ (isDwyerKanEquivalence_homSpaceMap_fsCatι P x y)
  exact ⟨e₁.trans (e₂.trans
    (hoCat.map (homSpaceMap ((fsCat.ι P).app (1 : ℕ)) x y)).asEquivalence.symm)⟩

/-- `FSCat` is a symmetric monoidal 2-category. -/
theorem isSymmetricMonoidal_fsCat {K : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2}
    (P : CatCPresentation K) : IsSymmetricMonoidal (fsCat P) :=
  Supplements.isSymmetricMonoidal_fsCat P

/-- Its product is the Deligne–Kelly product: a product of two finite semisimple categories is
finite semisimple. -/
theorem isSemisimple_of_catCProduct {A B E : CatCObj} (T : CatCProduct A B E)
    (hA : IsFiniteAbelian ℂ A ∧ IsSemisimple A) (hB : IsFiniteAbelian ℂ B ∧ IsSemisimple B) :
    IsFiniteAbelian ℂ E ∧ IsSemisimple E := by
  obtain ⟨_, _⟩ := hA
  obtain ⟨_, _⟩ := hB
  obtain ⟨E', _, _, ⟨T'⟩⟩ := exists_catCProduct_of_isSemisimple A B
  obtain ⟨e, ⟨_, _, _⟩, -⟩ := TensorCat.DeligneKellySanity.exists_equivalence T'.2 T.2
  exact ⟨IsFiniteAbelian.of_equivalence ℂ e, IsSemisimple.of_isEquivalence e.functor⟩

/-- Two sets, as 2-categories with identities alone, are equivalent exactly when they are in
bijection. -/
theorem nonempty_strictEquivalence_discrete_iff (S S' : Type 1) :
    Nonempty (StrictEquivalence
      ((Functor.const _).obj (NUpleSimplicialSpace.const 2 (discrete.obj S)))
      ((Functor.const _).obj (NUpleSimplicialSpace.const 2 (discrete.obj S')))) ↔
        Nonempty (S ≃ S') := by
  constructor
  · rintro ⟨e⟩
    refine ⟨Equiv.ofBijective (fun s : S => (objMap (e.1.app (1 : ℕ)) s : S'))
      ⟨fun x y h => ?_, fun y => ?_⟩⟩
    · have h' : objMap (e.1.app (1 : ℕ)) x = objMap (e.1.app (1 : ℕ)) y := h
      obtain ⟨u⟩ := (e.2.2 x y).nonempty_obj (by rw [h']; exact ⟨idHom _ _⟩)
      exact eq_of_homSpace_const_discrete u
    · obtain ⟨x, hx⟩ := e.2.1 y
      exact ⟨x, eq_of_isEquivalentObj_const_discrete hx⟩
  · rintro ⟨e⟩
    exact ⟨(Functor.const _).map ((Functor.const _).map (discrete.map (↾e))),
      (isDwyerKanEquivalence_const_discrete_iff 2 _).2 e.bijective⟩

/-- An equivalence reflects equivalence of objects. -/
theorem isEquivalentObj_iff_of_strictEquivalence {M K : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2}
    (e : StrictEquivalence M K) (hM : IsNFoldSegal (M.obj (1 : ℕ)))
    (hK : IsNFoldSegal (K.obj (1 : ℕ))) {x y : (M.obj (1 : ℕ)).Obj} :
    IsEquivalentObj _ (objMap (e.1.app (1 : ℕ)) x) (objMap (e.1.app (1 : ℕ)) y) ↔
      IsEquivalentObj _ x y :=
  ⟨isEquivalentObj_of_fullyFaithful e.2.2 hM hK, isEquivalentObj_objMap _⟩

/-- The endomorphisms of the unit of `Fus` are those of the unit of the fully dualizable part. -/
theorem isDwyerKanEquivalence_loopGammaMap_incl {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (E : FusEmbedding C) (e : (E.model.obj (0 : ℕ)).Obj) :
    IsDwyerKanEquivalence ((loopGammaMap 1 E.incl (e := e) rfl).app (1 : ℕ)) := by
  have h : ∀ {x : (E.model.obj (1 : ℕ)).Obj} {y} (hx : objMap (E.incl.app (1 : ℕ)) x = y),
      IsDwyerKanEquivalence (homSpaceMapOfEq (E.incl.app (1 : ℕ)) hx hx) := by
    rintro x _ rfl
    exact E.fullyFaithful x x
  exact h (objMap_app_gammaBase_of_eq E.incl rfl (1 : ℕ))

/-- They do not depend on the theory at whose value on the empty manifold they are formed. -/
theorem exists_span_truncationTarget {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    {E : FusEmbedding C} (T T' : (symmMonoidalFun (HigherBord.PBordFrGamma 3 3) E.model).Obj) :
    ∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2)
      (p : B ⟶ truncationTarget emptyBordBase (liftedTheory T))
      (q : B ⟶ truncationTarget emptyBordBase (liftedTheory T')),
      ∀ m k, IsWeakEquivalence ((p.app m).app k) ∧ IsWeakEquivalence ((q.app m).app k) := by
  have h : ∀ a b : ((symmMonoidalFun.resolution (liftGamma.{1} E.model)).obj (0 : ℕ)).Obj,
      SSet.π₀.mk a = SSet.π₀.mk b := fun a b => by
    have hr := (symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app (liftGamma.{1} E.model)
      (0 : ℕ) (op (zeroIndex 3))).bijective_mapπ₀.2
    obtain ⟨a', ha⟩ := hr (SSet.π₀.mk a)
    obtain ⟨b', hb⟩ := hr (SSet.π₀.mk b)
    obtain ⟨⟨a'⟩, rfl⟩ := SSet.π₀.mk_surjective a'
    obtain ⟨⟨b'⟩, rfl⟩ := SSet.π₀.mk_surjective b'
    rw [← ha, ← hb]
    exact congrArg _ (π₀_mk_uliftUp_eq (E.model_complete.1.π₀_mk_obj_zero_eq a' b'))
  obtain ⟨B, p, q, hp, hq⟩ := exists_loopGamma_span 1
    (symmMonoidalFun.resolution (liftGamma.{1} E.model)) (fun _ _ => inferInstance) (h _ _)
  exact ⟨B, p, q, fun m k => ⟨hp m k, hq m k⟩⟩

section CatC

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {E : FusEmbedding C}
  {T : (symmMonoidalFun (HigherBord.PBordFrGamma 3 3) E.model).Obj} (J : FullyFaithfulLoopMap T)

/-- The identification `J` takes the endomorphism `x` of the unit to the category `A`. -/
def IsLabel (x : ((truncationTarget emptyBordBase (liftedTheory T)).obj (1 : ℕ)).Obj)
    (A : CatCObj) : Prop :=
  IsEquivalentObj (J.target.obj (1 : ℕ)) (J.catC.obj A) (objMap (J.toCatC.app (1 : ℕ)) x)

/-- The endomorphisms of the unit of `Fus` are exactly the finite semisimple categories. -/
theorem exists_endomorphism_iff (A : CatCObj) :
    (∃ x, IsLabel J x A) ↔ IsFiniteAbelian ℂ A ∧ IsSemisimple A := by
  refine Iff.trans ⟨fun ⟨x, hx⟩ => ⟨_, hx⟩, fun ⟨y, hy⟩ => ?_⟩ (exists_obj_iff J.catC A)
  obtain ⟨x, hx⟩ := J.toFSCat.2.1 y
  exact ⟨x, isEquivalentObj_trans_of_isCompleteNFoldSegal (J.catC.monoidal.2 (1 : ℕ)) hy
    (isEquivalentObj_objMap ((fsCat.ι J.catC).app (1 : ℕ)) hx).symm⟩

/-- The identity of the unit goes to the category of finite-dimensional vector spaces. -/
theorem isLabel_catCVect
    {u : ((truncationTarget emptyBordBase (liftedTheory T)).obj (1 : ℕ)).Obj}
    (hu : IsUnitObj (truncationTarget emptyBordBase (liftedTheory T)) u) : IsLabel J u catCVect :=
  isEquivalentObj_of_isUnitObj J.catC.monoidal.1 (J.catC.monoidal.2 (1 : ℕ))
    J.catC.isCatC.product.2.1 (hu.map J.toCatC J.catC.monoidal.1)

/-- Tensor products go to Deligne–Kelly products. -/
theorem isTensorObj_map
    {x y z : ((truncationTarget emptyBordBase (liftedTheory T)).obj (1 : ℕ)).Obj}
    (h : IsTensorObj (truncationTarget emptyBordBase (liftedTheory T)) x y z) :
    IsTensorObj J.target (objMap (J.toCatC.app (1 : ℕ)) x) (objMap (J.toCatC.app (1 : ℕ)) y)
      (objMap (J.toCatC.app (1 : ℕ)) z) :=
  h.map J.toCatC

variable (hT : IsCompleteNFoldSegal ((truncationTarget emptyBordBase (liftedTheory T)).obj (1 : ℕ)))
  {u : ((truncationTarget emptyBordBase (liftedTheory T)).obj (1 : ℕ)).Obj}
  (hu : IsUnitObj (truncationTarget emptyBordBase (liftedTheory T)) u)
  {x : ((truncationTarget emptyBordBase (liftedTheory T)).obj (1 : ℕ)).Obj}
include hT hu

/-- An endomorphism `x` of the unit goes to the category of the 1-morphisms from the identity to
`x`. -/
theorem nonempty_equivalence_label {A : CatCObj} (h : IsLabel J x A) :
    Nonempty (A.carrier ≌
      hoCat (((truncationTarget emptyBordBase (liftedTheory T)).obj (1 : ℕ)).homSpace u x)) := by
  have hK := J.catC.monoidal.2 (1 : ℕ)
  obtain ⟨e₁⟩ := nonempty_equivalence_homSpace_catCVect J.catC A
  obtain ⟨e₂⟩ := nonempty_equivalence_homSpace hK (isLabel_catCVect J hu).symm h.symm
  have : (hoCat.map (homSpaceMap (J.toCatC.app (1 : ℕ)) u x)).IsEquivalence :=
    HoCatSanity.hoCat.map_isEquivalence_of_isNFoldSegal (isCompleteNFoldSegal_homSpace hT u x).1
      (isCompleteNFoldSegal_homSpace hK _ _).1 _ (isDwyerKanEquivalence_homSpaceMap_toCatC J u x)
  exact ⟨e₁.trans (e₂.symm.trans
    (hoCat.map (homSpaceMap (J.toCatC.app (1 : ℕ)) u x)).asEquivalence.symm)⟩

/-- So two identifications take it to linearly equivalent categories. -/
theorem exists_equivalence_of_identifications (J' : FullyFaithfulLoopMap T) {A A' : CatCObj}
    (h : IsLabel J x A) (h' : IsLabel J' x A') :
    ∃ F : A.carrier ⥤ A'.carrier, F.IsEquivalence ∧ F.Additive ∧ F.Linear ℂ := by
  obtain ⟨e⟩ := nonempty_equivalence_label J hT hu h
  obtain ⟨e'⟩ := nonempty_equivalence_label J' hT hu h'
  obtain ⟨_, _⟩ := (exists_endomorphism_iff J A).1 ⟨x, h⟩
  obtain ⟨_, _⟩ := (exists_endomorphism_iff J' A').1 ⟨x, h'⟩
  have : HasFiniteBiproducts A.carrier := .of_hasFiniteCoproducts
  have : HasFiniteBiproducts A'.carrier := .of_hasFiniteCoproducts
  exact exists_linear_equivalence_of_equivalence ℂ (e.trans e'.symm)

omit hT in
/-- The constant functor is no identification: the identity and the zero functor of vector spaces
are not both images of the identity. -/
theorem toCatC_ne_comp (f : truncationTarget emptyBordBase (liftedTheory T) ⟶ pointGamma.{1} 2)
    (g : pointGamma.{1} 2 ⟶ J.target) : J.toCatC ≠ f ≫ g := by
  intro h
  have key : ∀ (t : _ ⟶ J.target.obj (1 : ℕ)) (_ : t = f.app (1 : ℕ) ≫ g.app (1 : ℕ)) a a',
      objMap (homSpaceMap t u u) a = objMap (homSpaceMap t u u) a' := by
    rintro _ rfl a a'
    exact objMap_homSpaceMap_comp_eq (fun _ => ⟨SSet.stdSimplex.isTerminalObj₀⟩) _ _ a a'
  have hff := isDwyerKanEquivalence_homSpaceMap_toCatC J u u
  have all : ∀ c d : hoCat ((J.target.obj (1 : ℕ)).homSpace
      (objMap (J.toCatC.app (1 : ℕ)) u) (objMap (J.toCatC.app (1 : ℕ)) u)),
      Nonempty (c ≅ d) := fun c d => by
    obtain ⟨a, ha⟩ := hff.1 c.as
    obtain ⟨a', ha'⟩ := hff.1 d.as
    obtain ⟨i⟩ := hoCat.nonempty_iso_of_isEquivalentObj ha
    obtain ⟨i'⟩ := hoCat.nonempty_iso_of_isEquivalentObj ha'
    exact ⟨i.symm ≪≫ eqToIso (congrArg hoCat.mk
      (key _ (congrArg (fun t => t.app (1 : ℕ)) h) a a')) ≪≫ i'⟩
  obtain ⟨e₁⟩ := nonempty_equivalence_homSpace_catCVect J.catC catCVect
  obtain ⟨e₂⟩ := nonempty_equivalence_homSpace (J.catC.monoidal.2 (1 : ℕ))
    (isLabel_catCVect J hu).symm (isLabel_catCVect J hu).symm
  obtain ⟨i⟩ := all (e₂.inverse.obj (e₁.functor.obj (FGModuleCat.of ℂ ℂ)))
    (e₂.inverse.obj (e₁.functor.obj (FGModuleCat.of ℂ PUnit)))
  have i' : FGModuleCat.of ℂ ℂ ≅ FGModuleCat.of ℂ PUnit :=
    e₁.functor.preimageIso (e₂.inverse.preimageIso i)
  have h₁ := congrArg (fun t => t.hom.hom (1 : ℂ)) i'.hom_inv_id
  have h₀ : i'.hom.hom.hom (1 : ℂ) = (0 : PUnit) := Subsingleton.elim (α := PUnit) _ _
  exact zero_ne_one (α := ℂ) ((map_zero i'.inv.hom.hom).symm.trans
    ((congrArg i'.inv.hom.hom h₀).symm.trans h₁))

end CatC

section Numbers

/-! ### Complex numbers as endomorphisms of identities -/

/-- A fully faithful functor is an equivalence on the endomorphisms of identities. -/
theorem isWeakEquivalence_endIdMap {X Y : NUpleSimplicialSpace.{0} 2} {f : X ⟶ Y}
    (hf : IsDwyerKanEquivalence f) {x : X.Obj} {y : Y.Obj} (h : objMap f x = y) :
    IsWeakEquivalence ((endIdMap f h).app (op (zeroIndex 0))) := by
  have key {n : ℕ} {V W : NUpleSimplicialSpace.{0} (n + 1)} {g : V ⟶ W}
      (hg : IsDwyerKanEquivalence g) {v v' : V.Obj} {w w' : W.Obj} (e : objMap g v = w)
      (e' : objMap g v' = w') : IsDwyerKanEquivalence (homSpaceMapOfEq g e e') := by
    subst e e'
    rw [homSpaceMapOfEq_rfl]
    exact hg.2 v v'
  exact key (key hf h h) _ _

/-- Along a levelwise equivalence every endomorphism of an identity corresponds to one. -/
theorem exists_corresponds {W Y Y' : NUpleSimplicialSpace.{u} 2} {p : W ⟶ Y} {q : W ⟶ Y'}
    (kW : ∀ M, SSet.KanComplex (W.obj M)) (kY : ∀ M, SSet.KanComplex (Y.obj M))
    (h : ∀ M, IsWeakEquivalence (p.app M)) {w : W.Obj} {y : Y.Obj} {y' : Y'.Obj}
    (hp : objMap p w = y) (hq : objMap q w = y') (ℓ : (endId Y y).Obj) :
    ∃ ℓ' : (endId Y' y').Obj, Corresponds p q hp hq ℓ ℓ' := by
  obtain ⟨c, hc⟩ := (isWeakEquivalence_homSpaceMapOfEq_app (homSpaceMapOfEq p hp hp)
    (objMap_homSpaceMapOfEq_idHom p hp) (objMap_homSpaceMapOfEq_idHom p hp)
    (fun M => kanComplex_homSpace_obj kW _ _ M) (fun M => kanComplex_homSpace_obj kY _ _ M)
    (fun M => isWeakEquivalence_homSpaceMapOfEq_app p hp hp kW kY h M)
      (op (zeroIndex 0))).bijective_mapπ₀.2 (SSet.π₀.mk ℓ)
  obtain ⟨L, rfl⟩ := SSet.π₀.mk_surjective c
  exact ⟨_, L, hc, IsEquivalentObj.refl _ _⟩

section Fus

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- Every complex number is an endomorphism of the identity of the identity of each object of the
model of `Fus`. -/
theorem exists_isNumber (z : ℂ) (x : (E.model.obj (1 : ℕ)).Obj) :
    ∃ ℓ : (endId ((E.model.obj (1 : ℕ)).homSpace x x) ((E.model.obj (1 : ℕ)).idHom x)).Obj,
      E.IsNumber z ℓ := by
  let Y := E.part.obj (1 : ℕ)
  let y := objMap (E.incl.app (1 : ℕ)) x
  have hX := isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_homSpace
    (E.isPart.2.1.2.1.2 (1 : ℕ)) y y) (Y.idHom y) (Y.idHom y)
  obtain ⟨φ, hφ, -⟩ := ScalarsTests.existsUnique_isScalar E z (hoCat.mk
    ((Y.homSpace y y).idHom (Y.idHom y)))
  obtain ⟨a, rfl⟩ := hoCat.exists_homMk_eq (isCompleteSegalSpace_zeroSlice hX).1 φ
  obtain ⟨c, hc⟩ := (isWeakEquivalence_endIdMap (E.fullyFaithful x x)
    (objMap_homSpaceMap_idHom (E.incl.app (1 : ℕ)) x)).bijective_mapπ₀.2 (SSet.π₀.mk a)
  obtain ⟨ℓ, rfl⟩ := SSet.π₀.mk_surjective c
  refine ⟨ℓ, ?_⟩
  have e := hoCat.homMk_eq_of_isEquivalentObj ((isEquivalentObj_iff_of_isCompleteNFoldSegal
    (isCompleteNFoldSegal_homSpace hX _ _) _ _).2 hc)
  unfold FusEmbedding.IsNumber
  rw [e]
  exact hφ

/-- At the unit of `Fus` each endomorphism of the identity of the identity is exactly one number. -/
theorem existsUnique_isNumber (b : (E.model.obj (0 : ℕ)).Obj)
    (ℓ : (endId ((E.model.obj (1 : ℕ)).homSpace _ _) ((E.model.obj (1 : ℕ)).idHom
      (gammaBase E.model b (1 : ℕ)))).Obj) : ∃! z : ℂ, E.IsNumber z ℓ :=
  ScalarsTests.existsUnique_isScalar_unit E (e := objMap (E.incl.app (0 : ℕ)) b)
    (congrArg SSet.π₀.mk (objMap_app_gammaBase_of_eq E.incl rfl (1 : ℕ)).symm) rfl (Iso.refl _) _

/-- The identity is the number one. -/
theorem isNumber_one (x : (E.model.obj (1 : ℕ)).Obj) :
    E.IsNumber 1 ((((E.model.obj (1 : ℕ)).homSpace x x).homSpace _ _).idHom
      (((E.model.obj (1 : ℕ)).homSpace x x).idHom ((E.model.obj (1 : ℕ)).idHom x))) := by
  unfold FusEmbedding.IsNumber
  rw [objMap_homSpaceMapOfEq_idHom, hoCat.homMk_idHom]
  exact ScalarsTests.isScalar_one E _

end Fus

variable {K : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2} (P : CatCPresentation K)

/-- The number `z` multiplies the line by `z`. -/
theorem scalarTwo_line (z : ℂ) :
    ((scalarTwo z (𝟙 catCVect)).app (FGModuleCat.of ℂ ℂ)).hom.hom (1 : ℂ) = z :=
  mul_one z

/-- At a unit object of `Cat_ℂ` an endomorphism of the identity is one number only. -/
theorem eq_of_isNumber {x : (K.obj (1 : ℕ)).Obj} (hx : IsUnitObj K x) {z w : ℂ}
    {ℓ : (endId (K.obj (1 : ℕ)) x).Obj} (h : P.IsNumber z ℓ) (h' : P.IsNumber w ℓ) : z = w := by
  obtain ⟨A, γ, h₀, h₁, ℓ₁, c₁, i, hi⟩ := h
  obtain ⟨B, δ, k₀, k₁, ℓ₂, c₂, j, hj⟩ := h'
  have key := @FurtherProofs.TVRT.eq_of_isTransport_of_isUnitObj K P x hx
  dsimp only [IsTransport, FurtherProofs.TVRT.iteratedLooping_two,
    FurtherProofs.TVRT.iteratedLoopingMap_two] at key
  exact key ⟨γ, h₀, h₁, c₁⟩ ⟨δ, k₀, k₁, c₂⟩ (fun _ => rfl) (fun _ => rfl) hi hj

/-- Endomorphisms of one class are the same numbers. -/
theorem isNumber_congr {x : (K.obj (1 : ℕ)).Obj} {z : ℂ} {ℓ ℓ' : (endId (K.obj (1 : ℕ)) x).Obj}
    (e : IsEquivalentObj _ ℓ ℓ') (h : P.IsNumber z ℓ) : P.IsNumber z ℓ' := by
  obtain ⟨A, γ, h₀, h₁, ℓ₁, ⟨L, e₀, e₁⟩, i, hi⟩ := h
  exact ⟨A, γ, h₀, h₁, ℓ₁, ⟨L, e₀.trans e, e₁⟩, i, hi⟩

/-- The label of an identity functor is an identity. -/
theorem nonempty_idHom_iso_one (A : CatCObj) :
    Nonempty (hoCat.mk ((K.obj (1 : ℕ)).idHom (P.obj A)) ≅ hoCat.mk (P.one (𝟙 A))) :=
  hoCat.nonempty_iso_of_isEquivalentObj (CatCPresentationSanity.isEquivalentObj_of_homMk_eq
    (P.monoidal.2 (1 : ℕ)) ((hoCat.homMk_idHom _).trans (P.isCatC.one_id A).symm))

/-- Every complex number is an endomorphism of the identity of each object of `Cat_ℂ`. -/
theorem exists_isNumber_catC (z : ℂ) (x : (K.obj (1 : ℕ)).Obj) :
    ∃ ℓ : (endId (K.obj (1 : ℕ)) x).Obj, P.IsNumber z ℓ := by
  have hK := P.monoidal.2 (1 : ℕ)
  have kK : ∀ M, SSet.KanComplex ((K.obj (1 : ℕ)).obj M) := fun M => hK.2.1 M.unop
  obtain ⟨A, hA⟩ := P.isCatC.obj_essSurj x
  obtain ⟨γ, h₀, h₁⟩ := exists_pathUple_of_π₀_mk_eq kK
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal hK _ _).1 hA).symm
  obtain ⟨i⟩ := nonempty_idHom_iso_one P A
  obtain ⟨ℓ', hℓ'⟩ := hoCat.exists_homMk_eq (isCompleteSegalSpace_zeroSlice
    (isCompleteNFoldSegal_homSpace hK _ _)).1
      (i.hom ≫ hoCat.homMk (P.two (scalarTwo z (𝟙 A))) ≫ i.inv)
  obtain ⟨ℓ, L, e₁, e₀⟩ := exists_corresponds (p := pathUple.ev _ 1) (q := pathUple.ev _ 0)
    (kanComplex_pathUple kK) kK (fun M => isWeakEquivalence_pathSpace_ev _ 1) h₁ h₀ ℓ'
  exact ⟨ℓ, A, γ, h₀, h₁, ℓ', ⟨L, e₀, e₁⟩, i, by rw [hℓ']; simp⟩

/-- The identity is the number one. -/
theorem isNumber_one_catC (x : (K.obj (1 : ℕ)).Obj) :
    P.IsNumber 1 (((K.obj (1 : ℕ)).homSpace x x).idHom ((K.obj (1 : ℕ)).idHom x)) := by
  have hK := P.monoidal.2 (1 : ℕ)
  have kK : ∀ M, SSet.KanComplex ((K.obj (1 : ℕ)).obj M) := fun M => hK.2.1 M.unop
  obtain ⟨A, hA⟩ := P.isCatC.obj_essSurj x
  obtain ⟨γ, h₀, h₁⟩ := exists_pathUple_of_π₀_mk_eq kK
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal hK _ _).1 hA).symm
  obtain ⟨i⟩ := nonempty_idHom_iso_one P A
  refine ⟨A, γ, h₀, h₁, _, ⟨((pathUple (K.obj (1 : ℕ))).homSpace γ γ).idHom
    ((pathUple (K.obj (1 : ℕ))).idHom γ), ?_, IsEquivalentObj.refl _ _⟩, i, ?_⟩
  · rw [objMap_homSpaceMapOfEq_idHom]
    exact IsEquivalentObj.refl _ _
  · rw [objMap_homSpaceMapOfEq_idHom, hoCat.homMk_idHom]
    have : scalarTwo 1 (𝟙 A) = 𝟙 (𝟙 A) := NatTrans.ext (funext fun _ => one_smul ℂ _)
    rw [this, P.isCatC.two_id, Category.id_comp, Category.comp_id]

/-- At a unit object of `Cat_ℂ` each endomorphism of the identity is exactly one number. -/
theorem existsUnique_isNumber_catC {x : (K.obj (1 : ℕ)).Obj} (hx : IsUnitObj K x)
    (ℓ : (endId (K.obj (1 : ℕ)) x).Obj) : ∃! z : ℂ, P.IsNumber z ℓ := by
  refine existsUnique_of_exists_of_unique ?_ fun z w h h' => eq_of_isNumber P hx h h'
  have hK := P.monoidal.2 (1 : ℕ)
  have kK : ∀ M, SSet.KanComplex ((K.obj (1 : ℕ)).obj M) := fun M => hK.2.1 M.unop
  obtain ⟨-, v, hv⟩ := P.isCatC.product.2.1
  obtain ⟨-, e, he⟩ := hx
  have h := congrArg (SSet.mapπ₀ ((K.map (SegalGamma.unitHom (1 : ℕ))).app _))
    (P.monoidal.1.π₀_mk_obj_zero_eq v e)
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h
  obtain ⟨γ, h₀, h₁⟩ := exists_pathUple_of_π₀_mk_eq kK
    (((isEquivalentObj_iff_of_isCompleteNFoldSegal hK _ _).1 he).symm.trans (h.symm.trans
      ((isEquivalentObj_iff_of_isCompleteNFoldSegal hK _ _).1 hv)))
  obtain ⟨ℓ', t⟩ := exists_corresponds (p := pathUple.ev _ 0) (q := pathUple.ev _ 1)
    (kanComplex_pathUple kK) kK (fun M => isWeakEquivalence_pathSpace_ev _ 0) h₀ h₁ ℓ
  obtain ⟨i⟩ := nonempty_idHom_iso_one P catCVect
  obtain ⟨η, hη⟩ := (P.isCatC.two_bijective _ _).2 (i.inv ≫ hoCat.homMk ℓ' ≫ i.hom)
  have := FurtherProofs.TVRT.isEquivalence_evalLine catCVect
  let V := FurtherProofs.TVRT.evalLine catCVect
  obtain ⟨z, hz⟩ := FurtherProofs.TVRT.bijective_algebraMap_line.2 (V.map η)
  obtain rfl : η = scalarTwo z (𝟙 catCVect) := V.map_injective hz.symm
  exact ⟨z, catCVect, γ, h₀, h₁, ℓ', t, i, by simp only [hη, Iso.hom_inv_id_assoc]⟩

/-- The identity induces the identity of the endomorphisms of identities. -/
theorem endIdMap_id {Y : NUpleSimplicialSpace.{0} 2} {y : Y.Obj} (h : objMap (𝟙 Y) y = y) :
    endIdMap (𝟙 Y) h = 𝟙 _ := by
  have key : ∀ g : Y.homSpace y y ⟶ Y.homSpace y y, g = 𝟙 _ →
      ∀ k k' : objMap g (Y.idHom y) = Y.idHom y, homSpaceMapOfEq g k k' = 𝟙 _ := by
    rintro _ rfl k k'
    exact homSpaceMapOfEq_id _ _ k k'
  exact key _ (homSpaceMapOfEq_id y y h h) _ _

/-- Under two identities exactly the endomorphisms of one class correspond. -/
theorem corresponds_id_iff {Y : NUpleSimplicialSpace.{0} 2} {y : Y.Obj} (h : objMap (𝟙 Y) y = y)
    (ℓ ℓ' : (endId Y y).Obj) :
    Corresponds (𝟙 Y) (𝟙 Y) h h ℓ ℓ' ↔ SSet.π₀.mk ℓ = SSet.π₀.mk ℓ' := by
  unfold Corresponds
  rw [endIdMap_id]
  exact ⟨fun ⟨_, h, h'⟩ => h.symm.trans h', fun h => ⟨ℓ, rfl, h⟩⟩

end Numbers

section Linear

/-! ### Linear functors -/

/-- The threefold loops are the endomorphisms of the identity of the identity. -/
theorem iteratedLooping_three {X : NUpleSimplicialSpace.{u} 3} (x : X.Obj) :
    iteratedLooping (n := 0) 3 X x = endId (X.homSpace x x) (X.idHom x) :=
  rfl

/-- The map of threefold loops. -/
theorem iteratedLoopingMap_three {X Y : NUpleSimplicialSpace.{u} 3} (φ : X ⟶ Y) {x : X.Obj}
    {y : Y.Obj} (h : objMap φ x = y) :
    iteratedLoopingMap (n := 0) 3 φ h =
      endIdMap (homSpaceMapOfEq φ h h) (objMap_homSpaceMapOfEq_idHom φ h) :=
  rfl

/-- Along all paths to the unit a 3-endomorphism is moved to the same class. -/
theorem π₀_mk_eq_of_corresponds {Y : NUpleSimplicialSpace.{1} 3}
    (kY : ∀ M, SSet.KanComplex (Y.obj M)) {x y : Y.Obj} (hy : IsSimpleAt 3 Y y)
    {γ γ' : (pathUple Y).Obj} (h₀ : objMap (pathUple.ev _ 0) γ = x)
    (h₁ : objMap (pathUple.ev _ 1) γ = y) (h₀' : objMap (pathUple.ev _ 0) γ' = x)
    (h₁' : objMap (pathUple.ev _ 1) γ' = y) {a : (endId (Y.homSpace x x) (Y.idHom x)).Obj}
    {ℓ ℓ' : (endId (Y.homSpace y y) (Y.idHom y)).Obj}
    (t : Corresponds (homSpaceMapOfEq (pathUple.ev Y 0) h₀ h₀)
      (homSpaceMapOfEq (pathUple.ev Y 1) h₁ h₁) (objMap_homSpaceMapOfEq_idHom _ h₀)
      (objMap_homSpaceMapOfEq_idHom _ h₁) a ℓ)
    (t' : Corresponds (homSpaceMapOfEq (pathUple.ev Y 0) h₀' h₀')
      (homSpaceMapOfEq (pathUple.ev Y 1) h₁' h₁') (objMap_homSpaceMapOfEq_idHom _ h₀')
      (objMap_homSpaceMapOfEq_idHom _ h₁') a ℓ') : SSet.π₀.mk ℓ = SSet.π₀.mk ℓ' := by
  have key : ∀ (a : (iteratedLooping (n := 0) 3 Y x).Obj)
      (ℓ ℓ' : (iteratedLooping (n := 0) 3 Y y).Obj) (_ : IsTransport (n := 0) 3 a ℓ)
      (_ : IsTransport (n := 0) 3 a ℓ'), SSet.π₀.mk ℓ = SSet.π₀.mk ℓ' := by
    intro a ℓ ℓ' t t'
    obtain ⟨β, g₀, g₁, h⟩ := (isTransport_iff _ _).1 ((t.symm kY).trans kY t')
    exact hy β g₀ g₁ _ _ h
  dsimp only [IsTransport, iteratedLooping_three, iteratedLoopingMap_three] at key
  exact key a ℓ ℓ' ⟨γ, h₀, h₁, t⟩ ⟨γ', h₀', h₁', t'⟩

variable {K : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2} {P P' : CatCPresentation K}

/-- A 3-endomorphism can be moved along every path. -/
theorem exists_movesTo {X : NUpleSimplicialSpace.{0} 3} {Y : NUpleSimplicialSpace.{u} 3}
    (kY : ∀ M, SSet.KanComplex (Y.obj M)) {y : Y.Obj} (η : X ⋙ SSet.uliftFunctor.{u} ⟶ Y)
    {v : X.Obj} {γ : (pathUple Y).Obj}
    (h₀ : objMap (pathUple.ev _ 0) γ = objMap η (ULift.up v))
    (h₁ : objMap (pathUple.ev _ 1) γ = y) (ℓ : (endId (X.homSpace v v) (X.idHom v)).Obj) :
    ∃ ℓ', MovesTo η h₀ h₁ ℓ ℓ' :=
  exists_corresponds (fun M => kanComplex_homSpace_obj (kanComplex_pathUple kY) _ _ M)
    (fun M => kanComplex_homSpace_obj kY _ _ M)
    (isWeakEquivalence_homSpaceMapOfEq_app (pathUple.ev _ 0) h₀ h₀ (kanComplex_pathUple kY) kY
      fun _ => isWeakEquivalence_pathSpace_ev _ 0) _ _ _

/-- Along every path from a simple object `v` to itself a 3-endomorphism is moved to those of its
own class. -/
theorem movesTo_lower_iff {X : NUpleSimplicialSpace.{0} 3} (kX : ∀ M, SSet.KanComplex (X.obj M))
    {v : X.Obj} (hv : IsSimpleAt 3 X v) {γ : (pathUple X).Obj}
    (h₀ : objMap (pathUple.ev _ 0) γ = v) (h₁ : objMap (pathUple.ev _ 1) γ = v)
    (ℓ ℓ' : (endId (X.homSpace v v) (X.idHom v)).Obj) :
    MovesTo (lower X) h₀ h₁ ℓ ℓ' ↔ SSet.π₀.mk ℓ = SSet.π₀.mk ℓ' := by
  have e : objMap (endIdOfLift (homSpaceOfLift (lower X) rfl rfl)
      (objMap_homSpaceOfLift_idHom (lower X) rfl)) (ULift.up ℓ) = ℓ :=
    congrArg (fun t => objMap t (ULift.up ℓ)) (homSpaceOfLift_eq_lower (homSpaceOfLift_eq_lower
      (homSpaceOfLift_lower X v v) _ _) _ _)
  have key {ℓ' : (endId (X.homSpace v v) (X.idHom v)).Obj} (t : MovesTo (lower X) h₀ h₁ ℓ ℓ') :
      SSet.π₀.mk ℓ = SSet.π₀.mk ℓ' := by
    have key : ∀ (ℓ ℓ' : (iteratedLooping (n := 0) 3 X v).Obj)
        (L : (iteratedLooping (n := 0) 3 (pathUple X) γ).Obj),
        IsEquivalentObj (iteratedLooping (n := 0) 3 X v)
          (objMap (iteratedLoopingMap 3 (pathUple.ev X 0) h₀) L) ℓ →
        IsEquivalentObj (iteratedLooping (n := 0) 3 X v)
          (objMap (iteratedLoopingMap 3 (pathUple.ev X 1) h₁) L) ℓ' →
        SSet.π₀.mk ℓ = SSet.π₀.mk ℓ' := fun ℓ ℓ' L e₀ e₁ =>
      hv γ h₀ h₁ _ _ ⟨SSet.π₀.mk L, (loopClassMap_mk _ h₀ L).trans e₀,
        (loopClassMap_mk _ h₁ L).trans e₁⟩
    dsimp only [iteratedLooping_three, iteratedLoopingMap_three] at key
    obtain ⟨L, e₀, e₁⟩ := t
    exact key ℓ ℓ' L (e ▸ e₀) e₁
  refine ⟨key, fun h => ?_⟩
  have ht : ∃ ℓ₁, MovesTo (lower X) h₀ h₁ ℓ ℓ₁ :=
    exists_corresponds (fun M => kanComplex_homSpace_obj (kanComplex_pathUple kX) _ _ M)
      (fun M => kanComplex_homSpace_obj kX _ _ M)
      (isWeakEquivalence_homSpaceMapOfEq_app (pathUple.ev _ 0) h₀ h₀ (kanComplex_pathUple kX) kX
        fun _ => isWeakEquivalence_pathSpace_ev _ 0) _ _ _
  obtain ⟨ℓ₁, t⟩ := ht
  have h₁ : SSet.π₀.mk ℓ₁ = SSet.π₀.mk ℓ' := (key t).symm.trans h
  obtain ⟨L, e₀, e₁⟩ := t
  exact ⟨L, e₀, e₁.trans h₁⟩

/-- The same for every map `η` that forgets the lift: a 3-endomorphism is moved as itself. -/
theorem movesTo_iff {X : NUpleSimplicialSpace.{0} 3} (kX : ∀ M, SSet.KanComplex (X.obj M))
    {v : X.Obj} (hv : IsSimpleAt 3 X v) (η : X ⋙ SSet.uliftFunctor.{0} ⟶ X)
    (hη : ∀ K q z, ((η.app K).app q) z = ULift.down z) {γ : (pathUple X).Obj}
    (h₀ : objMap (pathUple.ev _ 0) γ = objMap η (ULift.up v)) (h₁ : objMap (pathUple.ev _ 1) γ = v)
    (ℓ ℓ' : (endId (X.homSpace v v) (X.idHom v)).Obj) :
    MovesTo η h₀ h₁ ℓ ℓ' ↔ SSet.π₀.mk ℓ = SSet.π₀.mk ℓ' := by
  obtain rfl : η = lower X := by
    ext K q z
    exact hη K q z
  exact movesTo_lower_iff kX hv h₀ h₁ ℓ ℓ'

/-- A 3-endomorphism that is moved to the unit along two paths is the same number of `Cat_ℂ` for
both. -/
theorem eq_of_movesTo {X : NUpleSimplicialSpace.{0} 3} {Y : NUpleSimplicialSpace.{1} 3}
    (kY : ∀ M, SSet.KanComplex (Y.obj M)) {y : Y.Obj} (hy : IsSimpleAt 3 Y y)
    (η : X ⋙ SSet.uliftFunctor.{1} ⟶ Y) {v : X.Obj} {γ γ' : (pathUple Y).Obj}
    (h₀ : objMap (pathUple.ev _ 0) γ = objMap η (ULift.up v)) (h₁ : objMap (pathUple.ev _ 1) γ = y)
    (h₀' : objMap (pathUple.ev _ 0) γ' = objMap η (ULift.up v))
    (h₁' : objMap (pathUple.ev _ 1) γ' = y) {f : Y.homSpace y y ⟶ K.obj (1 : ℕ)}
    (hf : IsUnitObj K (objMap f (Y.idHom y)))
    (ℓ : (endId (X.homSpace v v) (X.idHom v)).Obj) {z w : ℂ}
    (h : ∀ ℓ', MovesTo η h₀ h₁ ℓ ℓ' → P.IsNumber z (objMap (endIdMap f rfl) ℓ'))
    (h' : ∀ ℓ', MovesTo η h₀' h₁' ℓ ℓ' → P.IsNumber w (objMap (endIdMap f rfl) ℓ')) : z = w := by
  obtain ⟨ℓ₁, t₁⟩ := exists_movesTo kY η h₀ h₁ ℓ
  obtain ⟨ℓ₂, t₂⟩ := exists_movesTo kY η h₀' h₁' ℓ
  have e : SSet.π₀.mk ℓ₁ = SSet.π₀.mk ℓ₂ := π₀_mk_eq_of_corresponds kY hy h₀ h₁ h₀' h₁' t₁ t₂
  exact eq_of_isNumber P hf (isNumber_congr P
    (congrArg (SSet.mapπ₀ ((endIdMap f rfl).app (op (zeroIndex 0)))) e) (h ℓ₁ t₁)) (h' ℓ₂ t₂)

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {E : FusEmbedding C}
  {D : SegalGamma ⥤ NUpleSimplicialSpace.{1} (2 + 1)} {e : (D.obj (0 : ℕ)).Obj}

/-- The identity of the unit is a unit object of the loops. -/
theorem isUnitObj_idHom (hD : IsSymmetricMonoidal D) (e : (D.obj (0 : ℕ)).Obj) :
    IsUnitObj (loopGamma 1 D e) ((D.obj (1 : ℕ)).idHom (gammaBase D e (1 : ℕ))) := by
  refine ⟨hD.loopGamma (k := 1) e, (D.obj (0 : ℕ)).idHom (gammaBase D e (0 : ℕ)), ?_⟩
  have h := objMap_homSpaceMapOfEq_idHom (D.map (SegalGamma.unitHom (1 : ℕ)))
    (objMap_map_gammaBase D e (SegalGamma.unitHom (1 : ℕ)))
  exact h ▸ IsEquivalentObj.refl _ _

/-- If the numbers of a second presentation of `Cat_ℂ` are those of the first changed by a map `s`,
then a functor is linear for both of them only if `s` changes no number. -/
theorem eq_id_of_isLinearAlong (hD : IsSymmetricMonoidal D)
    (kD : ∀ (m : SegalGamma) M, SSet.KanComplex ((D.obj m).obj M))
    (η : E.model.obj (1 : ℕ) ⋙ SSet.uliftFunctor.{1} ⟶ D.obj (1 : ℕ))
    (b : (E.model.obj (0 : ℕ)).Obj) {f : loopGamma 1 D e ⟶ K} {s : ℂ → ℂ}
    (hs : ∀ (z : ℂ) {x : (K.obj (1 : ℕ)).Obj} (ℓ : (endId (K.obj (1 : ℕ)) x).Obj),
      P'.IsNumber z ℓ → P.IsNumber (s z) ℓ)
    (h : IsLinearAlong η b P f) (h' : IsLinearAlong η b P' f) : s = id := by
  funext z
  obtain ⟨γ, h₀, h₁, h⟩ := h
  obtain ⟨γ', h₀', h₁', h'⟩ := h'
  obtain ⟨ℓ, hℓ⟩ := exists_isNumber E z (gammaBase E.model b (1 : ℕ))
  have hx := (isUnitObj_idHom hD e).map f P.monoidal.1
  have hy := hD.isSimpleAt_gammaBase (k := 3) kD e rfl
  exact eq_of_movesTo (kD (1 : ℕ)) hy η h₀' h₁' h₀ h₁ hx ℓ
    (fun ℓ' t => hs z _ (h' z ℓ ℓ' hℓ t)) (fun ℓ' t => h z ℓ ℓ' hℓ t)

/-- When the labels of `Cat_ℂ` are changed by an automorphism `σ` of the field of complex numbers,
the functor of an identification is linear only if `σ` is the identity. -/
theorem isLinearLoopMap_relabel_iff
    (hE : IsSymmetricMonoidal (symmMonoidalFun.resolution (liftGamma.{1} E.model)))
    {T : (symmMonoidalFun (HigherBord.PBordFrGamma 3 3) E.model).Obj} (J : FullyFaithfulLoopMap T)
    (σ : ℂ ≃+* ℂ) : IsLinearLoopMap T (relabel σ J.catC) J.toCatC ↔ σ = RingEquiv.refl ℂ := by
  refine ⟨fun h => RingEquiv.ext (congrFun (eq_id_of_isLinearAlong hE
    (fun _ _ => kanComplex_kanReplacement_obj _) _ _ (fun _ _ _ => isNumber_relabel σ) h
      J.linearEquiv.2)), ?_⟩
  rintro rfl
  obtain ⟨γ, h₀, h₁, h⟩ := J.linearEquiv.2
  exact ⟨γ, h₀, h₁, fun z ℓ ℓ' hz t => isNumber_relabel (RingEquiv.refl ℂ) (h z ℓ ℓ' hz t)⟩

/-- So the complex conjugate of an identification is not one. -/
theorem not_isLinearLoopMap_conj
    (hE : IsSymmetricMonoidal (symmMonoidalFun.resolution (liftGamma.{1} E.model)))
    {T : (symmMonoidalFun (HigherBord.PBordFrGamma 3 3) E.model).Obj} (J : FullyFaithfulLoopMap T) :
    ¬ IsLinearLoopMap T (relabel (starRingAut : ℂ ≃+* ℂ) J.catC) J.toCatC := by
  intro h
  have := RingEquiv.congr_fun ((isLinearLoopMap_relabel_iff hE J _).1 h) Complex.I
  simp [Complex.ext_iff] at this
  norm_num at this

/-- A 3-endomorphism that is a number of `Cat_ℂ` when moved along one path to a simple object is the
same number when moved along another one. -/
theorem isNumber_of_movesTo {X : NUpleSimplicialSpace.{0} 3} {Y : NUpleSimplicialSpace.{1} 3}
    (kY : ∀ M, SSet.KanComplex (Y.obj M)) {y : Y.Obj} (hy : IsSimpleAt 3 Y y)
    {η : X ⋙ SSet.uliftFunctor.{1} ⟶ Y} {v : X.Obj} {γ γ' : (pathUple Y).Obj}
    {h₀ : objMap (pathUple.ev _ 0) γ = objMap η (ULift.up v)} {h₁ : objMap (pathUple.ev _ 1) γ = y}
    {h₀' : objMap (pathUple.ev _ 0) γ' = objMap η (ULift.up v)}
    {h₁' : objMap (pathUple.ev _ 1) γ' = y} {f : Y.homSpace y y ⟶ K.obj (1 : ℕ)}
    {ℓ : (endId (X.homSpace v v) (X.idHom v)).Obj} {ℓ' : (endId (Y.homSpace y y) (Y.idHom y)).Obj}
    {z : ℂ} (h : ∀ ℓ', MovesTo η h₀ h₁ ℓ ℓ' → P.IsNumber z (objMap (endIdMap f rfl) ℓ'))
    (t : MovesTo η h₀' h₁' ℓ ℓ') : P.IsNumber z (objMap (endIdMap f rfl) ℓ') := by
  obtain ⟨ℓ₁, t₁⟩ := exists_movesTo kY η h₀ h₁ ℓ
  have e : SSet.π₀.mk ℓ₁ = SSet.π₀.mk ℓ' := π₀_mk_eq_of_corresponds kY hy h₀ h₁ h₀' h₁' t₁ t
  exact isNumber_congr P (congrArg (SSet.mapπ₀ ((endIdMap f rfl).app (op (zeroIndex 0)))) e)
    (h ℓ₁ t₁)

/-- A linear functor takes numbers to the same numbers along every path to the unit. -/
theorem isNumber_of_isLinearAlong (hD : IsSymmetricMonoidal D)
    (kD : ∀ (m : SegalGamma) M, SSet.KanComplex ((D.obj m).obj M))
    (η : E.model.obj (1 : ℕ) ⋙ SSet.uliftFunctor.{1} ⟶ D.obj (1 : ℕ))
    (b : (E.model.obj (0 : ℕ)).Obj) {f : loopGamma 1 D e ⟶ K} (h : IsLinearAlong η b P f)
    (γ : (pathUple (D.obj (1 : ℕ))).Obj)
    (h₀ : objMap (pathUple.ev _ 0) γ = objMap η (ULift.up (gammaBase E.model b (1 : ℕ))))
    (h₁ : objMap (pathUple.ev _ 1) γ = gammaBase D e (1 : ℕ)) (z : ℂ)
    (ℓ : (endId ((E.model.obj (1 : ℕ)).homSpace _ _) ((E.model.obj (1 : ℕ)).idHom _)).Obj)
    (ℓ' : (endId ((D.obj (1 : ℕ)).homSpace _ _) ((D.obj (1 : ℕ)).idHom _)).Obj)
    (hz : E.IsNumber z ℓ) (t : MovesTo η h₀ h₁ ℓ ℓ') :
    P.IsNumber z
      (objMap (endIdMap (Y := (D.obj (1 : ℕ)).homSpace _ _) (f.app (1 : ℕ)) rfl) ℓ') := by
  obtain ⟨γ', h₀', h₁', h⟩ := h
  have hy := hD.isSimpleAt_gammaBase (k := 3) kD e rfl
  exact isNumber_of_movesTo (kD (1 : ℕ)) hy (fun ℓ' t => h z ℓ ℓ' hz t) t

end Linear

section Truncation

variable {K : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2}

/-- The truncation is the strict map of loopings followed by the given functor. -/
theorem truncationAlong_eq_ofNatTrans (T : (symmMonoidalFun (HigherBord.PBordFrGamma 3 3) A).Obj)
    (f : truncationTarget emptyBordBase (liftedTheory T) ⟶ K) :
    truncationAlong T f = symmMonoidalFun.ofNatTrans
      (loopGammaMap 1 (symmMonoidalFun.strictify (liftedTheory T)) (e := emptyBordBase) rfl ≫
        f) := by
  show (coherentNat.postcomp _ _).app _ (coherentNat.ofNatTrans _) = _
  refine (coherentNat.postcomp_ofNatTrans _ _).trans ?_
  unfold symmMonoidalFun.ofNatTrans
  congr 1

/-- The cell of a 3-category that lies under a cell of the endomorphisms of its unit. -/
def underCell {F : SegalGamma ⥤ NUpleSimplicialSpace.{1} 3} {e : (F.obj (0 : ℕ)).Obj}
    {k : Fin 2 → SimplexCategory} (z : (((loopGamma 1 F e).obj (1 : ℕ)).obj (op k)) _⦋0⦌) :
    ((F.obj (1 : ℕ)).obj (op (loopIndex 1 k))) _⦋0⦌ :=
  (iteratedLooping.toCell 1 _ _ k).app (op ⦋0⦌) z

/-- A cell of a 3-category, read in its resolution. -/
def resolved {C : SegalGamma ⥤ NUpleSimplicialSpace.{1} 3} {k : (Fin 3 → SimplexCategory)ᵒᵖ}
    (c : ((C.obj (1 : ℕ)).obj k) _⦋0⦌) :
    (((symmMonoidalFun.resolution C).obj (1 : ℕ)).obj k) _⦋0⦌ :=
  (((symmMonoidalFun.resolutionUnit C).app (1 : ℕ)).app k).app (op ⦋0⦌) c

/-- The truncation at a cell of the bordisms of dimensions one to three is the image of an
endomorphism of the unit that lies over the value of `T` at the bordism, up to a path. -/
theorem exists_evalAt_truncationAlong (f : truncationTarget emptyBordBase (liftedTheory T) ⟶ K)
    (k : Fin 2 → SimplexCategory) (p : ((framedBordLoop.{1}.obj (1 : ℕ)).obj (op k)) _⦋0⦌) :
    ∃ z : (((truncationTarget emptyBordBase (liftedTheory T)).obj (1 : ℕ)).obj (op k)) _⦋0⦌,
      (symmMonoidalFun.evalAt K (op k) p).app (op ⦋0⦌) (truncationAlong T f) =
          ((f.app (1 : ℕ)).app (op k)).app (op ⦋0⦌) z ∧
        SSet.π₀.mk (underCell z) = SSet.π₀.mk (resolved ((symmMonoidalFun.evalAt (liftGamma.{1} A) _
          (underCell (F := framedBordThree) p)).app (op ⦋0⦌) (liftedTheory T))) := by
  refine ⟨(((loopGammaMap 1 (symmMonoidalFun.strictify (liftedTheory T))
    (e := emptyBordBase) rfl).app (1 : ℕ)).app (op k)).app (op ⦋0⦌) p, ?_, ?_⟩
  · rw [truncationAlong_eq_ofNatTrans]
    exact MonoidalFunSanity.evalAt_ofNatTrans _ _ _
  · refine (congrArg (fun t => SSet.π₀.mk (t.app (op ⦋0⦌) p))
      (LoopGammaSanity.loopGammaMap_toCell (k := 1) (symmMonoidalFun.strictify (liftedTheory T))
        (e := emptyBordBase) rfl (1 : ℕ) k)).trans ?_
    exact symmMonoidalFun.π₀_mk_strictify (liftedTheory T) (1 : ℕ) (op (loopIndex 1 k)) _

/-- For a theory given by a strict map `a` it lies over the value of `a` itself. -/
theorem exists_evalAt_truncationAlong_ofNatTrans (a : HigherBord.PBordFrGamma 3 3 ⟶ A)
    (f : truncationTarget emptyBordBase (liftedTheory (symmMonoidalFun.ofNatTrans a)) ⟶ K)
    (k : Fin 2 → SimplexCategory) (p : ((framedBordLoop.{1}.obj (1 : ℕ)).obj (op k)) _⦋0⦌) :
    ∃ z : (((truncationTarget emptyBordBase
        (liftedTheory (symmMonoidalFun.ofNatTrans a))).obj (1 : ℕ)).obj (op k)) _⦋0⦌,
      (symmMonoidalFun.evalAt K (op k) p).app (op ⦋0⦌) (truncationAlong _ f) =
          ((f.app (1 : ℕ)).app (op k)).app (op ⦋0⦌) z ∧
        underCell z = resolved (C := liftGamma.{1} A) (ULift.up (((a.app (1 : ℕ)).app _).app
          (op ⦋0⦌) (underCell (F := framedBordThree) p).down)) := by
  refine ⟨(((loopGammaMap 1 (symmMonoidalFun.strictify (liftedTheory _))
    (e := emptyBordBase) rfl).app (1 : ℕ)).app (op k)).app (op ⦋0⦌) p, ?_, ?_⟩
  · rw [truncationAlong_eq_ofNatTrans]
    exact MonoidalFunSanity.evalAt_ofNatTrans _ _ _
  · refine (congrArg (fun t => t.app (op ⦋0⦌) p) (LoopGammaSanity.loopGammaMap_toCell (k := 1)
      (symmMonoidalFun.strictify (liftedTheory (symmMonoidalFun.ofNatTrans a)))
        (e := emptyBordBase) rfl (1 : ℕ) k)).trans ?_
    exact congrArg (fun t : framedBordThree.{1} ⟶ _ => ((t.app (1 : ℕ)).app
      (op (loopIndex 1 k))).app (op ⦋0⦌) ((iteratedLooping.toCell 1 _ _ k).app (op ⦋0⦌) p))
        (symmMonoidalFun.strictify_ofNatTrans (n := 2 + 1) (F := framedBordThree.{1})
          (A := liftGamma.{1} A)
            (Functor.whiskerRight a ((Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{1, 0})))

/-- The truncation does not depend on the Kan replacement with which strict models are formed.  For
every other replacement `r` the truncation formed with it has a target equivalent to that of the
truncation, and it is followed there by the functor `Φ` that corresponds to `f`. -/
theorem exists_π₀_mk_truncationAlong_eq {R : SSet.{1} ⥤ SSet.{1}} (r : 𝟭 SSet.{1} ⟶ R)
    (hr : ∀ X, SSet.KanComplex (R.obj X) ∧ IsWeakEquivalence (r.app X))
    (f : truncationTarget emptyBordBase (liftedTheory T) ⟶ K)
    (hK : ∀ m k, SSet.KanComplex ((K.obj m).obj k)) :
    ∃ (W : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2)
      (p : truncationTarget emptyBordBase (liftedTheory T) ⟶ W)
      (q : truncationTargetBy r emptyBordBase (liftedTheory T) ⟶ W) (Φ : (symmMonoidalFun W K).Obj),
      (∀ m k, IsWeakEquivalence ((p.app m).app k) ∧ IsWeakEquivalence ((q.app m).app k)) ∧
        SSet.π₀.mk (objMap (symmMonoidalFun.precomp p K) Φ) =
          SSet.π₀.mk (symmMonoidalFun.ofNatTrans f) ∧
        SSet.π₀.mk (truncationAlong T f) = SSet.π₀.mk (objMap (symmMonoidalFun.precomp
          (truncationBy r emptyBordBase (liftedTheory T) ≫ q) K) Φ) := by
  obtain ⟨W, p, q, hp, hq, h⟩ := exists_common_truncation r (fun X => (hr X).1)
    (fun X => (hr X).2) emptyBordBase (liftedTheory T)
  obtain ⟨c, hc⟩ := (FurtherTheory.isWeakEquivalence_precomp_app p hp hK
    (op (zeroIndex 2))).bijective_mapπ₀.2 (SSet.π₀.mk (symmMonoidalFun.ofNatTrans f))
  obtain ⟨Φ, rfl⟩ := SSet.π₀.mk_surjective c
  refine ⟨W, p, q, Φ, fun m k => ⟨hp m k, hq m k⟩, hc, ?_⟩
  rw [← h, truncationAlong_eq_ofNatTrans, ← FurtherTheory.objMap_precomp_ofNatTrans]
  exact congrArg (SSet.mapπ₀ ((symmMonoidalFun.precomp _ K).app (op (zeroIndex 2)))) hc.symm

/-- Along the identity of the endomorphisms of the unit, the truncation is the truncation to
dimensions one to three of the theory, one universe up: nothing else is composed. -/
theorem truncationAlong_id (T : (symmMonoidalFun (HigherBord.PBordFrGamma 3 3) A).Obj) :
    truncationAlong T (𝟙 _) = truncation emptyBordBase (liftedTheory T) :=
  (truncationAlong_eq_ofNatTrans T _).trans
    (congrArg symmMonoidalFun.ofNatTrans (Category.comp_id _))

/-- The truncation of a theory that factors through the point is a trivial theory. -/
theorem isTrivialTheory_truncationAlong (F : pointGamma 3 ⟶ A)
    (hT : T = symmMonoidalFun.ofNatTrans (toPointGamma _ ≫ F))
    (f : truncationTarget emptyBordBase (liftedTheory T) ⟶ K) :
    symmMonoidalFun.IsTrivialTheory (truncationAlong T f) := by
  subst hT
  rw [truncationAlong_eq_ofNatTrans]
  let u := (Functor.whiskeringRight (Fin 3 → SimplexCategory)ᵒᵖ _ _).obj SSet.uliftFunctor.{1, 0}
  let G : liftGamma.{1} (pointGamma 3) ⟶ symmMonoidalFun.resolution (liftGamma.{1} A) :=
    Functor.whiskerRight F u ≫ symmMonoidalFun.resolutionUnit (liftGamma.{1} A)
  have key : ∀ S : framedBordThree.{1} ⟶ symmMonoidalFun.resolution (liftGamma.{1} A),
      S = Functor.whiskerRight (toPointGamma _) u ≫ G →
      ∀ L : loopGamma 1 _ (objMap (S.app (0 : ℕ)) emptyBordBase) ⟶ K,
        symmMonoidalFun.IsTrivialTheory (symmMonoidalFun.ofNatTrans
          (loopGammaMap 1 S (e := emptyBordBase) rfl ≫ L)) := by
    rintro _ rfl L
    refine isTrivialTheory_loopGammaMap (fun _ _ => ⟨IsTerminal.ofUniqueHom
      (fun _ => SSet.const (ULift.up (SSet.yonedaEquiv (𝟙 Δ[0])))) fun _ _ => ?_⟩) _ _ _ _
    ext q z
    exact congrArg ULift.up
      (SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _))
  exact key _ (symmMonoidalFun.strictify_ofNatTrans (n := 2 + 1) (F := framedBordThree.{1})
    (A := liftGamma.{1} A) (Functor.whiskerRight (toPointGamma _ ≫ F) u)) f

/-- The lift of the universal theory takes different values at the two circles. -/
theorem evalAt_liftedTheory_circles_ne :
    (symmMonoidalFun.evalAt (A := framedBordThree.{1}) (liftGamma.{1} (HigherBord.PBordFrGamma 3 3))
        (op (loopIndex 1 (zeroIndex 2))) (ULift.up boundingCircle)).app (op ⦋0⦌)
          (liftedTheory bordTheory) ≠
      (symmMonoidalFun.evalAt (A := framedBordThree.{1})
        (liftGamma.{1} (HigherBord.PBordFrGamma 3 3)) (op (loopIndex 1 (zeroIndex 2)))
          (ULift.up nonBoundingCircle)).app (op ⦋0⦌) (liftedTheory bordTheory) := by
  intro h
  refine FramedCircleSanity.boundingCircle_ne_nonBoundingCircle ?_
  have e := fun p => MonoidalFunSanity.evalAt_ofNatTrans (𝟙 (HigherBord.PBordFrGamma 3 3))
    (op (loopIndex 1 (zeroIndex 2))) p
  exact (e _).symm.trans ((ULift.up_injective h).trans (e _))

/-- The truncation of the universal theory takes values in different path components at the two
circles. -/
theorem π₀_evalAt_truncationAlong_circles_ne :
    SSet.π₀.mk ((symmMonoidalFun.evalAt _ (op (zeroIndex 2)) boundingCircleLoop.{1}).app (op ⦋0⦌)
        (truncationAlong bordTheory (𝟙 _))) ≠
      SSet.π₀.mk ((symmMonoidalFun.evalAt _ (op (zeroIndex 2)) nonBoundingCircleLoop.{1}).app
        (op ⦋0⦌) (truncationAlong bordTheory (𝟙 _))) := by
  intro h
  obtain ⟨z, hz, e⟩ := exists_evalAt_truncationAlong_ofNatTrans _ (𝟙 _)
    (zeroIndex 2) boundingCircleLoop.{1}
  obtain ⟨z', hz', e'⟩ := exists_evalAt_truncationAlong_ofNatTrans _ (𝟙 _)
    (zeroIndex 2) nonBoundingCircleLoop.{1}
  rw [hz, hz'] at h
  have key := @(bijective_mapπ₀_of_isWeakEquivalence
    (symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app
      (liftGamma.{1} (HigherBord.PBordFrGamma 3 3)) (1 : ℕ)
        (op (loopIndex 1 (zeroIndex 2))))).1 (SSet.π₀.mk _) (SSet.π₀.mk _)
    ((congrArg SSet.π₀.mk e).symm.trans ((congrArg (SSet.mapπ₀ (iteratedLooping.toCell 1 _ _
      (zeroIndex 2))) h).trans (congrArg SSet.π₀.mk e')))
  refine π₀_boundingCircle_ne_nonBoundingCircle ((congrArg SSet.π₀.mk
    (congrArg ULift.down FramedCircleSanity.toCell_boundingCircleLoop)).symm.trans
      ((π₀_mk_eq_of_ulift.{1} key).trans (congrArg SSet.π₀.mk
        (congrArg ULift.down FramedCircleSanity.toCell_nonBoundingCircleLoop))))

end Truncation

section Associated

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {E : FusEmbedding C}
  {T : (symmMonoidalFun (HigherBord.PBordFrGamma 3 3) E.model).Obj} (J : FullyFaithfulLoopMap T)
  {B : Type 1} [Category.{0} B] [Preadditive B] [Linear ℂ B] {b : B}
  {B' : Type 1} [Category.{0} B'] [Preadditive B'] [Linear ℂ B'] {b' : B'}

/-- The theory associated to a theory with values in `Fus` takes at every bordism of dimensions one
to three the image in `Cat_ℂ` of an endomorphism of the unit that lies over the value of `T`, up to
a path. -/
theorem exists_evalAt_truncationIn (k : Fin 2 → SimplexCategory)
    (p : ((framedBordLoop.{1}.obj (1 : ℕ)).obj (op k)) _⦋0⦌) :
    ∃ z : (((truncationTarget emptyBordBase (liftedTheory T)).obj (1 : ℕ)).obj (op k)) _⦋0⦌,
      (symmMonoidalFun.evalAt J.target (op k) p).app (op ⦋0⦌) (truncationIn T J) =
          ((J.toCatC.app (1 : ℕ)).app (op k)).app (op ⦋0⦌) z ∧
        SSet.π₀.mk (underCell z) =
          SSet.π₀.mk (resolved ((symmMonoidalFun.evalAt (liftGamma.{1} E.model) _
            (underCell (F := framedBordThree) p)).app (op ⦋0⦌) (liftedTheory T))) :=
  exists_evalAt_truncationAlong J.toCatC k p

/-- The theory `Z` in a presented `Cat_ℂ` takes the category `A` at the closed 1-manifold `p`. -/
def IsValueAt {K : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2} (P : CatCPresentation K)
    (Z : SymmMonoidalFunctor framedBordLoop.{1} K)
    (p : ((framedBordLoop.{1}.obj (1 : ℕ)).obj (op (zeroIndex 2))) _⦋0⦌) (A : CatCObj) : Prop :=
  IsEquivalentObj (K.obj (1 : ℕ)) (P.obj A)
    ((symmMonoidalFun.evalAt K (op (zeroIndex 2)) p).app (op ⦋0⦌) Z)

/-- At every closed 1-manifold it takes a finite semisimple category. -/
theorem exists_isValueAt_truncationIn
    (p : ((framedBordLoop.{1}.obj (1 : ℕ)).obj (op (zeroIndex 2))) _⦋0⦌) :
    ∃ A : CatCObj, (IsFiniteAbelian ℂ A ∧ IsSemisimple A) ∧
      IsValueAt J.catC (truncationIn T J) p A := by
  obtain ⟨z, hz, -⟩ := exists_evalAt_truncationIn J (zeroIndex 2) p
  obtain ⟨A, hA⟩ := J.catC.isCatC.obj_essSurj (objMap (J.toCatC.app (1 : ℕ)) z)
  exact ⟨A, (exists_endomorphism_iff J A).1 ⟨z, hA⟩,
    (congrArg (IsEquivalentObj _ (J.catC.obj A)) hz).mpr hA⟩

/-- For another identification it is a linearly equivalent one. -/
theorem exists_equivalence_of_isValueAt (J' : FullyFaithfulLoopMap T)
    (hT : IsCompleteNFoldSegal ((truncationTarget emptyBordBase (liftedTheory T)).obj (1 : ℕ)))
    {u : ((truncationTarget emptyBordBase (liftedTheory T)).obj (1 : ℕ)).Obj}
    (hu : IsUnitObj (truncationTarget emptyBordBase (liftedTheory T)) u)
    (p : ((framedBordLoop.{1}.obj (1 : ℕ)).obj (op (zeroIndex 2))) _⦋0⦌) {A A' : CatCObj}
    (h : IsValueAt J.catC (truncationIn T J) p A)
    (h' : IsValueAt J'.catC (truncationIn T J') p A') :
    ∃ F : A.carrier ⥤ A'.carrier, F.IsEquivalence ∧ F.Additive ∧ F.Linear ℂ := by
  have e (J : FullyFaithfulLoopMap T) {A : CatCObj} (h : IsValueAt J.catC (truncationIn T J) p A) :
      IsLabel J (objMap ((loopGammaMap 1 (symmMonoidalFun.strictify (liftedTheory T))
        (e := emptyBordBase) rfl).app (1 : ℕ)) p) A :=
    (congrArg (IsEquivalentObj _ (J.catC.obj A))
      ((congrArg _ (truncationAlong_eq_ofNatTrans T J.toCatC)).trans
        (MonoidalFunSanity.evalAt_ofNatTrans _ _ _))).mp h
  exact exists_equivalence_of_identifications J hT hu J' (e J h) (e J' h')

/-- For another identification the whole theory corresponds to it under an equivalence of the two
models of `FSCat`. -/
theorem exists_span_truncationIn (J' : FullyFaithfulLoopMap T) :
    ∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2) (p : StrictEquivalence B (fsCat J.catC))
      (q : StrictEquivalence B (fsCat J'.catC)) (Z : SymmMonoidalFunctor framedBordLoop.{1} B),
      truncationIn T J =
          (symmMonoidalFun.postcomp framedBordLoop.{1} (p.1 ≫ fsCat.ι J.catC)).app (op ⦋0⦌) Z ∧
        truncationIn T J' =
          (symmMonoidalFun.postcomp framedBordLoop.{1} (q.1 ≫ fsCat.ι J'.catC)).app (op ⦋0⦌) Z :=
  ⟨_, J.toFSCat, J'.toFSCat, liftedTruncation T, rfl, rfl⟩

/-- The theory associated to a theory that factors through the point has at the bounding circle the
category of vector spaces, with the line for the disc. -/
theorem isPointedCircleValue_truncationIn (F : pointGamma 3 ⟶ E.model)
    (hT : T = symmMonoidalFun.ofNatTrans (toPointGamma _ ≫ F)) :
    J.catC.IsPointedCircleValue (truncationIn T J) (FGModuleCat.{0} ℂ)
      (𝟙_ (FGModuleCat.{0} ℂ)) :=
  isPointedCircleValue_of_isTrivialTheory J.catC (isTrivialTheory_truncationAlong F hT J.toCatC)

/-- Two values of the associated theory at the bounding circle are linearly equivalent. -/
theorem exists_equivalence_of_values
    (h : J.catC.IsPointedCircleValue (truncationIn T J) B b)
    (h' : J.catC.IsPointedCircleValue (truncationIn T J) B' b') :
    ∃ (H : B ⥤ B') (_ : H.Additive), H.Linear ℂ ∧ H.IsEquivalence :=
  let ⟨H, hA, hL, hE, _⟩ := CircleTheorySanity.exists_equivalence_of_values _ h h'
  ⟨H, hA, hL, hE⟩

end Associated

end HigherFusion.TruncationInCatCSanity

end
