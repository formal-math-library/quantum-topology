import Canon.AlgebraicTopology.Quasicategory.ProperSmooth
import Canon.DerivedGeometry.Prestack
import Canon.InfinityCat.MappingFibration
import Canon.Lemmas.DerivedGeometry.MappingPrestack.MappingFibrationAdjunct
import Canon.Lemmas.DerivedGeometry.MappingPrestack.UncurryEquivalence
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.InitialFibre
import Canon.Lemmas.FurtherTheory.PrestackYoneda.Restriction
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.StronglyInitialContraction
import Canon.Lemmas.Quasicategory.ChainColimit
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Mapping objects over a base: tests

Over a point the mapping object is the simplicial set of maps. Over the interval it sees the
arrows out of a point, not those into it. For left fibrations it is a left fibration with the
universal property of currying, and for prestacks its points over `A` are the maps out of the
product with `Spec A`. It is the exponential of simplicial sets over the base, pulled back along the
ends of arrows and pushed forward along their starts; the exponential itself need not be a left
fibration.
-/

namespace InfinityCat.mappingFibration.Sanity

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

section OverPoint

variable {S : SSet.{u}} [∀ X : SSet.{u}, Subsingleton (X ⟶ S)] (N W : Over S)

/-- All arrows of a point are constant. -/
theorem subsingleton_arrows (X : SSet.{u}) :
    Subsingleton (X ⟶ (ihom (Δ[1] : SSet.{u})).obj S) :=
  ⟨fun _ _ ↦ MonoidalClosed.uncurry_injective (Subsingleton.elim _ _)⟩

/-- The triples over a point are pairs. -/
def triplesIso (K : SSet.{u}) (σ : K ⟶ S) :
    pullback (pullback.snd σ (arrowSource S) ≫ arrowTarget S) N.hom ≅ K ⊗ N.left where
  hom := lift (pullback.fst _ _ ≫ pullback.fst _ _) (pullback.snd _ _)
  inv := pullback.lift
    (pullback.lift (fst _ _) (fst _ _ ≫ σ ≫ constantArrows S) (Subsingleton.elim _ _))
    (snd _ _) (Subsingleton.elim _ _)
  hom_inv_id := by
    have := subsingleton_arrows (S := S)
    refine pullback.hom_ext (pullback.hom_ext ?_ ?_) ?_
    · simp only [Category.assoc, pullback.lift_fst, lift_fst, Category.id_comp]
    · exact Subsingleton.elim _ _
    · simp only [Category.assoc, pullback.lift_snd, lift_snd, Category.id_comp]
  inv_hom_id := by
    rw [comp_lift, pullback.lift_fst_assoc, pullback.lift_fst, pullback.lift_snd, lift_fst_snd]

/-- Over a point the `n`-simplices of the mapping object are the maps `Δ[n] × N ⟶ W`. -/
def simplicesEquiv (σ₀ : ∀ X : SSet.{u}, X ⟶ S) (n : SimplexCategoryᵒᵖ) :
    (mappingFibration N W).left.obj n ≃ (SSet.stdSimplex.obj n.unop ⊗ N.left ⟶ W.left) where
  toFun x := (triplesIso N _ x.base).inv ≫ x.map.left
  invFun f := ⟨σ₀ _, Over.homMk ((triplesIso N _ (σ₀ _)).hom ≫ f) (Subsingleton.elim _ _)⟩
  left_inv x := by
    obtain ⟨b, φ⟩ := x
    obtain rfl : b = σ₀ _ := Subsingleton.elim _ _
    exact congrArg (MappingSimplex.mk _) (Over.OverMorphism.ext
      ((triplesIso N _ (σ₀ _)).hom_inv_id_assoc φ.left))
  right_inv f := (triplesIso N _ (σ₀ _)).inv_hom_id_assoc f

/-- Over a point evaluation is the evaluation of maps. -/
theorem eval_overPoint (σ₀ : ∀ X : SSet.{u}, X ⟶ S) {n : SimplexCategoryᵒᵖ}
    (x : (mappingFibration N W).left.obj n) (z : N.left.obj n)
    (h : (mappingFibration N W).hom.app n x = N.hom.app n z) :
    (eval N W).left.app n (pair x z h) =
      SSet.yonedaEquiv
        (lift (𝟙 _) (SSet.yonedaEquiv.symm z) ≫ simplicesEquiv N W σ₀ n x) := by
  have h₁ : pairLeft (pair x z h) = x := by
    rw [pairLeft, pair, ← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  have h₂ : pairRight (pair x z h) = SSet.yonedaEquiv.symm z := by
    rw [pairRight, pair_snd]
  refine (evalSimplex_congr h₁ h₂ (h := pairRight_hom _) (h' := Subsingleton.elim _ _)).trans
    (congrArg SSet.yonedaEquiv ?_)
  have := subsingleton_arrows (S := S)
  change _ = lift _ _ ≫ (triplesIso N _ x.base).inv ≫ x.map.left
  simp only [← Category.assoc]
  refine congrArg (· ≫ x.map.left) (pullback.hom_ext (pullback.hom_ext ?_ ?_) ?_)
  · simp only [triplesIso, constantTriple, Category.assoc, pullback.lift_fst, lift_fst]
  · exact Subsingleton.elim _ _
  · simp only [triplesIso, constantTriple, Category.assoc, pullback.lift_snd, lift_snd]

end OverPoint

section Fibre

variable {S : SSet.{u}} {N W : Over S} (s : (Δ[0] : SSet.{u}) ⟶ S) {n : SimplexCategoryᵒᵖ}

/-- The collapse of a simplex to the point. -/
abbrev collapse (n : SimplexCategoryᵒᵖ) : SSet.stdSimplex.obj n.unop ⟶ (Δ[0] : SSet.{u}) :=
  SSet.stdSimplex.isTerminalObj₀.from _

/-- The triples over a constant simplex are the simplex times those over its point. -/
def constTriplesIso :
    pullback (pullback.snd (collapse n ≫ s) (arrowSource S) ≫ arrowTarget S) N.hom ≅
      SSet.stdSimplex.obj n.unop ⊗
        pullback (pullback.snd s (arrowSource S) ≫ arrowTarget S) N.hom where
  hom := lift (pullback.fst _ _ ≫ pullback.fst _ _) (triplesMap N (collapse n) s)
  inv := pullback.lift
    (pullback.lift (fst _ _) (snd _ _ ≫ pullback.fst _ _ ≫ pullback.snd _ _) (by
      simp only [Category.assoc, ← pullback.condition]
      simp only [← Category.assoc]
      exact congrArg (· ≫ s) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)))
    (snd _ _ ≫ pullback.snd _ _)
    (by rw [pullback.lift_snd_assoc]; simp only [Category.assoc, pullback.condition])
  hom_inv_id := by
    refine pullback.hom_ext (pullback.hom_ext ?_ ?_) ?_ <;>
      simp only [triplesMap, Category.assoc, pullback.lift_fst, pullback.lift_snd,
        pullback.lift_fst_assoc, lift_fst, lift_snd_assoc, Category.id_comp]
  inv_hom_id := by
    rw [comp_lift, pullback.lift_fst_assoc, pullback.lift_fst]
    refine (congrArg (lift (fst _ _)) ?_).trans lift_fst_snd
    refine pullback.hom_ext
      (pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_) ?_ <;>
      simp only [triplesMap, Category.assoc, pullback.lift_fst_assoc, pullback.lift_snd]

/-- The fibre over a point `s`: its `n`-simplices are the maps over `S` to `W` from `Δ[n]` times
the product over `S` of `N` and the arrows out of `s`. -/
def fibreEquiv :
    { x : MappingSimplex N W n // x.base = collapse n ≫ s } ≃
      (Over.mk (snd (SSet.stdSimplex.obj n.unop) _ ≫
        pullback.snd (pullback.snd s (arrowSource S) ≫ arrowTarget S) N.hom ≫ N.hom) ⟶ W) where
  toFun x := Over.homMk ((constTriplesIso s).inv ≫
      eqToHom (by rw [x.2]; rfl) ≫ x.1.map.left) (by
    obtain ⟨⟨b, f⟩, hb⟩ := x
    change b = _ at hb
    subst hb
    change _ ≫ 𝟙 _ ≫ f.left ≫ W.hom = _
    rw [Category.id_comp, Over.w f]
    exact pullback.lift_snd_assoc _ _ _ _ |>.trans (Category.assoc _ _ _))
  invFun f := ⟨MappingSimplex.mk _ (Over.homMk ((constTriplesIso s).hom ≫ f.left) (by
    change ((constTriplesIso s).hom ≫ f.left) ≫ W.hom = pullback.snd _ _ ≫ N.hom
    rw [Category.assoc, Over.w f]
    simp only [constTriplesIso, Over.mk_hom, lift_snd_assoc, triplesMap,
      pullback.lift_snd_assoc])), rfl⟩
  left_inv x := by
    obtain ⟨⟨b, f⟩, hb⟩ := x
    change b = _ at hb
    subst hb
    refine Subtype.ext (congrArg (MappingSimplex.mk _) (Over.OverMorphism.ext ?_))
    change (constTriplesIso s).hom ≫ (constTriplesIso s).inv ≫ 𝟙 _ ≫ f.left = f.left
    rw [Iso.hom_inv_id_assoc, Category.id_comp]
  right_inv f := Over.OverMorphism.ext (by
    change (constTriplesIso s).inv ≫ 𝟙 _ ≫ (constTriplesIso s).hom ≫ f.left = f.left
    rw [Category.id_comp, Iso.inv_hom_id_assoc])

end Fibre

section Interval

/-- A point of the interval, as a simplicial set over it. -/
abbrev point (i : Fin 2) : Over (Δ[1] : SSet.{u}) :=
  Over.mk (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1])

/-- The empty simplicial set over the interval. -/
abbrev none : Over (Δ[1] : SSet.{u}) := Over.mk (initial.to _)

/-- There is no vertex of the empty simplicial set. -/
theorem isEmpty_none : IsEmpty ((none.{u}).left _⦋0⦌) :=
  ⟨fun x ↦ (((initialIsInitial (C := SSet.{u})).isInitialObj
    ((evaluation _ (Type u)).obj (op ⦋0⦌))).to PEmpty.{u + 1} x).elim⟩

/-- The points `0` and `1` of the interval have nothing in common. -/
theorem isEmpty_pullback_point (n : SimplexCategoryᵒᵖ) :
    IsEmpty ((pullback (point.{u} 0).hom (point.{u} 1).hom).obj n) :=
  ⟨fun p ↦ absurd (congrArg (fun z ↦ SSet.stdSimplex.asOrderHom z 0)
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.condition (f := (point.{u} 0).hom) (g := (point.{u} 1).hom)) n) p))
    (by change (0 : Fin 2) ≠ 1; decide)⟩

/-- An arrow evaluated at a point of the interval. -/
theorem comp_evalAt {X Y : SSet.{u}} (g : X ⟶ (ihom (Δ[1] : SSet.{u})).obj Y)
    (i : (Δ[1] : SSet.{u}) _⦋0⦌) :
    g ≫ SSet.evalAt Y i = lift (SSet.const i) (𝟙 X) ≫ MonoidalClosed.uncurry g := by
  rw [SSet.evalAt, comp_lift_assoc, MonoidalClosed.uncurry_eq, lift_whiskerLeft_assoc,
    SSet.comp_const, Category.comp_id, Category.id_comp]

/-- No arrow of the interval goes from `1` to `0`. -/
theorem false_of_arrow (a : (Δ[0] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj Δ[1])
    (h₁ : a ≫ arrowSource Δ[1] = SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1))
    (h₀ : a ≫ arrowTarget Δ[1] = SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) : False := by
  let G : (Δ[1] : SSet.{u}) ⟶ Δ[1] :=
    lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _) ≫ MonoidalClosed.uncurry a
  have key : ∀ i : Fin 2, a ≫ SSet.evalAt Δ[1] (SSet.stdSimplex.obj₀Equiv.symm i) =
      SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) ≫ G := fun i ↦ by
    rw [comp_evalAt, comp_lift_assoc, Category.comp_id,
      SSet.stdSimplex.isTerminalObj₀.hom_ext
        (SSet.const _ ≫ SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _)]
  have val : ∀ i j : Fin 2, SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) ≫ G =
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm j) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) →
      SSet.stdSimplex.asOrderHom (SSet.yonedaEquiv G) i = j := fun i j e ↦ by
    have h : (Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op (SSet.yonedaEquiv G) =
        SSet.stdSimplex.obj₀Equiv.symm j :=
      ((NatTrans.naturality_apply G (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op _).symm.trans rfl).trans
        (congrArg SSet.yonedaEquiv e)
    exact congrArg (fun v ↦ SSet.stdSimplex.asOrderHom v 0) h
  have hm := (SSet.stdSimplex.asOrderHom (SSet.yonedaEquiv G)).monotone (Fin.zero_le (1 : Fin 2))
  rw [val 0 1 ((key 0).symm.trans h₁), val 1 0 ((key 1).symm.trans h₀)] at hm
  exact absurd hm (by decide)

/-- Maps out of the point `1` to nothing have no value at `0`: an arrow leads from `0` to `1`. -/
theorem not_exists_over_zero :
    ¬ ∃ x : (mappingFibration (point.{u} 1) none).left _⦋0⦌,
      (mappingFibration (point.{u} 1) none).hom.app _ x = SSet.stdSimplex.obj₀Equiv.symm 0 := by
  rintro ⟨⟨b, φ⟩, hb⟩
  obtain rfl : b = SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) :=
    SSet.yonedaEquiv.injective (hb.trans rfl)
  let a : (Δ[0] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj Δ[1] := MonoidalClosed.curry (fst _ _)
  have ha : ∀ i : Fin 2, a ≫ SSet.evalAt Δ[1] (SSet.stdSimplex.obj₀Equiv.symm i) =
      SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) := fun i ↦ by
    rw [comp_evalAt, MonoidalClosed.uncurry_curry, lift_fst]
  let t : (Δ[0] : SSet.{u}) ⟶
      pullback (pullback.snd (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) :
        (Δ[0] : SSet.{u}) ⟶ Δ[1]) (arrowSource Δ[1]) ≫ arrowTarget Δ[1]) (point.{u} 1).hom :=
    pullback.lift (pullback.lift (𝟙 _) a ((Category.id_comp _).trans (ha 0).symm)) (𝟙 _)
      (by rw [pullback.lift_snd_assoc]; exact (ha 1).trans (Category.id_comp _).symm)
  exact isEmpty_none.false (SSet.yonedaEquiv (t ≫ φ.left))

/-- Maps out of the point `0` to nothing have a value at `1`: no arrow leads from `1` to `0`. -/
theorem exists_over_one :
    ∃ x : (mappingFibration (point.{u} 0) none).left _⦋0⦌,
      (mappingFibration (point.{u} 0) none).hom.app _ x = SSet.stdSimplex.obj₀Equiv.symm 1 := by
  let σ : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)
  let P := pullback (pullback.snd σ (arrowSource Δ[1]) ≫ arrowTarget Δ[1]) (point.{u} 0).hom
  have hP : ∀ n, IsEmpty (P.obj n) := fun n ↦ ⟨fun p ↦ by
    let v : (Δ[0] : SSet.{u}) ⟶ P :=
      SSet.yonedaEquiv.symm (P.map (SimplexCategory.const ⦋0⦌ n.unop 0).op p)
    refine false_of_arrow (v ≫ pullback.fst _ _ ≫ pullback.snd _ _) ?_ ?_
    · rw [Category.assoc, Category.assoc, ← pullback.condition, ← Category.assoc,
        ← Category.assoc, SSet.stdSimplex.isTerminalObj₀.hom_ext
          ((v ≫ pullback.fst _ _) ≫ pullback.fst σ _) (𝟙 _), Category.id_comp]
    · rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc,
        SSet.stdSimplex.isTerminalObj₀.hom_ext (v ≫ pullback.snd _ _) (𝟙 _), Category.id_comp]
      rfl⟩
  refine ⟨⟨σ, Over.homMk
    { app n := ↾fun p ↦ ((hP n).false p).elim
      naturality n m θ := ConcreteCategory.hom_ext _ _ fun p ↦ ((hP n).false p).elim }
    (NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun p ↦
      ((hP n).false p).elim))⟩, rfl⟩

end Interval

section Uncurry

variable {S : SSet.{u}} {T T' N W : Over S}

/-- A map over `S`, as a vertex of the space of maps. -/
abbrev vertexOf {X Y : Over S} (f : X ⟶ Y) : (SSet.overSHom X Y) _⦋0⦌ :=
  (SSet.overSHomEquiv X Y f).app _ PUnit.unit

/-- On maps over `S`, composition with evaluation on spaces of maps is `uncurry`. -/
theorem uncurryMap_vertex (f : T ⟶ mappingFibration N W) :
    (uncurryMap T N W).app _ (vertexOf f) = vertexOf (uncurry f) := by
  refine Subtype.ext (Functor.HomObj.ext (funext fun n ↦ funext fun g ↦ ?_))
  refine ConcreteCategory.hom_ext _ _ fun p ↦ ?_
  refine congrArg ((evalMap N W).app n) ?_
  refine (congrArg SSet.yonedaEquiv ?_).trans
    ((SSet.yonedaEquiv_comp (SSet.yonedaEquiv.symm p) _).trans
      (congrArg _ (Equiv.apply_symm_apply _ _)))
  refine pullback.hom_ext ?_ ?_
  · refine (pullback.lift_fst _ _ _).trans (Eq.trans ?_ ((congrArg (SSet.yonedaEquiv.symm p ≫ ·)
      (pullback.lift_fst _ _ _)).symm.trans (Category.assoc _ _ _).symm))
    refine SSet.yonedaEquiv.injective ?_
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  · refine (pullback.lift_snd _ _ _).trans (Eq.trans ?_ ((congrArg (SSet.yonedaEquiv.symm p ≫ ·)
      (pullback.lift_snd _ _ _)).symm.trans (Category.assoc _ _ _).symm))
    refine SSet.yonedaEquiv.injective ?_
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

/-- Composition with evaluation is natural in the source. -/
theorem uncurry_comp (g : T' ⟶ T) (f : T ⟶ mappingFibration N W) :
    (uncurry (g ≫ f)).left =
      pullback.lift (pullback.fst T'.hom N.hom ≫ g.left) (pullback.snd T'.hom N.hom)
        (by rw [Category.assoc, Over.w g, pullback.condition]) ≫ (uncurry f).left := by
  simp only [uncurry, Over.comp_left, Over.homMk_left]
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine congrArg (· ≫ (eval N W).left) (pullback.hom_ext ?_ ?_) <;>
    simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc]

end Uncurry

section LeftFibrations

variable {S : SSet.{u}} {T N W : Over S}

/-- Into a left fibration over a quasicategory the mapping object is a left fibration. -/
theorem leftFibrations_mappingFibration [SSet.Quasicategory S] (hW : SSet.leftFibrations W.hom) :
    SSet.leftFibrations (mappingFibration N W).hom :=
  mappingFibration.leftFibrations_hom hW

/-- Currying: for left fibrations composition with evaluation is a homotopy equivalence, so the
mapping object is the exponential of the functors to spaces. -/
theorem isHomotopyEquivalence_uncurryMap_of_leftFibrations (hT : SSet.leftFibrations T.hom)
    (hW : SSet.leftFibrations W.hom) : IsHomotopyEquivalence (uncurryMap T N W) :=
  mappingFibration.isHomotopyEquivalence_uncurryMap hT hW

end LeftFibrations

section Functoriality

variable {S S' : SSet.{u}} {N W W' W'' : Over S}

/-- The value of a simplex followed by a map is the image of its value. -/
theorem evalSimplex_postcomp (f : W ⟶ W') {n : SimplexCategoryᵒᵖ} (x : MappingSimplex N W n)
    (z : SSet.stdSimplex.obj n.unop ⟶ N.left) (hz : z ≫ N.hom = x.base) :
    evalSimplex (W := W') ((postcomp N f).left.app n x) z hz =
      f.left.app n (evalSimplex x z hz) := by
  refine (congrArg SSet.yonedaEquiv ?_).trans (SSet.yonedaEquiv_comp _ _)
  change _ ≫ constantTriple N x.base ≫ x.map.left ≫ f.left = _
  simp only [Category.assoc]
  rfl

/-- Composing with an identity changes nothing. -/
theorem postcomp_id : postcomp N (𝟙 W) = 𝟙 (mappingFibration N W) := by
  refine Over.OverMorphism.ext (NatTrans.ext (funext fun n ↦
    ConcreteCategory.hom_ext _ _ fun x ↦ ?_))
  exact congrArg (MappingSimplex.mk _) (Category.comp_id _)

/-- Composing with a composite is composing twice. -/
theorem postcomp_comp (f : W ⟶ W') (f' : W' ⟶ W'') :
    postcomp N (f ≫ f') = postcomp N f ≫ postcomp N f' := by
  refine Over.OverMorphism.ext (NatTrans.ext (funext fun n ↦
    ConcreteCategory.hom_ext _ _ fun x ↦ ?_))
  exact congrArg (MappingSimplex.mk _) (Category.assoc _ _ _).symm

/-- Constant arrows go to constant arrows. -/
theorem constantArrows_map (s : S' ⟶ S) :
    constantArrows S' ≫ (ihom (Δ[1] : SSet.{u})).map s = s ≫ constantArrows S := by
  rw [constantArrows, constantArrows, ← MonoidalClosed.curry_natural_right,
    ← MonoidalClosed.curry_natural_left, whiskerLeft_snd]

/-- The value of a restriction at a point is the value at the image of the point. -/
theorem evalSimplex_comap (s : S' ⟶ S) {N₁ : Over S'} (g : (Over.map s).obj N₁ ⟶ N)
    {n : SimplexCategoryᵒᵖ} (p : (pullback (mappingFibration N W).hom s).obj n)
    (z : SSet.stdSimplex.obj n.unop ⟶ N₁.left)
    (hz : z ≫ N₁.hom = MappingSimplex.base (N := N₁) (W := (Over.pullback s).obj W)
      ((comap s g W).left.app n p))
    (hz' : (z ≫ g.left) ≫ N.hom = MappingSimplex.base (N := N) (W := W)
      ((pullback.fst (mappingFibration N W).hom s).app n p)) :
    (pullback.fst W.hom s).app n
        (evalSimplex (W := (Over.pullback s).obj W) ((comap s g W).left.app n p) z hz) =
      evalSimplex (W := W) ((pullback.fst (mappingFibration N W).hom s).app n p) (z ≫ g.left)
        hz' := by
  let x : MappingSimplex N W n := (pullback.fst (mappingFibration N W).hom s).app n p
  let σ := SSet.yonedaEquiv.symm ((pullback.snd (mappingFibration N W).hom s).app n p)
  have h : σ ≫ s = x.base := pairBase_comp s p
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
  have hz₁ : z ≫ N₁.hom = σ := hz
  have key : pullback.lift (𝟙 _) z (by simp [hz₁]) ≫ constantTriple N₁ σ ≫
        triplesAlong s g σ x.base h =
      pullback.lift (𝟙 _) (z ≫ g.left)
          (show 𝟙 _ ≫ x.base = (z ≫ g.left) ≫ N.hom from (Category.id_comp _).trans hz'.symm) ≫
        constantTriple N x.base := by
    refine pullback.hom_ext (pullback.hom_ext ?_ ?_) ?_ <;>
      simp only [triplesAlong, constantTriple, Category.assoc, pullback.lift_fst,
        pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc]
    rw [constantArrows_map, Category.id_comp, Category.id_comp, reassoc_of% h]
  refine Eq.trans ?_ ((congrArg (· ≫ x.map.left) key).trans (Category.assoc _ _ _))
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (constantTriple N₁ σ ≫ ·) (pullback.lift_fst _ _ _)))).trans ?_
  exact (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm

end Functoriality

section FibrewiseExponential

variable {S : SSet.{u}}

/-- The mapping object as a functor of its target. -/
def mappingFunctor (N : Over S) : Over S ⥤ Over S where
  obj := mappingFibration N
  map := postcomp N
  map_id _ := postcomp_id
  map_comp := postcomp_comp

/-- Maps into the mapping object are the maps out of triples: it is right adjoint to `arrowsOut`. -/
def mappingAdjunction (N : Over S) : arrowsOut N ⊣ mappingFunctor N :=
  Adjunction.mkOfHomEquiv
    { homEquiv _ _ := homEquiv.symm
      homEquiv_naturality_left_symm := adjunct_comp
      homEquiv_naturality_right _ _ := Over.OverMorphism.ext (NatTrans.ext (funext fun _ ↦
        ConcreteCategory.hom_ext _ _ fun _ ↦
          congrArg (MappingSimplex.mk _) (Category.assoc _ _ _).symm)) }

/-- The exponential of simplicial sets over `S`, whose `n`-simplices over `σ` are the maps
`Δ[n] ×_S N ⟶ W` over `S`. -/
abbrev exponential (N : Over S) : Over S ⥤ Over S :=
  Over.pullback N.hom ⋙ SSet.pushforward N.hom

/-- Maps over `S` into the exponential are maps out of the product over `S`. -/
abbrev exponentialAdjunction (N : Over S) :
    Over.pullback N.hom ⋙ Over.map N.hom ⊣ exponential N :=
  (SSet.pullbackPushforwardAdj N.hom).comp (Over.mapPullbackAdj N.hom)

/-- **Comparison with the exponential over `S`.** The mapping object is the exponential of
simplicial sets over `S`, pulled back along the ends of arrows and pushed forward along their
starts. -/
theorem nonempty_mappingFunctor_iso (N : Over S) :
    Nonempty (mappingFunctor N ≅ exponential N ⋙ Over.pullback (arrowTarget S) ⋙
      SSet.pushforward (arrowSource S)) :=
  ⟨(mappingAdjunction N).rightAdjointUniq
    (((SSet.pullbackPushforwardAdj (arrowSource S)).comp
      (Over.mapPullbackAdj (arrowTarget S))).comp (exponentialAdjunction N))⟩

variable {T N W : Over S}

/-- Restriction to the constant arrows, from the mapping object to the exponential over `S`. -/
def toExponential (N W : Over S) : mappingFibration N W ⟶ (exponential N).obj W :=
  (exponentialAdjunction N).homEquiv _ _ (eval N W)

/-- Composition with evaluation is restriction to the constant arrows followed by currying for
the exponential over `S`. -/
theorem homEquiv_uncurry (f : T ⟶ mappingFibration N W) :
    (exponentialAdjunction N).homEquiv T W (uncurry f) = f ≫ toExponential N W := by
  refine Eq.trans ?_ ((exponentialAdjunction N).homEquiv_naturality_left f (eval N W))
  refine congrArg ((exponentialAdjunction N).homEquiv T W) ?_
  refine congrArg (· ≫ eval N W) (Over.OverMorphism.ext ?_)
  rfl

end FibrewiseExponential

section Points

/-- The only map to the empty simplicial set from the product over the interval of the points `0`
and `1`. -/
def emptyMap : Over.mk (pullback.snd (point.{u} 0).hom (point.{u} 1).hom ≫ (point.{u} 1).hom) ⟶
    none :=
  Over.homMk
    { app n := ↾fun p ↦ ((isEmpty_pullback_point n).false p).elim
      naturality n _ _ :=
        ConcreteCategory.hom_ext _ _ fun p ↦ ((isEmpty_pullback_point n).false p).elim }
    (NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun p ↦
      ((isEmpty_pullback_point n).false p).elim))

/-- Currying needs a left fibration as source, and the point `0` of the interval is none: the only
map from its product with the point `1` to the empty simplicial set comes from no map to the mapping
object. -/
theorem not_surjective_uncurryMap :
    ¬ Function.Surjective ((uncurryMap (point.{u} 0) (point 1) none).app (op ⦋0⦌)) := fun h ↦ by
  obtain ⟨x, -⟩ := h (vertexOf emptyMap)
  let t : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.yonedaEquiv (𝟙 _)
  exact not_exists_over_zero ⟨x.1.app _ (𝟙 _) t, ConcreteCategory.congr_hom (x.2 _ (𝟙 _)) t⟩

/-- The exponential over the interval of the point `1` and the empty simplicial set has a vertex
over `0` and none over `1`: it is no left fibration. -/
theorem not_leftFibrations_exponential :
    ¬ SSet.leftFibrations ((exponential (point.{u} 1)).obj none).hom := by
  intro h
  let adj := exponentialAdjunction (point.{u} 1)
  let f : point.{u} 0 ⟶ (exponential (point.{u} 1)).obj none := adj.homEquiv _ _ emptyMap
  have hf : ((exponential (point.{u} 1)).obj none).hom.app _ (SSet.yonedaEquiv f.left) =
      SSet.stdSimplex.obj₀Equiv.symm 0 :=
    (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv (Over.w f))
  let e : SSet.Edge (((exponential (point.{u} 1)).obj none).hom.app _ (SSet.yonedaEquiv f.left))
      (SSet.stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{u}) _⦋0⦌) :=
    SSet.Edge.mk (SSet.stdSimplex.objEquiv.symm (𝟙 _)) (by
      rw [hf]
      refine SSet.stdSimplex.obj₀Equiv.injective ?_
      rfl) (by
      refine SSet.stdSimplex.obj₀Equiv.injective ?_
      rfl)
  obtain ⟨y, -, hy, -⟩ := h.exists_edge_lift _ e
  let g : point.{u} 1 ⟶ (exponential (point.{u} 1)).obj none :=
    Over.homMk (SSet.yonedaEquiv.symm y) (SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact hy))
  exact isEmpty_none.false (SSet.yonedaEquiv
    (pullback.lift (𝟙 (Δ[0] : SSet.{u})) (𝟙 _) rfl ≫ ((adj.homEquiv _ _).symm g).left))

/-- The mapping object of the same two is a left fibration. -/
theorem leftFibrations_mappingFibration_none :
    SSet.leftFibrations (mappingFibration (point.{u} 1) none).hom := by
  have := SSet.ChainColimit.quasicategory_stdSimplex.{u} 1
  refine leftFibrations_mappingFibration ?_
  rintro _ _ _ ⟨i, hi⟩
  exact ⟨fun {f _} _ ↦ (isEmpty_none.false ((SSet.horn.ι i (Fin.last _) hi.ne' ≫ f).app _
    (SSet.stdSimplex.obj₀Equiv.symm 0))).elim⟩

end Points

section Prestacks

open DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The identity point of `Spec A`, as a map over animated algebras from the point `A`. -/
def identityPointOver (A : (animatedAlgebras k) _⦋0⦌) :
    Over.mk (SSet.const A : Δ[0] ⟶ animatedAlgebras k) ⟶ (Prestack.Spec A).obj :=
  Over.homMk (SSet.yonedaEquiv.symm (Prestack.Spec.identityPoint A))
    (SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans
      ((congrArg _ (Equiv.apply_symm_apply _ _)).trans
        ((Prestack.Spec.proj_identityPoint A).trans (SSet.yonedaEquiv_const A).symm))))

/-- **The points of a mapping prestack.** The points over an algebra `A` of the mapping object of
prestacks `Z` and `W` are the maps `Spec A × Z ⟶ W`: from the space of maps of `Spec A` to the
mapping object, evaluation at the identity point is a trivial fibration onto the space of those
points, and composition with evaluation is a homotopy equivalence to the space of these maps. -/
theorem trivialFibrations_and_isHomotopyEquivalence_points (Z W : Prestack k)
    (A : (animatedAlgebras k) _⦋0⦌) :
    SSet.trivialFibrations
        (SSet.overSHomPrecomp (identityPointOver A) (mappingFibration Z.obj W.obj)) ∧
      IsHomotopyEquivalence (uncurryMap (Prestack.Spec A).obj Z.obj W.obj) := by
  have := animatedAlgebras.quasicategory k
  exact ⟨FurtherTheory.PrestackYoneda.trivialFibrations_overSHomPrecomp
      (leftFibrations_hom W.property) _ (HomInitial.isStronglyInitial_identity A).leftAnodyne,
    isHomotopyEquivalence_uncurryMap (Prestack.Spec A).property W.property⟩

end Prestacks

end

end InfinityCat.mappingFibration.Sanity
