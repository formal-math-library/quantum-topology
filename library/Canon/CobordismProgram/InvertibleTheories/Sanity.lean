import Canon.CobordismProgram.InvertibleTheories
import Canon.CategoryTheory.Localization.Hammock
import Canon.HigherCat.DwyerKan.Sanity
import Canon.HigherCat.InvertibleTheories
import Canon.HigherCat.DwyerKan.Witnesses.CompleteReflect
import Canon.HigherCat.DwyerKan.Witnesses.SegalEquivalentObj
import Canon.HigherCat.Gamma.Witnesses.GammaNerve
import Canon.HigherCat.FullyDualizableCategory.Sanity
import Canon.HigherCat.GammaComplete.Sanity
import Canon.HigherCat.PicardSubgroupoid.Sanity
import Canon.HigherCat.CoherentNat.Witnesses.Invariance
import Canon.CobordismProgram.InvertibleTheories.Witnesses.PicardFactor
import Canon.Lemmas.CobordismLow.DimensionOne.ComponentInclusion
import Canon.Lemmas.HigherCat.GammaMonoidComplete
import Canon.Lemmas.HigherCat.ParallelPairsDiagonal
import Canon.Lemmas.HigherCat.SegalSpaceInvariance
import Canon.Lemmas.HigherCat.GammaMonoidFunctor
import Canon.Lemmas.CobordismProgram.Invertible.ScalarLines
import Canon.Lemmas.HigherCat.DiscretePullback
import Canon.Lemmas.HigherCat.DeloopGammaMonoidal
import Canon.Lemmas.HigherCat.DualizableExamples
import Canon.Lemmas.HigherCat.NerveEquivalence
import Mathlib.AlgebraicTopology.ModelCategory.CategoryWithCofibrations

/-!
# Tests of the space of invertible theories and of `pic C`

* Its vertices are the invertible theories: the identity of the integers is one, that of the
  natural numbers is none, and neither is that of the ordered integers, whose objects are
  invertible; every theory with values in an abelian group is kept; the theory counting framed
  points with weight `c` is kept exactly when `c` is a unit.
* As values of the functor, zero is the only theory between the natural numbers.
* With values in a target, theories in one path component are kept together: the space of
  invertible theories is a union of path components of the space of all theories, with all
  higher simplices; likewise `pic` keeps every simplex with invertible vertices.
* With values in two isomorphic objects there is an edge between two different invertible
  theories, in the space and in the value of the functor: natural equivalences are kept.
* A symmetric monoidal functor of targets acts on the values of a theory.
* `pic` of a commutative monoid is its group of units: a point at `⟨0⟩`, the tuples of units at
  `⟨m⟩`, with the fold map adding; only `0` is left of the natural numbers, all of the integers.
* `pic` of the graded lines with scalar maps is not discrete: inverses are asked up to
  isomorphism, its path components are the two parities and its loops the non-zero scalars.
* For every target, `pic` is grouplike: every point has an inverse in it up to paths.
* Invertible theories are the theories that factor through the maximal Picard subgroupoid,
  naturally in the target; weak equivalences of targets act on them by weak equivalences.
* A theory with values in the graded lines on the free object is kept exactly when its value at
  the generator is an invertible line.
* A relative category has the identities among its weak equivalences: simplicial sets with their
  isomorphisms are one, with no maps at all none, nor is there one of the injections and
  surjections of types, whose composites need be neither.
* The weak equivalences of targets contain the isomorphisms, are closed under composition and
  have two out of three; between monoids they are the bijective homomorphisms; tripling the
  first degree of the graded lines is one that is no isomorphism; forgetting the order of the
  integers is none, although it is bijective on objects at every `⟨k⟩`, and neither is forgetting
  the loops of a groupoid with one object, although it is bijective on path components.
* A weak equivalence of targets is an equivalence of them: it reflects invertible objects and is
  a bijection on the path components of `pic`.
* Commutative monoids are targets, with homomorphisms as maps between them; the functor of a
  two-point set with all maps trivial is no target, and a preordered monoid is one exactly when
  its preorder is antisymmetric.
-/

namespace CobordismProgram

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
open HigherCat.NUpleSimplicialSpace

universe u

namespace InvertibleTheoriesSanity

variable {n : ℕ}

/-- The vertices of the space of invertible theories are the invertible theories. -/
theorem mem_vertices_iff (A C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (Z : (symmMonoidalFun A C).Obj) :
    Z ∈ (invertibleTheories A C).obj (op ⦋0⦌) ↔ symmMonoidalFun.IsInvertibleTheory Z := by
  have key : ∀ v : ⦋0⦌ ⟶ ⦋0⦌, (symmMonoidalFun A C).core.map v.op Z = Z := fun v => by
    rw [Subsingleton.elim v (𝟙 _), op_id, CategoryTheory.Functor.map_id]
    rfl
  exact ⟨fun h => (key (𝟙 _)) ▸ h (𝟙 _), fun h v => (key v).symm ▸ h⟩

/-- The identity theory of the natural numbers is not kept. -/
theorem id_nat_not_mem (n : ℕ) :
    symmMonoidalFun.ofNatTrans (𝟙 ((gammaConst n).obj (AddCommMonCat.of ℕ))) ∉
      (invertibleTheories ((gammaConst n).obj (AddCommMonCat.of ℕ))
        ((gammaConst n).obj (AddCommMonCat.of ℕ))).obj (op ⦋0⦌) := fun h =>
  InvertibleTheorySanity.not_isInvertibleTheory_id_gammaConst_nat n ((mem_vertices_iff _ _ _).1 h)

/-- The theory of the inclusion of the natural numbers in the integers is kept. -/
theorem natCast_mem (n : ℕ) :
    symmMonoidalFun.ofNatTrans ((gammaConst n).map (AddCommMonCat.ofHom (Nat.castAddMonoidHom ℤ))) ∈
      (invertibleTheories ((gammaConst n).obj (AddCommMonCat.of ℕ))
        ((gammaConst n).obj (AddCommMonCat.of ℤ))).obj (op ⦋0⦌) :=
  (mem_vertices_iff _ _ _).2 (InvertibleTheorySanity.isInvertibleTheory_gammaConst_natCast n)

/-- Invertible values at the objects do not suffice: the identity theory of the integers with
their order, all of whose objects are invertible, is not kept. -/
theorem id_orderedGamma_int_not_mem :
    symmMonoidalFun.ofNatTrans (𝟙 (orderedGamma (Multiplicative ℤ))) ∉
      (invertibleTheories (orderedGamma (Multiplicative ℤ))
        (orderedGamma (Multiplicative ℤ))).obj (op ⦋0⦌) := fun h =>
  InvertibleTheorySanity.not_isInvertibleTheory_id_orderedGamma_int ((mem_vertices_iff _ _ _).1 h)

/-- All theories with values in an abelian group are kept, in every degree. -/
theorem mem_of_addCommGroup (n : ℕ) (G : Type u) [AddCommGroup G]
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) {q : SimplexCategoryᵒᵖ}
    (Z : (symmMonoidalFun A ((gammaConst n).obj (AddCommMonCat.of G))).core.obj q) :
    Z ∈ (invertibleTheories A ((gammaConst n).obj (AddCommMonCat.of G))).obj q := fun _ =>
  InvertibleTheorySanity.isInvertibleTheory_gammaConst_of_addCommGroup n G A _

/-- A commutative monoid is a target. -/
def monoidTarget (n : ℕ) (M : Type u) [AddCommMonoid M] : Target.{u} n :=
  ⟨(gammaConst n).obj (AddCommMonCat.of M), isSymmetricMonoidalComplete_gammaConst n M⟩

/-- A homomorphism of monoids is a map of targets. -/
def monoidTargetMap (n : ℕ) {M N : Type u} [AddCommMonoid M] [AddCommMonoid N] (f : M →+ N) :
    monoidTarget n M ⟶ monoidTarget n N :=
  ObjectProperty.homMk ((gammaConst n).map (AddCommMonCat.ofHom f))

/-- Different homomorphisms are different maps of targets. -/
theorem monoidTargetMap_injective (n : ℕ) {M N : Type u} [AddCommMonoid M] [AddCommMonoid N] :
    Function.Injective (monoidTargetMap n : (M →+ N) → _) := by
  intro f g h
  ext a
  exact congrArg (fun t : monoidTarget n M ⟶ monoidTarget n N =>
    gammaConst.toElement (objMap (t.hom.app (1 : ℕ)) (gammaConst.ofElement n _ a))) h

/-- The functor of a two-point set, with all maps trivial, is no target. -/
theorem constant_two_points_not_target (n : ℕ) :
    ¬ ∃ C : Target.{0} n, (Target.toGamma C) =
      (Functor.const SegalGamma).obj (NUpleSimplicialSpace.const n (discrete.obj Bool)) := by
  rintro ⟨C, hC⟩
  have h := (GammaCompleteSanity.isSymmetricMonoidalComplete_const_discrete_iff n Bool).1
    (hC ▸ C.property)
  obtain ⟨u⟩ := h
  exact Bool.noConfusion ((u.uniq true).trans (u.uniq false).symm)

/-- A preordered commutative monoid is a target exactly when its preorder is antisymmetric: the
values of a target are complete, so that isomorphic objects are joined by paths. -/
theorem exists_target_orderedGamma_iff (M : Type u) [CommMonoid M] [Preorder M] [MulLeftMono M] :
    (∃ C : Target.{u} 1, (Target.toGamma C) = orderedGamma M) ↔ ∀ x y : M, x ≤ y → y ≤ x → x = y := by
  rw [← GammaCompleteSanity.isSymmetricMonoidalComplete_orderedGamma_iff]
  exact ⟨fun ⟨C, hC⟩ => hC ▸ C.property, fun h => ⟨⟨_, h⟩, rfl⟩⟩

/-- In a relative category the identities are weak equivalences, and so are the composites of
weak equivalences. -/
theorem relativeCategory_id_and_comp (R : RelativeCategory.{1, 0}) :
    (∀ x : R.carrier, R.weakEquivalences (𝟙 x)) ∧
      ∀ ⦃x y z : R.carrier⦄ (f : x ⟶ y) (g : y ⟶ z),
        R.weakEquivalences f → R.weakEquivalences g → R.weakEquivalences (f ≫ g) :=
  ⟨R.isMultiplicative.id_mem, fun _ _ _ => R.isMultiplicative.comp_mem⟩

/-- Simplicial sets with their isomorphisms form a relative category; with the empty class of
maps they form none. -/
theorem relativeCategory_sSet :
    (∃ R : RelativeCategory.{1, 0}, R.carrier = SSet.{0} ∧
        ∀ ⦃x y : R.carrier⦄ (f : x ⟶ y), R.weakEquivalences f ↔ IsIso f) ∧
      ¬ ∃ R : RelativeCategory.{1, 0}, Nonempty R.carrier ∧
        ∀ ⦃x y : R.carrier⦄ (f : x ⟶ y), ¬ R.weakEquivalences f :=
  ⟨⟨⟨SSet.{0}, MorphismProperty.isomorphisms _, inferInstance⟩, rfl, fun _ _ _ => Iff.rfl⟩,
    fun ⟨R, ⟨x⟩, h⟩ => h (𝟙 x) ((relativeCategory_id_and_comp R).1 x)⟩

/-- The injections and the surjections of types together contain every identity but are not closed
under composition: no functor makes them the weak equivalences of a relative category. -/
theorem injective_or_surjective_not_weakEquivalences :
    ¬ ∃ (R : RelativeCategory.{1, 0}) (F : Type ⥤ R.carrier), ∀ ⦃X Y : Type⦄ (f : X ⟶ Y),
      R.weakEquivalences (F.map f) ↔ Function.Injective f ∨ Function.Surjective f := by
  rintro ⟨R, F, h⟩
  let f : Bool ⟶ Option Bool := ↾some
  let g : Option Bool ⟶ Bool := ↾fun o => o.isNone
  have hf := (h f).2 (Or.inl (Option.some_injective _))
  have hg := (h g).2 (Or.inr fun b => by cases b; exacts [⟨some true, rfl⟩, ⟨none, rfl⟩])
  have hfg := (relativeCategory_id_and_comp R).2 _ _ hf hg
  rw [← F.map_comp] at hfg
  rcases (h _).1 hfg with hi | hs
  · exact Bool.noConfusion (hi (a₁ := true) (a₂ := false) rfl)
  · obtain ⟨a, ha⟩ := hs true
    exact Bool.noConfusion (ha : false = true)

/-- A category with weak equivalences in Mathlib's sense, these containing the identities and
closed under composition, gives a relative category with the same weak equivalences. -/
theorem exists_relativeCategory_of_categoryWithWeakEquivalences (C : Type u) [Category.{u} C]
    [HomotopicalAlgebra.CategoryWithWeakEquivalences C]
    [(HomotopicalAlgebra.weakEquivalences C).IsMultiplicative] :
    ∃ (R : RelativeCategory.{u, u}) (e : R.carrier ≌ C), ∀ ⦃x y : R.carrier⦄ (f : x ⟶ y),
      R.weakEquivalences f ↔ HomotopicalAlgebra.weakEquivalences C (e.functor.map f) :=
  ⟨⟨C, HomotopicalAlgebra.weakEquivalences C, inferInstance⟩, CategoryTheory.Equivalence.refl,
    fun _ _ _ => Iff.rfl⟩

/-- The invertible theories here are those of `HigherCat.symmMonoidalFun.invertibleTheories`, the
functor of the target acts by `HigherCat.symmMonoidalFun.postcomp`, and `pic` of a map is the
restriction of `HigherCat.picardSubgroupoid.map` to the spaces of objects. -/
theorem agrees_with_symmMonoidalFun (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    {C C' : Target.{u} n} (G : C ⟶ C') :
    invertibleTheories A C.obj = symmMonoidalFun.invertibleTheories A C.obj ∧
      (invertibleTheoriesFunctor A).map G ≫ (invertibleTheories A (Target.toGamma C')).ι =
        (invertibleTheories A (Target.toGamma C)).ι ≫ symmMonoidalFun.postcomp A G.hom ∧
      ∀ k, ((picardGammaSpace n).map G).app k =
        ((picardSubgroupoid.map G.hom).app k).app (op (zeroIndex n)) :=
  ⟨rfl, rfl, fun _ => rfl⟩

/-- A relative category is a 1-relative category whose one subcategory consists of all maps. -/
theorem exists_nRelativeCategory_one (R : RelativeCategory.{u, u}) :
    ∃ S : NRelativeCategory R.carrier 1, S.w = R.weakEquivalences ∧ S.v 0 = ⊤ := by
  let v : Fin 1 → MorphismProperty R.carrier := fun _ => ⊤
  let w := R.weakEquivalences
  let gen {X Y : R.carrier} (f : X ⟶ Y) :=
    (Quotient.functor (NRelativeCategory.PresentationRel v w)).map
      (NRelativeCategory.ofGen f (Or.inr ⟨0, trivial⟩))
  have key : ∀ {X Y : Paths (WideSubquiver.toType R.carrier (NRelativeCategory.generators v w))}
      (p : X ⟶ Y), (Quotient.functor (NRelativeCategory.PresentationRel v w)).map p =
        gen ((NRelativeCategory.presentation v w).map ((Quotient.functor _).map p)) := by
    intro X Y p
    induction p using Quiver.Path.rec with
    | nil => exact (CategoryTheory.Quotient.sound _
        (NRelativeCategory.PresentationRel.id _ (Or.inr ⟨0, trivial⟩))).symm
    | @cons Y Z p e ih =>
      refine ((Quotient.functor (NRelativeCategory.PresentationRel v w)).map_comp p
        ((Paths.of (WideSubquiver.toType R.carrier
          (NRelativeCategory.generators v w))).map e)).trans ?_
      rw [ih]
      exact ((Quotient.functor _).map_comp _ _).symm.trans
        (CategoryTheory.Quotient.sound _
          (NRelativeCategory.PresentationRel.comp_v 0 _ e.1 trivial trivial trivial)).symm
  exact ⟨{ v := v
           w := w
           isMultiplicative_v := fun _ => inferInstance
           isMultiplicative_w := R.isMultiplicative
           w_le_v := fun _ => le_top
           full := ⟨fun {X Y} f => ⟨gen f, Category.id_comp f⟩⟩
           faithful := ⟨fun {X Y} => by
             intro a b h
             obtain ⟨p, rfl⟩ := (Quotient.functor _).map_surjective a
             obtain ⟨q, rfl⟩ := (Quotient.functor _).map_surjective b
             exact (key p).trans ((congrArg gen h).trans (key q).symm)⟩ }, rfl, rfl⟩

/-- The weak equivalences of targets are closed under composition, and if a composite and one of
its factors are weak equivalences so is the other factor; isomorphisms are among them. -/
theorem weakEquivalences_two_of_three {C C' C'' : Target.{u} n} (G : C ⟶ C') (G' : C' ⟶ C'') :
    ((Target n).weakEquivalences G → (Target n).weakEquivalences G' →
        (Target n).weakEquivalences (G ≫ G')) ∧
      ((Target n).weakEquivalences G → (Target n).weakEquivalences (G ≫ G') →
        (Target n).weakEquivalences G') ∧
      ((Target n).weakEquivalences G' → (Target n).weakEquivalences (G ≫ G') →
        (Target n).weakEquivalences G) ∧
      (IsIso G → (Target n).weakEquivalences G) :=
  ⟨fun h h' k m => (h k m).comp (h' k m),
    fun h hc k m => IsWeakEquivalence.of_comp_left (h k m) (hc k m),
    fun h' hc k m => IsWeakEquivalence.of_comp_right (h' k m) (hc k m),
    fun _ k m => by
      have : IsIso G.hom := (ObjectProperty.ι _).map_isIso G
      exact isWeakEquivalence_of_isIso _⟩

/-- Between commutative monoids the weak equivalences are the bijective homomorphisms. -/
theorem weakEquivalences_monoidTargetMap_iff (n : ℕ) {M N : Type u} [AddCommMonoid M]
    [AddCommMonoid N] (f : M →+ N) :
    (Target n).weakEquivalences (monoidTargetMap n f) ↔ Function.Bijective f := by
  constructor
  · intro h
    have hb := (isWeakEquivalence_discrete_map_iff _).1 (h (1 : ℕ) (op (zeroIndex n)))
    refine ⟨fun a b e => ?_, fun c => ?_⟩
    · exact congrFun (hb.1 (a₁ := fun _ : Fin 1 => a) (a₂ := fun _ => b) (funext fun _ => e)) 0
    · obtain ⟨x, hx⟩ := hb.2 fun _ : Fin 1 => c
      exact ⟨x 0, congrFun hx 0⟩
  · intro hf k m
    exact (isWeakEquivalence_discrete_map_iff _).2
      ⟨fun a b e => funext fun i => hf.1 (congrFun e i),
        fun c => ⟨fun i => (hf.2 (c i)).choose, funext fun i => (hf.2 (c i)).choose_spec⟩⟩

/-- There is a map of targets, bijective on the objects over every `⟨k⟩`, that is no weak
equivalence: forgetting the order of the integers.  The arrows must correspond too. -/
theorem exists_objects_bijective_not_weakEquivalence :
    ∃ (C C' : Target.{0} 1) (G : C ⟶ C'),
      (∀ k, IsWeakEquivalence ((G.hom.app k).app (op (zeroIndex 1)))) ∧
        ¬ (Target 1).weakEquivalences G := by
  let f : DiscreteOrder (Multiplicative ℤ) →* Multiplicative ℤ :=
    { toFun := fun x => x, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have hf : Monotone f := fun _ _ h => le_of_eq (congrArg f h)
  refine ⟨⟨orderedGamma (DiscreteOrder (Multiplicative ℤ)),
      (GammaCompleteSanity.isSymmetricMonoidalComplete_orderedGamma_iff _).2 fun _ _ h _ => h⟩,
    ⟨orderedGamma (Multiplicative ℤ),
      (GammaCompleteSanity.isSymmetricMonoidalComplete_orderedGamma_iff _).2
        fun _ _ h h' => le_antisymm h h'⟩,
    ObjectProperty.homMk (orderedGamma.map f hf), fun k => ?_, fun h => ?_⟩
  · refine (isWeakEquivalence_discrete_map_iff _).2 ⟨fun x y e => ?_, fun c => ?_⟩
    · refine OrderHom.ext _ _ (funext fun i => Subtype.ext ?_)
      exact congrArg (fun z => (z.toFun i).1) e
    · refine ⟨⟨fun _ => ⟨(c.toFun 0).1, (c.toFun 0).2⟩, fun _ _ _ => le_refl _⟩, ?_⟩
      refine OrderHom.ext _ _ (funext fun i => Subtype.ext ?_)
      rw [Subsingleton.elim (α := Fin 1) i 0]
      rfl
  · have hb := (isWeakEquivalence_discrete_map_iff _).1
      (h (1 : ℕ) (op fun _ : Fin 1 => ⦋1⦌))
    let z : ℤ → MonoidChain (Multiplicative ℤ) 1 := fun a =>
      MonoidChain.ofList [Multiplicative.ofAdd a] 1
    let c : Fin 2 →o MonoidChain (Multiplicative ℤ) 1 :=
      { toFun := ![z 0, z 1]
        monotone' := Fin.monotone_iff_le_succ.2 fun i => by
          obtain rfl : i = 0 := Subsingleton.elim _ _
          intro a b
          fin_cases a <;> fin_cases b <;> (simp [z, MonoidChain.ofList]; try decide) }
    obtain ⟨x, hx⟩ := hb.2 c
    have h01 : x.toFun 0 ≤ x.toFun 1 := x.monotone' (Fin.zero_le 1)
    have e : ∀ i, (x.toFun i).1 0 1 = (c.toFun i).1 0 1 := fun i =>
      congrArg (fun t : Fin 2 →o MonoidChain (Multiplicative ℤ) 1 => (t.toFun i).1 0 1) hx
    have h' : (x.toFun 0).1 0 1 = (x.toFun 1).1 0 1 := h01 0 1
    have h'' := (e 0).symm.trans (h'.trans (e 1))
    simp [c, z, MonoidChain.ofList_one_entry] at h''
    exact absurd (congrArg Multiplicative.toAdd h'') (by simp)

/-- Tripling the first degree, on tuples of graded lines. -/
def tripleLines (K : Type) [Field K] (m : ℕ) : ScalarLines K m ⥤ ScalarLines K m where
  obj x := ⟨fun i => (3 * (x.deg i).1, (x.deg i).2)⟩
  map {x y} a := ⟨a.coeff, funext fun i => by
    have h := congrFun a.kind_eq i
    simp only [Function.comp_apply, lineKind, AddMonoidHom.coe_prodMap, Prod.map,
      Nat.coe_castAddMonoidHom, AddMonoidHom.id_apply, Prod.mk.injEq, Nat.cast_mul] at h ⊢
    exact ⟨congrArg _ h.1, h.2⟩⟩

/-- Tripling the first degree of the lines is a weak equivalence of targets and no isomorphism:
no line is sent to the one of degree `(1, 0)`. -/
theorem exists_weakEquivalence_not_isIso (K : Type) [Field K] :
    ∃ G : (⟨scalarLinesNerve K, isSymmetricMonoidalComplete_scalarLinesNerve K⟩ : Target.{0} 1) ⟶
        ⟨scalarLinesNerve K, isSymmetricMonoidalComplete_scalarLinesNerve K⟩,
      (Target 1).weakEquivalences G ∧ ¬ IsIso G := by
  let α : scalarLinesGamma K ⟶ scalarLinesGamma K :=
    { app := fun m => (tripleLines K m).toCatHom
      naturality := fun m k φ => Cat.Hom.ext (ScalarLines.functor_ext (fun x => funext fun j => by
          change ((3 * (gammaPush φ.hom.toFun x.deg j).1, (gammaPush φ.hom.toFun x.deg j).2) :
            ℕ × ℕ) = gammaPush φ.hom.toFun (fun i => (3 * (x.deg i).1, (x.deg i).2)) j
          simp only [gammaPush, Prod.fst_sum, Prod.snd_sum, Finset.mul_sum]
          refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_sum, Prod.snd_sum] <;>
            exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp)
        fun _ _ _ => rfl) }
  let C : Target.{0} 1 := ⟨scalarLinesNerve K, isSymmetricMonoidalComplete_scalarLinesNerve K⟩
  let G : C ⟶ C := ObjectProperty.homMk (Functor.whiskerRight α
    (isoNerveFunctor ⋙ NUpleSimplicialSpace.ofSimplicial))
  refine ⟨G, fun m l => ?_, fun hiso => ?_⟩
  · have : (tripleLines K m).Faithful :=
      ⟨fun {x y} a b e => ScalarLines.Hom.ext ((congrArg ScalarLines.Hom.coeff e :))⟩
    have kind : ∀ (p : ℕ × ℕ), lineKind (3 * p.1, p.2) = lineKind p := fun p => by
      have h3 : (3 : ZMod 2) = 1 := rfl
      simp [lineKind, h3]
      rfl
    have : (tripleLines K m).Full :=
      ⟨fun {x y} b => ⟨⟨b.coeff, funext fun i =>
        (kind (x.deg i)).symm.trans ((congrFun b.kind_eq i).trans (kind (y.deg i)))⟩, rfl⟩⟩
    have : (tripleLines K m).EssSurj :=
      ⟨fun z => ⟨z, (ScalarLines.nonempty_iso_iff _ z).2 (funext fun i => kind (z.deg i))⟩⟩
    have : (tripleLines K m).IsEquivalence := { }
    let J : Type := Fin ((l.unop 0).len + 1)
    let E := ((Functor.whiskeringRight J _ _).obj (tripleLines K m)).asEquivalence.core
    exact @isWeakEquivalence_nerveMap_of_isEquivalence _ _ _ _ E.functor inferInstance
  · have : IsIso (Functor.whiskerRight α
        (isoNerveFunctor ⋙ NUpleSimplicialSpace.ofSimplicial)) :=
      ((ObjectProperty.ι (IsSymmetricMonoidalComplete (n := 1))).map_isIso G :)
    have hb := (isIso_iff_bijective _).1 (inferInstance : IsIso ((((Functor.whiskerRight α
      (isoNerveFunctor ⋙ NUpleSimplicialSpace.ofSimplicial)).app (1 : ℕ)).app
        (op (zeroIndex 1))).app (op ⦋0⦌)))
    obtain ⟨x, hx⟩ := hb.2 (scalarLinesNerve.object K (1, 0))
    have h := congrArg (scalarLinesNerve.degree K) hx
    change ((3 * (scalarLinesNerve.degree K x).1, (scalarLinesNerve.degree K x).2) : ℕ × ℕ) =
      (1, 0) at h
    have := congrArg Prod.fst h
    simp at this

/-- The functor out of `Γ` of an abelian group as a symmetric monoidal groupoid with one object, in
no direction: the nerves of the groups of tuples. -/
def loopsGamma : AddCommMonCat.{0} ⥤ SegalGamma ⥤ NUpleSimplicialSpace.{0} 0 :=
  gammaMon ⋙ (Functor.whiskeringRight _ _ _).obj
    (MonCat.toCat ⋙ nerveFunctor ⋙ Functor.const _)

/-- It is a target. -/
theorem isSymmetricMonoidalComplete_loopsGamma (M : Type) [AddCommGroup M] :
    IsSymmetricMonoidalComplete (loopsGamma.obj (AddCommMonCat.of M)) := by
  have hseg : ∀ m : ℕ, (Functor.pi' fun β : Fin m => segalEntry M m β).IsEquivalence := by
    intro m
    have h (β : Fin m) {X Y : SingleObj (Multiplicative (Fin m → M))} (a : X ⟶ Y) :=
      segalEntry_map M m β a 0
    refine @Functor.IsEquivalence.mk _ _ _ _ _ ⟨fun {X Y} a b e => ?_⟩ ⟨fun {X Y} g => ?_⟩
      ⟨fun Y => ⟨SingleObj.star _, ⟨eqToIso (funext fun _ => rfl)⟩⟩⟩
    · exact Multiplicative.toAdd.injective (funext fun β => (h β a).symm.trans
        ((congrArg (fun e => Multiplicative.toAdd (α := Fin 1 → M) (e β) 0) e).trans (h β b)))
    · refine ⟨Multiplicative.ofAdd fun β => Multiplicative.toAdd (α := Fin 1 → M) (g β) 0,
        funext fun β => Multiplicative.toAdd.injective (funext fun j => ?_)⟩
      obtain rfl : j = 0 := Subsingleton.elim _ _
      exact h β (X := X) (Y := Y) _
  have hs : ∀ m, IsNFoldSegal ((loopsGamma.obj (AddCommMonCat.of M)).obj m) := fun m =>
    ⟨fun i => i.elim0, fun i => i.elim0⟩
  exact ⟨⟨hs, fun m k => isWeakEquivalence_pi_lift_nerveMap (fun β => segalEntry M m β) (hseg m)⟩,
    fun m => ⟨hs m, fun k => kanComplex_nerve_of_groupoid (SingleObj (Multiplicative (Fin m → M))),
      fun i => i.elim0⟩⟩

/-- **Weak equivalences of targets are not read off path components.**  The map from the group of
two elements, as a symmetric monoidal groupoid with one object, to itself that forgets its loops is
bijective on the path components of all spaces, and no weak equivalence. -/
theorem exists_bijective_mapπ₀_not_weakEquivalence :
    ∃ (C C' : Target.{0} 0) (G : C ⟶ C'),
      (∀ k m, Function.Bijective (SSet.mapπ₀ ((G.hom.app k).app m))) ∧
        ¬ (Target 0).weakEquivalences G := by
  let C : Target.{0} 0 := ⟨_, isSymmetricMonoidalComplete_loopsGamma (ZMod 2)⟩
  refine ⟨C, C, ObjectProperty.homMk (loopsGamma.map (AddCommMonCat.ofHom 0)), fun k m =>
    bijective_mapπ₀_nerveMap_mapHom _, fun h => ?_⟩
  have h1 := ((isWeakEquivalence_nerveMap_mapHom_iff
    (AddMonoidHom.toMultiplicative ((0 : ZMod 2 →+ ZMod 2).compLeft (Fin 1)))).1
      (h (1 : ℕ) (op (zeroIndex 0)))).1
  have h2 := @h1 (Multiplicative.ofAdd fun _ => 0) (Multiplicative.ofAdd fun _ => 1) rfl
  exact zero_ne_one (congrFun (Multiplicative.ofAdd.injective h2) 0)

/-- With values in a target, a theory joined by a path to an invertible one is invertible. -/
theorem mem_of_edge (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (C : Target.{u} n)
    {Z Z' : (symmMonoidalFun A C.obj).Obj} (hZ : Z ∈ (invertibleTheories A C.obj).obj (op ⦋0⦌))
    (h : SSet.π₀.mk (X := (symmMonoidalFun A C.obj).core) Z =
      SSet.π₀.mk (X := (symmMonoidalFun A C.obj).core) Z') :
    Z' ∈ (invertibleTheories A C.obj).obj (op ⦋0⦌) := by
  have hseg : IsNFoldSegal (C.obj.obj (1 : ℕ)) := C.property.1.1 _
  have hobj : ∀ x x' : (C.obj.obj (1 : ℕ)).Obj, SSet.π₀.mk x = SSet.π₀.mk x' →
      (IsInvertibleObj C.obj x ↔ IsInvertibleObj C.obj x') := by
    intro x x' e
    rw [SSet.π₀.mk_eq_mk_iff] at e
    induction e with
    | rel a b hab =>
      have hE := isEquivalentObj_of_edge _ hab.some
      constructor
      · rintro ⟨y, p, e, h₁, h₂, h₃⟩
        exact ⟨y, p, e, h₁.trans_of_isNFoldSegal hseg hE, h₂, h₃⟩
      · rintro ⟨y, p, e, h₁, h₂, h₃⟩
        exact ⟨y, p, e, h₁.trans_of_isNFoldSegal hseg hE.symm, h₂, h₃⟩
    | refl a => exact Iff.rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  obtain ⟨h₁, h₂⟩ := (mem_vertices_iff _ _ _).1 hZ
  have key : ∀ (k : (Fin n → SimplexCategory)ᵒᵖ) (p : ((A.obj (1 : ℕ)).obj k) _⦋0⦌),
      SSet.π₀.mk ((symmMonoidalFun.evalAt C.obj k p).app (op ⦋0⦌) Z) =
        SSet.π₀.mk ((symmMonoidalFun.evalAt C.obj k p).app (op ⦋0⦌) Z') := fun k p =>
    congrArg (SSet.mapπ₀ (symmMonoidalFun.evalAt C.obj k p)) h
  refine (mem_vertices_iff _ _ _).2 ⟨fun x => ?_, fun j hj hjn f => ?_⟩
  · exact (hobj _ _ (key (op (zeroIndex n)) x)).1 (h₁ x)
  · exact (isInvertible_congr_of_π₀_mk_eq (fun _ => (C.property.2 _).2.1 _)
      (key _ f)).1 (h₂ j hj hjn f)

/-- With values in a target, a simplex of theories one vertex of which is invertible is kept:
the invertible theories form a union of path components, with all their higher simplices. -/
theorem mem_of_vertex (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (C : Target.{u} n)
    {q : SimplexCategory} (Z : (symmMonoidalFun A C.obj).core.obj (op q)) (v : ⦋0⦌ ⟶ q)
    (h : symmMonoidalFun.IsInvertibleTheory ((symmMonoidalFun A C.obj).core.map v.op Z)) :
    Z ∈ (invertibleTheories A C.obj).obj (op q) := by
  intro w
  refine (mem_vertices_iff _ _ _).1 (mem_of_edge A C ((mem_vertices_iff _ _ _).2 h) ?_)
  have key : ∀ i j : Fin (q.len + 1), i ≤ j →
      SSet.π₀.mk (X := (symmMonoidalFun A C.obj).core)
          ((symmMonoidalFun A C.obj).core.map (SimplexCategory.const ⦋0⦌ q i).op Z) =
        SSet.π₀.mk (X := (symmMonoidalFun A C.obj).core)
          ((symmMonoidalFun A C.obj).core.map (SimplexCategory.const ⦋0⦌ q j).op Z) := by
    intro i j hij
    refine SSet.π₀.sound (SSet.Edge.mk
      ((symmMonoidalFun A C.obj).core.map (SimplexCategory.mkOfLe i j hij).op Z) ?_ ?_)
    · rw [SimplicialObject.δ_def, ← Functor.map_comp_apply, ← op_comp]
      refine congrArg (fun f : ⦋0⦌ ⟶ q => (symmMonoidalFun A C.obj).core.map f.op Z) ?_
      ext k
      fin_cases k
      rfl
    · rw [SimplicialObject.δ_def, ← Functor.map_comp_apply, ← op_comp]
      refine congrArg (fun f : ⦋0⦌ ⟶ q => (symmMonoidalFun A C.obj).core.map f.op Z) ?_
      ext k
      fin_cases k
      rfl
  rw [SimplexCategory.eq_const_of_zero v, SimplexCategory.eq_const_of_zero w]
  rcases le_total (v.toOrderHom 0) (w.toOrderHom 0) with hvw | hvw
  · exact key _ _ hvw
  · exact (key _ _ hvw).symm

/-- `pic` keeps the higher simplices: a simplex of objects of a target lies in `pic` exactly when
all its vertices are invertible objects. -/
theorem exists_simplex_iff (C : Target.{u} n) {q : SimplexCategory}
    (s : (C.obj.obj (1 : ℕ)).core.obj (op q)) :
    (∃ y : (((picardGammaSpace n).obj C).obj (1 : ℕ)).obj (op q), y.1 = s) ↔
      ∀ v : ⦋0⦌ ⟶ q, IsInvertibleObj C.obj ((C.obj.obj (1 : ℕ)).core.map v.op s) :=
  (PicardSubgroupoidSanity.mem_range_inclusion_iff_forall_vertex C.obj (1 : ℕ) (op (zeroIndex n))
    s).trans (forall_congr' fun _ => PicardSubgroupoidSanity.mem_range_objMap_inclusion_iff C.obj _)

/-- A theory of bordisms: counting framed points with weight `c` is kept exactly when `c` is a
unit. -/
theorem countTrans_mem_iff {M : Type} [AddCommMonoid M] (c : M) :
    symmMonoidalFun.ofNatTrans (A := HigherBord.PBordFrGamma 0 0)
        (B := (gammaConst 0).obj (AddCommMonCat.of M))
        (HigherBord.PBordStrGamma.countTrans
          (EuclideanSpace ℝ (Fin 0)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 0))) c) ∈
      (invertibleTheories (HigherBord.PBordFrGamma 0 0)
        ((gammaConst 0).obj (AddCommMonCat.of M))).obj (op ⦋0⦌) ↔ IsAddUnit c :=
  (mem_vertices_iff _ _ _).trans (InvertibleTheorySanity.isInvertibleTheory_countTrans_iff c)

/-- Counting framed points in the integers is kept, in the natural numbers it is not. -/
theorem countTrans_one_mem_int_not_nat :
    symmMonoidalFun.ofNatTrans (A := HigherBord.PBordFrGamma 0 0)
        (B := (gammaConst 0).obj (AddCommMonCat.of ℤ))
        (HigherBord.PBordStrGamma.countTrans
          (EuclideanSpace ℝ (Fin 0)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 0))) (1 : ℤ)) ∈
      (invertibleTheories (HigherBord.PBordFrGamma 0 0)
        ((gammaConst 0).obj (AddCommMonCat.of ℤ))).obj (op ⦋0⦌) ∧
    symmMonoidalFun.ofNatTrans (A := HigherBord.PBordFrGamma 0 0)
        (B := (gammaConst 0).obj (AddCommMonCat.of ℕ))
        (HigherBord.PBordStrGamma.countTrans
          (EuclideanSpace ℝ (Fin 0)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 0))) (1 : ℕ)) ∉
      (invertibleTheories (HigherBord.PBordFrGamma 0 0)
        ((gammaConst 0).obj (AddCommMonCat.of ℕ))).obj (op ⦋0⦌) :=
  ⟨(countTrans_mem_iff _).2 (AddGroup.isAddUnit _), fun h =>
    one_ne_zero (Nat.isAddUnit_iff.1 ((countTrans_mem_iff _).1 h))⟩

/-- The functor takes the invertible theories only: between the natural numbers the zero theory
is the only one, although there is a theory for every natural number. -/
theorem subsingleton_functor_obj_nat (n : ℕ) :
    Subsingleton (((invertibleTheoriesFunctor.{0} ((gammaConst n).obj (AddCommMonCat.of ℕ))).obj
      ⟨(gammaConst n).obj (AddCommMonCat.of ℕ), isSymmetricMonoidalComplete_gammaConst n ℕ⟩)
        _⦋0⦌) := by
  refine ⟨fun Z Z' => Subtype.ext (gammaConst.functorValue_injective (funext fun a => ?_))⟩
  have key : ∀ W : (symmMonoidalFun ((gammaConst n).obj (AddCommMonCat.of ℕ))
      ((gammaConst n).obj (AddCommMonCat.of ℕ))).Obj,
      W ∈ (invertibleTheories ((gammaConst n).obj (AddCommMonCat.of ℕ))
        ((gammaConst n).obj (AddCommMonCat.of ℕ))).obj (op ⦋0⦌) →
      gammaConst.functorValue W a = 0 := fun W hW =>
    Nat.isAddUnit_iff.1 ((InvertibleTheorySanity.isInvertibleObj_gammaConst_iff ℕ _).1
      (InvertibleTheorySanity.isInvertibleObj_evalObj ((mem_vertices_iff _ _ _).1 hW)
        (gammaConst.ofElement n (op (zeroIndex n)) a)))
  exact (key _ Z.2).trans (key _ Z'.2).symm

/-- The identity of the ordered integers is no vertex of the value of the functor: the cell
clause holds there as well. -/
theorem id_orderedGamma_int_not_vertex_functor :
    ¬ ∃ y : ((invertibleTheoriesFunctor.{0} (orderedGamma (Multiplicative ℤ))).obj
        ⟨orderedGamma (Multiplicative ℤ),
          (GammaCompleteSanity.isSymmetricMonoidalComplete_orderedGamma_iff _).2
            fun _ _ h h' => le_antisymm h h'⟩) _⦋0⦌,
      y.1 = symmMonoidalFun.ofNatTrans (𝟙 (orderedGamma (Multiplicative ℤ))) := by
  rintro ⟨y, hy⟩
  exact id_orderedGamma_int_not_mem (hy ▸ y.2)

/-- `pic` of the ordered integers, whose only invertible morphisms are the identities, has an
object for every integer. -/
theorem exists_vertex_orderedGamma_int (x : Multiplicative ℤ) :
    ∃ y : (((picardGammaSpace 1).obj ⟨orderedGamma (Multiplicative ℤ),
        (GammaCompleteSanity.isSymmetricMonoidalComplete_orderedGamma_iff _).2
          fun _ _ h h' => le_antisymm h h'⟩).obj (1 : ℕ)) _⦋0⦌,
      y.1 = orderedGamma.object x :=
  (PicardSubgroupoidSanity.mem_range_objMap_inclusion_iff _ (orderedGamma.object x)).2
    ((InvertibleObjSanity.isInvertibleObj_orderedGamma_iff x).2
      ⟨x⁻¹, (mul_inv_cancel x).le, (mul_inv_cancel x).ge⟩)

/-- A map of targets acts on the values of a theory. -/
theorem map_evalAt (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) {C C' : Target.{u} n}
    (G : C ⟶ C') (Z : ((invertibleTheoriesFunctor A).obj C) _⦋0⦌)
    (k : (Fin n → SimplexCategory)ᵒᵖ) (p : ((A.obj (1 : ℕ)).obj k) _⦋0⦌) :
    (symmMonoidalFun.evalAt C'.obj k p).app (op ⦋0⦌)
        (((invertibleTheoriesFunctor A).map G).app (op ⦋0⦌) Z).1 =
      ((G.hom.app (1 : ℕ)).app k).app (op ⦋0⦌)
        ((symmMonoidalFun.evalAt C.obj k p).app (op ⦋0⦌) Z.1) :=
  congrArg (fun t => t.app (op ⦋0⦌) Z.1) (MonoidalFunSanity.postcomp_evalAt G.hom k p)

/-- Between the integers the functor has a theory for every integer, and on the map of targets
given by doubling it doubles the values. -/
theorem functor_int_values (n : ℕ) :
    (∀ a : ℤ, ∃ Z : ((invertibleTheoriesFunctor.{0} ((gammaConst n).obj (AddCommMonCat.of ℤ))).obj
        (monoidTarget n ℤ)) _⦋0⦌, gammaConst.functorValue (M := ℤ) (N := ℤ) Z.1 1 = a) ∧
      ∀ Z : ((invertibleTheoriesFunctor.{0} ((gammaConst n).obj (AddCommMonCat.of ℤ))).obj
          (monoidTarget n ℤ)) _⦋0⦌,
        gammaConst.functorValue (M := ℤ) (N := ℤ)
            (((invertibleTheoriesFunctor.{0} ((gammaConst n).obj (AddCommMonCat.of ℤ))).map
              (monoidTargetMap n (AddMonoidHom.id ℤ + .id ℤ))).app (op ⦋0⦌) Z).1 1 =
          gammaConst.functorValue (M := ℤ) (N := ℤ) Z.1 1 +
            gammaConst.functorValue (M := ℤ) (N := ℤ) Z.1 1 := by
  refine ⟨fun a => ⟨⟨symmMonoidalFun.ofNatTrans
    ((gammaConst n).map (AddCommMonCat.ofHom (AddMonoidHom.mulLeft a))),
      mem_of_addCommGroup n ℤ _ _⟩, ?_⟩, fun Z => ?_⟩
  · exact (congrArg gammaConst.toElement (MonoidalFunSanity.evalObj_ofNatTrans _ _)).trans
      (mul_one a)
  · unfold gammaConst.functorValue
    rw [symmMonoidalFun.evalObj_eq]
    exact congrArg gammaConst.toElement (map_evalAt _ (monoidTargetMap n _) Z _ _)

/-- The points of `pic` of a commutative monoid over `⟨m⟩` are the tuples of units. -/
theorem exists_vertex_iff (n : ℕ) (M : Type u) [AddCommMonoid M] (m : ℕ) (x : Fin m → M) :
    (∃ y : (((picardGammaSpace n).obj (monoidTarget n M)).obj (m : ℕ)) _⦋0⦌,
        (show Fin m → M from y.1) = x) ↔ ∀ i, IsAddUnit (x i) :=
  PicardSubgroupoidSanity.mem_range_objMap_inclusion_gammaConst_iff_forall M m x

/-- `pic` of a commutative monoid has one point over `⟨0⟩`. -/
theorem nonempty_unique_vertex_zero (n : ℕ) (M : Type u) [AddCommMonoid M] :
    Nonempty (Unique ((((picardGammaSpace n).obj (monoidTarget n M)).obj (0 : ℕ)) _⦋0⦌)) := by
  obtain ⟨y, -⟩ := (exists_vertex_iff n M 0 Fin.elim0).2 fun i => i.elim0
  exact ⟨{ default := y, uniq := fun z => Subtype.ext (funext fun i => Fin.elim0 i) }⟩

/-- Only `0` is left of the natural numbers. -/
theorem exists_vertex_nat_iff (n : ℕ) (x : Fin 1 → ℕ) :
    (∃ y : (((picardGammaSpace n).obj (monoidTarget n ℕ)).obj (1 : ℕ)) _⦋0⦌,
        (show Fin 1 → ℕ from y.1) = x) ↔ x 0 = 0 := by
  refine (exists_vertex_iff n ℕ 1 x).trans ⟨fun h => ?_, fun h i => ?_⟩
  · obtain ⟨b, hb⟩ := (h 0).exists_neg
    omega
  · rw [Subsingleton.elim i 0, h]
    exact isAddUnit_zero

/-- `pic` of the natural numbers has one point over `⟨1⟩`. -/
theorem nonempty_unique_vertex_nat (n : ℕ) :
    Nonempty (Unique ((((picardGammaSpace n).obj
      ⟨(gammaConst n).obj (AddCommMonCat.of ℕ), isSymmetricMonoidalComplete_gammaConst n ℕ⟩).obj
        (1 : ℕ)) _⦋0⦌)) := by
  obtain ⟨y, hy⟩ := (exists_vertex_nat_iff n fun _ => 0).2 rfl
  refine ⟨{ default := y, uniq := fun z => Subtype.ext (funext fun i => ?_) }⟩
  rw [Subsingleton.elim i 0]
  exact ((exists_vertex_nat_iff n _).1 ⟨z, rfl⟩).trans
    ((exists_vertex_nat_iff n _).1 ⟨y, rfl⟩).symm

/-- All integers are kept. -/
theorem exists_vertex_int (n : ℕ) (x : Fin 1 → ℤ) :
    ∃ y : (((picardGammaSpace n).obj (monoidTarget n ℤ)).obj (1 : ℕ)) _⦋0⦌,
      (show Fin 1 → ℤ from y.1) = x :=
  (exists_vertex_iff n ℤ 1 x).2 fun _ => AddGroup.isAddUnit _

/-- The inherited product is the addition of units. -/
theorem map_fold_val (n : ℕ) (M : Type u) [AddCommMonoid M]
    (y : (((picardGammaSpace n).obj (monoidTarget n M)).obj (2 : ℕ)) _⦋0⦌) :
    (show Fin 1 → M from
        ((((picardGammaSpace n).obj (monoidTarget n M)).map SegalGamma.fold).app (op ⦋0⦌) y).1) =
      fun _ => (show Fin 2 → M from y.1) 0 + (show Fin 2 → M from y.1) 1 :=
  gammaConst_map_fold (show Fin 2 → M from y.1) (op (zeroIndex n)) (op ⦋0⦌)

/-- `pic` of a monoid is grouplike: every point over `⟨1⟩` is the first entry of a pair of
points whose product is `0`. -/
theorem exists_inverse (n : ℕ) (M : Type u) [AddCommMonoid M]
    (y : (((picardGammaSpace n).obj (monoidTarget n M)).obj (1 : ℕ)) _⦋0⦌) :
    ∃ w : (((picardGammaSpace n).obj (monoidTarget n M)).obj (2 : ℕ)) _⦋0⦌,
      (show Fin 2 → M from w.1) 0 = (show Fin 1 → M from y.1) 0 ∧
        (show Fin 2 → M from w.1) 0 + (show Fin 2 → M from w.1) 1 = 0 := by
  obtain ⟨b, hb⟩ := ((exists_vertex_iff n M 1 _).1 ⟨y, rfl⟩ 0).exists_neg
  obtain ⟨w, hw⟩ := (exists_vertex_iff n M 2 ![(show Fin 1 → M from y.1) 0, b]).2 fun i => by
    fin_cases i
    · exact (exists_vertex_iff n M 1 _).1 ⟨y, rfl⟩ 0
    · exact IsAddUnit.of_add_eq_zero _ ((add_comm _ _).trans hb)
  exact ⟨w, congrFun hw 0, by rw [congrFun hw 0, congrFun hw 1]; exact hb⟩

/-- A homomorphism acts on the units entry by entry. -/
theorem map_val (n : ℕ) {M N : Type u} [AddCommMonoid M] [AddCommMonoid N] (f : M →+ N)
    (y : (((picardGammaSpace n).obj (monoidTarget n M)).obj (1 : ℕ)) _⦋0⦌) :
    (show Fin 1 → N from
        ((((picardGammaSpace n).map (monoidTargetMap n f)).app (1 : ℕ)).app (op ⦋0⦌) y).1) =
      fun i => f ((show Fin 1 → M from y.1) i) :=
  rfl

/-- An object over `⟨k⟩` is kept when all its images over `⟨1⟩` are invertible objects. -/
theorem exists_vertex_of_images (C : Target.{u} n) {k : ℕ} (s : (C.obj.obj k).Obj)
    (h : ∀ φ : @Quiver.Hom SegalGamma _ k (1 : ℕ),
      IsInvertibleObj C.obj (objMap (C.obj.map φ) s)) :
    ∃ w : (((picardGammaSpace n).obj C).obj k) _⦋0⦌, w.1 = s := by
  refine ⟨⟨s, fun φ v => ?_⟩, rfl⟩
  obtain rfl : v = 𝟙 _ := Subsingleton.elim _ _
  refine ⟨fun g => ?_, fun j _ _ g => ?_⟩
  · obtain rfl : g = 𝟙 _ := funext fun i => SimplexCategory.isTerminalZero.hom_ext _ _
    rw [PicardSubgroupoidSanity.part_id_id]
    exact h φ
  · have e : picardSubgroupoid.part C.obj φ g (𝟙 ⦋0⦌) s =
        ((C.obj.obj (1 : ℕ)).map g.op).app (op ⦋0⦌) (objMap (C.obj.map φ) s) := by
      unfold picardSubgroupoid.part
      rw [op_id, CategoryTheory.Functor.map_id]
      rfl
    rw [e]
    exact PicardSubgroupoidSanity.isInvertible_map_of_zeroIndex _ j g _

/-- `pic` of every target is grouplike: every point over `⟨1⟩` is, up to paths, the first entry
of a pair of points of `pic` whose product is joined by a path to a unit. -/
theorem exists_inverse_of_target (C : Target.{u} n)
    (y : (((picardGammaSpace n).obj C).obj (1 : ℕ)) _⦋0⦌) :
    ∃ (w : (((picardGammaSpace n).obj C).obj (2 : ℕ)) _⦋0⦌)
      (e : (((picardGammaSpace n).obj C).obj (0 : ℕ)) _⦋0⦌),
      SSet.π₀.mk (objMap (C.obj.map (SegalGamma.segalMorphism 2 0)) w.1) = SSet.π₀.mk y.1 ∧
        SSet.π₀.mk (objMap (C.obj.map TensorCat.foldMorphism) w.1) =
          SSet.π₀.mk (objMap (C.obj.map TensorCat.unitMorphism) e.1) := by
  obtain ⟨x, p, e, h0, -, hf⟩ :=
    (PicardSubgroupoidSanity.mem_range_objMap_inclusion_iff C.obj y.1).1 ⟨y, rfl⟩
  have hinv := InvertibleObjSanity.isInvertibleObj_of_isEquivalentObj_fold C.obj p e hf
  obtain ⟨w, rfl⟩ := exists_vertex_of_images C p fun φ => by
    have h3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    rcases Fin.eq_zero_or_eq_succ ((SegalGamma.homEquiv 2 1 φ).1 1) with ha | ⟨a, ha⟩ <;>
      rcases Fin.eq_zero_or_eq_succ ((SegalGamma.homEquiv 2 1 φ).1 2) with hb | ⟨b, hb⟩
    · refine PicardSubgroupoidSanity.isInvertibleObj_objMap_map_of_forall_eq_zero C.obj φ
        (fun i => ?_) _
      rcases h3 i with rfl | rfl | rfl
      · exact (SegalGamma.homEquiv 2 1 φ).2
      · exact ha
      · exact hb
    · have hφ : φ = SegalGamma.segalMorphism 2 1 := by
        refine (SegalGamma.homEquiv 2 1).injective (Subtype.ext (funext fun i => ?_))
        obtain rfl : b = 0 := Subsingleton.elim _ _
        rcases h3 i with rfl | rfl | rfl
        · exact (SegalGamma.homEquiv 2 1 φ).2
        · exact ha
        · exact hb
      rw [hφ]
      exact hinv.2
    · have hφ : φ = SegalGamma.segalMorphism 2 0 := by
        refine (SegalGamma.homEquiv 2 1).injective (Subtype.ext (funext fun i => ?_))
        obtain rfl : a = 0 := Subsingleton.elim _ _
        rcases h3 i with rfl | rfl | rfl
        · exact (SegalGamma.homEquiv 2 1 φ).2
        · exact ha
        · exact hb
      rw [hφ]
      exact hinv.1
    · have hφ : φ = TensorCat.foldMorphism := by
        refine (SegalGamma.homEquiv 2 1).injective (Subtype.ext (funext fun i => ?_))
        obtain rfl : a = 0 := Subsingleton.elim _ _
        obtain rfl : b = 0 := Subsingleton.elim _ _
        rcases h3 i with rfl | rfl | rfl
        · exact (SegalGamma.homEquiv 2 1 φ).2
        · exact ha
        · exact hb
      rw [hφ]
      exact InvertibleObjSanity.isInvertibleObj_of_isUnitObj C.obj ⟨e, IsEquivalentObj.symm hf⟩
  obtain ⟨e', rfl⟩ := exists_vertex_of_images C e fun φ =>
    InvertibleObjSanity.isInvertibleObj_of_isUnitObj C.obj
      ⟨e, by rw [isZero_segalGamma_zero.eq_of_src φ TensorCat.unitMorphism]
             exact IsEquivalentObj.refl _ _⟩
  rw [isEquivalentObj_iff_of_isCompleteNFoldSegal (C.property.2 _)] at h0 hf
  exact ⟨w, e', h0, hf⟩

/-- A map of targets that is a weak equivalence at the spaces of objects over `⟨0⟩`, `⟨1⟩` and
`⟨2⟩` reflects invertible objects. -/
theorem isInvertibleObj_of_map {C C' : Target.{u} n} (G : C ⟶ C')
    (hG : ∀ k : ℕ, IsWeakEquivalence ((G.hom.app k).app (op (zeroIndex n))))
    (x : (C.obj.obj (1 : ℕ)).Obj)
    (hx : IsInvertibleObj C'.obj (objMap (G.hom.app (1 : ℕ)) x)) : IsInvertibleObj C.obj x := by
  obtain ⟨y', p', e', h0, -, hf⟩ := hx
  have lift : ∀ (k : ℕ) (a : (C'.obj.obj k).Obj), ∃ b : (C.obj.obj k).Obj,
      SSet.π₀.mk (objMap (G.hom.app k) b) = SSet.π₀.mk a := fun k a => by
    obtain ⟨c, hc⟩ := (hG k).bijective_mapπ₀.2 (SSet.π₀.mk a)
    obtain ⟨b, rfl⟩ := c.mk_surjective
    exact ⟨b, hc⟩
  obtain ⟨p, hp⟩ := lift 2 p'
  obtain ⟨e, he⟩ := lift 0 e'
  have img : ∀ {a b : ℕ} (φ : @Quiver.Hom SegalGamma _ a b) {s : (C.obj.obj a).Obj}
      {s' : (C'.obj.obj a).Obj}, SSet.π₀.mk (objMap (G.hom.app a) s) = SSet.π₀.mk s' →
      SSet.π₀.mk (objMap (G.hom.app b) (objMap (C.obj.map φ) s)) =
        SSet.π₀.mk (objMap (C'.obj.map φ) s') := fun {a b} φ {s s'} h =>
    (congrArg SSet.π₀.mk (InvertibleObjSanity.objMap_app_map G.hom φ s).symm).trans
      (congrArg (SSet.mapπ₀ ((C'.obj.map φ).app (op (zeroIndex n)))) h)
  have reflect : ∀ a b : (C.obj.obj (1 : ℕ)).Obj,
      SSet.π₀.mk (objMap (G.hom.app (1 : ℕ)) a) = SSet.π₀.mk (objMap (G.hom.app (1 : ℕ)) b) →
        IsEquivalentObj (C.obj.obj (1 : ℕ)) a b := fun a b h =>
    (isEquivalentObj_iff_of_isCompleteNFoldSegal (C.property.2 _) a b).2
      ((hG 1).bijective_mapπ₀.1 h)
  rw [isEquivalentObj_iff_of_isCompleteNFoldSegal (C'.property.2 _)] at h0 hf
  exact ⟨_, p, e, reflect _ _ ((img _ hp).trans h0), IsEquivalentObj.refl _ _,
    reflect _ _ ((img _ hp).trans (hf.trans (img _ he).symm))⟩

/-- A levelwise weak equivalence of targets is a bijection on the path components of the objects
of `pic`. -/
theorem bijective_mapπ₀_picardGammaSpace {C C' : Target.{u} n} (G : C ⟶ C')
    (hG : (Target n).weakEquivalences G) :
    Function.Bijective
      (SSet.mapπ₀ (((picardGammaSpace n).map G).app (1 : ℕ))) := by
  have hG0 := fun k : ℕ => hG k (op (zeroIndex n))
  have kanC := (C.property.2 (1 : ℕ)).2.1 (zeroIndex n)
  have kanC' := (C'.property.2 (1 : ℕ)).2.1 (zeroIndex n)
  have edgeLift : ∀ (D : Target.{u} n)
      (y z : (((picardGammaSpace n).obj D).obj (1 : ℕ)) _⦋0⦌)
      (e : SSet.Edge (X := (D.obj.obj (1 : ℕ)).core) y.1 z.1), SSet.π₀.mk y = SSet.π₀.mk z := by
    intro D y z e
    obtain ⟨f, hf⟩ := (exists_simplex_iff D e.edge).2 fun v => by
      rcases Fin.eq_zero_or_eq_succ (v.toOrderHom 0) with h0 | ⟨c, h1⟩
      · rw [show v = SimplexCategory.δ 1 from SimplexCategory.Hom.ext_zero_left _ _ h0]
        exact (PicardSubgroupoidSanity.mem_range_objMap_inclusion_iff _ _).1 ⟨y, e.src_eq.symm⟩
      · obtain rfl : c = 0 := Subsingleton.elim _ _
        rw [show v = SimplexCategory.δ 0 from SimplexCategory.Hom.ext_zero_left _ _ h1]
        exact (PicardSubgroupoidSanity.mem_range_objMap_inclusion_iff _ _).1 ⟨z, e.tgt_eq.symm⟩
    exact SSet.π₀.sound (SSet.Edge.mk f (Subtype.ext ((congrArg _ hf).trans e.src_eq))
      (Subtype.ext ((congrArg _ hf).trans e.tgt_eq)))
  refine ⟨fun a b h => ?_, fun a => ?_⟩
  · obtain ⟨y, rfl⟩ := a.mk_surjective
    obtain ⟨z, rfl⟩ := b.mk_surjective
    have h' := congrArg (SSet.mapπ₀ (SSet.Subcomplex.ι _)) h
    obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq _
      (((hG0 1).bijective_mapπ₀).1 (a₁ := SSet.π₀.mk y.1) (a₂ := SSet.π₀.mk z.1) h')
    exact edgeLift C y z e
  · obtain ⟨y', rfl⟩ := a.mk_surjective
    obtain ⟨c, hc⟩ := (hG0 1).bijective_mapπ₀.2 (SSet.π₀.mk y'.1)
    obtain ⟨x, rfl⟩ := c.mk_surjective
    obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq _ hc
    have hinv : IsInvertibleObj C'.obj (objMap (G.hom.app (1 : ℕ)) x) :=
      InvertibleObjSanity.isInvertibleObj_of_isEquivalentObj _
        (fun _ _ _ => IsEquivalentObj.trans_of_isNFoldSegal (C'.property.1.1 _))
        ((isEquivalentObj_iff_of_isCompleteNFoldSegal (C'.property.2 _) _ _).2 hc).symm
        ((PicardSubgroupoidSanity.mem_range_objMap_inclusion_iff _ _).1 ⟨y', rfl⟩)
    obtain ⟨y, hy⟩ := (PicardSubgroupoidSanity.mem_range_objMap_inclusion_iff _ x).2
      (isInvertibleObj_of_map G hG0 x hinv)
    refine ⟨SSet.π₀.mk y, edgeLift C' _ y' ?_⟩
    change SSet.Edge (objMap (G.hom.app (1 : ℕ))
      (objMap ((picardSubgroupoid.inclusion C.obj).app (1 : ℕ)) y)) y'.1
    rw [hy]
    exact e

/-- Definition 5.9 of Freed and Hopkins: the values of the functor are the spaces of theories with
values in the maximal Picard subgroupoid, by composition with its inclusion. -/
theorem exists_iso_picardSubgroupoid (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (C : Target.{u} n) :
    ∃ e : (symmMonoidalFun A (picardSubgroupoid C.obj)).core ≅
        (invertibleTheoriesFunctor A).obj C,
      e.hom ≫ (invertibleTheories A C.obj).ι =
        symmMonoidalFun.postcomp A (picardSubgroupoid.inclusion C.obj) :=
  exists_iso_invertibleTheories C.property (invertibleTheories A C.obj) fun _ _ => Iff.rfl

/-- That identification is natural in the target: a map of targets acts on a theory with values in
the maximal Picard subgroupoid through its restriction to these subgroupoids. -/
theorem picardSubgroupoid_factor_natural (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    {C C' : Target.{u} n} (G : C ⟶ C')
    (e : (symmMonoidalFun A (picardSubgroupoid C.obj)).core ≅ (invertibleTheoriesFunctor A).obj C)
    (he : e.hom ≫ (invertibleTheories A C.obj).ι =
      symmMonoidalFun.postcomp A (picardSubgroupoid.inclusion C.obj))
    (e' : (symmMonoidalFun A (picardSubgroupoid C'.obj)).core ≅
      (invertibleTheoriesFunctor A).obj C')
    (he' : e'.hom ≫ (invertibleTheories A C'.obj).ι =
      symmMonoidalFun.postcomp A (picardSubgroupoid.inclusion C'.obj)) :
    e.hom ≫ (invertibleTheoriesFunctor A).map G =
      symmMonoidalFun.postcomp A (picardSubgroupoid.map G.hom) ≫ e'.hom := by
  have h := (agrees_with_symmMonoidalFun A G).2.1
  have hp : ∀ {B B' B'' : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (f : B ⟶ B') (g : B' ⟶ B''),
      symmMonoidalFun.postcomp A (f ≫ g) =
        symmMonoidalFun.postcomp A f ≫ symmMonoidalFun.postcomp A g := fun f g =>
    (congrArg (fun β => coherentNat.postcomp _ β) (Functor.uncurry.map_comp f g)).trans
      (coherentNat.postcomp_comp _ _ _)
  refine (cancel_mono (invertibleTheories A C'.obj).ι).1 ?_
  refine (Category.assoc _ _ _).trans ((congrArg (e.hom ≫ ·) h).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ symmMonoidalFun.postcomp A G.hom) he).trans
      ((hp _ _).symm.trans (Eq.trans ?_ ((hp _ _).trans
        ((congrArg (symmMonoidalFun.postcomp A (picardSubgroupoid.map G.hom) ≫ ·) he').symm.trans
          (Category.assoc _ _ _).symm)))))))
  exact congrArg (symmMonoidalFun.postcomp A) rfl

/-- A weak equivalence of targets reflects invertibility of theories. -/
theorem isInvertibleTheory_of_weakEquivalence (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    {C C' : Target.{u} n} (G : C ⟶ C') (hG : (Target n).weakEquivalences G)
    (Z : (symmMonoidalFun A C.obj).Obj)
    (hZ : symmMonoidalFun.IsInvertibleTheory
      ((symmMonoidalFun.postcomp A G.hom).app (op ⦋0⦌) Z)) :
    symmMonoidalFun.IsInvertibleTheory Z := by
  have hval : ∀ (k : (Fin n → SimplexCategory)ᵒᵖ) (p : ((A.obj (1 : ℕ)).obj k) _⦋0⦌),
      (symmMonoidalFun.evalAt C'.obj k p).app (op ⦋0⦌)
          ((symmMonoidalFun.postcomp A G.hom).app (op ⦋0⦌) Z) =
        ((G.hom.app (1 : ℕ)).app k).app (op ⦋0⦌)
          ((symmMonoidalFun.evalAt C.obj k p).app (op ⦋0⦌) Z) := fun k p =>
    congrArg (fun t => t.app (op ⦋0⦌) Z) (MonoidalFunSanity.postcomp_evalAt G.hom k p)
  refine ⟨fun x => ?_, fun j hj hjn f => ?_⟩
  · exact isInvertibleObj_of_map G (fun k => hG (k : ℕ) (op (zeroIndex n))) _
      ((congrArg (IsInvertibleObj C'.obj) (hval (op (zeroIndex n)) x)).mp (hZ.1 x))
  · let φ : (C.obj.obj (1 : ℕ)).cellLine j ⟶ (C'.obj.obj (1 : ℕ)).cellLine j :=
      Picard.cellLineMap j (G.hom.app (1 : ℕ))
    exact (isInvertible_iff_of_isWeakEquivalence φ (fun m => hG (1 : ℕ) _)
      (fun m => (C.property.2 _).2.1 _) (fun m => (C'.property.2 _).2.1 _) _).1
      ((congrArg (IsInvertible _) (hval _ f)).mp (hZ.2 j hj hjn f))

/-- Invariance: a weak equivalence of targets is sent to a weak equivalence. -/
theorem isWeakEquivalence_functor_map (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    {C C' : Target.{u} n} (G : C ⟶ C') (hG : (Target n).weakEquivalences G) :
    IsWeakEquivalence ((invertibleTheoriesFunctor A).map G) := by
  have kan : ∀ D : Target.{u} n, SSet.KanComplex (symmMonoidalFun A D.obj).core := fun D =>
    coherentNat.kanComplex_of_kanComplex fun d => (D.property.2 d.1).2.1 d.2.unop
  have := kan C
  have := kan C'
  have inc : ∀ D : Target.{u} n,
      CobordismLow.DualLink.IsComponentInclusion (invertibleTheories A D.obj).ι := fun D =>
    { injective := fun _ => Subtype.val_injective
      mem_range := by
        rintro m s v ⟨⟨a, ha⟩, rfl⟩
        exact ⟨⟨s, mem_of_vertex A D s v ((mem_vertices_iff _ _ _).1 ha)⟩, rfl⟩ }
  refine (inc C).isWeakEquivalence (inc C') (f := symmMonoidalFun.postcomp A G.hom)
    (agrees_with_symmMonoidalFun A G).2.1 (fun Z hZ => ?_) ?_
  · obtain ⟨⟨W, hW⟩, rfl : W = _⟩ := hZ
    exact ⟨⟨Z, (mem_vertices_iff _ _ _).2 (isInvertibleTheory_of_weakEquivalence A G hG Z
      ((mem_vertices_iff _ _ _).1 hW))⟩, rfl⟩
  · exact coherentNat.isWeakEquivalence_postcomp_of_levelwise _ (fun d => hG d.1 d.2)
      (fun d => (C.property.2 d.1).2.1 d.2.unop) (fun d => (C'.property.2 d.1).2.1 d.2.unop)

/-- The target with two isomorphic objects and nothing else. -/
abbrev twoIsomorphic (n : ℕ) : Target.{0} n :=
  ⟨(Functor.const SegalGamma).obj
    (NUpleSimplicialSpace.const n (nerve (Codiscrete (ULift.{0} Bool)))),
    isSymmetricMonoidalComplete_const_nerve_codiscrete n⟩

/-- Every theory with values in two isomorphic objects is invertible. -/
theorem isInvertibleTheory_twoIsomorphic (n : ℕ) (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
    (Z : (symmMonoidalFun A (twoIsomorphic n).obj).Obj) : symmMonoidalFun.IsInvertibleTheory Z := by
  let C := (twoIsomorphic n).obj
  have heq : ∀ a b : (C.obj (1 : ℕ)).Obj, IsEquivalentObj (C.obj (1 : ℕ)) a b := fun a b =>
    isEquivalentObj_of_edge _ ((nerve.homEquiv (C := Codiscrete (ULift.{0} Bool))).symm
      PUnit.unit : SSet.Edge (X := nerve (Codiscrete (ULift.{0} Bool))) a b)
  refine ⟨fun x => ?_, fun j hj hjn f => ?_⟩
  · exact ⟨(nerveEquiv.symm (Codiscrete.mk ⟨false⟩) : nerve (Codiscrete (ULift.{0} Bool)) _⦋0⦌),
      (nerveEquiv.symm (Codiscrete.mk ⟨false⟩) : nerve (Codiscrete (ULift.{0} Bool)) _⦋0⦌),
      (nerveEquiv.symm (Codiscrete.mk ⟨false⟩) : nerve (Codiscrete (ULift.{0} Bool)) _⦋0⦌),
      heq _ _, heq _ _, heq _ _⟩
  · exact PicardSubgroupoidSanity.isInvertible_map_of_zeroIndex _ j (toZero _) _

/-- Theories with different values are joined by paths: with two isomorphic objects for a target
there is an edge of invertible theories between the two constant ones. -/
theorem exists_edge_invertibleTheories (n : ℕ) :
    ∃ e ∈ (invertibleTheories (twoIsomorphic n).obj (twoIsomorphic n).obj).obj (op ⦋1⦌),
      (symmMonoidalFun (twoIsomorphic n).obj (twoIsomorphic n).obj).core.map
          (SimplexCategory.δ (0 : Fin 2)).op e ≠
        (symmMonoidalFun (twoIsomorphic n).obj (twoIsomorphic n).obj).core.map
          (SimplexCategory.δ (1 : Fin 2)).op e := by
  let C := (twoIsomorphic n).obj
  let h : Δ[1] ⟶ nerve (Codiscrete (ULift.{0} Bool)) :=
    SSet.yonedaEquiv.symm (Codiscrete.functor fun j : Fin 2 => ULift.up (decide (j = 1)))
  let F := Functor.uncurry.obj C ⊗
    (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
      (NUpleSimplicialSpace.cell.{0} n).obj (zeroIndex n))
  let e : (coherentNat F (Functor.uncurry.obj C)).obj (op ⦋1⦌) :=
    ⟨fun _ _ => snd _ _ ≫ snd _ _ ≫ h, fun k m θ σ => by
      ext q ⟨a, t, u⟩
      rfl⟩
  refine ⟨e, fun v => isInvertibleTheory_twoIsomorphic n _ _, fun he => ?_⟩
  let d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ := ((1 : ℕ), op (zeroIndex n))
  let x : F.obj d _⦋0⦌ :=
    ((nerveEquiv.symm (Codiscrete.mk ⟨false⟩) : nerve (Codiscrete (ULift.{0} Bool)) _⦋0⦌),
      ULift.up (Quot.mk _ (toZero _)))
  have h' := congrArg (fun z => ((coherentNat.evalAt d x).app (op ⦋0⦌) z :
    ComposableArrows (Codiscrete (ULift.{0} Bool)) 0).obj 0) he
  exact Bool.noConfusion (congrArg (fun z => z.as.down) h' : true = false)

/-- The values of the functor keep the natural equivalences: they have edges with different
ends. -/
theorem exists_edge_invertibleTheoriesFunctor (n : ℕ) :
    ∃ e : ((invertibleTheoriesFunctor.{0} (twoIsomorphic n).obj).obj (twoIsomorphic n)) _⦋1⦌,
      ((invertibleTheoriesFunctor.{0} (twoIsomorphic n).obj).obj (twoIsomorphic n)).map
          (SimplexCategory.δ (0 : Fin 2)).op e ≠
        ((invertibleTheoriesFunctor.{0} (twoIsomorphic n).obj).obj (twoIsomorphic n)).map
          (SimplexCategory.δ (1 : Fin 2)).op e := by
  obtain ⟨e, he, hne⟩ := exists_edge_invertibleTheories n
  exact ⟨⟨e, he⟩, fun h => hne (congrArg Subtype.val h)⟩

section Lines

variable (K : Type) [Field K]

/-- A line is invertible exactly when the second entry of its degree is zero. -/
theorem isInvertibleObj_scalarLinesNerve_iff (d : ℕ × ℕ) :
    IsInvertibleObj (scalarLinesNerve K) (scalarLinesNerve.object K d) ↔ d.2 = 0 := by
  have key : ∀ (u v : ScalarLines K 1),
      IsEquivalentObj ((scalarLinesNerve K).obj (1 : ℕ)) (isoNervePoint u) (isoNervePoint v) ↔
        lineKind (u.deg 0) = lineKind (v.deg 0) := fun u v => by
    refine (isEquivalentObj_isoNervePoint_iff u v).trans
      ((ScalarLines.nonempty_iso_iff u v).trans ⟨fun h => congrFun h 0, fun h => funext fun j => ?_⟩)
    rw [Subsingleton.elim j 0]
    exact h
  have hmap := @scalarLinesNerve.objMap_isoNervePoint K _
  have hfold : ∀ a : Fin 2 → ℕ × ℕ, gammaPush TensorCat.foldMorphism.hom.toFun a 0 = a 0 + a 1 := fun a => by
    simp [gammaPush, Fin.sum_univ_two, TensorCat.foldMorphism]
  constructor
  · rintro ⟨y, p, e, h₁, h₂, h₃⟩
    obtain ⟨p, rfl⟩ : ∃ q, isoNervePoint q = p :=
      ⟨_, isoNervePoint_isoNerveObj (C := ScalarLines K 2) p⟩
    obtain ⟨e, rfl⟩ : ∃ q, isoNervePoint q = e :=
      ⟨_, isoNervePoint_isoNerveObj (C := ScalarLines K 0) e⟩
    erw [hmap] at h₁
    erw [hmap, hmap] at h₃
    have k₁ : (p.deg 0).2 = d.2 := by
      rw [← gammaPush_segal 2 0 p.deg]
      have h := congrArg Prod.snd ((key _ _).1 h₁)
      exact h
    have k₃ : (p.deg 0).2 + (p.deg 1).2 = 0 := by
      rw [← Prod.snd_add, ← hfold p.deg]
      exact (congrArg Prod.snd ((key _ _).1 h₃)).trans (by simp [ScalarLines.push, gammaPush, lineKind])
    omega
  · intro hd
    refine ⟨isoNervePoint (C := ScalarLines K 1) ⟨fun _ => d⟩,
      isoNervePoint (C := ScalarLines K 2) ⟨fun _ => d⟩,
      isoNervePoint (C := ScalarLines K 0) ⟨Fin.elim0⟩, ?_, ?_, ?_⟩
    · erw [hmap]
      exact (key _ _).2 (congrArg lineKind (gammaPush_segal 2 0 _))
    · erw [hmap]
      exact (key _ _).2 (congrArg lineKind (gammaPush_segal 2 1 _))
    · erw [hmap, hmap]
      refine (key _ _).2 ?_
      change lineKind (gammaPush TensorCat.foldMorphism.hom.toFun (fun _ => d) 0) =
        lineKind (gammaPush TensorCat.unitMorphism.hom.toFun Fin.elim0 0)
      rw [hfold]
      refine Prod.ext ?_ ?_
      · simp [lineKind, gammaPush, CharTwo.add_self_eq_zero]
      · simp [lineKind, gammaPush, hd]

/-- In the symmetric monoidal category of graded lines with scalar maps, the objects of `pic` are
the lines whose degree `(a, b)` has `b = 0`: the inverse is asked up to isomorphism only. -/
theorem exists_vertex_scalarLines_iff (d : ℕ × ℕ) :
    (∃ y : (((picardGammaSpace 1).obj
        ⟨scalarLinesNerve K, isSymmetricMonoidalComplete_scalarLinesNerve K⟩).obj (1 : ℕ)) _⦋0⦌,
      y.1 = scalarLinesNerve.object K d) ↔ d.2 = 0 :=
  (PicardSubgroupoidSanity.mem_range_objMap_inclusion_iff (scalarLinesNerve K)
    (scalarLinesNerve.object K d)).trans (isInvertibleObj_scalarLinesNerve_iff K d)

/-- The line of degree `(1, 0)` is in `pic`, although no line has the degree of a strict inverse
of it. -/
theorem exists_vertex_no_strict_inverse :
    ∃ y : (((picardGammaSpace 1).obj
        ⟨scalarLinesNerve K, isSymmetricMonoidalComplete_scalarLinesNerve K⟩).obj (1 : ℕ)) _⦋0⦌,
      ∀ d : ℕ × ℕ, scalarLinesNerve.degree K y.1 + d ≠ 0 := by
  obtain ⟨y, hy⟩ := (exists_vertex_scalarLines_iff K (1, 0)).2 rfl
  refine ⟨y, fun d h => ?_⟩
  rw [hy] at h
  exact Nat.succ_ne_zero d.1 ((Nat.succ_eq_add_one d.1).trans ((add_comm _ _).trans
    (congrArg Prod.fst h)))

/-- Two objects of the graded lines are joined by a path exactly when they have one kind. -/
theorem nonempty_edge_iff (x y : ((scalarLinesNerve K).obj (1 : ℕ)).Obj) :
    Nonempty (SSet.Edge (X := ((scalarLinesNerve K).obj (1 : ℕ)).core) x y) ↔
      lineKind (scalarLinesNerve.degree K x) = lineKind (scalarLinesNerve.degree K y) := by
  constructor
  · rintro ⟨e⟩
    exact congrFun ((nerve.homEquiv (C := Core (Fin (0 + 1) ⥤ ScalarLines K 1)) e).iso.hom.app
      0).kind_eq 0
  · intro h
    obtain ⟨i⟩ := (ScalarLines.nonempty_iso_iff
      (isoNerveObj (C := ScalarLines K 1) x) (isoNerveObj (C := ScalarLines K 1) y)).2
      (funext fun j => by rw [Subsingleton.elim j 0]; exact h)
    exact ⟨(nerve.homEquiv (C := Core (Fin (0 + 1) ⥤ ScalarLines K 1))).symm
      ⟨ComposableArrows.isoMk₀ i⟩⟩

/-- An edge between two objects of `pic` of the graded lines is an edge of `pic`. -/
theorem exists_edge_lift
    {y z : (((picardGammaSpace 1).obj
      ⟨scalarLinesNerve K, isSymmetricMonoidalComplete_scalarLinesNerve K⟩).obj (1 : ℕ)) _⦋0⦌}
    (e : SSet.Edge (X := ((scalarLinesNerve K).obj (1 : ℕ)).core) y.1 z.1) :
    ∃ e' : SSet.Edge y z, e'.map (SSet.Subcomplex.ι _) = e := by
  obtain ⟨f, hf⟩ := (exists_simplex_iff
    ⟨scalarLinesNerve K, isSymmetricMonoidalComplete_scalarLinesNerve K⟩ e.edge).2 fun v => by
      rcases Fin.eq_zero_or_eq_succ (v.toOrderHom 0) with h0 | ⟨c, h1⟩
      · rw [show v = SimplexCategory.δ 1 from SimplexCategory.Hom.ext_zero_left _ _ h0]
        exact (PicardSubgroupoidSanity.mem_range_objMap_inclusion_iff _ _).1 ⟨y, e.src_eq.symm⟩
      · obtain rfl : c = 0 := Subsingleton.elim _ _
        rw [show v = SimplexCategory.δ 0 from SimplexCategory.Hom.ext_zero_left _ _ h1]
        exact (PicardSubgroupoidSanity.mem_range_objMap_inclusion_iff _ _).1 ⟨z, e.tgt_eq.symm⟩
  exact ⟨SSet.Edge.mk f (Subtype.ext ((congrArg _ hf).trans e.src_eq))
    (Subtype.ext ((congrArg _ hf).trans e.tgt_eq)), SSet.Edge.ext hf⟩

/-- `pic` of the graded lines has two path components, the even and the odd lines: the value
`π₀ = ℤ/2` of the super lines. -/
theorem nonempty_π₀_scalarLines_equiv :
    Nonempty (SSet.π₀ (((picardGammaSpace 1).obj
        ⟨scalarLinesNerve K, isSymmetricMonoidalComplete_scalarLinesNerve K⟩).obj (1 : ℕ)) ≃
      ZMod 2) := by
  let P : SSet.{0} := ((picardGammaSpace 1).obj
    ⟨scalarLinesNerve K, isSymmetricMonoidalComplete_scalarLinesNerve K⟩).obj (1 : ℕ)
  have hsnd : ∀ y : P _⦋0⦌, (scalarLinesNerve.degree K y.1).2 = 0 := fun y =>
    (exists_vertex_scalarLines_iff K _).1 ⟨y, (scalarLinesNerve.object_degree K y.1).symm⟩
  let parity : P _⦋0⦌ → ZMod 2 := fun y => (lineKind (scalarLinesNerve.degree K y.1)).1
  refine ⟨Equiv.ofBijective (SSet.π₀.lift parity fun y z e => congrArg Prod.fst
    ((nonempty_edge_iff K y.1 z.1).1 ⟨e.map (SSet.Subcomplex.ι _)⟩)) ⟨?_, fun a => ?_⟩⟩
  · intro p q h
    obtain ⟨y, rfl⟩ := p.mk_surjective
    obtain ⟨z, rfl⟩ := q.mk_surjective
    obtain ⟨e⟩ := (nonempty_edge_iff K y.1 z.1).2 (Prod.ext h ((hsnd y).trans (hsnd z).symm))
    exact SSet.π₀.sound (exists_edge_lift K e).choose
  · obtain ⟨y, hy⟩ := (exists_vertex_scalarLines_iff K (a.val, 0)).2 rfl
    refine ⟨SSet.π₀.mk y, ?_⟩
    change (lineKind (scalarLinesNerve.degree K y.1)).1 = a
    rw [hy]
    exact ZMod.natCast_zmod_val a

/-- The loops of `pic` of the graded lines at any of its lines are the non-zero scalars, and
paths compose by multiplying them: the value `π₁ = Kˣ` of the super lines, which is `ℂˣ` for the
complex numbers. -/
theorem exists_loops_scalarLines_equiv
    (y : (((picardGammaSpace 1).obj
      ⟨scalarLinesNerve K, isSymmetricMonoidalComplete_scalarLinesNerve K⟩).obj (1 : ℕ)) _⦋0⦌) :
    ∃ Φ : SSet.Edge y y ≃ Kˣ, ∀ a b c : SSet.Edge y y,
      Nonempty (SSet.Edge.CompStruct a b c) → Φ c = Φ a * Φ b := by
  let y' : ComposableArrows (Core (Fin (0 + 1) ⥤ ScalarLines K 1)) 0 := y.1
  let h : (nerveEquiv y' ⟶ nerveEquiv y') ≃ ((nerveEquiv y').of.obj 0 ≅ (nerveEquiv y').of.obj 0) :=
    { toFun := fun g => g.iso.app 0
      invFun := fun i => ⟨ComposableArrows.isoMk₀ i⟩
      left_inv := fun g => Core.hom_ext (NatTrans.ext (funext fun j => by
        obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
        rfl))
      right_inv := fun i => Iso.ext rfl }
  let label : SSet.Edge y y → Kˣ := fun e => ScalarLines.autEquiv _
    (h (nerve.homEquiv (C := Core (Fin (0 + 1) ⥤ ScalarLines K 1))
      (e.map (SSet.Subcomplex.ι _))))
  have hmul : ∀ f g : nerveEquiv y' ⟶ nerveEquiv y',
      ScalarLines.autEquiv _ (h (f ≫ g)) =
        ScalarLines.autEquiv _ (h f) * ScalarLines.autEquiv _ (h g) := fun f g =>
    (congrArg (ScalarLines.autEquiv _) (Iso.ext rfl : h (f ≫ g) = h f ≪≫ h g)).trans
      (ScalarLines.autEquiv_trans _ _ _)
  refine ⟨Equiv.ofBijective label ⟨fun a b hab => ?_, fun w => ?_⟩, fun a b c ⟨hc⟩ => ?_⟩
  · refine SSet.Edge.ext (Subtype.ext ?_)
    exact congrArg (SSet.Edge.edge (X := ((scalarLinesNerve K).obj (1 : ℕ)).core))
      ((nerve.homEquiv (C := Core (Fin (0 + 1) ⥤ ScalarLines K 1))).injective
        (h.injective ((ScalarLines.autEquiv _).injective hab)))
  · obtain ⟨e, he⟩ := exists_edge_lift K (y := y) (z := y)
      ((nerve.homEquiv (C := Core (Fin (0 + 1) ⥤ ScalarLines K 1))).symm
        (h.symm ((ScalarLines.autEquiv _).symm w)))
    refine ⟨e, ?_⟩
    dsimp only [label]
    rw [he, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  · have hcomp := nerve.homEquiv_comp (C := Core (Fin (0 + 1) ⥤ ScalarLines K 1))
      (hc.map (SSet.Subcomplex.ι _))
    change label c = label a * label b
    dsimp only [label]
    refine (congrArg (fun g => ScalarLines.autEquiv _ (h g)) hcomp.symm).trans ?_
    exact hmul _ _

/-- Paths keep the kind of a line. -/
theorem lineKind_eq_of_π₀_mk_eq {x y : ((scalarLinesNerve K).obj (1 : ℕ)).Obj}
    (h : SSet.π₀.mk x = SSet.π₀.mk y) :
    lineKind (scalarLinesNerve.degree K x) = lineKind (scalarLinesNerve.degree K y) :=
  congrArg (SSet.π₀.lift (X := ((scalarLinesNerve K).obj (1 : ℕ)).core)
    (fun z => lineKind (scalarLinesNerve.degree K z)) fun a b e => (nonempty_edge_iff K a b).1 ⟨e⟩) h

/-- Example 5.3 of Freed and Hopkins: a theory in one dimension on the free object with values in
the graded lines is kept exactly when its value at the generator is an invertible line. -/
theorem mem_scalarLines_iff
    (Z : (symmMonoidalFun ((gammaConst 1).obj (AddCommMonCat.of ℕ)) (scalarLinesNerve K)).Obj) :
    Z ∈ (invertibleTheories ((gammaConst 1).obj (AddCommMonCat.of ℕ))
        (scalarLinesNerve K)).obj (op ⦋0⦌) ↔
      (scalarLinesNerve.degree K ((symmMonoidalFun.evalAt (scalarLinesNerve K) (op (zeroIndex 1))
        (gammaConst.ofElement 1 (op (zeroIndex 1)) (1 : ℕ))).app (op ⦋0⦌) Z)).2 = 0 := by
  let hC := isSymmetricMonoidalComplete_scalarLinesNerve K
  let val : ℕ → ℕ := fun a => (scalarLinesNerve.degree K
    ((symmMonoidalFun.evalAt (scalarLinesNerve K) (op (zeroIndex 1))
      (gammaConst.ofElement 1 (op (zeroIndex 1)) a)).app (op ⦋0⦌) Z)).2
  let cell (k : (Fin 1 → SimplexCategory)ᵒᵖ) :
      (((NUpleSimplicialSpace.cell.{0} 1).obj (zeroIndex 1)).obj k) _⦋0⦌ :=
    ULift.up (Quot.mk _ (toZero k.unop))
  have hadd : ∀ a b, val (a + b) = val a + val b := by
    intro a b
    obtain ⟨q, hq⟩ : ∃ q : ScalarLines K 2, isoNervePoint q =
        (coherentNat.evalAt (G := Functor.uncurry.obj (scalarLinesNerve K))
          (((2 : ℕ), op (zeroIndex 1)) : SegalGamma × (Fin 1 → SimplexCategory)ᵒᵖ)
          ((![a, b] : Fin 2 → ℕ), cell _)).app (op ⦋0⦌) Z :=
      ⟨_, isoNervePoint_isoNerveObj (C := ScalarLines K 2) _⟩
    have key : ∀ (φ : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)) (c : ℕ),
        ((((gammaConst 1).obj (AddCommMonCat.of ℕ)).map φ).app (op (zeroIndex 1))).app (op ⦋0⦌)
          (![a, b] : Fin 2 → ℕ) = gammaConst.ofElement 1 (op (zeroIndex 1)) c →
        val c = (gammaPush φ.hom.toFun q.deg 0).2 := by
      intro φ c hc
      have h := coherentNat.π₀_mk_evalAt_map
        (F := Functor.uncurry.obj ((gammaConst 1).obj (AddCommMonCat.of ℕ)) ⊗
          (CategoryTheory.Prod.snd SegalGamma (Fin 1 → SimplexCategory)ᵒᵖ ⋙
            (NUpleSimplicialSpace.cell.{0} 1).obj (zeroIndex 1)))
        (G := Functor.uncurry.obj (scalarLinesNerve K)) Z
        ((φ, 𝟙 _) : (((2 : ℕ), op (zeroIndex 1)) : SegalGamma × (Fin 1 → SimplexCategory)ᵒᵖ) ⟶
          ((1 : ℕ), op (zeroIndex 1))) ((![a, b] : Fin 2 → ℕ), cell _)
      have hs : ((Functor.uncurry.obj ((gammaConst 1).obj (AddCommMonCat.of ℕ)) ⊗
          (CategoryTheory.Prod.snd SegalGamma (Fin 1 → SimplexCategory)ᵒᵖ ⋙
            (NUpleSimplicialSpace.cell.{0} 1).obj (zeroIndex 1))).map
          ((φ, 𝟙 _) : (((2 : ℕ), op (zeroIndex 1)) : SegalGamma × (Fin 1 → SimplexCategory)ᵒᵖ) ⟶
            ((1 : ℕ), op (zeroIndex 1)))).app (op ⦋0⦌) ((![a, b] : Fin 2 → ℕ), cell _) =
          (gammaConst.ofElement 1 (op (zeroIndex 1)) c, cell _) :=
        Prod.ext hc (ULift.ext _ _
          ((NUpleSimplicialSpace.subsingleton_cellSet_zeroIndex 1 (op (zeroIndex 1))).elim _ _))
      rw [hs] at h
      simp only [Functor.uncurry_obj_map, CategoryTheory.Functor.map_id, Category.comp_id] at h
      have h' : SSet.π₀.mk (X := ((scalarLinesNerve K).obj (1 : ℕ)).core)
          ((symmMonoidalFun.evalAt (scalarLinesNerve K) (op (zeroIndex 1))
            (gammaConst.ofElement 1 (op (zeroIndex 1)) c)).app (op ⦋0⦌) Z) =
          SSet.π₀.mk (objMap ((scalarLinesNerve K).map φ) (isoNervePoint q)) :=
        h.trans (congrArg (fun z => SSet.π₀.mk (objMap ((scalarLinesNerve K).map φ) z)) hq.symm)
      erw [scalarLinesNerve.objMap_isoNervePoint] at h'
      have h3 := congrArg Prod.snd (lineKind_eq_of_π₀_mk_eq K h')
      exact h3
    have hfold : ∀ x : Fin 2 → ℕ × ℕ,
        gammaPush TensorCat.foldMorphism.hom.toFun x 0 = x 0 + x 1 := fun x => by
      simp [gammaPush, Fin.sum_univ_two, TensorCat.foldMorphism]
    rw [key TensorCat.foldMorphism (a + b) (gammaConst_map_fold _ _ _),
      key (SegalGamma.segalMorphism 2 0) a (gammaConst_map_segalMorphism 2 0 _ _ _),
      key (SegalGamma.segalMorphism 2 1) b (gammaConst_map_segalMorphism 2 1 _ _ _),
      gammaPush_segal 2 0, gammaPush_segal 2 1, hfold]
    rfl
  have hobj : ∀ a, IsInvertibleObj (scalarLinesNerve K)
      ((symmMonoidalFun.evalAt (scalarLinesNerve K) (op (zeroIndex 1))
        (gammaConst.ofElement 1 (op (zeroIndex 1)) a)).app (op ⦋0⦌) Z) ↔ val a = 0 := fun a => by
    rw [← scalarLinesNerve.object_degree K ((symmMonoidalFun.evalAt (scalarLinesNerve K)
      (op (zeroIndex 1)) (gammaConst.ofElement 1 (op (zeroIndex 1)) a)).app (op ⦋0⦌) Z)]
    exact isInvertibleObj_scalarLinesNerve_iff K _
  have hel : ∀ (k : (Fin 1 → SimplexCategory)ᵒᵖ)
      (p : ((((gammaConst 1).obj (AddCommMonCat.of ℕ)).obj (1 : ℕ)).obj k) _⦋0⦌),
      p = gammaConst.ofElement 1 k (gammaConst.toElement p) := fun k p =>
    funext fun i => congrArg p (Subsingleton.elim i 0)
  refine (mem_vertices_iff _ _ _).trans ⟨fun h => (hobj 1).1 (h.1 _), fun h1 => ?_⟩
  have hval : ∀ a, val a = 0 := fun a => by
    induction a with
    | zero => exact Nat.add_left_cancel ((hadd 0 0).symm.trans (Nat.add_zero _).symm)
    | succ a ih => exact (hadd a 1).trans (by rw [ih, show val 1 = 0 from h1])
  refine ⟨fun x => ?_, fun j hj hjn f => ?_⟩
  · rw [hel _ x]
    exact (hobj _).2 (hval _)
  · let m : Fin 1 → SimplexCategory := (cellIndexFunctor j 1).obj (⦋1⦌, ⦋0⦌)
    have h := coherentNat.π₀_mk_evalAt_map
      (F := Functor.uncurry.obj ((gammaConst 1).obj (AddCommMonCat.of ℕ)) ⊗
        (CategoryTheory.Prod.snd SegalGamma (Fin 1 → SimplexCategory)ᵒᵖ ⋙
          (NUpleSimplicialSpace.cell.{0} 1).obj (zeroIndex 1)))
      (G := Functor.uncurry.obj (scalarLinesNerve K)) Z
      ((𝟙 _, (toZero m).op) : (((1 : ℕ), op (zeroIndex 1)) :
        SegalGamma × (Fin 1 → SimplexCategory)ᵒᵖ) ⟶ ((1 : ℕ), op m))
      (gammaConst.ofElement 1 (op (zeroIndex 1)) (gammaConst.toElement f), cell _)
    have hs : ((Functor.uncurry.obj ((gammaConst 1).obj (AddCommMonCat.of ℕ)) ⊗
        (CategoryTheory.Prod.snd SegalGamma (Fin 1 → SimplexCategory)ᵒᵖ ⋙
          (NUpleSimplicialSpace.cell.{0} 1).obj (zeroIndex 1))).map
        ((𝟙 _, (toZero m).op) : (((1 : ℕ), op (zeroIndex 1)) :
          SegalGamma × (Fin 1 → SimplexCategory)ᵒᵖ) ⟶ ((1 : ℕ), op m))).app (op ⦋0⦌)
        (gammaConst.ofElement 1 (op (zeroIndex 1)) (gammaConst.toElement f), cell _) =
        (f, cell _) := by
      refine Prod.ext ?_ (ULift.ext _ _
        ((NUpleSimplicialSpace.subsingleton_cellSet_zeroIndex 1 (op m)).elim _ _))
      refine Eq.trans ?_ (hel (op m) f).symm
      show ((Functor.uncurry.obj ((gammaConst 1).obj (AddCommMonCat.of ℕ))).map
        ((𝟙 _, (toZero m).op) : (((1 : ℕ), op (zeroIndex 1)) :
          SegalGamma × (Fin 1 → SimplexCategory)ᵒᵖ) ⟶ ((1 : ℕ), op m))).app (op ⦋0⦌)
        (gammaConst.ofElement 1 (op (zeroIndex 1)) (gammaConst.toElement f)) = _
      simp only [Functor.uncurry_obj_map]
      erw [CategoryTheory.Functor.map_id]
      rfl
    rw [hs] at h
    refine (isInvertible_cellLine_congr_of_π₀_mk_eq (hC.2 _) j (h := h)).2 ?_
    simp only [Functor.uncurry_obj_map]
    erw [CategoryTheory.Functor.map_id]
    exact PicardSubgroupoidSanity.isInvertible_map_of_zeroIndex _ j (toZero m) _

/-- The theory of the powers of a line: a number `a` goes to the line of degree `a • d`. -/
noncomputable def powersTrans (d : ℕ × ℕ) :
    (gammaConst 1).obj (AddCommMonCat.of ℕ) ⟶ scalarLinesNerve K where
  app m :=
    { app := fun k =>
        { app := fun l => ↾fun a =>
            (((scalarLinesNerve K).obj m).map (toZero k.unop).op).app l
              ((((scalarLinesNerve K).obj m).obj (op (zeroIndex 1))).map
                (SimplexCategory.const l.unop ⦋0⦌ 0).op
                (isoNervePoint (C := ScalarLines K (m : ℕ))
                  ⟨fun i => (show Fin (m : ℕ) → ℕ from a) i • d⟩))
          naturality := fun l l' θ => by
            ext a
            refine Eq.trans ?_
              (NatTrans.naturality_apply (((scalarLinesNerve K).obj m).map (toZero k.unop).op) θ _)
            refine congrArg ((((scalarLinesNerve K).obj m).map (toZero k.unop).op).app l') ?_
            exact Functor.map_comp_apply (((scalarLinesNerve K).obj m).obj (op (zeroIndex 1)))
              (SimplexCategory.const l.unop ⦋0⦌ 0).op θ _ }
      naturality := fun k k' g => by
        refine NatTrans.ext (funext fun l => ConcreteCategory.hom_ext _ _ fun a => ?_)
        have h : (toZero k'.unop) = g.unop ≫ toZero k.unop := hom_zeroIndex_ext _ _
        show (((scalarLinesNerve K).obj m).map (toZero k'.unop).op).app l _ = _
        rw [h, op_comp, Functor.map_comp]
        rfl }
  naturality {m m'} f := by
    refine NatTrans.ext (funext fun k => NatTrans.ext (funext fun l =>
      ConcreteCategory.hom_ext _ _ fun a => ?_))
    have h₁ := fun z => congrArg (fun t => (ConcreteCategory.hom (t.app l)) z)
      (((scalarLinesNerve K).map f).naturality (toZero k.unop).op)
    refine Eq.trans ?_ (h₁ _).symm
    refine congrArg ((((scalarLinesNerve K).obj m').map (toZero k.unop).op).app l) ?_
    refine Eq.trans ?_ (NatTrans.naturality_apply (((scalarLinesNerve K).map f).app
      (op (zeroIndex 1))) (SimplexCategory.const l.unop ⦋0⦌ 0).op _).symm
    refine congrArg ((((scalarLinesNerve K).obj m').obj (op (zeroIndex 1))).map
      (SimplexCategory.const l.unop ⦋0⦌ 0).op) ?_
    refine Eq.trans ?_ (scalarLinesNerve.objMap_isoNervePoint K f _).symm
    exact congrArg isoNervePoint
      (ScalarLines.ext (gammaPush_map (smulAddHom ℕ (ℕ × ℕ) |>.flip d) f.hom.toFun
        (show Fin (m : ℕ) → ℕ from a)))

/-- Both cases occur: the powers of a line form a theory, which is kept exactly when that line is
invertible, so for the odd line `(1, 0)` and not for `(0, 1)`. -/
theorem powersTrans_mem_iff (d : ℕ × ℕ) :
    symmMonoidalFun.ofNatTrans (powersTrans K d) ∈
        (invertibleTheories ((gammaConst 1).obj (AddCommMonCat.of ℕ))
          (scalarLinesNerve K)).obj (op ⦋0⦌) ↔ d.2 = 0 := by
  refine (mem_scalarLines_iff K _).trans ?_
  have h : scalarLinesNerve.degree K ((symmMonoidalFun.evalAt (scalarLinesNerve K)
      (op (zeroIndex 1)) (gammaConst.ofElement 1 (op (zeroIndex 1)) (1 : ℕ))).app (op ⦋0⦌)
        (symmMonoidalFun.ofNatTrans (powersTrans K d))) = d := by
    have h' := MonoidalFunSanity.evalObj_ofNatTrans (powersTrans K d)
      (gammaConst.ofElement 1 (op (zeroIndex 1)) (1 : ℕ))
    rw [symmMonoidalFun.evalObj_eq] at h'
    refine (congrArg (scalarLinesNerve.degree K) h').trans ?_
    exact one_smul ℕ d
  rw [h]

end Lines

end InvertibleTheoriesSanity

end CobordismProgram
