import Canon.DerivedGeometry.ClassifyingStack
import Canon.DerivedGeometry.Ran.Sanity
import Canon.LanglandsStatement.LocalSystemsWithTuples
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.Stackification
import Canon.Lemmas.DerivedGeometry.DiscretePiZero
import Canon.Lemmas.DerivedGeometry.ReducedPiZeroDiscrete
import Canon.Lemmas.InfinityCat.UniqueLiftsHomotopy
import Canon.Lemmas.LanglandsSpectral.SL.Ran.RanSpread
import Canon.Lemmas.LanglandsSpectral.SL.Ran.TupleSubsets
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.TrivialLocalSystem
import Canon.Lemmas.LanglandsStatement.SpreadOfPoint
import Canon.Lemmas.FurtherNotions.MovingPoints.AffineLine
import Mathlib.Algebra.DualNumber

/-!
# Tests of local systems with a tuple of points

* `Maps(X_dR, W) × Ran(X)` is the product of prestacks: a local system and a finite set of points
  over one algebra give exactly one point, so over a local system over `A` the points are the
  non-empty finite sets of points of `X` over `(π₀ A)_red`.
* With a set `ι` it is the product with `(X^ι)_dR`: over a local system over `A` the points are the
  tuples of points of `X` over `(π₀ A)_red`, and on the affine line the tuples of functions.
* **The Ran space**: for non-empty finite `ι` it is `Maps(X_dR, W) × Ran(X)` restricted along
  `(X^ι)_dR ⟶ Ran(X)`, and forgetting the tuple is the restriction of `id × p`; conversely
  `Maps(X_dR, W) × Ran(X)` is the colimit of these prestacks along the diagonals of surjections.
* Without labels, and on the fat point `Spec k[ε]`, whose de Rham prestack is the point, forgetting
  the tuple is bijective on points; with a rational point it is surjective, on the empty scheme it
  is not.
* **Example**: for `W = pt/G` on the affine line over a field there is a `G`-local system over
  which the points are the tuples of elements of the field.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite AlgebraicGeometry DerivedGeometry InfinityCat
open LanglandsSpectral (tupleRange withTuplesRange)

namespace LanglandsStatement.LocalSystemsWithTuplesSanity

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)
  {ι : Type u}

/-- The reduced components of an animated algebra. -/
abbrev reducedAlgebra (A : (animatedAlgebras k) _⦋0⦌) : CommAlgCat.{u} k :=
  ((animatedAlgebras.reducedPiZero k).app _ A).obj 0

/-- The empty scheme over `k`. -/
abbrev emptyScheme (k : Type u) [CommRing k] : Over (Spec (CommRingCat.of k)) :=
  Over.mk (Scheme.emptyTo (Spec (CommRingCat.of k)))

/-! ### The product -/

/-- **The source's case**: it is the product with the Ran space. -/
theorem eq_prod_ranSpace :
    localSystemsWithTuples X W = Prestack.prod (localSystems X W) (Prestack.ranSpace X) :=
  rfl

/-- With a set `ι` it is the product with the tuples indexed by `ι`. -/
theorem eq_prod (ι : Type u) :
    localSystemsWithTuples X W ι = Prestack.prod (localSystems X W) (tuplesDeRham X ι) :=
  rfl

/-- The source's `id × p` is the first projection. -/
theorem forgetTuple_eq_fst_ranSpace :
    forgetTuple X W = Prestack.prod.fst (localSystems X W) (Prestack.ranSpace X) :=
  rfl

/-- Forgetting the tuple is the first projection. -/
theorem forgetTuple_eq_fst (ι : Type u) :
    forgetTuple X W ι = Prestack.prod.fst (localSystems X W) (tuplesDeRham X ι) :=
  rfl

/-- The Ran space, or the tuples of points indexed by a set. -/
abbrev ranOrTuples (ι : Option (Type u)) : Prestack k :=
  match ι with
  | none => Prestack.ranSpace X
  | some ι => tuplesDeRham X ι

/-- The second component of a point: a finite set of points of `X`, or a tuple. -/
abbrev tuple (ι : Option (Type u)) : localSystemsWithTuples X W ι ⟶ ranOrTuples X ι :=
  Prestack.prod.snd _ _

/-- **Universal property**: over animated algebras the maps to it are the pairs of maps. -/
theorem isPullback_forgetTuple (ι : Option (Type u)) :
    IsPullback (Prestack.Hom.points (forgetTuple X W ι)) (Prestack.Hom.points (tuple X W ι))
      (localSystems X W).proj (ranOrTuples X ι).proj :=
  IsPullback.of_hasPullback _ _

/-- A local system and a finite set of points, or a tuple, over one algebra give one point. -/
theorem existsUnique_pair (ι : Option (Type u)) (L : (localSystems X W).points _⦋0⦌)
    (P : (ranOrTuples X ι).points _⦋0⦌)
    (h : (localSystems X W).proj.app _ L = (ranOrTuples X ι).proj.app _ P) :
    ∃! Q : (localSystemsWithTuples X W ι).points _⦋0⦌,
      (Prestack.Hom.points (forgetTuple X W ι)).app _ Q = L ∧
        (Prestack.Hom.points (tuple X W ι)).app _ Q = P := by
  have hp := (isPullback_forgetTuple X W ι).map ((evaluation _ _).obj (op ⦋0⦌))
  obtain ⟨Q, h₁, h₂⟩ := Types.exists_of_isPullback hp L P h
  exact ⟨Q, ⟨h₁, h₂⟩, fun Q' h' =>
    Types.ext_of_isPullback hp (h'.1.trans h₁.symm) (h'.2.trans h₂.symm)⟩

/-- A point lies over the algebra of its local system and of its second component. -/
theorem proj_eq {ι : Option (Type u)} (Q : (localSystemsWithTuples X W ι).points _⦋0⦌) :
    (localSystems X W).proj.app _ ((Prestack.Hom.points (forgetTuple X W ι)).app _ Q) =
      (ranOrTuples X ι).proj.app _ ((Prestack.Hom.points (tuple X W ι)).app _ Q) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (isPullback_forgetTuple X W ι).w (op ⦋0⦌)) Q

/-- Over a local system the points are the finite sets of points, or tuples, over its algebra. -/
def fibreEquiv (ι : Option (Type u)) (L : (localSystems X W).points _⦋0⦌) :
    {Q : (localSystemsWithTuples X W ι).points _⦋0⦌ //
        (Prestack.Hom.points (forgetTuple X W ι)).app _ Q = L} ≃
      {P : (ranOrTuples X ι).points _⦋0⦌ //
        (ranOrTuples X ι).proj.app _ P = (localSystems X W).proj.app _ L} :=
  Equiv.ofBijective (fun Q => ⟨(Prestack.Hom.points (tuple X W ι)).app _ Q.1,
      (proj_eq X W Q.1).symm.trans (congrArg _ Q.2)⟩) (by
    refine ⟨fun Q Q' h => Subtype.ext ?_, fun P => ?_⟩
    · exact (existsUnique_pair X W ι L _
        ((congrArg _ Q.2).symm.trans (proj_eq X W Q.1))).unique
          ⟨Q.2, rfl⟩ ⟨Q'.2, (congrArg Subtype.val h).symm⟩
    · obtain ⟨Q, hQ, -⟩ := existsUnique_pair X W ι L P.1 P.2.symm
      exact ⟨⟨Q, hQ.1⟩, Subtype.ext hQ.2⟩)

/-- **Value**: the points over a local system over `A` are the non-empty finite sets of points of
`X` over `(π₀ A)_red`. -/
theorem nonempty_fibre_ranSpace_equiv (L : (localSystems X W).points _⦋0⦌) :
    Nonempty ({Q : (localSystemsWithTuples X W).points _⦋0⦌ //
        (Prestack.Hom.points (forgetTuple X W)).app _ Q = L} ≃
      {T : Set ((algSpec (CommRingCat.of k)).obj
        (op (reducedAlgebra ((localSystems X W).proj.app _ L))) ⟶ X) // T.Finite ∧ T.Nonempty}) :=
  ⟨(fibreEquiv X W none L).trans
    (Equiv.ofBijective _ (RanSanity.bijective_pointOf X _)).symm⟩

/-- **Value**: with a set `ι` the points over a local system over `A` are the tuples of points of
`X` over `(π₀ A)_red`. -/
theorem nonempty_fibre_equiv (ι : Type u) (L : (localSystems X W).points _⦋0⦌) :
    Nonempty ({Q : (localSystemsWithTuples X W ι).points _⦋0⦌ //
        (Prestack.Hom.points (forgetTuple X W ι)).app _ Q = L} ≃
      (ι → ((algSpec (CommRingCat.of k)).obj
        (op (reducedAlgebra ((localSystems X W).proj.app _ L))) ⟶ X))) := by
  refine ⟨(fibreEquiv X W (some ι) L).trans (Equiv.ofBijective (fun x => ⟨elementsOverMk
    (animatedAlgebras.reducedPiZero k) (tupleFunctor X ι) _ (ULift.up x), fst_elementsOverMk _ _ _⟩)
      ⟨fun x y h => congrArg ULift.down (elementsOverMk_injective _ (congrArg Subtype.val h)),
        ?_⟩).symm⟩
  rintro ⟨P, hP⟩
  obtain ⟨σ, x, rfl⟩ := exists_elementsOverMk (animatedAlgebras.reducedPiZero k) P
  obtain rfl := (fst_elementsOverMk _ σ x).symm.trans hP
  exact ⟨x.down, rfl⟩

/-- **Value**: on the affine line these are the tuples of functions on the reduced components. -/
theorem nonempty_fibre_affineLine_equiv (W : Prestack k) (ι : Type u)
    (L : (localSystems (ClassicalLanglands.affineLine k) W).points _⦋0⦌) :
    Nonempty ({Q : (localSystemsWithTuples (ClassicalLanglands.affineLine k) W ι).points _⦋0⦌ //
        (Prestack.Hom.points (forgetTuple _ W ι)).app _ Q = L} ≃
      (ι → reducedAlgebra ((localSystems _ W).proj.app _ L))) :=
  let ⟨e⟩ := nonempty_fibre_equiv _ W ι L
  ⟨e.trans (Equiv.piCongrRight fun _ =>
    (Equiv.ofBijective _ ClassicalLanglands.bijective_linePoint).symm)⟩

/-- Forgetting is bijective on points if there is one tuple over each algebra. -/
theorem bijective_forgetTuple_of_unique (h : ∀ A : (animatedAlgebras k) _⦋0⦌,
      Nonempty (Unique (ι → ((algSpec (CommRingCat.of k)).obj (op (reducedAlgebra A)) ⟶ X)))) :
    Function.Bijective ((Prestack.Hom.points (forgetTuple X W ι)).app (op ⦋0⦌)) := by
  refine (Function.bijective_iff_existsUnique _).2 fun L => ?_
  obtain ⟨e⟩ := nonempty_fibre_equiv X W ι L
  obtain ⟨hu⟩ := h ((localSystems X W).proj.app _ L)
  exact (unique_subtype_iff_existsUnique _).1 ⟨e.unique⟩

/-- Without labels there is exactly one point over each local system. -/
theorem bijective_forgetTuple_no_labels :
    Function.Bijective
      ((Prestack.Hom.points (forgetTuple X W PEmpty.{u + 1})).app (op ⦋0⦌)) :=
  bijective_forgetTuple_of_unique X W fun _ => ⟨inferInstance⟩

/-- The fat point `Spec k[ε]` over `k`. -/
abbrev fatPoint (k : Type u) [CommRing k] : Over (Spec (CommRingCat.of k)) :=
  (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k (DualNumber k)))

/-- Nilpotents are invisible: the de Rham prestack of the fat point is the point, so there is
exactly one tuple of its points over each local system. -/
theorem bijective_forgetTuple_fatPoint (W : Prestack k) (ι : Type u) :
    Function.Bijective ((Prestack.Hom.points (forgetTuple (fatPoint k) W ι)).app (op ⦋0⦌)) := by
  refine bijective_forgetTuple_of_unique _ W fun A => ?_
  have : _root_.IsReduced (reducedAlgebra A) :=
    (Ideal.isRadical_iff_quotient_reduced _).1 (Ideal.radical_isRadical _)
  have hs (f g : CommAlgCat.of k (DualNumber k) ⟶ reducedAlgebra A) : f = g := by
    have h : IsNilpotent (DualNumber.eps : DualNumber k) := ⟨2, by simp [pow_two]⟩
    refine CommAlgCat.hom_ext (DualNumber.algHom_ext ?_)
    rw [(h.map f.hom).eq_zero, (h.map g.hom).eq_zero]
  let z : CommAlgCat.of k (DualNumber k) ⟶ reducedAlgebra A :=
    CommAlgCat.ofHom ((Algebra.ofId k _).comp (TrivSqZeroExt.fstHom k k k))
  have : Unique ((algSpec (CommRingCat.of k)).obj (op (reducedAlgebra A)) ⟶ fatPoint k) :=
    @Equiv.unique _ _ ⟨⟨z⟩, fun f => hs f z⟩
      (algSpec.fullyFaithful.homEquiv.symm.trans (opEquiv _ _))
  exact ⟨inferInstance⟩

/-- With a rational point every local system has a tuple over its algebra. -/
theorem surjective_forgetTuple (s : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) :
    Function.Surjective ((Prestack.Hom.points (forgetTuple X W ι)).app (op ⦋0⦌)) := fun L =>
  let ⟨e⟩ := nonempty_fibre_equiv X W ι L
  ⟨_, (e.symm fun _ => Over.mkIdTerminal.from _ ≫ s).2⟩

/-- Forgetting is not surjective: the empty scheme has no tuple of one point over a nonzero
algebra, and has local systems with values in the point over it. -/
theorem not_surjective_forgetTuple_empty [Nontrivial k] :
    ¬ Function.Surjective ((Prestack.Hom.points (forgetTuple (emptyScheme k)
      (Prestack.point k) PUnit.{u + 1})).app (op ⦋0⦌)) := by
  intro hsur
  let E := emptyScheme k
  have := isIso_localSystems_point E
  obtain ⟨L, hL⟩ := ((isIso_iff_bijective ((localSystems E (Prestack.point k)).proj.app
    (op ⦋0⦌))).1 inferInstance).2 ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (CommAlgCat.of k k)))
  obtain ⟨Q, hQ⟩ := hsur L
  obtain ⟨e⟩ := nonempty_fibre_equiv E (Prestack.point k) PUnit.{u + 1} L
  have : Nontrivial (reducedAlgebra ((localSystems E (Prestack.point k)).proj.app _ L)) :=
    hL.symm ▸ nontrivial_reducedPiZero_discrete (CommAlgCat.of k k)
  exact IsEmpty.false (α := (∅ : Scheme.{u}))
    ((e ⟨Q, hQ⟩ PUnit.unit).left (Classical.arbitrary (PrimeSpectrum (reducedAlgebra _))))

/-- **Example**, `W = pt/G` on the affine line over a field: over a `G`-local system with the ground
field as its algebra the points are the tuples of elements of the field. -/
theorem exists_torsor_system (k : Type u) [Field k] (H : Type u) [CommRing H] [HopfAlgebra k H]
    (ι : Type u) :
    ∃ (BG : Prestack k) (η : classifyingPoints k H ⟶ BG.obj)
      (L : (localSystems (ClassicalLanglands.affineLine k) BG).points _⦋0⦌),
      IsClassifyingStack k H η ∧
        Nonempty ({Q : (localSystemsWithTuples _ BG ι).points _⦋0⦌ //
          (Prestack.Hom.points (forgetTuple _ BG ι)).app _ Q = L} ≃ (ι → k)) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨W, η, h⟩ := exists_isUniversalMapTo_isDerivedStack (classifyingPoints k H)
  obtain ⟨t, -⟩ := mappingFibration.exists_uncurry_eq_fst
    (schemeDeRham (ClassicalLanglands.affineLine k)).obj W h.1
  let BG : Prestack k := ⟨W, h.1⟩
  let c : classifyingPoints k H ⟶ (localSystems (ClassicalLanglands.affineLine k) BG).obj := η ≫ t
  refine ⟨BG, η, c.left.app _ (trivialTorsor k H), h, ?_⟩
  obtain ⟨e⟩ := nonempty_fibre_affineLine_equiv BG ι (c.left.app _ (trivialTorsor k H))
  have hL : (localSystems _ BG).proj.app _ (c.left.app _ (trivialTorsor k H)) =
      (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ (.of k k)) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w c) (op ⦋0⦌)) (trivialTorsor k H)).trans
      (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))
  refine ⟨e.trans (Equiv.piCongrRight fun _ => ?_)⟩
  exact (CommAlgCat.algEquivOfIso (eqToIso (congrArg reducedAlgebra hL) ≪≫
    (CommAlgCat.nilradicalReduction k).mapIso (piZeroOfAlgebraIso (.of k k)))).toEquiv.trans
      ((Ideal.quotientEquivAlgOfEq k (nilradical_eq_zero k)).trans
        (AlgEquiv.quotientBot k k)).toEquiv

/-! ### The Ran space -/

/-- **Restriction**: for non-empty finite `ι` the prestack is `Maps(X_dR, W) × Ran(X)` restricted
along the map `(X^ι)_dR ⟶ Ran(X)` that takes the set of entries. -/
theorem isPullback_withTuplesRange (ι : Type u) [Finite ι] [Nonempty ι] :
    IsPullback (Prestack.Hom.points (withTuplesRange X W ι)) (Prestack.Hom.points (tuple X W ι))
      (Prestack.Hom.points (tuple X W none)) (Prestack.Hom.points (tupleRange X ι)) := by
  refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _)
    (IsPullback.of_hasPullback (localSystems X W).proj (Prestack.ranSpace X).proj)
  have h : Prestack.Hom.points (withTuplesRange X W ι) ≫
      pullback.fst (localSystems X W).proj (Prestack.ranSpace X).proj =
        Prestack.Hom.points (forgetTuple X W ι) := pullback.lift_fst _ _ _
  rw [h, Prestack.Hom.points_proj]
  exact isPullback_forgetTuple X W ι

/-- Forgetting the tuple is the restriction of `id × p : Maps(X_dR, W) × Ran(X) ⟶ Maps(X_dR, W)`. -/
theorem withTuplesRange_forgetTuple (ι : Type u) [Finite ι] [Nonempty ι] :
    withTuplesRange X W ι ≫ forgetTuple X W = forgetTuple X W ι :=
  LanglandsSpectral.withTuplesRange_fst X W ι

/-- **Universal tuples**: over each simplex of `Maps(X_dR, W) × Ran X` the simplices of the
`Maps(X_dR, W) × (X^I)_dR` come from one of them along exactly one surjection. -/
theorem exists_universal_point {n : ℕ} (P : (localSystemsWithTuples X W).points _⦋n⦌) :
    ∃ (I : FiniteSurjections.{u}) (Q : (localSystemsWithTuples X W I.carrier).points _⦋n⦌),
      (Prestack.Hom.points (withTuplesRange X W I.carrier)).app _ Q = P ∧
      ∀ (J : FiniteSurjections.{u}) (V : (localSystemsWithTuples X W J.carrier).points _⦋n⦌),
        (Prestack.Hom.points (withTuplesRange X W J.carrier)).app _ V = P →
          ∃! f : J ⟶ I, (Prestack.Hom.points (tupleChange X W f.toFun)).app _ Q = V := by
  have hd (ι : Type u) [Finite ι] [Nonempty ι] :
      IsDiscreteLeftFibration (Prestack.Hom.points (withTuplesRange X W ι)) :=
    .of_isPullback (LanglandsSpectral.isDiscreteLeftFibration_tupleRange X ι)
      (isPullback_withTuplesRange X W ι).flip
  have hp (ι : Type u) [Finite ι] [Nonempty ι] :=
    (isPullback_withTuplesRange X W ι).map ((evaluation _ _).obj (op ⦋0⦌))
  obtain ⟨⟨I⟩, s, hs, hu⟩ := LanglandsSpectral.exists_universal_tuple X
    ((Prestack.Hom.points (tuple X W none)).app _ (vertexOf P 0))
  obtain ⟨q, hq, hqs⟩ : ∃ q : (localSystemsWithTuples X W I.carrier).points _⦋0⦌,
      (Prestack.Hom.points (withTuplesRange X W I.carrier)).app _ q = vertexOf P 0 ∧
        (Prestack.Hom.points (tuple X W I.carrier)).app _ q = s :=
    Types.exists_of_isPullback (hp I.carrier) (vertexOf P 0) s hs.symm
  obtain ⟨Q, ⟨hQ, hQq⟩, -⟩ := hd I.carrier n P q hq
  refine ⟨I, Q, hQ, fun J V hV => ?_⟩
  have key (f : J ⟶ I) : (Prestack.Hom.points (tupleChange X W f.toFun)).app _ Q = V ↔
      (Prestack.Hom.points (tuplesDiagonal X f.toFun)).app _ s =
        (Prestack.Hom.points (tuple X W J.carrier)).app _ (vertexOf V 0) := by
    have h₁ := congrArg Prestack.Hom.points
      (LanglandsSpectral.tupleChange_withTuplesRange X W f.surjective)
    have h₂ : Prestack.Hom.points (tupleChange X W f.toFun) ≫
        Prestack.Hom.points (tuple X W J.carrier) = Prestack.Hom.points (tuple X W I.carrier) ≫
          Prestack.Hom.points (tuplesDiagonal X f.toFun) := pullback.lift_snd _ _ _
    have h₃ := (vertexOf_app (Prestack.Hom.points (tupleChange X W f.toFun)) Q 0).trans
      (congrArg ((Prestack.Hom.points (tupleChange X W f.toFun)).app _) hQq)
    have h₄ := ((ConcreteCategory.congr_hom (NatTrans.congr_app h₂ (op ⦋0⦌)) q).trans
      (congrArg ((Prestack.Hom.points (tuplesDiagonal X f.toFun)).app _) hqs)).symm
    refine ⟨?_, fun h => ?_⟩
    · rintro rfl
      exact h₄.trans (congrArg ((Prestack.Hom.points (tuple X W J.carrier)).app _) h₃.symm)
    · refine (hd J.carrier).eq_of_app_eq ((ConcreteCategory.congr_hom (NatTrans.congr_app h₁
        (op ⦋n⦌)) Q).trans (hQ.trans hV.symm)) (h₃.trans ?_)
      refine Types.ext_of_isPullback (hp J.carrier) ?_ (h₄.symm.trans h)
      exact ((ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋0⦌)) q).trans (hq.trans
        (congrArg (fun x => vertexOf x 0) hV).symm)).trans (vertexOf_app _ V 0)
  have hV0 : (Prestack.Hom.points (withTuplesRange X W J.carrier)).app _ (vertexOf V 0) =
      vertexOf P 0 := (vertexOf_app _ V 0).symm.trans (congrArg (fun x => vertexOf x 0) hV)
  obtain ⟨f, hf, hf'⟩ := hu (AsSmall.up.obj J)
    ((Prestack.Hom.points (tuple X W J.carrier)).app _ (vertexOf V 0))
    ((ConcreteCategory.congr_hom (NatTrans.congr_app (isPullback_withTuplesRange X W J.carrier).w
      (op ⦋0⦌)) (vertexOf V 0)).symm.trans
        (congrArg ((Prestack.Hom.points (tuple X W none)).app _) hV0))
  exact ⟨f.down, (key _).2 hf, fun g hg => congrArg ULift.down (hf' (ULift.up g) ((key g).1 hg))⟩

/-- Maps out of `Maps(X_dR, W) × Ran X` agree if they do on the `Maps(X_dR, W) × (X^I)_dR`. -/
theorem hom_ext_range {S : SSet.{u + 1}} {a b : (localSystemsWithTuples X W).points ⟶ S}
    (h : ∀ I : FiniteSurjections.{u}, Prestack.Hom.points (withTuplesRange X W I.carrier) ≫ a =
      Prestack.Hom.points (withTuplesRange X W I.carrier) ≫ b) : a = b := by
  ext d P
  obtain ⟨I, Q, rfl, -⟩ := exists_universal_point X W (n := d.unop.len) P
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (h I) d) Q

/-- The prestacks `Maps(X_dR, W) × (X^I)_dR` and their maps along the diagonals of surjections. -/
def tupleDiagram : FiniteSurjections.{u}ᵒᵖ ⥤ Prestack k where
  obj I := localSystemsWithTuples X W I.unop.carrier
  map φ := tupleChange X W φ.unop.toFun
  map_id _ := tupleChange_id X W
  map_comp φ ψ := tupleChange_comp X W ψ.unop.toFun φ.unop.toFun

/-- The maps of `Maps(X_dR, W) × (X^I)_dR` to `Maps(X_dR, W) × Ran(X)` that take the sets of
entries. -/
def ranCocone : Cocone (tupleDiagram X W) where
  pt := localSystemsWithTuples X W
  ι :=
    { app I := withTuplesRange X W I.unop.carrier
      naturality _ _ φ := (LanglandsSpectral.tupleChange_withTuplesRange X W
        φ.unop.surjective).trans (Category.comp_id _).symm }

/-- **Colimit**: `Maps(X_dR, W) × Ran(X)` is the colimit of the `Maps(X_dR, W) × (X^I)_dR` over
non-empty finite sets `I` and surjections. -/
theorem nonempty_isColimit_ranCocone : Nonempty (IsColimit (ranCocone X W)) := by
  refine ⟨IsColimit.ofExistsUnique fun s => ?_⟩
  let f (J : FiniteSurjections.{u}) : localSystemsWithTuples X W J.carrier ⟶ s.pt := s.ι.app (op J)
  have hf {I J : FiniteSurjections.{u}} (φ : I ⟶ J) : tupleChange X W φ.toFun ≫ f I = f J :=
    s.w φ.op
  choose I Q hQ hu using fun (d : SimplexCategoryᵒᵖ)
    (P : (localSystemsWithTuples X W).points.obj d) =>
      exists_universal_point X W (n := d.unop.len) P
  have hval {d : SimplexCategoryᵒᵖ} (J : FiniteSurjections.{u})
      (V : (localSystemsWithTuples X W J.carrier).points.obj d) (P)
      (hV : (Prestack.Hom.points (withTuplesRange X W J.carrier)).app d V = P) :
      (Prestack.Hom.points (f J)).app d V = (Prestack.Hom.points (f (I d P))).app d (Q d P) := by
    obtain ⟨φ, hφ, -⟩ := hu d P J V hV
    exact (congrArg _ hφ).symm.trans (ConcreteCategory.congr_hom
      (NatTrans.congr_app (congrArg Prestack.Hom.points (hf φ)) d) (Q d P))
  let g : (localSystemsWithTuples X W).points ⟶ s.pt.points :=
    { app d := ↾fun P => (Prestack.Hom.points (f (I d P))).app d (Q d P)
      naturality d e θ := by
        ext P
        have h₁ := NatTrans.naturality_apply (Prestack.Hom.points (f (I d P))) θ (Q d P)
        have h₂ := (NatTrans.naturality_apply
          (Prestack.Hom.points (withTuplesRange X W (I d P).carrier)) θ (Q d P)).trans
            (congrArg ((localSystemsWithTuples X W).points.map θ) (hQ d P))
        exact (hval (I d P) _ _ h₂).symm.trans h₁ }
  have hg (J : FiniteSurjections.{u}) : Prestack.Hom.points (withTuplesRange X W J.carrier) ≫ g =
      Prestack.Hom.points (f J) := by
    ext d V
    exact (hval J V _ rfl).symm
  refine ⟨ObjectProperty.homMk (Over.homMk g (hom_ext_range X W fun J => ?_)), fun J =>
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (hg J.unop)), fun g' hg' =>
      ObjectProperty.hom_ext _ (Over.OverMorphism.ext (hom_ext_range X W fun J =>
        (congrArg Prestack.Hom.points (hg' (op J))).trans (hg J).symm))⟩
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ s.pt.proj) (hg J)).trans
    ((Prestack.Hom.points_proj (f J)).trans (Prestack.Hom.points_proj _).symm))

/-- The maps that forget the tuples are compatible with the diagonals. -/
def forgetCocone : Cocone (tupleDiagram X W) where
  pt := localSystems X W
  ι :=
    { app I := forgetTuple X W I.unop.carrier
      naturality _ _ φ := (tupleChange_forgetTuple X W φ.unop.toFun).trans
        (Category.comp_id _).symm }

/-- On the colimit they are the source's `id × p`. -/
theorem desc_forgetCocone (h : IsColimit (ranCocone X W)) :
    h.desc (forgetCocone X W) = forgetTuple X W :=
  h.hom_ext fun I => (h.fac _ I).trans (withTuplesRange_forgetTuple X W I.unop.carrier).symm

end LanglandsStatement.LocalSystemsWithTuplesSanity

end
