/-
Tests for the opposite algebra of an E₁-algebra.
-/
import Canon.FactorizationHomology.IntervalAlgebra.Sanity
import Canon.FactorizationHomology.IntervalOperad.Sanity
import Canon.FactorizationHomology.Models.IntervalFirstLabel
import Canon.FactorizationHomology.OppositeAlgebra
import Canon.InfinityCat.EquivalentOver.Sanity
import Canon.Lemmas.FactorizationHomology.IntervalCoCartesian
import Canon.Lemmas.FactorizationHomology.IntervalTruth

/-!
# Tests for the opposite algebra

* The reflection of the line gives an involution `τ` of the operad of `1`-disks: `τ ∘ τ` is the
  identity, `τ` lies over the nerve of pointed finite sets and keeps the inert edges, and it
  exchanges left and right.
* The opposite algebra of an `E₁`-algebra is an `E₁`-algebra with the same underlying object,
  its value on the interval `(a, b)` is the value of the algebra on `(-b, -a)`, and the
  opposite of the opposite algebra is the algebra.
* A commutative algebra, "`U` is not empty" in truth values, is equivalent to its opposite.
* In the `E₁`-algebra of first labels, the monoid `Option S` whose product keeps the first
  factor that is not `none`, in sets with the cartesian product, the opposite algebra has the
  product with the factors exchanged, and for two labels it is not equivalent to the algebra.
-/

namespace FactorizationHomology

namespace OppositeAlgebraSanity

open CategoryTheory SSet Simplicial Opposite Set InfinityCat IntervalOp IntervalOperadSanity
  oppositeAlgebra

universe u

/-! ### The reflection is an involution -/

/-- The map of index sets of an identification of two families of disc-like open subsets is
the identification of their index sets. -/
theorem eqToHom_down {J : Set ℝ} {X Y : Fam.{u} J} (h : X = Y) (i : Fin X.card) :
    (eqToHom h).down.1 i = some (Fin.cast (congrArg Fam.card h) i) := by
  subst h
  rfl

/-- Reflecting twice is the identity functor of the families of disc-like open subsets of the
line. -/
theorem reflectionFunctor_comp_self : reflectionFunctor.{u} ⋙ reflectionFunctor = 𝟭 _ := by
  have hobj : ∀ X : Fam.{u} univ, (reflectionFunctor ⋙ reflectionFunctor).obj X = X := by
    rintro ⟨⟨k, U⟩⟩
    exact congrArg (fun W => (ULift.up ⟨k, W⟩ : Fam.{u} univ))
      (funext fun i => Subtype.ext (Set.ext fun x => by
        change - -x ∈ (U i).1 ↔ x ∈ (U i).1
        rw [neg_neg]))
  refine CategoryTheory.Functor.ext hobj fun X Y f => Fam.hom_ext (funext fun i => ?_)
  rw [Fam.comp_down_val, eqToHom_down, Option.bind_some, Fam.comp_down_val]
  change f.down.1 i = (f.down.1 i).bind _
  rcases f.down.1 i with _ | j
  · rfl
  · refine ((Option.bind_some _ _).trans ((eqToHom_down (hobj Y).symm j).trans ?_)).symm
    rfl

/-- The involution of the operad of `1`-disks given by the reflection of the line is an
involution: `τ ∘ τ` is the identity. -/
theorem reflection_comp_reflection :
    reflection.{u} ≫ reflection = 𝟙 (IntervalOp.{u} univ).1 :=
  (congrArg nerveMap reflectionFunctor_comp_self).trans rfl

/-- The opposite algebra of the opposite algebra of `B` is `B`. -/
theorem oppositeAlgebra_oppositeAlgebra {V : SSet.{u + 1}} (B : (IntervalOp.{u} univ).1 ⟶ V) :
    oppositeAlgebra (oppositeAlgebra B) = B :=
  ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ B) reflection_comp_reflection)).trans
    (Category.id_comp B)

/-- The involution `τ` lies over the nerve of pointed finite sets. -/
theorem reflection_comp_proj :
    reflection.{u} ≫ (IntervalOp.{u} univ).2 = (IntervalOp.{u} univ).2 :=
  rfl

/-- The reflection exchanges left and right: if the member of index `i` of a family lies to
the left of the member of index `j`, then after the reflection it lies to its right.  So `τ`
exchanges the two classes of embeddings of two intervals in a third. -/
theorem reflectionFunctor_obj_lt {X : Fam.{u} univ} {i j : Fin X.card}
    (h : ∀ x ∈ X.mem i, ∀ y ∈ X.mem j, x < y) :
    ∀ x ∈ (reflectionFunctor.obj X).mem i, ∀ y ∈ (reflectionFunctor.obj X).mem j, y < x :=
  fun x hx y hy => neg_lt_neg_iff.1 (h (-x) hx (-y) hy)

/-- The involution `τ` is a map of operads: it sends the inert edges, the coCartesian edges of
the projection to the nerve of pointed finite sets, to inert edges. -/
theorem isCoCartesianEdge_reflection_app {e : (IntervalOp.{0} univ).1 _⦋1⦌}
    (he : IsCoCartesianEdge (IntervalOp.proj.{0} univ) e) :
    IsCoCartesianEdge (IntervalOp.proj.{0} univ) (reflection.app _ e) := by
  obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  have hY := (Fam.isCoCartesianEdge_mk₁_iff f).1 he
  refine (congrArg (IsCoCartesianEdge (IntervalOp.proj.{0} univ))
    (nerveMap_app_mk₁ reflectionFunctor f)).mpr ?_
  refine (Fam.isCoCartesianEdge_mk₁_iff _).2 fun j => ?_
  exact (congrArg (fun W : Set ℝ => (fun x : ℝ => -x) ⁻¹' W) (hY j)).trans
    (preimage_iUnion₂ (f := fun x : ℝ => -x))

/-! ### The opposite algebra is an `E₁`-algebra with the same underlying object -/

/-- The reflection of the line carries isotopy equivalences to isotopy equivalences. -/
theorem isIsotopyEquivalence_neg_preimage {U U' : Set ℝ} (h : IsIsotopyEquivalence univ U U') :
    IsIsotopyEquivalence univ ((fun x : ℝ => -x) ⁻¹' U) ((fun x : ℝ => -x) ⁻¹' U') := by
  obtain ⟨k, I, I', hI, hd, rfl, rfl⟩ := h
  refine ⟨k, fun i => (fun x : ℝ => -x) ⁻¹' I i, fun i => (fun x : ℝ => -x) ⁻¹' I' i,
    fun i => ⟨(hI i).1.neg_preimage, (hI i).2.1.neg_preimage, preimage_mono (hI i).2.2.1,
      fun x _ hx => ?_⟩, fun _ _ hij => (hd hij).preimage _, preimage_iUnion, preimage_iUnion⟩
  rcases hx with hx | hx
  · exact absurd (hx.2 (mem_univ (x - 1))) (by linarith)
  · exact absurd (hx.2 (mem_univ (x + 1))) (by linarith)

/-- The opposite algebra of an `E₁`-algebra is an `E₁`-algebra. -/
theorem isE1Algebra_oppositeAlgebra {V : SSet.{1}} {q : V ⟶ NFin.{1}}
    {B : (IntervalOp.{0} univ).1 ⟶ V} (hB : IsE1Algebra q B) :
    IsE1Algebra q (oppositeAlgebra B) := by
  refine ⟨hB.1, ⟨?_, fun e he => ?_⟩, fun U U' h => ?_⟩
  · change (reflection ≫ B) ≫ q = _
    rw [Category.assoc, hB.2.1.1]
    rfl
  · exact hB.2.1.2 _ (isCoCartesianEdge_reflection_app he)
  · have h' := hB.2.2 _ _ (isIsotopyEquivalence_neg_preimage h)
    refine isInvertibleEdge_of_edge_eq ?_ h'
    exact (congrArg (B.app _) (nerveMap_app_mk₁ reflectionFunctor
      (Fam.homMk (X := Fam.single h.isDiscLike_left) (Y := Fam.single h.isDiscLike_right) some
        (Fam.isAdmissible_some_single _ _ h.subset)))).symm

/-- The value of the opposite algebra on a disc-like open subset `U` of the line is the value
of the algebra on `-U`. -/
theorem oppositeAlgebra_app_pt {V : SSet.{u + 1}} (B : (IntervalOp.{u} univ).1 ⟶ V) {U : Set ℝ}
    (hU : IsDiscLike univ U) :
    (oppositeAlgebra B).app _ (pt hU) = B.app _ (pt hU.neg_preimage) :=
  rfl

/-- The value of the opposite algebra on the interval `(a, b)` is the value of the algebra on
the interval `(-b, -a)`. -/
theorem oppositeAlgebra_app_pt_Ioo {V : SSet.{u + 1}} (B : (IntervalOp.{u} univ).1 ⟶ V)
    {a b : ℝ} (hU : IsDiscLike univ (Ioo a b)) (hU' : IsDiscLike univ (Ioo (-b) (-a))) :
    (oppositeAlgebra B).app _ (pt hU) = B.app _ (pt hU') := by
  have key : ∀ {U U' : Set ℝ} (hU : IsDiscLike univ U) (hU' : IsDiscLike univ U'), U = U' →
      B.app _ (pt hU) = B.app _ (pt hU') := by
    rintro U _ hU hU' rfl
    rfl
  change B.app _ (pt hU.neg_preimage) = _
  refine key _ _ (Set.ext fun x => ?_)
  exact ⟨fun h => ⟨neg_lt.1 h.2, lt_neg.1 h.1⟩, fun h => ⟨lt_neg.1 h.2, neg_lt.1 h.1⟩⟩

/-- The opposite algebra has the same underlying object: its value on the line is the value
of the algebra on the line. -/
theorem oppositeAlgebra_app_pt_univ {V : SSet.{u + 1}} (B : (IntervalOp.{u} univ).1 ⟶ V) :
    (oppositeAlgebra B).app _ (pt isBasic_univ_univ.isDiscLike) =
      B.app _ (pt isBasic_univ_univ.isDiscLike) :=
  rfl

/-- The opposite algebra lies over the nerve of pointed finite sets when the algebra does. -/
theorem oppositeAlgebra_comp {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}
    {B : (IntervalOp.{u} univ).1 ⟶ V} (hB : B ≫ q = (IntervalOp.{u} univ).2) :
    oppositeAlgebra B ≫ q = (IntervalOp.{u} univ).2 := by
  change (reflection ≫ B) ≫ q = _
  rw [Category.assoc, hB]
  rfl

/-! ### The opposite of a commutative algebra -/

/-- The `E₁`-algebra "`U` is not empty" with values in truth values, which is commutative, is
equivalent to its opposite algebra. -/
theorem areNaturallyEquivalentOver_oppositeAlgebra_ofPred_nonempty :
    AreNaturallyEquivalentOver PropFam.proj.{1}
      (ofPred (fun U : Set ℝ => U.Nonempty) fun _ _ h hU => hU.mono h)
      (oppositeAlgebra (ofPred (fun U : Set ℝ => U.Nonempty) fun _ _ h hU => hU.mono h)) := by
  refine (EquivalentOverSanity.areNaturallyEquivalentOver_nerveMap_iff PropFam.index
    (F := Fam.predFunctor (fun U : Set ℝ => U.Nonempty) fun _ _ h hU => hU.mono h)
    (G := reflectionFunctor ⋙
      Fam.predFunctor (fun U : Set ℝ => U.Nonempty) fun _ _ h hU => hU.mono h)).2
    ⟨NatIso.ofComponents (fun X =>
      { hom := ⟨some, fun i j hij hi => Option.some.inj hij ▸ hi.preimage neg_surjective⟩
        inv := ⟨some, fun i j hij hi => Option.some.inj hij ▸
          (show (X.mem i).Nonempty from
            let ⟨x, hx⟩ := (hi : ((fun x : ℝ => -x) ⁻¹' X.mem i).Nonempty)
            ⟨-x, hx⟩)⟩
        hom_inv_id := rfl
        inv_hom_id := rfl }) fun f => Subtype.ext (funext fun i => ?_), fun X => ⟨rfl, rfl⟩⟩
  exact Option.bind_fun_some _

/-! ### The opposite of the algebra of first labels -/

/-- In the algebra of first labels, the image of the reflected inclusion of `(0, 1)` and
`(2, 3)` in `(0, 3)`, the inclusion of `(-1, 0)` and `(-3, -2)` in `(-3, 0)`, sends a labelling
of the first set and a labelling of the second to the label of the second when this is not
`none`, and to the label of the first otherwise. -/
theorem labelFunctor_map_reflectionFunctor_map_twoInOne (S : Type)
    (x : ∀ i, (reflectionFunctor.map Fam.twoInOne).down.1 i = some (0 : Fin 1) →
      {g : ℝ → Option S // IsLabelling ((reflectionFunctor.obj
        (Fam.pair (J := univ) (Fam.isDiscLike_Ioo (show (0 : ℝ) < 1 by norm_num))
          (Fam.isDiscLike_Ioo (show (2 : ℝ) < 3 by norm_num)))).mem i) g})
    {t' : ℝ} (ht' : t' ∈ Ioo (-3 : ℝ) 0) :
    (((reflectionFunctor ⋙ Fam.labelFunctor S univ).map Fam.twoInOne).map (0 : Fin 1) x).1 t' =
      ((x (1 : Fin 2) rfl).1 (-5 / 2)).orElse fun _ => (x (0 : Fin 2) rfl).1 (-1 / 2) :=
  Fam.labelFunctor_map_apply (reflectionFunctor.map Fam.twoInOne) (0 : Fin 1)
    (i₀ := (1 : Fin 2)) (i₁ := (0 : Fin 2)) rfl rfl
    (fun i _ => (Fin.exists_fin_two.1 ⟨i, rfl⟩).symm)
    (ordConnected_Ioo.preimage_anti fun _ _ hab => neg_le_neg hab)
    (ordConnected_Ioo.preimage_anti fun _ _ hab => neg_le_neg hab)
    (ordConnected_Ioo.preimage_anti fun _ _ hab => neg_le_neg hab)
    (show -(-5 / 2 : ℝ) ∈ Ioo (2 : ℝ) 3 by norm_num)
    (show -(-1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num) (by norm_num) x
    (show -t' ∈ Ioo (0 : ℝ) 3 from ⟨by linarith [ht'.2], by linarith [ht'.1]⟩)

/-- The opposite of the algebra of first labels is the algebra of last labels.  The algebra of
first labels multiplies the label `a` of `(0, 1)` and the label `b` of `(2, 3)` to `a` when `a`
is not `none`, and to `b` otherwise.  The opposite algebra is the nerve of the functor that
labels the reflected sets, and it multiplies the label `a` of the first set, now `(-1, 0)`,
and the label `b` of the second, now `(-3, -2)`, to `b` when `b` is not `none`, and to `a`
otherwise: the factors are exchanged. -/
theorem oppositeAlgebra_firstLabel (S : Type) :
    oppositeAlgebra (firstLabel S univ) =
        nerveMap (reflectionFunctor ⋙ Fam.labelFunctor S univ) ∧
      (∀ (a b : Option S) (t' : ℝ), t' ∈ Ioo (0 : ℝ) 3 →
        Fam.labelProd S Fam.twoInOne (0 : Fin 1) ![a, b] t' = a.orElse fun _ => b) ∧
      ∀ (a b : Option S) (t' : ℝ), t' ∈ Ioo (-3 : ℝ) 0 →
        Fam.labelProd S (reflectionFunctor.map Fam.twoInOne) (0 : Fin 1) ![a, b] t' =
          b.orElse fun _ => a := by
  refine ⟨rfl, fun a b t' ht' => Fam.labelProd_twoInOne S a b ht', fun a b t' ht' => ?_⟩
  refine (labelFunctor_map_reflectionFunctor_map_twoInOne S _ ht').trans ?_
  exact congrArg₂ (fun o o' : Option S => o.orElse fun _ => o')
    (constLabelling_apply (U := (fun x : ℝ => -x) ⁻¹' Ioo (2 : ℝ) 3) b (t := -5 / 2)
      (show -(-5 / 2 : ℝ) ∈ Ioo (2 : ℝ) 3 by norm_num))
    (constLabelling_apply (U := (fun x : ℝ => -x) ⁻¹' Ioo (0 : ℝ) 1) a (t := -1 / 2)
      (show -(-1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num))

/-- The opposite of the `E₁`-algebra of first labels is an `E₁`-algebra in sets with the
cartesian product. -/
theorem isE1Algebra_oppositeAlgebra_firstLabel (S : Type) :
    IsE1Algebra TypeProd.proj (oppositeAlgebra (firstLabel S univ)) :=
  isE1Algebra_oppositeAlgebra (IntervalSanity.isE1Algebra_firstLabel S).1

/-- The algebra of first labels with two labels is not commutative, and it is not equivalent
to its opposite algebra: an equivalence would be a bijection `c` of `Option Bool` with
`c (a * b) = c b * c a` for the product that keeps the first factor that is not `none`, and
there is none. -/
theorem not_areNaturallyEquivalentOver_oppositeAlgebra_firstLabel :
    ¬ AreNaturallyEquivalentOver TypeProd.proj (firstLabel Bool univ)
      (oppositeAlgebra (firstLabel Bool univ)) := by
  intro h
  obtain ⟨e, he⟩ := (EquivalentOverSanity.areNaturallyEquivalentOver_nerveMap_iff TypeProd.index
    (F := Fam.labelFunctor Bool univ)
    (G := reflectionFunctor ⋙ Fam.labelFunctor Bool univ)).1 h
  have hidx : ∀ X : Fam.{0} univ, (e.hom.app X).index = some := fun X => by
    obtain ⟨h1, hm⟩ := he X
    funext i
    exact (congrFun hm i).trans (FinPtd.eqToHom_apply h1 i)
  obtain ⟨cP, hcP⟩ := TypeProd.exists_map_eq_of_index_eq_some (e.hom.app _) (hidx
    (Fam.pair (J := univ) (Fam.isDiscLike_Ioo (show (0 : ℝ) < 1 by norm_num))
      (Fam.isDiscLike_Ioo (show (2 : ℝ) < 3 by norm_num))))
  obtain ⟨cY, hcY⟩ := TypeProd.exists_map_eq_of_index_eq_some (e.hom.app _) (hidx
    (Fam.single (Fam.isDiscLike_Ioo (show (0 : ℝ) < 3 by norm_num))))
  have key : ∀ a : ∀ i : Fin 2, {g : ℝ → Option Bool // IsLabelling
      ((Fam.pair (J := univ) (Fam.isDiscLike_Ioo (show (0 : ℝ) < 1 by norm_num))
        (Fam.isDiscLike_Ioo (show (2 : ℝ) < 3 by norm_num))).mem i) g},
      cY (0 : Fin 1) (((Fam.labelFunctor Bool univ).map Fam.twoInOne).map (0 : Fin 1)
          fun i _ => a i) =
        ((reflectionFunctor ⋙ Fam.labelFunctor Bool univ).map Fam.twoInOne).map (0 : Fin 1)
          fun i _ => cP i (a i) := by
    intro a
    have h1 := TypeProd.map_eq_of_eq (e.hom.naturality Fam.twoInOne) (0 : Fin 1) (fun i _ => a i)
    refine ((hcY 0 _).symm.trans h1).trans ?_
    change ((reflectionFunctor ⋙ Fam.labelFunctor Bool univ).map Fam.twoInOne).map (0 : Fin 1)
      (fun j _ => (e.hom.app _).map j fun i _ => a i) = _
    exact congrArg (((reflectionFunctor ⋙ Fam.labelFunctor Bool univ).map Fam.twoInOne).map
      (0 : Fin 1)) (funext fun j => funext fun _ => hcP j _)
  have hsurj : Function.Surjective (cP (1 : Fin 2)) := fun b => by
    obtain ⟨x, hx⟩ := (TypeProd.bijective_map_of_isIso (e.hom.app
      (Fam.pair (J := univ) (Fam.isDiscLike_Ioo (show (0 : ℝ) < 1 by norm_num))
        (Fam.isDiscLike_Ioo (show (2 : ℝ) < 3 by norm_num)))) (1 : Fin 2)).2 b
    exact ⟨x (1 : Fin 2) _, (hcP (1 : Fin 2) x).symm.trans hx⟩
  obtain ⟨bT, hbT⟩ := hsurj (constLabelling _ (some true))
  obtain ⟨bF, hbF⟩ := hsurj (constLabelling _ (some false))
  let a₀ : ∀ i : Fin 2, {g : ℝ → Option Bool // IsLabelling
      ((Fam.pair (J := univ) (Fam.isDiscLike_Ioo (show (0 : ℝ) < 1 by norm_num))
        (Fam.isDiscLike_Ioo (show (2 : ℝ) < 3 by norm_num))).mem i) g} :=
    fun i => constLabelling _ (some true)
  have hor : ∀ (o : Option Bool) (f : Unit → Option Bool) (c : Bool), o = some c →
      o.orElse f = some c := by
    rintro _ f c rfl
    rfl
  have hval : ∀ b, ∀ t' : ℝ,
      (((Fam.labelFunctor Bool univ).map Fam.twoInOne).map (0 : Fin 1)
        fun i _ => Function.update a₀ (1 : Fin 2) b i).1 t' =
        if t' ∈ Ioo (0 : ℝ) 3 then some true else none := by
    intro b t'
    by_cases ht' : t' ∈ Ioo (0 : ℝ) 3
    · have h0 : (Function.update a₀ (1 : Fin 2) b (0 : Fin 2)).1 (1 / 2) = some true :=
        (congrArg (fun z : {g : ℝ → Option Bool // IsLabelling (Ioo (0 : ℝ) 1) g} => z.1 (1 / 2))
          (Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1) b a₀)).trans
          (constLabelling_apply _ (by norm_num : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1))
      exact (Fam.labelFunctor_map_twoInOne Bool _ ht').trans
        ((hor _ _ _ h0).trans (if_pos ht').symm)
    · rw [if_neg ht']
      exact (((Fam.labelFunctor Bool univ).map Fam.twoInOne).map (0 : Fin 1) _).2.eq_none ht'
  have hG : ∀ (b : {g : ℝ → Option Bool // IsLabelling (Ioo (2 : ℝ) 3) g}) (c : Bool),
      cP (1 : Fin 2) b = constLabelling _ (some c) →
      (((reflectionFunctor ⋙ Fam.labelFunctor Bool univ).map Fam.twoInOne).map (0 : Fin 1)
        fun i _ => cP i (Function.update a₀ (1 : Fin 2) b i)).1 (-1) = some c := by
    intro b c hb
    have h1 : (cP (1 : Fin 2) (Function.update a₀ (1 : Fin 2) b (1 : Fin 2))).1 (-5 / 2) =
        some c :=
      (congrArg (fun z : {g : ℝ → Option Bool // IsLabelling (Ioo (2 : ℝ) 3) g} =>
        (cP (1 : Fin 2) z).1 (-5 / 2)) (Function.update_self (1 : Fin 2) b a₀)).trans
        ((congrArg (fun y : {g : ℝ → Option Bool // IsLabelling
          ((fun x : ℝ => -x) ⁻¹' Ioo (2 : ℝ) 3) g} => y.1 (-5 / 2)) hb).trans
          (constLabelling_apply _ (show -(-5 / 2 : ℝ) ∈ Ioo (2 : ℝ) 3 by norm_num)))
    exact (labelFunctor_map_reflectionFunctor_map_twoInOne Bool _
      (show (-1 : ℝ) ∈ Ioo (-3 : ℝ) 0 from ⟨by norm_num, by norm_num⟩)).trans (hor _ _ _ h1)
  have hA : ((Fam.labelFunctor Bool univ).map Fam.twoInOne).map (0 : Fin 1)
      (fun i _ => Function.update a₀ (1 : Fin 2) bT i) =
      ((Fam.labelFunctor Bool univ).map Fam.twoInOne).map (0 : Fin 1)
        (fun i _ => Function.update a₀ (1 : Fin 2) bF i) :=
    Subtype.ext (funext fun t' => (hval bT t').trans (hval bF t').symm)
  have hB := (key _).symm.trans ((congrArg (cY (0 : Fin 1)) hA).trans (key _))
  have hfin : some true = some false :=
    (hG bT true hbT).symm.trans ((congrArg (fun y : {g : ℝ → Option Bool // IsLabelling
      ((fun x : ℝ => -x) ⁻¹' Ioo (0 : ℝ) 3) g} => y.1 (-1)) hB).trans (hG bF false hbF))
  exact absurd (Option.some.inj hfin) (by decide)

end OppositeAlgebraSanity

end FactorizationHomology
