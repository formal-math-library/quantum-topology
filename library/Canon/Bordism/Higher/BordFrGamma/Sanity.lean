import Canon.Bordism.Higher.BordFrGamma
import Canon.Bordism.Higher.BordStrGamma.Sanity
import Canon.Bordism.Higher.ClosedFramedManifold.Witnesses.FramedLoopCategory
import Canon.Bordism.Higher.FoldedStrip.Sanity
import Canon.Bordism.Higher.SignedPoint.Sanity
import Canon.HigherCat.DwyerKan.Witnesses.CompletionUnique
import Canon.Lemmas.Bordism.Higher.Bend
import Canon.Lemmas.Bordism.Higher.CircleLoop
import Canon.Lemmas.Bordism.Higher.FramedPointCount
import Canon.Lemmas.Bordism.Higher.FramedPointTheory
import Canon.Lemmas.Bordism.Higher.PBordNotKan
import Canon.Lemmas.HigherCat.ArrowOfVertex

/-!
# Tests for the symmetric monoidal `(∞, n)`-category of framed bordisms

* With the universe not raised, these categories are the categories of bordisms with the
  structure of the trivial bundle over a point, `HigherBord.BordStrGamma`, under the identity
  of the lifted and the unlifted bordisms; so the value at `⟨1⟩` is a framed bordism category in
  the sense of `HigherBord.BordFr`.  For `n = 0` one exists, in every universe.
* The values are complete, and every class of objects comes from a tuple of framed bordisms.
* The choices do not matter: all of them map by levelwise weak equivalences to completions of
  one replacement, they identify the same tuples, and a map between two of them under the
  bordisms is a levelwise weak equivalence.
* For `n = 1` the framings matter.  The positive and the negative point are inequivalent, there
  are no arrows between them, and neither is the empty object; the negative point is the dual of
  the positive one, as the bend is an arrow from the empty object to their union, while there is
  none to a single point; so no map that forgets the framings gives such a category.
* In dimension one the morphisms are the bordisms: the bend is a coevaluation, and the framed
  circle is a morphism between two empty objects that differs from the empty morphism.
* In dimension two every evaluation strip is a morphism from two sheets to the empty object and
  every coevaluation strip one back.
* For every `n` the value at `⟨0⟩` has one object up to equivalence and the spaces of arrows
  are those of the replacement.  Existence for `n ≥ 1` is the theorem on the bordism categories,
  in the form of `exists_iff_exists_isCompletion`: it is `FurtherNotions.exists_framedBord`, which
  rests on the proofs about bordisms and so stands with them, in
  `Canon.Bridge.Proofs.HigherBord.BordismCategories`.
* For `n = 0` the point and the empty bordism are different objects, so the terminal `Γ`-object
  is no such category.  Two discrete points are none for any `n`, and for `n ≥ 1` the bordisms
  themselves are none, since their levels are not Kan complexes.
-/

namespace HigherBord

open CategoryTheory Opposite Simplicial HigherCat NUpleSimplicialSpace Bundle

namespace BordFrGammaSanity

universe w

variable {n : ℕ} {B B' : SegalGamma ⥤ NUpleSimplicialSpace.{w} n}
  {k : PBordFrGamma n n ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{w, 0} ⟶ B}
  {k' : PBordFrGamma n n ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{w, 0} ⟶ B'}

/-- Every value is an `(∞, n)`-category: a complete `n`-fold Segal space. -/
theorem isCompleteNFoldSegal_obj (h : IsFramedBordismCategory k) (m : SegalGamma) :
    IsCompleteNFoldSegal (B.obj m) := by
  obtain ⟨P, j, c, -, -, hc⟩ := h
  exact (hc m).2.1

/-- Every class of objects of every value is that of the image of a tuple of framed bordisms. -/
theorem surjective_quot_map (h : IsFramedBordismCategory k) (m : SegalGamma) :
    Function.Surjective (Quot.map (objMap (k.app m))
      fun _ _ e => IsEquivalentObj.map (k.app m) e) := by
  obtain ⟨P, j, c, rfl, hj, hc⟩ := h
  intro q
  obtain ⟨p, rfl⟩ := (hc m).2.2.surjective_quot_map q
  induction p using Quot.ind with | _ x' => ?_
  obtain ⟨a, ha⟩ := (hj m (op (zeroIndex n))).bijective_mapπ₀.2 (SSet.π₀.mk x')
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective a
  refine ⟨Quot.mk _ x, ?_⟩
  have h1 : Quot.mk (IsEquivalentObj (P.obj m)) (objMap (j.app m) x) = Quot.mk _ x' :=
    congrArg (SSet.π₀.lift (fun v => Quot.mk (IsEquivalentObj (P.obj m)) v)
      fun _ _ e => Quot.sound (isEquivalentObj_of_edge _ e)) ha
  exact congrArg (Quot.map (objMap (c.app m)) fun _ _ e => IsEquivalentObj.map (c.app m) e) h1

/-! ### The choices do not matter -/

/-- All categories of framed bordisms are completions of one replacement of the bordisms, up to
weak homotopy equivalences at every level that are compatible with the maps from the
bordisms. -/
theorem exists_replacement_isCompletion (n : ℕ) :
    ∃ (Q : SegalGamma ⥤ NUpleSimplicialSpace.{w} n)
      (j : PBordFrGamma n n ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{w, 0} ⟶ Q),
      (∀ m K, IsWeakEquivalence ((j.app m).app K)) ∧
        ∀ (B : SegalGamma ⥤ NUpleSimplicialSpace.{w} n)
          (k : PBordFrGamma n n ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{w, 0} ⟶ B),
          IsFramedBordismCategory k →
            ∃ (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) (a : B ⟶ C) (g : Q ⟶ C),
              k ≫ a = j ≫ g ∧ (∀ m K, IsWeakEquivalence ((a.app m).app K)) ∧
                ∀ m, IsCompletion (g.app m) := by
  obtain ⟨W, N, hW, hN⟩ := exists_kanReplacement_functor.{w} n
  refine ⟨_ ⋙ W, (Functor.rightUnitor _).inv ≫ Functor.whiskerLeft _ N,
    fun m K => by simpa using hN _ K, fun B k hk => ⟨B ⋙ W,
      (Functor.rightUnitor _).inv ≫ Functor.whiskerLeft B N, Functor.whiskerRight k W, ?_,
      fun m K => by simpa using hN _ K, fun m => ?_⟩⟩
  · ext m : 2
    simpa using N.naturality (k.app m)
  · obtain ⟨P, j, c, hjc, hj, hc⟩ := hk
    have h := (hc m).map_kanReplacement (hj m) hW hN
    rw [← NatTrans.comp_app, hjc] at h
    exact h

/-- Two tuples of framed bordisms have equivalent images in one category of framed bordisms
exactly when they have in another. -/
theorem isEquivalentObj_iff (h : IsFramedBordismCategory k) (h' : IsFramedBordismCategory k')
    (m : SegalGamma) (x x' : NUpleSimplicialSpace.Obj ((PBordFrGamma n n ⋙
      (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{w, 0}).obj m)) :
    IsEquivalentObj (B.obj m) (objMap (k.app m) x) (objMap (k.app m) x') ↔
      IsEquivalentObj (B'.obj m) (objMap (k'.app m) x) (objMap (k'.app m) x') := by
  obtain ⟨P, j, c, rfl, hj, hc⟩ := h
  obtain ⟨P', j', c', rfl, hj', hc'⟩ := h'
  exact (hc m).isEquivalentObj_comp_iff (hc' m) (hj m) (hj' m) x x'

/-- A map between two categories of framed bordisms under the bordisms is a weak homotopy
equivalence at every level. -/
theorem isWeakEquivalence_app_of_comp_eq (h : IsFramedBordismCategory k)
    (h' : IsFramedBordismCategory k') {g : B ⟶ B'} (e : k ≫ g = k') (m : SegalGamma)
    (K : (Fin n → SimplexCategory)ᵒᵖ) : IsWeakEquivalence ((g.app m).app K) := by
  obtain ⟨P, j, c, rfl, hj, hc⟩ := h
  obtain ⟨P', j', c', rfl, hj', hc'⟩ := h'
  exact (hc m).isWeakEquivalence_app_of_comp_eq (hc' m) (hj m) (hj' m) (NatTrans.congr_app e m) K

/-! ### Framed points, and the universe of the bordisms -/

/-- For `n = 0` a category of framed bordisms exists, in every universe. -/
theorem exists_isFramedBordismCategory_zero :
    ∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{w} 0)
      (k : PBordFrGamma 0 0 ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{w, 0} ⟶ B),
      IsFramedBordismCategory k :=
  let ⟨B, i, hi⟩ := exists_isCompletion_app_zero
    (PBordFrGamma 0 0 ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{w, 0})
  ⟨B, i, _, 𝟙 _, i, Category.id_comp i, fun _ _ => isWeakEquivalence_id _, hi⟩

/-- Lifting the framed bordisms to their own universe changes nothing. -/
noncomputable def liftIso (n : ℕ) :
    PBordFrGamma n n ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{0, 0} ≅
      PBordFrGamma n n :=
  Functor.isoWhiskerLeft _ ((Functor.whiskeringRight _ _ _).mapIso
    (NatIso.ofComponents (fun X => NatIso.ofComponents fun _ =>
      { hom := TypeCat.ofHom ULift.down, inv := TypeCat.ofHom ULift.up }) :
        SSet.uliftFunctor.{0, 0} ≅ 𝟭 SSet.{0})) ≪≫
    NatIso.ofComponents fun _ => Functor.rightUnitor _

/-- In the universe of the bordisms the categories of framed bordisms are exactly the categories
of bordisms with the structure of the trivial bundle of rank `n` over a point. -/
theorem iff_exists_bordStrGamma {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (k : PBordFrGamma n n ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{0, 0} ⟶ B) :
    IsFramedBordismCategory k ↔
      ∃ G : BordStrGamma (EuclideanSpace ℝ (Fin n))
          (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n n,
        (⟨G.obj, (liftIso n).hom ≫ G.incl⟩ : Σ C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n,
          PBordFrGamma n n ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{0, 0} ⟶ C) =
          ⟨B, k⟩ := by
  constructor
  · rintro ⟨P, j, c, rfl, hj, hc⟩
    exact ⟨⟨B, ((liftIso n).inv ≫ j) ≫ c, P, (liftIso n).inv ≫ j, c, rfl,
      fun m K => (isWeakEquivalence_of_isIso (((liftIso n).inv.app m).app K)).comp (hj m K), hc⟩,
      congrArg (Sigma.mk B)
        ((congrArg _ (Category.assoc _ _ _)).trans ((liftIso n).hom_inv_id_assoc _))⟩
  · rintro ⟨⟨C, i, P, j, c, rfl, hj, hc⟩, e⟩
    simp only [Sigma.mk.injEq] at e
    obtain ⟨rfl, e⟩ := e
    obtain rfl := eq_of_heq e
    exact ⟨P, (liftIso n).hom ≫ j, c, Category.assoc _ _ _,
      fun m K => (isWeakEquivalence_of_isIso (((liftIso n).hom.app m).app K)).comp (hj m K), hc⟩

/-- The value at `⟨1⟩` is a framed bordism category in the sense of `HigherBord.BordFr`. -/
theorem exists_bordFr_obj_eq {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    {k : PBordFrGamma n n ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{0, 0} ⟶ B}
    (h : IsFramedBordismCategory k) : ∃ G : BordFr n, G.obj = B.obj (1 : ℕ) := by
  obtain ⟨G, e⟩ := (iff_exists_bordStrGamma k).1 h
  obtain ⟨φ, G', -, e'⟩ := BordStrGammaSanity.exists_bordFr_obj_eq_obj_one G
  exact ⟨G', (congrArg Sigma.fst e').trans (congrArg (fun C => C.obj (1 : ℕ))
    (congrArg Sigma.fst e))⟩

/-- For `n = 0` the framed point and the empty bordism are different objects. -/
theorem not_isEquivalentObj_empty_point {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 0}
    {k : PBordFrGamma 0 0 ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{0, 0} ⟶ B}
    (h : IsFramedBordismCategory k) :
    ¬ IsEquivalentObj (B.obj (1 : ℕ))
      (objMap (k.app (1 : ℕ)) (ULift.up (PBordStrGamma.empty (EuclideanSpace ℝ (Fin 0))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 0))) 0 0 1)))
      (objMap (k.app (1 : ℕ)) (ULift.up (PBordFrGamma.point 0))) := by
  obtain ⟨G, e⟩ := (iff_exists_bordStrGamma k).1 h
  simp only [Sigma.mk.injEq] at e
  obtain ⟨rfl, e⟩ := e
  obtain rfl := eq_of_heq e
  exact BordStrGammaSanity.not_isEquivalentObj_empty_point G

/-- For `n = 0` a category of framed bordisms has the universal property towards commutative
monoids, read as symmetric monoidal categories with identity morphisms only: every map from the
framed points to one factors through it. -/
theorem exists_factor_zero {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 0}
    {k : PBordFrGamma 0 0 ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{0, 0} ⟶ B}
    (h : IsFramedBordismCategory k) (A : AddCommMonCat.{0})
    (c : PBordFrGamma 0 0 ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{0, 0} ⟶
      (gammaConst 0).obj A) :
    ∃ c' : B ⟶ (gammaConst 0).obj A, k ≫ c' = c :=
  exists_factor_framedPoints h A c

/-! ### Unit and morphisms -/

/-- The morphisms of a category of framed bordisms are those of the replacement of the bordisms:
between any two of its tuples the map of spaces of arrows is a Dwyer–Kan equivalence, one
dimension down. -/
theorem exists_isDwyerKanEquivalence_homSpaceMap
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + 1)}
    {k : PBordFrGamma (n + 1) (n + 1) ⋙
      (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{w, 0} ⟶ B}
    (h : IsFramedBordismCategory k) :
    ∃ (P : SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + 1))
      (j : PBordFrGamma (n + 1) (n + 1) ⋙
        (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{w, 0} ⟶ P) (c : P ⟶ B),
      j ≫ c = k ∧ (∀ m K, IsWeakEquivalence ((j.app m).app K)) ∧
        ∀ (m : SegalGamma) (x x' : (P.obj m).Obj),
          IsDwyerKanEquivalence (homSpaceMap (c.app m) x x') := by
  obtain ⟨P, j, c, e, hj, hc⟩ := h
  exact ⟨P, j, c, e, hj, fun m x x' => (hc m).2.2.2 x x'⟩

/-- For every `n` the value at `⟨0⟩` has one object up to equivalence, the class of the empty
tuple: the unit of disjoint union. -/
theorem subsingleton_quot_obj_zero {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    {k : PBordFrGamma n n ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{0, 0} ⟶ B}
    (h : IsFramedBordismCategory k) :
    Subsingleton (Quot (IsEquivalentObj (B.obj (0 : ℕ)))) := by
  obtain ⟨G, e⟩ := (iff_exists_bordStrGamma k).1 h
  simp only [Sigma.mk.injEq] at e
  obtain ⟨rfl, -⟩ := e
  exact BordStrGammaSanity.subsingleton_quot_obj_zero G

/-- For every `n`, some category of framed bordisms exists in the universe of the bordisms
exactly when some `Γ`-object that receives a levelwise weak homotopy equivalence from the framed
bordisms has completion maps at every value; that the latter holds is a clause of the theorem on
the bordism categories. -/
theorem exists_iff_exists_isCompletion (n : ℕ) :
    (∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
      (k : PBordFrGamma n n ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{0, 0} ⟶ B),
      IsFramedBordismCategory k) ↔
      ∃ (P' B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (j : PBordFrGamma n n ⟶ P')
          (i : P' ⟶ B),
        (∀ m K, IsWeakEquivalence ((j.app m).app K)) ∧ ∀ m, IsCompletion (i.app m) := by
  constructor
  · rintro ⟨B, k, P, j, c, -, hj, hc⟩
    exact ⟨P, B, (liftIso n).inv ≫ j, c,
      fun m K => (isWeakEquivalence_of_isIso (((liftIso n).inv.app m).app K)).comp (hj m K), hc⟩
  · rintro ⟨P, B, j, c, hj, hc⟩
    exact ⟨B, _, P, (liftIso n).hom ≫ j, c, rfl,
      fun m K => (isWeakEquivalence_of_isIso (((liftIso n).hom.app m).app K)).comp (hj m K), hc⟩

/-! ### The framings -/

open PBordFrGamma in
/-- The signed count of a point in dimension one is its sign. -/
theorem signedCount_signedPoint (ε : ℤˣ) :
    signedCount (k := fun _ => 0) (PBordFrGamma.signedPoint 1 ε) = ε := by
  rw [signedCount_eq_at (k := fun _ => 0) (PBordFrGamma.signedPoint 1 ε) (j := 0) (t := 1 / 2)
    (ExtSimplex.vertex 0) ⟨by show (0 : ℝ) < 1 / 2; norm_num, by show (1 : ℝ) / 2 < 1; norm_num⟩]
  have hset : ∀ b : Bool, GraphInf.signedPoints ((PBordFrGamma.signedPoint 1 ε).1.2 0) (1 / 2)
      (ExtSimplex.vertex 0) b =
      {y | y = (0, fun _ => 1 / 2, ExtSimplex.vertex 0) ∧ HasSign b ((ε : ℤ) : ℝ)} := by
    intro b
    refine Set.ext fun y => ⟨?_, ?_⟩
    · rintro ⟨ht, hs, z, hz, rfl, hsign⟩
      obtain ⟨h1, -, -, h4⟩ := (SignedPointSanity.mem_signedPoint_graph 1 ε z).1 hz
      refine ⟨Prod.ext h1 (Prod.ext (funext fun i => ?_) hs), ?_⟩
      · rw [Fin.fin_one_eq_zero i]; exact ht
      · have hp : LineGraph.product z = ((ε : ℤ) : ℝ) * (z.1.2.2 0) ^ 2 := by
          rw [LineGraph.product, h4]
          show z.1.2.2 0 * (if (0 : Fin 1) = 0 then ((ε : ℤ) : ℝ) * z.1.2.2 0 else z.1.2.2 0) = _
          rw [if_pos rfl]
          ring
        rw [hp] at hsign
        cases b
        · exact neg_of_mul_neg_left hsign (sq_nonneg _)
        · exact pos_of_mul_pos_left hsign (sq_nonneg _)
    · rintro ⟨rfl, hsign⟩
      refine ⟨rfl, rfl, (((0, fun _ => 1 / 2, ExtSimplex.vertex 0), (0, fun _ => 1)),
        ⟨PUnit.unit, WithLp.toLp 2 fun _ => ((ε : ℤ) : ℝ)⟩),
        (SignedPointSanity.mem_signedPoint_graph 1 ε _).2
          ⟨rfl, fun _ => by norm_num, rfl, ?_⟩, rfl, ?_⟩
      · refine congrArg (TotalSpace.mk PUnit.unit) (congrArg (WithLp.toLp 2) (funext fun i => ?_))
        simp [Fin.fin_one_eq_zero i]
      · show HasSign b (1 * ((ε : ℤ) : ℝ))
        rwa [one_mul]
  rw [GraphInf.signedCount, hset, hset]
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [HasSign, (zero_lt_one' ℝ).not_gt]

open PBordFrGamma in
/-- The signed count of an empty bordism is zero. -/
theorem signedCount_empty (I : IntSimplex 0 0) :
    signedCount (k := fun _ => 0) (StableStrTuple.empty (EuclideanSpace ℝ (Fin 1))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 1 (fun _ : Fin 1 => I)) = 0 := by
  have h : ∀ b t, GraphInf.signedPoints (l := 0) ∅ t (ExtSimplex.vertex 0) b = ∅ := fun b t =>
    Set.eq_empty_of_forall_notMem fun y hy => hy.2.2.choose_spec.1
  show GraphInf.signedCount ∅ _ _ = 0
  simp [GraphInf.signedCount, h]

section Framed

variable {B₁ : SegalGamma ⥤ NUpleSimplicialSpace.{w} 1}
  {k₁ : PBordFrGamma 1 1 ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{w, 0} ⟶ B₁}

/-- In every category of framed one-bordisms the positive point and the negative point are
different objects, without an arrow from one to the other. -/
theorem isEmpty_arrow_signedPoint (h : IsFramedBordismCategory k₁) :
    IsEmpty ((B₁.obj (1 : ℕ)).homSpace
      (objMap (k₁.app (1 : ℕ)) (ULift.up (PBordFrGamma.signedPoint 1 1)))
      (objMap (k₁.app (1 : ℕ)) (ULift.up (PBordFrGamma.signedPoint 1 (-1))))).Obj := by
  refine ⟨fun u => ?_⟩
  have e := PBordFrGamma.signedCount_eq_of_arrow h _ _ u
  rw [signedCount_signedPoint, signedCount_signedPoint] at e
  simp at e

/-- In every category of framed one-bordisms the positive point and the negative point are
inequivalent. -/
theorem not_isEquivalentObj_signedPoint (h : IsFramedBordismCategory k₁) :
    ¬ IsEquivalentObj (B₁.obj (1 : ℕ))
      (objMap (k₁.app (1 : ℕ)) (ULift.up (PBordFrGamma.signedPoint 1 1)))
      (objMap (k₁.app (1 : ℕ)) (ULift.up (PBordFrGamma.signedPoint 1 (-1)))) := fun e => by
  have e' := PBordFrGamma.signedCount_eq_of_isEquivalentObj h _ _ e
  rw [signedCount_signedPoint, signedCount_signedPoint] at e'
  simp at e'

/-- Neither point is the empty object, and no arrow joins the empty object to one of them. -/
theorem isEmpty_arrow_empty_signedPoint (h : IsFramedBordismCategory k₁) (I : IntSimplex 0 0)
    (ε : ℤˣ) :
    IsEmpty ((B₁.obj (1 : ℕ)).homSpace
      (objMap (k₁.app (1 : ℕ)) (ULift.up (StableStrTuple.empty (EuclideanSpace ℝ (Fin 1))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 1 (fun _ : Fin 1 => I))))
      (objMap (k₁.app (1 : ℕ)) (ULift.up (PBordFrGamma.signedPoint 1 ε)))).Obj := by
  refine ⟨fun u => ?_⟩
  have e := PBordFrGamma.signedCount_eq_of_arrow h _ _ u
  rw [signedCount_empty, signedCount_signedPoint] at e
  exact ε.ne_zero e.symm

/-- The negative point is equivalent to the line with the opposite framing, by sliding it. -/
theorem isEquivalentObj_oppositeStrand :
    IsEquivalentObj (B₁.obj (1 : ℕ))
      (objMap (k₁.app (1 : ℕ)) (ULift.up (PBordFrGamma.signedPoint 1 (-1))))
      (objMap (k₁.app (1 : ℕ)) (ULift.up PBordFrGamma.oppositeStrand)) := by
  refine isEquivalentObj_of_edge _ ?_
  have h : PBordFrGamma.signedPoint 1 (-1) =
      StableStrTuple.rotate (ContinuousMap.const (ExtSimplex 0) (-1)) (PBordFrGamma.point 1) := by
    refine (SignedPointSanity.signedPoint_eq_rotate 1 (-1)).trans ?_
    refine congrArg (fun g => StableStrTuple.rotate g (PBordFrGamma.point 1))
      (ContinuousMap.ext fun _ => Subtype.ext (Matrix.ext fun i j => ?_))
    obtain rfl := Fin.fin_one_eq_zero i
    obtain rfl := Fin.fin_one_eq_zero j
    show (firstSignMatrix 1 (-1) : Matrix (Fin 1) (Fin 1) ℝ) 0 0 =
      (-1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0
    simp [SignedPointSanity.firstSignMatrix_apply]
  refine (SSet.Edge.mk (X := ((PBordFrGamma 1 1 ⋙
      (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{w, 0}).obj (1 : ℕ)).obj
        (op (zeroIndex 1))) (ULift.up PBordFrGamma.slide) ?_ ?_).map
    ((k₁.app (1 : ℕ)).app (op (zeroIndex 1)))
  · exact congrArg ULift.up (PBordFrGamma.slide_δ_one.trans h.symm)
  · exact congrArg ULift.up PBordFrGamma.slide_δ_zero

/-- The two points are dual: in every category of framed one-bordisms, indeed under every map
out of the bordisms, the bend is an arrow from the empty object to the union of the positive
point and the line with the opposite framing. -/
theorem nonempty_arrow_bendEnds :
    Nonempty ((B₁.obj (1 : ℕ)).homSpace
      (objMap (k₁.app (1 : ℕ)) (ULift.up (StableStrTuple.empty (EuclideanSpace ℝ (Fin 1))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 1
          (fun _ => IntSimplex.const 0 0 (-1) (-1 / 2) (by norm_num)))))
      (objMap (k₁.app (1 : ℕ)) (ULift.up
        ((((PBordFrGamma 1 1).map SegalGamma.fold).app (op (zeroIndex 1))).app (op ⦋0⦌)
          PBordFrGamma.bendEnds)))).Obj := by
  let φ : (op fun _ : Fin 1 => ⦋1⦌) ⟶ op ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) :=
    Quiver.Hom.op (Fin.cases (𝟙 ⦋1⦌) fun i => i.elim0)
  refine ⟨objMap (homSpaceMap (k₁.app (1 : ℕ)) _ _) (arrowOfVertex
    (X := (PBordFrGamma 1 1 ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{w, 0}).obj
      (1 : ℕ))
    (ULift.up ((((PBordFrGamma 1 1).obj (1 : ℕ)).map φ).app (op ⦋0⦌) PBordFrGamma.bend)) ?_)⟩
  apply SSet.yonedaEquiv.injective
  refine (SSet.yonedaEquiv_comp _ _).trans ((congrArg _ (Equiv.apply_symm_apply _ _)).trans ?_)
  -- both ends are cut out of the bend by the vertices of the segment
  have hφ : ∀ j : Fin 2,
      φ ≫ ((consFunctor 0).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ j, 𝟙 (zeroIndex 0)) :
        ((⦋0⦌, zeroIndex 0) : SimplexCategory × (Fin 0 → SimplexCategory)) ⟶
          (⦋1⦌, zeroIndex 0))).op =
      bendVertex j ≫ (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op := fun j =>
    Quiver.Hom.unop_inj (funext (Fin.cases (SimplexCategory.Hom.ext_zero_left _ _ rfl)
      fun i => i.elim0))
  have hid : ∀ (Y : SSet.{0}) (x : Y _⦋0⦌),
      Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x = x := fun Y x => by
    rw [SimplexCategory.const_eq_id]
    simp
  refine Prod.ext ?_ ?_
  · refine congrArg ULift.up ((congrArg (fun q : ((PBordFrGamma 1 1).obj (1 : ℕ)).obj (op fun _ : Fin 1 => ⦋1⦌) ⟶ _ => q.app (op ⦋0⦌) PBordFrGamma.bend)
      ((Functor.map_comp _ _ _).symm.trans ((congrArg ((PBordFrGamma 1 1).obj (1 : ℕ)).map (hφ 0)).trans
        (Functor.map_comp _ _ _)))).trans ?_)
    refine Eq.trans ?_ (hid _ _).symm
    exact congrArg (fun x => (((PBordFrGamma 1 1).obj (1 : ℕ)).map
      (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op).app (op ⦋0⦌) x)
      PBordFrGamma.bend_reindex_zero
  · refine congrArg ULift.up ((congrArg (fun q : ((PBordFrGamma 1 1).obj (1 : ℕ)).obj (op fun _ : Fin 1 => ⦋1⦌) ⟶ _ => q.app (op ⦋0⦌) PBordFrGamma.bend)
      ((Functor.map_comp _ _ _).symm.trans ((congrArg ((PBordFrGamma 1 1).obj (1 : ℕ)).map (hφ 1)).trans
        (Functor.map_comp _ _ _)))).trans ?_)
    refine Eq.trans ?_ (hid _ _).symm
    exact congrArg (fun x => (((PBordFrGamma 1 1).obj (1 : ℕ)).map
      (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op).app (op ⦋0⦌) x)
      PBordFrGamma.bend_reindex_one

end Framed

/-- Maps out of the framed one-bordisms that forget the framings give no category of framed
bordisms. -/
theorem not_forget {B₁ : SegalGamma ⥤ NUpleSimplicialSpace.{w} 1}
    (f : PBordGamma 1 1 ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{w, 0} ⟶ B₁) :
    ¬ IsFramedBordismCategory (Functor.whiskerRight (PBordFrGamma.forget 1 1) _ ≫ f) := by
  intro h
  refine (isEmpty_arrow_signedPoint h).false ?_
  have e : objMap ((Functor.whiskerRight (PBordFrGamma.forget 1 1) _ ≫ f).app (1 : ℕ))
      (ULift.up (PBordFrGamma.signedPoint 1 (-1))) =
      objMap ((Functor.whiskerRight (PBordFrGamma.forget 1 1) _ ≫ f).app (1 : ℕ))
      (ULift.up (PBordFrGamma.signedPoint 1 1)) := by
    refine congrArg (fun q => objMap (f.app (1 : ℕ)) (ULift.up q)) ?_
    exact (SignedPointSanity.forget_signedPoint 1 (-1)).trans
      (SignedPointSanity.forget_signedPoint 1 1).symm
  rw [e]
  exact NUpleSimplicialSpace.idHom _ _

/-! ### The circle is a morphism that is not the empty one -/

/-- Tuples of framed one-bordisms carried along an equality of multi-indices keep their
graphs and intervals. -/
theorem down_map_eqToHom {K K' : Fin 1 → SimplexCategory} (h : K' = K)
    (x : (((frGammaLift.{w} 1).obj (1 : ℕ)).obj (op K)) _⦋0⦌) :
    let y := (((frGammaLift.{w} 1).obj (1 : ℕ)).map (eqToHom h).op).app (op ⦋0⦌) x
    y.down.1.2 0 = x.down.1.2 0 ∧
      ∀ (i : Fin 1) (c : Fin ((K' i).len + 1)), ∃ c' : Fin ((K i).len + 1), ∀ s, (y.down.1.1 i).a c s = (x.down.1.1 i).a c' s ∧
        (y.down.1.1 i).b c s = (x.down.1.1 i).b c' s := by
  subst h
  rw [eqToHom_refl, op_id, CategoryTheory.Functor.map_id]
  exact ⟨rfl, fun i c => ⟨c, fun s => ⟨rfl, rfl⟩⟩⟩

/-- The empty bordism over the two intervals of the framed circle. -/
noncomputable def emptyCylinder :
    (((PBordFrGamma 1 1).obj (1 : ℕ)).obj (op fun _ : Fin 1 => ⦋1⦌)) _⦋0⦌ :=
  StableStrTuple.empty _ _ 1 1 PBordStrGamma.circle.1.1

/-- In the framed one-bordisms the circle and the empty bordism over the same intervals lie in
different components. -/
theorem π₀_mk_circle_ne_emptyCylinder :
    SSet.π₀.mk (X := frSlice.{w} _⦋1⦌) frSliceCircle ≠
      SSet.π₀.mk (X := frSlice.{w} _⦋1⦌) (ULift.up emptyCylinder) := by
  intro e
  have e' := congrArg (SSet.mapπ₀ ((sliceIncl (𝟙 (frGammaLift.{w} 1))).app (op ⦋1⦌))) e
  let M : (Fin (1 + 1) → SimplexCategory)ᵒᵖ := op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1))
  let q : (((extendedFrGamma.{w} 1).obj (1 : ℕ)).obj M) _⦋0⦌ :=
    ((sliceIncl (𝟙 (frGammaLift.{w} 1))).app (op ⦋1⦌)).app (op ⦋0⦌) frSliceCircle
  let q' : (((extendedFrGamma.{w} 1).obj (1 : ℕ)).obj M) _⦋0⦌ :=
    ((sliceIncl (𝟙 (frGammaLift.{w} 1))).app (op ⦋1⦌)).app (op ⦋0⦌) (ULift.up emptyCylinder)
  have hq : q.down.1.2 0 = PBordStrGamma.circle.1.2 0 :=
    (down_map_eqToHom.{w} (oneFoldLevel_eq ⦋1⦌) frSliceCircle.{w}).1
  have hq' : q'.down.1.2 0 = ∅ :=
    (down_map_eqToHom.{w} (oneFoldLevel_eq ⦋1⦌) (ULift.up.{w} emptyCylinder)).1
  have hb : HasEmptyBoundary 1 (extendedFrGamma.{w} 1) (1 : ℕ) M (op ⦋0⦌) q := by
    rw [extendedFrGamma.hasEmptyBoundary_iff]
    intro b c β z hz hc
    obtain rfl : β = 0 := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : b = 0 := Subsingleton.elim _ _
    rw [hq] at hz
    have h1 : z.1.1 ∈ GraphInf.support (EuclideanSpace ℝ (Fin 1))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) (PBordStrGamma.circle.1.2 0) :=
      ⟨z, hz, rfl⟩
    rw [PBordStrGamma.support_circle] at h1
    obtain ⟨y, hy, hyz⟩ := h1
    obtain ⟨h2, h3⟩ := circleSet_height hy
    have h4 : y.2.1 0 = z.1.1.2.1 0 := by rw [← hyz]; rfl
    obtain ⟨c', hc'⟩ := (down_map_eqToHom.{w} (oneFoldLevel_eq ⦋1⦌) frSliceCircle.{w}).2 0 c
    have ha := lt_of_eq_of_lt (hc' _).1.symm hc.1
    have hb := lt_of_lt_of_eq hc.2 (hc' _).2
    fin_cases c'
    · have : z.1.1.2.1 0 < 1 / 4 := hb
      linarith
    · have : 3 / 4 < z.1.1.2.1 0 := ha
      linarith
  have hb' : HasEmptyBoundary 1 (extendedFrGamma.{w} 1) (1 : ℕ) M (op ⦋0⦌) q' := by
    rw [extendedFrGamma.hasEmptyBoundary_iff]
    intro b c β z hz
    obtain rfl : β = 0 := Subsingleton.elim (α := Fin 1) _ _
    rw [hq'] at hz
    exact absurd hz (Set.notMem_empty z)
  have h := extendedFrGamma.nonempty_iff_of_π₀_mk_eq (q := ⟨q, hb⟩) (q' := ⟨q', hb'⟩)
    ((extendedFrGamma.isComponentwiseMono_emptyBoundaryIncl (1 : ℕ) M).injective_mapπ₀ e')
  have hne : (q.down.1.2 0).Nonempty := by
    rw [hq]
    have hy : (![1 / 8], ![1 / 2], ExtSimplex.vertex 0) ∈ circleSet := by
      simp [circleSet]
      norm_num
    have h1 : Total.toInf (![1 / 8], ![1 / 2], ExtSimplex.vertex 0) ∈
        GraphInf.support (EuclideanSpace ℝ (Fin 1))
          (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) (PBordStrGamma.circle.1.2 0) := by
      rw [PBordStrGamma.support_circle]
      exact ⟨_, hy, rfl⟩
    obtain ⟨z, hz, -⟩ := h1
    exact ⟨z, hz⟩
  exact Set.not_nonempty_empty (hq' ▸ h.1 hne)

/-- The image under `k₁` of the one-dimensional framed bordism `p`, a cell over one segment. -/
noncomputable abbrev imageCell {B₁ : SegalGamma ⥤ NUpleSimplicialSpace.{w} 1}
    (k₁ : frGammaLift.{w} 1 ⟶ B₁)
    (p : (((PBordFrGamma 1 1).obj (1 : ℕ)).obj (op fun _ : Fin 1 => ⦋1⦌)) _⦋0⦌) :
    ((B₁.obj (1 : ℕ)).obj (op ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)))) _⦋0⦌ :=
  ((k₁.app (1 : ℕ)).app (op ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)))).app (op ⦋0⦌)
    ((((frGammaLift.{w} 1).obj (1 : ℕ)).map (Quiver.Hom.op (Fin.cases (𝟙 ⦋1⦌) fun i => i.elim0) :
      (op fun _ : Fin 1 => ⦋1⦌) ⟶ _)).app (op ⦋0⦌) (ULift.up p))

/-- The completion keeps morphisms apart: in every category of framed one-bordisms the image of
the framed circle and that of the empty bordism over the same intervals are two morphisms
between the same two empty objects that no path of arrows joins. -/
theorem exists_arrow_π₀_mk_ne
    {B₁ : SegalGamma ⥤ NUpleSimplicialSpace.{w} 1} {k₁ : frGammaLift.{w} 1 ⟶ B₁}
    (h : IsFramedBordismCategory k₁) :
    ∃ u v : ((B₁.obj (1 : ℕ)).homSpace
        (objMap (k₁.app (1 : ℕ)) (frSliceEmpty (circleSourceInterval 0)))
        (objMap (k₁.app (1 : ℕ)) (frSliceEmpty (circleTargetInterval 0)))).Obj,
      arrowVertex u = imageCell k₁ PBordStrGamma.circle ∧
      arrowVertex v = imageCell k₁ emptyCylinder ∧ SSet.π₀.mk u ≠ SSet.π₀.mk v := by
  let X := (frGammaLift.{w} 1).obj (1 : ℕ)
  let φ : (op fun _ : Fin 1 => ⦋1⦌) ⟶ op ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) :=
    Quiver.Hom.op (Fin.cases (𝟙 ⦋1⦌) fun i => i.elim0)
  let ψ : op ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) ⟶ (op fun _ : Fin 1 => ⦋1⦌) :=
    Quiver.Hom.op (Fin.cases (𝟙 ⦋1⦌) fun i => i.elim0)
  have hψ : φ ≫ ψ = 𝟙 _ :=
    Quiver.Hom.unop_inj (funext (Fin.cases (Category.id_comp (𝟙 ⦋1⦌)) fun i => i.elim0))
  -- both ends of a cell are cut out by the vertices of the segment
  have hφ : ∀ j : Fin 2,
      φ ≫ ((consFunctor 0).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ j, 𝟙 (zeroIndex 0)) :
        ((⦋0⦌, zeroIndex 0) : SimplexCategory × (Fin 0 → SimplexCategory)) ⟶
          (⦋1⦌, zeroIndex 0))).op =
      bendVertex j ≫ (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op := fun j =>
    Quiver.Hom.unop_inj (funext (Fin.cases (SimplexCategory.Hom.ext_zero_left _ _ rfl)
      fun i => i.elim0))
  have hid : ∀ (Y : SSet.{0}) (x : Y _⦋0⦌),
      Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x = x := fun Y x => by
    rw [SimplexCategory.const_eq_id]
    simp
  have arrow : ∀ (p : (((PBordFrGamma 1 1).obj (1 : ℕ)).obj (op fun _ : Fin 1 => ⦋1⦌)) _⦋0⦌),
      (((PBordFrGamma 1 1).obj (1 : ℕ)).map (bendVertex 0)).app (op ⦋0⦌) p =
        (frSliceEmpty.{w} (circleSourceInterval 0)).down →
      (((PBordFrGamma 1 1).obj (1 : ℕ)).map (bendVertex 1)).app (op ⦋0⦌) p =
        (frSliceEmpty.{w} (circleTargetInterval 0)).down →
      ∃ a : (X.homSpace (frSliceEmpty (circleSourceInterval 0))
          (frSliceEmpty (circleTargetInterval 0))).Obj,
        arrowVertex a = (X.map φ).app (op ⦋0⦌) (ULift.up p) := by
    intro p h0 h1
    refine ⟨arrowOfVertex _ ?_, arrowVertex_arrowOfVertex _ _⟩
    apply SSet.yonedaEquiv.injective
    refine (SSet.yonedaEquiv_comp _ _).trans ((congrArg _ (Equiv.apply_symm_apply _ _)).trans ?_)
    have key : ∀ j : Fin 2, ((X.map ((consFunctor 0).map
          ((SimplexCategory.const ⦋0⦌ ⦋1⦌ j, 𝟙 (zeroIndex 0)) :
            ((⦋0⦌, zeroIndex 0) : SimplexCategory × (Fin 0 → SimplexCategory)) ⟶
              (⦋1⦌, zeroIndex 0))).op).app (op ⦋0⦌) ((X.map φ).app (op ⦋0⦌) (ULift.up p))) =
        (X.map (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op).app (op ⦋0⦌)
          ((X.map (bendVertex j)).app (op ⦋0⦌) (ULift.up p)) := fun j =>
      congrArg (fun q : X.obj (op fun _ : Fin 1 => ⦋1⦌) ⟶ _ => q.app (op ⦋0⦌) (ULift.up p))
        ((Functor.map_comp _ _ _).symm.trans ((congrArg X.map (hφ j)).trans
          (Functor.map_comp _ _ _)))
    refine Prod.ext ((key 0).trans ?_) ((key 1).trans ?_)
    · refine Eq.trans ?_ (congrArg ULift.up (hid _ _)).symm
      exact congrArg (fun x => (X.map (toZero ((consFunctor 0).obj
        (⦋0⦌, zeroIndex 0))).op).app (op ⦋0⦌) x) (congrArg ULift.up h0)
    · refine Eq.trans ?_ (congrArg ULift.up (hid _ _)).symm
      exact congrArg (fun x => (X.map (toZero ((consFunctor 0).obj
        (⦋0⦌, zeroIndex 0))).op).app (op ⦋0⦌) x) (congrArg ULift.up h1)
  obtain ⟨a, ha⟩ := arrow PBordStrGamma.circle PBordStrGamma.circle_reindex_zero
    PBordStrGamma.circle_reindex_one
  obtain ⟨a', ha'⟩ := arrow emptyCylinder
    ((StableStrTuple.empty_reindex 1 1 _ _).trans rfl)
    ((StableStrTuple.empty_reindex 1 1 _ _).trans rfl)
  have hv' : ∀ b : (X.homSpace (frSliceEmpty (circleSourceInterval 0))
        (frSliceEmpty (circleTargetInterval 0))).Obj,
      arrowVertex (objMap (homSpaceMap (k₁.app (1 : ℕ)) _ _) b) =
        ((k₁.app (1 : ℕ)).app (op ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)))).app (op ⦋0⦌)
          (arrowVertex b) := fun b => by
    refine congrArg (fun ψ => ψ.app (op ⦋0⦌) b)
      (?_ : (homSpaceMap (k₁.app (1 : ℕ)) _ _).app (op (zeroIndex 0)) ≫ arrowProj _ _ =
        arrowProj _ _ ≫ _)
    dsimp only [homSpaceMap, hoPullbackFunctor.map, arrowProj]
    exact hoPullback.map_fst _ _ _ _ _
  refine ⟨objMap (homSpaceMap (k₁.app (1 : ℕ)) _ _) a,
    objMap (homSpaceMap (k₁.app (1 : ℕ)) _ _) a', (hv' a).trans (congrArg _ ha),
    (hv' a').trans (congrArg _ ha'), fun e => ?_⟩
  obtain ⟨P, j, c, rfl, hj, hc⟩ := h
  have hnat : ∀ b : (X.homSpace (frSliceEmpty (circleSourceInterval 0))
        (frSliceEmpty (circleTargetInterval 0))).Obj,
      objMap (homSpaceMap ((j ≫ c).app (1 : ℕ)) _ _) b =
        objMap (homSpaceMap (c.app (1 : ℕ)) _ _) (objMap (homSpaceMap (j.app (1 : ℕ)) _ _) b) :=
    fun b => congrArg (fun f => objMap f b)
      (homSpaceMap_comp (j.app (1 : ℕ)) (c.app (1 : ℕ)) _ _)
  rw [hnat, hnat] at e
  have e1 : SSet.π₀.mk (objMap (homSpaceMap (j.app (1 : ℕ)) _ _) a) =
      SSet.π₀.mk (objMap (homSpaceMap (j.app (1 : ℕ)) _ _) a') :=
    ((hc (1 : ℕ)).2.2.2 _ _).bijective_mapπ₀.1 e
  have hv : ∀ b : (X.homSpace (frSliceEmpty (circleSourceInterval 0))
        (frSliceEmpty (circleTargetInterval 0))).Obj,
      arrowVertex (objMap (homSpaceMap (j.app (1 : ℕ)) _ _) b) =
        ((j.app (1 : ℕ)).app (op ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)))).app (op ⦋0⦌)
          (arrowVertex b) := fun b => by
    refine congrArg (fun ψ => ψ.app (op ⦋0⦌) b)
      (?_ : (homSpaceMap (j.app (1 : ℕ)) _ _).app (op (zeroIndex 0)) ≫ arrowProj _ _ =
        arrowProj _ _ ≫ _)
    dsimp only [homSpaceMap, hoPullbackFunctor.map, arrowProj]
    exact hoPullback.map_fst _ _ _ _ _
  have e2 : SSet.π₀.mk (arrowVertex a) = SSet.π₀.mk (arrowVertex a') := by
    refine (hj (1 : ℕ) _).bijective_mapπ₀.1 ?_
    have e3 := congrArg (SSet.mapπ₀ (arrowProj _ _)) e1
    exact ((congrArg SSet.π₀.mk (hv a)).symm.trans e3).trans (congrArg SSet.π₀.mk (hv a'))
  rw [ha, ha'] at e2
  have e4 := congrArg (SSet.mapπ₀ (X.map ψ)) e2
  have hback : ∀ x, (X.map ψ).app (op ⦋0⦌) ((X.map φ).app (op ⦋0⦌) x) = x := fun x => by
    have hmap := (X.map_comp φ ψ).symm.trans ((congrArg X.map hψ).trans (X.map_id _))
    exact congrArg (fun f => f.app (op ⦋0⦌) x) hmap
  exact π₀_mk_circle_ne_emptyCylinder
    (((congrArg SSet.π₀.mk (hback _)).symm.trans e4).trans (congrArg SSet.π₀.mk (hback _)))

/-! ### Strips in the plane are morphisms -/

section Morphisms

/-- The map from the multi-index of an object to that of an arrow at its end `j`. -/
def arrowEnd (n : ℕ) (j : Fin 2) :
    zeroIndex (n + 1) ⟶ (consFunctor n).obj (⦋1⦌, zeroIndex n) :=
  fun i => Fin.cases (motive := fun i => zeroIndex (n + 1) i ⟶
      (consFunctor n).obj (⦋1⦌, zeroIndex n) i)
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) (fun _ => 𝟙 _) i

/-- A vertex of the level of arrows is an arrow between its two ends. -/
theorem nonempty_arrow_of_vertex {n : ℕ} {X : NUpleSimplicialSpace.{w} (n + 1)}
    (a : (X.obj (op ((consFunctor n).obj (⦋1⦌, zeroIndex n)))) _⦋0⦌) :
    Nonempty (X.homSpace ((X.map (arrowEnd n 0).op).app (op ⦋0⦌) a)
      ((X.map (arrowEnd n 1).op).app (op ⦋0⦌) a)).Obj := by
  refine ⟨arrowOfVertex a ?_⟩
  apply SSet.yonedaEquiv.injective
  refine (SSet.yonedaEquiv_comp _ _).trans ((congrArg _ (Equiv.apply_symm_apply _ _)).trans ?_)
  have key : ∀ j : Fin 2, (consFunctor n).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ j, 𝟙 (zeroIndex n)) :
        ((⦋0⦌, zeroIndex n) : SimplexCategory × (Fin n → SimplexCategory)) ⟶ (⦋1⦌, zeroIndex n)) =
      toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n)) ≫ arrowEnd n j := fun j =>
    funext (Fin.cases (SimplexCategory.Hom.ext_zero_left _ _ rfl)
      fun i => SimplexCategory.Hom.ext_zero_left _ _ rfl)
  have hid : ∀ (Y : SSet.{w}) (x : Y _⦋0⦌),
      Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x = x := fun Y x => by
    rw [SimplexCategory.const_eq_id]
    simp
  refine Prod.ext ?_ ?_
  · exact ((congrArg (fun f => (X.map f.op).app (op ⦋0⦌) a) (key 0)).trans
      (congrArg (fun q : X.obj _ ⟶ _ => q.app (op ⦋0⦌) a)
        (by rw [op_comp, X.map_comp]))).trans (hid _ _).symm
  · exact ((congrArg (fun f => (X.map f.op).app (op ⦋0⦌) a) (key 1)).trans
      (congrArg (fun q : X.obj _ ⟶ _ => q.app (op ⦋0⦌) a)
        (by rw [op_comp, X.map_comp]))).trans (hid _ _).symm

/-- The same under a map: the image of a vertex joins the images of its ends. -/
theorem nonempty_arrow_map {n : ℕ} {X Y : NUpleSimplicialSpace.{w} (n + 1)} (g : X ⟶ Y)
    (a : (X.obj (op ((consFunctor n).obj (⦋1⦌, zeroIndex n)))) _⦋0⦌) :
    Nonempty (Y.homSpace (objMap g ((X.map (arrowEnd n 0).op).app (op ⦋0⦌) a))
      (objMap g ((X.map (arrowEnd n 1).op).app (op ⦋0⦌) a))).Obj :=
  let ⟨u⟩ := nonempty_arrow_of_vertex a
  ⟨objMap (homSpaceMap g _ _) u⟩

variable {B₂ : SegalGamma ⥤ NUpleSimplicialSpace.{w} 2}
  {k₂ : PBordFrGamma 2 2 ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{w, 0} ⟶ B₂}

/-- In the plane, every vertex of the level `(1, 0)` of the framed bordisms gives a morphism of
the category between the objects that are its ends. -/
theorem nonempty_arrow_endVertex
    (a : (((PBordFrGamma 2 2).obj (1 : ℕ)).obj (op ![⦋1⦌, ⦋0⦌])) _⦋0⦌) :
    Nonempty ((B₂.obj (1 : ℕ)).homSpace
      (objMap (k₂.app (1 : ℕ)) (ULift.up
        ((((PBordFrGamma 2 2).obj (1 : ℕ)).map (FoldedStripSanity.endVertex 0)).app (op ⦋0⦌) a)))
      (objMap (k₂.app (1 : ℕ)) (ULift.up
        ((((PBordFrGamma 2 2).obj (1 : ℕ)).map (FoldedStripSanity.endVertex 1)).app (op ⦋0⦌)
          a)))).Obj := by
  let φ : (op ![⦋1⦌, ⦋0⦌] : (Fin 2 → SimplexCategory)ᵒᵖ) ⟶
      op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)) :=
    Quiver.Hom.op (Fin.cases (𝟙 ⦋1⦌) (Fin.cases (𝟙 ⦋0⦌) fun i => i.elim0))
  have h : ∀ j : Fin 2, φ ≫ (arrowEnd 1 j).op = FoldedStripSanity.endVertex j := fun j =>
    Quiver.Hom.unop_inj (funext (Fin.cases (SimplexCategory.Hom.ext_zero_left _ _ rfl)
      (Fin.cases (SimplexCategory.Hom.ext_zero_left _ _ rfl) fun i => i.elim0)))
  have := nonempty_arrow_map (k₂.app (1 : ℕ))
    (ULift.up ((((PBordFrGamma 2 2).obj (1 : ℕ)).map φ).app (op ⦋0⦌) a))
  rw [← h, ← h, Functor.map_comp, Functor.map_comp]
  exact this

/-- The framed plane point has duals as morphisms: every evaluation strip gives a morphism to the
empty manifold from its source, two sheets by `FoldedStripSanity.evaluationStrip_source`, and
every coevaluation strip one from the empty manifold to its target. -/
theorem nonempty_arrow_dualityStrips (α β : ℤ) :
    (∃ s t : NUpleSimplicialSpace.Obj ((PBordFrGamma 2 2).obj (1 : ℕ)),
      t.1.2 0 = ∅ ∧ (s.1.2 0).Nonempty ∧
        Nonempty ((B₂.obj (1 : ℕ)).homSpace (objMap (k₂.app (1 : ℕ)) (ULift.up s))
          (objMap (k₂.app (1 : ℕ)) (ULift.up t))).Obj) ∧
    ∃ s t : NUpleSimplicialSpace.Obj ((PBordFrGamma 2 2).obj (1 : ℕ)),
      s.1.2 0 = ∅ ∧ (t.1.2 0).Nonempty ∧
        Nonempty ((B₂.obj (1 : ℕ)).homSpace (objMap (k₂.app (1 : ℕ)) (ULift.up s))
          (objMap (k₂.app (1 : ℕ)) (ULift.up t))).Obj := by
  refine ⟨⟨_, _, FoldedStripSanity.evaluationStrip_target α, ?_, nonempty_arrow_endVertex _⟩,
    ⟨_, _, FoldedStripSanity.coevaluationStrip_source β, ?_, nonempty_arrow_endVertex _⟩⟩
  · obtain ⟨H₀, H₁, -, hH⟩ := FoldedStripSanity.evaluationStrip_two_sheets α
      (X := 1 / 8) (Y := 1 / 2) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    obtain ⟨z, hz, -, h0, h1⟩ := (hH H₀).1 (Or.inl rfl)
    refine ⟨z, hz, fun i => ?_⟩
    fin_cases i
    · exact ⟨show (0 : ℝ) < FoldedStripSanity.coord z 0 by linarith,
        show FoldedStripSanity.coord z 0 < 1 / 4 by linarith⟩
    · exact ⟨show (0 : ℝ) < FoldedStripSanity.coord z 1 by linarith,
        show FoldedStripSanity.coord z 1 < 1 by linarith⟩
  · obtain ⟨z, hz, hH, hY, -⟩ := FoldedStripSanity.exists_coevaluation β
      (H := 1 / 8) (Y := 1 / 2) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ 0 0
    obtain ⟨⟨h0, -⟩, -⟩ := FoldedStripSanity.coevaluation_data hz
    rw [hH] at h0
    refine ⟨z, hz, fun i => ?_⟩
    fin_cases i
    · exact ⟨show (3 / 4 : ℝ) < FoldedStripSanity.coord z 0 by linarith,
        show FoldedStripSanity.coord z 0 < 1 by linarith⟩
    · exact ⟨show (0 : ℝ) < FoldedStripSanity.coord z 1 by linarith,
        show FoldedStripSanity.coord z 1 < 1 by linarith⟩

end Morphisms

/-! ### What is not a category of framed bordisms -/

/-- The terminal `Γ`-object is no category of framed points: the point is not empty. -/
theorem not_toConstGamma_punit :
    ¬ IsFramedBordismCategory (n := 0) (toConstGamma
      (PBordFrGamma 0 0 ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{0, 0})
      (K := discrete.obj PUnit) PUnit.unit) :=
  fun h => not_isEquivalentObj_empty_point h rfl

/-- Two discrete points under the map to one of them are no category of framed bordisms. -/
theorem not_toConstGamma_bool (n : ℕ) :
    ¬ IsFramedBordismCategory (toConstGamma
      (PBordFrGamma n n ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{w, 0})
      (K := discrete.obj (ULift.{w} Bool)) ⟨false⟩) := fun h => by
  obtain ⟨q, hq⟩ := surjective_quot_map h (1 : ℕ) (Quot.mk _ ⟨true⟩)
  induction q using Quot.ind with | _ x => ?_
  refine Bool.false_ne_true (congrArg ULift.down (congrArg
    (Quot.lift (fun y : (const n (discrete.obj (ULift.{w} Bool) : SSet.{w})).Obj => y)
      fun _ _ e => eq_of_isEquivalentObj_const_discrete e) hq))

/-- For `n ≥ 1` the bordisms themselves are no category of framed bordisms. -/
theorem not_id (n : ℕ) :
    ¬ IsFramedBordismCategory
      (𝟙 (PBordFrGamma (n + 1) (n + 1) ⋙
        (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{w, 0})) := fun h =>
  PBordFrGamma.not_isNFoldSegal_ulift (n + 1) n (isCompleteNFoldSegal_obj h (0 : ℕ)).1

end BordFrGammaSanity

end HigherBord
