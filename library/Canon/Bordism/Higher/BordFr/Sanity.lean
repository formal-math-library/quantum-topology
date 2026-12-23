import Canon.Bordism.Higher.Bord
import Canon.Bordism.Higher.BordFr
import Canon.Bordism.Higher.Framed.Sanity
import Canon.HigherCat.DwyerKan.Sanity
import Canon.HigherCat.DwyerKan.Witnesses.CompletionUnique
import Canon.HigherCat.NFold.Sanity
import Canon.HigherCat.NFold.Witnesses.CompleteObjects
import Canon.Lemmas.Bordism.Higher.FramedCompletionCount
import Canon.Lemmas.Bordism.Higher.FramedVertex
import Canon.Lemmas.HigherCat.ConstDiscreteObj
import Canon.Lemmas.HigherCat.Cylinder
import Canon.Lemmas.HigherCat.KanReplacement
import Canon.Lemmas.HigherCat.PointCompletion
import Canon.Lemmas.HigherCat.WeakEquivalence

/-!
# Tests for the `(∞, n)`-category of framed bordisms

A framed bordism category is a completion of a replacement of the space of `n`-framed bordisms,
given with the composite map from that space. For `n ≥ 1` the existence of one is the theorem of
the sources that the space of framed bordisms, once its levels are Kan complexes, satisfies the
Segal conditions, together with the existence of completions; it is not proved here. The tests
for all `n` say what every framed bordism category is like, and the case `n = 0`, where a
framing is no datum and the bordisms are the finite sets of points of `ℝ^∞`, is worked out.

* The replacement is needed: for `n ≥ 1` the space of framed bordisms has levels that are not
  Kan complexes, so it is not an `n`-fold Segal space and nothing is a completion of it, while a
  replacement by Kan complexes always exists. Where the space of framed bordisms has a
  completion, that completion is a framed bordism category.
* A framed bordism category is a complete `n`-fold Segal space. The empty framed bordism gives
  an object, every object is equivalent to the image of a framed bordism, and, for every `n`,
  the choices do not matter: all framed bordism categories map by levelwise weak homotopy
  equivalences to completions of one replacement, they identify the same framed bordisms, and a
  map between two of them under the space of framed bordisms is a levelwise weak homotopy
  equivalence. A complete replacement is itself a framed bordism category.
* For `n = 0` the structure map is a completion map, a framed bordism category exists, it is any
  Kan complex that receives the space of framed points by a weak homotopy equivalence, and it is
  unique up to weak homotopy equivalence. The empty set and the point are different objects, so
  it is not weakly contractible.
* In dimension zero forgetting framings is an isomorphism of the spaces of bordisms, and the
  framed bordism categories of points are exactly the bordism categories of points of
  `Canon.Bordism.Higher.Bord`, through the forgetful map.
* For `n = 1` the framing is seen: the unit interval with its two framings, one underlying
  bordism, gives in every framed bordism category two objects that are not equivalent, and
  neither is equivalent to the empty one.
* What is not a framed bordism category: for `n = 0` the point and the cylinder on the space of
  framed bordisms; for every `n` a constant space without a vertex, and two discrete
  points under a constant map; for `n ≥ 1` the space of
  framed bordisms itself.
-/

namespace HigherBord

namespace BordFrSanity

open CategoryTheory Opposite Simplicial HigherCat NUpleSimplicialSpace MonoidalCategory
  CartesianMonoidalCategory Bundle

variable {n : ℕ}

/-! ### Why the levels are replaced -/

/-- For `n ≥ 1` the space of `n`-framed bordisms is not an `n`-fold Segal space with Kan
complexes as levels, and no map out of it is a completion map: the level with two intervals in
the first direction is not a Kan complex. -/
theorem not_exists_isCompletion_pBordFr (n : ℕ) :
    ¬ IsNFoldSegal (PBordFr (n + 1) (n + 1)) ∧
      ¬ ∃ (C : NUpleSimplicialSpace.{0} (n + 1)) (i : PBordFr (n + 1) (n + 1) ⟶ C),
        IsCompletion i :=
  ⟨PBordFr.not_isNFoldSegal (n + 1) n, fun ⟨_, _, h⟩ => PBordFr.not_isNFoldSegal (n + 1) n h.1⟩

/-- A replacement of the space of framed bordisms exists for every `n`: a space whose levels are
Kan complexes, under the space of framed bordisms by a map that is a weak homotopy equivalence
at every level. -/
theorem exists_isWeakEquivalence_kanComplex (n : ℕ) :
    ∃ (P : NUpleSimplicialSpace.{0} n) (j : PBordFr n n ⟶ P),
      (∀ K, IsWeakEquivalence (j.app K)) ∧ ∀ K, SSet.KanComplex (P.obj K) :=
  exists_isWeakEquivalence_app_kanComplex (PBordFr n n)

/-- There is a framed bordism category exactly when some replacement of the space of framed
bordisms has a completion. -/
theorem nonempty_iff :
    Nonempty (BordFr n) ↔
      ∃ (P C : NUpleSimplicialSpace.{0} n) (j : PBordFr n n ⟶ P) (c : P ⟶ C),
        (∀ K, IsWeakEquivalence (j.app K)) ∧ IsCompletion c :=
  ⟨fun ⟨B⟩ => let ⟨P, j, c, _, hj, hc⟩ := B.isCompletion
    ⟨P, B.obj, j, c, hj, hc⟩,
    fun ⟨P, C, j, c, hj, hc⟩ => ⟨⟨C, j ≫ c, P, j, c, rfl, hj, hc⟩⟩⟩

/-- If the space of framed bordisms itself has a completion, that completion with its map is a
framed bordism category: the identity map is a replacement. -/
theorem exists_eq_of_isCompletion {C : NUpleSimplicialSpace.{0} n} (i : PBordFr n n ⟶ C)
    (h : IsCompletion i) :
    ∃ B : BordFr n,
      (⟨B.obj, B.incl⟩ : Σ C : NUpleSimplicialSpace.{0} n, PBordFr n n ⟶ C) = ⟨C, i⟩ :=
  ⟨⟨C, i, PBordFr n n, 𝟙 _, i, Category.id_comp i, fun _ => isWeakEquivalence_id _, h⟩, rfl⟩

/-! ### An `(∞, n)`-category with the framed bordisms as its objects -/

/-- A framed bordism category is a complete `n`-fold Segal space, that is, an
`(∞, n)`-category. -/
theorem isCompleteNFoldSegal_obj (B : BordFr n) : IsCompleteNFoldSegal B.obj := by
  obtain ⟨P, j, c, -, -, hc⟩ := B.isCompletion
  exact hc.2.1

/-- A framed bordism category has an object: the image of the empty framed bordism. -/
theorem nonempty_obj (B : BordFr n) : Nonempty B.obj.Obj :=
  ⟨objMap B.incl (PBordFr.emptyVertex n n _)⟩

/-- Up to equivalence the objects of a framed bordism category are the framed bordisms: every
class of objects is the class of the image of a framed bordism. The completion map reaches
every class, and the replacement map reaches every path component of the space of objects. -/
theorem surjective_quot_map (B : BordFr n) :
    Function.Surjective (Quot.map (objMap B.incl) fun _ _ h => IsEquivalentObj.map B.incl h) := by
  obtain ⟨C, i, P, j, c, rfl, hj, hc⟩ := B
  intro q
  obtain ⟨p, rfl⟩ := hc.2.2.surjective_quot_map q
  induction p using Quot.ind with | _ x' => ?_
  obtain ⟨a, ha⟩ := (hj (op (zeroIndex n))).bijective_mapπ₀.2 (SSet.π₀.mk x')
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective a
  refine ⟨Quot.mk _ x, ?_⟩
  have h1 : Quot.mk (IsEquivalentObj P) (objMap j x) = Quot.mk _ x' :=
    congrArg (SSet.π₀.lift (fun v => Quot.mk (IsEquivalentObj P) v)
      fun _ _ e => Quot.sound (isEquivalentObj_of_edge _ e)) ha
  exact congrArg (Quot.map (objMap c) fun _ _ h => IsEquivalentObj.map c h) h1

/-- For `n ≥ 1` every object of a framed bordism category is equivalent to the image of a framed
bordism. -/
theorem exists_isEquivalentObj (B : BordFr (n + 1)) (y : B.obj.Obj) :
    ∃ x : NUpleSimplicialSpace.Obj (PBordFr (n + 1) (n + 1)),
      IsEquivalentObj B.obj (objMap B.incl x) y := by
  have hB := isCompleteNFoldSegal_obj B
  obtain ⟨q, hq⟩ := surjective_quot_map B (Quot.mk _ y)
  induction q using Quot.ind with | _ x => ?_
  refine ⟨x, (isEquivalentObj_iff_of_isCompleteNFoldSegal hB _ _).2 ?_⟩
  exact congrArg (Quot.lift SSet.π₀.mk
    fun _ _ h => (isEquivalentObj_iff_of_isCompleteNFoldSegal hB _ _).1 h) hq

/-! ### Independence of the choices, for every `n` -/

/-- All framed bordism categories are completions of one space: there is a replacement `Q` of
the space of framed bordisms such that every framed bordism category maps by a weak homotopy
equivalence at every level to a completion of `Q`, compatibly with the maps from the space of
framed bordisms. -/
theorem exists_replacement_isCompletion (n : ℕ) :
    ∃ (Q : NUpleSimplicialSpace.{0} n) (j : PBordFr n n ⟶ Q),
      (∀ K, IsWeakEquivalence (j.app K)) ∧
        ∀ B : BordFr n, ∃ (C : NUpleSimplicialSpace.{0} n) (a : B.obj ⟶ C) (g : Q ⟶ C),
          B.incl ≫ a = j ≫ g ∧ (∀ K, IsWeakEquivalence (a.app K)) ∧ IsCompletion g := by
  obtain ⟨W, N, hW, hN⟩ := exists_kanReplacement_functor.{0} n
  refine ⟨W.obj (PBordFr n n), N.app _, hN _,
    fun B => ⟨W.obj B.obj, N.app _, W.map B.incl, N.naturality B.incl, hN _, ?_⟩⟩
  obtain ⟨P, j, c, hjc, hj, hc⟩ := B.isCompletion
  exact hjc ▸ hc.map_kanReplacement hj hW hN

/-- The choice of a framed bordism category does not matter: any two map by weak homotopy
equivalences at every level to two completions of the same replacement of the space of framed
bordisms, compatibly with the maps from that space. -/
theorem exists_zigzag_isCompletion (B B' : BordFr n) :
    ∃ (Q C C' : NUpleSimplicialSpace.{0} n) (j : PBordFr n n ⟶ Q) (g : Q ⟶ C) (g' : Q ⟶ C')
      (a : B.obj ⟶ C) (a' : B'.obj ⟶ C'),
      B.incl ≫ a = j ≫ g ∧ B'.incl ≫ a' = j ≫ g' ∧ (∀ K, IsWeakEquivalence (a.app K)) ∧
        (∀ K, IsWeakEquivalence (a'.app K)) ∧ IsCompletion g ∧ IsCompletion g' := by
  obtain ⟨Q, j, -, h⟩ := exists_replacement_isCompletion n
  obtain ⟨C, a, g, e, ha, hg⟩ := h B
  obtain ⟨C', a', g', e', ha', hg'⟩ := h B'
  exact ⟨Q, C, C', j, g, g', a, a', e, e', ha, ha', hg, hg'⟩

/-- The objects up to equivalence do not depend on the choices: two framed bordisms have
equivalent images in one framed bordism category exactly when they have in another. -/
theorem isEquivalentObj_incl_iff (B B' : BordFr n)
    (x x' : NUpleSimplicialSpace.Obj (PBordFr n n)) :
    IsEquivalentObj B.obj (objMap B.incl x) (objMap B.incl x') ↔
      IsEquivalentObj B'.obj (objMap B'.incl x) (objMap B'.incl x') := by
  obtain ⟨C, i, P, j, c, rfl, hj, hc⟩ := B
  obtain ⟨C', i', P', j', c', rfl, hj', hc'⟩ := B'
  exact hc.isEquivalentObj_comp_iff hc' hj hj' x x'

/-- The part of the universal property that makes the completion unique: a map of framed bordism
categories under the space of framed bordisms can only be a weak homotopy equivalence at every
level. -/
theorem isWeakEquivalence_app_of_incl_comp_eq (B B' : BordFr n) {h : B.obj ⟶ B'.obj}
    (w : B.incl ≫ h = B'.incl) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (h.app K) := by
  obtain ⟨C, i, P, j, c, rfl, hj, hc⟩ := B
  obtain ⟨C', i', P', j', c', rfl, hj', hc'⟩ := B'
  exact hc.isWeakEquivalence_app_of_comp_eq hc' hj hj' w K

/-- When a replacement of the space of framed bordisms is already complete, it is a framed
bordism category, and every framed bordism category receives the space of framed bordisms by a
weak homotopy equivalence at every level. -/
theorem exists_eq_and_isWeakEquivalence_incl_of_isCompleteNFoldSegal
    {P : NUpleSimplicialSpace.{0} n} (j : PBordFr n n ⟶ P)
    (hj : ∀ K, IsWeakEquivalence (j.app K)) (hP : IsCompleteNFoldSegal P) :
    (∃ B : BordFr n,
      (⟨B.obj, B.incl⟩ : Σ C : NUpleSimplicialSpace.{0} n, PBordFr n n ⟶ C) = ⟨P, j⟩) ∧
      ∀ (B : BordFr n) (K : (Fin n → SimplexCategory)ᵒᵖ), IsWeakEquivalence (B.incl.app K) := by
  refine ⟨⟨⟨P, j, P, j, 𝟙 P, Category.comp_id j, hj, (isCompletion_id_iff _).2 hP⟩, rfl⟩,
    fun B K => ?_⟩
  obtain ⟨C, i, Q, q, c, rfl, hq, hc⟩ := B
  exact hc.isWeakEquivalence_comp_app_of_isCompleteNFoldSegal hq hj hP K

/-! ### Framings: the case `n = 1` -/

/-- The two framed points have one underlying bordism and are inequivalent objects of every
category of framed one-bordisms, and neither is equivalent to the empty object. -/
theorem framed_points_one (B : BordFr 1) :
    (((PBordFr.forget 1 1).app (op (zeroIndex 1))).app (op ⦋0⦌) (PBordFr.signedVertex 1) =
        ((PBordFr.forget 1 1).app (op (zeroIndex 1))).app (op ⦋0⦌) (PBordFr.signedVertex (-1))) ∧
      ¬ IsEquivalentObj B.obj (objMap B.incl (PBordFr.signedVertex 1))
        (objMap B.incl (PBordFr.signedVertex (-1))) ∧
      ∀ ε : ℤˣ, ¬ IsEquivalentObj B.obj (objMap B.incl (PBordFr.emptyVertex 1 1 _))
        (objMap B.incl (PBordFr.signedVertex ε)) :=
  ⟨PBordFr.forget_signedVertex 1 (-1), BordFr.not_isEquivalentObj_signedVertex B,
    BordFr.not_isEquivalentObj_emptyVertex_signedVertex B⟩

/-- For `n = 1` the point is not a framed bordism category: its two framed points would be one
object. -/
theorem not_exists_obj_eq_const_point_one :
    IsCompleteNFoldSegal (NUpleSimplicialSpace.const 1 (Δ[0] : SSet.{0})) ∧
      ¬ ∃ B : BordFr 1, B.obj = NUpleSimplicialSpace.const 1 (Δ[0] : SSet.{0}) := by
  refine ⟨isCompleteNFoldSegal_const_point 1, ?_⟩
  rintro ⟨B, hB⟩
  refine BordFr.not_isEquivalentObj_signedVertex B ?_
  obtain ⟨C, i, h⟩ := B
  obtain rfl : C = NUpleSimplicialSpace.const 1 (Δ[0] : SSet.{0}) := hB
  rw [(subsingleton_vertices_of_isTerminal SSet.stdSimplex.isTerminalObj₀).elim
    (objMap i (PBordFr.signedVertex 1)) (objMap i (PBordFr.signedVertex (-1)))]
  exact IsEquivalentObj.refl _ _

/-! ### Framed points: the case `n = 0` -/

/-- For `n = 0` the structure map of a framed bordism category is itself a completion map: a
weak homotopy equivalence followed by a completion map of single spaces is a completion map. -/
theorem isCompletion_incl_zero (B : BordFr 0) : IsCompletion B.incl := by
  obtain ⟨C, i, P, j, c, rfl, hj, hc⟩ := B
  obtain ⟨hK, hw⟩ := (isCompletion_zero_iff _).1 hc
  exact (isCompletion_zero_iff _).2 ⟨hK, (hj _).comp hw⟩

/-- A framed bordism category of points exists: a replacement of the space of framed points by
a Kan complex is complete, hence its own completion. -/
theorem nonempty_zero : Nonempty (BordFr 0) := by
  obtain ⟨P, j, hj, hP⟩ := exists_isWeakEquivalence_kanComplex 0
  exact ⟨⟨P, j ≫ 𝟙 P, P, j, 𝟙 P, rfl, hj,
    (isCompletion_zero_iff _).2 ⟨hP _, isWeakEquivalence_id _⟩⟩⟩

/-- A framed bordism category of points is a Kan complex, and its structure map is a weak
homotopy equivalence from the space of framed points. -/
theorem isWeakEquivalence_incl_zero (B : BordFr 0) :
    SSet.KanComplex (B.obj.obj (op (zeroIndex 0))) ∧
      IsWeakEquivalence (B.incl.app (op (zeroIndex 0))) :=
  (isCompletion_zero_iff _).1 (isCompletion_incl_zero B)

/-- Conversely, a weak homotopy equivalence from the space of framed points to a Kan complex is
the structure map of a framed bordism category of points. -/
theorem exists_incl_eq_of_isWeakEquivalence {C : NUpleSimplicialSpace.{0} 0}
    (hC : SSet.KanComplex (C.obj (op (zeroIndex 0)))) (i : PBordFr 0 0 ⟶ C)
    (hi : IsWeakEquivalence (i.app (op (zeroIndex 0)))) :
    ∃ B : BordFr 0,
      (⟨B.obj, B.incl⟩ : Σ C : NUpleSimplicialSpace.{0} 0, PBordFr 0 0 ⟶ C) = ⟨C, i⟩ :=
  exists_eq_of_isCompletion i ((isCompletion_zero_iff i).2 ⟨hC, hi⟩)

/-- The space of framed points is a framed bordism category through its identity map exactly
when it is complete. -/
theorem exists_eq_id_iff_zero :
    (∃ B : BordFr 0, (⟨B.obj, B.incl⟩ : Σ C : NUpleSimplicialSpace.{0} 0, PBordFr 0 0 ⟶ C) =
        ⟨PBordFr 0 0, 𝟙 _⟩) ↔ IsCompleteNFoldSegal (PBordFr 0 0) := by
  constructor
  · rintro ⟨⟨C, i, h⟩, e⟩
    simp only [Sigma.mk.injEq] at e
    obtain ⟨rfl, e⟩ := e
    obtain rfl := eq_of_heq e
    exact (isCompletion_id_iff _).1 (isCompletion_incl_zero ⟨_, _, h⟩)
  · exact fun h => exists_eq_of_isCompletion _ ((isCompletion_id_iff _).2 h)

/-- Two framed bordism categories of points are weakly homotopy equivalent, by a map that
carries one structure map to the other up to homotopy. -/
theorem exists_isWeakEquivalence_zero (B B' : BordFr 0) :
    ∃ g : B.obj.obj (op (zeroIndex 0)) ⟶ B'.obj.obj (op (zeroIndex 0)),
      HomotopyClass.mk (B.incl.app (op (zeroIndex 0)) ≫ g) =
        HomotopyClass.mk (B'.incl.app (op (zeroIndex 0))) ∧ IsWeakEquivalence g :=
  IsCompletion.exists_isWeakEquivalence_of_zero (isCompletion_incl_zero B)
    (isCompletion_incl_zero B')

/-- The path components of a framed bordism category of points are those of the space of framed
points. -/
theorem bijective_mapπ₀_incl_zero (B : BordFr 0) :
    Function.Bijective (SSet.mapπ₀ (B.incl.app (op (zeroIndex 0)))) :=
  (isWeakEquivalence_incl_zero B).2.bijective_mapπ₀

/-- In a framed bordism category of points the empty set and the point are different objects:
they lie in different path components, because a family of finite sets of points with an empty
member is empty. -/
theorem mk_incl_emptyVertex_ne_mk_incl_boxVertex (B : BordFr 0)
    (I : ∀ i : Fin 0, IntSimplex ((op (zeroIndex 0)).unop i).len 0) :
    SSet.π₀.mk (objMap B.incl (PBordFr.emptyVertex 0 0 (op (zeroIndex 0)))) ≠
      SSet.π₀.mk (objMap B.incl (PBordFr.boxVertex (K := op (zeroIndex 0)) I)) := fun h =>
  PBordFr.mk_emptyVertex_ne_mk_boxVertex_zero (K := op (zeroIndex 0)) I
    ((bijective_mapπ₀_incl_zero B).1 h)

/-- A framed bordism category of points is not weakly contractible. -/
theorem not_isWeakEquivalence_toUnit_obj_zero (B : BordFr 0) :
    ¬ IsWeakEquivalence (toUnit (B.obj.obj (op (zeroIndex 0)))) := by
  intro h
  have hsub : Subsingleton (SSet.π₀ (𝟙_ SSet.{0})) := by
    refine ⟨fun a b => ?_⟩
    obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective a
    obtain ⟨b, rfl⟩ := SSet.π₀.mk_surjective b
    rw [(subsingleton_vertices_of_isTerminal isTerminalTensorUnit).elim a b]
  exact mk_incl_emptyVertex_ne_mk_incl_boxVertex B (fun i => i.elim0)
    (h.bijective_mapπ₀.1 (hsub.elim _ _))

/-! ### Dimension zero: a framing is no datum -/

section Zero

variable {d l : ℕ} {k : Fin d → ℕ}

/-- The graph of a framed bordism of dimension zero is read off from its bordism: over each
point the only tangent vector is zero, and it goes to the only vector of `ℝ^0`. -/
theorem graph_eq_image_total_zero (p : ((PBordFr 0 d).obj (op fun i => ⦋k i⦌)).obj (op ⦋l⦌)) :
    p.1.2 = (fun y => ((y, 0), ⟨PUnit.unit, 0⟩)) ''
      PBord.total (((PBordFr.forget 0 d).app _).app _ p) := by
  obtain ⟨r, σ, φ, hφ, rfl⟩ := FramedSanity.exists_eq_ofFraming p
  rw [(FramedSanity.forget_ofFraming σ φ hφ).2]
  ext z
  rw [FramedSanity.mem_ofFraming_graph]
  constructor
  · rintro ⟨x, hx, v, hv, rfl⟩
    have hsub : Subsingleton (verticalSpace σ.M x) :=
      Module.finrank_zero_iff.1 (σ.finrank_verticalSpace hx)
    have hv0 : v = 0 := congrArg Subtype.val (Subsingleton.elim (⟨v, hv⟩ : verticalSpace σ.M x) 0)
    subst hv0
    refine ⟨x.toInf, ⟨x, hx, rfl⟩, Prod.ext (Prod.ext rfl (Prod.ext ?_ rfl)) ?_⟩
    · funext i
      simp [extendZero]
    · exact congrArg (TotalSpace.mk PUnit.unit) (Subsingleton.elim _ _)
  · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨x, hx, 0, Submodule.zero_mem _, Prod.ext (Prod.ext rfl (Prod.ext ?_ rfl)) ?_⟩
    · funext i
      simp [extendZero]
    · exact congrArg (TotalSpace.mk PUnit.unit) (Subsingleton.elim _ _)

/-- In dimension zero a framing is no datum: forgetting framings is a bijection from the
simplices of every level of the space of framed bordisms to those of the space of bordisms. -/
theorem bijective_forget_zero (K : (Fin d → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ) :
    Function.Bijective fun p : ((PBordFr 0 d).obj K).obj L =>
      ((PBordFr.forget 0 d).app K).app L p := by
  constructor
  · intro p q h
    have hI : p.1.1 = q.1.1 := congrArg (fun y => y.1.1) h
    have hT := congrArg PBord.total h
    refine Subtype.ext (Prod.ext hI ?_)
    rw [graph_eq_image_total_zero (k := fun i => (K.unop i).len) (l := L.unop.len) p,
      graph_eq_image_total_zero (k := fun i => (K.unop i).len) (l := L.unop.len) q]
    exact congrArg _ hT
  · intro y
    obtain ⟨r, σ, hI, hM⟩ := y.2
    obtain ⟨p, hp1, hp2⟩ := FramedSanity.exists_forget_eq_of_zero σ
    exact ⟨p, Subtype.ext (Prod.ext (hp1.trans hI) (hp2.trans hM))⟩

/-- In dimension zero the forgetful map from the space of framed bordisms to the space of
bordisms is an isomorphism. -/
theorem isIso_forget_zero (d : ℕ) : IsIso (PBordFr.forget 0 d) := by
  have h : ∀ K, IsIso ((PBordFr.forget 0 d).app K) := fun K => by
    have : ∀ L, IsIso (((PBordFr.forget 0 d).app K).app L) := fun L =>
      (isIso_iff_bijective _).2 (bijective_forget_zero K L)
    exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

/-- A bordism category of points is a framed bordism category of points, through the forgetful
map from the space of framed points. -/
theorem exists_eq_forget_comp_incl (B : Bord 0) :
    ∃ B' : BordFr 0, (⟨B'.obj, B'.incl⟩ : Σ C : NUpleSimplicialSpace.{0} 0, PBordFr 0 0 ⟶ C) =
      ⟨B.obj, PBordFr.forget 0 0 ≫ B.incl⟩ := by
  have := isIso_forget_zero 0
  obtain ⟨C, i, P, j, c, rfl, hj, hc⟩ := B
  exact ⟨⟨C, PBordFr.forget 0 0 ≫ j ≫ c, P, PBordFr.forget 0 0 ≫ j, c, Category.assoc _ _ _,
    fun K => (isWeakEquivalence_of_isIso ((PBordFr.forget 0 0).app K)).comp (hj K), hc⟩, rfl⟩

/-- Every framed bordism category of points arises so from a bordism category of points. -/
theorem exists_forget_comp_incl_eq (B' : BordFr 0) :
    ∃ B : Bord 0, (⟨B.obj, PBordFr.forget 0 0 ≫ B.incl⟩ :
        Σ C : NUpleSimplicialSpace.{0} 0, PBordFr 0 0 ⟶ C) = ⟨B'.obj, B'.incl⟩ := by
  have := isIso_forget_zero 0
  obtain ⟨C, i, P, j, c, rfl, hj, hc⟩ := B'
  refine ⟨⟨C, inv (PBordFr.forget 0 0) ≫ j ≫ c, P, inv (PBordFr.forget 0 0) ≫ j, c,
    Category.assoc _ _ _, fun K => ?_, hc⟩, ?_⟩
  · have : IsIso ((inv (PBordFr.forget 0 0)).app K) := inferInstance
    exact (isWeakEquivalence_of_isIso ((inv (PBordFr.forget 0 0)).app K)).comp (hj K)
  · simp

end Zero

/-! ### What is not a framed bordism category -/

/-- The point is complete and receives the space of framed points, yet under no map is it a
framed bordism category of points: the empty set and the point would be the same object. -/
theorem not_exists_obj_eq_const_point :
    IsCompleteNFoldSegal (NUpleSimplicialSpace.const 0 (Δ[0] : SSet.{0})) ∧
      Nonempty (PBordFr 0 0 ⟶ NUpleSimplicialSpace.const 0 (Δ[0] : SSet.{0})) ∧
      ¬ ∃ B : BordFr 0, B.obj = NUpleSimplicialSpace.const 0 (Δ[0] : SSet.{0}) := by
  refine ⟨isCompleteNFoldSegal_const_point 0,
    ⟨{ app := fun _ => SSet.stdSimplex.isTerminalObj₀.from _
       naturality := fun _ _ _ => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _ }⟩, ?_⟩
  rintro ⟨B, hB⟩
  refine mk_incl_emptyVertex_ne_mk_incl_boxVertex B (fun j => j.elim0) ?_
  obtain ⟨C, i, h⟩ := B
  obtain rfl : C = NUpleSimplicialSpace.const 0 (Δ[0] : SSet.{0}) := hB
  rw [(subsingleton_vertices_of_isTerminal SSet.stdSimplex.isTerminalObj₀).elim
    (objMap i (PBordFr.emptyVertex 0 0 _)) (objMap i (PBordFr.boxVertex fun j => j.elim0))]

/-- The cylinder on the space of framed points receives it by a Dwyer–Kan equivalence, the
inclusion of an end, yet under no map is it a framed bordism category of points: it is not
complete. -/
theorem not_exists_obj_eq_cylinder :
    IsDwyerKanEquivalence ((cylinderIncl 0).app (PBordFr 0 0)) ∧
      ¬ ∃ B : BordFr 0, B.obj = (cylinder 0).obj (PBordFr 0 0) := by
  refine ⟨isDwyerKanEquivalence_cylinderIncl_zero _, ?_⟩
  rintro ⟨B, hB⟩
  have h := isCompleteNFoldSegal_obj B
  rw [hB] at h
  exact not_isCompleteNFoldSegal_cylinder_zero _ (PBordFr.emptyVertex 0 0 _) h

/-- For no `n` is a constant space at a simplicial set without a vertex a framed bordism
category: the empty framed bordism would have no image. -/
theorem not_exists_obj_eq_const_of_isEmpty (n : ℕ) (K : SSet.{0}) [IsEmpty (K _⦋0⦌)] :
    ¬ ∃ B : BordFr n, B.obj = NUpleSimplicialSpace.const n K := by
  rintro ⟨B, hB⟩
  obtain ⟨x⟩ := nonempty_obj B
  rw [hB] at x
  exact IsEmpty.false (α := K _⦋0⦌) x

/-- For every `n`, two discrete points are complete and receive the space of framed bordisms,
yet the map sending everything to one of them does not make them a framed bordism category: the
other point is equivalent to no image of a framed bordism. -/
theorem not_exists_eq_const_bool (n : ℕ) :
    IsCompleteNFoldSegal (NUpleSimplicialSpace.const n (discrete.obj Bool : SSet.{0})) ∧
      ∃ i : PBordFr n n ⟶ NUpleSimplicialSpace.const n (discrete.obj Bool),
        ¬ ∃ B : BordFr n,
          (⟨B.obj, B.incl⟩ : Σ C : NUpleSimplicialSpace.{0} n, PBordFr n n ⟶ C) = ⟨_, i⟩ := by
  refine ⟨isCompleteNFoldSegal_const_discrete n Bool,
    { app := fun _ => SSet.const (false : (discrete.obj Bool : SSet.{0}) _⦋0⦌)
      naturality := fun _ _ _ => by simp }, ?_⟩
  rintro ⟨B, hB⟩
  have h := surjective_quot_map B
  obtain ⟨C, i, hi⟩ := B
  simp only [Sigma.mk.injEq] at hB
  obtain ⟨rfl, hB⟩ := hB
  obtain rfl := eq_of_heq hB
  obtain ⟨q, hq⟩ := h (Quot.mk _ true)
  induction q using Quot.ind with | _ x => ?_
  refine Bool.false_ne_true (Eq.trans ?_ (congrArg
    (Quot.lift (fun y : (const n (discrete.obj Bool : SSet.{0})).Obj => y)
      fun _ _ e => eq_of_isEquivalentObj_const_discrete e) hq))
  rfl

/-- For `n ≥ 1` the space of framed bordisms is not a framed bordism category under any map
from itself: its levels are not Kan complexes, so it is not complete. -/
theorem not_exists_obj_eq_pBordFr (n : ℕ) :
    ¬ ∃ B : BordFr (n + 1), B.obj = PBordFr (n + 1) (n + 1) := by
  rintro ⟨B, hB⟩
  have h := (isCompleteNFoldSegal_obj B).1
  rw [hB] at h
  exact PBordFr.not_isNFoldSegal (n + 1) n h

end BordFrSanity

end HigherBord
