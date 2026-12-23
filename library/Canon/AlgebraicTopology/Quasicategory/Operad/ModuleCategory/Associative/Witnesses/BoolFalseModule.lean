import Canon.HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.Associative
import Canon.Lemmas.AlgebraicTopology.AssocNullSection

/-!
# A module in the monoidal category of truth values that is not the regular one

In the monoidal category of truth values under conjunction the only algebra is `⊤`.  The functor
`SSet.BoolFalseModule.premodule` has, at a semi-inert arrow out of `⟨1⟩`, the value `⊥` at the image
of the point and `⊤` elsewhere: it is the value `⊤` of the algebra on null arrows, and differs from
it at the identity arrow.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace SSet.BoolFalseModule

open HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.Associative.BoolAss
open HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.Associative.BoolModel
open Model SSet.AssocSemiInert

/-- The semi-inert arrows out of `⟨1⟩` in the associative operad. -/
abbrev K : SSet.{0} := operadSemiInertArrowsToOne assProj (assVertex.{0} 1)

/-- A simplex of arrows as a map on the product with `Δ¹`. -/
def square {k : SimplexCategoryᵒᵖ} (s : K.obj k) {m : SimplexCategoryᵒᵖ}
    (a : (Δ[1] : SSet.{0}).obj m) (f : m.unop ⟶ k.unop) : assNerve.{0}.obj m :=
  ((ihom.ev Δ[1]).app assNerve.{0}).app m
    (a, ((ihom Δ[1]).obj assNerve.{0}).map f.op
      ((semiInertArrowCategory assProj.{0}).ι.app k ((pullback.fst _ _ : K ⟶ _).app k s)))

/-- A face of a square is the square at the face. -/
theorem map_square {k m m' : SimplexCategoryᵒᵖ} (s : K.obj k)
    (a : (Δ[1] : SSet.{0}).obj m) (f : m.unop ⟶ k.unop) (g : m ⟶ m') :
    assNerve.{0}.map g (square s a f) = square s ((Δ[1] : SSet.{0}).map g a) (g.unop ≫ f) := by
  refine (NatTrans.naturality_apply ((ihom.ev Δ[1]).app assNerve.{0}) g _).symm.trans
    (congrArg _ (Prod.ext rfl ?_))
  change ((ihom Δ[1]).obj assNerve.{0}).map g (((ihom Δ[1]).obj assNerve.{0}).map f.op _) = _
  rw [← Functor.map_comp_apply]
  rfl

/-- The square of a face of the arrows. -/
theorem square_map {k k' m : SimplexCategoryᵒᵖ} (s : K.obj k) (h : k ⟶ k')
    (a : (Δ[1] : SSet.{0}).obj m) (f : m.unop ⟶ k'.unop) :
    square (K.map h s) a f = square s a (f ≫ h.unop) := by
  rw [square, square, NatTrans.naturality_apply, NatTrans.naturality_apply,
    ← Functor.map_comp_apply]
  rfl

/-- The number of letters of an object of `Assoc^⊗`. -/
abbrev size (n : Assoc) : ℕ := n

/-- The underlying map on numbers of an arrow of the nerve: `none` is the base point. -/
def act {k : ℕ} (G : ComposableArrows Assoc k) {i j : Fin (k + 1)} (h : i ≤ j) (a : Option ℕ) :
    Option ℕ :=
  a.bind fun l => if hl : l < size (G.obj i) then
    ((G.map (homOfLE h)).toFinPointed.hom.toFun (some ⟨l, hl⟩)).map Fin.val else none

/-- The maps on numbers compose. -/
theorem act_trans {k : ℕ} (G : ComposableArrows Assoc k) {i j l : Fin (k + 1)} (h : i ≤ j)
    (h' : j ≤ l) (a : Option ℕ) : act G (h.trans h') a = act G h' (act G h a) := by
  rcases a with _ | x
  · rfl
  by_cases hx : x < size (G.obj i)
  · have e : G.map (homOfLE (h.trans h')) = G.map (homOfLE h) ≫ G.map (homOfLE h') := by
      rw [← G.map_comp]
      rfl
    simp only [act, Option.bind_some, dif_pos hx]
    rw [e]
    change ((G.map (homOfLE h')).toFinPointed.hom.toFun
      ((G.map (homOfLE h)).toFinPointed.hom.toFun (some ⟨x, hx⟩))).map Fin.val = _
    rcases (G.map (homOfLE h)).toFinPointed.hom.toFun (some ⟨x, hx⟩) with _ | y
    · rw [(G.map (homOfLE h')).toFinPointed.hom.map_point]
      rfl
    · simp [y.isLt]
  · simp [act, dif_neg hx]

/-- The edge of `Δ¹` from one vertex to another. -/
abbrev side (i j : Fin 2) (h : i ≤ j) : (Δ[1] : SSet.{0}) _⦋1⦌ :=
  stdSimplex.objMk ⟨![i, j], Fin.monotone_iff_le_succ.2 fun x => by fin_cases x; exact h⟩

/-- The arrow at the vertex `i` of a simplex. -/
def arrowAt {k : SimplexCategoryᵒᵖ} (s : K.obj k) (i : Fin (k.unop.len + 1)) :
    assNerve.{0} _⦋1⦌ :=
  square s (m := op ⦋1⦌) (side 0 1 (by decide)) (SimplexCategory.const ⦋1⦌ k.unop i)

/-- The image of the point under the arrow at the vertex `i`. -/
def image {k : SimplexCategoryᵒᵖ} (s : K.obj k) (i : Fin (k.unop.len + 1)) : Option ℕ :=
  act (arrowAt s i).down (Fin.zero_le (1 : Fin 2)) (some 0)

/-- Images of the point are natural in the simplex. -/
theorem image_map {k k' : SimplexCategoryᵒᵖ} (s : K.obj k) (h : k ⟶ k')
    (i : Fin (k'.unop.len + 1)) : image (K.map h s) i = image s (h.unop.toOrderHom i) := by
  rw [image, image, arrowAt, arrowAt, square_map]
  rfl

/-- The targets of a simplex of arrows. -/
def targetOf {k : SimplexCategoryᵒᵖ} (s : K.obj k) : assNerve.{0}.obj k :=
  (operadSemiInertArrowsToOne.target assProj (assVertex.{0} 1)).app k s

/-- The targets are the end `1` of the square. -/
theorem targetOf_eq {k : SimplexCategoryᵒᵖ} (s : K.obj k) :
    targetOf s = square s ((const (stdSimplex.obj₀Equiv.symm 1) : K ⟶ Δ[1]).app k s) (𝟙 _) := by
  rw [square, op_id]
  erw [Functor.map_id_apply]
  rfl

/-- The sources of a simplex of arrows are all `⟨1⟩`. -/
theorem square_zero {k : SimplexCategoryᵒᵖ} (s : K.obj k) :
    square s ((const (stdSimplex.obj₀Equiv.symm 0) : K ⟶ Δ[1]).app k s) (𝟙 _) =
      (const (assVertex 1) : K ⟶ assNerve.{0}).app k s := by
  rw [← source_eq_const, square, op_id]
  erw [Functor.map_id_apply]
  rfl

/-- The image of the point moves along the targets. -/
theorem image_act {k : SimplexCategoryᵒᵖ} (s : K.obj k) {i j : Fin (k.unop.len + 1)}
    (h : i ≤ j) : image s j = act (targetOf s).down h (image s i) := by
  let f₂ : ⦋2⦌ ⟶ k.unop := SimplexCategory.Hom.mk ⟨![i, i, j],
    Fin.monotone_iff_le_succ.2 fun x => by fin_cases x <;> first | (exact le_rfl) | (exact h)⟩
  let g₂ : ⦋2⦌ ⟶ k.unop := SimplexCategory.Hom.mk ⟨![i, j, j],
    Fin.monotone_iff_le_succ.2 fun x => by fin_cases x <;> first | (exact le_rfl) | (exact h)⟩
  let τ : assNerve.{0} _⦋2⦌ := square s (m := op ⦋2⦌)
    (stdSimplex.objMk ⟨![0, 1, 1], by decide⟩) f₂
  let τ' : assNerve.{0} _⦋2⦌ := square s (m := op ⦋2⦌)
    (stdSimplex.objMk ⟨![0, 0, 1], by decide⟩) g₂
  have hτ₂ : assNerve.{0}.δ 2 τ = arrowAt s i := by
    refine (map_square _ _ _ _).trans (congrArg₂ (square s (m := op ⦋1⦌)) ?_ ?_)
    · ext x; fin_cases x <;> rfl
    · ext x; fin_cases x <;> rfl
  have hτ'₀ : assNerve.{0}.δ 0 τ' = arrowAt s j := by
    refine (map_square _ _ _ _).trans (congrArg₂ (square s (m := op ⦋1⦌)) ?_ ?_)
    · ext x; fin_cases x <;> rfl
    · ext x; fin_cases x <;> rfl
  have hdiag : assNerve.{0}.δ 1 τ = assNerve.{0}.δ 1 τ' := by
    refine (map_square _ _ _ _).trans ((congrArg₂ (square s (m := op ⦋1⦌)) ?_ ?_).trans
      (map_square _ _ _ _).symm)
    · ext x; fin_cases x <;> rfl
    · ext x; fin_cases x <;> rfl
  let e : k ⟶ op ⦋1⦌ := (SimplexCategory.mkOfLe i j h).op
  have hτ₀ : assNerve.{0}.δ 0 τ = assNerve.{0}.map e (targetOf s) := by
    rw [targetOf_eq, map_square]
    refine (map_square _ _ _ _).trans (congrArg₂ (square s (m := op ⦋1⦌)) ?_ ?_)
    · ext x; fin_cases x <;> rfl
    · ext x; fin_cases x <;> rfl
  have hτ'₂ : assNerve.{0}.δ 2 τ' =
      assNerve.{0}.map e ((const (assVertex 1) : K ⟶ assNerve.{0}).app k s) := by
    rw [← square_zero, map_square]
    refine (map_square _ _ _ _).trans (congrArg₂ (square s (m := op ⦋1⦌)) ?_ ?_)
    · ext x; fin_cases x <;> rfl
    · ext x; fin_cases x <;> rfl
  have key : ∀ (t : assNerve.{0} _⦋2⦌) (a : Option ℕ),
      act (assNerve.{0}.δ 1 t).down (Fin.zero_le (1 : Fin 2)) a =
        act (assNerve.{0}.δ 0 t).down (Fin.zero_le (1 : Fin 2))
          (act (assNerve.{0}.δ 2 t).down (Fin.zero_le (1 : Fin 2)) a) := fun t a =>
    act_trans t.down (show (0 : Fin 3) ≤ 1 by decide) (show (1 : Fin 3) ≤ 2 by decide) a
  have h1 := key τ (some 0)
  have h2 := key τ' (some 0)
  rw [hdiag, h2, hτ₂, hτ'₀, hτ₀, hτ'₂] at h1
  exact h1

/-- The values at the simplex: `⊥` at the image of the point, `⊤` elsewhere. -/
def valueObj {k : SimplexCategoryᵒᵖ} (s : K.obj k) (i : Fin (k.unop.len + 1)) : AObj :=
  ⟨(targetOf s).down.obj i, fun l => decide (image s i ≠ some l.val)⟩

/-- The target morphisms are morphisms of truth values. -/
theorem good {k : SimplexCategoryᵒᵖ} (s : K.obj k) {i j : Fin (k.unop.len + 1)}
    (h : i ⟶ j) :
    Good (valueObj s i).toObj (valueObj s j).toObj ((targetOf s).down.map h).toFinPointed := by
  intro l hl
  refine decide_eq_true fun hj => ?_
  rw [image_act s (leOfHom h)] at hj
  rcases hi : image s i with _ | x
  · rw [hi] at hj
    cases hj
  rw [hi] at hj
  simp only [act, Option.bind_some] at hj
  split_ifs at hj with hx
  obtain ⟨y, hy, hyl⟩ := Option.map_eq_some_iff.1 hj
  obtain rfl : y = l := Fin.ext hyl
  exact of_decide_eq_true (hl ⟨x, hx⟩ hy) hi

/-- A functor to tuples of truth values is determined by its values and its composite with the
projection. -/
theorem functor_ext {J : Type} [Category J] {F G : J ⥤ AObj} (h₀ : ∀ i, F.obj i = G.obj i)
    (h : F ⋙ PA = G ⋙ PA) : F = G :=
  CategoryTheory.Functor.ext h₀ fun i j f => Subtype.ext (by
    have e := CategoryTheory.Functor.congr_hom h f
    change PA.map (F.map f) = PA.map (eqToHom _ ≫ G.map f ≫ eqToHom _)
    rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    exact e)

/-- The module as a functor on semi-inert arrows. -/
def toFun : K ⟶ nerve AObj where
  app k := ↾fun s =>
    { obj := valueObj s
      map := fun h => ⟨(targetOf s).down.map h, good s h⟩
      map_id := fun i => Subtype.ext ((targetOf s).down.map_id i)
      map_comp := fun f g => Subtype.ext ((targetOf s).down.map_comp f g) }
  naturality k k' h := by
    ext s
    have e : targetOf (K.map h s) = assNerve.{0}.map h (targetOf s) :=
      NatTrans.naturality_apply (operadSemiInertArrowsToOne.target assProj (assVertex.{0} 1)) h s
    have e' : (targetOf (K.map h s)).down =
        h.unop.toOrderHom.monotone.functor ⋙ (targetOf s).down := congrArg ULift.down e
    refine functor_ext (fun i => ?_) e'
    change valueObj (K.map h s) i = valueObj s (h.unop.toOrderHom i)
    have hn : size ((targetOf (K.map h s)).down.obj i) =
        size ((targetOf s).down.obj (h.unop.toOrderHom i)) :=
      congrArg (fun F : ComposableArrows Assoc k'.unop.len => size (F.obj i)) e'
    simp only [valueObj, image_map]
    generalize (targetOf (K.map h s)).down.obj i = n at hn
    subst hn
    rfl

/-- It lies over the targets. -/
theorem toFun_qA : toFun ≫ qA = operadSemiInertArrowsToOne.target assProj (assVertex.{0} 1) :=
  rfl

/-- It keeps inert edges. -/
theorem toFun_inert (e : K _⦋1⦌)
    (he : IsInertOver assProj ((operadSemiInertArrowsToOne.target assProj (assVertex.{0} 1)).app _ e)) :
    IsInertOver (qA ≫ assProj) (toFun.app _ e) := by
  refine ⟨he.1, ?_⟩
  let i : Fin 2 := 0
  let j : Fin 2 := 1
  let φ : valueObj e i ⟶ valueObj e j :=
    ⟨(targetOf e).down.map (homOfLE (Fin.zero_le j)), good e (homOfLE (Fin.zero_le j))⟩
  have hφ : toFun.app _ e = edgeA φ :=
    ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  rw [hφ]
  refine NerveTools.isCocartesianEdge_comp_up _ _ (NerveTools.isCocartesianEdge_nerveMap _ _
    (isStrongCocart_comp PA Ass.toFinPointed _ (isStrongCocart_of_leA _ fun l hl x hx => ?_)
      (isStrongCocart_of_inert _ he.1)))
  refine decide_eq_true fun hi => of_decide_eq_true hl ?_
  rw [image_act e (Fin.zero_le j), hi]
  simp only [act, Option.bind_some]
  refine (dif_pos x.isLt).trans ?_
  exact Option.map_eq_some_iff.2 ⟨l, hx, rfl⟩

/-- The module as a vertex of the functors keeping inert edges. -/
def premodule : (operadPremodules assProj (assVertex.{0} 1) qA : SSet.{0}) _⦋0⦌ :=
  ⟨relativeFunctorSpace.vertexOfHom toFun toFun_qA,
    SSet.AssociativeSanity.mem_largestWith_zero fun e he => by
      rw [SSet.AssociativeSanity.toHom_vertexOfHom]
      exact toFun_inert e he⟩

/-- The map named by the module. -/
theorem toHom_premodule : relativeFunctorSpace.toHom premodule.1 = toFun :=
  SSet.AssociativeSanity.toHom_vertexOfHom _ toFun_qA

/-- The square at a constant map is the edge of the arrow named by the vertex. -/
theorem arrowAt_vertex (v : K _⦋0⦌) :
    arrowAt v 0 = edgeOfArrowVertex ((semiInertArrowCategory assProj.{0}).ι.app _
      ((pullback.fst _ _ : K ⟶ _).app _ v)) := by
  rw [edgeOfArrowVertex, uncurry_eq]
  change _ = ((ihom.ev Δ[1]).app assNerve.{0}).app (op ⦋1⦌)
    (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌), _)
  refine congrArg (fun p => ((ihom.ev Δ[1]).app assNerve.{0}).app (op ⦋1⦌) p) (Prod.ext ?_ ?_)
  · ext x; fin_cases x <;> rfl
  · rfl

/-- On the null arrows the module is the algebra `⊤`. -/
theorem null_comp_toFun :
    (operadSemiInertArrowsToOne.null assProj (assVertex.{0} 1)).ι ≫ toFun =
      (operadSemiInertArrowsToOne.null assProj (assVertex.{0} 1)).ι ≫
        operadSemiInertArrowsToOne.target assProj (assVertex.{0} 1) ≫ secMap := by
  ext k ⟨s, hs⟩
  refine functor_ext (fun i => ?_) rfl
  change valueObj s i = trueObj _
  refine congrArg (AObj.mk _) (funext fun l => decide_eq_true fun h => ?_)
  let g : ⦋0⦌ ⟶ k.unop := SimplexCategory.const ⦋0⦌ k.unop i
  have hv : arrowAt s i = arrowAt (K.map g.op s) 0 := by
    rw [arrowAt, arrowAt, square_map]
    rfl
  have hn := hs g
  rw [← NatTrans.naturality_apply] at hn
  rw [image, hv, arrowAt_vertex] at h
  simp only [act, Option.bind_some] at h
  split_ifs at h with h0
  obtain ⟨y, hy, -⟩ := Option.map_eq_some_iff.1 h
  exact Option.some_ne_none y (hy.symm.trans (hn (some ⟨0, h0⟩)))

/-- The identity arrow of `⟨1⟩`. -/
def idArrow : K _⦋0⦌ :=
  ArrowVertex.pullbackMk
    ⟨ArrowVertex.ofEdge (assEdge (𝟙 (show Assoc from (1 : ℕ)) : Ass.Hom 1 1)),
      mem_semiInertArrows_of_one (by rw [ArrowVertex.edgeOfArrowVertex_ofEdge]; rfl)⟩
    (stdSimplex.obj₀Equiv.symm 0) (by
      rw [SSet.AssociativeSanity.const_app_zero]
      change (evalAt assNerve.{0} (stdSimplex.obj₀Equiv.symm (0 : Fin 2))).app (op ⦋0⦌)
        (ArrowVertex.ofEdge _) = _
      rw [ArrowVertex.evalAt_zero_app, ArrowVertex.edgeOfArrowVertex_ofEdge]
      exact ULift.ext _ _ (ComposableArrows.ext₀ rfl))

/-- At the identity arrow the image of the point is the point. -/
theorem image_idArrow : image idArrow 0 = some 0 := by
  rw [image, arrowAt_vertex, idArrow]
  erw [ArrowVertex.fst_pullbackMk]
  change act (edgeOfArrowVertex (O := assNerve.{0}) (ArrowVertex.ofEdge _)).down _ _ = _
  rw [ArrowVertex.edgeOfArrowVertex_ofEdge]
  rfl

/-- The module is not the regular one: at the identity arrow its value is `⊥`, not `⊤`. -/
theorem toFun_ne_regular :
    toFun ≠ operadSemiInertArrowsToOne.target assProj (assVertex.{0} 1) ≫ secMap := fun h => by
  have e := congrArg (fun φ => (φ.app (op ⦋0⦌) idArrow : ComposableArrows AObj 0).obj 0) h
  change valueObj idArrow 0 = trueObj _ at e
  have hn : size ((targetOf idArrow).down.obj 0) = 1 := by
    change size (((evalAt assNerve.{0} (stdSimplex.obj₀Equiv.symm (1 : Fin 2))).app (op ⦋0⦌)
      ((semiInertArrowCategory assProj.{0}).ι.app _
        ((pullback.fst _ _ : K ⟶ _).app _ idArrow))).down.obj 0) = 1
    rw [idArrow]
    erw [ArrowVertex.fst_pullbackMk]
    change size (((evalAt assNerve.{0} (stdSimplex.obj₀Equiv.symm (1 : Fin 2))).app (op ⦋0⦌)
      (ArrowVertex.ofEdge _)).down.obj 0) = 1
    rw [ArrowVertex.evalAt_one_app, ArrowVertex.edgeOfArrowVertex_ofEdge]
    rfl
  have key : ∀ (x : AObj) (l : Fin x.n), (∀ y, x = trueObj y → x.c l = true) := by
    rintro _ l y rfl
    rfl
  have := key (valueObj idArrow 0) ⟨0, lt_of_lt_of_eq Nat.one_pos hn.symm⟩ _ e
  exact of_decide_eq_true this image_idArrow

end SSet.BoolFalseModule
