import Canon.AlgebraicTopology.Quasicategory.Algebra.LeftModule
import Canon.AlgebraicTopology.Quasicategory.Algebra.Cut
import Mathlib.CategoryTheory.Action

/-!
# Right modules and left actions

Right modules over an associative algebra are sections over the category `RM`, the mirror image of
`LM`.  A left action can also be given by a diagram on `Δᵒᵖ × {0 < 1}` whose values at `1` are a
monoid object; the functor `lcut` relates the two descriptions.

## Main definitions

* `CategoryTheory.RM`: the category of places with the colours `a` and `m`, `m` before `a`.
* `CategoryTheory.lcut`, `CategoryTheory.lcutGamma`: the functor `Δᵒᵖ ⥤ LM` and the map that
  forgets the place of colour `m`.
* `SSet.rightModuleObjects`, `SSet.leftActionObjects`, `SSet.monoidObjects`: right module objects,
  left action objects and monoid objects.
-/

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace CategoryTheory

/-- An object of `RM`: a number of places and a colour `a` or `m` for each of them. -/
structure RM : Type where
  /-- The number of places. -/
  n : ℕ
  /-- The colours of the places. -/
  col : Fin n → LM.Color

/-- The same places with the same colours, as an object of `LM`. -/
abbrev RM.toLM (x : RM) : LM := ⟨x.n, x.col⟩

/-- A morphism of `RM`: a morphism of `Assoc` that is a morphism of `LM` once the order on each
fibre is reversed.  So the fibre over a place of colour `a` has the colours `a, …, a`, and that over
a place of colour `m` the colours `m, a, …, a`. -/
@[ext] structure RM.Hom (x y : RM) where
  /-- The map of the places with the orders on its fibres. -/
  toAss : (show Assoc from x.n) ⟶ (show Assoc from y.n)
  reverse_mem : ∃ g : x.toLM ⟶ y.toLM, g.toAss = Ass.reverse.map toAss

instance : Category RM where
  Hom := RM.Hom
  id x := ⟨𝟙 _, 𝟙 x.toLM, (Ass.reverse.map_id _).symm⟩
  comp f g := ⟨f.toAss ≫ g.toAss, by
    obtain ⟨a, ha⟩ := f.reverse_mem
    obtain ⟨b, hb⟩ := g.reverse_mem
    exact ⟨a ≫ b, by rw [CategoryTheory.Functor.map_comp, ← ha, ← hb]; rfl⟩⟩
  id_comp f := RM.Hom.ext (Category.id_comp (obj := Assoc) f.toAss)
  comp_id f := RM.Hom.ext (Category.comp_id (obj := Assoc) f.toAss)
  assoc f g h := RM.Hom.ext (Category.assoc (obj := Assoc) f.toAss g.toAss h.toAss)

/-- The functor that forgets the colours. -/
def RM.toAss : RM ⥤ Assoc where
  obj x := x.n
  map f := RM.Hom.toAss f

/-- The functor that gives the colour `a` to every place. -/
def Ass.toRM : Assoc ⥤ RM where
  obj n := ⟨n, fun _ => .a⟩
  map f := ⟨f, Ass.toLM.map (Ass.reverse.map f), rfl⟩

section LCut

open SimplexCategory

/-- The map `α`, extended by a new last element, which goes to the new last element. -/
def LCut.coneFun {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1)) : Fin (m + 2) → Fin (n + 2) :=
  Fin.lastCases (Fin.last _) fun i => (α i).castSucc


private theorem LCut.assHom_ext_of_sorted {p r : ℕ} (f g : Ass.Hom p r)
    (h : f.toFinPointed = g.toFinPointed) (hf : ∀ j, (f.fibre j).Pairwise (· < ·))
    (hg : ∀ j, (g.fibre j).Pairwise (· < ·)) : f = g :=
  Ass.Hom.ext h (funext fun j => List.Perm.eq_of_sortedLE
    ((hf j).imp le_of_lt).sortedLE ((hg j).imp le_of_lt).sortedLE
    ((List.perm_ext_iff_of_nodup (f.nodup j) (g.nodup j)).2 fun i => by
      rw [f.mem_fibre, g.mem_fibre, h]))

private theorem LCut.coneFun_last {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1)) :
    LCut.coneFun α (Fin.last _) = Fin.last _ := by
  simp only [LCut.coneFun, Fin.lastCases_last]

private theorem LCut.coneFun_castSucc {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1))
    (i : Fin (m + 1)) : LCut.coneFun α i.castSucc = (α i).castSucc := by
  simp only [LCut.coneFun, Fin.lastCases_castSucc]

private theorem LCut.cutThreshold_le {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1)) (i : ℕ) :
    cutThreshold α i ≤ m + 1 :=
  (Finset.card_filter_le _ _).trans (by simp only [Finset.card_univ, Fintype.card_fin, le_refl])

private theorem LCut.cutThreshold_top {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1)) :
    cutThreshold α (n + 1) = m + 1 := by
  unfold cutThreshold
  rw [Finset.filter_true_of_mem fun x _ => (α x).isLt, Finset.card_univ, Fintype.card_fin]


/-- The extension `coneFun α` as a monotone map. -/
def LCut.coneHom {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1)) : Fin (m + 2) →o Fin (n + 2) where
  toFun := LCut.coneFun α
  monotone' x y h := by
    induction y using Fin.lastCases with
    | last => rw [LCut.coneFun_last]; exact Fin.le_last _
    | cast j =>
      induction x using Fin.lastCases with
      | last => exact absurd h (not_le.2 (Fin.castSucc_lt_last j))
      | cast i =>
        rw [LCut.coneFun_castSucc, LCut.coneFun_castSucc, Fin.castSucc_le_castSucc_iff]
        exact α.monotone (Fin.castSucc_le_castSucc_iff.1 h)


private theorem LCut.coneHom_last {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1)) :
    LCut.coneHom α (Fin.last _) = Fin.last _ := LCut.coneFun_last α

private theorem LCut.coneHom_castSucc {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1))
    (i : Fin (m + 1)) : LCut.coneHom α i.castSucc = (α i).castSucc := LCut.coneFun_castSucc α i


/-- The functor `[n] ↦ [n + 1]` that adds a last element to a finite ordinal. -/
def LCut.rightCone : SimplexCategory ⥤ SimplexCategory where
  obj x := ⦋x.len + 1⦌
  map f := mkHom (LCut.coneHom f.toOrderHom)
  map_id x := by
    ext i : 3
    change LCut.coneHom _ i = i
    induction i using Fin.lastCases with
    | last => simp only [id_toOrderHom, LCut.coneHom_last]
    | cast i =>
      simp only [id_toOrderHom, LCut.coneHom_castSucc, OrderHom.id_coe, _root_.id_eq]
  map_comp f g := by
    ext i : 3
    change LCut.coneHom _ i = LCut.coneHom _ (LCut.coneHom _ i)
    induction i using Fin.lastCases with
    | last => simp only [comp_toOrderHom, LCut.coneHom_last]
    | cast i =>
      simp only [comp_toOrderHom, LCut.coneHom_castSucc, OrderHom.comp_coe, Function.comp_apply]


private theorem LCut.cutThreshold_coneHom {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1)) (i : ℕ)
    (hi : i ≤ n + 1) : cutThreshold (LCut.coneHom α) i = cutThreshold α i := by
  unfold cutThreshold
  refine Eq.trans (congrArg Finset.card (Finset.ext fun x => ?_ : _ = Finset.map Fin.castSuccEmb
    (Finset.univ.filter fun x : Fin (m + 1) => (α x).val < i))) (Finset.card_map _)
  induction x using Fin.lastCases with
  | last =>
    simp only [LCut.coneHom_last, Fin.val_last, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_map, Fin.coe_castSuccEmb]
    constructor
    · intro h; omega
    · rintro ⟨y, -, hy⟩; exact absurd hy (Fin.castSucc_ne_last y)
  | cast j =>
    simp only [LCut.coneHom_castSucc, Fin.val_castSucc, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_map, Fin.castSuccEmb_apply, Fin.castSucc_inj, exists_eq_right]

private theorem LCut.cutMap_coneHom_val {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1))
    (k : Fin (n + 1)) : (cutMap (LCut.coneHom α) k).map Fin.val =
      if cutThreshold α (k.val + 1) = 0 then none else some (cutThreshold α (k.val + 1) - 1) := by
  have h1 := LCut.cutThreshold_coneHom α (k.val + 1) (by omega)
  have h2 := LCut.cutThreshold_le α (k.val + 1)
  unfold cutMap
  split_ifs with h h' h'
  · exact absurd h.1 (by omega)
  · simp_all only [Option.map_some]
  · simp_all only [le_add_iff_nonneg_left, zero_le, lt_self_iff_false, and_true,
      not_false_eq_true, Option.map_none]
  · simp_all only [and_true, not_lt, nonpos_iff_eq_zero]

private theorem LCut.cutMap_coneHom_last {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1)) :
    cutMap (LCut.coneHom α) (Fin.last n) = some (Fin.last m) := by
  refine Option.map_injective Fin.val_injective ?_
  rw [LCut.cutMap_coneHom_val, Fin.val_last, LCut.cutThreshold_top]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, add_tsub_cancel_right,
    Option.map_some, Fin.val_last]

/-- The functor `Δᵒᵖ ⥤ LM` that sends `[n]` to `n` places of colour `a` and a last one of colour
`m`.  On maps it is `cutFunctor` after a last element is added. -/
def lcut : SimplexCategoryᵒᵖ ⥤ LM where
  obj a := LM.tuple a.unop.len
  map f := ⟨cutFunctor.map (LCut.rightCone.map f.unop).op, by
    have coloring : ∀ {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1)) (j : Fin (m + 1)),
        ∃ k, ((List.finRange (n + 1)).filter fun x =>
            decide (cutMap (LCut.coneHom α) x = some j)).map
            (fun i : Fin (n + 1) => if i = Fin.last n then LM.Color.m else .a) =
          List.replicate k .a ++
            if (if j = Fin.last m then LM.Color.m else .a) = .m then [.m] else [] := by
      intro m n α j
      rw [List.finRange_succ_last, List.filter_append, List.map_append, List.filter_map,
        List.map_map]
      refine ⟨_, congrArg₂ _ ((List.map_congr_left fun x hx => ?_).trans List.map_const') ?_⟩
      · exact (if_neg (Fin.castSucc_ne_last x) : _ = LM.Color.a)
      · rw [List.filter_singleton, LCut.cutMap_coneHom_last]
        by_cases hj : j = Fin.last _
        · simp only [hj, decide_true, cond_true, List.map_cons, ↓reduceIte, List.map_nil]
        · simp only [Option.some.injEq, Ne.symm hj, decide_false, cond_false, List.map_nil, hj,
            ↓reduceIte, reduceCtorEq]
    exact fun j => coloring f.unop.toOrderHom j⟩
  map_id a := LM.Hom.ext (by
    change cutFunctor.map (LCut.rightCone.map (𝟙 a.unop)).op = 𝟙 _
    rw [LCut.rightCone.map_id, op_id, cutFunctor.map_id])
  map_comp f g := LM.Hom.ext (by
    change cutFunctor.map (LCut.rightCone.map (g.unop ≫ f.unop)).op =
      cutFunctor.map (LCut.rightCone.map f.unop).op ≫ cutFunctor.map (LCut.rightCone.map g.unop).op
    rw [LCut.rightCone.map_comp, op_comp, cutFunctor.map_comp])

/-- The lower sets of `{0, …, n}`. -/
abbrev LCut₀ (n : ℕ) : Type := LowerSet (Fin (n + 1))

/-- The bijection that sends `none` to the empty lower set and `some i` to `{0, …, i}`. -/
def lcut₀Equiv (n : ℕ) : Option (Fin (n + 1)) ≃ LCut₀ n :=
  Equiv.ofBijective (fun o => o.elim ⊥ LowerSet.Iic) (by
    classical
    constructor
    · rintro (_ | i) (_ | j) h <;> simp only [Option.elim] at h
      · rfl
      · have hj : j ∈ LowerSet.Iic j := LowerSet.mem_Iic_iff.2 le_rfl
        rw [← h] at hj
        exact absurd hj (LowerSet.notMem_bot)
      · have hi : i ∈ LowerSet.Iic i := LowerSet.mem_Iic_iff.2 le_rfl
        rw [h] at hi
        exact absurd hi (LowerSet.notMem_bot)
      · exact congrArg some (LowerSet.Iic_inj.1 h)
    · intro S
      by_cases hS : (Finset.univ.filter fun j => j ∈ S).Nonempty
      · refine ⟨some ((Finset.univ.filter fun j => j ∈ S).max' hS), SetLike.ext fun j => ?_⟩
        simp only [Option.elim, LowerSet.mem_Iic_iff]
        constructor
        · exact fun hj => S.lower hj (Finset.mem_filter.1 (Finset.max'_mem _ hS)).2
        · exact fun hj => Finset.le_max' _ _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩)
      · refine ⟨none, SetLike.ext fun j => ?_⟩
        simp only [Option.elim]
        exact ⟨fun h => absurd h LowerSet.notMem_bot,
          fun h => absurd ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩ hS⟩)

/-- The map of `{0, …, n}` that sends `n` to the base point and keeps the other elements. -/
def LCut.thetaFun (n : ℕ) (k : Fin (n + 1)) : Option (Fin n) :=
  if h : k.val < n then some ⟨k.val, h⟩ else none

/-- The morphism of `Assoc` that forgets the last of `n + 1` places. -/
def LCut.theta (n : ℕ) : Ass.Hom (n + 1) n :=
  ⟨FinPointed.ofPartial (LCut.thetaFun n), fun j => [j.castSucc],
    fun _ => List.nodup_singleton _, fun i j => by
      change i ∈ [j.castSucc] ↔ LCut.thetaFun n i = some j
      unfold LCut.thetaFun
      split_ifs with h
      · simp only [List.mem_cons, Fin.ext_iff, Fin.val_castSucc, List.not_mem_nil, or_false,
          Option.some.injEq]
      · simp only [List.mem_singleton, iff_false]
        rintro rfl; exact h j.isLt⟩

/-- The morphism of `LM` that forgets the last place, which has the colour `m`. -/
def LCut.gammaApp (n : ℕ) : LM.tuple n ⟶ (⟨n, fun _ => .a⟩ : LM) :=
  ⟨LCut.theta n, fun j => ⟨1, by
    change List.map (fun i : Fin (n + 1) => if i = Fin.last n then LM.Color.m else LM.Color.a)
      [j.castSucc] = List.replicate 1 LM.Color.a ++
        if LM.Color.a = LM.Color.m then [LM.Color.m] else []
    simp only [List.map_cons, Fin.castSucc_ne_last, ↓reduceIte, List.map_nil, List.replicate_one,
      reduceCtorEq, List.append_nil]⟩⟩

/-- The natural transformation that forgets the place of colour `m`. -/
def lcutGamma : lcut ⟶ cutFunctor ⋙ Ass.toLM where
  app a := LCut.gammaApp a.unop.len
  naturality _ _ f := LM.Hom.ext (by
    have theta_natural : ∀ {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1)),
        @CategoryStruct.comp Assoc _ (n + 1) (m + 1) m (cutFunctor.map (mkHom (LCut.coneHom α)).op)
            (LCut.theta m) =
          @CategoryStruct.comp Assoc _ (n + 1) n m (LCut.theta n) (cutFunctor.map (mkHom α).op) := by
      intro m n α
      refine LCut.assHom_ext_of_sorted _ _
        (InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => ?_))) (fun j => ?_) (fun j => ?_)
      · cases o with
        | none => rfl
        | some k =>
          change (cutMap (LCut.coneHom α) k).bind (LCut.thetaFun m) =
            (LCut.thetaFun n k).bind (cutMap α)
          induction k using Fin.lastCases with
          | last =>
            rw [LCut.cutMap_coneHom_last]
            simp only [LCut.thetaFun, Option.bind_some, Fin.val_last, lt_self_iff_false,
              ↓reduceDIte, Option.bind_none]
          | cast k =>
            have hk : LCut.thetaFun n k.castSucc = some k := by
              simp only [LCut.thetaFun, Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.eta]
            have hv := LCut.cutMap_coneHom_val α k.castSucc
            have hle := LCut.cutThreshold_le α (k.val + 1)
            rw [hk]
            change _ = cutMap α k
            simp only [Fin.val_castSucc] at hv
            cases hc : cutMap (LCut.coneHom α) k.castSucc with
            | none =>
              rw [hc] at hv
              split_ifs at hv with h0
              · unfold cutMap
                rw [dif_neg (by omega)]
                rfl
              · simp only [Option.map_none, reduceCtorEq] at hv
            | some x =>
              rw [hc] at hv
              split_ifs at hv with h0
              · simp only [Option.map_some, reduceCtorEq] at hv
              · simp only [Option.map_some, Option.some.injEq] at hv
                change LCut.thetaFun m x = cutMap α k
                unfold LCut.thetaFun cutMap
                split_ifs with h1 h2 h2
                · exact congrArg some (Fin.ext (by simp only; omega))
                · omega
                · omega
                · rfl
      · change (List.flatMap _ [j.castSucc]).Pairwise _
        rw [List.flatMap_singleton]
        exact ((List.sortedLT_finRange _).pairwise).filter _
      · change (List.flatMap (fun k : Fin n => [k.castSucc])
          (List.filter _ (List.finRange n))).Pairwise _
        refine List.pairwise_flatMap.2 ⟨fun _ _ => List.pairwise_singleton _ _,
          (((List.sortedLT_finRange _).pairwise).filter _).imp fun {j₁ j₂} hj x hx y hy => ?_⟩
        rw [List.mem_singleton] at hx hy
        subst hx hy
        exact Fin.castSucc_lt_castSucc_iff.2 hj
    exact theta_natural f.unop.toOrderHom)

/-- The transformation `lcutGamma` as a functor on `Δᵒᵖ × {0 < 1}`: at `0` it is `lcut`, and at `1`
there are only the places of colour `a`. -/
def lcutGammaFunctor : SimplexCategoryᵒᵖ × Fin 2 ⥤ LM :=
  Functor.uncurry.obj
    { obj a := ComposableArrows.mk₁ (lcutGamma.app a)
      map f := ComposableArrows.homMk₁ (lcut.map f) ((cutFunctor ⋙ Ass.toLM).map f)
        (lcutGamma.naturality f).symm }

end LCut

end CategoryTheory

namespace SSet

open SimplexCategory

variable {C : SSet.{u}} (q : C ⟶ lmNerve.{u})

/-- The nerve of `RM`. -/
abbrev rmNerve : SSet.{u} := uliftFunctor.obj (nerve RM)

/-- The map from the nerve of `RM` to that of finite pointed sets that forgets the colours and the
orders on the fibres. -/
def rmProj : rmNerve.{u} ⟶ finPointedNerve.{u} := uliftFunctor.map (nerveMap RM.toAss) ≫ assProj

/-- The map of nerves that gives the colour `a` to every place. -/
def assToRM : assNerve.{u} ⟶ rmNerve.{u} := uliftFunctor.map (nerveMap Ass.toRM)

variable (r : C ⟶ rmNerve.{u})

/-- The part of `C` over the places of colour `a`, with its map to the nerve of `Assoc`. -/
abbrev rmAlgebraProj : pullback r assToRM ⟶ assNerve.{u} := pullback.snd r assToRM

/-- The right module objects of `r : C ⟶ rmNerve`: the sections of `r` that send inert edges to
inert edges. -/
def rightModuleObjects : (relativeFunctorSpace (𝟙 rmNerve.{u}) r).Subcomplex :=
  edgePreservingFunctors _ r (IsInertOver rmProj) (IsInertOver (r ≫ rmProj))

/-- The restriction of a right module object to the places of colour `a`, a section of
`rmAlgebraProj r`. -/
def rightModuleRestriction :
    (rightModuleObjects r : SSet.{u}) ⟶ relativeFunctorSpace (𝟙 assNerve.{u}) (rmAlgebraProj r) :=
  pullback.lift (curry (pullback.lift
    (uncurry ((rightModuleObjects r).ι ≫ pullback.fst _ _ ≫ (pre assToRM).app C))
    (fst _ _) (by
      rw [← uncurry_natural_right, Category.assoc, Category.assoc,
        ← (pre assToRM).naturality r, ← Category.assoc (pullback.fst _ _), pullback.condition,
        ← Category.assoc, ← Category.assoc, comp_const, uncurry_natural_left, uncurry_pre,
        ← Category.assoc, whisker_exchange, Category.assoc, ← uncurry_eq,
        ← comp_const (stdSimplex.isTerminalObj₀.from _), ← yonedaEquiv_symm_zero,
        Equiv.symm_apply_apply, uncurry_natural_left, uncurry_curry, Category.comp_id,
        whiskerLeft_fst, whiskerRight_fst])))
    ((rightModuleObjects r).ι ≫ pullback.snd _ _) (by
      rw [← curry_natural_right, pullback.lift_snd, Category.assoc, comp_const,
        ← comp_const (stdSimplex.isTerminalObj₀.from _), ← yonedaEquiv_symm_zero,
        Equiv.symm_apply_apply, ← curry_natural_left, Category.comp_id, whiskerLeft_fst,
        ← curry_natural_left, whiskerLeft_fst])

/-- The right module objects whose restriction to the places of colour `a` is the algebra `A`. -/
abbrev rightModuleObjectsOver (A : (assocAlgebras (rmAlgebraProj r) : SSet.{u}) _⦋0⦌) :
    SSet.{u} :=
  fiber (rightModuleRestriction r) A.1

/-- The functor from `D` to the homotopy category of `C` that a map from the nerve of `D` to `C`
gives. -/
abbrev hoShadow {D : Type} [SmallCategory D] (F : nerve (AsSmall.{u} D) ⟶ C) :
    D ⥤ hoFunctor.obj C :=
  AsSmall.up ⋙ nerveToHomotopyCategory _ ⋙ (hoFunctor.map F).toFunctor

/-- The diagram `M` on `Δᵒᵖ` is a monoid object: for every `n` the edges `{k, k + 1}` of `[n]` make
the value at `[n]` a product of `n` copies of the value at `[1]`. -/
def IsMonoidObject (M : nerve (AsSmall.{u} SimplexCategoryᵒᵖ) ⟶ C) : Prop :=
  ∀ n : ℕ, IsProductCone ((hoShadow M).mapCone (Fan.mk (op ⦋n⦌) fun k : Fin n => (mkOfSucc k).op))

variable (C) in
/-- The monoid objects of `C`: the full simplicial subset of the diagrams on `Δᵒᵖ` that are monoid
objects. -/
def monoidObjects : ((ihom (nerve (AsSmall.{u} SimplexCategoryᵒᵖ))).obj C).Subcomplex :=
  fullSubcomplex _ fun F => IsMonoidObject (homOfVertex F)

/-- The nerve of `Δᵒᵖ × {0 < 1}`. -/
abbrev deltaOpArrowNerve : SSet.{u} := nerve (AsSmall.{u} (SimplexCategoryᵒᵖ × Fin 2))

/-- The inclusion of `Δᵒᵖ` into `Δᵒᵖ × {0 < 1}` at the end `i`. -/
def deltaOpArrowEnd (i : Fin 2) : nerve (AsSmall.{u} SimplexCategoryᵒᵖ) ⟶ deltaOpArrowNerve.{u} :=
  nerveMap (AsSmall.down ⋙ (𝟭 _).prod' ((Functor.const _).obj i) ⋙ AsSmall.up)

/-- The functor `lcut` as a map of nerves. -/
def lcutNerve : nerve (AsSmall.{u} SimplexCategoryᵒᵖ) ⟶ lmNerve.{u} where
  app _ := ↾fun x ↦ ULift.up (((AsSmall.down ⋙ lcut).mapComposableArrows _).obj x)

/-- The functor `lcutGammaFunctor` as a map of nerves. -/
def lcutGammaNerve : deltaOpArrowNerve.{u} ⟶ lmNerve.{u} where
  app _ := ↾fun x ↦ ULift.up (((AsSmall.down ⋙ lcutGammaFunctor).mapComposableArrows _).obj x)

/-- The diagram `H` on `Δᵒᵖ × {0 < 1}` is a left action object: its end at `1` is a monoid object,
and for every `n` the value at `([n], 0)` is a product of the value at `([0], 0)`, by the last
vertex of `[n]`, and the value at `([n], 1)`. -/
def IsLeftActionObject (H : deltaOpArrowNerve.{u} ⟶ C) : Prop :=
  IsMonoidObject (deltaOpArrowEnd 1 ≫ H) ∧ ∀ n : ℕ, IsProductCone ((hoShadow H).mapCone
    (BinaryFan.mk (P := (op ⦋n⦌, (0 : Fin 2)))
      (Prod.mkHom (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).op (𝟙 (0 : Fin 2)))
      (Prod.mkHom (𝟙 (op ⦋n⦌)) (homOfLE (by decide : (0 : Fin 2) ≤ 1)))))

variable (C) in
/-- The left action objects of `C`: the full simplicial subset of the diagrams on `Δᵒᵖ × {0 < 1}`
that are left action objects. -/
def leftActionObjects : ((ihom deltaOpArrowNerve.{u}).obj C).Subcomplex :=
  fullSubcomplex _ fun F => IsLeftActionObject (homOfVertex F)

variable (C) in
/-- The monoid object that a left action object has at the end `1`. -/
def leftActionForget : (leftActionObjects C : SSet.{u}) ⟶ (monoidObjects C : SSet.{u}) :=
  Subcomplex.lift ((leftActionObjects C).ι ≫ (pre (deltaOpArrowEnd 1)).app C) (by
    have key : ∀ v : ((ihom deltaOpArrowNerve.{u}).obj C) _⦋0⦌,
        homOfVertex (((pre (deltaOpArrowEnd 1)).app C).app _ v) =
          deltaOpArrowEnd 1 ≫ homOfVertex v := fun v => by
      have h : uncurry (yonedaEquiv.symm v ≫ (pre (deltaOpArrowEnd.{u} 1)).app C) =
          deltaOpArrowEnd 1 ▷ _ ≫ uncurry (yonedaEquiv.symm v) := by
        rw [uncurry_natural_left, uncurry_pre, ← Category.assoc, whisker_exchange,
          Category.assoc, ← uncurry_eq]
      rw [homOfVertex, homOfVertex, ← yonedaEquiv_symm_comp, h, ← Category.assoc,
        lift_whiskerRight, ← Category.assoc, comp_lift, Category.id_comp, Category.comp_id]
      congr 2
    intro n x hx
    obtain ⟨σ, rfl⟩ := hx
    intro g
    rw [NatTrans.comp_app_apply, ← FunctorToTypes.naturality, ← FunctorToTypes.naturality, key]
    exact (σ.2 g).1)

/-- The left action objects whose monoid object is `M`. -/
abbrev leftActionObjectsOver (M : (monoidObjects C : SSet.{u}) _⦋0⦌) : SSet.{u} :=
  fiber (leftActionForget C) M

variable (M X : Type u) [Monoid M] [MulAction M X]

/-- The nerve of the action category of `M` on `X`: its objects are the elements of `X`, and its
morphisms from `x` to `y` the elements `m` of `M` with `m • x = y`. -/
abbrev actionClassifyingSpace : SSet.{u} := nerve (ActionCategory M X)

/-- The projection to the nerve of `M` that forgets the elements of `X`. -/
def actionClassifyingProj : actionClassifyingSpace M X ⟶ monoidClassifyingSpace M where
  app _ := ↾fun x ↦ ((ActionCategory.π M X).mapComposableArrows _).obj x

/-- The nerve of the opposite of the action category. -/
abbrev leftActionClassifyingSpace : SSet.{u} := nerve (ActionCategory M X)ᵒᵖ

/-- The projection from the nerve of the opposite action category to the nerve of the opposite
monoid. -/
def leftActionClassifyingProj : leftActionClassifyingSpace M X ⟶ monoidClassifyingSpace Mᵐᵒᵖ where
  app _ := ↾fun x ↦ ((show (ActionCategory M X)ᵒᵖ ⥤ SingleObj Mᵐᵒᵖ from
    { obj := fun _ => SingleObj.star Mᵐᵒᵖ,
      map := fun f => MulOpposite.op ((ActionCategory.π M X).map f.unop),
      map_id := fun _ => rfl,
      map_comp := fun _ _ => rfl }).mapComposableArrows _).obj x

end SSet
