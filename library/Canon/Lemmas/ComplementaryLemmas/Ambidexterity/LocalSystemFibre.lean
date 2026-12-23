import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.Space
import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.CartesianPull
import Canon.Lemmas.FurtherTheory.AnimatedEquivalence.UniversalHom
import Canon.Lemmas.SSet.LocalSystemCat.Fibration

/-!
# Restriction of local systems along a map of Kan complexes

Let `C` be a quasicategory.  A simplex of the fibre over `x` of the ∞-category of local systems in
`C` is a simplicial functor that is constant at the Kan complex `K` of `x` on all vertices but the
last, which it takes to `C`.  Hence a map `g : K' ⟶ K` of Kan complexes gives a functor from the
fibre over `K` to that over `K'`, by precomposition, and a homotopy from it to the identity, which
lies over the edge of `g` and has Cartesian components: this functor is the pullback along that
edge.

## Main definitions and results

* `LocalSystemFibre.sigma_of_proj`, `LocalSystemFibre.sigma_last`: the simplices of a fibre.
* `LocalSystemFibre.transferMap`: a family of maps to local systems with a new bottom.
* `LocalSystemFibre.restrictFibre`: the restriction along a map of Kan complexes.
* `LocalSystemFibre.isCartesianPull_restrictHomotopy`: it is the pullback along the edge of the map.
-/

universe w v u

open CategoryTheory Limits Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite SSet CoherentNerve SSet.LocalSystemCat

namespace CoherentNerve.BottomTransfer

variable {D : Type u} [Category.{v} D] [SimplicialCategory D] {ι : Type w} {m : ι → D} {m' : D}
  (T : BottomTransfer m m') {i₀ : ι}

/-- The functor with the new bottom depends only on the given ones and on the marking. -/
theorem functor_congr {J : Type v} [LinearOrder J]
    {σ σ' : ι → EnrichedFunctor SSet.{v} (SimplicialThickening J) D} {t t' : J →o Fin 2}
    (h : IsBottomed m i₀ σ t) (h' : IsBottomed m i₀ σ' t')
    (hσ : σ = σ') (ht : t = t') : T.functor h = T.functor h' := by
  subst hσ ht
  rfl

/-- If all vertices are marked `1`, nothing changes. -/
theorem functor_of_one {J : Type v} [LinearOrder J]
    {σ : ι → EnrichedFunctor SSet.{v} (SimplicialThickening J) D} {t : J →o Fin 2}
    (h : IsBottomed m i₀ σ t) (ht : ∀ a, t a = 1) : T.functor h = σ i₀ :=
  enrichedFunctor_ext_of_sigma fun ⟨a⟩ ⟨b⟩ _ v =>
    (T.functor_sigma h a b (by rw [ht, ht]) v).trans (T.sigma_bottomApp_one (ht a) (ht b) _ _ _)

/-- If all vertices are marked `0`, the functor is constant at the new bottom. -/
theorem functor_of_zero {n : ℕ}
    {σ : ι → EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (n + 1)))) D}
    {t : ULift.{v} (Fin (n + 1)) →o Fin 2} (h : IsBottomed m i₀ σ t)
    (ht : ∀ a, t a = 0) : T.functor h =
      (SimplicialNerve D).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op (vertexOf m') :=
  enrichedFunctor_ext_of_sigma fun ⟨a⟩ ⟨b⟩ _ v =>
    (T.functor_sigma h a b (by rw [ht, ht]) v).trans
      ((T.sigma_bottomApp_zero (ht a) (ht b) _ _ _).trans (vertexOf_sigma m' _ _
        (Chains.push (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).toOrderHom.uliftMap v)).symm)

/-- A part of simplicial functors that can take a new bottom can take one. -/
theorem IsBottomed.comap {J K : Type v} [LinearOrder J]
    [LinearOrder K] {σ : ι → EnrichedFunctor SSet.{v} (SimplicialThickening J) D}
    {t : J →o Fin 2} (h : IsBottomed m i₀ σ t) (f : K →o J) :
    IsBottomed m i₀ (fun i => (SimplicialThickening.functor f).comp SSet (σ i))
      (t.comp f) :=
  ⟨fun i a b d v ha hb => h.bot i (f a) (f b) d (Chains.push f v) ha hb,
    fun i a b d v ha hb => h.top i (f a) (f b) d (Chains.push f v) ha hb⟩

end CoherentNerve.BottomTransfer

namespace ComplementaryLemmas.LocalSystemFibre

section Mark

/-- The marking of the vertices of an `(n + 1)`-simplex that extends one of the first `n + 1`
vertices by `1`. -/
def markLast {n : ℕ} (t : ULift.{u} (Fin (n + 1)) →o Fin 2) : ULift.{u} (Fin (n + 2)) →o Fin 2 where
  toFun i := Fin.lastCases (motive := fun _ => Fin 2) 1 (fun j => t ⟨j⟩) i.down
  monotone' i j hij := by
    obtain ⟨i⟩ := i
    obtain ⟨j⟩ := j
    induction j using Fin.lastCases with
    | last => simp only [Fin.lastCases_last]; exact Fin.le_last _
    | cast j =>
      induction i using Fin.lastCases with
      | last => exact absurd hij (not_le_of_gt (Fin.castSucc_lt_last j))
      | cast i =>
        simp only [Fin.lastCases_castSucc]
        exact t.monotone (Fin.castSucc_le_castSucc_iff.1 hij)

variable {n : ℕ} (t : ULift.{u} (Fin (n + 1)) →o Fin 2)

theorem markLast_last : markLast t ⟨Fin.last _⟩ = 1 :=
  Fin.lastCases_last (n := n + 1) (motive := fun _ => Fin 2)

theorem markLast_castSucc (i : Fin (n + 1)) : markLast t ⟨i.castSucc⟩ = t ⟨i⟩ :=
  Fin.lastCases_castSucc (n := n + 1) (motive := fun _ => Fin 2) i

theorem markLast_comp {m n : SimplexCategory} (θ : m ⟶ n)
    (t : ULift.{u} (Fin (n.len + 1)) →o Fin 2) :
    markLast (t.comp θ.toOrderHom.uliftMap) =
      (markLast t).comp (succLast θ).toOrderHom.uliftMap := by
  ext ⟨i⟩ : 2
  induction i using Fin.lastCases with
  | last =>
    refine (markLast_last _).trans ?_
    change 1 = markLast t ⟨(succLast θ).toOrderHom (Fin.last _)⟩
    rw [succLast_last, markLast_last]
  | cast i =>
    refine (markLast_castSucc _ i).trans ?_
    change t ⟨θ.toOrderHom i⟩ = markLast t ⟨(succLast θ).toOrderHom i.castSucc⟩
    rw [succLast_castSucc, markLast_castSucc]

/-- Away from the last vertex, the extended marking is the given one. -/
theorem markLast_comp_δ :
    (markLast t).comp (SimplexCategory.δ (Fin.last (n + 1))).toOrderHom.uliftMap = t := by
  ext ⟨i⟩ : 2
  exact (congrArg (fun e => markLast t (ULift.up e)) (Fin.succAbove_last_apply i)).trans
    (markLast_castSucc t i)

end Mark

section Transfer

variable {C : QCat.{u + 1}} {ι : Type w} {m : ι → Spaces C} {m' : Spaces C}
  (T : BottomTransfer m m') {i₀ : ι} {L : SSet.{u + 1}}

/-- A family of maps to the ∞-category of local systems can take a new bottom on the part that
`τ` takes to `0`. -/
abbrev IsBottomedFamily (m : ι → Spaces C) (i₀ : ι) (h : ι → (L ⟶ LocalSystemCat C))
    (τ : L ⟶ Δ[1]) : Prop :=
  ∀ (d : SimplexCategoryᵒᵖ) (x : L.obj d),
    BottomTransfer.IsBottomed m i₀ (fun i => ((h i).app d x).cone) (markLast (thr.{u + 1} τ x))

/-- The map to the ∞-category of local systems with the new bottom, over a given map to spaces. -/
noncomputable def transferMap {h : ι → (L ⟶ LocalSystemCat C)} {τ : L ⟶ Δ[1]}
    (H : IsBottomedFamily m i₀ h τ) (b : L ⟶ kanComplexNerve.{u})
    (hb : ∀ (d : SimplexCategoryᵒᵖ) (x : L.obj d), (SimplicialNerve (Spaces C)).δ (Fin.last _)
      (show (SimplicialNerve (Spaces C)) _⦋d.unop.len + 1⦌ from T.functor (H d x)) =
        (inclusion C).app d (b.app d x)) : L ⟶ LocalSystemCat C where
  app d := ↾fun x => ⟨b.app d x, T.functor (H d x), hb d x, by
    change BottomTransfer.bottomObj m' (markLast (thr.{u + 1} τ x) ⟨Fin.last _⟩)
      (((h i₀).app d x).cone.obj ⟨⟨Fin.last _⟩⟩) = none
    rw [markLast_last]
    exact ((h i₀).app d x).obj_last⟩
  naturality d d' θ := by
    ext x
    have key : ∀ (σ' : ι → EnrichedFunctor SSet.{u + 1}
        (SimplicialThickening (ULift.{u + 1} (Fin (d'.unop.len + 2)))) (Spaces C))
        (t' : ULift.{u + 1} (Fin (d'.unop.len + 2)) →o Fin 2)
        (p : BottomTransfer.IsBottomed m i₀ σ' t'),
        σ' = (fun i => (SimplicialThickening.functor (succLast θ.unop).toOrderHom.uliftMap).comp
          SSet ((h i).app d x).cone) →
        t' = (markLast (thr.{u + 1} τ x)).comp (succLast θ.unop).toOrderHom.uliftMap →
        T.functor p = (SimplicialThickening.functor (succLast θ.unop).toOrderHom.uliftMap).comp SSet
          (T.functor (H d x)) := by
      rintro σ' t' p rfl rfl
      exact T.functor_comap (H d x) _ p
    refine Simplex.ext_cone (key _ _ (H d' (L.map θ x)) (funext fun i => ?_) ?_)
    · exact congrArg Simplex.cone (NatTrans.naturality_apply (h i) θ x)
    · rw [thr_map, markLast_comp]

end Transfer

section Chains

variable {D : Type u} [Category.{v} D] [SimplicialCategory D] {J : Type v} [LinearOrder J]

/-- A simplicial functor takes the chains from a vertex to itself to identities. -/
theorem sigma_of_eq (F : EnrichedFunctor SSet.{v} (SimplicialThickening J) D) {a b : J}
    (h : a = b) {d : SimplexCategoryᵒᵖ} (v : (Chains a b).obj d) :
    (⟨F.obj ⟨a⟩, F.obj ⟨b⟩, (F.map ⟨a⟩ ⟨b⟩).app d v⟩ : Σ A B : D, (sHom A B).obj d) =
      ⟨F.obj ⟨b⟩, F.obj ⟨b⟩, sId _ d⟩ := by
  subst h
  obtain rfl : v = Chains.id _ d := Chains.ext fun k => by
    rw [Chains.id_obj]
    ext z
    refine ⟨fun hz => le_antisymm ((v.obj k).le_right z hz) ((v.obj k).left_le z hz), ?_⟩
    rintro rfl
    exact (v.obj k).left
  exact congrArg (fun w => (⟨_, _, w⟩ : Σ A B : D, (sHom A B).obj d)) (map_app_id F _ d)

end Chains

section Fibre

variable {C : QCat.{u + 1}} {L : SSet.{u + 1}} {x : kanComplexNerve.{u} _⦋0⦌}

/-- The Kan complex of a vertex of spaces, as an object of the simplicial category of the Kan
complexes and `C`. -/
abbrev space (C : QCat.{u + 1}) (x : kanComplexNerve.{u} _⦋0⦌) : Spaces C :=
  some (EnrichedFunctor.obj x ⟨⟨0⟩⟩)

/-- A vertex of spaces is its Kan complex. -/
theorem inclusion_vertex (x : kanComplexNerve.{u} _⦋0⦌) :
    (inclusion C).app _ x = vertexOf (space C x) :=
  eq_vertexOf_obj ((inclusion C).app _ x)

/-- A simplex of local systems over a vertex `x` of spaces is constant at the Kan complex of `x` on
all vertices but the last. -/
theorem map_δ_last_cone {d : SimplexCategoryᵒᵖ} {y : (LocalSystemCat C).obj d}
    (hy : (proj C).app d y = kanComplexNerve.{u}.map (SimplexCategory.const d.unop ⦋0⦌ 0).op x) :
    (SimplicialNerve (Spaces C)).map (SimplexCategory.δ (Fin.last (d.unop.len + 1))).op y.cone =
      (SimplicialNerve (Spaces C)).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
        (vertexOf (space C x)) := by
  refine y.δ_last_cone.trans ?_
  rw [show y.base = _ from hy, NatTrans.naturality_apply, inclusion_vertex]

/-- A simplex of local systems over `x` takes chains that avoid the last vertex to identities. -/
theorem sigma_of_proj {d : SimplexCategoryᵒᵖ} {y : (LocalSystemCat C).obj d}
    (hy : (proj C).app d y =
      kanComplexNerve.{u}.map (SimplexCategory.const d.unop ⦋0⦌ 0).op x)
    {a b : ULift.{u + 1} (Fin (d.unop.len + 2))} (hb : b.down ≠ Fin.last _)
    {d' : SimplexCategoryᵒᵖ} (v : (Chains a b).obj d') :
    (⟨y.cone.obj ⟨a⟩, y.cone.obj ⟨b⟩, (y.cone.map ⟨a⟩ ⟨b⟩).app d' v⟩ :
      Σ A B : Spaces C, (sHom A B).obj d') =
      ⟨space C x, space C x, sId _ d'⟩ := by
  let f : ULift.{u + 1} (Fin (d.unop.len + 1)) →o ULift.{u + 1} (Fin (d.unop.len + 2)) :=
    (SimplexCategory.δ (Fin.last (d.unop.len + 1))).toOrderHom.uliftMap
  let r : ULift.{u + 1} (Fin (d.unop.len + 2)) →o ULift.{u + 1} (Fin (d.unop.len + 1)) :=
    (SimplexCategory.σ (Fin.last d.unop.len)).toOrderHom.uliftMap
  have hab : a ≤ b := SimplicialThickening.Path.le (v.obj 0)
  have hfr : ∀ c, c ≤ b → f (r c) = c := by
    rintro ⟨c⟩ hc
    obtain ⟨c, rfl⟩ := Fin.exists_castSucc_eq.2 (fun h => hb (Fin.last_le_iff.1 (h ▸ hc)))
    refine congrArg ULift.up ?_
    change (Fin.last _).succAbove ((Fin.last _).predAbove c.castSucc) = _
    rw [Fin.predAbove_last_castSucc, Fin.succAbove_last]
  refine (map_app_sigma_congr y.cone v (Chains.push f (Chains.push r v)) (hfr a hab)
    (hfr b le_rfl) fun k => ?_).symm.trans ?_
  · rw [Chains.push_obj, Chains.push_obj, Set.image_image]
    exact Set.image_congr (fun c hc => hfr c ((v.obj k).le_right c hc)) |>.trans (Set.image_id' _)
  · refine Eq.trans (congrArg (fun F : EnrichedFunctor SSet.{u + 1}
      (SimplicialThickening (ULift.{u + 1} (Fin (d.unop.len + 1)))) (Spaces C) =>
        (⟨F.obj ⟨r a⟩, F.obj ⟨r b⟩, (F.map ⟨r a⟩ ⟨r b⟩).app d' (Chains.push r v)⟩ :
          Σ A B : Spaces C, (sHom A B).obj d')) (map_δ_last_cone hy)) ?_
    exact vertexOf_sigma _ _ _
      (Chains.push (SimplexCategory.const d.unop ⦋0⦌ 0).toOrderHom.uliftMap (Chains.push r v))

/-- The last vertex of a simplex of local systems is `C`. -/
theorem sigma_last {d : SimplexCategoryᵒᵖ} (y : (LocalSystemCat C).obj d)
    {a b : ULift.{u + 1} (Fin (d.unop.len + 2))} (ha : a.down = Fin.last _)
    {d' : SimplexCategoryᵒᵖ} (v : (Chains a b).obj d') :
    (⟨y.cone.obj ⟨a⟩, y.cone.obj ⟨b⟩, (y.cone.map ⟨a⟩ ⟨b⟩).app d' v⟩ :
      Σ A B : Spaces C, (sHom A B).obj d') = ⟨none, none, sId _ d'⟩ := by
  have hab : a ≤ b := SimplicialThickening.Path.le (v.obj 0)
  obtain rfl : a = ⟨Fin.last _⟩ := ULift.ext _ _ ha
  obtain rfl : b = ⟨Fin.last _⟩ := le_antisymm (Fin.le_last b.down) hab
  refine (sigma_of_eq y.cone rfl v).trans ?_
  exact congrArg (fun Z : Spaces C => (⟨Z, Z, sId Z d'⟩ : Σ A B : Spaces C, (sHom A B).obj d'))
    y.obj_last

/-- The simplex of local systems under a simplex of the fibre over `x` lies over `x`. -/
theorem proj_fst_app (u : L ⟶ fiber (proj C) x) {d : SimplexCategoryᵒᵖ} (z : L.obj d) :
    (proj C).app d ((u ≫ pullback.fst _ _).app d z) =
      kanComplexNerve.{u}.map (SimplexCategory.const d.unop ⦋0⦌ 0).op x := by
  have h : (u ≫ pullback.fst _ _) ≫ proj C = SSet.const x := by
    rw [Category.assoc, pullback.condition, comp_const, comp_const]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h d) z

/-- One map to the fibre over `x` can take a new bottom. -/
theorem isBottomedFamily_fibre (u : L ⟶ fiber (proj C) x) (τ : L ⟶ Δ[1]) :
    IsBottomedFamily (fun _ : PUnit.{1} => space C x) ⟨⟩
      (fun _ => u ≫ pullback.fst _ _) τ := fun d z =>
  ⟨fun _ a b d' v _ hb => sigma_of_proj (proj_fst_app u z) (fun h => by
    obtain rfl : b = ⟨Fin.last _⟩ := ULift.ext _ _ h
    rw [markLast_last] at hb
    exact one_ne_zero hb) v, fun _ _ _ _ _ _ _ => rfl⟩

end Fibre

section Edge

variable {D : Type u} [Category.{v} D] [SimplicialCategory D] {m' m : D} (g : m' ⟶ m)

/-- The marking of the vertices of an edge by themselves. -/
def idMark : ULift.{v} (Fin 2) →o Fin 2 := ⟨ULift.down, fun _ _ h => h⟩

/-- The degenerate edge at `m` can take a new bottom. -/
theorem isBottomed_degenerate (m : D) :
    BottomTransfer.IsBottomed (fun _ : PUnit.{1} => m) ⟨⟩
      (fun _ => (SimplicialNerve D).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (vertexOf m))
      idMark :=
  ⟨fun _ _ _ _ v _ _ => vertexOf_sigma m _ _
    (Chains.push (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).toOrderHom.uliftMap v),
    fun _ _ _ _ _ _ _ => rfl⟩

/-- The edge of a morphism in the coherent nerve. -/
noncomputable def edgeOf : (SimplicialNerve D) _⦋1⦌ :=
  (BottomTransfer.precomp g).functor (isBottomed_degenerate m)

/-- The edge of a morphism starts at its source and ends at its target. -/
theorem δ_edgeOf : (SimplicialNerve D).δ 1 (edgeOf g) = vertexOf m' ∧
    (SimplicialNerve D).δ 0 (edgeOf g) = vertexOf m := by
  constructor
  · refine ((BottomTransfer.precomp g).functor_comap (isBottomed_degenerate _)
      (SimplexCategory.δ 1).toOrderHom.uliftMap ((isBottomed_degenerate _).comap _)).symm.trans ?_
    refine (BottomTransfer.functor_of_zero (n := 0) _ _ fun a => ?_).trans ?_
    · obtain ⟨a⟩ := a
      fin_cases a
      rfl
    · rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from
        SimplexCategory.isTerminalZero.hom_ext _ _]
      exact ConcreteCategory.congr_hom ((SimplicialNerve D).map_id (op ⦋0⦌)) _
  · refine ((BottomTransfer.precomp g).functor_comap (isBottomed_degenerate _)
      (SimplexCategory.δ 0).toOrderHom.uliftMap ((isBottomed_degenerate _).comap _)).symm.trans ?_
    refine (BottomTransfer.functor_of_one _ _ fun a => ?_).trans ?_
    · obtain ⟨a⟩ := a
      fin_cases a
      rfl
    · change (SimplicialNerve D).map (SimplexCategory.δ 0).op
        ((SimplicialNerve D).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op _) = _
      rw [← Functor.map_comp_apply, ← op_comp,
        show SimplexCategory.δ (n := 0) 0 ≫ SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = 𝟙 _ from
          SimplexCategory.isTerminalZero.hom_ext _ _]
      exact ConcreteCategory.congr_hom ((SimplicialNerve D).map_id (op ⦋0⦌)) _

/-- The edge of a morphism takes the chains between its vertices to the morphism. -/
theorem edgeOf_sigma {a b : ULift.{v} (Fin 2)} (ha : a.down = 0) (hb : b.down = 1)
    {d : SimplexCategoryᵒᵖ} (v : (Chains a b).obj d) :
    (⟨(edgeOf g).obj ⟨a⟩, (edgeOf g).obj ⟨b⟩, ((edgeOf g).map ⟨a⟩ ⟨b⟩).app d v⟩ :
      Σ A B : D, (sHom A B).obj d) = ⟨m', m, constSimplex g d⟩ := by
  refine ((BottomTransfer.precomp g).functor_sigma (isBottomed_degenerate m) a b
    (ha.le.trans (Fin.zero_le _)) v).trans
      (((BottomTransfer.precomp g).sigma_bottomApp_zero_one ha hb _ _ _).trans ?_)
  refine congrArg (fun z => (⟨m', m, z⟩ : Σ A B : D, (sHom A B).obj d)) ?_
  refine Eq.trans (congrArg (sComp _) ?_) (sComp_id _)
  exact eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj ((mk_sCast _ _ _).trans
    (vertexOf_sigma m _ _
      (Chains.push (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).toOrderHom.uliftMap v)))).2)).2

end Edge

section Restrict

variable {C : QCat.{u + 1}} {x t : kanComplexNerve.{u} _⦋0⦌}
  (g : kanComplexNerveObj t ⟶ kanComplexNerveObj x)

/-- A map of Kan complexes as a morphism of the simplicial category of the Kan complexes and `C`. -/
abbrev spaceMap (C : QCat.{u + 1}) : space C t ⟶ space C x :=
  InducedCategory.homMk (uliftFunctor.{u + 1}.map g)

/-- The edge of spaces of a map of Kan complexes. -/
noncomputable def restrictEdge : kanComplexNerve.{u} _⦋1⦌ :=
  edgeOf (ObjectProperty.homMk g :
    EnrichedFunctor.obj t ⟨⟨0⟩⟩ ⟶ EnrichedFunctor.obj x ⟨⟨0⟩⟩)

/-- The edge of `g` starts at `t` and ends at `x`. -/
theorem δ_restrictEdge : kanComplexNerve.{u}.δ 1 (restrictEdge g) = t ∧
    kanComplexNerve.{u}.δ 0 (restrictEdge g) = x :=
  ⟨(δ_edgeOf _).1.trans (eq_vertexOf_obj t).symm, (δ_edgeOf _).2.trans (eq_vertexOf_obj x).symm⟩

/-- A constant simplex of maps of Kan complexes, in the next universe. -/
theorem raise_constSimplex (d : SimplexCategoryᵒᵖ) :
    raise (constSimplex g d) = constSimplex (spaceMap g C) d := by
  refine Functor.functorHom_ext fun n φ => ?_
  rfl

/-- The edge of spaces of `g` is the edge of `g` in the nerve with `C`. -/
theorem inclusion_restrictEdge :
    (inclusion C).app _ (restrictEdge g) = edgeOf (spaceMap g C) := by
  refine enrichedFunctor_ext_of_sigma fun ⟨⟨a⟩⟩ ⟨⟨b⟩⟩ d v => ?_
  have hab : ULift.up.{u + 1} a ≤ ⟨b⟩ := SimplicialThickening.Path.le (v.obj 0)
  fin_cases a <;> fin_cases b
  · exact (sigma_of_eq _ rfl v).trans (sigma_of_eq (edgeOf (spaceMap g C)) rfl v).symm
  · refine Eq.trans ?_ (edgeOf_sigma (spaceMap g C) rfl rfl v).symm
    rw [← raise_constSimplex]
    exact congrArg (fun s : Σ A B : ObjectProperty.FullSubcategory KanComplex.{u},
      (sHom A B).obj d => (⟨some s.1, some s.2.1, raise s.2.2⟩ :
        Σ A B : Spaces C, (sHom A B).obj d)) (edgeOf_sigma _ rfl rfl (v ⋙ path 0 1))
  · exact absurd hab (by decide)
  · exact (sigma_of_eq _ rfl v).trans (sigma_of_eq (edgeOf (spaceMap g C)) rfl v).symm

/-- The restriction of a simplex of the fibre over `x` along `g` lies over the edge of `g`. -/
theorem δ_last_functor_precomp (d : SimplexCategoryᵒᵖ) (z : (fiber (proj C) x ⊗ Δ[1]).obj d) :
    (SimplicialNerve (Spaces C)).δ (Fin.last _)
      (show (SimplicialNerve (Spaces C)) _⦋d.unop.len + 1⦌ from
        (BottomTransfer.precomp (spaceMap g C)).functor
          (isBottomedFamily_fibre (fst _ _) (snd _ _) d z)) =
      (inclusion C).app d ((snd _ _ ≫ SSet.yonedaEquiv.symm (restrictEdge g)).app d z) := by
  refine ((BottomTransfer.precomp (spaceMap g C)).functor_comap
    (isBottomedFamily_fibre (fst _ _) (snd _ _) d z)
    (SimplexCategory.δ (Fin.last (d.unop.len + 1))).toOrderHom.uliftMap
      ((isBottomedFamily_fibre (fst _ _) (snd _ _) d z).comap _)).symm.trans ?_
  refine Eq.trans ?_ (NatTrans.naturality_apply (inclusion C) (stdSimplex.objEquiv z.2).op
    (restrictEdge g)).symm
  rw [inclusion_restrictEdge]
  refine Eq.trans ?_ ((BottomTransfer.precomp (spaceMap g C)).functor_comap
    (isBottomed_degenerate _) (stdSimplex.objEquiv z.2).toOrderHom.uliftMap
      ((isBottomed_degenerate _).comap _))
  refine BottomTransfer.functor_congr _ _ _ (funext fun _ => ?_) (markLast_comp_δ _)
  refine (map_δ_last_cone (proj_fst_app (fst _ _) z)).trans ?_
  change _ = (SimplicialNerve (Spaces C)).map (stdSimplex.objEquiv z.2).op
    ((SimplicialNerve (Spaces C)).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op _)
  rw [← Functor.map_comp_apply, ← op_comp]
  rfl

/-- The homotopy from the restriction of local systems along `g` to the identity. -/
noncomputable def restrictHomotopy : fiber (proj C) x ⊗ Δ[1] ⟶ LocalSystemCat C :=
  transferMap (BottomTransfer.precomp (spaceMap g C)) (isBottomedFamily_fibre (fst _ _) (snd _ _))
    (snd _ _ ≫ SSet.yonedaEquiv.symm (restrictEdge g)) (δ_last_functor_precomp g)

/-- The homotopy of the restriction lies over the edge of `g`. -/
theorem restrictHomotopy_over : restrictHomotopy (C := C) g ≫ proj C =
    snd _ _ ≫ SSet.yonedaEquiv.symm (restrictEdge g) :=
  rfl

/-- The components of the homotopy of the restriction are Cartesian. -/
theorem isCartesianEdge_restrictHomotopy (c : (fiber (proj C) x) _⦋0⦌) :
    IsCartesianEdge (proj C)
      (SSet.yonedaEquiv (lift (SSet.const c) (𝟙 Δ[1]) ≫ restrictHomotopy g)) := by
  apply isCartesianEdge_proj
  let z : (fiber (proj C) x ⊗ Δ[1]).obj (op ⦋1⦌) :=
    (lift (SSet.const c) (𝟙 Δ[1])).app _ (stdSimplex.objEquiv.symm (𝟙 _))
  let H := isBottomedFamily_fibre (C := C) (fst _ _) (snd (fiber (proj C) x) Δ[1]) (op ⦋1⦌) z
  let v : (Chains (ULift.up.{u + 1} (0 : Fin 3)) (ULift.up 2)).obj (op ⦋1⦌) :=
    ComposableArrows.mk₁ shortToLong.{u + 1}
  have h0 : markLast (thr.{u + 1} (snd (fiber (proj C) x) Δ[1]) z) ⟨0⟩ = 0 := markLast_castSucc _ 0
  have h2 : markLast (thr.{u + 1} (snd (fiber (proj C) x) Δ[1]) z) ⟨2⟩ = 1 := markLast_last _
  refine nonempty_invStruct_of_sigma_eq (((BottomTransfer.precomp (spaceMap g C)).functor_sigma H
    ⟨0⟩ ⟨2⟩ (by rw [h0]; exact Fin.zero_le _) v).trans
      ((BottomTransfer.precomp (spaceMap g C)).sigma_bottomApp_zero_one h0 h2 _ _ _)).symm ?_
  change Nonempty (Edge.mk' (sComp (constSimplex (spaceMap g C) (op ⦋1⦌))
    (H.leg h0 h2 v ⟨⟩))).InvStruct
  rw [← map_constSimplex (spaceMap g C) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op]
  refine nonempty_invStruct_sComp_left _ _ ?_
  refine nonempty_invStruct_of_sigma_eq (mk_sCast _ _ _).symm ?_
  let θ : ⦋1⦌ ⟶ ⦋0⦌ := SimplexCategory.const ⦋1⦌ ⦋0⦌ 0
  let c' : (LocalSystemCat C) _⦋0⦌ := (pullback.fst (proj C) (SSet.const x)).app _ c
  let r := (succLast θ).toOrderHom.uliftMap.{0, 0, u + 1, u + 1}
  have hσ : ((fst _ _ ≫ pullback.fst (proj C) (SSet.const x)).app (op ⦋1⦌) z).cone =
      (SimplicialThickening.functor r).comp SSet c'.cone :=
    congrArg Simplex.cone
      (NatTrans.naturality_apply (pullback.fst (proj C) (SSet.const x)) θ.op c)
  refine nonempty_invStruct_of_sigma_eq (congrArg (fun F : EnrichedFunctor SSet.{u + 1}
    (SimplicialThickening (ULift.{u + 1} (Fin 3))) (Spaces C) =>
      (⟨F.obj ⟨⟨0⟩⟩, F.obj ⟨⟨2⟩⟩, (F.map ⟨⟨0⟩⟩ ⟨⟨2⟩⟩).app (op ⦋1⦌) v⟩ :
        Σ A B : Spaces C, (sHom A B) _⦋1⦌)) hσ).symm ?_
  change Nonempty (Edge.mk' ((c'.cone.map ⟨r ⟨0⟩⟩ ⟨r ⟨2⟩⟩).app (op ⦋1⦌)
    (Chains.push r v))).InvStruct
  have hr : r ⟨0⟩ ≤ r ⟨2⟩ := r.monotone (Fin.zero_le _)
  have hcov : ∀ y, r ⟨0⟩ < y → r ⟨2⟩ ≤ y := fun y hy => by
    obtain ⟨y⟩ := y
    fin_cases y
    · exact absurd hy (not_lt_of_ge (Fin.zero_le _))
    · exact Fin.le_last _
  rw [Chains.eq_edge hr hcov (Chains.push r v)]
  exact ⟨(Edge.InvStruct.invStructId ((c'.cone.map ⟨r ⟨0⟩⟩ ⟨r ⟨2⟩⟩).app (op ⦋0⦌)
    (Chains.edge _ _ hr (op ⦋0⦌)))).ofEq (SSet.σ_naturality_apply
      (c'.cone.map ⟨r ⟨0⟩⟩ ⟨r ⟨2⟩⟩) 0 (Chains.edge _ _ hr (op ⦋0⦌))).symm⟩

/-- The restriction of local systems along `g`. -/
noncomputable def restrictFibre : fiber (proj C) x ⟶ fiber (proj C) t :=
  pullback.lift (ι₀ ≫ restrictHomotopy g) (stdSimplex.isTerminalObj₀.from _) (by
    rw [Category.assoc, restrictHomotopy_over, comp_const, ι₀_snd_yonedaEquiv_symm,
      (δ_restrictEdge g).1])

/-- At the other end, the homotopy of the restriction is the identity. -/
theorem ι₁_restrictHomotopy : ι₁ ≫ restrictHomotopy (C := C) g = pullback.fst _ _ := by
  ext d z
  refine Simplex.ext_cone (BottomTransfer.functor_of_one (BottomTransfer.precomp (spaceMap g C))
    (isBottomedFamily_fibre (fst _ _) (snd _ _) d (ι₁.app d z)) ?_)
  rintro ⟨a⟩
  induction a using Fin.lastCases with
  | last => exact markLast_last _
  | cast a => exact markLast_castSucc _ a

/-- The restriction of local systems along `g` is the pullback along the edge of `g`. -/
theorem isCartesianPull_restrictHomotopy [InnerFibration (proj C)] :
    IsCartesianPull (q := proj C) ⟨restrictEdge g, (δ_restrictEdge g).1, (δ_restrictEdge g).2⟩
      (ObjectProperty.homMk (restrictFibre g)) (restrictHomotopy g) :=
  ⟨restrictHomotopy_over g, (pullback.lift_fst _ _ _).symm, ι₁_restrictHomotopy g,
    isCartesianEdge_restrictHomotopy g⟩

end Restrict

end ComplementaryLemmas.LocalSystemFibre
