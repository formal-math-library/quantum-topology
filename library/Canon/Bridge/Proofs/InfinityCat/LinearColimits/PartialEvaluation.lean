import Canon.Bridge.Proofs.InfinityCat.LinearColimits.RestrictionColimits
import Canon.Lemmas.InfinityCat.Generation.LegImages
import Canon.Lemmas.InfinityCat.Monadicity.Transfer
import Canon.Lemmas.InfinityCat.Proofs.FreeFunctorsPrecomposition
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues

/-!
# Balanced functors evaluated at one object of the second variable

For an object `n` of the second variable of a bar construction `M ×_A N`, a map `s` of `M` into
the objects over `[0]` with ends `(b, n)` sends a balanced functor `G` to the functor
`b ↦ G (b, n)`, which preserves small colimits.  The functor so obtained on balanced functors
preserves small colimits, and for `n` in a set generating `N` under small colimits the family is
jointly conservative: on `N` this is detection on generators, and every object has a coCartesian
edge, inverted by balanced functors, to one over `[0]`.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, proof of
Theorem 4.7.

## Main results

* `InfinityCat.funQCatPre_mem_cocontinuous_of_balanced`: the values preserve small colimits.
* `InfinityCat.preservesSmallColimits_fullQCatMap_balanced`: restriction preserves small colimits.
* `InfinityCat.isInvertibleEdge_balancedFunctors_of_generators`: joint conservativity.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- A set whose small colimit closure is everything generates under small colimits. -/
theorem generatesUnderColimits_of_smallColimitClosure {D : SSet.{u}} [Quasicategory D]
    {S : Set (D _⦋0⦌)} (hS : ∀ x, x ∈ Generation.smallColimitClosure.{w} D S) :
    GeneratesUnderColimits (fun K : SSet.{u} => ∀ n, Small.{w} (K.obj n)) S :=
  fun P hPS hcol hinv x => hS x {x | P x} hPS (fun e he ha => hinv e he ha)
    fun K hK p c hp hc => hcol K (coconeCylinder c) (coconeApex c) hK
      (isColimitCocone_of_sset hc) fun k => by
        rw [ι₀_coconeCylinder]
        exact hp k

variable {A M N E : SSet.{u}} [Quasicategory E] {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {l : N ⟶ A}
  [Quasicategory (tensoredUnderlying p r : SSet.{u})]
  [Quasicategory (tensoredUnderlying p l : SSet.{u})]

omit [Quasicategory (tensoredUnderlying p r : SSet.{u})]
  [Quasicategory (tensoredUnderlying p l : SSet.{u})] in
/-- A balanced functor preserves small colimits after a map to the objects over `[0]` whose ends
are those of a map that every functor preserving colimits in each variable turns into one
preserving colimits. -/
theorem IsBalancedCocontinuous.preservesSmallColimits_comp {D : SSet.{u}} [Quasicategory D]
    (hE : ∀ (T : SSet.{u}) (_ : ∀ n, Small.{w} (T.obj n)), HasColimitsOfShape T E)
    {F : pullback r l ⟶ E} (hF : IsBalancedCocontinuous.{w} p r l F)
    {t : D ⟶ (fibre (barToBase p r l) (NDelta.pt fun _ => ⦋0⦌) : SSet.{u})}
    {g : D ⟶ (tensoredUnderlying p r : SSet.{u}) ⊗ (tensoredUnderlying p l : SSet.{u})}
    (ht : AreNaturallyEquivalent (t ≫ barEnds p r l) g)
    (hg : ∀ H, PreservesColimitsInEachVariable.{w} H →
      SSet.PreservesSmallColimits.{w} (g ≫ (H : _ ⟶ E))) :
    SSet.PreservesSmallColimits.{w}
      (t ≫ (fibre (barToBase p r l) (NDelta.pt fun _ => ⦋0⦌)).ι ≫ F) := by
  obtain ⟨-, H, hH, heq⟩ := hF
  refine preservesSmallColimits_of_areNaturallyEquivalent hE (hg H hH) ?_
  have e : AreNaturallyEquivalent (t ≫ barEnds p r l ≫ H) (g ≫ H) := by
    simpa only [Category.assoc] using ht.comp_right H
  exact ((heq.comp_left t).trans_of_quasicategory e).symm_of_quasicategory

omit [Quasicategory (tensoredUnderlying p l : SSet.{u})] in
/-- **The value of a balanced functor at an object of the second variable preserves small
colimits.** -/
theorem funQCatPre_mem_cocontinuous_of_balanced [hD : Quasicategory (pullback r l)]
    (hE : ∀ (T : SSet.{u}) (_ : ∀ n, Small.{w} (T.obj n)), HasColimitsOfShape T E)
    {n : (tensoredUnderlying p l : SSet.{u}) _⦋0⦌}
    {s : (tensoredUnderlying p r : SSet.{u}) ⟶
      (fibre (barToBase p r l) (NDelta.pt fun _ => ⦋0⦌) : SSet.{u})}
    (hs : AreNaturallyEquivalent (s ≫ barEnds p r l) (lift (𝟙 _) (SSet.const n)))
    {g : (funQCat (pullback r l) ⟨E, inferInstance⟩).obj _⦋0⦌}
    (hg : IsBalancedCocontinuous.{w} p r l ((homVertexEquiv (pullback r l) E).symm g)) :
    (funQCatPre ⟨E, inferInstance⟩ (ObjectProperty.homMk
        (s ≫ (fibre (barToBase p r l) (NDelta.pt fun _ => ⦋0⦌)).ι) :
      (⟨(tensoredUnderlying p r : SSet.{u}), inferInstance⟩ : SSet.QCat.{u}) ⟶
        ⟨_, hD⟩)).hom.app _ g ∈
      (cocontinuousFunctors.{w} (tensoredUnderlying p r : SSet.{u}) E).obj (op ⦋0⦌) := by
  refine (mem_cocontinuousFunctors_iff _).2 ?_
  convert hg.preservesSmallColimits_comp hE hs fun H hH => hH.1 n
  refine (Equiv.symm_apply_eq _).2 ?_
  exact congrArg (((MonoidalClosed.pre _).app E).app _)
    ((homVertexEquiv (pullback r l) E).apply_symm_apply g).symm

omit [Quasicategory E] in
/-- **Restriction of balanced functors to a full subcategory of functors preserves small
colimits**, as colimits of balanced functors are computed object by object. -/
theorem preservesSmallColimits_fullQCatMap_balanced {E : SSet.QCat.{u}}
    [hD : Quasicategory (pullback r l)] (hbar : IsCoCartesianFibration (barToBase p r l))
    (hends : IsEquivalence (barEnds p r l))
    (hE : ∀ (T : SSet.{u}) (_ : ∀ n, Small.{w} (T.obj n)), HasColimitsOfShape T E.obj)
    {B : SSet.QCat.{u}} (σ : B ⟶ (⟨_, hD⟩ : SSet.QCat.{u}))
    {SB : Set ((funQCat B.obj E).obj _⦋0⦌)}
    (hσ : ∀ g ∈ {g | IsBalancedCocontinuous.{w} p r l
      ((homVertexEquiv (pullback r l) E.obj).symm g)}, (funQCatPre E σ).hom.app _ g ∈ SB) :
    SSet.PreservesSmallColimits.{w} (fullQCatMap (funQCatPre E σ) hσ).hom := by
  have := E.property
  have : Quasicategory (funQCat B.obj E).obj := (funQCat B.obj E).property
  have : Quasicategory (fullQCat (funQCat B.obj E) SB).obj :=
    (fullQCat (funQCat B.obj E) SB).property
  refine (@preservesSmallColimits_iff _ _ (fullQCat (funQCat _ E) _).property
    (fullQCat (funQCat B.obj E) SB).property _).2 fun K hK => preservesColimitsOfShape_of_exists _
    fun d => ?_
  obtain ⟨h, x, hd, hh, hev⟩ := exists_isColimitCocone_balancedFunctors hbar hends hE hK d
  refine ⟨h, x, hd, hh, isColimitCocone_of_comp_fullSubcomplex_ι _ _
    (isColimitCocone_of_evalAt (ι₁_comp_comp_eq_const _ (ι₁_comp_comp_eq_const _ hh.1))
      fun b => ?_)⟩
  have e : ((fullQCatMap (funQCatPre E σ) hσ).hom ≫ (fullSubcomplex _ SB).ι) ≫
      SSet.evalAt E.obj b =
        (balancedFunctors.{w} p r l E.obj).ι ≫ SSet.evalAt E.obj (σ.hom.app _ b) :=
    (congrArg (· ≫ _) (fullQCatMap_ι _ hσ)).trans ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (pre_app_comp_evalAt σ.hom E.obj b)))
  convert hev (σ.hom.app _ b) using 1
  · refine Eq.trans ?_ ((congrArg (h ≫ ·) e).trans (Category.assoc _ _ _).symm)
    rfl
  · exact congrArg (fun φ => φ.app _ x) e

omit [Quasicategory (tensoredUnderlying p r : SSet.{u})]
  [Quasicategory (tensoredUnderlying p l : SSet.{u})] in
/-- Balanced functors detect invertibility at one end of an edge they invert by the other. -/
theorem isInvertibleEdge_evalAt_of_edge {k k' : (pullback r l) _⦋0⦌} (c : Edge k k')
    (hc : ∀ F : ((ihom (pullback r l)).obj E) _⦋0⦌,
      IsBalancedCocontinuous.{w} p r l ((homVertexEquiv _ E).symm F) →
        IsInvertibleEdge (Edge.mk' ((homOfVertex F).app _ c.edge)))
    {x y : (balancedFunctors.{w} p r l E : SSet.{u}) _⦋0⦌} (e : Edge x y) :
    IsInvertibleEdge (e.map ((balancedFunctors.{w} p r l E).ι ≫ SSet.evalAt E k)) ↔
      IsInvertibleEdge (e.map ((balancedFunctors.{w} p r l E).ι ≫ SSet.evalAt E k')) :=
  have h : AreNaturallyEquivalent ((balancedFunctors.{w} p r l E).ι ≫ SSet.evalAt E k)
      ((balancedFunctors.{w} p r l E).ι ≫ SSet.evalAt E k') :=
    areNaturallyEquivalent_evalAt c hc
  isInvertibleEdge_map_iff_of_areNaturallyEquivalent h e

variable (hbar : IsCoCartesianFibration (barToBase p r l)) (hends : IsEquivalence (barEnds p r l))
  (hE : ∀ (T : SSet.{u}) (_ : ∀ n, Small.{w} (T.obj n)), HasColimitsOfShape T E)
  {S : Set ((tensoredUnderlying p l : SSet.{u}) _⦋0⦌)}
  (hS : GeneratesUnderColimits (fun K : SSet.{u} => ∀ n, Small.{w} (K.obj n)) S)
  {s : S → ((tensoredUnderlying p r : SSet.{u}) ⟶
    (fibre (barToBase p r l) (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}))}
  (hs : ∀ n : S, AreNaturallyEquivalent (s n ≫ barEnds p r l) (lift (𝟙 _) (SSet.const n.1)))

include hbar hends hE hS hs

omit [Quasicategory (tensoredUnderlying p r : SSet.{u})] in
/-- **The values at the objects of a generating set of the second variable are jointly
conservative** on balanced functors. -/
theorem isInvertibleEdge_balancedFunctors_of_generators
    {x y : (balancedFunctors.{w} p r l E : SSet.{u}) _⦋0⦌} (e : Edge x y)
    (he : ∀ (n : S) (b : (tensoredUnderlying p r : SSet.{u}) _⦋0⦌),
      IsInvertibleEdge (e.map ((balancedFunctors.{w} p r l E).ι ≫ SSet.evalAt E
        ((s n ≫ (fibre (barToBase p r l) (NDelta.pt fun _ => ⦋0⦌)).ι).app _ b)))) :
    IsInvertibleEdge e := by
  obtain ⟨hFq, -, i, hi, hi'⟩ := hends
  let ι := (fibre (barToBase p r l) (NDelta.pt fun _ => ⦋0⦌)).ι
  -- balanced functors invert the invertible edges over `[0]`
  have move {v v' : (fibre (barToBase p r l) (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) _⦋0⦌}
      {c : Edge v v'} (hc : IsInvertibleEdge c) :
      IsInvertibleEdge (e.map ((balancedFunctors.{w} p r l E).ι ≫ SSet.evalAt E v.1)) ↔
        IsInvertibleEdge (e.map ((balancedFunctors.{w} p r l E).ι ≫ SSet.evalAt E v'.1)) :=
    isInvertibleEdge_evalAt_of_edge (c.map ι) (fun F _ =>
      isInvertibleEdge_of_edge_eq (f := (c.map ι).map (homOfVertex F)) rfl
        ((hc.map ι).map _)) e
  -- the sections through the inverse of the ends
  let τ (b : (tensoredUnderlying p r : SSet.{u}) _⦋0⦌) :
      (tensoredUnderlying p l : SSet.{u}) ⟶ pullback r l :=
    (lift (SSet.const b) (𝟙 _) ≫ i) ≫ ι
  have mem (b : (tensoredUnderlying p r : SSet.{u}) _⦋0⦌)
      (z : (balancedFunctors.{w} p r l E : SSet.{u}) _⦋0⦌) :
      ((MonoidalClosed.pre (τ b)).app E).app _ z.1 ∈
        (cocontinuousFunctors.{w} (tensoredUnderlying p l : SSet.{u}) E).obj (op ⦋0⦌) := by
    refine (mem_cocontinuousFunctors_iff _).2 ?_
    have hz : IsBalancedCocontinuous.{w} p r l ((homVertexEquiv (pullback r l) E).symm z.1) :=
      (vertex_mem_fullSubcomplex_iff _).1 z.2
    convert hz.preservesSmallColimits_comp hE (t := lift (SSet.const b) (𝟙 _) ≫ i)
      (g := lift (SSet.const b) (𝟙 _)) ?_ fun H hH => hH.2 b
    · rw [Equiv.symm_apply_eq]
      exact congrArg (((MonoidalClosed.pre _).app E).app _)
        ((homVertexEquiv (pullback r l) E).apply_symm_apply z.1).symm
    · simpa only [Category.assoc, Category.comp_id] using
        hi'.comp_left (lift (SSet.const b) (𝟙 (tensoredUnderlying p l : SSet.{u})))
  let φ (b : (tensoredUnderlying p r : SSet.{u}) _⦋0⦌) :
      (balancedFunctors.{w} p r l E : SSet.{u}) ⟶
        (cocontinuousFunctors.{w} (tensoredUnderlying p l : SSet.{u}) E : SSet.{u}) :=
    Subcomplex.lift ((balancedFunctors.{w} p r l E).ι ≫ (MonoidalClosed.pre (τ b)).app E)
      (range_le_fullSubcomplex _ fun z => (vertex_mem_fullSubcomplex_iff _).1 (mem b z))
  have hφ (b : (tensoredUnderlying p r : SSet.{u}) _⦋0⦌)
      (n : (tensoredUnderlying p l : SSet.{u}) _⦋0⦌) :
      φ b ≫ (cocontinuousFunctors.{w} _ E).ι ≫ SSet.evalAt E n =
        (balancedFunctors.{w} p r l E).ι ≫ SSet.evalAt E ((τ b).app _ n) := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (Subcomplex.lift_ι _ _)).trans ?_)
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (SSet.pre_app_comp_evalAt (τ b) E n))
  -- every object over `[0]`
  have hzero : ∀ v : (fibre (barToBase p r l) (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) _⦋0⦌,
      IsInvertibleEdge (e.map ((balancedFunctors.{w} p r l E).ι ≫ SSet.evalAt E v.1)) := by
    intro v
    obtain ⟨c, hc⟩ := hi.exists_edge v
    refine (move hc).2 ?_
    let b := ((barEnds p r l).app _ v).1
    let n := ((barEnds p r l).app _ v).2
    have hb : IsInvertibleEdge (e.map (φ b)) := by
      refine isInvertibleEdge_of_edge_eq (f := Edge.mk' (e.map (φ b)).edge) rfl
        (hS.isInvertibleEdge_of_evalAt _ fun m hm => ?_)
      obtain ⟨c₁, hc₁⟩ := (hs ⟨m, hm⟩).exists_edge b
      obtain ⟨c₂, hc₂⟩ := hi.exists_edge ((s ⟨m, hm⟩).app _ b)
      have h₂ := (move (hc₁.map i)).1 ((move hc₂).1 (he ⟨m, hm⟩ b))
      have hb' : ((lift (SSet.const b) (𝟙 (tensoredUnderlying p l : SSet.{u}))).app _ m) =
          (lift (𝟙 (tensoredUnderlying p r : SSet.{u})) (SSet.const m)).app _ b :=
        Prod.ext (const_app_vertex b m) (const_app_vertex m b).symm
      refine isInvertibleEdge_of_edge_eq
        (f := e.map (φ b ≫ (cocontinuousFunctors.{w} _ E).ι ≫ SSet.evalAt E m)) rfl ?_
      rw [hφ b m]
      exact (congrArg (fun k => IsInvertibleEdge (e.map ((balancedFunctors.{w} p r l E).ι ≫
        SSet.evalAt E (i.app _ k).1))) hb').mpr h₂
    have h := hb.map ((cocontinuousFunctors.{w} _ E).ι ≫ SSet.evalAt E n)
    refine isInvertibleEdge_of_edge_eq (f := (e.map (φ b)).map _) ?_ h
    have := congrArg (fun ψ => ψ.app (op ⦋1⦌) e.edge) (hφ b n)
    refine this.trans ?_
    refine congrArg (fun k => ((balancedFunctors.{w} p r l E).ι ≫
      SSet.evalAt E (i.app _ k).1).app (op ⦋1⦌) e.edge) (Prod.ext (const_app_vertex b n) rfl)
  refine isInvertibleEdge_of_edge_eq (f := Edge.mk' e.edge) rfl
    (isInvertibleEdge_fullSubcomplex_of_evalAt e.edge fun k => ?_)
  obtain ⟨k', hk', c, hc⟩ := exists_coCartesianEdge_to_zero hbar k
  exact (isInvertibleEdge_iff_edge (e.map ((balancedFunctors.{w} p r l E).ι ≫ SSet.evalAt E k))).1
    ((isInvertibleEdge_evalAt_of_edge c
      (fun F hF => isInvertibleEdge_app_of_mem_balancedFunctors hF hc) e).2 (hzero ⟨k', hk'⟩))

omit [Quasicategory (tensoredUnderlying p r : SSet.{u})] in
/-- **The restrictions along the objects of a generating set of the second variable are jointly
conservative.** -/
theorem isInvertibleEdge_balancedFunctors_of_pre
    {x y : (balancedFunctors.{w} p r l E : SSet.{u}) _⦋0⦌} (e : Edge x y)
    (he : ∀ n : S, IsInvertibleEdge (e.map ((balancedFunctors.{w} p r l E).ι ≫
      (MonoidalClosed.pre (s n ≫ (fibre (barToBase p r l) (NDelta.pt fun _ => ⦋0⦌)).ι)).app E))) :
    IsInvertibleEdge e :=
  isInvertibleEdge_balancedFunctors_of_generators hbar hends hE hS hs e fun n b => by
    rw [← pre_app_comp_evalAt, ← Category.assoc]
    exact (he n).map (SSet.evalAt E b)

end InfinityCat
