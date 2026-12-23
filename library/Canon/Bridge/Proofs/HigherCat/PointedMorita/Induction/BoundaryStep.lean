import Canon.Bridge.Proofs.HigherCat.PointedMorita.Induction.BoundaryLevels
import Canon.Lemmas.HigherCat.Suspension

/-!
# The pullback-hom map of a restriction to a boundary

The next boundary of a stage consists of the old boundary at first index `[1]` and of the two end
points of the first direction.  Families on it are the strict pullback of those on the old boundary
and the pairs of levels at first index `[0]`, along a Kan fibration, so the restriction to it is
weakly equivalent to the pullback-hom map of the old restriction.

## Main definitions

* `HigherCat.Bridge.BoundaryStage.start`, `HigherCat.Bridge.BoundaryStage.step`

## Main results

* `HigherCat.Bridge.BoundaryStage.arrowLink_restriction_step`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory HomotopicalAlgebra
open SSet.modelCategoryQuillen
open CartesianMonoidalCategory (fst snd lift)
open Canon (MultiSimplex NerveSection IsStablyCompositeLevel)

namespace HigherCat.Bridge

variable {n m : ℕ}

/-- Multi-simplices with a given first index put in front. -/
abbrev consAt (m : ℕ) (a : SimplexCategory) : MultiSimplex m ⥤ MultiSimplex (m + 1) :=
  Prod.sectR a (MultiSimplex m) ⋙ consFunctor m

/-- A map of first indices gives a map of multi-simplices. -/
def consAtMap (m : ℕ) {a b : SimplexCategory} (f : a ⟶ b) : consAt m a ⟶ consAt m b where
  app v := (consFunctor m).map ((f, 𝟙 v) : (a, v) ⟶ (b, v))
  naturality v w g := by
    refine ((consFunctor m).map_comp _ _).symm.trans ((congrArg (consFunctor m).map ?_).trans
      ((consFunctor m).map_comp _ _))
    exact Prod.ext ((Category.id_comp f).trans (Category.comp_id f).symm)
      ((Category.comp_id g).trans (Category.id_comp g).symm)

namespace BoundaryStage

/-- All directions remain and the boundary is empty. -/
def start (n : ℕ) : BoundaryStage n n where
  index := 𝟭 _
  Facet := Empty
  facetIndex := Empty.elim
  facet i := i.elim
  separates a _ _ h i := ⟨(a i).toOrderHom 0,
    congrArg (fun g => (g i).toOrderHom 0) h⟩

/-- The next stage: the first remaining direction at `[1]`, its boundary the old one and the two
end points. -/
def step (σ : BoundaryStage n (m + 1)) : BoundaryStage n m where
  index := consAt (m + 1) ⦋1⦌ ⋙ σ.index
  Facet := σ.Facet ⊕ Fin 2
  facetIndex := Sum.elim (fun i => consAt (m + 1) ⦋1⦌ ⋙ σ.facetIndex i)
    fun _ => consAt (m + 1) ⦋0⦌ ⋙ σ.index
  facet
    | .inl i => Functor.whiskerLeft _ (σ.facet i)
    | .inr e => Functor.whiskerRight (consAtMap (m + 1) (SimplexCategory.const ⦋0⦌ ⦋1⦌ e)) σ.index
  separates a f f' h i :=
    σ.separates a ((consAt (m + 1) ⦋1⦌).map f) ((consAt (m + 1) ⦋1⦌).map f') h i.succ

variable (σ : BoundaryStage n (m + 1)) (F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u})

/-- The inclusion of an end point of the first direction. -/
abbrev endInto (e : Fin 2) (v : MultiSimplex (m + 1)) :
    σ.index.obj ((consAt (m + 1) ⦋0⦌).obj v) ⟶ σ.index.obj ((consAt (m + 1) ⦋1⦌).obj v) :=
  σ.index.map ((consAtMap (m + 1) (SimplexCategory.const ⦋0⦌ ⦋1⦌ e)).app v)

/-- The collapse of the first direction. -/
abbrev collapseFirst (v : MultiSimplex (m + 1)) :
    (consAt (m + 1) ⦋1⦌).obj v ⟶ (consAt (m + 1) ⦋0⦌).obj v :=
  (consAtMap (m + 1) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).app v

/-- Collapsing the first direction undoes the inclusion of an end point. -/
theorem endInto_collapse (e : Fin 2) (v : MultiSimplex (m + 1)) :
    σ.endInto e v ≫ σ.index.map (collapseFirst v) = 𝟙 _ := by
  show σ.index.map _ ≫ σ.index.map _ = _
  rw [← Functor.map_comp, ← σ.index.map_id]
  refine congrArg σ.index.map ?_
  refine ((consFunctor (m + 1)).map_comp _ _).symm.trans
    ((congrArg (consFunctor (m + 1)).map ?_).trans ((consFunctor (m + 1)).map_id _))
  exact Prod.ext (SimplexCategory.hom_zero_zero _) (Category.id_comp _)

/-- Applying an end point and then the collapse changes nothing. -/
theorem collapse_app_endInto (e : Fin 2) (v : MultiSimplex (m + 1)) {k : SimplexCategoryᵒᵖ}
    (y : ((levelBase n).obj (σ.index.obj ((consAt (m + 1) ⦋0⦌).obj v))).obj k) :
    ((levelBase n).map (σ.index.map (collapseFirst v))).app k
      (((levelBase n).map (σ.endInto e v)).app k y) = y :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (((levelBase n).map_comp _ _).symm.trans
    ((congrArg (levelBase n).map (σ.endInto_collapse e v)).trans ((levelBase n).map_id _))) k) y

/-- The images of the two end points are disjoint. -/
theorem eq_of_app_endInto_eq {e e' : Fin 2} (v : MultiSimplex (m + 1)) {k : SimplexCategoryᵒᵖ}
    {y y' : ((levelBase n).obj (σ.index.obj ((consAt (m + 1) ⦋0⦌).obj v))).obj k}
    (h : ((levelBase n).map (σ.endInto e v)).app k y =
      ((levelBase n).map (σ.endInto e' v)).app k y') : e = e' ∧ y = y' := by
  obtain rfl : y = y' := by
    rw [← σ.collapse_app_endInto e v y, h, σ.collapse_app_endInto]
  refine ⟨?_, rfl⟩
  let o := (y.1.obj 0).unop
  have ho : Over.mk (o.hom ≫ (MultiSimplex.firstIndices n).map (σ.endInto e v)) =
      Over.mk (o.hom ≫ (MultiSimplex.firstIndices n).map (σ.endInto e' v)) :=
    congrArg (fun z => (z.1.obj 0).unop) h
  obtain ⟨x, hx⟩ := σ.separates o.hom
    ((consAtMap (m + 1) (SimplexCategory.const ⦋0⦌ ⦋1⦌ e)).app v)
    ((consAtMap (m + 1) (SimplexCategory.const ⦋0⦌ ⦋1⦌ e')).app v)
    (by injection ho) 0
  exact hx

/-- The old boundary inside the next one. -/
noncomputable def oldPart (v : MultiSimplex (m + 1)) :
    (σ.boundary ((consAt (m + 1) ⦋1⦌).obj v) : SSet.{0}) ⟶ (σ.step.boundary v : SSet.{0}) :=
  SSet.Subcomplex.lift (σ.boundary ((consAt (m + 1) ⦋1⦌).obj v)).ι (by
    rintro k _ ⟨⟨_, i, y, rfl⟩, rfl⟩
    exact ⟨.inl i, y, rfl⟩)

/-- The pieces of the next boundary: the old one and the two end points. -/
noncomputable abbrev pieceSource (v : MultiSimplex (m + 1)) (o : Option (Fin 2)) : SSet.{0} :=
  Option.elim o (σ.boundary ((consAt (m + 1) ⦋1⦌).obj v) : SSet.{0})
    fun _ => (levelBase n).obj (σ.index.obj ((consAt (m + 1) ⦋0⦌).obj v))

/-- The inclusions of the pieces. -/
noncomputable def piece (v : MultiSimplex (m + 1)) (o : Option (Fin 2)) :
    σ.pieceSource v o ⟶ (σ.step.boundary v : SSet.{0}) :=
  Option.rec (motive := fun o => σ.pieceSource v o ⟶ (σ.step.boundary v : SSet.{0}))
    (σ.oldPart v) (fun e => σ.step.facetMap (.inr e) v) o

/-- The pieces cover. -/
theorem exists_piece (v : MultiSimplex (m + 1)) {k : SimplexCategoryᵒᵖ}
    (z : (σ.step.boundary v : SSet.{0}).obj k) : ∃ o x, (σ.piece v o).app k x = z := by
  obtain ⟨_, i | e, y, rfl⟩ := z
  · exact ⟨none, ⟨_, i, y, rfl⟩, rfl⟩
  · exact ⟨some e, y, rfl⟩

/-- Families on the next boundary restricted to the old one. -/
noncomputable def toOldBoundary :
    σ.step.boundarySpace F ⟶ (σ.boundarySpace F).curry.obj (op ⦋1⦌) where
  app v := NerveSection.familyMap (F := F) (p := σ.step.boundaryProjection v.unop)
    (σ.oldPart v.unop) (P := σ.step.IsBoundaryLevel F) (P' := σ.IsBoundaryLevel F)
    fun _ hs i => hs (.inl i)
  naturality _ _ _ := rfl

/-- Families on the next boundary restricted to an end point. -/
noncomputable def toEndPoint (e : Fin 2) :
    σ.step.boundarySpace F ⟶ (σ.total F).curry.obj (op ⦋0⦌) where
  app v := NerveSection.familyMap (F := F) (p := σ.step.boundaryProjection v.unop)
    (σ.step.facetMap (.inr e) v.unop) (P := σ.step.IsBoundaryLevel F)
    (P' := IsStablyCompositeLevel) fun _ hs => hs (.inr e)
  naturality _ _ g := by
    refine SSet.hom_ext fun q => ?_
    refine ConcreteCategory.hom_ext _ _ fun t => Subtype.ext ?_
    refine NerveSection.ext (funext fun k => funext fun x => eq_of_heq
      (NerveSection.app_congr_heq t.1 (Prod.ext (Subtype.ext ?_) rfl)))
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (((levelBase n).map_comp _ _).symm.trans ((congrArg (levelBase n).map
        ((σ.step.facet (.inr e)).naturality g.unop)).trans ((levelBase n).map_comp _ _))).symm k) x.1

/-- The two restrictions agree. -/
theorem toOldBoundary_endpoints :
    σ.toOldBoundary F ≫ endpoints (σ.boundarySpace F) =
      lift (σ.toEndPoint F 0) (σ.toEndPoint F 1) ≫
        ((NUpleSimplicialSpace.curryMap (σ.restriction F)).app (op ⦋0⦌) ⊗ₘ
          (NUpleSimplicialSpace.curryMap (σ.restriction F)).app (op ⦋0⦌)) := by
  rw [CartesianMonoidalCategory.lift_map, CartesianMonoidalCategory.comp_lift]
  rfl

/-- The levels of the next stage are the old ones at first index `[1]`. -/
noncomputable def totalStep : σ.step.total F ⟶ (σ.total F).curry.obj (op ⦋1⦌) where
  app _ := 𝟙 _
  naturality _ _ _ := rfl

/-- The pairs of levels with an old boundary, as families on the next boundary. -/
noncomputable def toTarget : σ.step.boundarySpace F ⟶ pullbackHomTarget (σ.restriction F) :=
  hoPullbackFunctor.lift (σ.toOldBoundary_endpoints F)

/-- Restriction to the next boundary goes to the pullback-hom map. -/
theorem restriction_toTarget :
    σ.step.restriction F ≫ σ.toTarget F = σ.totalStep F ≫ pullbackHom (σ.restriction F) := by
  refine NatTrans.ext (funext fun v => ?_)
  refine Eq.trans (hoPullback.comp_lift (congrArg (fun t => t.app v) (σ.toOldBoundary_endpoints F))
    ((σ.step.restriction F).app v)) (Eq.trans ?_ (Category.id_comp _).symm)
  exact hoPullback.lift_congr _ rfl (CartesianMonoidalCategory.hom_ext _ _ rfl rfl)

/-- Families on the next boundary are the strict pullback. -/
theorem isPullback_toTarget (v : (MultiSimplex (m + 1))ᵒᵖ) :
    IsPullback ((lift (σ.toEndPoint F 0) (σ.toEndPoint F 1)).app v) ((σ.toOldBoundary F).app v)
      (((NUpleSimplicialSpace.curryMap (σ.restriction F)).app (op ⦋0⦌) ⊗ₘ
        (NUpleSimplicialSpace.curryMap (σ.restriction F)).app (op ⦋0⦌)).app v)
      ((endpoints (σ.boundarySpace F)).app v) := by
  refine isPullback_of_forall_app
    (congrArg (fun t => t.app v) (σ.toOldBoundary_endpoints F)).symm ?_ ?_
  · intro q s t h₂ h₁
    refine Subtype.ext (NerveSection.restrictBase_ext (σ.piece v.unop)
      (σ.exists_piece v.unop) fun o => ?_)
    match o with
    | none => exact congrArg Subtype.val h₁
    | some e => match e with
      | 0 => exact congrArg (fun z => z.1.1) h₂
      | 1 => exact congrArg (fun z => z.2.1) h₂
  · rintro q ⟨a₀, a₁⟩ b hab
    let a : Fin 2 → _ := ![a₀, a₁]
    have ha : ∀ (e : Fin 2),
        ((σ.restriction F).app (op ((consAt (m + 1) ⦋0⦌).obj v.unop))).app q (a e) =
          ((σ.boundarySpace F).map
            ((consAtMap (m + 1) (SimplexCategory.const ⦋0⦌ ⦋1⦌ e)).app v.unop).op).app q b :=
      Fin.forall_fin_two.2 ⟨congrArg Prod.fst hab, congrArg Prod.snd hab⟩
    have mixed : ∀ (e : Fin 2) {k} (x : (σ.boundary ((consAt (m + 1) ⦋1⦌).obj v.unop) : SSet.{0}).obj k)
        (y : ((levelBase n).obj (σ.index.obj ((consAt (m + 1) ⦋0⦌).obj v.unop))).obj k),
        x.1 = ((levelBase n).map (σ.endInto e v.unop)).app k y → ∀ z,
          HEq (b.1.app ((x, z) : (_ ⊗ _ : SSet.{0}).obj k))
            ((a e).1.app ((y, z) : (_ ⊗ SSet.stdSimplex.obj q.unop : SSet.{0}).obj k)) := by
      intro e k x y hxy z
      have hy : y ∈ (σ.boundary ((consAt (m + 1) ⦋0⦌).obj v.unop)).obj k := by
        rw [← σ.collapse_app_endInto e v.unop y, ← hxy]
        exact σ.app_mem_boundary _ x.2
      have h := congrArg (fun s => s.1.app ((⟨y, hy⟩, z) :
        ((σ.boundary ((consAt (m + 1) ⦋0⦌).obj v.unop) : SSet.{0}) ⊗
          SSet.stdSimplex.obj q.unop).obj k)) (ha e)
      have hx : x = (σ.boundaryMap ((consAtMap (m + 1)
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ e)).app v.unop)).app k ⟨y, hy⟩ := Subtype.ext hxy
      subst hx
      exact heq_of_eq h.symm
    obtain ⟨t, ht⟩ := NerveSection.exists_restrictBase_eq (σ.piece v.unop)
      (σ.exists_piece v.unop) (F := F)
      (q := σ.step.boundaryProjection v.unop) (B := SSet.stdSimplex.obj q.unop)
      (fun o => match o with
        | none => b.1
        | some e => (a e).1)
      fun o o' {k} x x' h z => match o, o', x, x', h with
        | none, none, x, x', h => by
          obtain rfl : x = x' := Subtype.ext (congrArg Subtype.val h :)
          rfl
        | none, some e, x, x', h => mixed e x x' (congrArg Subtype.val h) z
        | some e, none, x, x', h => (mixed e x' x (congrArg Subtype.val h).symm z).symm
        | some e, some e', x, x', h => by
          obtain ⟨rfl, rfl⟩ := σ.eq_of_app_endInto_eq v.unop (congrArg Subtype.val h)
          rfl
    have hfam : NerveSection.IsFamily (σ.step.IsBoundaryLevel F) t :=
      NerveSection.IsFamily.of_cover (σ.piece v.unop) (σ.exists_piece v.unop)
        (P' := fun o => match o with
          | none => σ.IsBoundaryLevel F
          | some _ => IsStablyCompositeLevel)
        (fun s hs i => match i with
          | .inl i => hs none i
          | .inr e => hs (some e))
        fun o => match o with
          | none => (ht none).symm ▸ b.2
          | some e => (ht (some e)).symm ▸ (a e).2
    exact ⟨⟨t, hfam⟩, Prod.ext (Subtype.ext (ht (some 0))) (Subtype.ext (ht (some 1))),
      Subtype.ext (ht none)⟩

variable {F} (hF : ∀ c, SSet.Quasicategory (F.obj c))

include hF

/-- The restriction to the next boundary is weakly equivalent to the pullback-hom map. -/
theorem arrowLink_restriction_step :
    ArrowLink (Arrow.mk (σ.step.restriction F)) (Arrow.mk (pullbackHom (σ.restriction F))) := by
  refine ⟨⟨σ.step.kanComplex_total hF, σ.step.kanComplex_boundarySpace hF⟩,
    ⟨fun K => σ.kanComplex_total hF _, kanComplex_pullbackHomTarget _ (σ.kanComplex_total hF)
      (σ.kanComplex_boundarySpace hF)⟩,
    Arrow.homMk (σ.totalStep F) (σ.toTarget F) (σ.restriction_toTarget F).symm,
    fun K => isWeakEquivalence_id _, fun K => ?_⟩
  have : ∀ v, Fibration ((σ.restriction F).app v) := σ.fibration_restriction hF
  have : Fibration (((NUpleSimplicialSpace.curryMap (σ.restriction F)).app (op ⦋0⦌) ⊗ₘ
      (NUpleSimplicialSpace.curryMap (σ.restriction F)).app (op ⦋0⦌)).app K) :=
    @fibration_tensorHom _ _ _ _ _ _ (this _) (this _)
  exact isWeakEquivalence_hoPullback_lift_of_isPullback (σ.isPullback_toTarget F K)

end BoundaryStage

end HigherCat.Bridge
