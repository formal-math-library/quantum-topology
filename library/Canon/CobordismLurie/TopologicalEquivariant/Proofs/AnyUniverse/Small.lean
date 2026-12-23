import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.Comparison.UliftWeakEquivalence
import Canon.CobordismLurie.AnyUniverse.Proofs.Small.Criterion
import Canon.CobordismLurie.TopologicalEquivariant.Proofs.AnyUniverse.Kan
import Canon.Lemmas.CobordismGeneral.Localisation.SmallUniverse
import Canon.Lemmas.CobordismLurie.Equivariant.Kan
import Mathlib.Logic.Small.Set

/-!
# Equivariant maps into a large space are decided on its small invariant subspaces

A small group and a small source use, in one lifting problem against the boundary of a simplex,
only a small invariant set of points of the target. So passage to singular complexes is a weak
equivalence for every target as soon as it is one for every small target.

## Main results

* `CobordismLurie.TopEq.isWeakEquivalence_singularEquivariantMap_ulift`
-/

universe w

open CategoryTheory Simplicial Opposite HigherCat

open HigherBord (ExtSimplex)

noncomputable section

namespace CobordismLurie.TopEq

/-- A map whose values on every dimension are values of an injective map factors through it. -/
theorem exists_factor_of_injective {K A' A : SSet.{w}} (p : A' ⟶ A)
    (hp : ∀ m, Function.Injective (p.app m)) (σ : K ⟶ A)
    (h : ∀ m (x : K.obj m), ∃ a, p.app m a = σ.app m x) :
    ∃ σ' : K ⟶ A', σ' ≫ p = σ := by
  choose F hF using h
  refine ⟨{ app := fun m => ↾(F m), naturality := fun m m' θ => ?_ }, ?_⟩
  · ext x
    apply hp m'
    refine (hF m' _).trans ((NatTrans.naturality_apply σ θ x).trans ?_)
    rw [← hF m x]
    exact (NatTrans.naturality_apply p θ (F m x)).symm
  · ext m x
    exact hF m x

/-- A map into a subspace, from the range condition. -/
theorem exists_lift_of_isInducing {A Z Y : Type*} [TopologicalSpace A] [TopologicalSpace Z]
    [TopologicalSpace Y] (j : C(Z, Y)) (hj : Topology.IsInducing j) (f : C(A, Y))
    (hf : ∀ a, f a ∈ Set.range j) : ∃ f' : C(A, Z), ∀ a, j (f' a) = f a := by
  choose v hv using hf
  refine ⟨⟨v, hj.continuous_iff.2 ?_⟩, hv⟩
  rw [show ⇑j ∘ v = ⇑f from funext hv]
  exact f.continuous

variable {G P : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace P]
  [MulAction G P] [ContinuousSMul G P]

omit [IsTopologicalGroup G] in
/-- The lifted group acts continuously on the lifted source. -/
theorem continuousSMul_ulift : ContinuousSMul (ULift.{w} G) (ULift.{w} P) :=
  ⟨continuous_uliftUp.comp ((continuous_uliftDown.comp continuous_fst).smul
    (continuous_uliftDown.comp continuous_snd))⟩

attribute [local instance] continuousSMul_ulift

variable {Y : Type w} [TopologicalSpace Y] [MulAction (ULift.{w} G) Y]
  [ContinuousSMul (ULift.{w} G) Y]
  {Z : Type} [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z]

/-- Lifted families of equivariant maps into a small space, mapped to the large one. -/
def topPush (j : C(Z, Y)) (hj : ∀ (g : G) z, j (g • z) = ULift.up.{w} g • j z) :
    SSet.uliftFunctor.{w, 0}.obj (topEquivariantHom G P Z) ⟶
      topEquivariantHom (ULift.{w} G) (ULift.{w} P) Y where
  app n := ↾fun f =>
    ⟨(j.comp f.down.1).comp
        ⟨fun x : ULift.{w} P × ExtSimplex n.unop.len => (x.1.down, x.2),
          (continuous_uliftDown.comp continuous_fst).prodMk continuous_snd⟩,
      fun g p t => (congrArg j (f.down.2 g.down p.down t)).trans (hj _ _)⟩
  naturality _ _ _ := rfl

/-- Lifted equivariant maps of singular complexes into a small space, mapped to the large one. -/
def singPush (j : C(Z, Y)) (hj : ∀ (g : G) z, j (g • z) = ULift.up.{w} g • j z) :
    SSet.uliftFunctor.{w, 0}.obj (equivariantHom (ContinuousMap.yonedaPresheaf extSimplexTop G)
        (ContinuousMap.yonedaPresheaf extSimplexTop P)
        (ContinuousMap.yonedaPresheaf extSimplexTop Z)).toSSet ⟶
      (equivariantHom (ContinuousMap.yonedaPresheaf extSimplexTop (ULift.{w} G))
        (ContinuousMap.yonedaPresheaf extSimplexTop (ULift.{w} P))
        (ContinuousMap.yonedaPresheaf extSimplexTop Y)).toSSet where
  app n := ↾fun a =>
    ⟨{ app := fun c b => ↾fun (σ : C(ExtSimplex c.unop.len, ULift.{w} P)) =>
        j.comp (a.down.1.app c b
          ((⟨ULift.down, continuous_uliftDown⟩ : C(ULift.{w} P, P)).comp σ))
       naturality := fun {c d} θ b => by
        ext σ
        exact congrArg j.comp (ConcreteCategory.congr_hom (a.down.1.naturality θ b)
          ((⟨ULift.down, continuous_uliftDown⟩ : C(ULift.{w} P, P)).comp σ)) },
      fun c b g σ => by
        let g' : C(ExtSimplex c.unop.len, ULift.{w} G) := g
        let σ' : C(ExtSimplex c.unop.len, ULift.{w} P) := σ
        refine ContinuousMap.ext fun t => ?_
        refine (congrArg (fun k : C(ExtSimplex c.unop.len, Z) => j (k t)) (a.down.2 c b
          ((⟨ULift.down, continuous_uliftDown⟩ : C(ULift.{w} G, G)).comp g')
          ((⟨ULift.down, continuous_uliftDown⟩ : C(ULift.{w} P, P)).comp σ'))).trans ?_
        exact hj _ _⟩
  naturality _ _ _ := rfl

variable (j : C(Z, Y)) (hj : ∀ (g : G) z, j (g • z) = ULift.up.{w} g • j z)

/-- The two mappings commute with passage to singular complexes. -/
theorem topPush_comp_singular :
    topPush j hj ≫ singularEquivariantMap (ULift.{w} G) (ULift.{w} P) Y =
      SSet.uliftFunctor.{w, 0}.map (singularEquivariantMap G P Z) ≫ singPush j hj := by
  ext n f
  rfl

variable {j hj}

omit [TopologicalSpace G] [IsTopologicalGroup G] [ContinuousSMul G P] [ContinuousSMul G Z]
  [ContinuousSMul (ULift.{w} G) Y] in
/-- Families with values in the small space come from it. -/
theorem exists_topPush_eq (hje : Topology.IsEmbedding j) {n : SimplexCategoryᵒᵖ}
    (f : (topEquivariantHom (ULift.{w} G) (ULift.{w} P) Y).obj n)
    (hf : ∀ x, f.1 x ∈ Set.range j) : ∃ a, (topPush j hj).app n a = f := by
  obtain ⟨f', hf'⟩ := exists_lift_of_isInducing j hje.isInducing
    (f.1.comp ⟨fun x : P × ExtSimplex n.unop.len => (ULift.up.{w} x.1, x.2),
      (continuous_uliftUp.comp continuous_fst).prodMk continuous_snd⟩) fun _ => hf _
  refine ⟨⟨⟨f', fun g p t => hje.injective ?_⟩⟩,
    Subtype.ext (ContinuousMap.ext fun x => hf' _)⟩
  rw [hj, hf', hf']
  exact f.2 (ULift.up g) (ULift.up p) t

/-- Maps of singular complexes with values in the small space come from it. -/
theorem exists_singPush_eq (hje : Topology.IsEmbedding j) {n : SimplexCategoryᵒᵖ}
    (a : ((equivariantHom (ContinuousMap.yonedaPresheaf extSimplexTop (ULift.{w} G))
      (ContinuousMap.yonedaPresheaf extSimplexTop (ULift.{w} P))
      (ContinuousMap.yonedaPresheaf extSimplexTop Y)).toSSet).obj n)
    (ha : ∀ c b σ t, (show C(ExtSimplex c.unop.len, Y) from a.1.app c b σ) t ∈ Set.range j) :
    ∃ a', (singPush j hj).app n a' = a := by
  let up : C(P, ULift.{w} P) := ⟨ULift.up, continuous_uliftUp⟩
  let upG : C(G, ULift.{w} G) := ⟨ULift.up, continuous_uliftUp⟩
  choose v hv using fun c b (σ : C(ExtSimplex c.unop.len, P)) =>
    exists_lift_of_isInducing j hje.isInducing
      (show C(ExtSimplex c.unop.len, Y) from a.1.app c b (up.comp σ)) fun t => ha c b _ t
  refine ⟨⟨⟨{ app := fun c b => ↾(v c b), naturality := fun {c d} θ b => ?_ },
    fun c b g σ => ?_⟩⟩, ?_⟩
  · ext σ
    refine ContinuousMap.ext fun t => hje.injective ?_
    refine (hv _ _ _ t).trans (Eq.trans ?_ (hv c b σ _).symm)
    exact congrArg (fun k : C(ExtSimplex d.unop.len, Y) => k t)
      (ConcreteCategory.congr_hom (a.1.naturality θ b) (up.comp σ))
  · let g' : C(ExtSimplex c.unop.len, G) := g
    refine ContinuousMap.ext fun t => hje.injective ?_
    refine (hv c b _ t).trans (Eq.trans ?_ (hj _ _).symm)
    refine (congrArg (fun k : C(ExtSimplex c.unop.len, Y) => k t)
      (a.2 c b (upG.comp g') (up.comp σ))).trans ?_
    exact congrArg (fun y => ULift.up.{w} (g' t) • y) (hv c b σ t).symm
  · refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext σ
    exact ContinuousMap.ext fun t => hv c b _ t

/-- Singular simplices of a free action form a free action. -/
theorem smulApp_ext_ulift_injective (hfree : ∀ p : P, Function.Injective fun g : G => g • p)
    (c : SimplexCategoryᵒᵖ)
    (σ : (ContinuousMap.yonedaPresheaf extSimplexTop (ULift.{w} P)).obj c) :
    Function.Injective fun g : (ContinuousMap.yonedaPresheaf extSimplexTop (ULift.{w} G)).obj c =>
      smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (ULift.{w} G))
        (ContinuousMap.yonedaPresheaf extSimplexTop (ULift.{w} P)) g σ := by
  intro g g' h
  let σ' : C(ExtSimplex c.unop.len, ULift.{w} P) := σ
  refine ContinuousMap.ext fun t => ULift.ext _ _ (hfree (σ' t).down ?_)
  exact congrArg (fun k : C(ExtSimplex c.unop.len, ULift.{w} P) => (k t).down) h

omit j hj in
/-- **Targets of any universe**: for a small group acting freely on a small space, passage to
singular complexes is a weak equivalence for every target if it is for the small ones. -/
theorem isWeakEquivalence_singularEquivariantMap_ulift
    (hfree : ∀ p : P, Function.Injective fun g : G => g • p)
    (hsmall : ∀ (W : Type) [TopologicalSpace W] [MulAction G W] [ContinuousSMul G W],
      IsWeakEquivalence (singularEquivariantMap G P W)) :
    IsWeakEquivalence (singularEquivariantMap (ULift.{w} G) (ULift.{w} P) Y) := by
  have := kanComplex_topEquivariantHom (G := ULift.{w} G) (P := ULift.{w} P) (Y := Y)
  have := Equivariant.kanComplex_equivariantHom
    (Y := ContinuousMap.yonedaPresheaf extSimplexTop Y)
    (smulApp_ext_ulift_injective.{w} hfree)
  refine AnyUniverse.isWeakEquivalence_of_factors _ fun l σ τ hστ => ?_
  have : ∀ m, Small.{0} ((∂Δ[l] : SSet.{w}).obj m) := fun m =>
    have := CobordismGeneral.Localisation.small_stdSimplex_obj.{w} ⦋l⦌ m
    small_of_injective Subtype.val_injective
  let τ₀ := SSet.yonedaEquiv τ
  let T := (Σ m : SimplexCategoryᵒᵖ,
      (∂Δ[l] : SSet.{w}).obj m × (ULift.{w} P × ExtSimplex m.unop.len)) ⊕
    (Σ (c : SimplexCategoryᵒᵖ) (_ : op ⦋l⦌ ⟶ c),
      C(ExtSimplex c.unop.len, ULift.{w} P) × ExtSimplex c.unop.len)
  let F : T → Y := fun x => match x with
    | .inl ⟨m, x, y⟩ => (σ.app m x).1 y
    | .inr ⟨c, b, v, t⟩ => (show C(ExtSimplex c.unop.len, Y) from τ₀.1.app c b v) t
  let S : Set Y := Set.range fun x : ULift.{w} G × T => x.1 • F x.2
  have : ∀ m, Small.{0} (C(ExtSimplex m, ULift.{w} P)) := fun m =>
    small_of_injective (β := ExtSimplex m → ULift.{w} P) DFunLike.coe_injective
  have : Small.{0} T := by infer_instance
  have : Small.{0} S := small_range _
  have hS : ∀ (g : ULift.{w} G) (y : Y), y ∈ S → g • y ∈ S := by
    rintro g _ ⟨⟨h, t⟩, rfl⟩
    exact ⟨(g * h, t), mul_smul g h (F t)⟩
  have hF : ∀ t, F t ∈ S := fun t => ⟨(1, t), one_smul _ _⟩
  let e : Shrink.{0} S ≃ S := (equivShrink S).symm
  let _ : TopologicalSpace (Shrink.{0} S) := TopologicalSpace.induced (fun z => (e z).1) ‹_›
  let j : C(Shrink.{0} S, Y) := ⟨fun z => (e z).1, continuous_induced_dom⟩
  have hje : Topology.IsEmbedding j :=
    ⟨⟨rfl⟩, Subtype.val_injective.comp e.injective⟩
  let _ : SMul G (Shrink.{0} S) :=
    ⟨fun g z => e.symm ⟨ULift.up g • (e z).1, hS _ _ (e z).2⟩⟩
  have hj : ∀ (g : G) z, j (g • z) = ULift.up.{w} g • j z := fun g z =>
    congrArg Subtype.val (e.apply_symm_apply _)
  let _ : MulAction G (Shrink.{0} S) :=
    { one_smul := fun z => hje.injective ((hj 1 z).trans (one_smul (ULift.{w} G) _))
      mul_smul := fun g g' z => hje.injective <| by
        rw [hj, hj, hj]
        exact mul_smul (ULift.up.{w} g) (ULift.up g') (j z) }
  have : ContinuousSMul G (Shrink.{0} S) := by
    refine ⟨hje.isInducing.continuous_iff.2 ?_⟩
    refine ((continuous_uliftUp.comp continuous_fst).smul
      (j.continuous.comp continuous_snd)).congr fun x => (hj x.1 x.2).symm
  have hrange : ∀ t, F t ∈ Set.range j := fun t =>
    ⟨e.symm ⟨F t, hF t⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩
  have := kanComplex_topEquivariantHom (G := G) (P := P) (Y := Shrink.{0} S)
  have hfree₀ : ∀ (c : SimplexCategoryᵒᵖ)
      (σ : (ContinuousMap.yonedaPresheaf extSimplexTop P).obj c),
      Function.Injective fun g : (ContinuousMap.yonedaPresheaf extSimplexTop G).obj c =>
        smulApp (ContinuousMap.yonedaPresheaf extSimplexTop G)
          (ContinuousMap.yonedaPresheaf extSimplexTop P) g σ := fun c σ g g' h => by
    let σ' : C(ExtSimplex c.unop.len, P) := σ
    exact ContinuousMap.ext fun t => hfree (σ' t)
      (congrArg (fun k : C(ExtSimplex c.unop.len, P) => k t) h)
  have := Equivariant.kanComplex_equivariantHom
    (Y := ContinuousMap.yonedaPresheaf extSimplexTop (Shrink.{0} S)) hfree₀
  refine ⟨_, _, CobordismGeneral.Localisation.kanComplex_ulift _,
    CobordismGeneral.Localisation.kanComplex_ulift _,
    SSet.uliftFunctor.{w, 0}.map (singularEquivariantMap G P (Shrink.{0} S)), topPush j hj,
    singPush j hj,
    CobordismGeneral.Localisation.isWeakEquivalence_uliftFunctor_map (hsmall _),
    topPush_comp_singular j hj, ?_⟩
  have hinjA : ∀ n, Function.Injective ((topPush (P := P) j hj).app n) := fun n f f' h => by
    refine ULift.ext _ _ (Subtype.ext (ContinuousMap.ext fun x => hje.injective ?_))
    exact congrArg (fun k : (topEquivariantHom (ULift.{w} G) (ULift.{w} P) Y).obj n =>
      k.1 (ULift.up x.1, x.2)) h
  have hinjB : ∀ n, Function.Injective ((singPush (P := P) j hj).app n) := fun n a a' h => by
    refine ULift.ext _ _ (Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_)))
    ext σ
    let σ' : C(ExtSimplex c.unop.len, P) := σ
    refine ContinuousMap.ext fun t => hje.injective ?_
    exact congrArg (fun k => (show C(ExtSimplex c.unop.len, Y) from k.1.app c b
      ((⟨ULift.up, continuous_uliftUp⟩ : C(P, ULift.{w} P)).comp σ')) t) h
  obtain ⟨σ', hσ'⟩ := exists_factor_of_injective (topPush (P := P) j hj) hinjA σ fun m x =>
    exists_topPush_eq hje _ fun y => hrange (Sum.inl ⟨m, x, y⟩)
  obtain ⟨b, hb⟩ := exists_singPush_eq (hj := hj) hje τ₀ fun c b σ t =>
    hrange (Sum.inr ⟨c, b, σ, t⟩)
  refine ⟨σ', SSet.yonedaEquiv.symm b, hσ', ?_, ?_⟩
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hb]
  · have hτ : SSet.yonedaEquiv.symm b ≫ singPush j hj = τ := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hb]
    have : Mono (singPush (P := P) j hj) := by
      rw [NatTrans.mono_iff_mono_app]
      exact fun n => (mono_iff_injective _).2 (hinjB n)
    rw [← cancel_mono (singPush (P := P) j hj), Category.assoc, Category.assoc,
      ← topPush_comp_singular j hj, reassoc_of% hσ', hτ]
    exact hστ

end CobordismLurie.TopEq
