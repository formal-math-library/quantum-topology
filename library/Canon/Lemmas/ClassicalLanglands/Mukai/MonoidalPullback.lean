import Canon.ClassicalLanglands.QuasiCoherentDerived.SchemeFibre
import Canon.InfinityCat.MonoidalFunctorModule
import Canon.Lemmas.InfinityCat.CoCartesianHomotopy
import Canon.Lemmas.InfinityCat.CoCartesianHomotopyUnique
import Canon.Lemmas.InfinityCat.CoCartesianInvertibleBase
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.InfinityCat.SectionsEquivalence
import Canon.Lemmas.InfinityCat.Straightening.Edges
import Canon.Lemmas.InfinityCat.SupSquare

/-!
# Monoidal derived pullbacks of a family of derived categories

In a coCartesian family of derived categories of quasi-coherent sheaves the monoidal
infinity-category `D(X)^⊗` is the base change of the family along `[n] ↦ (X, n)`.  So monoidal
pullbacks exist, preserve coCartesian edges, compose, and are unique up to an invertible
transformation over `N(Δᵒᵖ)`.

## Main results

* `AlgebraicGeometry.Scheme.isPullback_monoidalQCoh`: the base change.
* `AlgebraicGeometry.Scheme.exists_isMonoidalPullback`,
  `AlgebraicGeometry.Scheme.IsMonoidalPullback.isMonoidalFunctor`,
  `AlgebraicGeometry.Scheme.IsMonoidalPullback.comp`,
  `AlgebraicGeometry.Scheme.IsMonoidalPullback.exists_invertibleTransformation`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat Limits

noncomputable section

namespace AlgebraicGeometry.Scheme

variable {S : Scheme.{u}} {P : ObjectProperty (Over S)}

namespace operatorBase

/-- The map to the base with given components. -/
def pair {K : SSet.{u + 1}} (g : K ⟶ nerve P.FullSubcategoryᵒᵖ) (g' : K ⟶ NFin.{u + 1}) :
    K ⟶ operatorBase P where
  app Δ := ↾fun k => Functor.prod' (g.app Δ k) (g'.app Δ k)
  naturality Δ Δ' φ := by
    ext k
    change Functor.prod' (g.app Δ' (K.map φ k)) (g'.app Δ' (K.map φ k)) = _
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
    rfl

@[reassoc (attr := simp)]
theorem pair_toSchemes {K : SSet.{u + 1}} (g : K ⟶ nerve P.FullSubcategoryᵒᵖ)
    (g' : K ⟶ NFin.{u + 1}) : pair g g' ≫ toSchemes = g :=
  rfl

@[reassoc (attr := simp)]
theorem pair_toFinPointed {K : SSet.{u + 1}} (g : K ⟶ nerve P.FullSubcategoryᵒᵖ)
    (g' : K ⟶ NFin.{u + 1}) : pair g g' ≫ toFinPointed = g' :=
  rfl

/-- A map to the base is the pair of its components. -/
theorem pair_eta {K : SSet.{u + 1}} (g : K ⟶ operatorBase P) :
    pair (g ≫ toSchemes) (g ≫ toFinPointed) = g :=
  rfl

/-- Maps to the base with equal components are equal. -/
theorem hom_ext {K : SSet.{u + 1}} {g g' : K ⟶ operatorBase P}
    (h₁ : g ≫ toSchemes = g' ≫ toSchemes) (h₂ : g ≫ toFinPointed = g' ≫ toFinPointed) : g = g' := by
  rw [← pair_eta g, ← pair_eta g', h₁, h₂]

end operatorBase

/-- The map `[n] ↦ (X, n)` to the base of a family. -/
def operatorBase.ofScheme (X : P.FullSubcategory) : NDelta.{u + 1} 1 ⟶ operatorBase P :=
  operatorBase.pair (SSet.const (nerveEquiv.symm (op X))) (NDelta.cut 1)

theorem operatorBase.ofScheme_corolla (X : P.FullSubcategory) :
    (operatorBase.ofScheme X).app _ (NDelta.corolla 1) = operatorBase.pt X 1 :=
  ComposableArrows.ext₀ rfl

variable {E : SSet.{u + 1}} {q : E ⟶ operatorBase P}

variable (q) in
/-- **`D(X)^⊗` is the base change of the family along `[n] ↦ (X, n)`.** -/
theorem isPullback_monoidalQCoh (X : P.FullSubcategory) :
    IsPullback (monoidalQCoh.incl q X) (monoidalQCoh.proj q X) q (operatorBase.ofScheme X) := by
  let σ := nerveEquiv.symm (op X)
  have hc : (schemeFibre q X).ι ≫ q ≫ operatorBase.toSchemes = SSet.const σ :=
    fibre_ι_comp (q ≫ operatorBase.toSchemes) σ
  have hw : monoidalQCoh.incl q X ≫ q =
      monoidalQCoh.proj q X ≫ operatorBase.ofScheme X := by
    refine operatorBase.hom_ext ?_ ?_
    · simp only [monoidalQCoh.incl, operatorBase.ofScheme, Category.assoc, hc,
        operatorBase.pair_toSchemes]
      exact (comp_const _ _).trans (comp_const _ _).symm
    · simp only [monoidalQCoh.incl, operatorBase.ofScheme, Category.assoc,
        operatorBase.pair_toFinPointed]
      exact pullback.condition
  refine ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk hw (fun s => pullback.lift
    (Subcomplex.lift s.fst (range_le_fibre (q ≫ operatorBase.toSchemes) σ s.fst ?_)) s.snd ?_)
    (fun s => ?_) (fun s => pullback.lift_snd _ _ _) (fun s m h₁ h₂ => ?_)⟩⟩
  · rw [← Category.assoc, s.condition, Category.assoc]
    exact comp_const s.snd (show (nerve P.FullSubcategoryᵒᵖ) _⦋0⦌ from σ)
  · rw [← Category.assoc, Subcomplex.lift_ι, ← Category.assoc, s.condition, Category.assoc]
    rfl
  · rw [monoidalQCoh.incl, pullback.lift_fst_assoc, Subcomplex.lift_ι]
  · refine pullback.hom_ext ?_ ?_
    · rw [pullback.lift_fst, ← cancel_mono (schemeFibre q X).ι, Subcomplex.lift_ι,
        Category.assoc]
      exact h₁
    · rw [pullback.lift_snd]
      exact h₂

/-- `D(X)^⊗` is coCartesian over `N(Δᵒᵖ)`. -/
theorem isCoCartesianFibration_monoidalQCoh (hq : IsCoCartesianFibration q)
    (X : P.FullSubcategory) : IsCoCartesianFibration (monoidalQCoh.proj q X) :=
  IsCoCartesianFibration.of_isPullback (isPullback_monoidalQCoh q X) hq

variable {X Y Z : P.FullSubcategory}

/-- The map to the base below a monoidal pullback along `f`. -/
def monoidalQCoh.pullbackBase (q : E ⟶ operatorBase P) {X Y : P.FullSubcategory} (f : Y ⟶ X) :
    monoidalQCoh q X ⊗ Δ[1] ⟶ operatorBase P :=
  operatorBase.pair (snd _ _ ≫
      SSet.yonedaEquiv.symm (nerve.edgeMk (C := P.FullSubcategoryᵒᵖ) f.op).edge)
    (fst _ _ ≫ monoidalQCoh.proj q X ≫ NDelta.cut 1)

/-- The transformation of a monoidal pullback lies over the base map. -/
theorem IsMonoidalPullback.exists_transformation {f : Y ⟶ X}
    {F : monoidalQCoh q X ⟶ monoidalQCoh q Y} (hF : IsMonoidalPullback q f F) :
    ∃ h : monoidalQCoh q X ⊗ Δ[1] ⟶ E,
      ι₀ ≫ h = monoidalQCoh.incl q X ∧ ι₁ ≫ h = F ≫ monoidalQCoh.incl q Y ∧
        h ≫ q = monoidalQCoh.pullbackBase q f ∧
          ∀ k, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h)) := by
  obtain ⟨-, h, h₀, h₁, hs, hp, hc⟩ := hF
  refine ⟨h, h₀, h₁, operatorBase.hom_ext ?_ ?_, hc⟩
  · rw [Category.assoc, hs]
    rfl
  · rw [Category.assoc, hp]
    rfl

/-- **Monoidal pullbacks exist.** -/
theorem exists_isMonoidalPullback (hq : IsCoCartesianFibration q) (f : Y ⟶ X) :
    ∃ F, IsMonoidalPullback q f F := by
  have sq := isPullback_monoidalQCoh q
  have h0 : ι₀ ≫ monoidalQCoh.pullbackBase q f = monoidalQCoh.incl q X ≫ q := by
    rw [(sq X).w]
    refine operatorBase.hom_ext ?_ ?_
    · simp only [monoidalQCoh.pullbackBase, operatorBase.ofScheme, Category.assoc,
        operatorBase.pair_toSchemes, ι₀_snd_assoc, const_comp, yonedaEquiv_symm_app_zero]
      exact (congrArg SSet.const (nerve.edgeMk (C := P.FullSubcategoryᵒᵖ) f.op).src_eq).trans
        (comp_const _ _).symm
    · simp only [monoidalQCoh.pullbackBase, operatorBase.ofScheme, Category.assoc,
        operatorBase.pair_toFinPointed, ι₀_fst_assoc]
  obtain ⟨h, hh, h₀, hc⟩ := hq.exists_transport_cylinder (monoidalQCoh.incl q X)
    (monoidalQCoh.pullbackBase q f) h0
  have h1 : (ι₁ ≫ h) ≫ q = monoidalQCoh.proj q X ≫ operatorBase.ofScheme Y := by
    rw [Category.assoc, hh]
    refine operatorBase.hom_ext ?_ ?_
    · simp only [monoidalQCoh.pullbackBase, operatorBase.ofScheme, Category.assoc,
        operatorBase.pair_toSchemes, ι₁_snd_assoc, const_comp, yonedaEquiv_symm_app_one]
      exact (congrArg SSet.const (nerve.edgeMk (C := P.FullSubcategoryᵒᵖ) f.op).tgt_eq).trans
        (comp_const _ _).symm
    · simp only [monoidalQCoh.pullbackBase, operatorBase.ofScheme, Category.assoc,
        operatorBase.pair_toFinPointed, ι₁_fst_assoc]
  refine ⟨(sq Y).lift (ι₁ ≫ h) (monoidalQCoh.proj q X) h1, (sq Y).lift_snd _ _ _, h, h₀,
    ((sq Y).lift_fst _ _ _).symm, ?_, ?_, hc⟩
  · rw [reassoc_of% hh]
    rfl
  · rw [reassoc_of% hh]
    rfl

namespace IsMonoidalPullback

variable (hq : IsCoCartesianFibration q) {f : Y ⟶ X} {F : monoidalQCoh q X ⟶ monoidalQCoh q Y}
include hq

/-- **A monoidal pullback is a monoidal functor.** -/
theorem isMonoidalFunctor (hF : IsMonoidalPullback q f F) :
    IsMonoidalFunctor (monoidalQCoh.proj q X) (monoidalQCoh.proj q Y) F := by
  refine ⟨hF.1, fun e he => ?_⟩
  obtain ⟨h, h₀, h₁, -, hc⟩ := hF.exists_transformation
  have : Quasicategory (operatorBase P) := inferInstanceAs (Quasicategory (nerve _))
  refine IsCoCartesianEdge.of_isPullback (isPullback_monoidalQCoh q Y) ?_
  rw [← NatTrans.comp_app_apply, ← h₁]
  refine isCoCartesianEdge_app_end hq.1 h e ?_ hc
  rw [h₀]
  exact (Straightening.isCoCartesianEdge_app_iff_of_isPullback hq (isPullback_monoidalQCoh q X) e).2 he

/-- **Monoidal pullbacks compose.** -/
theorem comp {g : Z ⟶ Y} {k : Z ⟶ X} (w : g ≫ f = k) {G : monoidalQCoh q Y ⟶ monoidalQCoh q Z}
    (hF : IsMonoidalPullback q f F) (hG : IsMonoidalPullback q g G) :
    IsMonoidalPullback q k (F ≫ G) := by
  obtain ⟨h, h₀, h₁, hh, hc⟩ := hF.exists_transformation
  obtain ⟨h', h₀', h₁', hh', hc'⟩ := hG.exists_transformation
  have := hq.1
  have : Quasicategory (operatorBase P) := inferInstanceAs (Quasicategory (nerve _))
  let K : SSet.{u + 1} := monoidalQCoh q X
  obtain ⟨c⟩ := (nerve.nonempty_compStruct_iff (C := P.FullSubcategoryᵒᵖ) f.op g.op k.op).2
    (by rw [← op_comp, w])
  let π : K ⊗ Δ[2] ⟶ operatorBase P := operatorBase.pair
    (snd _ _ ≫ SSet.yonedaEquiv.symm c.simplex) (fst _ _ ≫ monoidalQCoh.proj q X ≫ NDelta.cut 1)
  have hface : ∀ (i : Fin 3) (r : K ⊗ Δ[1] ⟶ operatorBase P)
      (e : (nerve P.FullSubcategoryᵒᵖ) _⦋1⦌), (nerve P.FullSubcategoryᵒᵖ).δ i c.simplex = e →
      r ≫ operatorBase.toSchemes = snd _ _ ≫ SSet.yonedaEquiv.symm e →
      r ≫ operatorBase.toFinPointed = fst _ _ ≫ monoidalQCoh.proj q X ≫ NDelta.cut 1 →
        K ◁ stdSimplex.δ i ≫ π = r := by
    intro i r e he r₁ r₂
    refine operatorBase.hom_ext ?_ ?_
    · rw [r₁, Category.assoc, operatorBase.pair_toSchemes, whiskerLeft_snd_assoc,
        stdSimplex.δ_comp_yonedaEquiv_symm, he]
    · rw [r₂, Category.assoc, operatorBase.pair_toFinPointed, whiskerLeft_fst_assoc]
  obtain ⟨σ, hσ₂, hσ₀, hσ⟩ := exists_prism_over (q := q) h (F ▷ Δ[1] ≫ h')
    (by rw [h₁, ι₀_comp_assoc, h₀']) π
    (hface 2 _ _ c.d₂ (by rw [Category.assoc, reassoc_of% hh]; rfl)
      (by rw [Category.assoc, reassoc_of% hh]; rfl))
    (hface 0 _ _ c.d₀
      (by
        rw [Category.assoc, Category.assoc, reassoc_of% hh']
        simp only [monoidalQCoh.pullbackBase, operatorBase.pair_toSchemes, whiskerRight_snd_assoc]
        rfl)
      (by
        rw [Category.assoc, Category.assoc, reassoc_of% hh']
        simp only [monoidalQCoh.pullbackBase, operatorBase.pair_toFinPointed,
          whiskerRight_fst_assoc]
        rw [reassoc_of% hF.1]))
  refine ⟨by rw [Category.assoc, hG.1, hF.1], K ◁ stdSimplex.δ 1 ≫ σ, ?_, ?_, ?_, ?_, fun x => ?_⟩
  · rw [← h₀, ← hσ₂, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ σ) (CartesianMonoidalCategory.hom_ext _ _ (by simp [K]) ?_)
    ext d y
    exact SSet.stdSimplex.ext _ _ fun l => rfl
  · rw [Category.assoc, ← h₁', ← ι₁_comp_assoc, ← hσ₀, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ σ) (CartesianMonoidalCategory.hom_ext _ _ (by simp [K]) ?_)
    ext d y
    exact SSet.stdSimplex.ext _ _ fun l => rfl
  · rw [Category.assoc, reassoc_of% hσ, operatorBase.pair_toSchemes, whiskerLeft_snd_assoc,
      stdSimplex.δ_comp_yonedaEquiv_symm, c.d₁]
  · rw [Category.assoc, reassoc_of% hσ, operatorBase.pair_toFinPointed, whiskerLeft_fst_assoc]
  · let t : E _⦋2⦌ := SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[2]) ≫ σ)
    have face : ∀ i : Fin 3, E.δ i t =
        SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ K ◁ SSet.stdSimplex.δ i ≫ σ) := fun i => by
      rw [reassoc_of% (lift_const_comp_whiskerLeft_δ x i), SSet.stdSimplex.yonedaEquiv_δ_comp]
    have hlong := Straightening.isCoCartesianEdge_long hq t (by rw [face, hσ₂]; exact hc x)
      (by rw [face, hσ₀, lift_whiskerRight_assoc, const_comp]; exact hc' _)
    rwa [face] at hlong

/-- **Monoidal pullbacks along one morphism are equivalent over `N(Δᵒᵖ)`.** -/
theorem exists_invertibleTransformation {F' : monoidalQCoh q X ⟶ monoidalQCoh q Y}
    (hF : IsMonoidalPullback q f F) (hF' : IsMonoidalPullback q f F') :
    ∃ H : monoidalQCoh q X ⊗ Δ[1] ⟶ monoidalQCoh q Y, ι₀ ≫ H = F ∧ ι₁ ≫ H = F' ∧
      H ≫ monoidalQCoh.proj q Y = fst _ _ ≫ monoidalQCoh.proj q X ∧
        IsInvertibleTransformation H := by
  obtain ⟨h, h₀, h₁, hh, hc⟩ := hF.exists_transformation
  obtain ⟨h', h₀', h₁', hh', hc'⟩ := hF'.exists_transformation
  have : Quasicategory (operatorBase P) := inferInstanceAs (Quasicategory (nerve _))
  have := hq.1
  have : Quasicategory E := quasicategory_of_innerFibration q
  obtain ⟨m, -, -, m₀, m₁, mp, hm⟩ := hq.exists_homotopy_between_ends h h'
    (hh'.trans hh.symm) (h₀'.trans h₀.symm) hc hc'
  have sq := isPullback_monoidalQCoh q Y
  have hmp : m ≫ q = (fst _ _ ≫ monoidalQCoh.proj q X) ≫ operatorBase.ofScheme Y := by
    rw [mp, ← Category.assoc ι₁, h₁, Category.assoc, sq.w, reassoc_of% hF.1, Category.assoc]
  let H := sq.lift m (fst _ _ ≫ monoidalQCoh.proj q X) hmp
  refine ⟨H, sq.hom_ext ?_ ?_, sq.hom_ext ?_ ?_, sq.lift_snd _ _ _, fun k => ?_⟩
  · rw [Category.assoc, sq.lift_fst, m₀, h₁]
  · rw [Category.assoc, sq.lift_snd, ι₀_fst_assoc, hF.1]
  · rw [Category.assoc, sq.lift_fst, m₁, h₁']
  · rw [Category.assoc, sq.lift_snd, ι₁_fst_assoc, hF'.1]
  have hY := (isCoCartesianFibration_monoidalQCoh hq Y).1
  have : Quasicategory (NDelta.{u + 1} 1) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (monoidalQCoh q Y) := quasicategory_of_innerFibration (monoidalQCoh.proj q Y)
  refine (isInvertibleEdge_iff_edge _).2
    (IsCoCartesianEdge.isInvertibleEdge_of_base hY (Edge.mk' _) ?_ ?_)
  · refine IsCoCartesianEdge.of_isPullback sq ?_
    rw [Edge.mk'_edge, ← SSet.yonedaEquiv_comp, Category.assoc, sq.lift_fst]
    exact isCoCartesianEdge_of_isInvertibleEdge hq.1 _ ((isInvertibleEdge_iff_edge _).1 (hm k))
  · rw [Edge.mk'_edge, ← SSet.yonedaEquiv_comp, Category.assoc, sq.lift_snd, lift_fst_assoc,
      const_comp, yonedaEquiv_const_edge]
    exact (isInvertibleEdge_iff_edge (Edge.id _)).1 (isInvertibleEdge_id _)

end IsMonoidalPullback

end AlgebraicGeometry.Scheme
