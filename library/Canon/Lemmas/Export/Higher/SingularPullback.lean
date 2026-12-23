import Canon.Lemmas.AlgebraicTopology.KanRealization.Maps
import Canon.Lemmas.AlgebraicTopology.KanRealization.Product
import Canon.Lemmas.AlgebraicTopology.KanRealization.Extend
import Canon.Lemmas.AlgebraicTopology.KanRealization.SerreFibration
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Singular complexes of realisations and pullbacks

The points of the realisation of a product are determined by their two projections, and a
compatible pair of points of a pullback square comes from the corner. A compact set meets
finitely many cells, so a compatible pair of singular simplices lifts continuously. Hence the
composite of realisation with the singular complex preserves pullback squares.

## Main results

* `Export.SingularPullback.isPullback_toTop_toSSet`: the preservation of pullback squares.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits Set
open SSet

noncomputable section

namespace Export.SingularPullback

variable {W X Y Z : SSet.{u}}

/-- A point of the realisation of a product is determined by its two projections. -/
theorem toTop_prod_ext (a b : SSet.toTop.obj (X ⊗ Y))
    (h₁ : SSet.toTop.map (fst X Y) a = SSet.toTop.map (fst X Y) b)
    (h₂ : SSet.toTop.map (snd X Y) a = SSet.toTop.map (snd X Y) b) : a = b := by
  obtain ⟨p, t, ht, hpa⟩ := exists_cell a
  obtain ⟨q, s, hs, hqb⟩ := exists_cell b
  generalize cellDim a = k at p t ht hpa
  generalize cellDim b = k' at q s hs hqb
  subst hpa hqb
  rw [toTop_map_simplexMap, toTop_map_simplexMap] at h₁ h₂
  obtain ⟨l, e, he, x, hx⟩ := X.exists_nonDegenerate p.1.1
  obtain ⟨l', e', he', x', hx'⟩ := X.exists_nonDegenerate q.1.1
  obtain ⟨m, d, hd, y, hy⟩ := Y.exists_nonDegenerate p.1.2
  obtain ⟨m', d', hd', y', hy'⟩ := Y.exists_nonDegenerate q.1.2
  change simplexMap p.1.1 t = simplexMap q.1.1 s at h₁
  change simplexMap p.1.2 t = simplexMap q.1.2 s at h₂
  rw [hx, hx', simplexMap_map, simplexMap_map] at h₁
  rw [hy, hy', simplexMap_map, simplexMap_map] at h₂
  have k₁ := eq_of_simplexMap_eq x x' _ _ (stdSimplex_map_pos_of_epi e ht)
    (stdSimplex_map_pos_of_epi e' hs) h₁
  have k₂ := eq_of_simplexMap_eq y y' _ _ (stdSimplex_map_pos_of_epi d ht)
    (stdSimplex_map_pos_of_epi d' hs) h₂
  obtain rfl : l = l' := congrArg Sigma.fst k₁
  obtain rfl : m = m' := congrArg Sigma.fst k₂
  simp only [Sigma.mk.injEq, heq_eq_eq, true_and, Prod.mk.injEq] at k₁ k₂
  obtain ⟨rfl, hs₁⟩ := k₁
  obtain ⟨rfl, hs₂⟩ := k₂
  let Φ : (Δ[l] ⊗ Δ[m] : SSet.{u}) ⟶ X ⊗ Y := yonedaEquiv.symm x.1 ⊗ₘ yonedaEquiv.symm y.1
  have rep : ∀ {k : ℕ} (z : (X ⊗ Y : SSet.{u}) _⦋k⦌) (f : ⦋k⦌ ⟶ ⦋l⦌) (g : ⦋k⦌ ⟶ ⦋m⦌),
      z.1 = X.map f.op x.1 → z.2 = Y.map g.op y.1 →
      Φ.app (op ⦋k⦌) (stdSimplex.objEquiv.symm f, stdSimplex.objEquiv.symm g) = z := by
    intro k z f g hf hg
    exact Prod.ext hf.symm hg.symm
  have hp := rep p.1 e d hx hy
  have hq := rep q.1 e' d' hx' hy'
  rw [← hp, ← hq]
  refine (toTop_map_simplexMap Φ _ t).symm.trans (Eq.trans ?_ (toTop_map_simplexMap Φ _ s))
  refine congrArg (SSet.toTop.map Φ) ((bijective_prodCoords_stdSimplex l m).1 ?_)
  apply ((SimplexCategory.toTopHomeo.{u} ⦋l⦌).toEquiv.prodCongr (Equiv.refl _)).injective
  refine (prodCoords_stdSimplex _ t).trans (Eq.trans ?_ (prodCoords_stdSimplex _ s).symm)
  exact Prod.ext hs₁ hs₂

variable {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}

/-- The corner of a pullback square embeds in the product. -/
theorem mono_lift_of_isPullback (h : IsPullback a b f g) : Mono (lift a b) :=
  ⟨fun u v huv => h.hom_ext (by simpa using huv =≫ fst X Y) (by simpa using huv =≫ snd X Y)⟩

/-- A compatible pair of points of the realisations comes from exactly one point of the
realisation of the corner. -/
theorem existsUnique_toTop_point (h : IsPullback a b f g) (x : SSet.toTop.obj X)
    (y : SSet.toTop.obj Y) (hxy : SSet.toTop.map f x = SSet.toTop.map g y) :
    ∃! w, SSet.toTop.map a w = x ∧ SSet.toTop.map b w = y := by
  have hmono := mono_lift_of_isPullback h
  refine existsUnique_of_exists_of_unique ?_ fun w w' hw hw' => ?_
  · obtain ⟨k, α, s, rfl⟩ := exists_simplexMap_eq x
    obtain ⟨l, γ, t, rfl⟩ := exists_simplexMap_eq y
    obtain ⟨z₀, hz₀⟩ := (bijective_prodCoords_stdSimplex.{u} k l).2
      ((SimplexCategory.toTopHomeo.{u} ⦋k⦌).symm s, t)
    obtain ⟨z, u, hu, hz⟩ := exists_cell z₀
    generalize cellDim z₀ = q at z u hu hz
    subst hz
    rw [prodCoords_simplexMap, Prod.mk.injEq] at hz₀
    have hs := congrArg (SimplexCategory.toTopHomeo.{u} ⦋k⦌) hz₀.1
    rw [toTopHomeo_simplexMap, Homeomorph.apply_symm_apply] at hs
    let α' := X.map (stdSimplex.objEquiv z.1.1).op α
    let γ' := Y.map (stdSimplex.objEquiv z.1.2).op γ
    have hα : simplexMap α' u = simplexMap α s := by rw [simplexMap_map]; exact congrArg _ hs
    have hγ : simplexMap γ' u = simplexMap γ t := by rw [simplexMap_map]; exact congrArg _ hz₀.2
    have hB : f.app _ α' = g.app _ γ' := by
      refine simplexMap_injective_of_pos hu ?_
      rw [← toTop_map_simplexMap, ← toTop_map_simplexMap, hα, hγ, hxy]
    obtain ⟨σ, hσa, hσb⟩ := ((Types.isPullback_iff _ _ _ _).1
      (h.map ((CategoryTheory.evaluation _ _).obj _))).2.2 α' γ' hB
    exact ⟨simplexMap σ u, by rw [toTop_map_simplexMap, ← hα]; exact congrArg (simplexMap · u) hσa,
      by rw [toTop_map_simplexMap, ← hγ]; exact congrArg (simplexMap · u) hσb⟩
  · refine toTop_map_injective (lift a b) (toTop_prod_ext _ _ ?_ ?_) <;>
      simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp, lift_fst, lift_snd]
    · rw [hw.1, hw'.1]
    · rw [hw.2, hw'.2]

/-- A compatible pair of maps of a compact space into the realisations lifts continuously to the
realisation of the corner. -/
theorem exists_continuous_lift (h : IsPullback a b f g) {K : Type*} [TopologicalSpace K]
    [CompactSpace K] (σ : C(K, SSet.toTop.obj X)) (τ : C(K, SSet.toTop.obj Y))
    (hστ : ∀ k, SSet.toTop.map f (σ k) = SSet.toTop.map g (τ k)) :
    ∃ ρ : C(K, SSet.toTop.obj W),
      ∀ k, SSet.toTop.map a (ρ k) = σ k ∧ SSet.toTop.map b (ρ k) = τ k := by
  classical
  have hmono := mono_lift_of_isPullback h
  choose ρ hρ _ using fun k => existsUnique_toTop_point h (σ k) (τ k) (hστ k)
  refine ⟨⟨ρ, ?_⟩, hρ⟩
  refine (isClosedEmbedding_toTop_map (lift a b)).isEmbedding.continuous_iff.2 ?_
  obtain ⟨S, hS, hSσ⟩ := exists_finite_cells (isCompact_range σ.continuous)
  obtain ⟨T, hT, hTτ⟩ := exists_finite_cells (isCompact_range τ.continuous)
  let C : Set (SSet.toTop.obj (X ⊗ Y)) := ⋃ P ∈ S, ⋃ Q ∈ T,
    range (SSet.toTop.map (yonedaEquiv.symm P.2.1 ⊗ₘ yonedaEquiv.symm Q.2.1))
  have hC : IsCompact C := hS.isCompact_biUnion fun P _ => hT.isCompact_biUnion fun Q _ => by
    have := compactSpace_toTop_prod_stdSimplex.{u} P.1 Q.1
    exact isCompact_range
      (SSet.toTop.map (yonedaEquiv.symm P.2.1 ⊗ₘ yonedaEquiv.symm Q.2.1)).hom.continuous
  have hfst : ∀ k, SSet.toTop.map (fst X Y) (SSet.toTop.map (lift a b) (ρ k)) = σ k := fun k => by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, lift_fst, (hρ k).1]
  have hsnd : ∀ k, SSet.toTop.map (snd X Y) (SSet.toTop.map (lift a b) (ρ k)) = τ k := fun k => by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, lift_snd, (hρ k).2]
  have hmem : ∀ k, SSet.toTop.map (lift a b) (ρ k) ∈ C := fun k => by
    obtain ⟨P, hP, s, -, hPs⟩ := hSσ _ (mem_range_self k)
    obtain ⟨Q, hQ, t, -, hQt⟩ := hTτ _ (mem_range_self k)
    obtain ⟨z, hz⟩ := (bijective_prodCoords_stdSimplex.{u} P.1 Q.1).2
      ((SimplexCategory.toTopHomeo.{u} ⦋P.1⦌).symm s, t)
    refine mem_biUnion hP (mem_biUnion hQ ⟨z, toTop_prod_ext _ _ ?_ ?_⟩)
    · rw [hfst, ← hPs, ← ConcreteCategory.comp_apply, ← Functor.map_comp, tensorHom_fst,
        Functor.map_comp, ConcreteCategory.comp_apply, simplexMap_apply]
      exact congrArg _ (congrArg Prod.fst hz)
    · rw [hsnd, ← hQt, ← ConcreteCategory.comp_apply, ← Functor.map_comp, tensorHom_snd,
        Functor.map_comp, ConcreteCategory.comp_apply, simplexMap_apply]
      exact congrArg _ ((SimplexCategory.toTopHomeo.{u} ⦋Q.1⦌).eq_symm_apply.2
        (congrArg Prod.snd hz))
  have := isCompact_iff_compactSpace.1 hC
  have := t2Space_toTop (X := X)
  have := t2Space_toTop (X := Y)
  let pr : C → SSet.toTop.obj X × SSet.toTop.obj Y := fun z =>
    (SSet.toTop.map (fst X Y) z.1, SSet.toTop.map (snd X Y) z.1)
  have hpr : Topology.IsEmbedding pr :=
    (Continuous.isClosedEmbedding
      (((SSet.toTop.map (fst X Y)).hom.continuous.comp continuous_subtype_val).prodMk
        ((SSet.toTop.map (snd X Y)).hom.continuous.comp continuous_subtype_val))
      fun z z' hz => Subtype.ext
        (toTop_prod_ext _ _ (congrArg Prod.fst hz) (congrArg Prod.snd hz))).isEmbedding
  have hc : Continuous fun k => (⟨_, hmem k⟩ : C) := by
    refine hpr.continuous_iff.2 ?_
    have e : (pr ∘ fun k => (⟨_, hmem k⟩ : C)) = fun k => (σ k, τ k) :=
      funext fun k => Prod.ext (hfst k) (hsnd k)
    rw [e]
    exact σ.continuous.prodMk τ.continuous
  exact continuous_subtype_val.comp hc

/-- Realisation followed by the singular complex carries pullback squares to pullback squares. -/
theorem isPullback_toTop_toSSet (h : IsPullback a b f g) :
    IsPullback (TopCat.toSSet.map (SSet.toTop.map a)) (TopCat.toSSet.map (SSet.toTop.map b))
      (TopCat.toSSet.map (SSet.toTop.map f)) (TopCat.toSSet.map (SSet.toTop.map g)) := by
  have w : TopCat.toSSet.map (SSet.toTop.map a) ≫ TopCat.toSSet.map (SSet.toTop.map f) =
      TopCat.toSSet.map (SSet.toTop.map b) ≫ TopCat.toSSet.map (SSet.toTop.map g) := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, h.w, Functor.map_comp]
  refine IsPullback.of_forall_isPullback_app fun m => (Types.isPullback_iff _ _ _ _).2
    ⟨congr_app w m, ?_, ?_⟩
  · rintro σ σ' ⟨h₁, h₂⟩
    apply (TopCat.toSSetObjEquiv _ m).injective
    refine ContinuousMap.ext fun t => ?_
    have e₁ := DFunLike.congr_fun (congrArg (TopCat.toSSetObjEquiv _ m) h₁) t
    have e₂ := DFunLike.congr_fun (congrArg (TopCat.toSSetObjEquiv _ m) h₂) t
    have e₀ := DFunLike.congr_fun (congrArg (TopCat.toSSetObjEquiv _ m)
      (ConcreteCategory.congr_hom (congr_app w m) σ')) t
    exact (existsUnique_toTop_point h (SSet.toTop.map a (TopCat.toSSetObjEquiv _ m σ' t))
      (SSet.toTop.map b (TopCat.toSSetObjEquiv _ m σ' t)) e₀).unique ⟨e₁, e₂⟩ ⟨rfl, rfl⟩
  · intro σ τ hστ
    obtain ⟨ρ, hρ⟩ := exists_continuous_lift h (TopCat.toSSetObjEquiv _ m σ)
      (TopCat.toSSetObjEquiv _ m τ)
      fun t => DFunLike.congr_fun (congrArg (TopCat.toSSetObjEquiv _ m) hστ) t
    refine ⟨(TopCat.toSSetObjEquiv _ m).symm ρ, ?_, ?_⟩ <;>
      refine (TopCat.toSSetObjEquiv _ m).injective (ContinuousMap.ext fun t => ?_)
    · exact (hρ t).1
    · exact (hρ t).2

end Export.SingularPullback
