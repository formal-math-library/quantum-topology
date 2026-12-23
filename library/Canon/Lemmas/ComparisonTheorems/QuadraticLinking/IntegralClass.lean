/-
An integral class of a glued space from relative classes of its two pieces.
-/
import Canon.Lemmas.Duality.RelativeRationalClasses
import Canon.Lemmas.RelativeCohomology.Excision
import Canon.FurtherNotions.ConnectingLift

/-!
# An integral class from relative classes of two pieces

Let a space `X` be made of two pieces `W` and `V` which meet in `M`.  Complex classes of the pairs
`(W, M)` and `(V, M)` which lift the coboundaries of one class of `H¹(M; ℂ/ℤ)` are together a
complex class of `X`, and it is the image of an integral class: the cochains of the pieces with
values in `ℂ/ℤ` whose coboundaries they are fit together.

## Main results

* `ComparisonTheorems.QuadraticLinking.exists_cochain_of_pieces`: cochains of the pieces fit together.
* `ComparisonTheorems.QuadraticLinking.exists_integral_cocycle`: the integral class.
-/

open scoped Manifold ContDiff
open Set Function AlgebraicTopology FurtherNotions

noncomputable section

namespace ComparisonTheorems.QuadraticLinking

section Cochains

variable {M W V X : Type} [TopologicalSpace M] [TopologicalSpace W] [TopologicalSpace V]
  [TopologicalSpace X] {j : C(M, W)} {k : C(M, V)} {f : C(W, X)} {g : C(V, X)}

/-- Cochains of two pieces with one restriction to their intersection are the restrictions of a
cochain of the whole space. -/
theorem exists_cochain_of_pieces {R : Type} [CommRing R] {A : Type} [AddCommGroup A] [Module R A]
    (hk : Topology.IsEmbedding k) (hf : Injective f) (hg : Injective g)
    (hjk : ∀ y, f (j y) = g (k y)) (hfg : ∀ w v, f w = g v → v ∈ range k) {n : ℕ}
    (φ : singularCochain W A n) (ψ : singularCochain V A n)
    (h : singularCochainMap R A n j φ = singularCochainMap R A n k ψ) :
    ∃ β : singularCochain X A n,
      singularCochainMap R A n f β = φ ∧ singularCochainMap R A n g β = ψ := by
  let γ := ψ - singularCochainMap R A n g (singularCochainExtend R A n f φ)
  have hγ : γ ∈ relativeCochains R V A (range k) n := by
    refine mem_relativeCochains_range_of_singularCochainMap_eq_zero hk ?_
    rw [map_sub, ← LinearMap.comp_apply, ← singularCochainMap_comp,
      show g.comp k = f.comp j from ContinuousMap.ext fun y => (hjk y).symm,
      singularCochainMap_comp, LinearMap.comp_apply,
      singularCochainMap_singularCochainExtend n f hf, h, sub_self]
  refine ⟨singularCochainExtend R A n f φ + singularCochainExtend R A n g γ, ?_, ?_⟩
  · rw [map_add, singularCochainMap_singularCochainExtend n f hf]
    refine add_eq_left.2 (funext fun τ => ?_)
    have h0 : singularCochainExtend R A n g γ ∈ relativeCochains R X A (range f) n :=
      singularCochainExtend_mem_relativeCochains n g hg (by rintro v ⟨w, hw⟩; exact hfg w v hw) hγ
    exact mem_relativeCochains_iff_forall.1 h0 _ fun t => by
      rw [toMap_toSSet_map]
      exact mem_range_self _
  · rw [map_add, singularCochainMap_singularCochainExtend n g hg]
    exact add_sub_cancel _ _

end Cochains

/-- The coefficients of the phases. -/
private abbrev Phase : Type := ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)

/-- The phase of a complex number. -/
private abbrev phase : ℂ →+ Phase := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℂ))

variable {M : Type} [TopologicalSpace M]
  {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  {V : Type} [TopologicalSpace V] [ChartedSpace (EuclideanHalfSpace 4) V]
  {X : Type} [TopologicalSpace X] {j : C(M, W)} {k : C(M, V)} {f : C(W, X)} {g : C(V, X)}

/-- **The integral class.**  Relative classes of two pieces which lift the coboundaries of one
class of their intersection are, up to relative coboundaries, the restrictions of a cocycle of the
whole space which differs from an integral cocycle by a coboundary. -/
theorem exists_integral_cocycle (hj : range j = (𝓡∂ 4).boundary W)
    (hk : range k = (𝓡∂ 4).boundary V) (hke : Topology.IsEmbedding k)
    (hf : Topology.IsEmbedding f) (hg : Topology.IsEmbedding g) (hjk : ∀ y, f (j y) = g (k y))
    (hfg : ∀ w v, f w = g v → v ∈ range k)
    (hfb : MapsTo f ((𝓡∂ 4).boundary W) (range g)) (hgb : MapsTo g ((𝓡∂ 4).boundary V) (range f))
    (E₁ : Surjective (relativeCohomology.map ℂ ℂ 2 f hfb))
    (E₂ : Surjective (relativeCohomology.map ℂ ℂ 2 g hgb))
    (E : Injective (relativeCohomology.map ℤ Phase 2 f hfb))
    {u : singularCohomologyB ℤ M Phase 1} {x₁ : relativeCocycles ℂ W ℂ ((𝓡∂ 4).boundary W) 2}
    {x₂ : relativeCocycles ℂ V ℂ ((𝓡∂ 4).boundary V) 2} (h₁ : IsConnectingLift j u x₁)
    (h₂ : IsConnectingLift k u x₂) :
    ∃ (n : singularCocyclesB ℤ X ℤ 2) (ξ : singularCocyclesB ℂ X ℂ 2),
      (fun s => ((n.1 s : ℤ) : ℂ)) - ξ.1 ∈ singularCoboundariesB ℂ X ℂ 2 ∧
      singularCochainMap ℂ ℂ 2 f ξ.1 - x₁.1 ∈ relativeCoboundaries ℂ W ℂ ((𝓡∂ 4).boundary W) 2 ∧
      singularCochainMap ℂ ℂ 2 g ξ.1 - x₂.1 ∈ relativeCoboundaries ℂ V ℂ ((𝓡∂ 4).boundary V) 2 := by
  obtain ⟨b₁, v₁, hb₁, hu₁, hx₁⟩ := h₁
  obtain ⟨b₂, v₂, hb₂, hu₂, hx₂⟩ := h₂
  -- the classes relative to the other piece
  obtain ⟨c₁, hc₁⟩ := E₁ (Submodule.Quotient.mk x₁)
  obtain ⟨c₂, hc₂⟩ := E₂ (Submodule.Quotient.mk x₂)
  obtain ⟨ξ₁, rfl⟩ := Submodule.Quotient.mk_surjective _ c₁
  obtain ⟨ξ₂, rfl⟩ := Submodule.Quotient.mk_surjective _ c₂
  obtain ⟨θ₁, hθ₁, hd₁⟩ := mem_relativeCoboundaries_succ_iff.1
    ((relativeCohomology.mk_eq_mk_iff _ _).1 hc₁)
  obtain ⟨θ₂, hθ₂, hd₂⟩ := mem_relativeCoboundaries_succ_iff.1
    ((relativeCohomology.mk_eq_mk_iff _ _).1 hc₂)
  -- one cochain of the whole space with values in the phases
  obtain ⟨w, hw⟩ : ∃ w, singularCoboundary ℤ M Phase 0 w = v₁.1 - v₂.1 :=
    singularCohomologyB.mk_eq_mk_iff.1 (hu₁.trans hu₂.symm)
  let w' := singularCochainExtend ℤ Phase 0 k w
  have hvan : ∀ {Y : Type} [TopologicalSpace Y] (h : C(M, Y)) {S : Set Y}
      (hS : ∀ y, h y ∈ S) {θ : singularCochain Y ℂ 1}, θ ∈ relativeCochains ℂ Y ℂ S 1 →
        singularCochainMap ℤ Phase 1 h (phase ∘ θ) = 0 := fun h S hS θ hθ => funext fun σ => by
    show phase (θ _) = 0
    rw [mem_relativeCochains_iff_forall.1 hθ _ fun t => by rw [toMap_toSSet_map]; exact hS _,
      map_zero]
  obtain ⟨β, hβ₁, hβ₂⟩ := exists_cochain_of_pieces (R := ℤ) hke hf.injective hg.injective hjk hfg
    (b₁ + phase ∘ θ₁) (b₂ + singularCoboundary ℤ V Phase 0 w' + phase ∘ θ₂) <| by
      rw [map_add, map_add, map_add, hvan j (fun y => hj ▸ mem_range_self y) hθ₁,
        hvan k (fun y => hk ▸ mem_range_self y) hθ₂, hb₁, hb₂,
        singularCochainMap_singularCoboundary, singularCochainMap_singularCochainExtend 0 k
          hke.injective, hw]
      abel
  -- it has the coboundary of the complex class on both pieces
  have hδ : ∀ {Y : Type} [TopologicalSpace Y] {n : ℕ} (θ : singularCochain Y ℂ n),
      singularCoboundary ℤ Y Phase n (phase ∘ θ) = phase ∘ singularCoboundary ℂ Y ℂ n θ :=
    fun θ => singularCoboundary_comp_addMonoidHom_ringChange ℂ ℤ phase θ
  have hδδ : ∀ {Y : Type} [TopologicalSpace Y] {n : ℕ} (θ : singularCochain Y Phase n),
      singularCoboundary ℤ Y Phase (n + 1) (singularCoboundary ℤ Y Phase n θ) = 0 :=
    fun θ => LinearMap.congr_fun (singularCoboundary_comp_singularCoboundary ℤ _ _ _) θ
  have hrel : ∀ {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] (h : C(Y, X)) (h' : C(Z, X))
      (ξ : relativeCocycles ℂ X ℂ (range h') 2) (ξ' : relativeCocycles ℂ X ℂ (range h) 2),
      singularCochainMap ℂ ℂ 2 h (ξ.1 + ξ'.1) = singularCochainMap ℂ ℂ 2 h ξ.1 :=
    fun h h' ξ ξ' => by
      rw [map_add]
      refine add_eq_left.2 (funext fun σ => ?_)
      exact mem_relativeCochains_iff_forall.1 ξ'.2.1 _ fun t => by
        rw [toMap_toSSet_map]
        exact mem_range_self _
  have hξ₁ : singularCochainMap ℂ ℂ 2 f (ξ₁.1 + ξ₂.1) = x₁.1 + singularCoboundary ℂ W ℂ 1 θ₁ :=
    (hrel f g ξ₁ ξ₂).trans (by rw [hd₁]; exact (add_sub_cancel _ _).symm)
  have hξ₂ : singularCochainMap ℂ ℂ 2 g (ξ₁.1 + ξ₂.1) = x₂.1 + singularCoboundary ℂ V ℂ 1 θ₂ := by
    rw [add_comm]
    exact (hrel g f ξ₂ ξ₁).trans (by rw [hd₂]; exact (add_sub_cancel _ _).symm)
  let ζ : singularCochain X Phase 2 :=
    phase ∘ (ξ₁.1 + ξ₂.1) - singularCoboundary ℤ X Phase 1 β
  have hζf : singularCochainMap ℤ Phase 2 f ζ = 0 := by
    have e : singularCochainMap ℤ Phase 2 f (phase ∘ (ξ₁.1 + ξ₂.1)) =
        phase ∘ singularCochainMap ℂ ℂ 2 f (ξ₁.1 + ξ₂.1) := rfl
    rw [map_sub, singularCochainMap_singularCoboundary, hβ₁, e, hξ₁, map_add, hδ,
      show singularCoboundary ℤ W Phase 1 b₁ = phase ∘ x₁.1 from funext hx₁]
    exact sub_eq_zero.2 (funext fun σ => map_add phase _ _)
  have hζg : singularCochainMap ℤ Phase 2 g ζ = 0 := by
    have e : singularCochainMap ℤ Phase 2 g (phase ∘ (ξ₁.1 + ξ₂.1)) =
        phase ∘ singularCochainMap ℂ ℂ 2 g (ξ₁.1 + ξ₂.1) := rfl
    rw [map_sub, singularCochainMap_singularCoboundary, hβ₂, e, hξ₂, map_add, map_add, hδ,
      show singularCoboundary ℤ V Phase 1 b₂ = phase ∘ x₂.1 from funext hx₂, hδδ, add_zero]
    exact sub_eq_zero.2 (funext fun σ => map_add phase _ _)
  have hζ : ζ ∈ relativeCocycles ℤ X Phase (range g) 2 := by
    refine ⟨mem_relativeCochains_range_of_singularCochainMap_eq_zero hg hζg,
      mem_singularCocycles_iff.2 ?_⟩
    rw [map_sub, hδ, hδδ, sub_zero, map_add, mem_singularCocycles_iff.1 ξ₁.2.2,
      mem_singularCocycles_iff.1 ξ₂.2.2, add_zero]
    exact funext fun σ => map_zero phase
  obtain ⟨η, -, hη⟩ := mem_relativeCoboundaries_succ_iff.1 <|
    (relativeCohomology.mk_eq_zero_iff
      (⟨ζ, hζ⟩ : relativeCocycles ℤ X Phase (range g) 2)).1 <| E <| by
      rw [map_zero]
      exact (relativeCohomology.mk_eq_zero_iff _).2 (by
        show singularCochainMap ℤ Phase 2 f ζ ∈ _
        rw [hζf]
        exact Submodule.zero_mem _)
  -- a complex cochain with these phases
  choose β' hβ' using fun σ => QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℂ))
    ((β + η) σ)
  have hphase : phase ∘ (ξ₁.1 + ξ₂.1 - singularCoboundary ℂ X ℂ 1 β') = 0 := by
    have e : singularCoboundary ℤ X Phase 1 (β + η) = phase ∘ singularCoboundary ℂ X ℂ 1 β' := by
      rw [← hδ, show phase ∘ β' = β + η from funext hβ']
    funext σ
    have e' := congrFun e σ
    rw [map_add, hη] at e'
    show phase (_ - _) = 0
    rw [map_sub, sub_eq_zero]
    refine Eq.trans ?_ e'
    exact (add_sub_cancel (singularCoboundary ℤ X Phase 1 β σ) _).symm
  have hint : ∀ σ, ∃ n : ℤ, (n : ℂ) = (ξ₁.1 + ξ₂.1 - singularCoboundary ℂ X ℂ 1 β') σ := fun σ => by
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1
      ((QuotientAddGroup.eq_zero_iff _).1 (congrFun hphase σ))
    exact ⟨n, by rw [← hn, zsmul_one]⟩
  choose n hn using hint
  have hξ : ξ₁.1 + ξ₂.1 ∈ singularCocyclesB ℂ X ℂ 2 := Submodule.add_mem _ ξ₁.2.2 ξ₂.2.2
  have hnc : (Int.castAddHom ℂ ∘ n : singularCochain X ℂ 2) =
      ξ₁.1 + ξ₂.1 - singularCoboundary ℂ X ℂ 1 β' := funext hn
  have hβδ : singularCoboundary ℂ X ℂ 2 (singularCoboundary ℂ X ℂ 1 β') = 0 :=
    LinearMap.congr_fun (singularCoboundary_comp_singularCoboundary ℂ _ _ _) β'
  refine ⟨⟨n, mem_singularCocycles_iff.2 (funext fun σ => Int.cast_injective (α := ℂ) ?_)⟩,
    ⟨_, hξ⟩, ⟨-β', ?_⟩, ?_, ?_⟩
  · have e := congrFun (singularCoboundary_comp_addMonoidHom_ringChange ℤ ℂ (Int.castAddHom ℂ) n) σ
    rw [hnc, map_sub, mem_singularCocycles_iff.1 hξ, hβδ, sub_zero] at e
    exact e.symm.trans Int.cast_zero.symm
  · rw [map_neg]
    exact (sub_eq_of_eq_add' (hnc.trans (sub_eq_add_neg _ _))).symm
  · exact mem_relativeCoboundaries_succ_iff.2 ⟨θ₁, hθ₁, (sub_eq_of_eq_add' hξ₁).symm⟩
  · exact mem_relativeCoboundaries_succ_iff.2 ⟨θ₂, hθ₂, (sub_eq_of_eq_add' hξ₂).symm⟩

end ComparisonTheorems.QuadraticLinking

end
