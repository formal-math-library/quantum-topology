/-
The signature defect of a vertical composite along a torus.
-/
import Canon.Lemmas.BordismPresentation.Signature.Model.ClosedBoundary
import Canon.Lemmas.BordismPresentation.Signature.Model.GoodWeights
import Canon.Lemmas.BordismPresentation.Signature.Model.TorusForm
import Canon.Lemmas.BordismPresentation.Signature.TargetInclusion
import Canon.Lemmas.BordismPresentation.Signature.Wall.AdditiveSplit
import Canon.Lemmas.BordismPresentation.Signature.Wall.Defect

/-!
# The defect along a torus

Let the middle 1-morphism of a vertical composite have a torus as its closed-up surface, with two
maps `q` and `a` to the circle whose classes take the value `1` on `(a, q)`.  If the class of `a`
extends over the bounding 3-manifold, that of `q` outside the piece of the second factor and that
of `q + m a` outside the piece of the first one, the signature of the composite is the sum of the
two signatures plus the sign of `m`.

## Main results

* `BordismPresentation.Signature.signature_eq_add_sign`.
* `BordismPresentation.Signature.isSignature_add_of_torus`: the case `m = 0`, on every part.
-/

open scoped Manifold ContDiff
open Set Function Module AlgebraicTopology Manifold BordismB BordismB.CSig
open BordismPresentation.SignatureLayer

noncomputable section

namespace BordismPresentation.Signature

/-- The signature of the whole and the classes on the edge of the two outsides of a composite
along a torus with `B(a, q) = 1`. -/
theorem signature_eq_add_sign_and_range_le {A B : Obj} {f g h : CSig.Hom A B} {x : TwoHom f g}
    {y : TwoHom g h} {z : TwoHom f h} {i₁ : x.bounding.carrier → z.bounding.carrier}
    {i₂ : y.bounding.carrier → z.bounding.carrier}
    (hg : IsPieceGluing ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))
      x.collarTarget y.collarSource x.bounding.orientation y.bounding.orientation
      z.bounding.orientation i₁ i₂)
    (T : g.closed.carrier ≃ₜ TorusCup.Torus) {q q₁ a : C(g.closed.carrier, UnitAddCircle)}
    {m : ℤ} (hq₁ : circleClass q₁ = circleClass ((1 : ℤ) • q + m • a))
    {G : C(↥(closure (range x.inclTarget)ᶜ), UnitAddCircle)}
    (hG : ∀ p hp, G ⟨x.inclTarget (g.boundaryIncl p), hp⟩ = q₁ p)
    {G' : C(↥(closure (range y.inclSource)ᶜ), UnitAddCircle)}
    (hG' : ∀ p hp, G' ⟨y.inclSource (g.boundaryIncl p), hp⟩ = q p)
    (ha : circleClass a ∈ LinearMap.range (singularCohomologyB.map ℝ ℝ 1 (boundaryMap g)))
    (hval : ∀ {σ : singularChain g.closed.carrier 2}, IsFundamentalCycle g.closed.orientation σ →
      singularChainBoundary g.closed.carrier 2 σ = 0 →
      ∀ {C : LinearMap.BilinForm ℝ (singularCohomologyB ℝ g.closed.carrier ℝ 1)},
        (∀ φ ψ : singularCocyclesB ℝ g.closed.carrier ℝ 1,
          C (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) =
            Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 1 1 φ.1 ψ.1) σ) →
        C (circleClass a) (circleClass q) = 1)
    (hedge : MapsTo x.inclTarget (((𝓡∂ 1).prod (𝓡∂ (1 + 1))).boundary g.bounding.carrier)
      (closure (range x.inclTarget)ᶜ))
    (hedge' : MapsTo y.inclSource (((𝓡∂ 1).prod (𝓡∂ (1 + 1))).boundary g.bounding.carrier)
      (closure (range y.inclSource)ᶜ)) :
    (∀ {s t u : ℤ}, Manifold.IsSignature 1 x.bounding.orientation s →
      Manifold.IsSignature 1 y.bounding.orientation t →
        Manifold.IsSignature 1 z.bounding.orientation u → u = s + t + SignType.sign m) ∧
      (m = 0 → LinearMap.range (singularCohomologyB.map ℝ ℝ 1
          (⟨hedge'.restrict,
            y.isRetractiblePiece_inclSource.1.continuous.restrict hedge'⟩ :
            C(↥(((𝓡∂ 1).prod (𝓡∂ (1 + 1))).boundary g.bounding.carrier),
              ↥(closure (range y.inclSource)ᶜ)))) ≤
        LinearMap.range (singularCohomologyB.map ℝ ℝ 1
          (⟨hedge.restrict, x.isRetractiblePiece_inclTarget.1.continuous.restrict hedge⟩ :
            C(↥(((𝓡∂ 1).prod (𝓡∂ (1 + 1))).boundary g.bounding.carrier),
              ↥(closure (range x.inclTarget)ᶜ))))) := by
  obtain ⟨k, hk⟩ := exists_boundaryHomeomorph g
  set D := ↥(((𝓡∂ 1).prod (𝓡∂ (1 + 1))).boundary g.bounding.carrier)
  let kS : C(D, g.closed.carrier) := ⟨k.symm, k.symm.continuous⟩
  let h₀ : D ≃ₜ TorusCup.Torus := k.symm.trans T
  have hkS : ∀ p : D, g.boundaryIncl (kS p) = (p : g.bounding.carrier) := fun p =>
    (hk (k.symm p)).symm.trans (congrArg Subtype.val (k.apply_symm_apply p))
  have hfd : FiniteDimensional ℝ (singularCohomologyB ℝ D ℝ 1) := by
    have : FiniteDimensional ℝ (singularCohomologyB ℝ (FlatTorus 2) ℝ 1) := by
      refine Module.Finite.of_surjective ((LinearMap.toSpanSingleton ℝ _
        (FlatTorus.windingClassOne ℝ)).coprod (LinearMap.toSpanSingleton ℝ _
        (FlatTorus.windingClassTwo ℝ))) fun v => ?_
      exact ⟨(_, _), (FlatTorus.eq_periodForm_smul_add_periodForm_smul ℝ v).symm⟩
    let f₁ : C(D, FlatTorus 2) := FlatTorus.ofProd.comp (h₀ : C(D, TorusCup.Torus))
    let f₂ : C(FlatTorus 2, D) := (h₀.symm : C(TorusCup.Torus, D)).comp FlatTorus.toProd
    refine Module.Finite.of_surjective (singularCohomologyB.map ℝ ℝ 1 f₁)
      fun v => ⟨singularCohomologyB.map ℝ ℝ 1 f₂ v, ?_⟩
    rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
      show f₂.comp f₁ = ContinuousMap.id D from ContinuousMap.ext fun p => h₀.symm_apply_apply p,
      singularCohomologyB.map_id]
    rfl
  have hx := x.isRetractiblePiece_inclTarget
  have hy := y.isRetractiblePiece_inclSource
  obtain ⟨zF, σ, C, hzF, hσ, hC, hiso, hform⟩ := hg.exists_signature_eq_sub_maslovIndexB
    finrank_closedModel finrank_closedModel hx hy hedge hedge' (-g.bounding.orientation)
    (preservesAt_neg_inclTarget x)
  -- the same cycle on the closed-up surface
  set σ' := singularChainPush 2 kS σ
  have hσ' : singularChainPush 2 (boundaryMap g) σ' =
      singularChainBoundary g.bounding.carrier (2 + 1) zF := by
    rw [← singularChainPush_comp]
    exact (congrArg (fun ι => singularChainPush 2 ι σ) (ContinuousMap.ext hkS)).trans hσ
  have hσ0 : singularChainBoundary D 2 σ = 0 := by
    refine singularChainPush_injective _ (f := (ContinuousMap.id g.bounding.carrier).restrict
      (((𝓡∂ 1).prod (𝓡∂ (1 + 1))).boundary g.bounding.carrier)) Subtype.val_injective ?_
    rw [← singularChainBoundary_singularChainPush, map_zero]
    exact (congrArg _ hσ).trans (singularChainBoundary_pred_singularChainBoundary (2 + 1) zF)
  have hσ'0 : singularChainBoundary g.closed.carrier 2 (-σ') = 0 := by
    rw [map_neg, singularChainBoundary_singularChainPush, hσ0, map_zero, neg_zero]
  -- the classes on the edge
  let P : singularCohomologyB ℝ g.closed.carrier ℝ 1 →ₗ[ℝ] singularCohomologyB ℝ D ℝ 1 :=
    singularCohomologyB.map ℝ ℝ 1 kS
  let C₀ : LinearMap.BilinForm ℝ (singularCohomologyB ℝ g.closed.carrier ℝ 1) :=
    -(C.compl₁₂ P P)
  have hC₀ : C₀ (circleClass a) (circleClass q) = 1 := by
    refine hval (isFundamentalCycle_closed_of_boundary g hzF hσ') hσ'0 fun φ ψ => ?_
    show -C (singularCohomologyB.map ℝ ℝ 1 kS _) (singularCohomologyB.map ℝ ℝ 1 kS _) = _
    rw [singularCohomologyB.map_mk, singularCohomologyB.map_mk, hC, coe_singularCocycleMap,
      coe_singularCocycleMap, map_neg, cochainCup_eq_cochainCupAux,
      ← singularCochainMap_cochainCupAux, linearCombination_singularCochainMap_eq]
  have hqa : C (circleClass (a.comp kS)) (circleClass (q.comp kS)) = -1 := by
    rw [circleClass_comp, circleClass_comp, ← neg_eq_iff_eq_neg]
    exact hC₀
  have hC' : ∀ φ ψ : singularCocyclesB ℝ D ℝ 1,
      C (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) =
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 1 1 φ.1 ψ.1) σ :=
    fun φ ψ => (hC φ ψ).trans (by rw [cochainCup_eq_cochainCupAux])
  have hnb : ∀ w : singularChain D 3, singularChainBoundary D 3 w ≠ σ := fun w hw => by
    obtain ⟨φ, hφ⟩ := singularCohomologyB.exists_mk_eq (circleClass (a.comp kS))
    obtain ⟨ψ, hψ⟩ := singularCohomologyB.exists_mk_eq (circleClass (q.comp kS))
    rw [← hφ, ← hψ, hC, ← hw, linearCombination_cochainCupAux_boundary (R := ℝ)
      (LinearMap.mul ℝ ℝ) (p := 1) (q := 1) (N := 3) rfl φ.1 ψ.1 w,
      mem_singularCocycles_iff.1 φ.2, mem_singularCocycles_iff.1 ψ.2] at hqa
    simp only [map_zero, LinearMap.zero_apply, linearCombination_zero_cochain, smul_zero,
      add_zero] at hqa
    exact absurd hqa (by norm_num)
  obtain ⟨halt, hspan₀, hne₀⟩ := exists_torus_form h₀ hσ0 hnb hC'
  have hind : ∀ r r' : ℝ, r • circleClass (q.comp kS) + r' • circleClass (a.comp kS) = 0 →
      r = 0 ∧ r' = 0 := by
    intro r r' e
    have e₁ := congrArg (C (circleClass (a.comp kS))) e
    have e₂ := congrArg (fun v => C v (circleClass (q.comp kS))) e
    simp only [map_add, map_smul, map_zero, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.zero_apply, smul_eq_mul, hqa, halt _, mul_zero, add_zero, zero_add] at e₁ e₂
    exact ⟨by linarith, by linarith⟩
  have hG₁ : circleClass (q₁.comp kS) ∈ LinearMap.range (singularCohomologyB.map ℝ ℝ 1
      (⟨hedge.restrict, hx.1.continuous.restrict hedge⟩ :
        C(D, ↥(closure (range x.inclTarget)ᶜ)))) := by
    refine circleClass_mem_range (G := G) fun p => ?_
    refine Eq.trans ?_ (hG (kS p) (by rw [hkS]; exact hedge p.2))
    exact congrArg G (Subtype.ext (congrArg x.inclTarget (hkS p).symm))
  have hG₁' : circleClass ((1 : ℤ) • q.comp kS + m • a.comp kS) ∈ LinearMap.range
      (singularCohomologyB.map ℝ ℝ 1 (⟨hedge.restrict, hx.1.continuous.restrict hedge⟩ :
        C(D, ↥(closure (range x.inclTarget)ᶜ)))) := by
    rw [show (1 : ℤ) • q.comp kS + m • a.comp kS = ((1 : ℤ) • q + m • a).comp kS from rfl,
      circleClass_comp, ← hq₁, ← circleClass_comp]
    exact hG₁
  have hG₂ : circleClass (q.comp kS) ∈ LinearMap.range (singularCohomologyB.map ℝ ℝ 1
      (⟨hedge'.restrict, hy.1.continuous.restrict hedge'⟩ :
        C(D, ↥(closure (range y.inclSource)ᶜ)))) := by
    refine circleClass_mem_range (G := G') fun p => ?_
    refine Eq.trans ?_ (hG' (kS p) (by rw [hkS]; exact hedge' p.2))
    exact congrArg G' (Subtype.ext (congrArg y.inclSource (hkS p).symm))
  obtain ⟨-, hμ⟩ := maslovIndexB_torusLines h₀ hσ0 hnb hC' hind (hiso _ (Or.inl rfl))
    (hiso _ (Or.inr (Or.inl rfl))) (hiso _ (Or.inr (Or.inr rfl))) (n := 1) (m := m) one_ne_zero
    hG₁'
    hG₂
    (by
      obtain ⟨v, hv⟩ := ha
      refine ⟨v, ?_⟩
      rw [circleClass_comp, ← hv, ← LinearMap.comp_apply, ← singularCohomologyB.map_comp]
      congr 2
      exact ContinuousMap.ext fun p => (hkS p).symm)
  refine ⟨fun {s t u} hs ht hu => ?_, fun hm => ?_⟩
  swap
  · subst hm
    obtain ⟨hspan, hne⟩ := span_and_ne_zero_of_independent halt hspan₀ hne₀ hind
    rw [zero_smul, add_zero, one_smul] at hG₁'
    rw [eq_span_of_isotropic halt hspan hne (hiso _ (Or.inr (Or.inl rfl))) hG₂
      fun e => hne (by simp [e]), Submodule.span_le, singleton_subset_iff]
    exact hG₁'
  rw [hform hs ht hu, hμ, sub_neg_eq_add, ← LinearMap.IsAlt.neg halt, hqa, neg_neg, mul_one,
    Int.cast_one, one_mul]
  congr 1
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · rw [sign_neg hm, sign_neg (Int.cast_lt_zero.2 hm)]
  · simp
  · rw [sign_pos hm, sign_pos (Int.cast_pos.2 hm)]

/-- **The defect along a torus.**  If `B(a, q) = 1` on the closed-up surface of the middle, `a`
extends over its bounding 3-manifold, `q + m a` outside the piece of the first factor and `q`
outside that of the second one, the signature of the composite exceeds the sum by the sign of
`m`. -/
theorem signature_eq_add_sign {A B : Obj} {f g h : CSig.Hom A B} {x : TwoHom f g}
    {y : TwoHom g h} {z : TwoHom f h} (hv : x.IsVerticalGluing y z)
    (T : g.closed.carrier ≃ₜ TorusCup.Torus) {q q₁ a : C(g.closed.carrier, UnitAddCircle)}
    {m : ℤ} (hq₁ : circleClass q₁ = circleClass ((1 : ℤ) • q + m • a))
    {G : C(↥(closure (range x.inclTarget)ᶜ), UnitAddCircle)}
    (hG : ∀ p hp, G ⟨x.inclTarget (g.boundaryIncl p), hp⟩ = q₁ p)
    {G' : C(↥(closure (range y.inclSource)ᶜ), UnitAddCircle)}
    (hG' : ∀ p hp, G' ⟨y.inclSource (g.boundaryIncl p), hp⟩ = q p)
    (ha : circleClass a ∈ LinearMap.range (singularCohomologyB.map ℝ ℝ 1 (boundaryMap g)))
    (hval : ∀ {σ : singularChain g.closed.carrier 2}, IsFundamentalCycle g.closed.orientation σ →
      singularChainBoundary g.closed.carrier 2 σ = 0 →
      ∀ {C : LinearMap.BilinForm ℝ (singularCohomologyB ℝ g.closed.carrier ℝ 1)},
        (∀ φ ψ : singularCocyclesB ℝ g.closed.carrier ℝ 1,
          C (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) =
            Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 1 1 φ.1 ψ.1) σ) →
        C (circleClass a) (circleClass q) = 1)
    {s t u : ℤ} (hs : Manifold.IsSignature 1 x.bounding.orientation s)
    (ht : Manifold.IsSignature 1 y.bounding.orientation t)
    (hu : Manifold.IsSignature 1 z.bounding.orientation u) :
    u = s + t + SignType.sign m := by
  obtain ⟨j₁, j₂, i₁, i₂, κ₁, κ₂, -, hg, -⟩ := hv
  exact (signature_eq_add_sign_and_range_le hg T hq₁ hG hG' ha hval
    (x.isRetractiblePiece_inclTarget.mapsTo_closure_compl x.bounding)
    (y.isRetractiblePiece_inclSource.mapsTo_closure_compl y.bounding)).1 hs ht hu

/-- **Without twist the signatures add on every part.**  If `B(a, q) = 1`, `a` extends over the
bounding 3-manifold and `q` outside both pieces, the signatures of the parts of the composite
are the sums of those of the parts of the factors. -/
theorem isSignature_add_of_torus {A B : Obj} {f g h : CSig.Hom A B} {x : TwoHom f g}
    {y : TwoHom g h} {z : TwoHom f h} {i₁ : x.bounding.carrier → z.bounding.carrier}
    {i₂ : y.bounding.carrier → z.bounding.carrier}
    (hg : IsPieceGluing ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))
      x.collarTarget y.collarSource x.bounding.orientation y.bounding.orientation
      z.bounding.orientation i₁ i₂)
    (T : g.closed.carrier ≃ₜ TorusCup.Torus) {q q₁ a : C(g.closed.carrier, UnitAddCircle)}
    (hq₁ : circleClass q₁ = circleClass q)
    {G : C(↥(closure (range x.inclTarget)ᶜ), UnitAddCircle)}
    (hG : ∀ p hp, G ⟨x.inclTarget (g.boundaryIncl p), hp⟩ = q₁ p)
    {G' : C(↥(closure (range y.inclSource)ᶜ), UnitAddCircle)}
    (hG' : ∀ p hp, G' ⟨y.inclSource (g.boundaryIncl p), hp⟩ = q p)
    (ha : circleClass a ∈ LinearMap.range (singularCohomologyB.map ℝ ℝ 1 (boundaryMap g)))
    (hval : ∀ {σ : singularChain g.closed.carrier 2}, IsFundamentalCycle g.closed.orientation σ →
      singularChainBoundary g.closed.carrier 2 σ = 0 →
      ∀ {C : LinearMap.BilinForm ℝ (singularCohomologyB ℝ g.closed.carrier ℝ 1)},
        (∀ φ ψ : singularCocyclesB ℝ g.closed.carrier ℝ 1,
          C (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) =
            Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 1 1 φ.1 ψ.1) σ) →
        C (circleClass a) (circleClass q) = 1)
    (V : TopologicalSpace.Opens z.bounding.carrier) (hV : IsClosed (V : Set z.bounding.carrier))
    {s t : ℤ}
    (hs : Manifold.IsSignature 1
      (x.bounding.orientation.restrictOpens ⟨i₁ ⁻¹' V, V.2.preimage hg.1.1⟩) s)
    (ht : Manifold.IsSignature 1
      (y.bounding.orientation.restrictOpens ⟨i₂ ⁻¹' V, V.2.preimage hg.1.2⟩) t) :
    Manifold.IsSignature 1 (z.bounding.orientation.restrictOpens V) (s + t) := by
  have hedge := x.isRetractiblePiece_inclTarget.mapsTo_closure_compl x.bounding
  have hedge' := y.isRetractiblePiece_inclSource.mapsTo_closure_compl y.bounding
  exact IsPieceGluing.isSignature_add_of_outer_range_le finrank_closedModel hg
    x.isRetractiblePiece_inclTarget y.isRetractiblePiece_inclSource hedge hedge'
    ((signature_eq_add_sign_and_range_le (m := 0) hg T
      (by rw [zero_smul, add_zero, one_smul, hq₁]) hG hG' ha hval hedge hedge').2 rfl) V hV hs ht

end BordismPresentation.Signature
