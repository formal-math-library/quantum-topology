/-
Witnessed moves of the upper circles of a based diagram from small translates and small fingers.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.Families
import Canon.Lemmas.FloerApplications.Based.Moves
import Canon.Lemmas.FloerApplications.Signs.Finger.StepMoves
import Canon.Lemmas.FloerAnalysis.ISO.TransverseLift

/-!
# Witnessed moves from small moves, for based diagrams

A witnessed move of the upper circles of a based diagram is a chain of small translates by the
sine and of small fingers at tangencies, all off the basepoints and one witness, so that every
diagram on the way is admissible.  A relation of based diagrams that can be traced through
diffeomorphisms and holds for the two small moves therefore holds between the ends.

## Main definitions

* `FarFloer.Based.Isotopy.IsMoveRelation`: relations that can be traced through isotopies.
* `FarFloer.Based.Isotopy.IsTranslateInvariant`, `IsFingerInvariant`: the small moves.

## Main results

* `FarFloer.Based.Isotopy.IsMoveRelation.of_witnessedMove`: a witnessed move of the upper circles.
-/

noncomputable section

open Set Function Filter HeegaardFloer Manifold3 FloerAnalysis
open FloerAnalysis.Isotopy (IsCircleWitness IsBandFamily IsCircleSystem IsTransverse bandCurve
  waveGraph exists_periodic_isotopy isCircleSystem_comp_exp isTransverse_comp_exp
  disjoint_of_isotopy)
open FarFloer.Signs (isCircleSystem_core)
open scoped Manifold ContDiff Topology Real

namespace FarFloer.Based.Isotopy

/-- A relation of based diagrams that can be traced through isotopies: it is symmetric and
transitive, and it holds between admissible diagrams matched by a diffeomorphism. -/
structure IsMoveRelation (R : BasedDiagram → BasedDiagram → Prop) : Prop where
  /-- Symmetry. -/
  symm : ∀ {P Q}, R P Q → R Q P
  /-- Transitivity. -/
  trans : ∀ {P Q S}, R P Q → R Q S → R P S
  /-- Diffeomorphisms. -/
  diffeomorphism : ∀ {P Q} (e : P.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q.Surface),
    P.IsAdmissible → Q.IsAdmissible → P.IsPointedDiffeomorphism Q e → R P Q

/-- Diagrams on one surface with the same circles, as point sets, are related. -/
theorem IsMoveRelation.of_range_eq {R : BasedDiagram → BasedDiagram → Prop}
    (hR : IsMoveRelation R) {D : BasedDiagram} {a c a' c' : Fin D.d → Circle → D.Surface}
    {ha : IsDiagramFamily D a} {hc : IsDiagramFamily D c} {hx : CurveFamily.Crosses a c}
    {ha' : IsDiagramFamily D a'} {hc' : IsDiagramFamily D c'} {hx' : CurveFamily.Crosses a' c'}
    (hA : range (range ∘ a') = range (range ∘ a)) (hC : range (range ∘ c') = range (range ∘ c))
    (h : (withCircles ha hc hx).IsAdmissible) (h' : (withCircles ha' hc' hx').IsAdmissible) :
    R (withCircles ha hc hx) (withCircles ha' hc' hx') :=
  hR.diffeomorphism (P := withCircles ha hc hx) (Q := withCircles ha' hc' hx')
    (Diffeomorph.refl 𝓘(ℝ, ℂ) D.Surface ∞) h h'
    ⟨(BasedDiagram.isPointedDiffeomorphism_refl D).1, hA.symm, hC.symm, image_id _⟩

/-- `R` holds from upper circles with a witness, the cores of bands off the basepoints and the
witness, to their small translates by the sine. -/
def IsTranslateInvariant (R : BasedDiagram → BasedDiagram → Prop) : Prop :=
  ∀ (D : BasedDiagram) (Q : Set D.Surface) (G : Fin D.d → ℝ × ℝ → D.Surface)
    (hc : IsDiagramFamily D (bandCurve G 0)) (hx : CurveFamily.Crosses D.lower (bandCurve G 0)),
    Q.Finite → IsCircleWitness (range D.w) Q D.lower (bandCurve G 0) →
    IsBandFamily (range D.w ∪ Q) G →
    (∀ i u, Real.sin u = 0 → G i (u, 0) ∉ circleSet D.lower) →
    ∀ᶠ c in 𝓝[≠] (0 : ℝ), ∀ (hc' : IsDiagramFamily D (bandCurve G (c, 0)))
      (hx' : CurveFamily.Crosses D.lower (bandCurve G (c, 0))),
      R (withCircles (isDiagramFamily_lower D) hc hx)
        (withCircles (isDiagramFamily_lower D) hc' hx')

/-- `R` holds across small fingers at a tangency of cores with a witness. -/
def IsFingerInvariant (R : BasedDiagram → BasedDiagram → Prop) : Prop :=
  ∀ (D : BasedDiagram) (Q : Set D.Surface) (G : Fin D.d → ℝ × ℝ → D.Surface) (a : ℝ)
    (i₀ : Fin D.d) (u₀ : ℝ) (q : ℝ → ℝ) (ρ : ℝ),
    IsDiagramFamily D (bandCurve G 0) → Q.Finite →
    IsCircleWitness (range D.w) Q D.lower (bandCurve G 0) →
    IsBandFamily (range D.w ∪ Q) G →
    Signs.IsTangencyAt G (fun _ u => a * Real.sin u) (fun i => D.lower i ∘ Circle.exp) i₀ u₀ q ρ →
    ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ (h₁ : IsDiagramFamily D (bandCurve G (-(c * a), 0)))
      (x₁ : CurveFamily.Crosses D.lower (bandCurve G (-(c * a), 0)))
      (h₂ : IsDiagramFamily D (bandCurve G (c * a, 0)))
      (x₂ : CurveFamily.Crosses D.lower (bandCurve G (c * a, 0))),
      R (withCircles (isDiagramFamily_lower D) h₁ x₁) (withCircles (isDiagramFamily_lower D) h₂ x₂)

variable {D : BasedDiagram} {Q : Set D.Surface}

/-- The circles `c` are upper circles of a diagram on the surface of `D` with the witness `Q`. -/
structure IsNode (D : BasedDiagram) (Q : Set D.Surface) (c : Fin D.d → Circle → D.Surface) :
    Prop where
  /-- A family of a diagram. -/
  family : IsDiagramFamily D c
  /-- Crossing the lower circles. -/
  crosses : CurveFamily.Crosses D.lower c
  /-- With the witness. -/
  witness : IsCircleWitness (range D.w) Q D.lower c

/-- A node gives an admissible diagram. -/
theorem IsNode.isAdmissible {c : Fin D.d → Circle → D.Surface} (h : IsNode D Q c) :
    (withCircles (isDiagramFamily_lower D) h.family h.crosses).IsAdmissible :=
  isAdmissible_withCircles _ _ h.crosses h.witness

/-- Isotopic crossing families are nodes together. -/
theorem IsNode.move {c c' : Fin D.d → Circle → D.Surface} (h : IsNode D Q c) (hQ : Q.Finite)
    (hiso : IsSmoothCircleIsotopy (range D.w ∪ Q) c c')
    (hemb : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c' i))
    (hdis : Pairwise fun i j => Disjoint (range (c' i)) (range (c' j)))
    (hx : CurveFamily.Crosses D.lower c') : IsNode D Q c' :=
  have hK : IsClosed (range D.w ∪ Q) := ((finite_range D.w).union hQ).isClosed
  ⟨h.family.move hK subset_union_left hiso hemb hdis, hx, h.witness.move hK subset_rfl hiso⟩

/-- **A witnessed move of the upper circles keeps a relation** that holds for small translates
and small fingers. -/
theorem IsMoveRelation.of_witnessedMove {R : BasedDiagram → BasedDiagram → Prop}
    (hR : IsMoveRelation R) (htr : IsTranslateInvariant R) (hfi : IsFingerInvariant R)
    {c c' : Fin D.d → Circle → D.Surface} (hc : IsDiagramFamily D c) (hc' : IsDiagramFamily D c')
    (hx : CurveFamily.Crosses D.lower c) (hx' : CurveFamily.Crosses D.lower c')
    (h : IsWitnessedMove D ∅ D.lower c c') :
    R (withCircles (isDiagramFamily_lower D) hc hx)
      (withCircles (isDiagramFamily_lower D) hc' hx') := by
  obtain ⟨Q, hQ, hwit, hiso⟩ := h
  rw [union_empty] at hiso
  set K : Set D.Surface := range D.w ∪ Q
  have hK : IsClosed K := ((finite_range D.w).union hQ).isClosed
  set α : Fin D.d → ℝ → D.Surface := fun i => D.lower i ∘ Circle.exp
  have hα : IsCircleSystem ∅ α := isCircleSystem_comp_exp D.lower_isSmoothEmbedding
    D.lower_disjoint fun i => disjoint_empty _
  have hexp : ∀ (b : Fin D.d → Circle → D.Surface) i, range (b i ∘ Circle.exp) = range (b i) :=
    fun b i => Surjective.range_comp (f := Circle.exp) (fun u => ⟨_, Circle.exp_arg u⟩) (b i)
  have hmemα : ∀ {p}, p ∈ circleSet D.lower → ∃ j σ, α j σ = p := by
    intro p hp
    obtain ⟨j, hj⟩ := mem_iUnion.1 hp
    obtain ⟨σ, hσ⟩ := (hexp D.lower j).ge hj
    exact ⟨j, σ, hσ⟩
  set N : (Fin D.d → ℝ → D.Surface) → Fin D.d → Circle → D.Surface :=
    fun X i => Manifold.circleDescent (X i)
  have hNr : ∀ X, IsCircleSystem K X → ∀ i, range (N X i) = range (X i) := fun X hX i =>
    Manifold.range_circleDescent (hX.periodic i)
  have hNx : ∀ X, IsCircleSystem K X → IsTransverse α X →
      CurveFamily.Crosses D.lower (N X) := by
    intro X hX ht i j s u hsu
    have := ht.velocity_circleDescent hα hX i j s u
      (by simpa [α, N, Manifold.circleDescent_comp_exp] using hsu)
    simpa [α, N, Manifold.circleDescent_comp_exp] using this
  -- the relation between systems, and that it is one of small moves
  set T : (Fin D.d → ℝ → D.Surface) → (Fin D.d → ℝ → D.Surface) → Prop := fun X Y =>
    (IsNode D Q (N X) ↔ IsNode D Q (N Y)) ∧ ∀ (u : IsNode D Q (N X)) (v : IsNode D Q (N Y)),
      R (withCircles (isDiagramFamily_lower D) u.family u.crosses)
        (withCircles (isDiagramFamily_lower D) v.family v.crosses)
  have hrefl : ∀ {a b : Fin D.d → Circle → D.Surface} (u : IsNode D Q a) (v : IsNode D Q b),
      range (range ∘ b) = range (range ∘ a) →
      R (withCircles (isDiagramFamily_lower D) u.family u.crosses)
        (withCircles (isDiagramFamily_lower D) v.family v.crosses) := fun u v hab =>
    hR.of_range_eq rfl hab u.isAdmissible v.isAdmissible
  have hiff : ∀ X Y, IsCircleSystem K X → IsCircleSystem K Y → IsTransverse α X →
      IsTransverse α Y → IsSmoothCircleIsotopy K (N X) (N Y) →
      (IsNode D Q (N X) ↔ IsNode D Q (N Y)) := fun X Y hX hY hXt hYt hiso =>
    ⟨fun h => h.move hQ hiso (hY.isSmoothEmbedding_circleDescent ·)
        (fun i j hij => by simpa only [hNr Y hY] using hY.disjoint hij) (hNx Y hY hYt),
      fun h => h.move hQ (MOV.isSmoothCircleIsotopy_symm hiso)
        (hX.isSmoothEmbedding_circleDescent ·)
        (fun i j hij => by simpa only [hNr X hX] using hX.disjoint hij) (hNx X hX hXt)⟩
  have hT : Signs.HasSmallMoves K α T := by
    refine ⟨fun X Y hX hY hXt hYt hr => ?_, fun F hF hz₀ hFt => ?_,
      fun F a i₀ u₀ q ρ hF htan => ?_⟩
    · have hN : range (range ∘ N X) = range (range ∘ N Y) := congrArg range (funext fun i => by
        simp only [comp_apply, hNr X hX i, hNr Y hY i, hr i])
      refine ⟨hiff X Y hX hY hXt hYt ?_, fun u v => hrefl u v hN.symm⟩
      refine ⟨fun i p => N X i p.2,
        fun i => (hX.isSmoothEmbedding_circleDescent i).contMDiff.comp contMDiff_snd, rfl, hN,
        fun t _ => ⟨fun i => ⟨hX.isSmoothEmbedding_circleDescent i, ?_⟩, fun i j hij => ?_⟩⟩
      · show Disjoint (range (N X i)) K
        rw [hNr X hX]
        exact disjoint_left.2 fun x ⟨θ, hθ⟩ => hθ ▸ hX.notMem i θ
      · show Disjoint (range (N X i)) (range (N X j))
        simpa only [hNr X hX] using hX.disjoint hij
    · have hsys₀ : IsCircleSystem K fun i u => F i (u, 0) := isCircleSystem_core hF
      have hsmall : ∀ᶠ c in 𝓝[≠] (0 : ℝ), |c| < 1 := nhdsWithin_le_nhds
        ((continuous_abs.tendsto (0 : ℝ)).eventually_lt_const (by simp))
      have hev : ∀ᶠ c in 𝓝[≠] (0 : ℝ), ∀ (u : IsNode D Q (bandCurve F 0))
          (v : IsNode D Q (bandCurve F (c, 0))),
          R (withCircles (isDiagramFamily_lower D) u.family u.crosses)
            (withCircles (isDiagramFamily_lower D) v.family v.crosses) := by
        by_cases hnode : IsNode D Q (bandCurve F 0)
        · exact (htr D Q F hnode.family hnode.crosses hQ hnode.witness hF fun i u hu hm => by
              obtain ⟨j, σ, hσ⟩ := hmemα hm
              exact hz₀ i j σ u hu hσ).mono fun c hc _ v => hc v.family v.crosses
        · exact Eventually.of_forall fun c u => absurd u hnode
      filter_upwards [hev, hsmall] with c hc hc1 hsys htr'
      have hg : Signs.bandGraph F (fun _ => Real.sin) c = waveGraph F (c, 0) :=
        funext₂ fun i u => by simp [Signs.bandGraph, waveGraph, FloerAnalysis.Isotopy.wave]
      rw [hg] at hsys htr' ⊢
      rw [← Signs.waveGraph_zero] at hsys₀ hFt ⊢
      exact ⟨hiff _ _ hsys₀ hsys hFt htr'
        (hF.isSmoothCircleIsotopy_bandCurve (by simp) (by simpa using hc1)), hc⟩
    · have hsmall : ∀ᶠ c in 𝓝[>] (0 : ℝ), |c * a| < 1 := by
        have h : Tendsto (fun c : ℝ => |c * a|) (𝓝 0) (𝓝 0) := by
          simpa using ((continuous_id.mul continuous_const).abs).tendsto (0 : ℝ)
        exact nhdsWithin_le_nhds (h.eventually_lt_const one_pos)
      by_cases hcore : IsDiagramFamily D (bandCurve F 0) ∧
          IsCircleWitness (range D.w) Q D.lower (bandCurve F 0)
      · filter_upwards [hfi D Q F a i₀ u₀ q ρ hcore.1 hQ hcore.2 hF htan, hsmall]
          with c hc hca hsys hsys' ht ht'
        simp only [Signs.bandGraph_sin, neg_mul] at hsys hsys' ht ht' ⊢
        exact ⟨hiff _ _ hsys' hsys ht' ht (hF.isSmoothCircleIsotopy_bandCurve
          (by simpa using hca) (by simpa using hca)),
          fun u v => hc u.family u.crosses v.family v.crosses⟩
      · filter_upwards [hsmall] with c hca hsys hsys' ht ht'
        simp only [Signs.bandGraph_sin, neg_mul] at hsys hsys' ht ht' ⊢
        refine ⟨hiff _ _ hsys' hsys ht' ht (hF.isSmoothCircleIsotopy_bandCurve
          (by simpa using hca) (by simpa using hca)), fun u => absurd ?_ hcore⟩
        have hiso := hF.isSmoothCircleIsotopy_bandCurve (v := (-(c * a), 0)) (v' := 0)
          (by simpa using hca) (by simp)
        have hsys₀ : IsCircleSystem K (waveGraph F 0) := hF.isCircleSystem_waveGraph (by simp)
        exact ⟨u.family.move hK subset_union_left hiso
            (hsys₀.isSmoothEmbedding_circleDescent ·) (fun i j hij => by
              simpa only [bandCurve, Manifold.range_circleDescent (hsys₀.periodic _)]
                using hsys₀.disjoint hij),
          u.witness.move hK subset_rfl hiso⟩
  have key : ∀ {X Y}, Relation.EqvGen T X Y → T X Y := by
    intro X Y h
    induction h with
    | rel X Y h => exact h
    | refl X => exact ⟨Iff.rfl, fun u v => hrefl u v rfl⟩
    | symm X Y _ ih => exact ⟨ih.1.symm, fun u v => hR.symm (ih.2 v u)⟩
    | trans X Y W _ _ ih ih' =>
      exact ⟨ih.1.trans ih'.1, fun u w => hR.trans (ih.2 u (ih.1.1 u)) (ih'.2 (ih.1.1 u) w)⟩
  -- the isotopy as a family of periodic curves, transverse at both ends
  obtain ⟨γ, hγ, hγp, hsys, h0, h1⟩ := exists_periodic_isotopy hiso
  have hs0 := hsys 0 (by simp)
  have hs1 := hsys 1 (by simp)
  have hend : ∀ (b : Fin D.d → Circle → D.Surface) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      IsDiagramFamily D b → CurveFamily.Crosses D.lower b →
      (range fun i => range fun θ => γ i (t, θ)) = range (range ∘ b) →
      IsTransverse α fun i θ => γ i (t, θ) := by
    intro b t ht hb hbx heq
    refine (isTransverse_comp_exp D.lower_isSmoothEmbedding hb.isSmoothEmbedding hbx).of_range_eq
      (isCircleSystem_comp_exp (K := ∅) hb.isSmoothEmbedding hb.disjoint fun i => disjoint_empty _)
      (hsys t ht) fun i => ?_
    obtain ⟨j, hj⟩ := heq.le (mem_range_self i)
    exact ⟨j, hj.symm.trans (hexp b j).symm⟩
  have ht0 := hend c 0 (by simp) hc hx h0
  have ht1 := hend c' 1 (by simp) hc' hx' h1
  obtain ⟨hiff', hrel⟩ := key (Signs.eqvGen_of_isotopy hT hK (show (0 : ℝ) < 1 / 4 by norm_num)
    (by norm_num) hα hγ hsys hγp ht0 ht1)
  have hu : IsNode D Q c := ⟨hc, hx, hwit⟩
  have hv : IsNode D Q c' := hu.move hQ hiso hc'.isSmoothEmbedding hc'.disjoint hx'
  have hN0 : range (range ∘ N fun i θ => γ i (0, θ)) = range (range ∘ c) := by
    rw [← h0]
    exact congrArg range (funext fun i => hNr _ hs0 i)
  have hN1 : range (range ∘ N fun i θ => γ i (1, θ)) = range (range ∘ c') := by
    rw [← h1]
    exact congrArg range (funext fun i => hNr _ hs1 i)
  have hset0 : circleSet (N fun i θ => γ i (0, θ)) = circleSet c := by
    have := congrArg Set.sUnion hN0
    simpa only [Set.sUnion_range, Function.comp_apply, circleSet] using this
  have hu0 : IsNode D Q (N fun i θ => γ i (0, θ)) := by
    refine ⟨⟨fun i => hs0.isSmoothEmbedding_circleDescent i, fun i j hij => ?_, ?_, ?_⟩,
      hNx _ hs0 ht0, ?_⟩
    · simpa only [hNr _ hs0] using hs0.disjoint hij
    · rw [hset0]
      exact hc.w_notMem
    · rw [hset0]
      exact hc.component
    · obtain ⟨hd, F, G, hF, hG, hW⟩ := hwit
      exact ⟨by rwa [hset0], F, G, hF, hG.trans hN0.symm, hW⟩
  have hv1 := hiff'.1 hu0
  exact hR.trans (hR.trans (hrefl hu hu0 hN0) (hrel hu0 hv1)) (hrefl hv1 hv hN1.symm)

end FarFloer.Based.Isotopy

end
