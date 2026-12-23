/-
Concordances composed with tracks: rooted graphs.
-/
import Canon.BarNatan.MovieMap.Proofs.Consequences
import Canon.Bridge.Proofs.Knot.Movie.Exist.NoLocalMax
import Canon.Bridge.Proofs.LevineZemke.Labelling
import Canon.ClarkMorrisonWalker.Presentation
import Canon.Knot.RibbonConcordance
import Canon.Lemmas.Knot.Cobordism.IsotopyTrack
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerAttach
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerBridge
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerCover

/-!
# Concordances composed with tracks

A concordance of links, composed with the tracks of two isotopies, is again made of annuli from
the bottom: each component of its surface meets the bottom.  So a graph that labels it has a
lower vertex in every component.

## Main results

* `Knot.LinkCobordism.IsLabelledBy.isRooted`;
* `Knot.LinkCobordism.IsConcordance.meetsBottom_tracks`;
* `Knot.LinkCobordism.IsRibbonConcordance.of_isMovieClosed`: what is closed under movies without
  deaths holds of ribbon concordances between chosen diagrams.
-/

noncomputable section

open scoped Manifold Topology ContDiff ContinuousMap unitInterval
open Set Function

namespace Knot.LinkCobordism

variable {n₀ n₁ n₂ : ℕ}
  {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
  {L₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₂}

/-- Every component of the surface has a point at the height `0`. -/
def MeetsBottom (S : LinkCobordism L₀ L₁) : Prop :=
  ∀ p : S.surface, ∃ q ∈ connectedComponent p, q.1.2 = 0

/-- A graph that labels a surface each component of which meets the bottom is rooted. -/
theorem IsLabelledBy.isRooted {S : LinkCobordism L₀ L₁} {g : SaddleGraph (Fin n₀) (Fin n₁)}
    (hS : S.MeetsBottom) (h : S.IsLabelledBy g) : g.IsRooted := by
  obtain ⟨f, hf, hsurj, hbot, -⟩ := h
  intro b
  obtain ⟨p, hp⟩ := hsurj (g.component (.inr b))
  obtain ⟨q, hq, h0⟩ := hS p
  obtain ⟨i, θ, hi⟩ := S.exists_eq_of_snd_eq_zero q.2 h0
  exact ⟨i, (hbot q i θ hi).symm.trans ((hf.apply_eq_of_isPreconnected
    isPreconnected_connectedComponent hq mem_connectedComponent).trans hp)⟩

/-- The lower half of a stack is the lower surface. -/
def stackLowerHomeomorph (S : LinkCobordism L₀ L₁) (S' : LinkCobordism L₁ L₂) :
    {p : (S.stack S').surface | p.1.2 ≤ 1 / 2} ≃ₜ S.surface where
  toFun p := ⟨(p.1.1.1, 2 * p.1.1.2 + 0),
    ((stack_isPieceOn_left S S' _ p.2 _).1).1 p.1.2.1,
    show 0 ≤ 2 * p.1.1.2 + 0 by linarith [show 0 ≤ p.1.1.2 from p.1.2.2.1],
    show 2 * p.1.1.2 + 0 ≤ 1 by linarith [show p.1.1.2 ≤ 1 / 2 from p.2]⟩
  invFun q := ⟨⟨(q.1.1, q.1.2 / 2),
      ((stack_isPieceOn_left S S' _
        (show q.1.2 / 2 ≤ 1 / 2 by linarith [show q.1.2 ≤ 1 from q.2.2.2]) _).1).2
        (by rw [show 2 * (q.1.2 / 2) + 0 = q.1.2 by ring]; exact q.2.1),
      show 0 ≤ q.1.2 / 2 by linarith [show 0 ≤ q.1.2 from q.2.2.1],
      show q.1.2 / 2 ≤ 1 by linarith [show q.1.2 ≤ 1 from q.2.2.2]⟩,
    show q.1.2 / 2 ≤ 1 / 2 by linarith [show q.1.2 ≤ 1 from q.2.2.2]⟩
  left_inv p := Subtype.ext (Subtype.ext (Prod.ext rfl (by simp)))
  right_inv q := Subtype.ext (Prod.ext rfl (by simp; ring))
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _
  continuous_invFun := Continuous.subtype_mk (Continuous.subtype_mk (by fun_prop) _) _

/-- The upper half of a stack is the upper surface. -/
def stackUpperHomeomorph (S : LinkCobordism L₀ L₁) (S' : LinkCobordism L₁ L₂) :
    {p : (S.stack S').surface | 1 / 2 ≤ p.1.2} ≃ₜ S'.surface where
  toFun p := ⟨(p.1.1.1, 2 * p.1.1.2 + -1),
    ((stack_isPieceOn_right S S' _ p.2 _).1).1 p.1.2.1,
    show 0 ≤ 2 * p.1.1.2 + -1 by linarith [show 1 / 2 ≤ p.1.1.2 from p.2],
    show 2 * p.1.1.2 + -1 ≤ 1 by linarith [show p.1.1.2 ≤ 1 from p.1.2.2.2]⟩
  invFun q := ⟨⟨(q.1.1, (q.1.2 + 1) / 2),
      ((stack_isPieceOn_right S S' _
        (show 1 / 2 ≤ (q.1.2 + 1) / 2 by linarith [show 0 ≤ q.1.2 from q.2.2.1]) _).1).2
        (by rw [show 2 * ((q.1.2 + 1) / 2) + -1 = q.1.2 by ring]; exact q.2.1),
      show 0 ≤ (q.1.2 + 1) / 2 by linarith [show 0 ≤ q.1.2 from q.2.2.1],
      show (q.1.2 + 1) / 2 ≤ 1 by linarith [show q.1.2 ≤ 1 from q.2.2.2]⟩,
    show 1 / 2 ≤ (q.1.2 + 1) / 2 by linarith [show 0 ≤ q.1.2 from q.2.2.1]⟩
  left_inv p := Subtype.ext (Subtype.ext (Prod.ext rfl (by simp)))
  right_inv q := Subtype.ext (Prod.ext rfl (by simp; ring))
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _
  continuous_invFun := Continuous.subtype_mk (Continuous.subtype_mk (by fun_prop) _) _

/-- A stack of surfaces whose components meet the bottom has the same property. -/
theorem MeetsBottom.stack {S : LinkCobordism L₀ L₁} {S' : LinkCobordism L₁ L₂}
    (hS : S.MeetsBottom) (hS' : S'.MeetsBottom) : (S.stack S').MeetsBottom := by
  have hl : ∀ p : S.surface,
      ∃ q ∈ connectedComponent ((S.stackLowerHomeomorph S').symm p).1, q.1.2 = 0 := fun p => by
    obtain ⟨q, hq, h0⟩ := hS p
    exact ⟨_, (continuous_subtype_val.comp (S.stackLowerHomeomorph S').symm.continuous
      ).image_connectedComponent_subset p (mem_image_of_mem _ hq),
      show q.1.2 / 2 = 0 by rw [h0, zero_div]⟩
  intro p
  rcases le_or_gt p.1.2 (1 / 2) with h | h
  · simpa using hl (S.stackLowerHomeomorph S' ⟨p, h⟩)
  · obtain ⟨q, hq, h0⟩ := hS' (S.stackUpperHomeomorph S' ⟨p, h.le⟩)
    have hq' := (continuous_subtype_val.comp (S.stackUpperHomeomorph S').symm.continuous
      ).image_connectedComponent_subset _ (mem_image_of_mem _ hq)
    rw [Function.comp_apply, Homeomorph.symm_apply_apply] at hq'
    have hseam : ((S.stackUpperHomeomorph S').symm q).1.1.2 ≤ 1 / 2 :=
      show (q.1.2 + 1) / 2 ≤ 1 / 2 by rw [h0]; norm_num
    obtain ⟨r, hr, hr0⟩ := hl (S.stackLowerHomeomorph S' ⟨_, hseam⟩)
    rw [Homeomorph.symm_apply_apply] at hr
    exact ⟨r, connectedComponent_eq hq' ▸ hr, hr0⟩

/-- The components of a concordance meet the bottom. -/
theorem IsConcordance.meetsBottom {S : LinkCobordism L₀ L₁} (h : S.IsConcordance) :
    S.MeetsBottom := fun p => by
  obtain ⟨q, hq, h0⟩ := (h p p.2).2.1
  rw [connectedComponentIn_eq_image p.2] at hq
  obtain ⟨q, hq, rfl⟩ := hq
  exact ⟨q, hq, h0⟩

/-- A surface whose levels are a smooth family of links is that family of circles times the
interval. -/
theorem exists_homeomorph_of_levels {S : LinkCobordism L₀ L₁} {n : ℕ}
    (Ψ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hΨ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Ψ p.1 i p.2)
    (hlev : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (x, t) ∈ S.carrier ↔ x ∈ (Ψ t).carrier) :
    ∃ h : I × (Fin n × AddCircle (2 * Real.pi)) ≃ₜ S.surface,
      ∀ z, (h z).1.2 = (z.1 : ℝ) := by
  let F : I × (Fin n × AddCircle (2 * Real.pi)) → S.surface := fun z =>
    ⟨(((Ψ z.1).periodic z.2.1).lift z.2.2, z.1), by
      obtain ⟨θ, hθ⟩ := QuotientAddGroup.mk_surjective z.2.2
      refine ⟨(hlev z.1 z.1.2 _).2 (mem_iUnion.2 ⟨z.2.1, θ, ?_⟩), z.1.2⟩
      rw [← hθ]
      exact (((Ψ z.1).periodic z.2.1).lift_coe θ).symm⟩
  have hFc : Continuous F := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ (by fun_prop)) _
    refine (IsOpenQuotientMap.id.prodMap
      (IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk)).continuous_comp_iff.1 ?_
    show Continuous fun z : I × (Fin n × ℝ) => Ψ z.1 z.2.1 z.2.2
    refine (Homeomorph.prodComm _ _).comp_continuous_iff'.1 ?_
    refine (Homeomorph.prodAssoc _ _ _).symm.comp_continuous_iff'.1 ?_
    refine continuous_prod_of_discrete_left.2 fun i => ?_
    exact (hΨ i).continuous.comp
      ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)
  have hbij : Bijective F := by
    refine ⟨?_, ?_⟩
    · rintro ⟨t, i, a⟩ ⟨t', i', a'⟩ h
      have h' := congrArg Subtype.val h
      obtain rfl : t = t' := Subtype.ext (congrArg Prod.snd h')
      obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective a
      obtain ⟨θ', rfl⟩ := QuotientAddGroup.mk_surjective a'
      obtain ⟨rfl, k, hk⟩ := (Ψ t).injective (congrArg Prod.fst h' :)
      refine Prod.ext rfl (Prod.ext rfl ?_)
      refine QuotientAddGroup.eq.2 (AddSubgroup.mem_zmultiples_iff.2 ⟨-k, ?_⟩)
      rw [zsmul_eq_mul]
      push_cast
      linarith
    · rintro ⟨⟨x, t⟩, hx, ht⟩
      obtain ⟨i, θ, hθ⟩ := mem_iUnion.1 ((hlev t ht x).1 hx)
      exact ⟨(⟨t, ht⟩, i, (θ : AddCircle (2 * Real.pi))), Subtype.ext (Prod.ext hθ rfl)⟩
  have : Fact ((0 : ℝ) < 2 * Real.pi) := ⟨by positivity⟩
  exact ⟨hFc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hbij), fun z => rfl⟩

/-- The components of a surface whose levels are a family of links meet the bottom. -/
theorem meetsBottom_of_levels {S : LinkCobordism L₀ L₁} {n : ℕ}
    (Ψ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hΨ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Ψ p.1 i p.2)
    (hlev : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (x, t) ∈ S.carrier ↔ x ∈ (Ψ t).carrier) :
    S.MeetsBottom := fun p => by
  obtain ⟨h, ht⟩ := exists_homeomorph_of_levels Ψ hΨ hlev
  obtain ⟨⟨u, k⟩, rfl⟩ := h.surjective p
  refine ⟨h (0, k), ?_, ht _⟩
  exact (isPreconnected_range (f := fun v : I => h (v, k))
    (h.continuous.comp (continuous_id.prodMk continuous_const))).subset_connectedComponent
      ⟨u, rfl⟩ ⟨0, rfl⟩

/-- A surface whose levels are a family of links, stacked on another surface, shrinks into the
seam. -/
theorem nonempty_homotopyEquiv_stack_levels (S : LinkCobordism L₀ L₁)
    {S' : LinkCobordism L₁ L₂} {n : ℕ}
    (Ψ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hΨ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Ψ p.1 i p.2)
    (hlev : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (x, t) ∈ S'.carrier ↔ x ∈ (Ψ t).carrier) :
    Nonempty (S.surface ≃ₕ (S.stack S').surface) := by
  obtain ⟨h, ht⟩ := exists_homeomorph_of_levels Ψ hΨ hlev
  set e := h.trans (S.stackUpperHomeomorph S').symm
  have het : ∀ z, (e z).1.1.2 = ((z.1 : ℝ) + 1) / 2 := fun z =>
    show ((h z).1.2 + 1) / 2 = _ by rw [ht]
  have hc : Continuous fun p : (S.stack S').surface => p.1.2 :=
    continuous_snd.comp continuous_subtype_val
  obtain ⟨E⟩ := Canon.exists_homotopyEquiv_of_part
    (A := {p : (S.stack S').surface | p.1.2 ≤ 1 / 2}) (P := {p | 1 / 2 ≤ p.1.2})
    (isClosed_le hc continuous_const) (isClosed_le continuous_const hc)
    (eq_univ_of_forall fun p => le_total p.1.2 (1 / 2))
    ⟨fun q => e (unitInterval.symm q.1 * (e.symm q.2).1, (e.symm q.2).2), by fun_prop⟩
    (fun x => by simp)
    (fun x => by
      show (e _).1.1.2 ≤ 1 / 2
      rw [het]
      simp)
    fun s x hx => by
      have h0 : ((e.symm x).1 : ℝ) = 0 := by
        have h1 := het (e.symm x)
        rw [e.apply_symm_apply] at h1
        linarith [show x.1.1.2 ≤ 1 / 2 from hx, (e.symm x).1.2.1]
      show e _ = x
      conv_rhs => rw [← e.apply_symm_apply x]
      exact congrArg e (Prod.ext (Subtype.ext (by simp [h0])) rfl)
  exact ⟨(S.stackLowerHomeomorph S').symm.toHomotopyEquiv.trans E⟩

/-- Isotopic cobordisms have homeomorphic surfaces. -/
theorem IsotopicB.nonempty_homeomorph_surface {S S' : LinkCobordism L₀ L₁}
    (h : S.IsotopicB S') : Nonempty (S.surface ≃ₜ S'.surface) := by
  obtain ⟨ψ, -, -, hfix, him, -⟩ := h
  have hslab : ∀ p, (0 ≤ (ψ 1 p).2 ∧ (ψ 1 p).2 ≤ 1) ↔ 0 ≤ p.2 ∧ p.2 ≤ 1 := fun p => by
    by_cases hp : p.2 ≤ 0 ∨ 1 ≤ p.2
    · rw [hfix 1 p hp]
    · have hq : ¬((ψ 1 p).2 ≤ 0 ∨ 1 ≤ (ψ 1 p).2) := fun hq =>
        hp (by rwa [(ψ 1).injective (hfix 1 (ψ 1 p) hq)] at hq)
      push Not at hp hq
      exact iff_of_true ⟨hq.1.le, hq.2.le⟩ ⟨hp.1.le, hp.2.le⟩
  refine ⟨((ψ 1).toHomeomorph.image S.surface).trans (Homeomorph.setCongr ?_)⟩
  show ψ 1 '' (S.carrier ∩ {p | 0 ≤ p.2 ∧ p.2 ≤ 1}) = S'.carrier ∩ _
  rw [← him, ← image_inter_preimage]
  exact congrArg _ (congrArg _ (Set.ext fun p => (hslab p).symm))

/-- A surface and the reversed one are homeomorphic. -/
theorem nonempty_homeomorph_reverse_surface (S : LinkCobordism L₀ L₁) :
    Nonempty (S.surface ≃ₜ S.reverse.surface) :=
  ⟨(timeFlip.image S.surface).trans (Homeomorph.setCongr S.reverse_surface.symm)⟩

variable {m₀ m₁ : ℕ}
  {K₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m₀}
  {K₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m₁}
  {C : LinkCobordism L₀ L₁} {T₀ : LinkCobordism L₀ K₀} {T₁ : LinkCobordism L₁ K₁}
  {L₀' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
  {f₀ : Link.Isotopy L₀ L₀'} {f₁ : Link.Isotopy L₁ L₁'}

/-- The levels of a reversed track. -/
theorem IsTrackOf.mem_reverse_carrier_iff (h : T₀.IsTrackOf f₀) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    (x, t) ∈ T₀.reverse.carrier ↔ x ∈ (f₀.toFun (1 - t)).carrier :=
  (T₀.mem_reverse_carrier x t).trans (h.2 _ x)

/-- **Every component of a concordance between tracks meets the bottom.** -/
theorem IsConcordance.meetsBottom_tracks (hC : C.IsConcordance) (h₀ : T₀.IsTrackOf f₀)
    (h₁ : T₁.IsTrackOf f₁) : (T₀.reverse.stack (C.stack T₁)).MeetsBottom :=
  (meetsBottom_of_levels (fun t => f₀.toFun (1 - t))
    (fun i => (f₀.contDiff_apply i).comp
      (((contDiff_const (c := (1 : ℝ))).sub contDiff_fst).prodMk contDiff_snd))
    fun t _ x => h₀.mem_reverse_carrier_iff t x).stack
    (hC.meetsBottom.stack (meetsBottom_of_levels f₁.toFun f₁.contDiff_apply fun t _ x => h₁.2 t x))

open ClarkMorrisonWalker in
/-- **What is closed under the movies without deaths holds of a ribbon concordance**, between
the links of any chosen diagrams of its ends. -/
theorem IsRibbonConcordance.of_isMovieClosed
    {P : ∀ {X Y : Σ P : Diagram.PD, P.Orientation} (F : Frame X) (G : Frame Y),
      LinkCobordism F.link G.link → Prop}
    (hP : IsMovieClosed P False) (hC : C.IsRibbonConcordance) (D₀ : DiagramChoice L₀)
    (D₁ : DiagramChoice L₁) :
    P D₀.frame D₁.frame (D₀.track.reverse.stack (C.stack D₁.track)) := by
  obtain ⟨-, hC'⟩ := hC
  have h₀ : D₀.track.IsTrackOf D₀.isotopy := Link.Isotopy.isTrackOf_track _ _ _
  have h₁ : D₁.track.IsTrackOf D₁.isotopy := Link.Isotopy.isTrackOf_track _ _ _
  exact hP.of_isotopicB_of_forall_hessian_pos (IsotopicB.refl _)
    (h₀.hasPosHessian_reverse.stack
      (HasPosHessian.stack (fun V φ h q hq h0 => (hC' V φ h q hq h0).2) h₁.hasPosHessian))

end Knot.LinkCobordism

end
