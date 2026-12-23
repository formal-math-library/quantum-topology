/-
Johnson's generators act with infinite order: the assembly over a translation.
-/
import Canon.Bridge.Proofs.CGP.State.Irrational
import Canon.Bridge.Proofs.CGP.State.Johnson.MarkDiscs
import Canon.Bridge.Proofs.CGP.State.Johnson.Operator
import Canon.Bridge.Proofs.CGP.State.Johnson.PairOperator
import Canon.Bridge.Proofs.CGP.State.Johnson.RepresentativeBands
import Canon.Bridge.Proofs.CGP.State.Johnson.TurnPairs
import Canon.Bridge.Proofs.CGP.State.SphereAdaptor
import Canon.Bridge.Proofs.CGP.WeightModule
import Canon.Bridge.Proofs.Surface.OfType
import Canon.Lemmas.CGP.MappingCylinderRays
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.Monoidal

/-!
# Johnson's generators act with infinite order

An operator of a positive power of a Johnson generator comes from that power of a bounding pair
map followed by full turns of small discs at the points and a shift of degree.  Two twist models
with eigenvector coupons at the points give two pairs of a test and a state on which this map acts
by different factors, so the operator is no scalar.

## Main results

* `CGP.DecoratedSurface.not_forall_eq_smul_of_translation`
-/

noncomputable section

open Set Function Filter CategoryTheory
open scoped Manifold ContDiff Topology

namespace CGP.DecoratedSurface

open Canon (composeMaps discBand)

variable {r : ℕ}

/-- A composite of maps of which all but one fix a set that the one keeps is that one there. -/
private lemma composeMaps_eq_single {X : Type*} : ∀ {N : ℕ} (g : Fin N → X → X) (U : Set X)
    (i : Fin N), MapsTo (g i) U U → (∀ j, j ≠ i → ∀ x ∈ U, g j x = x) →
      ∀ x ∈ U, composeMaps g x = g i x
  | N + 1, g, U, i, hU, h, x, hx => by
    rw [Canon.composeMaps_succ, comp_apply]
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · exact Canon.composeMaps_eq_self fun j ↦ h j.succ (Fin.succ_ne_zero j) _ (hU hx)
    · rw [h 0 (Fin.succ_ne_zero j).symm x hx]
      exact composeMaps_eq_single (g ∘ Fin.succ) U j hU
        (fun l hl ↦ h l.succ ((Fin.succ_injective N).ne hl)) x hx

/-- Iterates of a map that is the identity near a point are. -/
private lemma iterate_eventuallyEq_id {X : Type*} [TopologicalSpace X] {f : X → X} {x : X}
    (h : f =ᶠ[𝓝 x] id) : ∀ n, f^[n] =ᶠ[𝓝 x] id
  | 0 => .rfl
  | n + 1 => by
    filter_upwards [h, iterate_eventuallyEq_id h n] with y h₁ h₂
    rw [iterate_succ_apply, h₁]
    exact h₂

/-- The image of a non-zero colour is not zero. -/
private lemma not_isZero_toOtherObj [r.AtLeastTwo] {S : DecoratedSurface r}
    {p : MarkedPoint r S.surface} (h : Nontrivial p.colour.obj.V) :
    ¬ Limits.IsZero (Bridge.toOtherObj p.colour) := fun hz ↦ by
  obtain ⟨x, y, hxy⟩ := h
  have e := congrArg Canon.UnrolledWeightModule.linearMap ((Limits.IsZero.iff_id_eq_zero _).1 hz)
  exact hxy ((LinearMap.congr_fun e x).trans (LinearMap.congr_fun e y).symm)

/-- **No operator of a positive power of a Johnson generator is a scalar**, over a translation of
decorated cobordisms that keeps mapping cylinders and negates degree cylinders. -/
theorem not_forall_eq_smul_of_translation [NeZero r] [r.AtLeastTwo] (hr : 3 ≤ r) (h4 : ¬ 4 ∣ r)
    {g : ℕ} (hg : 3 ≤ g) (S : DecoratedSurface r) (hS : Surface.IsOfType S.surface.carrier g 0 0)
    (hcol : ∀ p ∈ S.marks, Nontrivial p.colour.obj.V) (hω : S.IsIrrational)
    {a b : Set S.surface.carrier}
    (hab : Surface.IsGenusOneBoundingPair (MarkedPoint.pt '' S.marks) a b)
    {φa φb : Surface.Mod S.surface.orientation (MarkedPoint.pt '' S.marks)}
    (ha : Surface.IsDehnTwist S.surface.orientation (MarkedPoint.pt '' S.marks) a φa)
    (hb : Surface.IsDehnTwist S.surface.orientation (MarkedPoint.pt '' S.marks) b φb)
    {F : ∀ ⦃S T : DecoratedSurface r⦄, DecoratedCobordism S T →
      Canon.DecoratedCobordism S.toOther T.toOther} (hF : IsMonoidalTranslation F)
    (hcyl : ∀ {A B : DecoratedSurface r} (M : DecoratedCobordism A B)
      (φ : A.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ B.surface.carrier), M.IsMappingCylinder φ →
        ∀ L : Canon.DecoratedSurface.Relabelling A.toOther B.toOther, L.toDiffeomorph = φ →
          (F M).IsDiffeomorphic (A.toOther.identityCylinder.relabel L))
    (hD : ∀ (A : DecoratedSurface r) φ (C : DecoratedCobordism A A), C.IsDegreeCylinder φ →
      (F C).IsDiffeomorphic (A.toOther.degreeCylinder fun i ↦ -φ i))
    {n : ℕ} (hn : 1 ≤ n) {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    {hf : f.toHomeomorph ∈ Surface.diffeoGroup S.surface.orientation (MarkedPoint.pt '' S.marks)}
    (hfclass : QuotientGroup.mk ⟨f.toHomeomorph, hf⟩ = (φa * φb⁻¹) ^ n)
    {L : GradedStateSpace S ⟶ GradedStateSpace S}
    (hL : IsDiffeomorphismOperator S f L) (c : ℂ) :
    ¬ ∀ (m : ℤ) (x : StateSpace r (S.sum (sphere r (-m)))), (L m).hom x = c • x := by
  intro hsc
  obtain ⟨P, hP⟩ := Canon.exists_isStatePairing_of_not_dvd (r := r) h4
  have hS' : Canon.IsSurfaceOfType g 0 S.toOther.surface.carrier := hS.isSurfaceOfType
  have : ConnectedSpace S.surface.carrier := hS'.connectedSpace
  have : ConnectedSpace S.toOther.surface.carrier := hS'.connectedSpace
  obtain ⟨ea, eb, hpair, hea, heb, f₀, hf₀, hclass⟩ := S.exists_isBoundingPair hab ha hb
  have hpair' : Canon.IsBoundingPair S.toOther.surface.orientation
      (range fun i ↦ (S.toOther.point i).proj) 1 ea eb := by
    rwa [show (range fun i ↦ (S.toOther.point i).proj) = MarkedPoint.pt '' S.marks from
      S.range_mark_pt]
  obtain ⟨k₀, x₀, x₁, θ₁, θ₂, θ₁', θ₂', phase, ev, hx₀, hx₁, hθ, hphase, hev, ⟨T, hT⟩, ⟨T', hT'⟩⟩ :=
    Canon.JohnsonModel.exists_eigenTwistModels (S := S.toOther) hr hg hS'
      (fun i ↦ not_isZero_toOtherObj (hcol _ (S.mark_mem i))) (S.isIrrational_toOther_iff.2 hω)
      hpair' hea heb
  obtain ⟨m, rfl⟩ : ∃ m : ℤ, k₀ = - -m := ⟨k₀, (neg_neg k₀).symm⟩
  -- discs at the marks
  obtain ⟨d, hd, hdd, hdA⟩ := S.exists_planeDiscs isClosed_empty (empty_disjoint _)
  have hdb : ∀ p i, S.base i ∉ range (d p) := fun p i h ↦
    disjoint_left.1 (hdA p) h (.inr ⟨i, rfl⟩)
  let c' : Fin S.toOther.numPoints → ℂ → S.toOther.surface.carrier := fun i ↦ d (S.markEquiv i)
  obtain ⟨ρ, hturns, hρ⟩ := ((hP.eventually_exists_turnPairs
    (Canon.ColouredTriple.existsUnique_isExtendedCGPInvariant h4)
    (Canon.ColouredTriple.IsExtendedCGPInvariant.of_isDiffeomorphic h4) h4
    (S.isIrrational_toOther_iff.2 hω) hpair' hx₀ hx₁ hθ hphase T T' hev hT hT' (c := c')
    (fun i ↦ (hd _).2.1) (fun i ↦ (hd _).1) (fun i ↦ (hd _).2.2.1) (fun i ↦ (hd _).2.2.2.1)
    fun i ↦ (hd _).2.2.2.2).and eventually_mem_nhdsWithin).exists
  -- the operator comes from a diffeomorphism of the class
  obtain ⟨M, hM, hML⟩ := hL
  -- the power of the bounding pair map
  obtain ⟨L₀, hL₀⟩ := Canon.IsBoundingPair.exists_relabelling hpair' hea heb
  obtain ⟨Ln, hLn, -⟩ := L₀.exists_iterate hn
  have hLn₀ : ∀ x, Ln.toDiffeomorph x =
      (f₀ : S.surface.carrier ≃ₜ S.surface.carrier)^[n] x := fun x ↦ by
    rw [hLn]
    exact congrFun (congrArg (fun q : S.surface.carrier → S.surface.carrier ↦ q^[n])
      (funext fun y ↦ (hL₀ y).trans (hf₀ y).symm)) x
  have hpow : ∀ j : ℕ, ∀ x,
      ((f₀ ^ j : Surface.diffeoGroup S.surface.orientation (MarkedPoint.pt '' S.marks)) :
        S.surface.carrier ≃ₜ S.surface.carrier) x =
      (f₀ : S.surface.carrier ≃ₜ S.surface.carrier)^[j] x := by
    intro j
    induction j with
    | zero => exact fun x ↦ rfl
    | succ j ih =>
      intro x
      rw [pow_succ, iterate_succ_apply]
      exact ih _
  let h : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier := Ln.toDiffeomorph
  have he : h.toHomeomorph =
      ((f₀ ^ n : Surface.diffeoGroup S.surface.orientation (MarkedPoint.pt '' S.marks)) :
        S.surface.carrier ≃ₜ S.surface.carrier) :=
    Homeomorph.ext fun x ↦ (hLn₀ x).trans (hpow n x).symm
  have hiso : Surface.SmoothIsotopicThrough (𝓡 2)
      (Surface.diffeoGroup S.surface.orientation (MarkedPoint.pt '' S.marks))
      f.toHomeomorph h.toHomeomorph := by
    rw [he]
    refine (Surface.Mod.mk_eq_mk_iff (f := ⟨f.toHomeomorph, hf⟩) (g := f₀ ^ n)).1 ?_
    rw [hfclass, ← hclass]
    rfl
  have hfix : ∀ x, x ∉ range ea → x ∉ range eb → ⇑h =ᶠ[𝓝 x] id := fun x hxa hxb ↦ by
    have h0 : (⇑L₀.toDiffeomorph : S.surface.carrier → S.surface.carrier) =ᶠ[𝓝 x] id :=
      EventuallyEq.trans (Eventually.of_forall hL₀) (hpair'.eventuallyEq_id hxa hxb)
    exact EventuallyEq.trans (Eventually.of_forall hLn) (iterate_eventuallyEq_id h0 n)
  have hhp : ∀ p ∈ S.marks, ⇑h =ᶠ[𝓝 p.pt] id := fun p hp ↦
    hfix _ (disjoint_right.1 hpair.disjoint_left_marked (mem_image_of_mem _ hp))
      (disjoint_right.1 hpair.disjoint_right_marked (mem_image_of_mem _ hp))
  obtain ⟨k, t, -, htd, hto, htn, hth, φ, hM'⟩ :=
    exists_bandTwists_degreeShift_isMappingCylinder hiso
    (fun p hp q hq e ↦ hM.exists_mfderiv_vec_eq_smul hp hq e)
    (fun p hp q hq e ↦ ⟨1, one_pos, by
      obtain rfl : q = p := S.injOn_pt hq hp (((hhp p hp).self_of_nhds.symm.trans e).symm)
      rw [(hhp q hq).mfderiv_eq, mfderiv_id, one_smul]
      rfl⟩)
    (fun i ↦ ⟨i, ((hfix _ (disjoint_right.1 hea ⟨i, rfl⟩)
      (disjoint_right.1 heb ⟨i, rfl⟩)).self_of_nhds).symm⟩)
    d (fun p ↦ (hd p).1) (fun p ↦ (hd p).2.1) (fun p ↦ (hd p).2.2.1) (fun p ↦ (hd p).2.2.2.2)
    (fun p q hpq ↦ hdd hpq) hdb hρ hM
  have htp : ∀ p ∈ S.marks, ⇑(h.trans t) =ᶠ[𝓝 p.pt] id := fun p hp ↦ by
    filter_upwards [hhp p hp, htn ⟨p, hp⟩] with x h₁ h₂
    exact (congrArg t h₁).trans h₂
  obtain ⟨K, hK⟩ := exists_relabelling_of_isMappingCylinder hM'
    (fun p hp ↦ (htp p hp).self_of_nhds)
    (fun p hp ↦ by
      rw [(htp p hp).mfderiv_eq, mfderiv_id]
      rfl)
    (Ln.lagrangian_eq.trans (congrArg (Submodule.comap · S.toOther.lagrangian)
      (LinearMap.ext (Canon.RealFirstCohomology.map_eq_of_homotopic
        (hth.comp (ContinuousMap.Homotopic.refl ⟨h, h.continuous⟩)))).symm))
  obtain ⟨c₁, hc₁⟩ := hF.exists_relabel_eq_mul hP h4
    (fun k B ↦ exists_linearEquiv_sphereAdaptor h4 hP k B) hcyl hD hM' K hK hML m (hsc m)
  -- the relabelling as twists along the bands and the discs
  have hKd : ∀ x, K.toDiffeomorph x =
      composeMaps (fun i ↦ Canon.Band.twist (discBand (c' i) ρ) (k (S.markEquiv i)))
        (Canon.Band.twist ea n (Canon.Band.twist eb (-n) x)) := fun x ↦ by
    rw [hK, ← hpair'.map_pow_apply n x]
    show t (h x) = _
    rw [show ((hpair'.map ^ n).1 : S.surface.carrier ≃ₜ S.surface.carrier) x = h x from ?_]
    swap
    · refine Eq.trans ?_ (hLn₀ x).symm
      clear * - hf₀
      induction n generalizing x with
      | zero => rfl
      | succ j ih =>
        rw [pow_succ, iterate_succ_apply, hf₀]
        exact ih _
    generalize h x = y
    by_cases hy : ∀ p, y ∉ range (d p)
    · rw [hto y hy]
      exact (Canon.composeMaps_eq_self fun i ↦ Canon.Band.twist_of_notMem
        (fun ⟨q, hq⟩ ↦ hy (S.markEquiv i) ⟨_, hq⟩) _).symm
    · push Not at hy
      obtain ⟨p, z, rfl⟩ := hy
      obtain ⟨i, rfl⟩ := S.markEquiv.surjective p
      rw [htd _ _ ⟨z, rfl⟩]
      refine (composeMaps_eq_single
        (fun i ↦ Canon.Band.twist (discBand (c' i) ρ) (k (S.markEquiv i)))
        (range (c' i)) i ?_ (fun j hj x hx ↦ ?_) _ ⟨z, rfl⟩).symm
      · intro x hx
        by_cases hb : x ∈ range (discBand (c' i) ρ)
        · obtain ⟨q, rfl⟩ := hb
          rw [Canon.Band.twist_apply
            (Canon.isAnnularBand_discBand (hd _).2.1 (hd _).1 (hd _).2.2.1 hρ)]
          exact ⟨_, rfl⟩
        · rwa [Canon.Band.twist_of_notMem hb]
      · exact Canon.Band.twist_of_notMem (fun ⟨q, hq⟩ ↦
          disjoint_left.1 (hdd (S.markEquiv.injective.ne hj)) ⟨_, hq⟩ hx) _
  obtain ⟨W, W', V, V', q, q', hW, hW', hq, hq', hne⟩ := hturns n hn _ K hKd
  exact hne ((mul_right_cancel₀ hW (hq.symm.trans (hc₁ W V))).trans
    (mul_right_cancel₀ hW' (hq'.symm.trans (hc₁ W' V'))).symm)

end CGP.DecoratedSurface
