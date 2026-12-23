/-
Closed graphs without coupons reflected in a horizontal plane.
-/
import Canon.Bridge.Proofs.ReshetikhinTuraev.DoubledLink.MirroredDrawing
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Reversal
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.UnionIsotopy

/-!
# Closed graphs reflected in a horizontal plane

A closed graph without coupons consists of loops only.  Reflected in the plane `y = 0`, each loop
run backwards with the reflected framing, it shows the reflected picture, and isotopic graphs stay
isotopic.

## Main definitions

* `Canon.ClosedEmbeddedRibbonGraph.mirrored`

## Main results

* `Canon.ClosedEmbeddedRibbonGraph.IsIsotopic.mirrored`
* `Canon.Skein.RibbonPicture.ofGraph_mirrored`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

open SlicedTangle (NoCoupon)

universe u v

private abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

/-- The reflection is smooth. -/
theorem contMDiff_cutReflection : ContMDiff (𝓡 3) (𝓡 3) ∞ cutReflection := by
  rw [Skein.cutReflection_eq_axisAffine]
  exact (Skein.contDiff_axisAffine _ _).contMDiff

/-- The reflection is injective. -/
theorem cutReflection_injective : Injective cutReflection :=
  LeftInverse.injective cutReflection_cutReflection

/-- The differentials of the reflection are injective. -/
theorem injective_mfderiv_cutReflection (z : Space) :
    Injective (mfderiv (𝓡 3) (𝓡 3) cutReflection z) := by
  have hd := (contMDiff_cutReflection).mdifferentiable (by simp)
  refine LeftInverse.injective (g := mfderiv (𝓡 3) (𝓡 3) cutReflection (cutReflection z))
    fun v => ?_
  have h := mfderiv_comp z (hd (cutReflection z)) (hd z)
  rw [show cutReflection ∘ cutReflection = id from funext cutReflection_cutReflection,
    mfderiv_id] at h
  exact (DFunLike.congr_fun h v).symm

/-- Loops with the parameter run backwards, each keeping its framing vectors. -/
theorem IsFramedLinkBand.backwards {n : ℕ} {γ : Fin n → ℝ → TangentBundle (𝓡 3) Space}
    (h : IsFramedLinkBand γ) : IsFramedLinkBand fun i t => γ i (-t) where
  smooth i := (h.smooth i).comp contDiff_neg.contMDiff
  periodic i t := by
    show γ i (-(t + 1)) = γ i (-t)
    rw [neg_add, ← sub_eq_add_neg, (h.periodic i).sub_eq]
  injective i j s t hst := by
    obtain ⟨rfl, k, hk⟩ := h.injective i j _ _ hst
    refine ⟨rfl, -k, ?_⟩
    push_cast
    linarith
  independent i t := by
    have e := h.independent i (-t)
    rw [LinearIndependent.pair_iff] at e ⊢
    intro p q hpq
    have hv : (curveVelocity (𝓡 3) (fun u => (γ i (-u)).proj) t : Space) =
        -(curveVelocity (𝓡 3) (fun u => (γ i u).proj) (-t) : Space) :=
      mfderiv_comp_neg (fun u => (γ i u).proj) t
    change p • (curveVelocity (𝓡 3) (fun u => (γ i (-u)).proj) t : Space) +
      q • ((γ i (-t)).2 : Space) = 0 at hpq
    rw [hv, smul_neg, ← neg_smul] at hpq
    obtain ⟨hp, hq⟩ := e (-p) q hpq
    exact ⟨neg_eq_zero.1 hp, hq⟩

namespace ClosedEmbeddedRibbonGraph

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- The graph with every loop run backwards, keeping the framing vectors. -/
def backwards (G : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Space) :
    ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Space :=
  ⟨{ G.1 with
      loop := fun i t => G.1.loop i (-t)
      isFramedLinkBand := G.1.isFramedLinkBand.backwards
      loop_ne_edge := fun i j _ t ht => G.1.loop_ne_edge i j _ t ht
      loop_notMem_coupon := fun i _ c => G.1.loop_notMem_coupon i _ c }, G.2⟩

/-- Running backwards keeps isotopy. -/
theorem IsIsotopic.backwards {T T' : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Space}
    (h : T.IsIsotopic T') : T.backwards.IsIsotopic T'.backwards := by
  have hp : ∀ {S T : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Space}
      {loop : Fin T.1.numLoops → ℝ → TangentBundle (𝓡 3) Space}
      {edge : Fin T.1.numEdges → ℝ → TangentBundle (𝓡 3) Space}
      {coupon : Fin T.1.numCoupons → ℝ × ℝ → Space}, S.1.HasPieces T.1 loop edge coupon →
      S.backwards.1.HasPieces T.backwards.1 (fun i t => loop i (-t)) edge coupon := by
    rintro S T loop edge coupon ⟨eL, eE, eC, h₁, h₂, h₃, h₄, h₅, h₆⟩
    exact ⟨eL, eE, eC, h₁, h₂, h₃, fun i t => h₄ i (-t), h₅, h₆⟩
  induction h with
  | rel T T' h =>
    obtain ⟨loop, edge, coupon, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := h
    exact Relation.EqvGen.rel _ _ ⟨fun i p => loop i (p.1, -p.2), edge, coupon,
      fun i => (h₁ i).comp (contDiff_fst.prodMk contDiff_snd.neg).contMDiff, h₂, h₃,
      fun u => (h₄ u).elim fun S hS => ⟨_, hp hS⟩, fun i t => h₅ i (-t), h₆, h₇, hp h₈⟩
  | refl T => exact Relation.EqvGen.refl _
  | symm T T' _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans T T' T'' _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'

/-- A closed graph without coupons has no arcs. -/
theorem numEdges_eq_zero (G : ClosedEmbeddedRibbonGraph κ (NoCoupon κ) (𝓡 3) Space) :
    G.1.numEdges = 0 := by
  have : IsEmpty (Fin G.1.numEdges × Fin 2) := by
    refine ⟨fun e => ?_⟩
    rcases G.1.endpoint e with ⟨c, -⟩ | e
    · exact (G.1.label c).box.elim
    · exact (Fin.cast G.2 e).elim0
  refine Nat.eq_zero_of_not_pos fun h => ?_
  exact this.false (⟨0, h⟩, 0)

/-- The graph reflected in the plane `y = 0`, its loops run backwards. -/
def mirrored (G : ClosedEmbeddedRibbonGraph κ (NoCoupon κ) (𝓡 3) Space) :
    ClosedEmbeddedRibbonGraph κ (NoCoupon κ) (𝓡 3) Space :=
  (G.map contMDiff_cutReflection cutReflection_injective injective_mfderiv_cutReflection).backwards

/-- Reflection keeps isotopy. -/
theorem IsIsotopic.mirrored {T T' : ClosedEmbeddedRibbonGraph κ (NoCoupon κ) (𝓡 3) Space}
    (h : T.IsIsotopic T') : T.mirrored.IsIsotopic T'.mirrored :=
  (h.map _ _ _).backwards

end ClosedEmbeddedRibbonGraph

namespace Skein.RibbonPicture

variable {κ : Type u}

/-- The picture of the reflected graph is the reflected picture. -/
theorem ofGraph_mirrored (G : ClosedEmbeddedRibbonGraph κ (NoCoupon κ) (𝓡 3) Space) :
    ofGraph G.mirrored.1 = (ofGraph G.1).mirrored := by
  set H := G.map contMDiff_cutReflection cutReflection_injective injective_mfderiv_cutReflection
  have hH : ofGraph H.1 = (ofGraph G.1).map cutReflection :=
    G.1.ofGraph_map contMDiff_cutReflection cutReflection_injective
    injective_mfderiv_cutReflection
  have key : ofGraph H.backwards.1 = ((fun d : RibbonPoint κ (𝓡 3) Space =>
      (d.framed, negVector (𝓡 3) d.direction, d.colour)) '' (ofGraph H.1).ribbons, ∅) := by
    have hvel : ∀ (i : Fin H.1.numLoops) (t : ℝ),
        (H.backwards.1.velocity (.inl i) t : Space) = -(H.1.velocity (.inl i) (-t) : Space) := by
      intro i t
      show (mfderivWithin 𝓘(ℝ) (𝓡 3) (fun u => (H.1.loop i (-u)).proj) univ t (1 : ℝ) : Space) =
        -(mfderivWithin 𝓘(ℝ) (𝓡 3) (fun u => (H.1.loop i u).proj) univ (-t) (1 : ℝ) : Space)
      simp only [mfderivWithin_univ]
      exact mfderiv_comp_neg (fun u => (H.1.loop i u).proj) t
    refine Prod.ext (Set.ext fun d => ⟨?_, ?_⟩)
      (eq_empty_of_forall_notMem fun c _ => c.2.box.elim)
    · rintro ⟨i | i, t, -, r, hr, rfl⟩
      · refine ⟨_, ⟨.inl i, -t, mem_univ _, r, hr, rfl⟩, ?_⟩
        refine Prod.ext rfl (Prod.ext (Bundle.TotalSpace.ext rfl (heq_of_eq ?_)) rfl)
        show -(r • _ : Space) = r • (H.backwards.1.velocity (.inl i) t : Space)
        exact ((congrArg (r • ·) (hvel i t)).trans (smul_neg r _)).symm
      · exact (Fin.cast H.backwards.numEdges_eq_zero i).elim0
    · rintro ⟨_, ⟨i | i, t, -, r, hr, rfl⟩, rfl⟩
      · refine ⟨.inl i, -t, mem_univ _, r, hr, ?_⟩
        refine Prod.ext ?_ (Prod.ext (Bundle.TotalSpace.ext ?_ ?_) rfl)
        · show H.1.loop i t = H.1.loop i (- -t)
          rw [neg_neg]
        · show (H.1.loop i t).proj = (H.1.loop i (- -t)).proj
          rw [neg_neg]
        · refine heq_of_eq ?_
          show -(r • _ : Space) = r • (H.backwards.1.velocity (.inl i) (-t) : Space)
          rw [hvel, smul_neg, neg_neg]
      · exact (Fin.cast H.numEdges_eq_zero i).elim0
  refine key.trans (Prod.ext ?_ rfl)
  rw [hH]
  show _ '' (_ '' (ofGraph G.1).ribbons) = _
  rw [image_image]
  rfl

end Skein.RibbonPicture

end Canon

end
