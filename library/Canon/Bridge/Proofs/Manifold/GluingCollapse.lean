/-
Gluing along spheres read on the disjoint union of the pieces.
-/
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.GluingComposition

/-!
# Gluing along spheres in a manifold which need not be connected

If a manifold is the disjoint union of the pieces of some data, the discs agreeing, and a second
manifold is the disjoint union of manifolds glued from the data, then the second is glued from the
first along the same discs.

## Main results

* `Canon.SphereGluingData.IsGluedBy.collapse`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Canon.SphereGluingData

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {ι κ σ : Type} [Finite σ] {D : SphereGluingData ι σ} {D' : SphereGluingData Unit σ}
  {Q : κ → ClosedOrientedManifold 3} {q : ι → κ}
  {f : ∀ a, (D.part a).carrier → (Q (q a)).carrier} {P : ClosedOrientedManifold 3}

/-- A gluing of the pieces, read in the disjoint union of the pieces and in that of the targets,
presents the second as glued from the first. -/
theorem IsGluedBy.collapse (h : D.IsGluedBy Q q f) (u : D.Parts ≃ₜ (D'.part ()).carrier)
    (hu : ∀ a, IsTopologicallyOrientationPreserving (D.part a).orientation
      (D'.part ()).orientation fun y => u ⟨a, y⟩)
    (hdisc : ∀ s b (v : E3), ‖v‖ ≤ 1 → u (D.discIn s b v) = (D'.discIn s b v).2)
    (w : (Σ c, (Q c).carrier) ≃ₜ P.carrier)
    (hw : ∀ c, IsTopologicallyOrientationPreserving (Q c).orientation P.orientation
      fun y => w ⟨c, y⟩) :
    D'.IsGlued P := by
  let g : (D'.part ()).carrier → P.carrier := fun x => w (D.gluingMap Q q f (u.symm x))
  have hmk : ∀ (x : D.Parts) s b (v : E3), ‖v‖ ≤ 1 →
      ((⟨(), u x⟩ : D'.Parts) = D'.discIn s b v ↔ x = D.discIn s b v) := fun x s b v hv => by
    refine ⟨fun e => u.injective ?_, fun e => ?_⟩
    · rw [hdisc s b v hv]
      exact congrArg (β := (D'.part ()).carrier) (fun z : D'.Parts => z.2) e
    · rw [e, hdisc s b v hv]
  have hext : ∀ x : D.Parts, (⟨(), u x⟩ : D'.Parts) ∈ D'.exterior ↔ x ∈ D.exterior := fun x => by
    simp only [mem_exterior_iff]
    exact forall₂_congr fun s b => forall₂_congr fun v hv => (hmk x s b v hv.le).not
  have hall : ∀ x : D'.Parts, ∃ y : D.Parts, x = ⟨(), u y⟩ := fun ⟨a, x⟩ =>
    ⟨u.symm x, by cases a; simp⟩
  refine ⟨fun _ => g, ?_, ?_, ?_, ?_⟩
  · have hs : Continuous fun x : D'.Parts => u.symm x.2 :=
      u.symm.continuous.comp (continuous_sigma fun _ => continuous_id)
    exact ((continuous_sigmaMk (σ := fun _ : Unit => P.carrier) (i := ())).comp
      w.continuous).comp_continuousOn (h.continuousOn.comp hs.continuousOn fun x hx => by
        obtain ⟨y, rfl⟩ := hall x
        simpa using (hext y).1 hx)
  · rintro ⟨⟨⟩, z⟩ -
    obtain ⟨y, hy, e⟩ := h.surjOn (mem_univ (w.symm z))
    refine ⟨⟨(), u y⟩, (hext y).2 hy, ?_⟩
    show (⟨(), w (D.gluingMap Q q f (u.symm (u y)))⟩ : Σ _ : Unit, P.carrier) = _
    rw [u.symm_apply_apply, e, w.apply_symm_apply]
  · intro x hx y hy
    obtain ⟨x, rfl⟩ := hall x
    obtain ⟨y, rfl⟩ := hall y
    have hg : ∀ z, D'.gluingMap (fun _ : Unit => P) (fun _ => ()) (fun _ => g) ⟨(), u z⟩ =
        ⟨(), w (D.gluingMap Q q f z)⟩ := fun z =>
      congrArg (fun t => (⟨(), w (D.gluingMap Q q f t)⟩ : Σ _ : Unit, P.carrier))
        (u.symm_apply_apply z)
    rw [hg, hg, Sigma.mk.injEq, heq_eq_eq, and_iff_right rfl, w.injective.eq_iff,
      h.eq_iff x ((hext x).1 hx) y ((hext y).1 hy)]
    exact or_congr
      ⟨fun e => by rw [e], fun e => u.injective (eq_of_heq (Sigma.mk.inj e).2)⟩
      (exists₂_congr fun s b => exists_congr fun v => and_congr_right fun hv =>
        and_congr (hmk x s b v (mem_sphere_zero_iff_norm.1 hv).le).symm
          (hmk y s _ v (mem_sphere_zero_iff_norm.1 hv).le).symm)
  · rintro ⟨⟩
    have hc : ContinuousOn g (D'.interior ()) := by
      refine (w.continuous.comp_continuousOn (h.continuousOn.comp u.symm.continuous.continuousOn
        fun x hx => (hext _).1 ?_) :)
      rw [u.apply_symm_apply]
      exact mk_mem_exterior_of_mem_interior hx
    refine isTopologicallyOrientationPreserving_iff_forall_at.2
      ⟨continuousOn_iff_continuous_domRestrict.1 hc, fun x => ?_⟩
    refine (isTopologicallyOrientationPreservingAt_restrict_iff (f := g) x).2 ?_
    obtain ⟨⟨a, y⟩, hy⟩ := u.surjective x.1
    have hint : ∀ z, u ⟨a, z⟩ ∈ D'.interior () → z ∈ D.interior a := fun z hz hz' => by
      obtain ⟨s, hs⟩ := mem_iUnion.1 hz'
      obtain ⟨b, v, hv, e⟩ := mem_iUnion.1 hs
      rw [mem_closedBall_zero_iff] at hv
      exact notMem_interior_of_eq_discIn hv ((hmk ⟨a, z⟩ s b v hv).2 e.symm) hz
    have hya : y ∈ D.interior a := hint y (hy ▸ x.2)
    have huc : Continuous fun z => u ⟨a, z⟩ := u.continuous.comp continuous_sigmaMk
    have hui : Injective fun z => u ⟨a, z⟩ := u.injective.comp sigma_mk_injective
    have hopen : IsOpen ((fun z => u ⟨a, z⟩) ⁻¹' (D'.interior () : Set _)) :=
      (D'.interior ()).isOpen.preimage huc
    have hgi : InjOn g (D'.interior ()) := fun p hp p' hp' e => by
      have e' := w.injective e
      obtain ⟨z, rfl⟩ := u.surjective p
      obtain ⟨z', rfl⟩ := u.surjective p'
      rw [u.symm_apply_apply, u.symm_apply_apply, h.eq_iff z
        ((hext z).1 (mk_mem_exterior_of_mem_interior hp)) z'
        ((hext z').1 (mk_mem_exterior_of_mem_interior hp'))] at e'
      rcases e' with e' | ⟨s, b, v, hv, e', -⟩
      · rw [e']
      · exact absurd hp (notMem_interior_of_eq_discIn (mem_sphere_zero_iff_norm.1 hv).le
          ((hmk z s b v (mem_sphere_zero_iff_norm.1 hv).le).2 e'))
    rw [← hy]
    refine (isTopologicallyOrientationPreservingAt_comp_iff hopen
      (show u ⟨a, y⟩ ∈ D'.interior () from hy.symm ▸ x.2) huc.continuousOn
      hui.injOn (D'.interior ()).isOpen (hy.symm ▸ x.2) hc hgi ((hu a).at y)).1 ?_
    have e : (fun z => g (u ⟨a, z⟩)) = (fun z => w ⟨q a, z⟩) ∘ f a := funext fun z =>
      congrArg (fun t => w (D.gluingMap Q q f t)) (u.symm_apply_apply _)
    show IsTopologicallyOrientationPreservingAt _ _ (fun z => g (u ⟨a, z⟩)) y
    rw [e]
    exact (isTopologicallyOrientationPreservingAt_comp_iff (D.interior a).isOpen hya
      (h.continuousOn_interior a) (h.injOn_interior a) isOpen_univ (mem_univ _)
      (w.continuous.comp continuous_sigmaMk).continuousOn
      (w.injective.comp sigma_mk_injective).injOn (h.at_interior hya)).2 ((hw (q a)).at _)

end Canon.SphereGluingData
