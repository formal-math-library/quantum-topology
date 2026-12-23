/-
Shadows of flat cobordisms carried by isotopies that keep the times.
-/
import Canon.FoamCategories.Ball.Proofs.RoundFlat.Shift

/-!
# Shadows of carried flat cobordisms

If a map of space-time that keeps the times carries a flat cobordism to a flat one and fixes the
two end planes and the lines over the closure of what only rests, then the shadows of the two are
homeomorphic fixing those lines and planes.

## Main results

* `FloerLinks.EventValues.exists_isRelHomeomorph_image`.
-/

noncomputable section

open FoamCat Set GlFoam Canon
open scoped Manifold

namespace FloerLinks.EventValues

open FlatMap

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {X Y : DrawnLink} {S E : Knot.LinkCobordism X.link Y.link} {V Z : Set (ℝ × ℝ)} {z₀ : ℝ}

/-- A point of the surface over the set is the lift of its shadow. -/
private theorem lift_planeProj (hS : IsFlatOver S V z₀) {z : SpaceTime}
    (hz : z ∈ S.toSlab.carrier) (hV : planeProj z.1 ∈ V) :
    ((!₂[(planeProj z.1).1, (planeProj z.1).2, z₀], z.2) : SpaceTime) = z := by
  refine Prod.ext ?_ rfl
  ext i
  fin_cases i <;> simp [planeProj, hS.height _ hz.2 _ hV hz.1]

/-- The lift of a point of the shadow. -/
private theorem lift_mem (hS : IsFlatOver S V z₀) {x : Trace.Space} (hx : x ∈ flatShadow S V) :
    ((!₂[x.1.1, x.1.2, z₀], x.2) : SpaceTime) ∈ S.toSlab.carrier := by
  obtain ⟨ht, hV, y, hy, hmem⟩ := hx
  have h := lift_planeProj hS (z := (y, x.2)) ⟨hmem, ht⟩ (show planeProj y ∈ V from hy ▸ hV)
  rw [show planeProj ((y, x.2) : SpaceTime).1 = x.1 from hy] at h
  rw [h]
  exact ⟨hmem, ht⟩

/-- **Shadows of carried cobordisms**: they are homeomorphic, fixing the rim. -/
theorem exists_isRelHomeomorph_image (hS : IsFlatOver S V z₀) (hE : IsFlatOver E V z₀)
    (F : SpaceTime ≃ SpaceTime) (hF : Continuous F) (hF' : Continuous F.symm)
    (htime : ∀ z, (F z).2 = z.2) (himg : S.toSlab.carrier = F '' E.toSlab.carrier)
    (hend : ∀ z : SpaceTime, z.2 = 0 ∨ z.2 = 1 → F z = z)
    (hcol : ∀ x ∈ closure {x ∈ X.link.carrier | planeProj x ∉ V}, ∀ τ : ℝ, F (x, τ) = (x, τ))
    (hZ : Z ∩ V ⊆ closure (planeProj '' X.link.carrier \ V)) :
    ∃ f g, IsRelHomeomorph (pieceRim Z) (flatShadow S V) (flatShadow E V) f g := by
  set C := closure {x ∈ X.link.carrier | planeProj x ∉ V}
  -- points over the set stay over it
  have hover : ∀ z ∈ E.toSlab.carrier, (planeProj z.1 ∈ V ↔ planeProj (F z).1 ∈ V) := fun z hz => by
    have hzF : F z ∈ S.toSlab.carrier := himg ▸ mem_image_of_mem _ hz
    constructor <;> intro h <;> by_contra h'
    · have hy : (F z).1 ∈ C := subset_closure ⟨(hS.rest _ hzF.2 _ h').1 hzF.1, h'⟩
      have e : F z = z := F.injective (hcol _ hy (F z).2)
      exact h' (by rwa [e])
    · have hy : z.1 ∈ C := subset_closure ⟨(hE.rest _ hz.2 _ h').1 hz.1, h'⟩
      exact h' (by rwa [show z = (z.1, z.2) from rfl, hcol _ hy] at h)
  -- the rim is fixed
  have hK : IsCompact X.link.carrier := by
    rw [← Knot.Link.image_toPeriodOne]
    exact X.link.toPeriodOne.isCompact_image
  have hfix : ∀ {R : Knot.LinkCobordism X.link Y.link}, IsFlatOver R V z₀ →
      ∀ x ∈ flatShadow R V ∩ pieceRim Z,
        F (!₂[x.1.1, x.1.2, z₀], x.2) = (!₂[x.1.1, x.1.2, z₀], x.2) := by
    rintro R hR x ⟨⟨ht, hV, -⟩, hx | hx | hx⟩
    · obtain ⟨y, hy, hyx⟩ : x.1 ∈ planeProj '' C := by
        refine closure_minimal ?_ (((hK.of_isClosed_subset isClosed_closure
          (closure_minimal (fun y hy => hy.1) hK.isClosed)).image
            SphereLoops.continuous_planeProj).isClosed) (hZ ⟨hx, hV⟩)
        rintro _ ⟨⟨y, hy, rfl⟩, hyV⟩
        exact mem_image_of_mem _ (subset_closure ⟨hy, hyV⟩)
      have hyR : (y, x.2) ∈ R.toSlab.carrier := closure_minimal
        (s := {y ∈ X.link.carrier | planeProj y ∉ V})
        (t := (fun y => ((y, x.2) : SpaceTime)) ⁻¹' R.toSlab.carrier)
        (fun y hy => ⟨(hR.rest _ ht y hy.2).2 hy.1, ht⟩)
        (R.toSlab.isCompact.isClosed.preimage (by fun_prop)) hy
      have h := lift_planeProj hR hyR (show planeProj y ∈ V from hyx ▸ hV)
      rw [show planeProj ((y, x.2) : SpaceTime).1 = x.1 from hyx] at h
      rw [h]
      exact hcol y hy _
    exacts [hend _ (.inl hx), hend _ (.inr hx)]
  have htime' : ∀ z, (F.symm z).2 = z.2 := fun z => by rw [← htime, F.apply_symm_apply]
  have hproj : ∀ q : ℝ × ℝ, planeProj !₂[q.1, q.2, z₀] = q := fun q => by simp [planeProj]
  have hpair : Continuous fun x : Trace.Space => ((!₂[x.1.1, x.1.2, z₀], x.2) : SpaceTime) := by
    fun_prop
  have hfm : ∀ x ∈ flatShadow S V, F.symm (!₂[x.1.1, x.1.2, z₀], x.2) ∈ E.toSlab.carrier ∧
      planeProj (F.symm (!₂[x.1.1, x.1.2, z₀], x.2)).1 ∈ V := fun x hx => by
    have h := lift_mem hS hx
    rw [himg, mem_image_equiv] at h
    exact ⟨h, (hover _ h).2 (by rw [F.apply_symm_apply]; exact (hproj x.1).symm ▸ hx.2.1)⟩
  have hgm : ∀ x ∈ flatShadow E V, F (!₂[x.1.1, x.1.2, z₀], x.2) ∈ S.toSlab.carrier ∧
      planeProj (F (!₂[x.1.1, x.1.2, z₀], x.2)).1 ∈ V := fun x hx =>
    ⟨himg ▸ mem_image_of_mem _ (lift_mem hE hx),
      (hover _ (lift_mem hE hx)).1 ((hproj x.1).symm ▸ hx.2.1)⟩
  refine ⟨fun x => planeTime (F.symm (!₂[x.1.1, x.1.2, z₀], x.2)),
    fun x => planeTime (F (!₂[x.1.1, x.1.2, z₀], x.2)),
    (planeTime.continuous.comp (hF'.comp hpair)).continuousOn,
    (planeTime.continuous.comp (hF.comp hpair)).continuousOn, fun x hx => ?_, fun x hx => ?_,
    fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨h, hV⟩ := hfm x hx
    exact ⟨h.2, hV, _, rfl, h.1⟩
  · obtain ⟨h, hV⟩ := hgm x hx
    exact ⟨h.2, hV, _, rfl, h.1⟩
  · obtain ⟨h, hV⟩ := hfm x hx
    simp only [planeTime_apply]
    rw [lift_planeProj hE h hV, F.apply_symm_apply]
    exact Prod.ext (hproj _) rfl
  · obtain ⟨h, hV⟩ := hgm x hx
    simp only [planeTime_apply]
    rw [lift_planeProj hS h hV, F.symm_apply_apply]
    exact Prod.ext (hproj _) rfl
  · simp only [planeTime_apply, id]
    rw [F.symm_apply_eq.2 (hfix hS x hx).symm]
    exact Prod.ext (hproj _) rfl
  · simp only [planeTime_apply, id]
    rw [hfix hE x hx]
    exact Prod.ext (hproj _) rfl

end FloerLinks.EventValues

end
