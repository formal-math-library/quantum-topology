/-
The isotopies of star charts which carry standard solid tori onto images of hairpins.
-/
import Canon.Bridge.Proofs.Clasper.Model.ForthCarried

/-!
# The carrying isotopies of the star charts

The maps of a `Clasper.ForthModel` take hairpins and framing planes onto polar graphs, so the
polar isotopy carries the standard solid tori of each kind of star chart there.

## Main results

* `Clasper.ForthModel.exists_carryingIsotopy`: the isotopy of one kind of star chart.
* `Clasper.ForthModel.exists_isCarrying`: the carrying isotopies of a `Clasper.StarModel` which
  reads the images of hairpins and framing planes as hairpins and framing planes.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Clasper

open Canon.Clasper (Constituent hairpin framingPlane edgeTurn joinMap joint)
open Polar (polarPoint coreRadius coreHeight supportRegion)

/-- An isotopy supported in the support region of a star chart carries each standard core onto the
images of the hairpins and small real annuli into the images of the framing planes. -/
theorem ForthModel.exists_carryingIsotopy (S : ForthModel) (k : Constituent) :
    ∃ ψ : SupportedIsotopy 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ), ψ.support ⊆ supportRegion (starDomain k) ∧
      (∀ o : Manifold.Orientation 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ), o.Preserves o (ψ.diffeo 1)) ∧
      ∀ (j : Fin k.numEnds) (b tw : Bool),
        (range fun t : ℝ => ψ.toFun 1 (slotRot (endSlotOf k j) (stdTube (t, 0)))) =
          S.chart k '' (k.turn j '' hairpin) ∪ slotRot (endSlotOf k j) ''
            (endFlip b tw '' (S.edge tw '' (edgeTurn b '' hairpin))) ∧
        ∀ t : ℝ, ∀ᶠ a : ℝ in 𝓝 0,
          ψ.toFun 1 (slotRot (endSlotOf k j) (stdTube (t, (a : ℂ)))) ∈
            S.chart k '' (k.turn j '' framingPlane) ∪ slotRot (endSlotOf k j) ''
              (endFlip b tw '' (S.edge tw '' (edgeTurn b '' framingPlane))) := by
  obtain ⟨c, rfl⟩ : ∃ c : Fin 1 ⊕ Fin 1 ⊕ Fin 1, kindOf c = k := by
    cases k
    exacts [⟨.inr (.inr 0), rfl⟩, ⟨.inl 0, rfl⟩, ⟨.inr (.inl 0), rfl⟩]
  obtain ⟨ψ, hsupp, hor, -, hcore, ε, hε, hann⟩ := S.exists_isotopy c
  refine ⟨ψ, starDomain_kindOf c ▸ hsupp, hor, fun j b tw => ⟨?_, fun t => ?_⟩⟩
  · rw [S.core]
    ext p
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨_, by dsimp only; rw [← hcore j, Polar.polarPoint_arg]⟩
    · rintro ⟨φ, rfl⟩
      obtain ⟨t, ht⟩ := Polar.exists_stdTube_eq φ
      exact ⟨t, by dsimp only; rw [← hcore j, ← ht]⟩
  · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε, S.eventually_mem_plane (kindOf c) j b tw t]
      with a ha hp
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ha
    rw [hann j t a ha]
    exact hp

/-- The image of the hairpin and of the framing plane, as a set `T`, at an end. -/
def ForthModel.endImage (S : ForthModel) (k : Constituent) (j : Fin k.numEnds) (b tw : Bool)
    (T : Set (EuclideanSpace ℝ (Fin 3))) : Set (ℝ × ℂ) :=
  S.chart k '' (k.turn j '' T) ∪
    slotRot (endSlotOf k j) '' (endFlip b tw '' (S.edge tw '' (edgeTurn b '' T)))

/-- If a model reads the images of hairpins as all of the hairpins and, near them, the images of
framing planes as framing planes, then it has carrying isotopies. -/
theorem ForthModel.exists_isCarrying (S : ForthModel) (m : StarModel)
    (hcore : ∀ k j d β, (d β).1 = k → ∀ p ∈ S.endImage k j β (m.twist d) hairpin,
      m.ReadsIn k j d β hairpin p)
    (hbody : ∀ k j d β, (d β).1 = k → ∀ r ∈ hairpin,
      (∃ p ∈ S.endImage k j β (m.twist d) hairpin, p ∈ m.body k ∧ m.bodyMap k p = k.turn j r) ∨
        (r ∈ joint ∧ ∃ q ∈ stdOverlap,
          slotRot (endSlotOf k j) q ∈ S.endImage k j β (m.twist d) hairpin ∧
            m.endMap d β q = edgeTurn β (joinMap (d β).2 r)))
    (hend : ∀ k j d β, (d β).1 = k → ∀ r ∈ hairpin,
      (∃ q ∈ stdOverlap, slotRot (endSlotOf k j) q ∈ S.endImage k j β (m.twist d) hairpin ∧
          m.endMap d β q = edgeTurn β r) ∨
        (r ∈ joint ∧ ∃ p ∈ S.endImage k j β (m.twist d) hairpin,
          p ∈ m.body k ∧ m.bodyMap k p = k.turn j (joinMap (d β).2 r)))
    (hplane : ∀ k j d β, (d β).1 = k → ∀ p ∈ S.endImage k j β (m.twist d) hairpin,
      ∀ᶠ p' in 𝓝 p, p' ∈ S.endImage k j β (m.twist d) framingPlane →
        m.ReadsIn k j d β framingPlane p') :
    ∃ ψ : Constituent → SupportedIsotopy 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ), m.IsCarrying ψ := by
  choose ψ hsupp hor hψ using S.exists_carryingIsotopy
  refine ⟨ψ, hsupp, hor, fun k j d β t hd => ?_, fun k j d β hd r hr => ?_,
    fun k j d β hd r hr => ?_, fun k j d β t hd => ?_⟩
  · exact hcore k j d β hd _ ((hψ k j β (m.twist d)).1.subset (mem_range_self t))
  · refine (hbody k j d β hd r hr).imp ?_ (And.imp_right ?_)
    · rintro ⟨p, hp, hb, he⟩
      obtain ⟨t, rfl⟩ := (hψ k j β (m.twist d)).1.symm.subset hp
      exact ⟨t, hb, he⟩
    · rintro ⟨q, hq, hp, he⟩
      obtain ⟨t, ht⟩ := (hψ k j β (m.twist d)).1.symm.subset hp
      exact ⟨t, q, hq, ht, he⟩
  · refine (hend k j d β hd r hr).imp ?_ (And.imp_right ?_)
    · rintro ⟨q, hq, hp, he⟩
      obtain ⟨t, ht⟩ := (hψ k j β (m.twist d)).1.symm.subset hp
      exact ⟨t, q, hq, ht, he⟩
    · rintro ⟨p, hp, hb, he⟩
      obtain ⟨t, rfl⟩ := (hψ k j β (m.twist d)).1.symm.subset hp
      exact ⟨t, hb, he⟩
  · have hc : Continuous fun a : ℝ =>
        (ψ k).toFun 1 (slotRot (endSlotOf k j) (stdTube (t, (a : ℂ)))) :=
      ((ψ k).diffeo 1).continuous.comp ((contDiff_slotRot _).continuous.comp
        (contDiff_stdTube.continuous.comp (continuous_const.prodMk Complex.continuous_ofReal)))
    obtain ⟨hrange, hpl⟩ := hψ k j β (m.twist d)
    have h0 := hplane k j d β hd _ (hrange.subset (mem_range_self t))
    filter_upwards [hpl t, (hc.tendsto' 0 _ (by simp)).eventually h0] with a ha ha'
    exact ha' ha

end Clasper
