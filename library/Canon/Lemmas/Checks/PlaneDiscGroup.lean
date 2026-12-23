import Canon.Braid.Homological.DiscRepresentation
import Canon.Lemmas.Braid.Homological.Transfer
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.ConfigurationSpace.DiscBraidIso

/-!
# The braid group of any marked disc of the plane

Bigelow takes any disc `D` of the complex plane and any set `P` of `n` points of its interior.
`H(D, P)` is the group of the homeomorphisms `h : D → D` with `h(P) = P` that fix the boundary of
`D` pointwise, `I(D, P)` consists of those that are isotopic to the identity relative to `P` and
the boundary, and the braid group is `H(D, P) / I(D, P)`.  `Braid.discHomeoGroup` and
`Braid.DiscBraidGroup` take the closed unit disc for `D`, and this is no loss.

## Main results

* `Checks.mem_homeoGroup_iff`, `Checks.mem_isotopicToOne_iff`: the two groups of the page.
* `Checks.exists_mulEquiv_discHomeoGroup`: for every disc `D`, every `P` with `n` points and any
  `n` punctures `Q` of the unit disc, some homeomorphism of `D` onto the closed unit disc carries
  `H(D, P)` onto `Braid.discHomeoGroup Q`.
* `Checks.exists_mulEquiv_discBraidGroup`: it induces an isomorphism of the braid groups.
* `Checks.nonempty_mulEquiv_braidGroup`: the group of the page is Artin's braid group.
-/

open Metric Set Braid

namespace Checks

variable (D : MarkedDisc) {Q : Finset (ball (0 : ℂ) 1)}

/-- The group of the marked disc in the form of the page: its members are the homeomorphisms `h`
of the disc with `h(P) = P` that fix every boundary point. -/
theorem mem_homeoGroup_iff (h : D.carrier ≃ₜ D.carrier) :
    h ∈ D.homeoGroup ↔
      h '' (Subtype.val ⁻¹' (D.marks : Set ℂ)) = Subtype.val ⁻¹' (D.marks : Set ℂ) ∧
        ∀ z : D.carrier, (z : ℂ) ∈ frontier D.carrier → h z = z := by
  refine ⟨fun hh => ⟨?_, hh.1⟩, fun hh => ⟨hh.2, fun z => ?_⟩⟩
  · ext w
    refine ⟨?_, fun hw => ⟨h.symm w, ?_, h.apply_symm_apply w⟩⟩
    · rintro ⟨z, hz, rfl⟩
      exact (hh.2 z).2 hz
    · exact (hh.2 (h.symm w)).1 (by rwa [h.apply_symm_apply])
  · constructor
    · intro hz
      have hz' : h z ∈ h '' (Subtype.val ⁻¹' (D.marks : Set ℂ)) := by rw [hh.1]; exact hz
      obtain ⟨w, hw, hwz⟩ := hz'
      rwa [← h.injective hwz]
    · intro hz
      have hz' : h z ∈ h '' (Subtype.val ⁻¹' (D.marks : Set ℂ)) := ⟨z, hz, rfl⟩
      rwa [hh.1] at hz'

/-- The subgroup `I(D, P)` in the form of the page: its members are the homeomorphisms isotopic to
the identity relative to the marked points and the boundary. -/
theorem mem_isotopicToOne_iff (h : D.homeoGroup) :
    h ∈ Homeomorph.isotopicToOne D.homeoGroup ↔
      ∃ F : C(unitInterval × D.carrier, D.carrier),
        (∀ z, F (0, z) = h.1 z) ∧ (∀ z, F (1, z) = z) ∧
        (∀ t, IsHomeomorph fun z => F (t, z)) ∧
        ∀ (t : unitInterval) (z : D.carrier),
          (z : ℂ) ∈ (D.marks : Set ℂ) ∪ frontier D.carrier → F (t, z) = z := by
  constructor
  · intro hh
    obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1 (Homeomorph.mem_isotopicToOne.1 hh)
    refine ⟨F, h0, h1, fun t => ?_, fun t z hz => ?_⟩
    · obtain ⟨k, -, hkF⟩ := hF t
      rw [← funext hkF]
      exact k.isHomeomorph
    · rcases hz with hz | hz
      · have hfin : {w : D.carrier | (w : ℂ) ∈ D.marks}.Finite :=
          D.marks.finite_toSet.preimage Subtype.val_injective.injOn
        have hcont : Continuous fun t : unitInterval => F (t, z) := by fun_prop
        have hrange : range (fun t : unitInterval => F (t, z)) ⊆
            {w : D.carrier | (w : ℂ) ∈ D.marks} := by
          rintro _ ⟨s, rfl⟩
          obtain ⟨k, hk, hkF⟩ := hF s
          show (F (s, z) : ℂ) ∈ D.marks
          rw [← hkF z]
          exact (hk.2 z).2 hz
        exact (hfin.countable.isTotallyDisconnected _ hrange (isPreconnected_range hcont)
          ⟨t, rfl⟩ ⟨1, rfl⟩).trans (h1 z)
      · obtain ⟨k, hk, hkF⟩ := hF t
        rw [← hkF z, hk.1 z hz]
  · rintro ⟨F, h0, h1, hF, hfix⟩
    refine Homeomorph.mem_isotopicToOne.2 (Homeomorph.isotopicThrough_iff.2
      ⟨F, h0, h1, fun t => ⟨(hF t).homeomorph, ⟨fun z hz => hfix t z (Or.inr hz), fun z => ?_⟩,
        fun _ => rfl⟩⟩)
    constructor
    · intro hz
      have hfz : F (t, F (t, z)) = F (t, z) := hfix t _ (Or.inl hz)
      have hz' : (F (t, z) : ℂ) ∈ D.marks := hz
      rwa [(hF t).injective hfz] at hz'
    · intro hz
      show (F (t, z) : ℂ) ∈ D.marks
      rwa [hfix t z (Or.inl hz)]

/-- A homeomorphism of a set of the plane onto the closed unit disc sends the frontier into the
unit circle, by invariance of domain. -/
theorem norm_eq_one_of_mem_frontier {K : Set ℂ} (e : K ≃ₜ closedBall (0 : ℂ) 1) {z : K}
    (hz : (z : ℂ) ∈ frontier K) : ‖(e z : ℂ)‖ = 1 := by
  set f : ℂ → ℂ := Function.extend Subtype.val (fun w => (e.symm w : ℂ)) 0
  have hf : ∀ w : closedBall (0 : ℂ) 1, f w = e.symm w :=
    Subtype.val_injective.extend_apply _ _
  have hsub := ball_subset_closedBall (x := (0 : ℂ)) (ε := 1)
  refine (mem_closedBall_zero_iff.1 (e z).2).eq_of_not_lt fun hlt => hz.2 <|
    interior_maximal (t := f '' ball 0 1) ?_ (Brouwer.isOpen_image_of_injOn isOpen_ball ?_ ?_)
      ⟨e z, mem_ball_zero_iff.2 hlt, by rw [hf, e.symm_apply_apply]⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact hf ⟨w, hsub hw⟩ ▸ (e.symm _).2
  · refine ContinuousOn.mono (continuousOn_iff_continuous_domRestrict.2 ?_) hsub
    rw [show (closedBall (0 : ℂ) 1).domRestrict f = fun w => (e.symm w : ℂ) from funext hf]
    fun_prop
  · intro a ha b hb hab
    have hab' := (hf ⟨a, hsub ha⟩).symm.trans (hab.trans (hf ⟨b, hsub hb⟩))
    exact congrArg Subtype.val (e.symm.injective (Subtype.ext hab'))

/-- Some homeomorphism of the disc onto the closed unit disc carries the marked points onto any
given set of as many punctures.  It carries the boundary onto the unit circle. -/
theorem exists_chart_marks (hQ : D.marks.card = Q.card) :
    ∃ e : D.carrier ≃ₜ closedBall (0 : ℂ) 1,
      (∀ z : D.carrier, (z : ℂ) ∈ frontier D.carrier ↔ ‖(e z : ℂ)‖ = 1) ∧
      ∀ z : D.carrier, (e z : ℂ) ∈ punctures Q ↔ (z : ℂ) ∈ D.marks := by
  classical
  let P : Finset (ball (0 : ℂ) 1) := D.marks.attach.map
    ⟨fun p => ⟨D.chart (D.markPoint p), mem_ball_zero_iff.2
      (Complex.norm_chart_lt_one_of_mem_interior D.chart (D.marks_subset p.2))⟩, fun p q h => by
        have h1 := D.chart.injective
          (Subtype.ext (congrArg (fun w : ball (0 : ℂ) 1 => (w : ℂ)) h))
        exact Subtype.ext (congrArg (fun w : D.carrier => (w : ℂ)) h1)⟩
  have hP : P.card = Q.card := by rw [Finset.card_map, Finset.card_attach, hQ]
  have hmem : ∀ z : D.carrier, (D.chart z : ℂ) ∈ punctures P ↔ (z : ℂ) ∈ D.marks := by
    intro z
    constructor
    · rintro ⟨p, hp, hpz⟩
      obtain ⟨q, -, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hp)
      rw [← D.chart.injective (Subtype.ext hpz)]
      exact q.2
    · exact fun hz => ⟨_, Finset.mem_coe.2 (Finset.mem_map.2 ⟨⟨z, hz⟩, Finset.mem_attach _ _, rfl⟩),
        rfl⟩
  obtain ⟨φ, hφ, hφ'⟩ := exists_isPunctureMap hP
  refine ⟨D.chart.trans φ, fun z => ⟨fun hz => ?_, fun hz => ?_⟩, fun z => ?_⟩
  · have h1 := norm_eq_one_of_mem_frontier D.chart hz
    rw [Homeomorph.trans_apply, hφ _ h1, h1]
  · exact Complex.mem_frontier_of_norm_chart_eq_one _ hz
  · rw [Homeomorph.trans_apply, hφ', hmem]

/-- **Any disc will do.**  For every disc of the plane with `n` marked interior points and any
`n` punctures of the unit disc, some homeomorphism of the disc onto the closed unit disc carries
the group `H(D, P)` of the page onto `Braid.discHomeoGroup`. -/
theorem exists_mulEquiv_discHomeoGroup (hQ : D.marks.card = Q.card) :
    ∃ (e : D.carrier ≃ₜ closedBall (0 : ℂ) 1) (Φ : D.homeoGroup ≃* discHomeoGroup Q),
      ∀ (h : D.homeoGroup) (z : D.carrier), (Φ h).1 (e z) = e (h.1 z) := by
  obtain ⟨e, he, heQ⟩ := exists_chart_marks D hQ
  refine ⟨e, { toFun := fun h => ⟨(e.symm.trans h.1).trans e, fun z hz => ?_, fun z => ?_⟩
               invFun := fun k => ⟨(e.trans k.1).trans e.symm, fun z hz => ?_, fun z => ?_⟩
               left_inv := fun h => Subtype.ext (by ext z; simp)
               right_inv := fun k => Subtype.ext (by ext z; simp)
               map_mul' := fun h k => Subtype.ext (by ext z; simp) }, fun h z => ?_⟩
  · show e (h.1 (e.symm z)) = z
    rw [h.2.1 _ ((he _).2 (by rwa [e.apply_symm_apply])), e.apply_symm_apply]
  · show (e (h.1 (e.symm z)) : ℂ) ∈ _ ↔ _
    rw [heQ, h.2.2, ← heQ, e.apply_symm_apply]
  · show e.symm (k.1 (e z)) = z
    rw [k.2.1 _ ((he _).1 hz), e.symm_apply_apply]
  · show (e.symm (k.1 (e z)) : ℂ) ∈ _ ↔ _
    rw [← heQ, e.apply_symm_apply, k.2.2, heQ]
  · show e (h.1 (e.symm (e z))) = e (h.1 z)
    rw [e.symm_apply_apply]

/-- An isomorphism of two groups of homeomorphisms that is conjugation by a homeomorphism of the
spaces carries the members isotopic to the identity to members isotopic to the identity. -/
theorem map_mem_isotopicToOne {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {G : Subgroup (X ≃ₜ X)} {G' : Subgroup (Y ≃ₜ Y)} (e : X ≃ₜ Y) (Φ : G ≃* G')
    (hΦ : ∀ (h : G) (x : X), (Φ h).1 (e x) = e (h.1 x)) {h : G}
    (hh : h ∈ Homeomorph.isotopicToOne G) : Φ h ∈ Homeomorph.isotopicToOne G' := by
  obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1 (Homeomorph.mem_isotopicToOne.1 hh)
  refine Homeomorph.isotopicThrough_iff.2 ⟨⟨fun p => e (F (p.1, e.symm p.2)), by fun_prop⟩,
    fun y => ?_, fun y => ?_, fun t => ?_⟩
  · show e (F (0, e.symm y)) = (Φ h).1 y
    rw [h0, ← hΦ, e.apply_symm_apply]
  · show e (F (1, e.symm y)) = y
    rw [h1, Homeomorph.one_apply, e.apply_symm_apply]
  · obtain ⟨k, hk, hkF⟩ := hF t
    refine ⟨(Φ ⟨k, hk⟩).1, (Φ ⟨k, hk⟩).2, fun y => ?_⟩
    show _ = e (F (t, e.symm y))
    rw [← hkF, ← hΦ ⟨k, hk⟩, e.apply_symm_apply]

/-- **The braid group of any disc.**  The group `H(D, P) / I(D, P)` of the page is isomorphic to
`Braid.DiscBraidGroup` for any set of as many punctures of the unit disc.  The isomorphism is
conjugation by a homeomorphism of `D` onto the closed unit disc. -/
theorem exists_mulEquiv_discBraidGroup (hQ : D.marks.card = Q.card) :
    ∃ (e : D.carrier ≃ₜ closedBall (0 : ℂ) 1) (Ψ : D.BraidGroup ≃* DiscBraidGroup Q),
      ∀ (h : D.homeoGroup) (k : discHomeoGroup Q), (∀ z, k.1 (e z) = e (h.1 z)) →
        Ψ (QuotientGroup.mk h) = QuotientGroup.mk k := by
  obtain ⟨e, Φ, hΦ⟩ := exists_mulEquiv_discHomeoGroup D hQ
  have hmap : (Homeomorph.isotopicToOne D.homeoGroup).map (Φ : D.homeoGroup →* discHomeoGroup Q) =
      Homeomorph.isotopicToOne (discHomeoGroup Q) := by
    refine le_antisymm ?_ fun k hk => ⟨Φ.symm k, ?_, Φ.apply_symm_apply k⟩
    · rintro _ ⟨h, hh, rfl⟩
      exact map_mem_isotopicToOne e Φ hΦ hh
    · refine map_mem_isotopicToOne e.symm Φ.symm (fun k x => ?_) hk
      rw [eq_comm, Homeomorph.symm_apply_eq, ← hΦ, Φ.apply_symm_apply, e.apply_symm_apply]
  refine ⟨e, QuotientGroup.congr _ _ Φ hmap, fun h k hk => ?_⟩
  have hkh : Φ h = k := Subtype.ext (Homeomorph.ext fun x => by
    rw [← e.apply_symm_apply x, hΦ, hk])
  rw [← hkh]
  rfl

/-- For every disc of the plane and every set of `n` marked interior points, the group of the
page is Artin's braid group on `n` strands. -/
theorem nonempty_mulEquiv_braidGroup :
    Nonempty (D.BraidGroup ≃* Braid.BraidGroup D.marks.card) := by
  obtain ⟨-, Ψ, -⟩ := exists_mulEquiv_discBraidGroup D
    (Q := standardPunctures D.marks.card) (standardPunctures_card _).symm
  obtain ⟨f, hf, -⟩ := exists_braidGroup_hom_bijective D.marks.card
  exact ⟨Ψ.trans (MulEquiv.ofBijective f hf).symm⟩

end Checks
