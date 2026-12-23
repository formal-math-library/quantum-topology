/-
The sphere of a cut ball with its discs replaced.
-/
import Canon.Lemmas.BorderedFloer.Gluing.Proofs.CutBall
import Canon.Lemmas.FloerAnalysis.MOV.SphereArcs
import Canon.Lemmas.Jordan.Arc
import Canon.Lemmas.Topology.DiscCone

/-!
# Arcs of a surface cut along bounding curves

A body is cut into a ball along discs.  On the sphere of the ball the discs can be replaced by
other maps of discs with the same rims, for example by discs which miss a given set.  So two arcs
of the surface off the curves, with the same ends, are homotopic in the body off a set which meets
the surface only at these ends, as soon as the curves bound discs off this set.

## Main definitions and results

* `BorderedFloer.Gluing.BoundsOff`: the curve bounds a disc of the body off a set.
* `BorderedFloer.Gluing.IsBallCut.exists_cappedSphere`: the sphere with new discs.
* `BorderedFloer.Gluing.IsBallCut.exists_homotopy_arcs`: the homotopy.
-/

noncomputable section

open Set Metric Function Topology

namespace BorderedFloer.Gluing

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {X : Type*} [TopologicalSpace X] {ι : Type*} {U F R : Set X} {c : ι → Set X} {G : E3 → X}
  {d : ι × Bool → E2 → E3}

/-- The curve `c` bounds a disc in the body `U` off the set `R`. -/
def BoundsOff (U R c : Set X) : Prop :=
  ∃ (γ : Circle → X) (E : C(closedBall (0 : ℂ) 1, X)), IsEmbedding γ ∧ range γ = c ∧
    range E ⊆ U \ R ∧ ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → E ζ = γ u

namespace IsBallCut

/-- A disc of the sphere can be replaced by one off the set. -/
theorem exists_newDisc (h : IsBallCut U F c G d) (p : ι × Bool) (hc : BoundsOff U R (c p.1)) :
    ∃ e : E2 → X, ContinuousOn e (closedBall 0 1) ∧ MapsTo e (closedBall 0 1) (U \ R) ∧
      ∀ θ ∈ sphere (0 : E2) 1, e θ = G (d p θ) := by
  obtain ⟨γ, E, hγ, hγc, hE, hEγ⟩ := hc
  let L := Complex.orthonormalBasisOneI.repr
  have hL : ∀ u : Circle, L u ∈ sphere (0 : E2) 1 := fun u => by
    rw [mem_sphere_zero_iff_norm, L.norm_map]
    exact u.norm_coe
  have hγR : ∀ u, γ u ∈ U \ R := fun u => by
    rw [← hEγ ⟨u, mem_closedBall_zero_iff.2 u.norm_coe.le⟩ u rfl]
    exact hE (mem_range_self _)
  have hrim : ∀ u : Circle, ∃ v, γ v = G (d p (L u)) := fun u => by
    have := (h.apply_rim_mem p (hL u)).2
    rwa [← hγc] at this
  choose τ hτ using hrim
  have hτc : Continuous τ := hγ.continuous_iff.2 <| by
    rw [show γ ∘ τ = fun u : Circle => G (d p (L u)) from funext hτ]
    exact h.continuousOn_map.comp_continuous ((h.continuousOn_disc p).comp_continuous
      (L.continuous.comp continuous_subtype_val) fun u => sphere_subset_closedBall (hL u))
      fun u => h.disc_mem_closedBall p (sphere_subset_closedBall (hL u))
  let γ' : C(Circle, ↥(U \ R)) := ⟨fun u => ⟨γ u, hγR u⟩, hγ.continuous.subtype_mk _⟩
  have hnull : γ'.Nullhomotopic := (Circle.nullhomotopic_iff_exists_extension_closedBall _).2
    ⟨⟨fun ζ => ⟨E ζ, hE (mem_range_self ζ)⟩, E.continuous.subtype_mk _⟩,
      fun u => Subtype.ext (hEγ _ u rfl)⟩
  obtain ⟨e, he⟩ := (Circle.nullhomotopic_iff_exists_extension_closedBall _).1
    (hnull.comp_left ⟨τ, hτc⟩)
  set r : E2 → closedBall (0 : ℂ) 1 := fun x =>
    if hx : ‖L.symm x‖ ≤ 1 then ⟨L.symm x, mem_closedBall_zero_iff.2 hx⟩ else ⟨0, by simp⟩ with hr
  have hrv : ∀ x ∈ closedBall (0 : E2) 1, (r x : ℂ) = L.symm x := fun x hx => by
    simp only [hr]
    rw [dif_pos (by rw [L.symm.norm_map]; exact mem_closedBall_zero_iff.1 hx)]
  have hrc : ContinuousOn r (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_induced_rng.2 ((L.symm.continuous.comp continuous_subtype_val).congr
      fun x => (hrv x x.2).symm)
  refine ⟨fun x => (e (r x) : X), (continuous_subtype_val.comp e.continuous).comp_continuousOn hrc,
    fun x _ => (e (r x)).2, fun θ hθ => ?_⟩
  have hθ' : ‖L.symm θ‖ = 1 := by rw [L.symm.norm_map]; exact mem_sphere_zero_iff_norm.1 hθ
  let u : Circle := ⟨L.symm θ, mem_sphere_zero_iff_norm.2 hθ'⟩
  have hru : r θ = Circle.toClosedBall u := Subtype.ext (hrv θ (sphere_subset_closedBall hθ))
  show (e (r θ) : X) = _
  rw [hru]
  refine (congrArg Subtype.val (he u)).trans ?_
  show γ (τ u) = _
  rw [hτ]
  exact congrArg (fun x => G (d p x)) (L.apply_symm_apply θ)

/-- **The sphere with new discs.** The discs of the sphere of a cut ball are replaced by discs off
the set. -/
theorem exists_cappedSphere [Finite ι] (h : IsBallCut U F c G d) (hF : IsClosed F)
    (hc : ∀ i, BoundsOff U R (c i)) :
    ∃ q : E3 → X, ContinuousOn q (sphere 0 1) ∧ MapsTo q (sphere 0 1) U ∧
      (∀ x ∈ sphere (0 : E3) 1, G x ∈ F → q x = G x) ∧
      ∀ x ∈ sphere (0 : E3) 1, G x ∈ F ∨ q x ∉ R := by
  classical
  choose e he heR hrim using fun p : ι × Bool => h.exists_newDisc p (hc p.1)
  set D : ι × Bool → Set E3 := fun p => d p '' closedBall 0 1
  set κ : ι × Bool → E3 → E2 := fun p => invFunOn (d p) (closedBall 0 1)
  have hinj : ∀ p, InjOn (d p) (closedBall 0 1) := fun p z hz w hw hzw =>
    (h.disc_injective hz hw hzw).2
  have hκ : ∀ p, ∀ z ∈ closedBall (0 : E2) 1, κ p (d p z) = z := fun p z hz =>
    (hinj p).leftInvOn_invFunOn hz
  set q : E3 → X := fun x => if hx : ∃ p, x ∈ D p then e hx.choose (κ hx.choose x) else G x
    with hq
  have hqd : ∀ p, ∀ z ∈ closedBall (0 : E2) 1, q (d p z) = e p z := fun p z hz => by
    have hx : ∃ p', d p z ∈ D p' := ⟨p, z, hz, rfl⟩
    obtain ⟨w, hw, hwz⟩ := hx.choose_spec
    have hp : hx.choose = p := (h.disc_injective hw hz hwz).1
    simp only [hq]
    rw [dif_pos hx, hp, hκ p z hz]
  have hqF : ∀ x ∈ closedBall (0 : E3) 1, G x ∈ F → q x = G x := fun x hx hxF => by
    by_cases hD : ∃ p, x ∈ D p
    · obtain ⟨p, z, hz, rfl⟩ := hD
      rw [hqd p z hz, hrim p z (h.mem_sphere_of_disc_mem hz hxF)]
    · exact dif_neg hD
  have hcov : ∀ x ∈ sphere (0 : E3) 1, G x ∈ F ∨ ∃ p, x ∈ D p := fun x hx => by
    by_contra! hn
    exact hn.1 ((h.mem_iff (sphere_subset_closedBall hx)).2 ⟨hx, fun p ⟨z, hz, hzx⟩ =>
      hn.2 p ⟨z, ball_subset_closedBall hz, hzx⟩⟩)
  have hFc : IsClosed (closedBall (0 : E3) 1 ∩ G ⁻¹' F) :=
    h.continuousOn_map.preimage_isClosed_of_isClosed isClosed_closedBall hF
  have hDc : ∀ p, IsCompact (D p) := fun p =>
    (isCompact_closedBall (0 : E2) 1).image_of_continuousOn (h.continuousOn_disc p)
  refine ⟨q, ?_, fun x hx => ?_, fun x hx => hqF x (sphere_subset_closedBall hx), fun x hx => ?_⟩
  · have h1 : ContinuousOn q (closedBall (0 : E3) 1 ∩ G ⁻¹' F) :=
      (h.continuousOn_map.mono inter_subset_left).congr fun x hx => hqF x hx.1 hx.2
    have h2 : ContinuousOn q (⋃ p, D p) := (locallyFinite_of_finite D).continuousOn_iUnion
      (fun p => (hDc p).isClosed) fun p => by
        refine ((he p).comp (Jordan.continuousOn_invFunOn (isCompact_closedBall (0 : E2) 1)
          (h.continuousOn_disc p) (hinj p)) fun x hx => invFunOn_mem hx).congr ?_
        rintro _ ⟨z, hz, rfl⟩
        exact (hqd p z hz).trans (congrArg (e p) (hκ p z hz).symm)
    refine (h1.union_of_isClosed h2 hFc (isClosed_iUnion_of_finite fun p => (hDc p).isClosed)).mono
      fun x hx => ?_
    exact (hcov x hx).imp (fun hF' => ⟨sphere_subset_closedBall hx, hF'⟩) mem_iUnion.2
  · rcases hcov x hx with hF' | ⟨p, z, hz, rfl⟩
    · rw [hqF x (sphere_subset_closedBall hx) hF']
      exact h.subset hF'
    · rw [hqd p z hz]
      exact (heR p hz).1
  · refine (hcov x hx).imp_right ?_
    rintro ⟨p, z, hz, rfl⟩
    rw [hqd p z hz]
    exact (heR p hz).2

/-- A path of the surface off the curves lifts to the sphere. -/
theorem exists_lift_arc [T2Space X] (h : IsBallCut U F c G d) {a : ℝ → X} {I : Set ℝ} (ha : ContinuousOn a I)
    (haF : MapsTo a I (F \ ⋃ i, c i)) :
    ∃ a' : ℝ → sphere (0 : E3) 1, ContinuousOn a' I ∧ ∀ s ∈ I, G (a' s) = a s := by
  have hex : ∀ s ∈ I, ∃ x : sphere (0 : E3) 1, G x = a s := fun s hs => by
    obtain ⟨x, hx, hxa⟩ := h.image_eq.ge (h.subset (haF hs).1)
    exact ⟨⟨x, ((h.mem_iff hx).1 (hxa ▸ (haF hs).1)).1⟩, hxa⟩
  have : Nonempty (sphere (0 : E3) 1) := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  choose! a' ha' using hex
  refine ⟨a', fun s hs => tendsto_subtype_rng.2 ?_, ha'⟩
  refine Canon.tendsto_of_unique_fibre (isCompact_closedBall (0 : E3) 1)
    (.of_forall fun t => sphere_subset_closedBall (a' t).2) h.continuousOn_map ?_ fun z hz hza => ?_
  · refine ((ha s hs).congr (fun t ht => ha' t ht) (ha' s hs)).tendsto.congr fun t => rfl
  · exact (h.unique_of_notMem_curve (sphere_subset_closedBall (a' s).2) hz (ha' s hs ▸ (haF hs).1)
      (ha' s hs ▸ (haF hs).2) hza).1

/-- **Arcs off the curves are homotopic.** Two arcs of the surface off the curves of a cut ball,
with the same ends, are homotopic in the body off a set which meets the surface at most at the
ends, if the curves bound discs off this set. -/
theorem exists_homotopy_arcs [T2Space X] [Finite ι] (h : IsBallCut U F c G d) (hF : IsClosed F)
    (hc : ∀ i, BoundsOff U R (c i)) {a b : ℝ → X} (ha : ContinuousOn a (Icc (-1) 1))
    (hb : ContinuousOn b (Icc (-1) 1)) (haF : MapsTo a (Icc (-1) 1) (F \ ⋃ i, c i))
    (hbF : MapsTo b (Icc (-1) 1) (F \ ⋃ i, c i)) (hab : b (-1) = a (-1) ∧ b 1 = a 1)
    (hne : a (-1) ≠ a 1) (haI : ∀ s ∈ Ioo (-1 : ℝ) 1, a s ≠ a (-1) ∧ a s ≠ a 1)
    (hbI : ∀ s ∈ Ioo (-1 : ℝ) 1, b s ≠ a (-1) ∧ b s ≠ a 1) (hR : R ∩ F ⊆ {a (-1), a 1}) :
    ∃ H : ℝ × ℝ → X, ContinuousOn H (Icc (-1) 1 ×ˢ Icc 0 1) ∧
      (∀ s ∈ Icc (-1 : ℝ) 1, H (s, 0) = a s ∧ H (s, 1) = b s) ∧
      (∀ t, H (-1, t) = a (-1) ∧ H (1, t) = a 1) ∧ (∀ p, H p ∈ U) ∧
      ∀ s ∈ Ioo (-1 : ℝ) 1, ∀ t, H (s, t) ∉ R := by
  obtain ⟨q, hq, hqU, hqF, hqR⟩ := h.exists_cappedSphere hF hc
  obtain ⟨a', ha', haG⟩ := h.exists_lift_arc ha haF
  obtain ⟨b', hb', hbG⟩ := h.exists_lift_arc hb hbF
  have hm : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := left_mem_Icc.2 (by norm_num)
  have hp : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := right_mem_Icc.2 (by norm_num)
  have huniq : ∀ {s : ℝ}, s ∈ Icc (-1 : ℝ) 1 → ∀ x : sphere (0 : E3) 1, G x = a s → x = a' s :=
    fun {s} hs x hx => Subtype.ext (h.unique_of_notMem_curve (sphere_subset_closedBall (a' s).2)
      (sphere_subset_closedBall x.2) (haG s hs ▸ (haF hs).1) (haG s hs ▸ (haF hs).2)
        (hx.trans (haG s hs).symm)).1
  obtain ⟨H, hH, hH0, hH1, hHI⟩ := FloerAnalysis.exists_homotopy_sphere_arcs
    (P := a' (-1)) (Q := a' 1) (fun he => hne (by rw [← haG _ hm, ← haG _ hp, he])) ha' hb'
    ⟨rfl, rfl⟩ ⟨huniq hm _ ((hbG _ hm).trans hab.1), huniq hp _ ((hbG _ hp).trans hab.2)⟩
    (fun s hs => ⟨fun he => (haI s hs).1 (by
        rw [← haG s (Ioo_subset_Icc_self hs), he, haG _ hm]), fun he => (haI s hs).2 (by
        rw [← haG s (Ioo_subset_Icc_self hs), he, haG _ hp])⟩)
    (fun s hs => ⟨fun he => (hbI s hs).1 (by
        rw [← hbG s (Ioo_subset_Icc_self hs), he, haG _ hm]), fun he => (hbI s hs).2 (by
        rw [← hbG s (Ioo_subset_Icc_self hs), he, haG _ hp])⟩)
  have hval : ∀ {x : sphere (0 : E3) 1} {y : X}, G x = y → y ∈ F → q x = y := fun {x y} hx hy =>
    (hqF x x.2 (hx ▸ hy)).trans hx
  refine ⟨fun p => q (H p),
    hq.comp (continuous_subtype_val.comp_continuousOn hH) fun p _ => (H p).2,
    fun s hs => ⟨?_, ?_⟩, fun t => ⟨?_, ?_⟩, fun p => hqU (H p).2, fun s hs t hRq => ?_⟩
  · show q (H (s, 0)) = _
    rw [(hH0 s hs).1]
    exact hval (haG s hs) (haF hs).1
  · show q (H (s, 1)) = _
    rw [(hH0 s hs).2]
    exact hval (hbG s hs) (hbF hs).1
  · show q (H (-1, t)) = _
    rw [(hH1 t).1]
    exact hval (haG _ hm) (haF hm).1
  · show q (H (1, t)) = _
    rw [(hH1 t).2]
    exact hval (haG _ hp) (haF hp).1
  · rcases hqR _ (H (s, t)).2 with hF' | hn
    · have he := hqF _ (H (s, t)).2 hF'
      rcases hR ⟨hRq, show q (H (s, t)) ∈ F from he ▸ hF'⟩ with h1 | h1
      · exact (hHI s hs t).1 (huniq hm _ (he.symm.trans h1))
      · exact (hHI s hs t).2 (huniq hp _ (he.symm.trans h1))
    · exact hn hRq

end IsBallCut
end BorderedFloer.Gluing
