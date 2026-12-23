/-
Powers of the twists followed by the slide of the points carry no essential curve to itself.
-/
import Canon.Bridge.Proofs.Surface.CurveSmoothing
import Canon.Surface.Peripheral
import Canon.Lemmas.Surface.Curve
import Canon.Lemmas.Topology.DiscPush
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.WordSlide.Irreducible

/-!
# No power of the word slide keeps an essential curve

On the standard closed surface the twists in the handles followed by the slide of the marked
points have no positive power which, up to homotopy relative to the points, carries a simple
closed curve essential off the points onto itself. The curve is only asked to be topological: it
is moved onto a smooth curve, for which this is the homological argument of the irreducibility of
the composite.

## Main results

* `Surface.not_subsingleton_inter_of_isEssential`: a disc bounded by a curve which is neither
  contractible nor peripheral off a finite set holds two of its points.
* `QuantumRep.exists_homotopicRel_image_eq_smooth`: smoothing a curve on the standard closed
  surface relative to marked points.
* `QuantumRep.image_ne_of_homotopicRel_wordSlide_pow`: the statement.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace QuantumRep

open Canon.HandlebodyProfile Canon.StandardSurface Canon.RegularFunction

variable {g : ℕ}

/-- A simple closed curve of the standard closed surface that avoids finitely many points is
carried onto a smooth one by a homeomorphism homotopic to the identity relative to the points. -/
theorem exists_homotopicRel_image_eq_smooth {P : Set (Surface g)} (hP : P.Finite)
    {C : Set (Surface g)} (hC : _root_.Surface.IsSimpleClosedCurve C) (hCP : Disjoint C P) :
    ∃ (c : Canon.SimpleClosedCurve (𝓡 2) (Surface g)) (k : Surface g ≃ₜ Surface g),
      (k : C(Surface g, Surface g)).HomotopicRel (ContinuousMap.id _) P ∧ k '' C = c.range :=
  _root_.Surface.exists_homotopicRel_image_eq_smooth hP hC hCP

end QuantumRep

namespace Surface

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- An embedded closed disc bounded by a curve of the complement of `P` that is there neither
contractible nor peripheral holds at least two points of `P`. -/
theorem not_subsingleton_inter_of_isEssential {P : Set X} {C : Set ↥Pᶜ}
    (hC₀ : ¬ IsContractibleCurve C) (hC₁ : ¬ IsPeripheralLoop C)
    {f : closedBall (0 : ℂ) 1 → X} (hf : IsEmbedding f)
    (hrim : f '' {z | ‖(z : ℂ)‖ = 1} = Subtype.val '' C) : ¬ (Set.range f ∩ P).Subsingleton := by
  intro hs
  by_cases hne : (Set.range f ∩ P).Nonempty
  · -- one point: a punctured disc closed in the complement
    obtain ⟨_, ⟨z₀, rfl⟩, hp⟩ := hne
    have hz₀ : ‖(z₀ : ℂ)‖ < 1 := by
      refine lt_of_le_of_ne (mem_closedBall_zero_iff.1 z₀.2) fun h => ?_
      obtain ⟨y, -, hy⟩ := hrim.subset (mem_image_of_mem f h)
      exact y.2 (hy ▸ hp)
    let ψ : closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1 := fun z =>
      ⟨DiscPush.cone z₀ z, mem_closedBall_zero_iff.2
        (DiscPush.norm_cone_le hz₀.le (mem_closedBall_zero_iff.1 z.2))⟩
    have hψc : Continuous ψ :=
      (DiscPush.continuous_cone.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _
    have hψi : Injective ψ := fun z w h =>
      Subtype.ext (DiscPush.cone_injective hz₀ (congrArg Subtype.val h))
    have hψs : Surjective ψ := fun w => by
      obtain ⟨z, hz, hzw⟩ := DiscPush.exists_cone_eq (z₀ : ℂ) (mem_closedBall_zero_iff.1 w.2)
      exact ⟨⟨z, mem_closedBall_zero_iff.2 hz⟩, Subtype.ext hzw⟩
    have : CompactSpace (closedBall (0 : ℂ) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
    have hψ0 : ∀ z : closedBall (0 : ℂ) 1, ψ z = z₀ ↔ (z : ℂ) = 0 := fun z => by
      have h0 : ψ ⟨0, mem_closedBall_self zero_le_one⟩ = z₀ := Subtype.ext (DiscPush.cone_zero _)
      refine ⟨fun h => congrArg Subtype.val (hψi (h.trans h0.symm)), fun h => ?_⟩
      rw [← h0]
      exact congrArg ψ (Subtype.ext h)
    have hF : IsEmbedding (f ∘ ψ) := hf.comp (hψc.isClosedEmbedding hψi).isEmbedding
    have hout : ∀ z : ↥(closedBall (0 : ℂ) 1 \ {0}), f (ψ ⟨z, z.2.1⟩) ∈ Pᶜ := fun z hz => by
      have h := hs ⟨mem_range_self (ψ ⟨z, z.2.1⟩), hz⟩ ⟨mem_range_self z₀, hp⟩
      exact z.2.2 ((hψ0 _).1 (hf.injective h))
    refine hC₁ ⟨fun z => ⟨f (ψ ⟨z, z.2.1⟩), hout z⟩, ⟨?_, ?_⟩, ?_⟩
    · exact (hF.comp (IsEmbedding.inclusion sdiff_subset)).codRestrict Pᶜ hout
    · have hcl : IsClosed (Set.range f) :=
        (isCompact_range hf.continuous).isClosed
      convert hcl.preimage (continuous_subtype_val (p := (· ∈ Pᶜ))) using 1
      refine Subset.antisymm (range_subset_iff.2 fun z => mem_range_self _) ?_
      rintro ⟨x, hx⟩ ⟨w, rfl⟩
      obtain ⟨z, rfl⟩ := hψs w
      have hz0 : (z : ℂ) ≠ 0 := fun h => hx (((hψ0 z).2 h).symm ▸ hp)
      exact ⟨⟨z, z.2, hz0⟩, rfl⟩
    · refine Subtype.val_injective.image_injective (Eq.trans ?_ hrim)
      rw [← image_comp]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨z, hz, rfl⟩
        refine ⟨ψ ⟨z, z.2.1⟩, ?_, rfl⟩
        show ‖DiscPush.cone z₀ z‖ = 1
        rw [DiscPush.cone_of_norm_eq_one _ hz]
        exact hz
      · rintro _ ⟨w, hw, rfl⟩
        have hw0 : (w : ℂ) ≠ 0 := fun h => by
          rw [mem_ofPred_eq, h, norm_zero] at hw
          exact zero_ne_one hw
        refine ⟨⟨w, w.2, hw0⟩, hw, ?_⟩
        show f (ψ w) = f w
        exact congrArg f (Subtype.ext (DiscPush.cone_of_norm_eq_one _ hw))
  · -- no point: a disc in the complement
    rw [not_nonempty_iff_eq_empty] at hne
    have hout : ∀ z, f z ∈ Pᶜ := fun z hz =>
      (hne.subset ⟨mem_range_self z, hz⟩ : f z ∈ (∅ : Set X))
    refine hC₀ (BoundsDisk.isContractibleCurve ⟨fun z => ⟨f z, hout z⟩,
      hf.codRestrict Pᶜ hout, Subtype.val_injective.image_injective (Eq.trans ?_ hrim)⟩)
    rw [← image_comp]
    rfl

end Surface

namespace QuantumRep

open Canon.HandlebodyProfile Canon.StandardSurface Canon.RegularFunction

variable {g : ℕ}

/-- Homotopies relative to a set compose when the first map carries the set into itself. -/
theorem homotopicRel_comp {X : Type*} [TopologicalSpace X] {P : Set X} {f f' h h' : C(X, X)}
    (hf : f.HomotopicRel f' P) (hh : h.HomotopicRel h' P) (hfP : ∀ x ∈ P, f x ∈ P) :
    (h.comp f).HomotopicRel (h'.comp f') P := by
  obtain ⟨F⟩ := hf
  obtain ⟨H⟩ := hh
  refine ⟨{ toHomotopy := ⟨⟨fun p => H (p.1, F p), by fun_prop⟩, fun x => ?_, fun x => ?_⟩,
            prop' := fun t x hx => ?_ }⟩
  · simp
  · simp
  · show H (t, F (t, x)) = h (f x)
    rw [F.eq_fst t hx, H.eq_fst t (hfP x hx)]

/-- No homeomorphism homotopic, relative to the marked points, to a positive power of the twists
followed by the slide carries an essential simple closed curve onto itself. -/
theorem image_ne_of_homotopicRel_wordSlide_pow (hg : 2 ≤ g) {n : ℕ} (hn : 0 < n) (hng : n ≤ g)
    {k : ℕ → ℤ} (hk : ∀ j < g, (g : ℤ) < k j) (hinj : Set.InjOn k (Set.Iio g)) {m : ℕ} (hm : 0 < m)
    (h : Surface g ≃ₜ Surface g)
    (hh : (h : C(Surface g, Surface g)).HomotopicRel
      (((wordSlide hg n k ^ m : _) : Surface g ≃ₜ Surface g) : C(Surface g, Surface g))
      (slidePoints (g := g) (by omega) n : Set (Surface g)))
    {C : Set ↥((slidePoints (g := g) (by omega) n : Set (Surface g))ᶜ)}
    (hC : _root_.Surface.IsSimpleClosedCurve C) (hC₀ : ¬ _root_.Surface.IsContractibleCurve C)
    (hC₁ : ¬ _root_.Surface.IsPeripheralLoop C) :
    h '' (Subtype.val '' C) ≠ Subtype.val '' C := by
  intro himg
  let P : Set (Surface g) := (slidePoints (g := g) (by omega) n : Set (Surface g))
  have hCP : Disjoint (Subtype.val '' C) P :=
    disjoint_left.2 fun x hx hxP => by
      obtain ⟨y, -, rfl⟩ := hx
      exact y.2 hxP
  obtain ⟨c, e, he, hec⟩ := exists_homotopicRel_image_eq_smooth (Finset.finite_toSet _)
    (_root_.Surface.IsSimpleClosedCurve.image hC IsEmbedding.subtypeVal) hCP
  have hefix : ∀ x ∈ P, e x = x := by
    obtain ⟨E⟩ := he
    intro x hx
    exact E.fst_eq_snd hx
  have hesymm : (e.symm : C(Surface g, Surface g)).HomotopicRel (ContinuousMap.id _) P := by
    have h1 := homotopicRel_comp (f := (e.symm : C(Surface g, Surface g)))
      (f' := (e.symm : C(Surface g, Surface g))) ⟨ContinuousMap.HomotopyRel.refl _ P⟩ he.symm
      fun x hx => by
        show e.symm x ∈ P
        rwa [e.symm_apply_eq.2 (hefix x hx).symm]
    have h2 : (e : C(Surface g, Surface g)).comp (e.symm : C(Surface g, Surface g)) =
        ContinuousMap.id _ := ContinuousMap.ext e.apply_symm_apply
    rwa [ContinuousMap.id_comp, h2] at h1
  have hfix : ∀ x ∈ P, h x = x := by
    obtain ⟨H⟩ := hh
    intro x hx
    have hf := ((shiftsArcs_of_mk_eq_pow hg k m (f := wordSlide hg n k ^ m)
      (map_pow _ _ _)) x hx).1
    exact (H.fst_eq_snd hx).trans hf
  set h' : Surface g ≃ₜ Surface g := e.symm.trans (h.trans e)
  have hh' : (h' : C(Surface g, Surface g)).HomotopicRel
      (((wordSlide hg n k ^ m : _) : Surface g ≃ₜ Surface g) : C(Surface g, Surface g)) P := by
    have h1 := homotopicRel_comp (homotopicRel_comp hesymm hh fun x hx => by
      show e.symm x ∈ P
      rwa [e.symm_apply_eq.2 (hefix x hx).symm]) he fun x hx => by
      show h (e.symm x) ∈ P
      rwa [e.symm_apply_eq.2 (hefix x hx).symm, hfix x hx]
    exact h1
  obtain ⟨H⟩ := hh'.symm
  have hf := (shiftsArcs_of_mk_eq_pow hg k m (f := wordSlide hg n k ^ m)
    (map_pow _ _ _)).congr_homotopy H.toHomotopy fun a ha t =>
      (H.eq_fst t ha).trans ((shiftsArcs_of_mk_eq_pow hg k m (f := wordSlide hg n k ^ m)
        (map_pow _ _ _)) a ha).1
  have himg' : h' '' c.range = c.range := by
    rw [← hec, ← image_comp]
    conv_rhs => rw [← himg, ← image_comp]
    exact image_congr fun x _ => by simp [h']
  have hdisj : Disjoint c.range P := disjoint_left.2 fun x hx hxP => by
    obtain ⟨y, hy, rfl⟩ := hec.symm.subset hx
    have hye : y = e y := e.injective (hefix (e y) hxP).symm
    exact disjoint_left.1 hCP hy (by rw [hye]; exact hxP)
  have hess : c.IsEssentialRel P := by
    refine ⟨by simpa [ModelWithCorners.Boundaryless.boundary_eq_empty] using hdisj,
      fun f hf' hrim hsub => ?_, fun f hf' h0 h1 => ?_⟩
    · refine _root_.Surface.not_subsingleton_inter_of_isEssential hC₀ hC₁
        (f := e.symm ∘ f) (e.symm.isEmbedding.comp hf') ?_ ?_
      · rw [image_comp, hrim, ← hec, ← image_comp, e.symm_comp_self, image_id]
      · rintro x ⟨⟨a, rfl⟩, hx⟩ y ⟨⟨b, rfl⟩, hy⟩
        have ha : f a = e.symm (f a) := by
          simpa using hefix _ hx
        have hb : f b = e.symm (f b) := by
          simpa using hefix _ hy
        exact congrArg e.symm (hsub ⟨mem_range_self a, by rw [ha]; exact hx⟩
          ⟨mem_range_self b, by rw [hb]; exact hy⟩)
    · obtain ⟨-, hxb⟩ := h1.trans_eq ModelWithCorners.Boundaryless.boundary_eq_empty
        (mem_image_of_mem f (show ((1 : Circle), (1 : I)) ∈ {x : Circle × I | x.2 = 1} from rfl))
  have hpc : slidePoint (g := g) (by omega) n 0 ∉ c.range := fun h0 =>
    disjoint_left.1 hdisj h0 (Finset.mem_coe.2 (mem_slidePoints.2 ⟨0, hn, rfl⟩))
  by_cases hconn : IsPreconnected c.rangeᶜ
  · exact not_image_eq_of_isPreconnected hg hf hn hk hm h' rfl hconn hpc himg'
  · obtain ⟨b, U, V, hs⟩ := Canon.SimpleClosedCurve.exists_areSides
      (Canon.StandardCollar.orientation g) hconn
    rcases hs.union_eq.symm.subset hpc with h0 | h0
    · exact not_image_eq_of_areSides hg hf hn hng hk hinj hm h' rfl hess hs h0 himg'
    · exact not_image_eq_of_areSides hg hf hn hng hk hinj hm h' rfl hess hs.symm h0 himg'

end QuantumRep
