/-
The circle along which a disc of a surface is replaced.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Sutured.DiagramMove

/-!
# Replacing a disc of a surface

Two surfaces in a space agree outside a closed set `B`, which meets the first of them in a disc.
The rim of the disc then lies on both surfaces, and every point of it is a limit of points of the
second surface inside `B` off the rim, and of points outside `B`.

## Main results

* `Checks.SuturedDiagrams.exists_rim`
-/

open Set Topology Function Metric Sutured.BalancedDiagram

noncomputable section

namespace Checks.SuturedDiagrams

variable {X S S' : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace S]
  [ChartedSpace ℂ S] [TopologicalSpace S'] [ChartedSpace ℂ S'] {ι : S → X} {ι' : S' → X}
  {B : Set X}

/-- Continuous injective maps between surfaces are open. -/
private theorem isOpenMap_of_injective {f : S → S'} (hf : Continuous f) (hi : Injective f) :
    IsOpenMap f :=
  Brouwer.isOpenMap_of_continuous_of_injective (E := ℂ) (F := ℂ) rfl continuous_id injective_id
    (fun p => ⟨chartAt ℂ p, mem_chart_source ℂ p⟩) (fun p => ⟨chartAt ℂ p, mem_chart_source ℂ p⟩)
    hf hi

/-- **The rim of a replaced disc.** The disc in which `B` meets the first surface has a rim `P`,
which lies on both surfaces.  What `B` cuts out of either surface is open without the rim, and
near every point of the rim the second surface has points inside `B` off the rim and points
outside `B`. -/
theorem exists_rim (hι : IsEmbedding ι) (hι' : IsEmbedding ι')
    (h : IsDiscReplacement (range ι) (range ι') B) :
    ∃ c : Circle → X, IsEmbedding c ∧ range c ⊆ B ∧ range c ⊆ range ι ∧ range c ⊆ range ι' ∧
      IsOpen (ι ⁻¹' (B \ range c)) ∧ IsOpen (ι' ⁻¹' (B \ range c)) ∧
      ι' ⁻¹' range c ⊆ closure (ι' ⁻¹' (B \ range c)) ∧
      ι' ⁻¹' range c ⊆ closure (ι' ⁻¹' B)ᶜ := by
  obtain ⟨⟨θ⟩, hS⟩ := h
  choose ψ hψ using fun z : closedBall (0 : ℂ) 1 => (θ.symm z).2.1
  have hψc : Continuous ψ := hι.isInducing.continuous_iff.2
    ((continuous_subtype_val.comp θ.symm.continuous).congr fun z => (hψ z).symm)
  have hψi : Injective ψ := fun z w hzw => θ.symm.injective (Subtype.ext (by
    rw [← hψ, ← hψ, hzw]))
  have hψB : ∀ z, ι (ψ z) ∈ B := fun z => hψ z ▸ (θ.symm z).2.2
  have hsurj : ∀ s, ι s ∈ B → ∃ z, ψ z = s := fun s hs =>
    ⟨θ ⟨ι s, mem_range_self s, hs⟩, hι.injective (by rw [hψ, θ.symm_apply_apply])⟩
  let b : Circle → closedBall (0 : ℂ) 1 := fun u => ⟨u, by simp [Circle.norm_coe]⟩
  let c : Circle → X := fun u => ι (ψ (b u))
  have hrim : ∀ z, ι (ψ z) ∈ range c ↔ ‖(z : ℂ)‖ = 1 := fun z => by
    refine ⟨fun ⟨u, hu⟩ => ?_, fun hz => ⟨⟨z, by simpa [Submonoid.unitSphere] using hz⟩, rfl⟩⟩
    rw [← hψi (hι.injective hu)]
    exact Circle.norm_coe u
  have hdisc : ∀ z, ι (ψ z) ∈ B \ range c ↔ ‖(z : ℂ)‖ < 1 := fun z => by
    rw [Set.mem_sdiff, hrim, and_iff_right (hψB z), lt_iff_le_and_ne,
      and_iff_right (mem_closedBall_zero_iff.1 z.2)]
  -- an open part of the first surface inside `B` misses the rim
  have key : ∀ W : Set S, IsOpen W → (∀ s ∈ W, ι s ∈ B) → ∀ s ∈ W, ι s ∉ range c := by
    intro W hW hWB s hs hsc
    let f : (⟨W, hW⟩ : TopologicalSpace.Opens S) → ℂ := fun s =>
      θ ⟨ι s, mem_range_self _, hWB s s.2⟩
    have hf : Continuous f := continuous_subtype_val.comp (θ.continuous.comp
      ((hι.continuous.comp continuous_subtype_val).subtype_mk _))
    have hfi : Injective f := fun x y hxy => Subtype.ext (hι.injective
      (congrArg Subtype.val (θ.injective (Subtype.ext hxy))))
    have hball : range f ⊆ ball (0 : ℂ) 1 := by
      rw [← interior_closedBall (0 : ℂ) one_ne_zero]
      exact interior_maximal (range_subset_iff.2 fun x => Subtype.property _)
        (isOpenMap_of_injective hf hfi).isOpen_range
    obtain ⟨z, rfl⟩ := hsurj s (hWB s hs)
    have hz : f ⟨ψ z, hs⟩ = z :=
      congrArg Subtype.val (θ.toEquiv.eq_symm_apply.1 (Subtype.ext (hψ z)))
    have := mem_ball_zero_iff.1 (hball ⟨_, hz⟩)
    exact this.ne ((hrim z).1 hsc)
  have hint : ∀ x ∈ range c, x ∉ interior B := by
    rintro _ ⟨u, rfl⟩ hx
    exact key _ (isOpen_interior.preimage hι.continuous) (fun s hs => interior_subset hs) _ hx
      (mem_range_self u)
  have hcS : range c ⊆ range ι := range_subset_iff.2 fun u => mem_range_self _
  have hcS' : range c ⊆ range ι' := fun x hx => (hS.symm.subset ⟨hcS hx, hint x hx⟩).1
  have hcB : range c ⊆ B := range_subset_iff.2 fun u => hψB _
  -- the open disc
  have hopen : IsOpen (ι ⁻¹' (B \ range c)) := by
    have := Brouwer.isOpen_image_ball_of_continuous_of_injective (E := ℂ) (F := ℂ) rfl
      continuous_id injective_id (fun p => ⟨chartAt ℂ p, mem_chart_source ℂ p⟩) hψc hψi
    convert this using 1
    ext s
    refine ⟨fun hs => ?_, fun ⟨z, hz, hzs⟩ => hzs ▸ (hdisc z).2 hz⟩
    obtain ⟨z, rfl⟩ := hsurj s hs.1
    exact ⟨z, (hdisc z).1 hs, rfl⟩
  obtain ⟨W₀, hW₀, hWe⟩ := hι.isInducing.isOpen_iff.1 hopen
  have hW₀' : ∀ s, ι s ∈ W₀ ↔ ι s ∈ B \ range c := fun s => Set.ext_iff.1 hWe s
  refine ⟨c, ((hι.continuous.comp (hψc.comp (by fun_prop : Continuous b))).isClosedEmbedding
    fun u v huv => ?_).isEmbedding, hcB, hcS, hcS', hopen, ?_, fun y hy => ?_, fun y hy => ?_⟩
  · exact Subtype.ext (congrArg (fun z : closedBall (0 : ℂ) 1 => (z : ℂ))
      (hψi (hι.injective huv)))
  · convert (isOpen_interior.union hW₀).preimage hι'.continuous using 1
    ext y
    by_cases hy : ι' y ∈ interior B
    · exact iff_of_true ⟨interior_subset hy, fun h => hint _ h hy⟩ (Or.inl hy)
    · obtain ⟨s, hs⟩ := (hS.subset ⟨mem_range_self y, hy⟩).1
      rw [mem_preimage, mem_preimage, mem_union, or_iff_right hy, ← hs, hW₀']
  · refine mem_closure_iff.2 fun O hO hyO => by_contra fun hemp => ?_
    have hOS : ∀ x : (⟨O, hO⟩ : TopologicalSpace.Opens S'), ι' x ∈ range ι := fun x => by
      by_cases hx : ι' x ∈ interior B
      · exact hcS (by_contra fun hxc => hemp ⟨x, x.2, interior_subset hx, hxc⟩)
      · exact (hS.subset ⟨mem_range_self _, hx⟩).1
    choose j hj using hOS
    have hjo : IsOpen (range j) := (isOpenMap_of_injective (hι.isInducing.continuous_iff.2
      ((hι'.continuous.comp continuous_subtype_val).congr fun x => (hj x).symm))
      fun x x' h => Subtype.ext (hι'.injective (by rw [← hj, ← hj, h]))).isOpen_range
    have hdense : Dense {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ < 1} := Subtype.dense_iff.2 <|
      (closure_ball (0 : ℂ) one_ne_zero).superset.trans (closure_mono fun w hw =>
        ⟨⟨w, ball_subset_closedBall hw⟩, mem_ball_zero_iff.1 hw, rfl⟩)
    obtain ⟨u, hu⟩ : ι' y ∈ range c := hy
    obtain ⟨z, ⟨x, hx⟩, hz⟩ := hdense.inter_open_nonempty _ (hjo.preimage hψc)
      ⟨b u, ⟨y, hyO⟩, hι.injective ((hj _).trans hu.symm)⟩
    exact hemp ⟨x, x.2, by rw [mem_preimage, ← hj, hx]; exact (hdisc z).2 hz⟩
  · refine mem_closure_iff.2 fun O hO hyO => by_contra fun hemp => ?_
    obtain ⟨N, hN, rfl⟩ := hι'.isInducing.isOpen_iff.1 hO
    obtain ⟨s, hs⟩ := hcS hy
    refine key _ (hN.preimage hι.continuous) (fun t ht => by_contra fun htB => ?_) s
      (show ι s ∈ N from hs ▸ hyO) (hs ▸ hy)
    obtain ⟨x, hx⟩ := (hS.symm.subset ⟨mem_range_self t, fun h => htB (interior_subset h)⟩).1
    exact hemp ⟨x, show ι' x ∈ N from hx ▸ ht, fun h => htB (hx ▸ h)⟩

end Checks.SuturedDiagrams

end
