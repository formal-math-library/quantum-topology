/-
An arc that returns to a family of essential circles cuts off a half disc.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surface.NullhomotopicCurve
import Canon.Other.Proofs.Lemmas.Topology.CirclePreconnectedCompl
import Canon.Other.Proofs.Lemmas.Topology.DiscKernel

/-!
# Returning arcs

In a surface without boundary let circles be given none of which lies in a closed disc. An arc with
its interior off them that, closed up by an arc of one of them, is null-homotopic bounds with that
arc a disc, and the circles miss its interior.

## Main results

* `Surface.exists_disc_of_returning_arc`
-/

open Set Metric Function Topology Canon
open scoped unitInterval

namespace Surface

variable {X : Type*} [TopologicalSpace X] [T2Space X]

omit [T2Space X] in
/-- A path back and forth along two arcs that meet only in their ends spans, if it is
null-homotopic, a singular disc that is injective on its rim. -/
theorem exists_singularDisc_of_arcs {a b : X} (δ : Path a b) (β : Path b a) (hδ : Injective δ)
    (hβ : Injective β) (hmeet : ∀ s t, δ s = β t → δ s = a ∨ δ s = b)
    (hnull : (δ.trans β).Homotopic (Path.refl a)) :
    ∃ F : ℂ → X, ContinuousOn F (closedBall 0 1) ∧ InjOn F (sphere 0 1) ∧
      F '' sphere 0 1 = range δ ∪ range β := by
  classical
  obtain ⟨D, hD⟩ := exists_disc_of_homotopic_refl hnull
  let r := (Complex.orthonormalBasisOneI.repr : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
  have hmem : ∀ z ∈ closedBall (0 : ℂ) 1, r z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    fun z hz => by simpa using hz
  let F : ℂ → X := fun z => if hz : z ∈ closedBall (0 : ℂ) 1 then D ⟨r z, hmem z hz⟩ else a
  have hrim : ∀ z ∈ sphere (0 : ℂ) 1, ∃ θ : I, r z = rimLoop θ ∧ F z = δ.trans β θ := by
    intro z hz
    obtain ⟨θ, hθ⟩ := exists_rimLoop_eq ⟨r z, by simpa using hz⟩
    refine ⟨θ, (congrArg Subtype.val hθ).symm, ?_⟩
    rw [← hD θ]
    simp only [F, dif_pos (sphere_subset_closedBall hz)]
    exact congrArg D (Subtype.ext (congrArg Subtype.val hθ).symm)
  have hinj : ∀ θ θ' : I, (θ : ℝ) < 1 → (θ' : ℝ) < 1 → δ.trans β θ = δ.trans β θ' →
      θ = θ' := by
    intro θ θ' hθ hθ' h
    -- a point of the first arc is none of the second, as its parameter is below `1`
    have key : ∀ (s t : I), (t : ℝ) < 1 → δ s = β t → (t : ℝ) = 0 ∧ (s : ℝ) = 1 := by
      intro s t ht e
      rcases hmeet s t e with h' | h'
      · have := congrArg Subtype.val (hβ ((e.symm.trans h').trans β.target.symm))
        exact absurd this ht.ne
      · have h0 := congrArg Subtype.val (hβ ((e.symm.trans h').trans β.source.symm))
        have h1 := congrArg Subtype.val (hδ (h'.trans δ.target.symm))
        exact ⟨h0, h1⟩
    rw [Path.trans_apply, Path.trans_apply] at h
    apply Subtype.ext
    split_ifs at h with h1 h2 h2
    · have := congrArg Subtype.val (hδ h); simp at this; linarith
    · obtain ⟨ht, hs⟩ := key _ _ (by simp; linarith) h
      simp at ht hs; linarith
    · obtain ⟨ht, hs⟩ := key _ _ (by simp; linarith) h.symm
      simp at ht hs; linarith
    · have := congrArg Subtype.val (hβ h); simp at this; linarith
  have hloop : ∀ θ θ' : I, δ.trans β θ = δ.trans β θ' → (rimLoop θ : EuclideanSpace ℝ (Fin 2)) =
      rimLoop θ' := by
    have hnorm : ∀ θ : I, ∃ φ : I, (φ : ℝ) < 1 ∧ δ.trans β φ = δ.trans β θ ∧
        (rimLoop φ : EuclideanSpace ℝ (Fin 2)) = rimLoop θ := fun θ => by
      rcases θ.2.2.lt_or_eq with h | h
      · exact ⟨θ, h, rfl, rfl⟩
      · obtain rfl : θ = 1 := Subtype.ext h
        exact ⟨0, by simp, by simp, by simp⟩
    intro θ θ' h
    obtain ⟨φ, hφ, hc, hr⟩ := hnorm θ
    obtain ⟨φ', hφ', hc', hr'⟩ := hnorm θ'
    rw [← hr, ← hr', hinj φ φ' hφ hφ' (hc.trans (h.trans hc'.symm))]
  refine ⟨F, continuousOn_iff_continuous_domRestrict.2 ?_, fun z hz w hw hzw => ?_, ?_⟩
  · exact (D.continuous.comp ((r.continuous.comp continuous_subtype_val).subtype_mk
      fun z => hmem z.1 z.2)).congr fun z => by simp only [domRestrict_apply, F, dif_pos z.2]; rfl
  · obtain ⟨θ, hθ, hθz⟩ := hrim z hz
    obtain ⟨θ', hθ', hθw⟩ := hrim w hw
    exact r.injective (hθ.trans ((hloop θ θ' (hθz.symm.trans (hzw.trans hθw))).trans hθ'.symm))
  · rw [← Path.trans_range]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨θ, -, hθ⟩ := hrim z hz
      exact ⟨θ, hθ.symm⟩
    · rintro _ ⟨t, rfl⟩
      refine ⟨r.symm (rimLoop t), by simp, ?_⟩
      rw [← hD t]
      simp only [F, dif_pos (by simp : r.symm (rimLoop t) ∈ closedBall (0 : ℂ) 1)]
      exact congrArg D (Subtype.ext (r.apply_symm_apply _))

/-- **A returning arc cuts off a half disc.** -/
theorem exists_disc_of_returning_arc (hX : HasPlaneCharts X) {R : Set X}
    (hcircle : ∀ x ∈ R, ∃ f : Circle → X, IsEmbedding f ∧ range f = connectedComponentIn R x)
    (hdisc : ∀ G : ℂ → X, IsDiscMap G → ∀ x ∈ R, ¬ connectedComponentIn R x ⊆ G '' closedBall 0 1)
    {a b : X} (δ : Path a b) (β : Path b a) (hδ : Injective δ) (hβ : Injective β)
    (hδR : ∀ t, δ t ∈ R → δ t = a ∨ δ t = b) (hβR : range β ⊆ R)
    (hnull : (δ.trans β).Homotopic (Path.refl a)) :
    ∃ G : ℂ → X, IsDiscMap G ∧ G '' sphere 0 1 = range δ ∪ range β ∧
      Disjoint (G '' ball 0 1) R := by
  obtain ⟨F, hF, hFi, hFs⟩ := exists_singularDisc_of_arcs δ β hδ hβ
    (fun s t e => hδR s (e ▸ hβR ⟨t, rfl⟩)) hnull
  obtain ⟨G, hG, hGs⟩ := exists_isDiscMap_of_injOn_sphere hX hF hFi
  rw [hFs] at hGs
  refine ⟨G, hG, hGs, disjoint_left.2 fun x hxb hxR => ?_⟩
  set C := connectedComponentIn R x with hC
  have hopen : IsOpen (G '' ball 0 1) := hG.isOpen_image_ball hX
  have hrim : ∀ y ∈ G '' closedBall 0 1, y ∈ R → y ∈ G '' ball 0 1 ∨ y ∈ range β := by
    rintro _ ⟨z, hz, rfl⟩ hy
    rcases (mem_closedBall.1 hz).lt_or_eq with h | h
    · exact Or.inl (mem_image_of_mem G (mem_ball.2 h))
    · rcases hGs.le (mem_image_of_mem G (mem_sphere.2 h)) with ⟨t, e⟩ | h'
      · rcases hδR t (e ▸ hy) with h' | h' <;> rw [e] at h' <;> rw [h']
        exacts [Or.inr ⟨1, β.target⟩, Or.inr ⟨0, β.source⟩]
      · exact Or.inr h'
  have hxβ : x ∉ range β := fun h => by
    obtain ⟨z, hz, rfl⟩ := hxb
    obtain ⟨w, hw, e⟩ := hGs.ge (Or.inr h)
    rw [← hG.injOn (sphere_subset_closedBall hw) (ball_subset_closedBall hz) e] at hz
    exact (mem_ball.1 hz).ne (mem_sphere.1 hw)
  obtain ⟨f, hf, hfr⟩ := hcircle x hxR
  have hfR : range f ⊆ R := hfr.le.trans (connectedComponentIn_subset R x)
  -- the rest of the circle is one piece, inside the disc
  have hpre : IsPreconnected (C \ range β) := by
    have hb : IsPreconnected (range β) := isPreconnected_range β.continuous
    by_cases hmeet : (range β ∩ C).Nonempty
    · obtain ⟨y, hyβ, hyC⟩ := hmeet
      have hsub : range β ⊆ range f := by
        rw [hfr, connectedComponentIn_eq hyC]
        exact hb.subset_connectedComponentIn hyβ hβR
      rw [show C \ range β = f '' (f ⁻¹' range β)ᶜ by
        rw [image_compl_preimage, hfr]]
      refine IsPreconnected.image (Circle.isPreconnected_compl
        ((isCompact_range β.continuous).isClosed.preimage hf.continuous) ?_) f
        hf.continuous.continuousOn
      exact (hf.toIsInducing.isPreconnected_image).1 (by rwa [image_preimage_eq_of_subset hsub])
    · rw [sdiff_eq_left.2 (disjoint_iff_inter_eq_empty.2
        (not_nonempty_iff_eq_empty.1 (inter_comm C (range β) ▸ hmeet)))]
      exact isPreconnected_connectedComponentIn
  have hin : C \ range β ⊆ G '' ball 0 1 :=
    hpre.subset_left_of_subset_union hopen hG.isCompact_image.isClosed.isOpen_compl
      (disjoint_compl_right.mono_left (image_mono ball_subset_closedBall))
      (fun y hy => or_iff_not_imp_right.2 fun h =>
        (hrim y (not_not.1 h) (connectedComponentIn_subset R x hy.1)).resolve_right hy.2)
      ⟨x, ⟨mem_connectedComponentIn hxR, hxβ⟩, hxb⟩
  refine hdisc G hG x hxR fun y hy => ?_
  by_cases h : y ∈ range β
  · exact image_mono sphere_subset_closedBall (hGs.ge (Or.inr h))
  · exact image_mono ball_subset_closedBall (hin ⟨hy, h⟩)

end Surface
