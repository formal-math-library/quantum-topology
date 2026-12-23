/-
The second diagram of an isotopy read on the surface of the first.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Transport.Diagram
import Canon.Lemmas.FloerAnalysis.MOV.Transport

/-!
# Isotopic diagrams on one surface

If a diagram is isotopic to another through an identification of the surfaces, the inverse of the
identification carries its circles to diagram families on the surface of the first diagram that
are isotopic to its circles off the marked points, and that are admissible when the second
diagram is.

## Main results

* `FloerAnalysis.Isotopy.exists_pulledBack`.
-/

open Set Function Manifold3 HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Isotopy

variable {D D' : PointedDiagram} {z : Set D.Surface} {z' : Set D'.Surface}

/-- A family of circles on the surface of `D` that can be the lower or the upper circles of a
diagram with the marked points of `D`. -/
structure IsDiagramFamily (D : PointedDiagram) (c : Fin D.d → Circle → D.Surface) : Prop where
  isSmoothEmbedding : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i)
  disjoint : Pairwise fun i j => Disjoint (range (c i)) (range (c j))
  w_notMem : ∀ k, D.w k ∉ circleSet c
  component : ∀ p ∉ circleSet c, ∃! k, D.w k ∈ connectedComponentIn (circleSet c)ᶜ p

/-- The diagram on the surface of `D` of two crossing families. -/
abbrev withCircles {a c : Fin D.d → Circle → D.Surface} (ha : IsDiagramFamily D a)
    (hc : IsDiagramFamily D c) (hx : CurveFamily.Crosses a c) : PointedDiagram :=
  { D with
    lower := a
    upper := c
    lower_isSmoothEmbedding := ha.isSmoothEmbedding
    upper_isSmoothEmbedding := hc.isSmoothEmbedding
    lower_disjoint := ha.disjoint
    upper_disjoint := hc.disjoint
    transverse := hx
    w_notMem := fun k h => h.elim (ha.w_notMem k) (hc.w_notMem k)
    lower_component := ha.component
    upper_component := hc.component }

/-- An isotopy between families numbered by `Fin n` and `Fin m` matches their indices. -/
theorem exists_equiv_of_isotopy {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {A : Set S}
    {n m : ℕ} {γ : Fin n → Circle → S} {γ' : Fin m → Circle → S}
    (h : IsSmoothCircleIsotopy A γ γ')
    (hγ' : Pairwise fun i j => Disjoint (range (γ' i)) (range (γ' j))) :
    Nonempty (Fin n ≃ Fin m) := by
  obtain ⟨F, -, -, h1, ht⟩ := h
  obtain ⟨τ, -⟩ := Transport.exists_equiv_of_range_eq
    (Transport.injective_range_of_disjoint (γ := fun i u => F i (1, u))
      (ht 1 (right_mem_Icc.2 zero_le_one)).2)
    (Transport.injective_range_of_disjoint hγ') h1
  exact ⟨τ.symm⟩

/-- A family of `D'` read on the surface of `D` through the inverse of a biholomorphism, with an
isotopy to it read there. -/
theorem exists_pulledBack_family (e : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ D'.Surface)
    (hw : e '' range D.w = range D'.w) (hz : e '' z = z') {γ : Fin D.d → Circle → D.Surface}
    {γ' : Fin D'.d → Circle → D'.Surface}
    (hemb : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (γ' i))
    (hdis : Pairwise fun i j => Disjoint (range (γ' i)) (range (γ' j)))
    (hnot : ∀ k, D'.w k ∉ circleSet γ')
    (hcomp : ∀ p ∉ circleSet γ', ∃! k, D'.w k ∈ connectedComponentIn (circleSet γ')ᶜ p)
    (hiso : IsSmoothCircleIsotopy (range D'.w ∪ z') (fun i => e ∘ γ i) γ') :
    ∃ τ : Fin D.d ≃ Fin D'.d, IsDiagramFamily D (fun i => e.symm ∘ γ' (τ i)) ∧
      range (fun i => range (e ∘ (e.symm ∘ γ' (τ i)))) = range (range ∘ γ') ∧
      IsSmoothCircleIsotopy (range D.w ∪ z) γ fun i => e.symm ∘ γ' (τ i) := by
  obtain ⟨τ⟩ := exists_equiv_of_isotopy hiso hdis
  have : IsManifold 𝓘(ℝ, ℂ) ∞ D.Surface := SmoothEmbedding.isManifold_real D.Surface
  have : IsManifold 𝓘(ℝ, ℂ) ∞ D'.Surface := SmoothEmbedding.isManifold_real D'.Surface
  set φ := Transport.realMap e.symm with hφ
  have hφe : ∀ x, φ x = e.symm x := fun _ => rfl
  have he : ∀ x, e (e.symm x) = x := e.apply_symm_apply
  have hu : circleSet γ' = e '' circleSet (fun i => e.symm ∘ γ' (τ i)) := by
    simp only [circleSet, image_iUnion, ← range_comp, comp_def, he]
    exact (τ.surjective.iUnion_comp fun j => range (γ' j)).symm
  have hwk : ∀ k, ∃ l, e (D.w k) = D'.w l := fun k => by
    obtain ⟨l, hl⟩ := hw ▸ mem_image_of_mem e (mem_range_self k)
    exact ⟨l, hl.symm⟩
  refine ⟨τ, ⟨fun i => (hemb (τ i)).diffeomorph_comp φ, fun i j hij => ?_, fun k hk => ?_,
    fun p hp => ?_⟩, ?_, ?_⟩
  · simp only [range_comp]
    exact disjoint_image_of_injective e.symm.injective (hdis (τ.injective.ne hij))
  · obtain ⟨l, hl⟩ := hwk k
    exact hnot l (hl ▸ hu ▸ mem_image_of_mem e hk)
  · have hp' : e p ∉ circleSet γ' := fun h => hp (by
      obtain ⟨x, hx, hxp⟩ := hu.subset h
      exact e.injective hxp ▸ hx)
    have himg : connectedComponentIn (circleSet γ')ᶜ (e p) =
        e '' connectedComponentIn (circleSet fun i => e.symm ∘ γ' (τ i))ᶜ p := by
      have := e.toHomeomorph.image_connectedComponentIn
        (show p ∈ (circleSet fun i => e.symm ∘ γ' (τ i))ᶜ from hp)
      rw [image_compl_eq (f := e.toHomeomorph) e.bijective] at this
      rw [hu]
      exact this.symm
    obtain ⟨l, hl, huniq⟩ := hcomp _ hp'
    obtain ⟨k, hk⟩ : ∃ k, e (D.w k) = D'.w l := by
      obtain ⟨x, ⟨k, rfl⟩, hx⟩ := hw.symm ▸ mem_range_self (f := D'.w) l
      exact ⟨k, hx⟩
    refine ⟨k, e.injective.mem_set_image.1 (himg ▸ hk ▸ hl), fun k' hk' => ?_⟩
    obtain ⟨l', hl'⟩ := hwk k'
    have : l' = l := huniq l' (by
      show D'.w l' ∈ _
      rw [himg, ← hl']
      exact mem_image_of_mem e hk')
    exact D.w_injective (e.injective (hl'.trans (this ▸ hk.symm)))
  · rw [show (fun i => range (e ∘ (e.symm ∘ γ' (τ i)))) = (range ∘ γ') ∘ τ from
      funext fun i => congrArg range (funext fun u => he _)]
    exact τ.surjective.range_comp _
  · have hA : φ '' (range D'.w ∪ z') = range D.w ∪ z := by
      rw [← hw, ← hz, ← image_union, image_image]
      simp [hφe]
    have hiso' : IsSmoothCircleIsotopy (range D'.w ∪ z') (fun i => e ∘ γ i) fun i => γ' (τ i) := by
      obtain ⟨F, hF, h0, h1, ht⟩ := hiso
      exact ⟨F, hF, h0, h1.trans (τ.surjective.range_comp fun j => range (γ' j)).symm, ht⟩
    obtain ⟨F, hF, h0, h1, ht⟩ := MOV.isSmoothCircleIsotopy_map hiso' φ
    refine ⟨F, hF, h0.trans ?_, h1.trans ?_, hA ▸ ht⟩
    · exact congrArg range (funext fun i => congrArg range (funext fun u => by simp [hφe]))
    · exact congrArg range (funext fun i => congrArg range (funext fun u => hφe _))

/-- **Isotopic diagrams on one surface.** -/
theorem exists_pulledBack (h : D.IsIsotopic z D' z') :
    ∃ (e : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ D'.Surface) (a₁ c₁ : Fin D.d → Circle → D.Surface)
      (ha : IsDiagramFamily D a₁) (hc : IsDiagramFamily D c₁)
      (hx : CurveFamily.Crosses a₁ c₁),
      e '' range D.w = range D'.w ∧ e '' z = z' ∧
      range (fun i => range (e ∘ a₁ i)) = range (range ∘ D'.lower) ∧
      range (fun i => range (e ∘ c₁ i)) = range (range ∘ D'.upper) ∧
      IsSmoothCircleIsotopy (range D.w ∪ z) D.lower a₁ ∧
      IsSmoothCircleIsotopy (range D.w ∪ z) D.upper c₁ ∧
      (D'.IsAdmissible → (withCircles ha hc hx).IsAdmissible) := by
  obtain ⟨e, hw, hz, hl, hu⟩ := h
  obtain ⟨τ, ha, hra, hia⟩ := exists_pulledBack_family e hw hz D'.lower_isSmoothEmbedding
    D'.lower_disjoint (fun k hk => D'.w_notMem k (Or.inl hk)) D'.lower_component hl
  obtain ⟨ρ, hc, hrc, hic⟩ := exists_pulledBack_family e hw hz D'.upper_isSmoothEmbedding
    D'.upper_disjoint (fun k hk => D'.w_notMem k (Or.inr hk)) D'.upper_component hu
  have : IsManifold 𝓘(ℝ, ℂ) ∞ D.Surface := SmoothEmbedding.isManifold_real D.Surface
  have : IsManifold 𝓘(ℝ, ℂ) ∞ D'.Surface := SmoothEmbedding.isManifold_real D'.Surface
  have hx : CurveFamily.Crosses (fun i => e.symm ∘ D'.lower (τ i))
      (fun i => e.symm ∘ D'.upper (ρ i)) :=
    MOV.crosses_comp (Transport.realMap e.symm)
      (fun i => (D'.lower_isSmoothEmbedding (τ i)).contMDiff)
      (fun i => (D'.upper_isSmoothEmbedding (ρ i)).contMDiff)
      fun i j => D'.transverse (τ i) (ρ j)
  refine ⟨e, _, _, ha, hc, hx, hw, hz, hra, hrc, hia, hic, fun hD' => ?_⟩
  refine Transport.isAdmissible_map (D' := withCircles ha hc hx) (σ := e.symm) ?_ ?_ ?_ hD'
  · exact (τ.surjective.range_comp fun j => range (e.symm ∘ D'.lower j)).symm
  · exact (ρ.surjective.range_comp fun j => range (e.symm ∘ D'.upper j)).symm
  · rw [← hw, image_image]
    simp

end FloerAnalysis.Isotopy
