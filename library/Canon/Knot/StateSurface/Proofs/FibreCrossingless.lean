/-
The state surface of a connected diagram without crossings is a fibre.
-/
import Canon.Knot.StateSurface.Proofs.CrossinglessComplement
import Canon.Knot.StateSurface.Proofs.FibreFromSides
import Canon.Lemmas.SkeinStructure.StateSurface.ExteriorManifold

/-!
# The crossingless fibre

The all-`A` state surface of a connected diagram without crossings is a flat disc in an open
embedding of `ℂ × ℝ` in the sphere. In an exterior adapted to it the two halves of the embedding
are its two sides and all groups in question are trivial, so it is a fibre.

## Main results

* `SkeinStructure.Fibre.exists_fibration_of_crossingless`
-/

noncomputable section

open scoped Manifold unitInterval
open Set Metric Topology Function

namespace SkeinStructure.Fibre

variable {n : ℕ} {P : Diagram.PD} {o : P.Orientation} {D : Diagram.PlaneDiagram n}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))}
  {E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- The link is the rim of the flat disc. -/
private theorem carrier_eq_rim (h : P.Presents o D) (hc : P.IsConnected)
    (hn : P.numCrossings = 0) (hF : D.IsAllAStateSurface L F)
    {e : ℂ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (he : IsOpenEmbedding e)
    (heF : e '' (closedBall (0 : ℂ) 1 ×ˢ {0}) = Knot.stereoInv '' F) :
    L.toSphere.carrier = e '' ({z : ℂ | ‖z‖ = 1} ×ˢ {0}) := by
  obtain ⟨Δ, hΔ, hFΔ, hL⟩ := StateSurface.exists_embedding_ball_of_crossingless h hc hn hF
  let g₁ : closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun z => e (z, 0)
  let g₂ : closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := Knot.stereoInv ∘ Δ
  have h₁ : IsEmbedding g₁ :=
    he.isEmbedding.comp ((isEmbedding_prodMkLeft (0 : ℝ)).comp IsEmbedding.subtypeVal)
  have h₂ : IsEmbedding g₂ := Knot.isOpenEmbedding_stereoInv.isEmbedding.comp hΔ
  have hr₁ : range g₁ = Knot.stereoInv '' F := by
    rw [← heF, prod_singleton, image_image]
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z, z.2, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, rfl⟩
  have hr₂ : range g₂ = range g₁ := by rw [hr₁, hFΔ, range_comp]
  let φ : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 :=
    (h₂.toHomeomorph.trans (Homeomorph.setCongr hr₂)).trans h₁.toHomeomorph.symm
  have hφ : g₁ ∘ φ = g₂ := funext fun z =>
    congrArg Subtype.val (h₁.toHomeomorph.apply_symm_apply _)
  rw [Knot.Link.carrier_toSphere, hL, ← image_comp]
  show g₂ '' _ = _
  rw [← hφ, image_comp, ← TopManifold.boundary_complexClosedBall, TopManifold.image_boundary φ,
    TopManifold.boundary_complexClosedBall]
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨(z, 0), ⟨hz, rfl⟩, rfl⟩
  · rintro ⟨⟨z, t⟩, ⟨hz, rfl : t = 0⟩, rfl⟩
    exact ⟨⟨z, mem_closedBall_zero_iff.2 (le_of_eq hz)⟩, hz, rfl⟩

/-- **The crossingless fibre.**  In an exterior adapted to it, the all-`A` state surface of a
connected diagram without crossings is a fibre of a bundle over the circle, given that it has
side charts there. -/
theorem exists_fibration_of_crossingless (h : P.Presents o D) (hc : P.IsConnected)
    (hn : P.numCrossings = 0) (hF : D.IsAllAStateSurface L F)
    (hE : L.toSphere.IsExteriorAdaptedTo (Knot.stereoInv '' F) E)
    (hflat : ∀ x ∈ (Subtype.val ⁻¹' (Knot.stereoInv '' F) : Set E),
      ∃ e, Manifold3.IsSideChart (Subtype.val ⁻¹' (Knot.stereoInv '' F) : Set E) e ∧
        x ∈ e.source) :
    ∃ p : C(E, Circle), (∀ z, ∃ e : Bundle.Trivialization (p ⁻¹' {z}) p, z ∈ e.baseSet) ∧
      p ⁻¹' {1} = Subtype.val ⁻¹' (Knot.stereoInv '' F) := by
  obtain ⟨e, he, heF⟩ := StateSurface.exists_chart_of_crossingless h hc hn hF
  have hrim := carrier_eq_rim h hc hn hF he heF
  have hsc := StateSurface.simplyConnectedSpace_compl_of_crossingless h hc hn hF
  have hsd := StateSurface.simplyConnectedSpace_diff_of_crossingless h hc hn hF
  set Fs := Knot.stereoInv '' F with hFs
  set K := L.toSphere.carrier with hK
  have hcl : IsClosed Fs := by
    rw [← heF]
    exact (((isCompact_closedBall _ _).prod isCompact_singleton).image he.continuous).isClosed
  have hM := isTopologicalManifold_exterior hE
  -- the two halves of the embedding
  set Up := e '' {p | 0 < p.2} with hUp
  set Um := e '' {p | p.2 < 0} with hUm
  have hp : IsOpen Up := he.isOpenMap _ (isOpen_lt continuous_const continuous_snd)
  have hm : IsOpen Um := he.isOpenMap _ (isOpen_lt continuous_snd continuous_const)
  have hdis : Disjoint Up Um := disjoint_image_of_injective he.injective
    (disjoint_left.2 fun p (hp : 0 < p.2) (hm : p.2 < 0) => lt_asymm hp hm)
  have hlevel : ∀ z t, e (z, t) ∈ Fs ↔ ‖z‖ ≤ 1 ∧ t = 0 := fun z t => by
    rw [← heF, he.injective.mem_set_image]
    simp
  have hdisc : ∀ x ∈ Fs \ K, ∃ z : ℂ, ‖z‖ < 1 ∧ e (z, 0) = x := by
    rintro x ⟨hx, hxK⟩
    obtain ⟨⟨z, t⟩, ⟨hz, rfl : t = 0⟩, hzx⟩ := heF.symm.subset hx
    refine ⟨z, lt_of_le_of_ne (mem_closedBall_zero_iff.1 hz) fun h1 => hxK ?_, hzx⟩
    rw [hrim, ← hzx]
    exact mem_image_of_mem e ⟨h1, rfl⟩
  have hN : ∀ x ∈ Fs \ K, ∃ N ∈ 𝓝 x, N \ Fs ⊆ Up ∪ Um := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := hdisc x hx
    refine ⟨e '' {p | ‖p.1‖ < 1}, (he.isOpenMap _
      (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const)).mem_nhds
      (mem_image_of_mem e hz), ?_⟩
    rintro _ ⟨⟨⟨w, t⟩, hw, rfl⟩, hnot⟩
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · exact Or.inr (mem_image_of_mem e ht)
    · exact absurd ((hlevel w 0).2 ⟨le_of_lt hw, rfl⟩) hnot
    · exact Or.inl (mem_image_of_mem e ht)
  have hboth : ∀ x ∈ Fs \ K, x ∈ closure Up ∧ x ∈ closure Um := by
    intro x hx
    obtain ⟨z, -, rfl⟩ := hdisc x hx
    have key : ∀ s : Set ℝ, (0 : ℝ) ∈ closure s → e (z, 0) ∈ closure (e '' {p | p.2 ∈ s}) :=
      fun s hs => map_mem_closure (f := fun t => e (z, t)) (he.continuous.comp (by fun_prop)) hs
        fun t ht => mem_image_of_mem e ht
    exact ⟨key (Ioi 0) (by simp), key (Iio 0) (by simp)⟩
  -- a point of the surface on a torus
  have hbd : ((Subtype.val ⁻¹' Fs : Set E) ∩ TopManifold.boundary 3 E).Nonempty := by
    obtain ⟨rfl, -⟩ := StateSurface.eq_one_of_isConnected_of_numCrossings_eq_zero h hc hn
    obtain ⟨ν, hν, -, hdisj, hray, hEq⟩ := id hE
    obtain ⟨τ, hτ⟩ := hray 0
    refine ⟨⟨ν 0 (1, (τ 1 : ℂ)),
      (Tubes.mem_exterior_iff hν hdisj hEq 0 _).2 (Circle.norm_coe _).ge⟩, ?_, ?_⟩
    · exact (hτ 1 _ (Circle.norm_coe _).le).2 (by rw [Circle.norm_coe]; simp)
    · rw [Tubes.boundary_exterior hν hdisj hEq]
      exact ⟨0, (1, (τ 1 : ℂ)), Circle.norm_coe _, rfl⟩
  refine exists_fibration_of_sides hE hM hcl hflat hbd
    (isPathConnected_iff_pathConnectedSpace.2 inferInstance)
    (fun y a b _ => Subsingleton.elim a b) hp hm hdis hN hboth
    (isPathConnected_iff_pathConnectedSpace.2 inferInstance) fun U hU => ?_
  obtain ⟨η, hη, hηU⟩ : ∃ η : ℝ, η ≠ 0 ∧ ∀ t : ℝ, 0 < t → e (0, η * t) ∈ U := by
    rcases hU with rfl | rfl
    · exact ⟨1, one_ne_zero, fun t ht => mem_image_of_mem e (by simpa using ht)⟩
    · exact ⟨-1, by norm_num, fun t ht => mem_image_of_mem e (by simpa using ht)⟩
  let β : C(I, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ⟨fun t => e (0, η * t), he.continuous.comp (by fun_prop)⟩
  have hβ : ∀ t : I, t ≠ 0 → β t ∈ U \ Fs := fun t ht => by
    have h0 : 0 < (t : ℝ) := unitInterval.coe_pos.2 (unitInterval.pos_iff_ne_zero.2 ht)
    exact ⟨hηU t h0, fun hm => mul_ne_zero hη h0.ne' ((hlevel _ _).1 hm).2⟩
  refine ⟨β, ⟨(hlevel _ _).2 ⟨by simp, by simp⟩, fun hmem => ?_⟩, hβ, fun hx ℓ =>
    ⟨Path.refl _, SimplyConnectedSpace.paths_homotopic _ _, ⟨fun z => β z.1, by fun_prop⟩,
      fun s => ?_, fun t s ht => hβ t ht, fun t => ⟨rfl, rfl⟩, fun s => rfl⟩⟩
  · obtain ⟨⟨w, t⟩, ⟨hw, -⟩, hwe⟩ := hrim.subset hmem
    have : w = 0 := congrArg Prod.fst (he.injective hwe)
    simp [this] at hw
  · refine ⟨(hlevel _ _).2 ⟨by simp, by simp⟩, fun hmem => ?_⟩
    obtain ⟨⟨w, t⟩, ⟨hw, -⟩, hwe⟩ := hrim.subset hmem
    have : w = 0 := congrArg Prod.fst (he.injective hwe)
    simp [this] at hw

end SkeinStructure.Fibre
