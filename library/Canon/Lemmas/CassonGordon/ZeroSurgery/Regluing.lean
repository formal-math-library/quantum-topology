import Canon.Knot.ZeroSurgeryOfLift
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# Extending a diffeomorphism over the new solid torus

Let `ψ`, `ψ'` identify one open subset `S` of `M` with the complements of circles in `N`, `N'`, in
the coordinates of a surgery along tubes `ν`, `ν'`.  A diffeomorphism of `M` that keeps `S` and
carries `ν` to `ν'` near the core extends over the new solid tori.

## Main results

* `Knot.IsZeroSurgeryOfLift.surgeryMap`: the map between the surgeries.
* `Knot.IsZeroSurgeryOfLift.exists_diffeomorph_surgery`: it is a diffeomorphism that preserves
  orientation.
-/

open scoped Manifold ContDiff Topology
open Metric Set Topology

noncomputable section

namespace Knot.IsZeroSurgeryOfLift

variable {M N N' : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [TopologicalSpace N'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N'] {S : Set M}
  {ψ : PartialDiffeomorph (𝓡 3) (𝓡 3) M N ∞} {ψ' : PartialDiffeomorph (𝓡 3) (𝓡 3) M N' ∞}
  {νN : PartialDiffeomorph ((𝓘(ℝ, ℂ)).prod (𝓡 1)) (𝓡 3) (ℂ × Circle) N ∞}
  {νN' : PartialDiffeomorph ((𝓘(ℝ, ℂ)).prod (𝓡 1)) (𝓡 3) (ℂ × Circle) N' ∞}
  {ν ν' : Circle × ℂ → M} {Ξ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M} {ρ : ℝ}

variable (ψ ψ' νN νN' Ξ) in
open scoped Classical in
/-- The map between two surgeries given by a diffeomorphism off the new cores. -/
def surgeryMap (x : N) : N' :=
  if x ∈ ψ.target then ψ' (Ξ (ψ.symm x)) else νN' (νN.symm x)

/-- The data of a regluing: both surgeries in coordinates, and the diffeomorphism near the old
core. -/
structure IsRegluing (S : Set M) (ψ : PartialDiffeomorph (𝓡 3) (𝓡 3) M N ∞)
    (ψ' : PartialDiffeomorph (𝓡 3) (𝓡 3) M N' ∞)
    (νN : PartialDiffeomorph ((𝓘(ℝ, ℂ)).prod (𝓡 1)) (𝓡 3) (ℂ × Circle) N ∞)
    (νN' : PartialDiffeomorph ((𝓘(ℝ, ℂ)).prod (𝓡 1)) (𝓡 3) (ℂ × Circle) N' ∞)
    (ν ν' : Circle × ℂ → M) (Ξ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M) (ρ : ℝ) : Prop where
  /-- The identified part of `M`. -/
  source_eq : ψ.source = S ∧ ψ'.source = S
  /-- The new tubes. -/
  tube_source : νN.source = ball (0 : ℂ) 1 ×ˢ univ ∧ νN'.source = ball (0 : ℂ) 1 ×ˢ univ
  /-- The new cores are all that is missed. -/
  target_eq : ψ.target = (νN '' ({0} ×ˢ univ))ᶜ ∧ ψ'.target = (νN' '' ({0} ×ˢ univ))ᶜ
  /-- The coordinates agree. -/
  coord : ∀ (u v : Circle) (s : ℝ), s ∈ Ioo (0 : ℝ) 1 →
    ν (u, s • (v : ℂ)) ∈ S ∧ ψ (ν (u, s • (v : ℂ))) = νN (s • (u : ℂ), v) ∧
      ν' (u, s • (v : ℂ)) ∈ S ∧ ψ' (ν' (u, s • (v : ℂ))) = νN' (s • (u : ℂ), v)
  /-- The diffeomorphism keeps the part. -/
  mem_iff : ∀ x, Ξ x ∈ S ↔ x ∈ S
  /-- The radius of agreement. -/
  radius : ρ ∈ Ioo (0 : ℝ) 1
  /-- Near the core the diffeomorphism is the change of tubes. -/
  near : ∀ u (z : ℂ), ‖z‖ ≤ ρ → Ξ (ν (u, z)) = ν' (u, z)

namespace IsRegluing

variable (h : IsRegluing S ψ ψ' νN νN' ν ν' Ξ ρ)
include h

/-- The data are symmetric. -/
theorem symm : IsRegluing S ψ' ψ νN' νN ν' ν Ξ.symm ρ where
  source_eq := h.source_eq.symm
  tube_source := h.tube_source.symm
  target_eq := h.target_eq.symm
  coord u v s hs :=
    let ⟨a, b, c, d⟩ := h.coord u v s hs
    ⟨c, d, a, b⟩
  mem_iff x := by
    conv_rhs => rw [← Ξ.apply_symm_apply x]
    exact (h.mem_iff (Ξ.symm x)).symm
  radius := h.radius
  near u z hz := by rw [← h.near u z hz, Ξ.symm_apply_apply]

/-- The value on the new tube. -/
theorem surgeryMap_tube {q : ℂ × Circle} (hq : ‖q.1‖ < ρ) :
    surgeryMap ψ ψ' νN νN' Ξ (νN q) = νN' q := by
  obtain ⟨z, v⟩ := q
  have hmem : (z, v) ∈ νN.source :=
    h.tube_source.1.symm.subset ⟨mem_ball_zero_iff.2 (hq.trans h.radius.2), mem_univ _⟩
  rw [surgeryMap]
  split_ifs with ht
  · have hz : z ≠ 0 := fun hz => (h.target_eq.1.subset ht) ⟨(z, v), ⟨hz, mem_univ _⟩, rfl⟩
    have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
    let u : Circle := ⟨z / (‖z‖ : ℂ), by simp [Submonoid.unitSphere, hn.ne']⟩
    have hu : ‖z‖ • (u : ℂ) = z := by
      rw [Complex.real_smul]
      exact mul_div_cancel₀ z (Complex.ofReal_ne_zero.2 hn.ne')
    obtain ⟨hS, e, hS', e'⟩ := h.coord u v ‖z‖ ⟨hn, hq.trans h.radius.2⟩
    rw [hu] at e e'
    have hsymm : ψ.symm (νN (z, v)) = ν (u, ‖z‖ • (v : ℂ)) := by
      rw [← e]
      exact ψ.left_inv (h.source_eq.1.symm ▸ hS)
    rw [hsymm, h.near _ _ (by rw [norm_smul, norm_norm, Circle.norm_coe, mul_one]; exact hq.le),
      e']
  · exact congrArg νN' (νN.left_inv hmem)

/-- A point that is missed lies on the new core. -/
theorem exists_core {x : N} (hx : x ∉ ψ.target) : ∃ v, νN (0, v) = x := by
  rw [h.target_eq.1, mem_compl_iff, not_not] at hx
  obtain ⟨⟨a, v⟩, ⟨rfl : a = 0, -⟩, hv⟩ := hx
  exact ⟨v, hv⟩

/-- The swapped map is inverse. -/
theorem leftInverse :
    Function.LeftInverse (surgeryMap ψ' ψ νN' νN Ξ.symm) (surgeryMap ψ ψ' νN νN' Ξ) := by
  intro x
  by_cases hx : x ∈ ψ.target
  · have hs : Ξ (ψ.symm x) ∈ ψ'.source :=
      h.source_eq.2.symm.subset ((h.mem_iff _).2 (h.source_eq.1.subset (ψ.map_target hx)))
    have hl : ψ'.symm (ψ' (Ξ (ψ.symm x))) = Ξ (ψ.symm x) := ψ'.left_inv hs
    have ht : ψ' (Ξ (ψ.symm x)) ∈ ψ'.target := ψ'.map_source hs
    rw [surgeryMap, show surgeryMap ψ ψ' νN νN' Ξ x = ψ' (Ξ (ψ.symm x)) from if_pos hx,
      if_pos ht, hl, Ξ.symm_apply_apply]
    exact ψ.right_inv hx
  · obtain ⟨v, rfl⟩ := h.exists_core hx
    rw [h.surgeryMap_tube (by simpa using h.radius.1), h.symm.surgeryMap_tube
      (by simpa using h.radius.1)]

/-- The map is smooth, and preserves orientation where it is given by the diffeomorphism. -/
theorem contMDiff : ContMDiff (𝓡 3) (𝓡 3) ∞ (surgeryMap ψ ψ' νN νN' Ξ) := by
  intro x
  by_cases hx : x ∈ ψ.target
  · have hs : Ξ (ψ.symm x) ∈ ψ'.source :=
      h.source_eq.2.symm.subset ((h.mem_iff _).2 (h.source_eq.1.subset (ψ.map_target hx)))
    refine ((ψ'.contMDiffOn.contMDiffAt (ψ'.open_source.mem_nhds hs)).comp x
      (Ξ.contMDiff.contMDiffAt.comp x
        (ψ.symm.contMDiffOn.contMDiffAt (ψ.open_target.mem_nhds hx)))).congr_of_eventuallyEq ?_
    filter_upwards [ψ.open_target.mem_nhds hx] with y hy
    exact if_pos hy
  · obtain ⟨v, rfl⟩ := h.exists_core hx
    have hU : ball (0 : ℂ) ρ ×ˢ univ ⊆ νN.source := fun q hq =>
      h.tube_source.1.symm.subset ⟨ball_subset_ball h.radius.2.le hq.1, hq.2⟩
    have h0 : ((0 : ℂ), v) ∈ νN.source := hU ⟨mem_ball_self h.radius.1, mem_univ _⟩
    have h0' : ((0 : ℂ), v) ∈ νN'.source :=
      h.tube_source.2.symm.subset ⟨mem_ball_self one_pos, mem_univ _⟩
    have hopen : IsOpen (νN '' (ball (0 : ℂ) ρ ×ˢ univ)) :=
      νN.toOpenPartialHomeomorph.isOpen_image_of_subset_source (isOpen_ball.prod isOpen_univ) hU
    refine ((νN'.contMDiffOn.contMDiffAt (νN'.open_source.mem_nhds h0')).comp_of_eq
      (νN.symm.contMDiffOn.contMDiffAt (νN.open_target.mem_nhds (νN.map_source h0)))
      (νN.left_inv h0)).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds ⟨_, ⟨mem_ball_self h.radius.1, mem_univ _⟩, rfl⟩]
      with y ⟨q, hq, hy⟩
    subst hy
    exact (h.surgeryMap_tube (mem_ball_zero_iff.1 hq.1)).trans
      (congrArg νN' (νN.left_inv (hU hq))).symm

/-- **Diffeomorphisms extend over the new solid tori.** -/
theorem exists_diffeomorph_surgery [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N]
    [IsManifold (𝓡 3) ∞ N'] {o : Manifold.Orientation (𝓡 3) M}
    {oN : Manifold.Orientation (𝓡 3) N} {oN' : Manifold.Orientation (𝓡 3) N'}
    (hψ : ∀ x ∈ ψ.source, o.PreservesAt oN ψ x) (hψ' : ∀ x ∈ ψ'.source, o.PreservesAt oN' ψ' x)
    (hΞ : o.Preserves o Ξ) :
    ∃ H : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N', oN.Preserves oN' H ∧ ∀ x ∈ S, H (ψ x) = ψ' (Ξ x) := by
  let H : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N' :=
    { toFun := surgeryMap ψ ψ' νN νN' Ξ
      invFun := surgeryMap ψ' ψ νN' νN Ξ.symm
      left_inv := h.leftInverse
      right_inv := h.symm.leftInverse
      contMDiff_toFun := h.contMDiff
      contMDiff_invFun := h.symm.contMDiff }
  have hon : ∀ x ∈ ψ.target, oN.PreservesAt oN' H x := by
    intro x hx
    have hw : ψ.symm x ∈ ψ.source := ψ.map_target hx
    have hs : Ξ (ψ.symm x) ∈ ψ'.source :=
      h.source_eq.2.symm.subset ((h.mem_iff _).2 (h.source_eq.1.subset hw))
    have hsd : MDifferentiableAt (𝓡 3) (𝓡 3) ψ.symm x :=
      ψ.symm.mdifferentiableAt (by simp) hx
    have hsymm : oN.PreservesAt o ψ.symm x := by
      have e : (ψ (ψ.symm x) : N) = x := ψ.right_inv hx
      have hid : o.PreservesAt o (ψ.symm ∘ ψ) (ψ.symm x) :=
        (o.preservesAt_id _).congr_of_eventuallyEq (by
          filter_upwards [ψ.open_source.mem_nhds hw] with y hy
          exact (ψ.left_inv hy).symm)
      have h1 := Manifold.Orientation.PreservesAt.of_comp_right (hψ _ hw) hid
        (by rw [e]; exact hsd) (ψ.mdifferentiableAt (by simp) hw)
      rwa [e] at h1
    have h2 : oN.PreservesAt o (Ξ ∘ ψ.symm) x :=
      (hΞ _).comp hsymm (Ξ.mdifferentiable (by simp) _) hsd
    refine (Manifold.Orientation.PreservesAt.comp (f := Ξ ∘ ψ.symm) (x := x) (hψ' _ hs) h2
      (ψ'.mdifferentiableAt (by simp) hs)
      ((Ξ.mdifferentiable (by simp) _).comp x hsd)).congr_of_eventuallyEq ?_
    filter_upwards [ψ.open_target.mem_nhds hx] with y hy
    exact (if_pos hy).symm
  refine ⟨H, fun x => ?_, fun x hx => ?_⟩
  · by_cases hx : x ∈ ψ.target
    · exact hon x hx
    · obtain ⟨v, rfl⟩ := h.exists_core hx
      refine Manifold.Orientation.preservesAt_of_mem_closure_of_isLocalDiffeomorphAt
        (n := ∞) (by simp) (H.isLocalDiffeomorph _) (closure_mono hon ?_)
      -- the core is in the closure of its complement
      have h0 : ((0 : ℂ), v) ∈ νN.source :=
        h.tube_source.1.symm.subset ⟨mem_ball_self one_pos, mem_univ _⟩
      have hc : ((0 : ℂ), v) ∈ closure ((ball (0 : ℂ) 1 \ {0}) ×ˢ (univ : Set Circle)) := by
        refine closure_prod_eq.symm.subset ⟨?_, subset_closure (mem_univ v)⟩
        exact mem_closure_iff_nhds.2 fun t ht => by
          obtain ⟨y, hy0, hy⟩ := Filter.nonempty_of_mem (inter_mem_nhdsWithin {(0 : ℂ)}ᶜ
            (Filter.inter_mem ht (ball_mem_nhds (0 : ℂ) one_pos)))
          exact ⟨y, hy.1, hy.2, hy0⟩
      refine closure_mono ?_ (mem_closure_image
        (νN.toOpenPartialHomeomorph.continuousAt h0) hc)
      rintro _ ⟨⟨z, w⟩, ⟨⟨hz1, hz0⟩, -⟩, rfl⟩
      refine h.target_eq.1.symm.subset fun hcore => ?_
      obtain ⟨⟨z', w'⟩, ⟨hz', -⟩, hzw⟩ := hcore
      have e := νN.injOn (h.tube_source.1.symm.subset ⟨hz' ▸ mem_ball_self one_pos, mem_univ _⟩)
        (h.tube_source.1.symm.subset ⟨hz1, mem_univ _⟩) hzw
      exact hz0 ((congrArg Prod.fst e).symm.trans hz')
  · have hsrc : x ∈ ψ.source := h.source_eq.1.symm ▸ hx
    exact (if_pos (ψ.map_source hsrc)).trans
      (congrArg (fun y => ψ' (Ξ y)) (ψ.left_inv hsrc))

end IsRegluing

end Knot.IsZeroSurgeryOfLift
