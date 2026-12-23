/-
Pushing paths off a thin closed set.
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Subpath
import Mathlib.Topology.Algebra.Order.Field

/-!
# Pushing paths off a thin closed set

Let a closed set `S` have arbitrarily small open simply connected neighbourhoods `B` of each of
its points with `B \ S` path connected.  Then every path with ends off `S` is homotopic, rel ends,
to a path off `S`.  Away from `S` the space is arbitrary: the path is only moved near `S`.

In the colour commutations of the disc embedding theorem `S` is either a union of surfaces in a
four-manifold or finitely many points of a surface.

## Main results

* `DiscEmbedding.exists_homotopic_forall_notMem`: the path off `S`.
-/

open Set Topology Metric unitInterval

namespace DiscEmbedding

variable {X : Type*} [TopologicalSpace X] {S : Set X}

/-- A path in a set which misses `S`, or is simply connected and connected off `S`, with ends off
`S` is homotopic to one off `S`. -/
theorem exists_homotopic_of_forall_mem {B : Set X}
    (hB : B ⊆ Sᶜ ∨ IsSimplyConnected B ∧ IsPathConnected (B \ S)) {z z' : X} (hz : z ∉ S)
    (hz' : z' ∉ S) (ε : Path z z') (hε : ∀ t, ε t ∈ B) :
    ∃ Q : Path z z', (∀ t, Q t ∉ S) ∧ ε.Homotopic Q := by
  rcases hB with hB | ⟨hsc, hpc⟩
  · exact ⟨ε, fun t => hB (hε t), .refl ε⟩
  have hzB : z ∈ B := by simpa using hε 0
  have hz'B : z' ∈ B := by simpa using hε 1
  obtain ⟨Q, hQ⟩ := hpc.joinedIn z ⟨hzB, hz⟩ z' ⟨hz'B, hz'⟩
  have : SimplyConnectedSpace B := hsc.simplyConnectedSpace
  let ε' : Path (⟨z, hzB⟩ : B) ⟨z', hz'B⟩ :=
    ⟨⟨fun t => ⟨ε t, hε t⟩, ε.continuous.subtype_mk _⟩, by simp, by simp⟩
  let Q' : Path (⟨z, hzB⟩ : B) ⟨z', hz'B⟩ :=
    ⟨⟨fun t => ⟨Q t, (hQ t).1⟩, Q.continuous.subtype_mk _⟩, by simp, by simp⟩
  have h := (SimplyConnectedSpace.paths_homotopic ε' Q').map ⟨Subtype.val, continuous_subtype_val⟩
  exact ⟨Q, fun t => (hQ t).2, h⟩

/-- **Pushing a path off a thin closed set.** -/
theorem exists_homotopic_forall_notMem (hS : IsClosed S)
    (hthin : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∃ B ⊆ V, IsOpen B ∧ x ∈ B ∧ IsSimplyConnected B ∧
      IsPathConnected (B \ S))
    {a b : X} (ha : a ∉ S) (hb : b ∉ S) (P : Path a b) :
    ∃ Q : Path a b, (∀ t, Q t ∉ S) ∧ P.Homotopic Q := by
  classical
  let Good : Set X → Prop := fun B =>
    IsOpen B ∧ (B ⊆ Sᶜ ∨ IsSimplyConnected B ∧ IsPathConnected (B \ S))
  have hexists : ∀ x : X, ∀ V ∈ 𝓝 x, ∃ B, Good B ∧ x ∈ B ∧ B ⊆ V := fun x V hV => by
    by_cases hx : x ∈ S
    · obtain ⟨B, hBV, hB, hxB, h⟩ := hthin x hx V hV
      exact ⟨B, ⟨hB, .inr h⟩, hxB, hBV⟩
    · exact ⟨interior V ∩ Sᶜ, ⟨isOpen_interior.inter hS.isOpen_compl, .inl inter_subset_right⟩,
        ⟨mem_interior_iff_mem_nhds.2 hV, hx⟩, inter_subset_left.trans interior_subset⟩
  -- paths from `a` along `P` up to `s` and a little further can be pushed off `S`
  let R : I → Prop := fun s => ∀ B, Good B → P s ∈ B → ∀ z ∈ B, z ∉ S → ∀ ε : Path (P s) z,
    (∀ t, ε t ∈ B) →
      ∃ Q : Path (P 0) z, (∀ t, Q t ∉ S) ∧ ((P.subpath 0 s).trans ε).Homotopic Q
  have hstep : ∀ B₀, Good B₀ → ∀ s s' : I, (∀ t, P.subpath s s' t ∈ B₀) → R s → R s' := by
    intro B₀ hB₀ s s' hsub hR B' hB' hs'B' z' hz'B' hz' ε' hε'
    obtain ⟨B'', hB'', hs'B'', hB''B⟩ := hexists (P s') (B₀ ∩ B') ((hB₀.1.inter hB'.1).mem_nhds
      ⟨by simpa using hsub 1, hs'B'⟩)
    obtain ⟨z'', hz''B, hz'', ε'', hε''⟩ : ∃ z'' ∈ B'', z'' ∉ S ∧
        ∃ ε'' : Path (P s') z'', ∀ t, ε'' t ∈ B'' := by
      by_cases h : P s' ∈ S
      · obtain ⟨-, h' | ⟨hsc, hpc⟩⟩ := hB''
        · exact absurd h (h' hs'B'')
        obtain ⟨z'', hz''⟩ := hpc.nonempty
        obtain ⟨ε'', hε''⟩ := hsc.isPathConnected.joinedIn _ hs'B'' z'' hz''.1
        exact ⟨z'', hz''.1, hz''.2, ε'', hε''⟩
      · exact ⟨P s', hs'B'', h, Path.refl _, fun _ => hs'B''⟩
    obtain ⟨Q₁, hQ₁, h₁⟩ := hR B₀ hB₀ (by simpa using hsub 0) z'' (hB''B hz''B).1 hz''
      ((P.subpath s s').trans ε'') (fun t => by
        rcases (Path.trans_range _ ε'').subset (mem_range_self t) with ⟨t', ht'⟩ | ⟨t', ht'⟩
        · exact ht' ▸ hsub t'
        · exact ht' ▸ (hB''B (hε'' t')).1)
    obtain ⟨Q₂, hQ₂, h₂⟩ := exists_homotopic_of_forall_mem hB'.2 hz'' hz' (ε''.symm.trans ε')
      fun t => by
        rcases (Path.trans_range _ ε').subset (mem_range_self t) with ⟨t', ht'⟩ | ⟨t', ht'⟩
        · exact ht' ▸ (hB''B (hε'' _)).2
        · exact ht' ▸ hε' t'
    refine ⟨Q₁.trans Q₂, fun t => ?_, ?_⟩
    · rcases (Path.trans_range Q₁ Q₂).subset (mem_range_self t) with ⟨t', ht'⟩ | ⟨t', ht'⟩
      · exact ht' ▸ hQ₁ t'
      · exact ht' ▸ hQ₂ t'
    · have e₁ := Path.Homotopic.Quotient.eq.2 h₁
      have e₂ := Path.Homotopic.Quotient.eq.2 h₂
      have e₀ : Path.Homotopic.Quotient.mk ((P.subpath 0 s).trans (P.subpath s s')) =
          Path.Homotopic.Quotient.mk (P.subpath 0 s') :=
        Path.Homotopic.Quotient.eq.2 ⟨Path.Homotopy.subpathTransSubpath P 0 s s'⟩
      refine Path.Homotopic.Quotient.eq.1 ?_
      simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at e₀ e₁ e₂ ⊢
      rw [← e₁, ← e₂, ← e₀]
      simp only [Path.Homotopic.Quotient.trans_assoc]
      rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk ε''),
        Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
  have hloc : IsLocallyConstant R := by
    refine IsLocallyConstant.iff_exists_open _ |>.2 fun s => ?_
    obtain ⟨B₀, hB₀, hsB₀, -⟩ := hexists (P s) univ Filter.univ_mem
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 (hB₀.1.preimage P.continuous) s hsB₀
    refine ⟨ball s ρ, isOpen_ball, mem_ball_self hρ, fun s' hs' => ?_⟩
    have hsub : ∀ (u v : I), u ∈ ball s ρ → v ∈ ball s ρ → ∀ t, P.subpath u v t ∈ B₀ := by
      intro u v hu hv t
      obtain ⟨r, hr, hrt⟩ := (Path.range_subpath P u v).subset (mem_range_self t)
      rw [← hrt]
      refine hball ?_
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_sub_lt_iff] at hu hv ⊢
      rcases mem_uIcc.1 hr with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact ⟨by linarith [hu.1, hv.1, Subtype.coe_le_coe.2 h1, Subtype.coe_le_coe.2 h2],
          by linarith [hu.2, hv.2, Subtype.coe_le_coe.2 h1, Subtype.coe_le_coe.2 h2]⟩
    exact propext ⟨hstep B₀ hB₀ s' s (hsub s' s hs' (mem_ball_self hρ)),
      hstep B₀ hB₀ s s' (hsub s s' (mem_ball_self hρ) hs')⟩
  have hR0 : R 0 := fun B hB h0 z hz hzS ε hε => by
    obtain ⟨Q, hQ, h⟩ := exists_homotopic_of_forall_mem hB.2 (by simpa using ha) hzS ε hε
    refine ⟨Q, hQ, ?_⟩
    rw [Path.subpath_self]
    exact (Path.Homotopic.refl_trans ε).trans h
  have hR1 : R 1 := cast (hloc.apply_eq_of_preconnectedSpace 0 1) hR0
  obtain ⟨B, hB, h1B, -⟩ := hexists (P 1) univ Filter.univ_mem
  obtain ⟨Q, hQ, h⟩ := hR1 B hB h1B (P 1) h1B (by simpa using hb) (Path.refl _) fun _ => h1B
  refine ⟨Q.cast P.source.symm P.target.symm, fun t => hQ t, ?_⟩
  have h' := (Path.Homotopic.trans_refl (P.subpath 0 1)).symm.trans h
  rw [Path.subpath_zero_one] at h'
  have h'' := h'.pathCast P.source.symm P.target.symm
  convert h'' using 1
  ext t
  rfl

end DiscEmbedding
