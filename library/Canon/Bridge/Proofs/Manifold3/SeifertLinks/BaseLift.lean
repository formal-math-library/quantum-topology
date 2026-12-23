import Canon.Lemmas.Manifold3.SeifertFibred.Base
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Subpath

/-!
# Paths in the space of fibres

In a Seifert fibred space without boundary every path of the space of fibres lifts, up to homotopy
relative to its ends, with any point over its start as start. Since the fibres are connected,
loops lift to loops.

## Main results

* `Manifold3.SeifertFibration.exists_lift`, `Manifold3.SeifertFibration.exists_loop_lift`: lifts
  of paths and of loops.
* `Manifold3.SeifertFibration.simplyConnectedSpace_fibreSpace`: the space of fibres of a simply
  connected space is simply connected.
-/

open Set Topology
open scoped unitInterval

namespace Manifold3

namespace SeifertFibration

variable {M : Type*} [TopologicalSpace M] (S : SeifertFibration M)

/-- A path of the space of fibres inside one plane chart lifts up to homotopy. -/
private theorem exists_lift_of_range_subset {p : ℤ} {q : ℕ} {φ : ℂ × Circle → M}
    (h : S.IsTube p q φ) {c : ℂ → Quotient S.fibres} (hc : IsOpenEmbedding c)
    (hcφ : ∀ a, c (tubeProj p q a) = S.fibreMk (φ a)) {b b' : Quotient S.fibres}
    (ε : Path b b') (hε : range ε ⊆ range c) (y : M) (hy : S.fibreMk y = b) :
    ∃ (y' : M) (hy' : S.fibreMk y' = b') (δ : Path y y'),
      (δ.map S.continuous_fibreMk).Homotopic (ε.cast hy hy') := by
  let ψ := hc.isEmbedding.toHomeomorph
  let f : I → ℂ := fun s => ψ.symm ⟨ε s, hε ⟨s, rfl⟩⟩
  have hf : Continuous f := ψ.symm.continuous.comp (ε.continuous.subtype_mk _)
  have hcf : ∀ s, c (f s) = ε s := fun s =>
    congrArg Subtype.val (ψ.apply_symm_apply ⟨ε s, hε ⟨s, rfl⟩⟩)
  obtain ⟨a, ha⟩ := tubeProj_surjective (p := p) h.ne_zero (f 0)
  obtain ⟨θ, hθ⟩ := (h.rel_iff a y).mp (S.fibreMk_eq_iff.mp (by
    rw [← hcφ, ha, hcf, ε.source]; exact hy.symm))
  obtain ⟨a', ha'⟩ := tubeProj_surjective (p := p) h.ne_zero (f 1)
  let d := PathConnectedSpace.somePath (tubeAct p q θ a) a'
  let ε' : Path (tubeProj p q (tubeAct p q θ a)) (tubeProj p q a') :=
    ⟨⟨f, hf⟩, by simp [tubeProj_tubeAct, ha], by simp [ha']⟩
  refine ⟨φ a', by rw [← hcφ, ha', hcf, ε.target],
    (d.map h.isOpenEmbedding.continuous).cast hθ rfl, ?_⟩
  have key := (SimplyConnectedSpace.paths_homotopic (d.map continuous_tubeProj) ε').map
    ⟨c, hc.continuous⟩
  have e0 : S.fibreMk y = c (tubeProj p q (tubeAct p q θ a)) := by
    rw [hcφ, ← hθ]
  have e1 : S.fibreMk (φ a') = c (tubeProj p q a') := (hcφ a').symm
  convert key.pathCast e0 e1 using 1 <;> refine Path.ext (funext fun s => ?_)
  · simp [hcφ]
  · simp [ε', hcf]

/-- **Lifting paths.** A path of the space of fibres lifts up to homotopy relative to its ends,
starting at any given point over its start. -/
theorem exists_lift (hM : TopManifold.boundary 3 M = ∅) {b b' : Quotient S.fibres} (γ : Path b b')
    (x : M) (hx : S.fibreMk x = b) :
    ∃ (y : M) (hy : S.fibreMk y = b') (δ : Path x y),
      (δ.map S.continuous_fibreMk).Homotopic (γ.cast hx hy) := by
  choose p q φ hφ _ h0 using fun z : M => S.exists_isTube hM z (W := univ) Filter.univ_mem
  choose c hc hcφ _ using fun z : M => (hφ z).exists_chart
  obtain ⟨t, ht0, htm, ⟨N, htN⟩, htc⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun z => γ ⁻¹' range (c z)) (fun z => (hc z).isOpen_range.preimage γ.continuous)
    fun s _ => by
      obtain ⟨z, hz⟩ := S.fibreMk_surjective (γ s)
      exact mem_iUnion.mpr ⟨z, _, (hcφ z (0, 1)).trans (by rw [h0]; exact hz)⟩
  have L : ∀ n, ∃ (y : M) (h1 : S.fibreMk y = γ (t n)) (δ : Path x y),
      (δ.map S.continuous_fibreMk).Homotopic
        ((γ.subpath 0 (t n)).cast (hx.trans γ.source.symm) h1) := by
    intro n
    induction n with
    | zero =>
      refine ⟨x, by rw [ht0, γ.source, hx], Path.refl x, ?_⟩
      rw [show (γ.subpath 0 (t 0)).cast (hx.trans γ.source.symm) _ =
        (Path.refl x).map S.continuous_fibreMk from
          Path.ext (funext fun s => by simp [Path.subpath, ht0, hx])]
    | succ n ih =>
      obtain ⟨y, h1, δ, hδ⟩ := ih
      obtain ⟨z, hz⟩ := htc n
      obtain ⟨y', h2, δ', hδ'⟩ := S.exists_lift_of_range_subset (hφ z) (hc z) (hcφ z)
        (γ.subpath (t n) (t (n + 1))) (by
          rw [Path.range_subpath_of_le _ _ _ (htm n.le_succ)]
          exact image_subset_iff.mpr hz) y h1
      refine ⟨y', h2, δ.trans δ', ?_⟩
      rw [Path.map_trans]
      refine (hδ.hcomp hδ').trans ?_
      rw [← Path.cast_trans]
      exact Path.Homotopic.pathCast ⟨Path.Homotopy.subpathTransSubpath γ 0 (t n) (t (n + 1))⟩ _ _
  obtain ⟨y, h1, δ, hδ⟩ := L N
  have hy : S.fibreMk y = b' := by rw [h1, htN N le_rfl, γ.target]
  refine ⟨y, hy, δ, hδ.trans ?_⟩
  rw [show (γ.subpath 0 (t N)).cast (hx.trans γ.source.symm) h1 = γ.cast hx hy from
    Path.ext (funext fun s => by simp [Path.subpath, htN N le_rfl])]

/-- **Lifting loops.** The fibres being connected, every loop of the space of fibres is homotopic
to the image of a loop at any given point over its base point. -/
theorem exists_loop_lift (hM : TopManifold.boundary 3 M = ∅) (x : M)
    (γ : Path (S.fibreMk x) (S.fibreMk x)) :
    ∃ δ : Path x x, (δ.map S.continuous_fibreMk).Homotopic γ := by
  obtain ⟨y, hy, δ, hδ⟩ := S.exists_lift hM γ x rfl
  obtain ⟨e⟩ := S.nonempty_fibre_homeomorph x
  have hF : IsPathConnected {z | S.fibres.r z x} := by
    have : PathConnectedSpace {z | S.fibres.r z x} :=
      e.symm.surjective.pathConnectedSpace e.symm.continuous
    exact isPathConnected_iff_pathConnectedSpace.mpr this
  obtain ⟨η, hη⟩ := hF.joinedIn y (S.fibreMk_eq_iff.mp hy) x (S.fibres.refl x)
  refine ⟨δ.trans η, ?_⟩
  rw [Path.map_trans, show η.map S.continuous_fibreMk =
    (Path.refl (S.fibreMk x)).cast hy rfl from
      Path.ext (funext fun s => S.fibreMk_eq_iff.mpr (hη s))]
  refine (hδ.hcomp (Path.Homotopic.refl _)).trans ?_
  rw [← Path.cast_trans]
  exact ⟨Path.Homotopy.transRefl γ⟩

/-- The space of fibres of a simply connected space is simply connected. -/
theorem simplyConnectedSpace_fibreSpace (hM : TopManifold.boundary 3 M = ∅)
    [SimplyConnectedSpace M] : SimplyConnectedSpace (Quotient S.fibres) := by
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨S.fibreMk_surjective.pathConnectedSpace S.continuous_fibreMk, fun b γ => ?_⟩
  obtain ⟨x, rfl⟩ := S.fibreMk_surjective b
  obtain ⟨δ, hδ⟩ := S.exists_loop_lift hM x γ
  refine hδ.symm.trans ?_
  exact (SimplyConnectedSpace.paths_homotopic δ (Path.refl x)).map ⟨_, S.continuous_fibreMk⟩

end SeifertFibration

end Manifold3
