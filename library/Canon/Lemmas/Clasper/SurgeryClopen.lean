/-
Surgery on a connected graph clasper without leaves, ambient isotopies, `C_k`-moves and
`C_k`-equivalence keep every closed component of a link on its side of an open and closed subset
of the manifold.
-/
import Canon.Lemmas.Clasper.EdgeTree
import Canon.Lemmas.Clasper.SurgeryUnique
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.PathConnected

/-!
# Surgery on a clasper and the pieces of a manifold

A map that realises surgery on a graph clasper moves only points of a neighbourhood of the
clasper, and it carries that neighbourhood, without the framed link, into itself.  When the
clasper is connected and has no leaves, the neighbourhood is connected.  So a point of the link
and its image lie in the same open and closed subsets of the manifold.  An ambient isotopy
moves every point along a path.  Hence the closed components of two links related by a
`C_k`-move, or `C_k`-equivalent, lie on the same side of every open and closed subset.
-/

open scoped Manifold ContDiff

namespace Clasper

/-- The cylinder `|h| < 1`, `‖ζ‖ < 3` of `ℝ × ℂ` is convex. -/
theorem convex_stdCylinder : Convex ℝ {p : ℝ × ℂ | |p.1| < 1 ∧ ‖p.2‖ < 3} := by
  have h : {p : ℝ × ℂ | |p.1| < 1 ∧ ‖p.2‖ < 3} =
      Metric.ball (0 : ℝ) 1 ×ˢ Metric.ball (0 : ℂ) 3 := by
    ext p
    simp [Real.norm_eq_abs]
  rw [h]
  exact (convex_ball 0 1).prod (convex_ball 0 3)

/-- The open box around the standard band is convex. -/
theorem convex_stdStrip : Convex ℝ stdStrip := by
  have h : stdStrip = Metric.ball (0 : ℝ) 1 ×ˢ
      ({z : ℂ | 0 < z.re} ∩ {z : ℂ | z.re < 7 / 2} ∩ {z : ℂ | -(11 / 5) < z.im} ∩
        {z : ℂ | z.im < 11 / 5}) := by
    ext p
    simp [stdStrip, Real.norm_eq_abs, abs_lt, and_assoc]
  rw [h]
  exact (convex_ball 0 1).prod ((((convex_halfSpace_re_gt 0).inter
    (convex_halfSpace_re_lt _)).inter (convex_halfSpace_im_gt _)).inter
    (convex_halfSpace_im_lt _))

/-- The point `1` of the plane of height `0` lies in the cylinder `|h| < 1`, `‖ζ‖ < 3`. -/
theorem zero_one_mem_stdCylinder :
    ((0 : ℝ), (1 : ℂ)) ∈ {p : ℝ × ℂ | |p.1| < 1 ∧ ‖p.2‖ < 3} := by
  refine ⟨?_, ?_⟩
  · show |(0 : ℝ)| < 1
    rw [abs_zero]
    exact one_pos
  · show ‖(1 : ℂ)‖ < 3
    rw [norm_one]
    norm_num

/-- The point `1` of the plane of height `0` lies in the open box around the standard band. -/
theorem zero_one_mem_stdStrip : ((0 : ℝ), (1 : ℂ)) ∈ stdStrip := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show |(0 : ℝ)| < 1
    rw [abs_zero]
    exact one_pos
  · show (0 : ℝ) < (1 : ℂ).re
    simp
  · show (1 : ℂ).re < 7 / 2
    rw [Complex.one_re]
    norm_num
  · show |(1 : ℂ).im| < 11 / 5
    rw [Complex.one_im, abs_zero]
    norm_num

/-- The domain of the star chart of a disk-leaf is connected. -/
theorem isPreconnected_diskLeafDomain : IsPreconnected diskLeafDomain :=
  IsPreconnected.union _ zero_one_mem_stdCylinder zero_one_mem_stdStrip
    convex_stdCylinder.isPreconnected convex_stdStrip.isPreconnected

/-- The domain of the star chart of a node is connected. -/
theorem isPreconnected_nodeDomain : IsPreconnected nodeDomain := by
  have h : nodeDomain =
      ⋃ k : Fin 3, ({p : ℝ × ℂ | |p.1| < 1 ∧ ‖p.2‖ < 3} ∪ slotRot k '' stdStrip) := by
    rw [← Set.union_iUnion]
    rfl
  rw [h]
  refine isPreconnected_iUnion ⟨((0 : ℝ), (1 : ℂ)), Set.mem_iInter.2 fun k =>
    Or.inl zero_one_mem_stdCylinder⟩ fun k => ?_
  refine IsPreconnected.union (slotRot k ((0 : ℝ), (1 : ℂ))) ?_ ⟨_, zero_one_mem_stdStrip, rfl⟩
    convex_stdCylinder.isPreconnected
    (convex_stdStrip.isPreconnected.image _ (contDiff_slotRot k).continuous.continuousOn)
  refine ⟨?_, ?_⟩
  · show |(0 : ℝ)| < 1
    rw [abs_zero]
    exact one_pos
  · show ‖slotDir k * 1‖ < 3
    rw [mul_one, norm_slotDir]
    norm_num

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M}

namespace GraphClasper

variable {γ : Set M}

/-- The neighbourhood of a connected graph clasper without leaves, the union of the images of
the domains of an atlas of star charts, lies on one side of every open and closed subset of the
manifold: on the side of the clasper. -/
theorem IsSurgeryTube.mem_iff_carrier_subset_of_isClopen {G : GraphClasper o γ} {N : Set M}
    {κ : Fin G.numEdges × Bool → ℝ × ℂ → M} (h : G.IsSurgeryTube N κ)
    (hc : IsConnected G.carrier) (hl : G.numLeaves = 0) {A : Set M} (hA : IsClopen A) {q : M}
    (hq : q ∈ N) : q ∈ A ↔ G.carrier ⊆ A := by
  obtain ⟨ends, twist, χ, ⟨hsmooth, -, -, hd, hn, -⟩, hN, -⟩ := h
  rw [hN] at hq
  obtain ⟨c, q₀, hq₀, rfl⟩ := Set.mem_iUnion.1 hq
  have hpre : IsPreconnected (χ c '' chartDomain c) := by
    refine IsPreconnected.image ?_ _ (hsmooth c).continuousOn
    rcases c with l | d | v
    · exact absurd l.pos (by omega)
    · exact isPreconnected_diskLeafDomain
    · exact isPreconnected_nodeDomain
  have hr : χ c ((0 : ℝ), (1 : ℂ)) ∈ G.carrier := by
    rcases c with l | d | v
    · exact absurd l.pos (by omega)
    · refine Or.inl (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨d, ?_⟩)))
      rw [hd d]
      exact ⟨_, zero_one_mem_stdDisc, rfl⟩
    · refine Or.inl (Or.inr (Set.mem_iUnion.2 ⟨v, ?_⟩))
      rw [hn v]
      exact ⟨_, zero_one_mem_stdDisc, rfl⟩
  have hr' : χ c ((0 : ℝ), (1 : ℂ)) ∈ χ c '' chartDomain c :=
    ⟨_, zero_one_mem_chartDomain c, rfl⟩
  constructor
  · intro hqA
    have h1 := hpre.subset_isClopen hA ⟨_, ⟨q₀, hq₀, rfl⟩, hqA⟩ hr'
    exact hc.isPreconnected.subset_isClopen hA ⟨_, hr, h1⟩
  · intro hcA
    exact hpre.subset_isClopen hA ⟨_, hr', hcA hr⟩ ⟨q₀, hq₀, rfl⟩

/-- A map that realises surgery on a connected graph clasper without leaves for `γ` keeps every
point of `γ` on its side of every open and closed subset of the manifold. -/
theorem IsSurgeryMap.apply_mem_iff_of_isClopen {G : GraphClasper o γ}
    (hc : IsConnected G.carrier) (hl : G.numLeaves = 0) {f : M → M} (hf : G.IsSurgeryMap f)
    {A : Set M} (hA : IsClopen A) {p : M} (hp : p ∈ γ) : f p ∈ A ↔ p ∈ A := by
  obtain ⟨N, κ, ν, htube, ⟨K, -, hKN, hfK⟩, -, -, hinj, -⟩ := hf
  have hpc : p ∈ (tubeCores κ)ᶜ := htube.subset_compl_tubeCores hp
  by_cases hpK : p ∈ K
  · have hpN : p ∈ N := hKN hpK
    have hfN : f p ∈ N := by
      by_contra hfp
      have h1 : f (f p) = f p := hfK _ fun h => hfp (hKN h)
      have h2 : f p ∈ (tubeCores κ)ᶜ := fun h => hfp (htube.tubeCores_subset h)
      have h3 : f p = p := hinj h2 hpc h1
      rw [h3] at hfp
      exact hfp hpN
    rw [htube.mem_iff_carrier_subset_of_isClopen hc hl hA hfN,
      htube.mem_iff_carrier_subset_of_isClopen hc hl hA hpN]
  · rw [hfK p hpK]

end GraphClasper

namespace Link

variable {a c : ℕ} {P : Fin a × Bool → M}

omit [IsManifold I 1 M] in
/-- A closed component of two equivalent links lies on the same side of every open and closed
subset of the manifold: an ambient isotopy moves each point along a path. -/
theorem Equivalent.circle_mem_iff_of_isClopen {γ γ' : Link I M P c} (h : γ.Equivalent γ')
    {A : Set M} (hA : IsClopen A) (j : Fin c) :
    (∀ t, γ.toFun j t ∈ A) ↔ ∀ s, γ'.toFun j s ∈ A := by
  obtain ⟨ψ, hψ, h0, -, -, hcirc⟩ := h
  have hpt : ∀ p : M, ψ 1 p ∈ A ↔ p ∈ A := by
    intro p
    have hcont : Continuous fun t : ℝ => ψ t p :=
      hψ.continuous.comp (Continuous.prodMk continuous_id continuous_const)
    have hpre : IsPreconnected (Set.range fun t : ℝ => ψ t p) := isPreconnected_range hcont
    have h0p : ψ 0 p = p := by
      rw [h0]
      rfl
    constructor
    · intro h1
      have h2 := hpre.subset_isClopen hA ⟨ψ 1 p, ⟨1, rfl⟩, h1⟩ ⟨0, rfl⟩
      have h3 : ψ 0 p ∈ A := h2
      rwa [h0p] at h3
    · intro hp
      exact hpre.subset_isClopen hA ⟨p, ⟨0, h0p⟩, hp⟩ ⟨1, rfl⟩
  obtain ⟨φ, -, hφ⟩ := hcirc j
  constructor
  · intro hγ s
    rw [hφ s]
    exact (hpt _).2 (hγ _)
  · intro hγ' t
    have h1 := hγ' (φ.symm t)
    rw [hφ, φ.apply_symm_apply] at h1
    exact (hpt _).1 h1

/-- A closed component of a link and of a result of surgery on a connected graph clasper
without leaves for it lie on the same side of every open and closed subset of the manifold. -/
theorem IsSurgery.circle_mem_iff_of_isClopen {γ γ' : Link I M P c}
    {G : GraphClasper o γ.carrier} (h : γ.IsSurgery G γ') (hc : IsConnected G.carrier)
    (hl : G.numLeaves = 0) {A : Set M} (hA : IsClopen A) (j : Fin c) :
    (∀ t, γ.toFun j t ∈ A) ↔ ∀ s, γ'.toFun j s ∈ A := by
  obtain ⟨f, hf, -, hcirc⟩ := h
  refine forall_congr' fun s => ?_
  rw [hcirc j s]
  exact (hf.apply_mem_iff_of_isClopen hc hl hA (mem_carrier.2 (Or.inr ⟨j, s, rfl⟩))).symm

/-- A closed component of two links related by a `C_k`-move lies on the same side of every open
and closed subset of the manifold. -/
theorem IsCMove.circle_mem_iff_of_isClopen {k : ℕ} {γ γ' : Link I M P c}
    (h : γ.IsCMove o k γ') {A : Set M} (hA : IsClopen A) (j : Fin c) :
    (∀ t, γ.toFun j t ∈ A) ↔ ∀ s, γ'.toFun j s ∈ A := by
  obtain ⟨T, γ₁, hT, hS, -, hs, he⟩ := h
  exact (hs.circle_mem_iff_of_isClopen hT.1 hS.2 hA j).trans
    (he.circle_mem_iff_of_isClopen hA j)

/-- A closed component of two `C_k`-equivalent links lies on the same side of every open and
closed subset of the manifold. -/
theorem CEquivalent.circle_mem_iff_of_isClopen {k : ℕ} {γ γ' : Link I M P c}
    (h : CEquivalent o k γ γ') {A : Set M} (hA : IsClopen A) (j : Fin c) :
    (∀ t, γ.toFun j t ∈ A) ↔ ∀ s, γ'.toFun j s ∈ A := by
  induction h with
  | rel x y hxy =>
    rcases hxy with h1 | h1
    · exact h1.circle_mem_iff_of_isClopen hA j
    · exact h1.circle_mem_iff_of_isClopen hA j
  | refl x => exact Iff.rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

end Link

end Clasper
