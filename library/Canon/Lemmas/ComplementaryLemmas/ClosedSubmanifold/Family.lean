import Canon.Geometry.Manifold.Euclidean.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Smooth families of submanifolds of a coordinate space

A subset `T` of `P × ℝ^B` is a smooth family of submanifolds of dimension `d`, with parameter `s`
in the normed space `P`, if near each of its points it has a parametrization
`(s, v) ↦ (s, F (s, v))`, `v ∈ ℝ^d`, with `F` smooth and the partial derivatives in `v` linearly
independent.  Then each fibre is a smooth manifold in the sense of
`CoordinateSpace.IsSmoothManifold`.  This file proves that the notion is local, that a manifold is
a constant family, and that smooth families can be reparametrized.
-/

open CoordinateSpace Set Filter
open scoped ContDiff Topology

namespace ComplementaryLemmas.ClosedSubmanifold

variable {B : Type*} {d : ℕ} {P P' : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup P'] [NormedSpace ℝ P']

/-- A parametrization of a part of the subset `T` of `P × ℝ^B` as a smooth family of submanifolds
of `ℝ^B` of dimension `d`: the map `(s, v) ↦ (s, F (s, v))` is a homeomorphism from an open subset
of `P × ℝ^d` onto the intersection of `T` with an open set, with inverse `(s, x) ↦ (s, G (s, x))`,
the map `F` is smooth, and its partial derivatives in the directions of `ℝ^d` are linearly
independent. -/
structure FamilyChart (d : ℕ) (T : Set (P × (B → ℝ))) where
  /-- The domain of the parametrization. -/
  source : Set (P × (Fin d → ℝ))
  /-- The open set on which `T` is parametrized. -/
  target : Set (P × (B → ℝ))
  /-- The parametrization of the fibres. -/
  F : P × (Fin d → ℝ) → B → ℝ
  /-- The coordinates on the fibres. -/
  G : P × (B → ℝ) → Fin d → ℝ
  isOpen_source : IsOpen source
  isOpen_target : IsOpen target
  smoothOn : SmoothOn F source
  linearIndependent : ∀ w ∈ source,
    LinearIndependent ℝ fun i => partialDeriv (fun v => F (w.1, v)) i w.2
  map_source : ∀ w ∈ source, (w.1, F w) ∈ T ∩ target
  left_inv : ∀ w ∈ source, G (w.1, F w) = w.2
  continuousOn : ContinuousOn G (T ∩ target)
  map_target : ∀ z ∈ T ∩ target, (z.1, G z) ∈ source
  right_inv : ∀ z ∈ T ∩ target, F (z.1, G z) = z.2

/-- The set `T` is a smooth family of submanifolds of `ℝ^B` of dimension `d` near `q`. -/
def IsFamilyAt (d : ℕ) (T : Set (P × (B → ℝ))) (q : P × (B → ℝ)) : Prop :=
  ∃ c : FamilyChart d T, q ∈ c.target

/-- A map into a coordinate space that is smooth in each coordinate is continuous. -/
theorem continuousOn_of_smoothOn {F : P → B → ℝ} {O : Set P} (hF : SmoothOn F O) :
    ContinuousOn F O :=
  continuousOn_pi.2 fun b => (hF b).continuousOn

/-- Whether `T` is a smooth family near `q` depends only on `T` near `q`. -/
theorem IsFamilyAt.congr {T T' : Set (P × (B → ℝ))} {q : P × (B → ℝ)} (h : IsFamilyAt d T q)
    (hT : ∀ᶠ z in 𝓝 q, z ∈ T ↔ z ∈ T') : IsFamilyAt d T' q := by
  obtain ⟨c, hq⟩ := h
  obtain ⟨N, hN, hNo, hqN⟩ := eventually_nhds_iff.1 hT
  have hT' : ∀ z ∈ T' ∩ (c.target ∩ N), z ∈ T ∩ c.target := fun z hz =>
    ⟨(hN _ hz.2.2).2 hz.1, hz.2.1⟩
  exact ⟨{
    source := c.source ∩ (fun w => (w.1, c.F w)) ⁻¹' N
    target := c.target ∩ N
    F := c.F
    G := c.G
    isOpen_source := (continuousOn_fst.prodMk
      (continuousOn_of_smoothOn c.smoothOn)).isOpen_inter_preimage c.isOpen_source hNo
    isOpen_target := c.isOpen_target.inter hNo
    smoothOn := fun b => (c.smoothOn b).mono inter_subset_left
    linearIndependent := fun w hw => c.linearIndependent w hw.1
    map_source := fun w hw => ⟨(hN _ hw.2).1 (c.map_source w hw.1).1,
      (c.map_source w hw.1).2, hw.2⟩
    left_inv := fun w hw => c.left_inv w hw.1
    continuousOn := c.continuousOn.mono hT'
    map_target := fun z hz => ⟨c.map_target z (hT' z hz), by
      rw [mem_preimage, c.right_inv z (hT' z hz)]
      exact hz.2.2⟩
    right_inv := fun z hz => c.right_inv z (hT' z hz) }, hq, hqN⟩

/-- A smooth manifold in `ℝ^B` is a constant smooth family. -/
theorem isFamilyAt_const {W : Set (B → ℝ)} (hW : IsSmoothManifold W d) (s : P) {x : B → ℝ}
    (hx : x ∈ W) : IsFamilyAt d {z : P × (B → ℝ) | z.2 ∈ W} (s, x) := by
  classical
  obtain ⟨φ, hφ⟩ := hW x hx
  obtain ⟨N, hN, hNt⟩ := isOpen_induced_iff.1 φ.open_target
  have hmem : ∀ y (hy : y ∈ W), y ∈ N ↔ (⟨y, hy⟩ : W) ∈ φ.target := fun y hy => by
    rw [← hNt]
    rfl
  let g : P × (B → ℝ) → Fin d → ℝ := fun z => if hz : z.2 ∈ W then φ.symm ⟨z.2, hz⟩ else 0
  have hg : ∀ z (hz : z.2 ∈ W), g z = φ.symm ⟨z.2, hz⟩ := fun z hz => dif_pos hz
  refine ⟨{
    source := univ ×ˢ φ.source
    target := univ ×ˢ N
    F := fun w => (φ.toOpenPartialHomeomorph w.2 : W)
    G := g
    isOpen_source := isOpen_univ.prod φ.open_source
    isOpen_target := isOpen_univ.prod hN
    smoothOn := fun b => (φ.smoothOn b).comp contDiffOn_snd fun w hw => hw.2
    linearIndependent := fun w hw => φ.linearIndependent w.2 hw.2
    map_source := fun w hw => ⟨Subtype.coe_prop _, trivial,
      (hmem _ (Subtype.coe_prop _)).2 (φ.map_source hw.2)⟩
    left_inv := fun w hw => (hg _ (Subtype.coe_prop _)).trans (φ.left_inv hw.2)
    continuousOn := ?_
    map_target := fun z hz => ⟨trivial, by
      rw [hg z hz.1]
      exact φ.map_target ((hmem _ hz.1).1 hz.2.2)⟩
    right_inv := fun z hz => by
      simp only [hg z hz.1]
      exact congrArg Subtype.val (φ.right_inv ((hmem _ hz.1).1 hz.2.2)) },
    trivial, (hmem x hx).2 hφ⟩
  rw [continuousOn_iff_continuous_domRestrict]
  have := (continuousOn_iff_continuous_domRestrict.1 φ.continuousOn_symm).comp
    (f := fun z : ↥({z : P × (B → ℝ) | z.2 ∈ W} ∩ univ ×ˢ N) =>
      (⟨⟨z.1.2, z.2.1⟩, (hmem _ z.2.1).1 z.2.2.2⟩ : φ.target)) (by fun_prop)
  exact this.congr fun z => (hg z.1 z.2.1).symm

/-- Each fibre of a smooth family is a smooth manifold. -/
theorem isSmoothManifold_fibre {T : Set (P × (B → ℝ))} {s : P}
    (h : ∀ x, (s, x) ∈ T → IsFamilyAt d T (s, x)) : IsSmoothManifold {x | (s, x) ∈ T} d := by
  classical
  intro x hx
  obtain ⟨c, hq⟩ := h x hx
  have hs : Continuous fun v : Fin d → ℝ => (s, v) := by fun_prop
  have hs' : Continuous fun y : {x | (s, x) ∈ T} => (s, (y : B → ℝ)) := by fun_prop
  let f : (Fin d → ℝ) → {x | (s, x) ∈ T} := fun v =>
    if hv : (s, v) ∈ c.source then ⟨c.F (s, v), (c.map_source _ hv).1⟩ else ⟨x, hx⟩
  have hf : ∀ v, (s, v) ∈ c.source → (f v : B → ℝ) = c.F (s, v) := fun v hv => by simp [f, hv]
  have hev : ∀ v, (s, v) ∈ c.source → ∀ b, (fun v => (f v : B → ℝ) b) =ᶠ[𝓝 v]
      fun v => c.F (s, v) b := fun v hv b =>
    ((c.isOpen_source.preimage hs).eventually_mem hv).mono fun v hv => congrFun (hf v hv) b
  have hcont : ContinuousOn f ((fun v => (s, v)) ⁻¹' c.source) := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    exact ((continuousOn_of_smoothOn c.smoothOn).comp hs.continuousOn fun v hv => hv).congr hf
  exact ⟨{
    toFun := f
    invFun := fun y => c.G (s, y)
    source := (fun v => (s, v)) ⁻¹' c.source
    target := {y | (s, (y : B → ℝ)) ∈ c.target}
    map_source' := fun v hv => by
      show (s, (f v : B → ℝ)) ∈ c.target
      rw [hf v hv]
      exact (c.map_source _ hv).2
    map_target' := fun y hy => c.map_target _ ⟨y.2, hy⟩
    left_inv' := fun v hv => by
      rw [hf v hv]
      exact c.left_inv _ hv
    right_inv' := fun y hy => Subtype.ext <| (hf _ (c.map_target _ ⟨y.2, hy⟩)).trans
      (c.right_inv _ ⟨y.2, hy⟩)
    open_source := c.isOpen_source.preimage hs
    open_target := c.isOpen_target.preimage hs'
    continuousOn_toFun := hcont
    continuousOn_invFun := c.continuousOn.comp hs'.continuousOn fun y hy => ⟨y.2, hy⟩
    smoothOn := fun b => ((c.smoothOn b).comp (contDiffOn_const.prodMk contDiffOn_id)
      fun v hv => hv).congr fun v hv => congrFun (hf v hv) b
    linearIndependent := fun v hv => by
      convert c.linearIndependent _ hv using 2 with i
      funext b
      exact congrArg (fun L : (Fin d → ℝ) →L[ℝ] ℝ => L (Pi.single i 1)) (hev v hv b).fderiv_eq },
    hq⟩

/-- A smooth family can be reparametrized by a smooth map of the parameters. -/
theorem IsFamilyAt.comp {T : Set (P × (B → ℝ))} {f : P' → P} {s : P'} {x : B → ℝ}
    (h : IsFamilyAt d T (f s, x)) {u : Set P'} (hu : IsOpen u) (hs : s ∈ u)
    (hf : ContDiffOn ℝ ∞ f u) : IsFamilyAt d {z : P' × (B → ℝ) | (f z.1, z.2) ∈ T} (s, x) := by
  obtain ⟨c, hq⟩ := h
  have hfO : ContDiffOn ℝ ∞ (fun w : P' × (Fin d → ℝ) => (f w.1, w.2)) (u ×ˢ univ) :=
    (hf.comp contDiffOn_fst fun w hw => hw.1).prodMk contDiffOn_snd
  have hfN : ContinuousOn (fun w : P' × (B → ℝ) => (f w.1, w.2)) (u ×ˢ univ) :=
    (hf.continuousOn.comp continuousOn_fst fun w hw => hw.1).prodMk continuousOn_snd
  exact ⟨{
    source := u ×ˢ univ ∩ (fun w => (f w.1, w.2)) ⁻¹' c.source
    target := u ×ˢ univ ∩ (fun w => (f w.1, w.2)) ⁻¹' c.target
    F := fun w => c.F (f w.1, w.2)
    G := fun z => c.G (f z.1, z.2)
    isOpen_source := hfO.continuousOn.isOpen_inter_preimage (hu.prod isOpen_univ) c.isOpen_source
    isOpen_target := hfN.isOpen_inter_preimage (hu.prod isOpen_univ) c.isOpen_target
    smoothOn := fun b => (c.smoothOn b).comp (hfO.mono inter_subset_left) fun w hw => hw.2
    linearIndependent := fun w hw => c.linearIndependent (f w.1, w.2) hw.2
    map_source := fun w hw => ⟨(c.map_source _ hw.2).1, ⟨hw.1.1, trivial⟩,
      (c.map_source _ hw.2).2⟩
    left_inv := fun w hw => c.left_inv _ hw.2
    continuousOn := c.continuousOn.comp (hfN.mono fun z hz => hz.2.1) fun z hz => ⟨hz.1, hz.2.2⟩
    map_target := fun z hz => ⟨⟨hz.2.1.1, trivial⟩, c.map_target _ ⟨hz.1, hz.2.2⟩⟩
    right_inv := fun z hz => c.right_inv _ ⟨hz.1, hz.2.2⟩ }, ⟨hs, trivial⟩, hq⟩

end ComplementaryLemmas.ClosedSubmanifold
