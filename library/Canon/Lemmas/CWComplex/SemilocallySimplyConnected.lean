/-
Finite CW complexes are semilocally simply connected.
-/
import Canon.Lemmas.CWComplex.LocallyPathConnected
import Canon.Lemmas.Covering.FiniteGeneration
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.CWComplex.Classical.Finite

/-!
# Finite CW complexes are semilocally simply connected

A finite CW complex is semilocally simply connected, so that the classification of coverings by
the fundamental group applies to it: in particular it has a universal covering and a maximal
abelian covering.  It is compact, hence the fundamental group and the first homology group of a
finite connected CW complex are finitely generated.

The proof attaches the cells one at a time.  Call the loops of a closed set `A` of a space `X`
*locally null-homotopic* when every point `x` of `A` has an open neighbourhood `O` in `X` such
that every loop at `x` inside `A ∩ O` is null-homotopic in `X`.  If a cell is attached to `A` by a
map `Φ` of the closed unit ball, this property passes from `A` to `A ∪ Φ(ball)`:

* at a point of `A`, the neighbourhood `A ∩ O` is thickened radially into the cell, and a loop
  in the thickening is pushed back into `A ∩ O` by the radial homotopy, which fixes `A`;
* at a point of the open cell, the image of a small round ball is a neighbourhood, and a loop in
  it contracts along straight lines.

## Main results

* `Topology.HasSmallNullLoops.union_image_closedBall`: attaching a cell.
* `Topology.CWComplex.semilocallySimplyConnected`: a finite CW complex is semilocally simply
  connected.
* `Topology.CWComplex.compactSpace`: a finite CW complex is compact.
* `Topology.CWComplex.fundamentalGroup_fg`, `Topology.CWComplex.homology_one_fg`: the fundamental
  group and the first integral homology group of a finite connected CW complex are finitely
  generated.
-/

open Topology Set Metric unitInterval CategoryTheory AlgebraicTopology

universe u

section General

/-- A function is continuous on the range of a continuous map from a compact space to a Hausdorff
space as soon as its composition with this map is continuous. -/
theorem continuousOn_range_of_continuous_comp {Z Y W : Type*} [TopologicalSpace Z]
    [TopologicalSpace Y] [TopologicalSpace W] [CompactSpace Z] [T2Space Y] {Q : Z → Y}
    (hQ : Continuous Q) {f : Y → W} (hf : Continuous (f ∘ Q)) : ContinuousOn f (range Q) := by
  rw [continuousOn_iff_isClosed]
  intro t ht
  refine ⟨Q '' ((f ∘ Q) ⁻¹' t), ((ht.preimage hf).isCompact.image hQ).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨hy, z, rfl⟩
    exact ⟨⟨z, hy, rfl⟩, z, rfl⟩
  · rintro ⟨⟨z, hz, rfl⟩, -⟩
    exact ⟨hz, z, rfl⟩

namespace Topology

variable {X : Type*} [TopologicalSpace X]

/-- The loops of the set `A` are locally null-homotopic in the ambient space `X`: every point `x`
of `A` has an open neighbourhood `O` in `X` such that every loop at `x` inside `A ∩ O` is
null-homotopic in `X`. -/
def HasSmallNullLoops (A : Set X) : Prop :=
  ∀ x ∈ A, ∃ O : Set X, IsOpen O ∧ x ∈ O ∧
    ∀ γ : Path x x, (∀ t, γ t ∈ A ∩ O) → γ.Homotopic (Path.refl x)

/-- The empty set has locally null-homotopic loops. -/
theorem hasSmallNullLoops_empty : HasSmallNullLoops (∅ : Set X) :=
  fun _ hx => hx.elim

end Topology

end General

namespace Topology

section Radial

variable {E : Type*} [NormedAddCommGroup E]

/-- The shell `1/2 ≤ ‖v‖ ≤ 1` of a normed space. -/
def unitShell (E : Type*) [NormedAddCommGroup E] : Set E :=
  {v | 1 / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 1}

/-- The shell lies in the closed unit ball. -/
theorem unitShell_subset_closedBall : unitShell E ⊆ closedBall 0 1 :=
  fun _ hv => mem_closedBall_zero_iff.mpr hv.2

/-- The shell does not contain the origin. -/
theorem ne_zero_of_mem_unitShell {v : E} (hv : v ∈ unitShell E) : v ≠ 0 := by
  rintro rfl
  have := hv.1
  simp at this
  linarith

/-- The shell is closed. -/
theorem isClosed_unitShell : IsClosed (unitShell E) :=
  (isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)

/-- The shell of a proper space is compact. -/
theorem isCompact_unitShell [ProperSpace E] : IsCompact (unitShell E) :=
  (isCompact_closedBall (0 : E) 1).of_isClosed_subset isClosed_unitShell
    unitShell_subset_closedBall

variable [NormedSpace ℝ E]

/-- The radial push `v ↦ ((1 - s) + s / ‖v‖) v` of a normed space: the identity for `s = 0` and
the projection to the unit sphere for `s = 1`. -/
noncomputable def radialPush (s : ℝ) (v : E) : E :=
  ((1 - s) + s * ‖v‖⁻¹) • v

/-- The radial push at time `0` is the identity. -/
theorem radialPush_zero (v : E) : radialPush 0 v = v := by
  simp [radialPush]

/-- The radial push at time `1` is the radial projection. -/
theorem radialPush_one (v : E) : radialPush 1 v = ‖v‖⁻¹ • v := by
  simp [radialPush]

/-- The radial push fixes the unit sphere. -/
theorem radialPush_of_norm_eq_one (s : ℝ) {v : E} (hv : ‖v‖ = 1) : radialPush s v = v := by
  simp [radialPush, hv]

/-- The norm of the radial push of a non-zero vector. -/
theorem norm_radialPush {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {v : E} (hv : v ≠ 0) :
    ‖radialPush s v‖ = (1 - s) * ‖v‖ + s := by
  have hv' : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have h0 : 0 ≤ (1 - s) + s * ‖v‖⁻¹ :=
    add_nonneg (by linarith [hs.2]) (mul_nonneg hs.1 (inv_nonneg.mpr (norm_nonneg v)))
  rw [radialPush, norm_smul, Real.norm_of_nonneg h0]
  field_simp

/-- The radial push is continuous away from the origin. -/
theorem continuousOn_radialPush :
    ContinuousOn (fun p : ℝ × E => radialPush p.1 p.2) {p | p.2 ≠ 0} := by
  unfold radialPush
  refine ContinuousOn.smul ?_ continuousOn_snd
  refine (continuousOn_const.sub continuousOn_fst).add (continuousOn_fst.mul ?_)
  exact (continuous_norm.comp continuous_snd).continuousOn.inv₀
    fun p hp => norm_ne_zero_iff.mpr hp

/-- The radial push preserves the shell. -/
theorem radialPush_mem_unitShell {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {v : E}
    (hv : v ∈ unitShell E) : radialPush s v ∈ unitShell E := by
  have h := norm_radialPush hs (ne_zero_of_mem_unitShell hv)
  constructor
  · rw [h]
    nlinarith [hv.1, hv.2, hs.1, hs.2]
  · rw [h]
    nlinarith [hv.1, hv.2, hs.1, hs.2]

end Radial

section Attach

variable {X : Type*} {E : Type*} [NormedAddCommGroup E] {A : Set X} {Φ : E → X}

/-- A point of the closed ball that the characteristic map sends into `A` lies on the sphere. -/
theorem norm_eq_one_of_mem_of_map_mem (hd : Disjoint (Φ '' ball 0 1) A) {v : E}
    (hv : v ∈ closedBall (0 : E) 1) (h : Φ v ∈ A) : ‖v‖ = 1 := by
  by_contra hne
  have hlt : ‖v‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp hv) hne
  exact Set.disjoint_left.mp hd ⟨v, mem_ball_zero_iff.mpr hlt, rfl⟩ h

/-- The characteristic map identifies a point of the open ball with no other point of the closed
ball. -/
theorem eq_of_map_eq_of_mem_ball (hs : MapsTo Φ (sphere 0 1) A) (hinj : InjOn Φ (ball 0 1))
    (hd : Disjoint (Φ '' ball 0 1) A) {v w : E} (hv : v ∈ ball (0 : E) 1)
    (hw : w ∈ closedBall (0 : E) 1) (h : Φ w = Φ v) : w = v := by
  have hw' : w ∈ ball (0 : E) 1 := by
    rw [mem_ball_zero_iff]
    refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp hw) fun h1 => ?_
    refine Set.disjoint_left.mp hd ⟨v, hv, rfl⟩ ?_
    rw [← h]
    exact hs (mem_sphere_zero_iff_norm.mpr h1)
  exact hinj hw' hv h

variable [NormedSpace ℝ E]

open Classical in
/-- The map of `X` that pushes the image of the shell radially to the image of the sphere and
fixes every other point. -/
noncomputable def shellPush (Φ : E → X) (s : ℝ) (y : X) : X :=
  if hy : y ∈ Φ '' unitShell E then Φ (radialPush s hy.choose) else y

/-- The push of the image of a point of the shell is the image of its radial push. -/
theorem shellPush_map (hs : MapsTo Φ (sphere 0 1) A) (hinj : InjOn Φ (ball 0 1))
    (hd : Disjoint (Φ '' ball 0 1) A) (s : ℝ) {v : E} (hv : v ∈ unitShell E) :
    shellPush Φ s (Φ v) = Φ (radialPush s v) := by
  have hy : Φ v ∈ Φ '' unitShell E := mem_image_of_mem Φ hv
  rw [shellPush, dif_pos hy]
  obtain ⟨hw, hwv⟩ := hy.choose_spec
  by_cases h1 : ‖v‖ = 1
  · have hw1 : ‖hy.choose‖ = 1 := by
      refine norm_eq_one_of_mem_of_map_mem hd (unitShell_subset_closedBall hw) ?_
      rw [hwv]
      exact hs (mem_sphere_zero_iff_norm.mpr h1)
    rw [radialPush_of_norm_eq_one s hw1, radialPush_of_norm_eq_one s h1, hwv]
  · have hvb : v ∈ ball (0 : E) 1 :=
      mem_ball_zero_iff.mpr (lt_of_le_of_ne hv.2 h1)
    rw [eq_of_map_eq_of_mem_ball hs hinj hd hvb (unitShell_subset_closedBall hw) hwv]

/-- The push fixes the points of `A`. -/
theorem shellPush_of_mem (hs : MapsTo Φ (sphere 0 1) A) (hinj : InjOn Φ (ball 0 1))
    (hd : Disjoint (Φ '' ball 0 1) A) (s : ℝ) {y : X} (hy : y ∈ A) : shellPush Φ s y = y := by
  by_cases h : y ∈ Φ '' unitShell E
  · obtain ⟨v, hv, rfl⟩ := h
    rw [shellPush_map hs hinj hd s hv, radialPush_of_norm_eq_one s
      (norm_eq_one_of_mem_of_map_mem hd (unitShell_subset_closedBall hv) hy)]
  · rw [shellPush, dif_neg h]

/-- The push at time `0` is the identity. -/
theorem shellPush_zero (hs : MapsTo Φ (sphere 0 1) A) (hinj : InjOn Φ (ball 0 1))
    (hd : Disjoint (Φ '' ball 0 1) A) (y : X) : shellPush Φ 0 y = y := by
  by_cases h : y ∈ Φ '' unitShell E
  · obtain ⟨v, hv, rfl⟩ := h
    rw [shellPush_map hs hinj hd 0 hv, radialPush_zero]
  · rw [shellPush, dif_neg h]

variable [TopologicalSpace X] [ProperSpace E] [T2Space X]

/-- The push is jointly continuous on the image of the shell. -/
theorem continuousOn_shellPush (hΦ : ContinuousOn Φ (closedBall 0 1))
    (hs : MapsTo Φ (sphere 0 1) A) (hinj : InjOn Φ (ball 0 1))
    (hd : Disjoint (Φ '' ball 0 1) A) :
    ContinuousOn (fun p : I × X => shellPush Φ p.1 p.2) {p | p.2 ∈ Φ '' unitShell E} := by
  have : CompactSpace (unitShell E) := isCompact_iff_compactSpace.mp isCompact_unitShell
  let Q : I × unitShell E → I × X := fun p => (p.1, Φ p.2)
  have hQ : Continuous Q :=
    continuous_fst.prodMk
      ((hΦ.mono unitShell_subset_closedBall).comp_continuous
        (continuous_subtype_val.comp continuous_snd) fun p => p.2.2)
  have hrange : range Q = {p : I × X | p.2 ∈ Φ '' unitShell E} := by
    ext p
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z.2, z.2.2, rfl⟩
    · rintro ⟨v, hv, hpv⟩
      exact ⟨(p.1, ⟨v, hv⟩), Prod.ext rfl hpv⟩
  rw [← hrange]
  refine continuousOn_range_of_continuous_comp hQ ?_
  have heq : (fun p : I × X => shellPush Φ p.1 p.2) ∘ Q =
      fun p : I × unitShell E => Φ (radialPush (p.1 : ℝ) (p.2 : E)) := by
    funext p
    exact shellPush_map hs hinj hd _ p.2.2
  rw [heq]
  refine hΦ.comp_continuous ?_ fun p =>
    unitShell_subset_closedBall (radialPush_mem_unitShell p.1.2 p.2.2)
  exact continuousOn_radialPush.comp_continuous
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)) fun p => ne_zero_of_mem_unitShell p.2.2


/-- **Attaching a cell, points of the old set.**  If the loops of the closed set `A` are locally
null-homotopic and a cell is attached to `A` by the characteristic map `Φ`, then every point of
`A` has a neighbourhood whose loops inside `A ∪ Φ(closed ball)` are null-homotopic: the
neighbourhood in `A` is thickened radially into the cell, and a loop is pushed back to `A`. -/
theorem HasSmallNullLoops.exists_isOpen_of_mem (hA : IsClosed A)
    (hΦ : ContinuousOn Φ (closedBall 0 1)) (hs : MapsTo Φ (sphere 0 1) A)
    (hinj : InjOn Φ (ball 0 1)) (hd : Disjoint (Φ '' ball 0 1) A) (h : HasSmallNullLoops A)
    {x : X} (hx : x ∈ A) :
    ∃ O : Set X, IsOpen O ∧ x ∈ O ∧ ∀ γ : Path x x,
      (∀ t, γ t ∈ (A ∪ Φ '' closedBall 0 1) ∩ O) → γ.Homotopic (Path.refl x) := by
  obtain ⟨O, hO, hxO, hnull⟩ := h x hx
  have hnorm : ∀ v ∈ unitShell E, ‖‖v‖⁻¹ • v‖ = 1 := fun v hv => by
    rw [norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (ne_zero_of_mem_unitShell hv))]
  set g : E → X := fun v => Φ (‖v‖⁻¹ • v) with hg
  have hgS : ContinuousOn g (unitShell E) := by
    refine hΦ.comp ?_ fun v hv => mem_closedBall_zero_iff.mpr (hnorm v hv).le
    exact (continuous_norm.continuousOn.inv₀ fun v hv =>
      norm_ne_zero_iff.mpr (ne_zero_of_mem_unitShell hv)).smul continuousOn_id
  set K : Set E := {v | ‖v‖ ≤ 1 / 2} ∪ (unitShell E ∩ g ⁻¹' Oᶜ) with hK
  have hKclosed : IsClosed K :=
    (isClosed_le continuous_norm continuous_const).union
      (hgS.preimage_isClosed_of_isClosed isClosed_unitShell hO.isClosed_compl)
  have hKsub : K ⊆ closedBall 0 1 := by
    rintro v (hv | hv)
    · exact mem_closedBall_zero_iff.mpr (le_trans hv (by norm_num))
    · exact unitShell_subset_closedBall hv.1
  have hKc : IsCompact K := (isCompact_closedBall (0 : E) 1).of_isClosed_subset hKclosed hKsub
  have hΦK : IsClosed (Φ '' K) := (hKc.image_of_continuousOn (hΦ.mono hKsub)).isClosed
  refine ⟨(A ∩ Oᶜ ∪ Φ '' K)ᶜ, ((hA.inter hO.isClosed_compl).union hΦK).isOpen_compl, ?_, ?_⟩
  · rintro (⟨-, hxO'⟩ | ⟨v, hv, hvx⟩)
    · exact hxO' hxO
    · have h1 : ‖v‖ = 1 := norm_eq_one_of_mem_of_map_mem hd (hKsub hv) (hvx ▸ hx)
      rcases hv with hv | hv
      · have hv' : ‖v‖ ≤ 1 / 2 := hv
        rw [h1] at hv'
        norm_num at hv'
      · apply hv.2
        change Φ (‖v‖⁻¹ • v) ∈ O
        rw [h1, inv_one, one_smul, hvx]
        exact hxO
  · intro γ hγ
    have hγ' : ∀ t, γ t ∈ A ∩ O ∨ ∃ v ∈ unitShell E, g v ∈ O ∧ Φ v = γ t := by
      intro t
      obtain ⟨hAB, hO'⟩ := hγ t
      rcases hAB with hA' | ⟨v, hv, hvt⟩
      · refine Or.inl ⟨hA', ?_⟩
        by_contra hno
        exact hO' (Or.inl ⟨hA', hno⟩)
      · have hvK : v ∉ K := fun hvK => hO' (Or.inr ⟨v, hvK, hvt⟩)
        have h12 : 1 / 2 < ‖v‖ := by
          by_contra hle
          exact hvK (Or.inl (not_lt.mp hle))
        have hvS : v ∈ unitShell E := ⟨h12.le, mem_closedBall_zero_iff.mp hv⟩
        refine Or.inr ⟨v, hvS, ?_, hvt⟩
        by_contra hno
        exact hvK (Or.inr ⟨hvS, hno⟩)
    let G : I × I → X := fun p => shellPush Φ p.1 (γ p.2)
    have hC₁ : IsClosed {p : I × I | γ p.2 ∈ A} :=
      hA.preimage (γ.continuous.comp continuous_snd)
    have hC₂ : IsClosed {p : I × I | γ p.2 ∈ Φ '' unitShell E} :=
      (isCompact_unitShell.image_of_continuousOn
        (hΦ.mono unitShell_subset_closedBall)).isClosed.preimage
        (γ.continuous.comp continuous_snd)
    have hG₁ : ContinuousOn G {p : I × I | γ p.2 ∈ A} :=
      (γ.continuous.comp continuous_snd).continuousOn.congr
        fun p hp => shellPush_of_mem hs hinj hd _ hp
    have hG₂ : ContinuousOn G {p : I × I | γ p.2 ∈ Φ '' unitShell E} :=
      (continuousOn_shellPush hΦ hs hinj hd).comp
        (continuous_fst.prodMk (γ.continuous.comp continuous_snd)).continuousOn fun p hp => hp
    have hGc : Continuous G := by
      rw [← continuousOn_univ]
      have hcov : {p : I × I | γ p.2 ∈ A} ∪ {p : I × I | γ p.2 ∈ Φ '' unitShell E} = univ := by
        ext p
        simp only [mem_union, mem_ofPred_eq, mem_univ, iff_true]
        rcases hγ' p.2 with h | ⟨v, hv, -, hvt⟩
        · exact Or.inl h.1
        · exact Or.inr ⟨v, hv, hvt⟩
      rw [← hcov]
      exact hG₁.union_of_isClosed hG₂ hC₁ hC₂
    have hx0 : ∀ s : I, G (s, 0) = x := fun s => by
      change shellPush Φ s (γ 0) = x
      rw [γ.source]
      exact shellPush_of_mem hs hinj hd _ hx
    have hx1 : ∀ s : I, G (s, 1) = x := fun s => by
      change shellPush Φ s (γ 1) = x
      rw [γ.target]
      exact shellPush_of_mem hs hinj hd _ hx
    let γ₁ : Path x x :=
      { toFun := fun t => G (1, t)
        continuous_toFun := hGc.comp (continuous_const.prodMk continuous_id)
        source' := hx0 1
        target' := hx1 1 }
    have hγ₁ : ∀ t, γ₁ t ∈ A ∩ O := by
      intro t
      change shellPush Φ ((1 : I) : ℝ) (γ t) ∈ A ∩ O
      rcases hγ' t with h | ⟨v, hv, hgv, hvt⟩
      · rw [shellPush_of_mem hs hinj hd _ h.1]
        exact h
      · rw [← hvt, shellPush_map hs hinj hd _ hv, Icc.coe_one, radialPush_one]
        exact ⟨hs (mem_sphere_zero_iff_norm.mpr (hnorm v hv)), hgv⟩
    have hhom : γ.Homotopic γ₁ :=
      ⟨{ toFun := G
         continuous_toFun := hGc
         map_zero_left := fun t => by
           change shellPush Φ ((0 : I) : ℝ) (γ t) = γ t
           rw [Icc.coe_zero, shellPush_zero hs hinj hd]
         map_one_left := fun t => rfl
         prop' := by
           rintro s t (rfl | rfl)
           · exact (hx0 s).trans γ.source.symm
           · exact (hx1 s).trans γ.target.symm }⟩
    exact hhom.trans (hnull γ₁ hγ₁)


/-- **Attaching a cell, points of the open cell.**  A point of the open cell has a neighbourhood
whose loops inside `A ∪ Φ(closed ball)` are null-homotopic: the image of a small round ball, in
which loops contract along straight lines. -/
theorem exists_isOpen_of_mem_image_ball (hA : IsClosed A)
    (hΦ : ContinuousOn Φ (closedBall 0 1)) (hs : MapsTo Φ (sphere 0 1) A)
    (hinj : InjOn Φ (ball 0 1)) (hd : Disjoint (Φ '' ball 0 1) A)
    {v₀ : E} (hv₀ : v₀ ∈ ball (0 : E) 1) :
    ∃ O : Set X, IsOpen O ∧ Φ v₀ ∈ O ∧ ∀ γ : Path (Φ v₀) (Φ v₀),
      (∀ t, γ t ∈ (A ∪ Φ '' closedBall 0 1) ∩ O) → γ.Homotopic (Path.refl (Φ v₀)) := by
  have hv₀' : ‖v₀‖ < 1 := mem_ball_zero_iff.mp hv₀
  set r : ℝ := (1 - ‖v₀‖) / 2 with hr
  have hr0 : 0 < r := by
    rw [hr]
    linarith
  have hBsub : closedBall v₀ r ⊆ ball (0 : E) 1 := by
    intro v hv
    rw [mem_ball_zero_iff]
    have h1 : ‖v‖ ≤ ‖v₀‖ + ‖v - v₀‖ := by
      simpa using norm_add_le v₀ (v - v₀)
    have h2 : ‖v - v₀‖ ≤ r := by
      simpa [dist_eq_norm] using hv
    linarith
  have hBsub' : closedBall v₀ r ⊆ closedBall (0 : E) 1 := hBsub.trans ball_subset_closedBall
  set K : Set E := closedBall 0 1 \ ball v₀ r with hK
  have hKc : IsCompact K := (isCompact_closedBall (0 : E) 1).diff isOpen_ball
  have hΦK : IsClosed (Φ '' K) := (hKc.image_of_continuousOn (hΦ.mono sdiff_subset)).isClosed
  refine ⟨(A ∪ Φ '' K)ᶜ, (hA.union hΦK).isOpen_compl, ?_, ?_⟩
  · rintro (hxA | ⟨w, hw, hwv⟩)
    · exact Set.disjoint_left.mp hd ⟨v₀, hv₀, rfl⟩ hxA
    · rw [eq_of_map_eq_of_mem_ball hs hinj hd hv₀ hw.1 hwv] at hw
      exact hw.2 (mem_ball_self hr0)
  · intro γ hγ
    have : CompactSpace (closedBall v₀ r) :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall v₀ r)
    let Ψ : closedBall v₀ r → X := fun w => Φ w
    have hcont : Continuous Ψ :=
      (hΦ.mono hBsub').comp_continuous continuous_subtype_val fun p => p.2
    have hinj' : Function.Injective Ψ := fun w w' hww' =>
      Subtype.ext (hinj (hBsub w.2) (hBsub w'.2) hww')
    have hemb : IsClosedEmbedding Ψ := hcont.isClosedEmbedding hinj'
    have hlift : ∀ t, ∃ w : closedBall v₀ r, Ψ w = γ t := by
      intro t
      obtain ⟨hAB, hO'⟩ := hγ t
      rcases hAB with hA' | ⟨w, hw, hwt⟩
      · exact (hO' (Or.inl hA')).elim
      · have hwK : w ∉ K := fun hwK => hO' (Or.inr ⟨w, hwK, hwt⟩)
        have hwb : w ∈ ball v₀ r := by
          by_contra hno
          exact hwK ⟨hw, hno⟩
        exact ⟨⟨w, ball_subset_closedBall hwb⟩, hwt⟩
    choose γ' hγ' using hlift
    have hγ'c : Continuous γ' := by
      rw [hemb.isInducing.continuous_iff]
      have : Ψ ∘ γ' = γ := funext hγ'
      rw [this]
      exact γ.continuous
    have hγ'0 : ∀ t, γ t = Φ v₀ → (γ' t : E) = v₀ := fun t ht =>
      hinj (hBsub (γ' t).2) hv₀ ((hγ' t).trans ht)
    have hmem : ∀ p : I × I, (1 - (p.1 : ℝ)) • (γ' p.2 : E) + (p.1 : ℝ) • v₀ ∈ closedBall v₀ r :=
      fun p => convex_closedBall v₀ r (γ' p.2).2 (mem_closedBall_self hr0.le)
        (by unit_interval) (by unit_interval) (by ring)
    refine ⟨{ toFun := fun p => Φ ((1 - (p.1 : ℝ)) • (γ' p.2 : E) + (p.1 : ℝ) • v₀)
              continuous_toFun := ?_
              map_zero_left := ?_
              map_one_left := ?_
              prop' := ?_ }⟩
    · refine hΦ.comp_continuous ?_ fun p => hBsub' (hmem p)
      have h₀ : Continuous fun p : I × I => (p.1 : ℝ) :=
        continuous_subtype_val.comp continuous_fst
      have h₁ : Continuous fun p : I × I => (γ' p.2 : E) :=
        continuous_subtype_val.comp (hγ'c.comp continuous_snd)
      exact ((continuous_const.sub h₀).smul h₁).add (h₀.smul continuous_const)
    · intro t
      simpa using hγ' t
    · intro t
      simp
    · rintro s t (rfl | rfl)
      · have h0 := hγ'0 0 γ.source
        simp only [ContinuousMap.coe_mk, Path.coe_toContinuousMap]
        rw [h0, ← add_smul, sub_add_cancel, one_smul, γ.source]
      · have h1 := hγ'0 1 γ.target
        simp only [ContinuousMap.coe_mk, Path.coe_toContinuousMap]
        rw [h1, ← add_smul, sub_add_cancel, one_smul, γ.target]

/-- **Attaching a cell.**  Let `A` be a closed set of the Hausdorff space `X` and `Φ` a map that
is continuous on the closed unit ball of a proper normed space, maps the unit sphere into `A`
and is injective on the open ball, with image disjoint from `A`.  If the loops of `A` are
locally null-homotopic in `X`, so are the loops of `A ∪ Φ(closed ball)`. -/
theorem HasSmallNullLoops.union_image_closedBall (hA : IsClosed A)
    (hΦ : ContinuousOn Φ (closedBall 0 1)) (hs : MapsTo Φ (sphere 0 1) A)
    (hinj : InjOn Φ (ball 0 1)) (hd : Disjoint (Φ '' ball 0 1) A) (h : HasSmallNullLoops A) :
    HasSmallNullLoops (A ∪ Φ '' closedBall 0 1) := by
  rintro x (hx | ⟨v, hv, rfl⟩)
  · exact h.exists_isOpen_of_mem hA hΦ hs hinj hd hx
  · by_cases hvA : Φ v ∈ A
    · exact h.exists_isOpen_of_mem hA hΦ hs hinj hd hvA
    · refine exists_isOpen_of_mem_image_ball hA hΦ hs hinj hd ?_
      rw [mem_ball_zero_iff]
      refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp hv) fun h1 => ?_
      exact hvA (hs (mem_sphere_zero_iff_norm.mpr h1))

end Attach

end Topology

namespace Topology.CWComplex

open RelCWComplex

variable {X : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]

/-- Attaching finitely many `n`-cells to the skeleton below dimension `n` of a CW complex keeps
the loops locally null-homotopic. -/
theorem hasSmallNullLoops_skeletonLT_union (n : ℕ)
    (h : HasSmallNullLoops (skeletonLT (univ : Set X) n : Set X))
    (s : Finset (cell (univ : Set X) n)) :
    HasSmallNullLoops ((skeletonLT (univ : Set X) n : Set X) ∪ ⋃ i ∈ s, closedCell n i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h
  | insert i s his ih =>
    have hA : IsClosed ((skeletonLT (univ : Set X) n : Set X) ∪ ⋃ j ∈ s, closedCell n j) :=
      (skeletonLT (univ : Set X) n).closed.union
        (s.finite_toSet.isClosed_biUnion fun j _ => isClosed_closedCell)
    have hs : MapsTo (map (C := (univ : Set X)) n i) (sphere 0 1)
        ((skeletonLT (univ : Set X) n : Set X) ∪ ⋃ j ∈ s, closedCell n j) := fun v hv =>
      Or.inl (cellFrontier_subset_skeletonLT n i (mem_image_of_mem _ hv))
    have hinj : InjOn (map (C := (univ : Set X)) n i) (ball 0 1) := by
      have := (map (C := (univ : Set X)) n i).injOn
      rwa [source_eq] at this
    have hd : Disjoint (map (C := (univ : Set X)) n i '' ball 0 1)
        ((skeletonLT (univ : Set X) n : Set X) ∪ ⋃ j ∈ s, closedCell n j) := by
      have h0 : Disjoint (openCell n i) (skeletonLT (univ : Set X) n : Set X) :=
        (disjoint_skeletonLT_openCell le_rfl).symm
      rw [disjoint_union_right, disjoint_iUnion₂_right]
      refine ⟨h0, fun j hj => ?_⟩
      rw [← cellFrontier_union_openCell_eq_closedCell, disjoint_union_right]
      refine ⟨h0.mono_right (cellFrontier_subset_skeletonLT n j), disjoint_openCell_of_ne ?_⟩
      intro heq
      obtain rfl : i = j := eq_of_heq (Sigma.mk.inj heq).2
      exact his hj
    have key := ih.union_image_closedBall hA (continuousOn n i) hs hinj hd
    rw [Finset.set_biUnion_insert]
    have hset : (skeletonLT (univ : Set X) n : Set X) ∪
        (closedCell n i ∪ ⋃ j ∈ s, closedCell n j) =
        (skeletonLT (univ : Set X) n : Set X) ∪ (⋃ j ∈ s, closedCell n j) ∪
          map (C := (univ : Set X)) n i '' closedBall 0 1 := by
      rw [closedCell, union_comm (map n i '' closedBall 0 1), union_assoc]
    rw [hset]
    exact key

/-- The loops of every skeleton of a CW complex of finite type are locally null-homotopic. -/
theorem hasSmallNullLoops_skeletonLT [FiniteType (univ : Set X)] (n : ℕ) :
    HasSmallNullLoops (skeletonLT (univ : Set X) n : Set X) := by
  induction n with
  | zero =>
    have h0 : (skeletonLT (univ : Set X) ((0 : ℕ) : ℕ∞) : Set X) = ∅ := by
      rw [Nat.cast_zero]
      exact CWComplex.skeletonLT_zero_eq_empty
    rw [h0]
    exact hasSmallNullLoops_empty
  | succ n ih =>
    have := FiniteType.finite_cell (C := (univ : Set X)) (D := ∅) n
    cases nonempty_fintype (cell (univ : Set X) n)
    have h := hasSmallNullLoops_skeletonLT_union n ih
      (Finset.univ : Finset (cell (univ : Set X) n))
    have heq : (skeletonLT (univ : Set X) n : Set X) ∪
        ⋃ i ∈ (Finset.univ : Finset (cell (univ : Set X) n)), closedCell n i =
        skeletonLT (univ : Set X) ((n + 1 : ℕ) : ℕ∞) := by
      simp only [Finset.mem_univ, iUnion_true]
      rw [skeletonLT_union_iUnion_closedCell_eq_skeletonLT_succ, Nat.cast_succ]
    rwa [heq] at h

/-- The loops of a finite CW complex are locally null-homotopic. -/
theorem hasSmallNullLoops_univ [Finite (univ : Set X)] : HasSmallNullLoops (univ : Set X) := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (FiniteDimensional.eventually_isEmpty_cell (C := (univ : Set X)) (D := ∅))
  have h := hasSmallNullLoops_skeletonLT (X := X) N
  have heq : (skeletonLT (univ : Set X) N : Set X) = univ := by
    refine eq_univ_of_forall fun x => ?_
    have hx : x ∈ (univ : Set X) := mem_univ x
    rw [← CWComplex.iUnion_openCell_eq_complex (C := (univ : Set X))] at hx
    simp only [mem_iUnion] at hx
    obtain ⟨m, j, hxj⟩ := hx
    have hm : m < N := by
      by_contra hle
      exact (hN m (not_lt.mp hle)).false j
    exact skeletonLT_mono (by exact_mod_cast Nat.succ_le_of_lt hm)
      (openCell_subset_skeletonLT m j hxj)
  rwa [heq] at h

/-- **A finite CW complex is semilocally simply connected**: every point has a neighbourhood in
which any two paths with the same end points are homotopic in the whole complex. -/
theorem semilocallySimplyConnected [Finite (univ : Set X)] : SemilocallySimplyConnected X := by
  have := locallyPathConnectedSpace X
  refine SemilocallySimplyConnected.of_loops fun x => ?_
  obtain ⟨O, hO, hxO, h⟩ := hasSmallNullLoops_univ x (mem_univ x)
  exact ⟨O, hO.mem_nhds hxO, fun γ hγ => h γ fun t => ⟨mem_univ _, hγ t⟩⟩

omit [T2Space X] in
/-- A finite CW complex is compact: it is the union of its finitely many closed cells. -/
theorem compactSpace [Finite (univ : Set X)] : CompactSpace X := by
  have := finite_cells_of_finite (C := (univ : Set X)) (D := ∅)
  have h : (univ : Set X) = ⋃ c : Σ n, cell (univ : Set X) n, closedCell c.1 c.2 := by
    rw [iUnion_sigma]
    exact (CWComplex.union (C := (univ : Set X))).symm
  rw [← isCompact_univ_iff, h]
  exact isCompact_iUnion fun c => isCompact_closedCell

/-- The fundamental group of a finite connected CW complex is finitely generated. -/
theorem fundamentalGroup_fg [Finite (univ : Set X)] [ConnectedSpace X] (x : X) :
    Group.FG (FundamentalGroup X x) := by
  have := locallyPathConnectedSpace X
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  have := compactSpace (X := X)
  exact (semilocallySimplyConnected (X := X)).fundamentalGroup_fg x

/-- The first integral homology group of a finite connected CW complex is finitely generated:
every class is the class of a loop. -/
theorem homology_one_fg [Finite (univ : Set X)] [ConnectedSpace X] :
    AddGroup.FG (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) := by
  have := locallyPathConnectedSpace X
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  have := fundamentalGroup_fg x
  exact AddGroup.fg_of_surjective
    (Hurewicz.loopClass_surjective (ULift.moduleEquiv : ULift.{u} ℤ ≃ₗ[ℤ] ℤ) x)

end Topology.CWComplex
