/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.Skeleton

/-!
# Splittings of disjoint unions

Splittings of two curves over a pointed space give one of their disjoint union.  Its loops are the
images of those of the two pieces, which run along the orientation because the inclusions preserve
it.

## Main results

* `ComplementaryLemmas.SplittingUnion.isForward_comp`: an orientation preserving map between curves
  keeps the direction of a motion.
* `ComplementaryLemmas.SplittingUnion.union`: the splitting of a disjoint union.
-/

open Filter HQFT Set Topology
open scoped Manifold ContDiff

universe u v

noncomputable section

namespace ComplementaryLemmas.SplittingUnion

/-- A motion on an oriented curve goes along the orientation just after the time `s`. -/
def IsForward (M : PointedClosedManifold.{u} 1) (ℓ : unitInterval → M.M) (s : unitInterval) :
    Prop :=
  ∀ᶠ s' in 𝓝[>] s, 0 < (((M.orientation.sign (ℓ s) : ℤˣ) : ℤ) : ℝ) *
    (extChartAt (𝓡 1) (ℓ s) (ℓ s') 0 - extChartAt (𝓡 1) (ℓ s) (ℓ s) 0)

/-- A linear endomorphism of the line is the multiplication by its determinant. -/
theorem apply_zero_eq (A : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))
    (w : EuclideanSpace ℝ (Fin 1)) : A w 0 = LinearMap.det A.toLinearMap * w 0 := by
  have hw : w = w 0 • EuclideanSpace.single 0 1 := by
    ext i
    fin_cases i
    simp
  have hd : LinearMap.det A.toLinearMap = A (EuclideanSpace.single 0 1) 0 := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis, Matrix.det_unique,
      LinearMap.toMatrix_apply]
    simp
  conv_lhs => rw [hw]
  rw [map_smul, hd, PiLp.smul_apply, smul_eq_mul, mul_comm]

/-- An orientation preserving map between curves keeps the direction of a motion. -/
theorem isForward_comp {M P : PointedClosedManifold.{u} 1} {f : M.M → P.M}
    (hf : IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ f) (ho : M.orientation.IsPreserving P.orientation f)
    {ℓ : unitInterval → M.M} (hℓ : Continuous ℓ) {s : unitInterval} (h : IsForward M ℓ s) :
    IsForward P (f ∘ ℓ) s := by
  have hd : HasMFDerivAt (𝓡 1) (𝓡 1) f (ℓ s) (mfderiv (𝓡 1) (𝓡 1) f (ℓ s)) :=
    ((hf (ℓ s)).mdifferentiableAt (by decide)).hasMFDerivAt
  set A : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    mfderiv (𝓡 1) (𝓡 1) f (ℓ s) with hA
  have hT : HasFDerivAt (writtenInExtChartAt (𝓡 1) (𝓡 1) (ℓ s) f) A
      (extChartAt (𝓡 1) (ℓ s) (ℓ s)) := by
    have h2 : HasFDerivWithinAt (writtenInExtChartAt (𝓡 1) (𝓡 1) (ℓ s) f) A (range (𝓡 1))
        (extChartAt (𝓡 1) (ℓ s) (ℓ s)) := hd.2
    rwa [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ] at h2
  have hg : Tendsto (fun s' => extChartAt (𝓡 1) (ℓ s) (ℓ s')) (𝓝[>] s)
      (𝓝 (extChartAt (𝓡 1) (ℓ s) (ℓ s))) :=
    ((continuousAt_extChartAt (I := 𝓡 1) (ℓ s)).tendsto.comp hℓ.continuousAt).mono_left
      nhdsWithin_le_nhds
  have hpos := ho (ℓ s)
  set d : ℝ := LinearMap.det A.toLinearMap with hdet
  have hpos' : 0 < (((M.orientation.sign (ℓ s) * P.orientation.sign (f (ℓ s)) : ℤˣ) : ℤ) : ℝ) * d :=
    hpos
  have hd0 : d ≠ 0 := fun h0 => by rw [h0, mul_zero] at hpos'; exact lt_irrefl _ hpos'
  have hsmall := hg.eventually (hT.isLittleO.bound (half_pos (abs_pos.2 hd0)))
  have hsrc : ∀ᶠ s' in 𝓝[>] s, ℓ s' ∈ (extChartAt (𝓡 1) (ℓ s)).source :=
    nhdsWithin_le_nhds (hℓ.continuousAt.eventually (extChartAt_source_mem_nhds (ℓ s)))
  filter_upwards [h, hsmall, hsrc] with s' h₁ h₂ h₃
  have e₁ : ∀ {r}, ℓ r ∈ (extChartAt (𝓡 1) (ℓ s)).source →
      writtenInExtChartAt (𝓡 1) (𝓡 1) (ℓ s) f (extChartAt (𝓡 1) (ℓ s) (ℓ r)) =
        extChartAt (𝓡 1) (f (ℓ s)) (f (ℓ r)) := fun {r} hr => by
    simp only [writtenInExtChartAt, Function.comp_apply]
    rw [(extChartAt (𝓡 1) (ℓ s)).left_inv hr]
  rw [e₁ h₃, e₁ (mem_extChartAt_source (ℓ s))] at h₂
  set a : EuclideanSpace ℝ (Fin 1) := extChartAt (𝓡 1) (ℓ s) (ℓ s') - extChartAt (𝓡 1) (ℓ s) (ℓ s)
  set b : EuclideanSpace ℝ (Fin 1) :=
    extChartAt (𝓡 1) (f (ℓ s)) (f (ℓ s')) - extChartAt (𝓡 1) (f (ℓ s)) (f (ℓ s))
  have h₄ : |b 0 - d * a 0| ≤ |d| / 2 * |a 0| := by
    have hn := (PiLp.norm_apply_le (b - A a) 0).trans h₂
    have ha : ‖a‖ = |a 0| := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
    rwa [PiLp.sub_apply, apply_zero_eq, Real.norm_eq_abs, ha] at hn
  change 0 < (((M.orientation.sign (ℓ s) : ℤˣ) : ℤ) : ℝ) * a 0 at h₁
  change 0 < (((P.orientation.sign (f (ℓ s)) : ℤˣ) : ℤ) : ℝ) * b 0
  have key : ∀ σ τ : ℤˣ, 0 < (((σ * τ : ℤˣ) : ℤ) : ℝ) * d → 0 < ((σ : ℤ) : ℝ) * a 0 →
      0 < ((τ : ℤ) : ℝ) * b 0 := by
    intro σ τ h h'
    have hp := mul_pos h h'
    rw [div_mul_eq_mul_div, ← abs_mul, abs_le] at h₄
    rcases Int.units_eq_one_or σ with rfl | rfl <;> rcases Int.units_eq_one_or τ with rfl | rfl <;>
      norm_num at hp ⊢ <;> rcases abs_cases (d * a 0) with ⟨hd, _⟩ | ⟨hd, _⟩ <;> rw [hd] at h₄ <;>
      linarith [h₄.1, h₄.2]
  exact key _ _ hpos' h₁

variable {X : Type v} [TopologicalSpace X] {x : X}

/-- Points `pt` with elements `lab` split the component of the base point `b` of `M`. -/
def IsSplitAt (M : XManifold.{u} X x 1) {b : M.M} (hb : b ∈ M.basepoints) {n : ℕ} (pt : Fin n → M.M)
    (lab : Fin n → (FundamentalGroup X x)ᵐᵒᵖ) : Prop :=
  ∃ (ℓ : Path b b) (t : Fin n → unitInterval), InjOn ℓ (Iio 1) ∧
    range ℓ = connectedComponent b ∧
    (∀ s : unitInterval, 0 < s → s < 1 → IsForward M.toPointedClosedManifold ℓ s) ∧
    StrictMono t ∧ (∀ i, 0 < t i ∧ t i < 1 ∧ ℓ (t i) = pt i) ∧
    (List.ofFn lab).prod = .op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((ℓ.map M.charMap.continuous).cast (M.charMap_basepoint b hb).symm
        (M.charMap_basepoint b hb).symm)))

/-- An injective local homeomorphism with closed range maps components onto components. -/
theorem image_connectedComponent {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {f : Y → Z}
    (hf : IsLocalHomeomorph f) (hi : Function.Injective f) (hr : IsClosed (range f)) (y : Y) :
    f '' connectedComponent y = connectedComponent (f y) := by
  refine Subset.antisymm (hf.continuous.image_connectedComponent_subset y) fun z hz => ?_
  have hsub : connectedComponent (f y) ⊆ range f :=
    IsClopen.connectedComponent_subset ⟨hr, hf.isOpenMap.isOpen_range⟩ ⟨y, rfl⟩
  obtain ⟨w, rfl⟩ := hsub hz
  exact ⟨w, (isPreconnected_connectedComponent.preimage_of_isOpenMap hi hf.isOpenMap
    hsub).subset_connectedComponent mem_connectedComponent hz, rfl⟩

/-- The image of split points under the inclusion of a piece are split points. -/
theorem IsSplitAt.map {M P : XManifold.{u} X x 1} {f : M.M → P.M}
    (hf : IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ f) (hi : Function.Injective f)
    (ho : M.orientation.IsPreserving P.orientation f) (hr : IsClosed (range f))
    (hc : ∀ m, P.charMap (f m) = M.charMap m) {b : M.M} {hb : b ∈ M.basepoints}
    (hb' : f b ∈ P.basepoints) {n : ℕ} {pt : Fin n → M.M}
    {lab : Fin n → (FundamentalGroup X x)ᵐᵒᵖ} (h : IsSplitAt M hb pt lab) :
    IsSplitAt P hb' (f ∘ pt) lab := by
  obtain ⟨ℓ, t, h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  have hcont := hf.isLocalHomeomorph.continuous
  refine ⟨ℓ.map hcont, t, ?_, ?_, fun s h0 h1 => ?_, h₄, fun i => ⟨(h₅ i).1, (h₅ i).2.1, ?_⟩,
    h₆.trans ?_⟩
  · exact fun a ha c hc h => h₁ ha hc (hi h)
  · rw [← image_connectedComponent hf.isLocalHomeomorph hi hr, ← h₂]
    exact range_comp f ℓ
  · exact isForward_comp hf ho ℓ.continuous (h₃ s h0 h1)
  · exact congrArg f (h₅ i).2.2
  · refine congrArg (fun γ => MulOpposite.op (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk γ))) (Path.ext (funext fun s => ?_))
    exact (hc _).symm

/-- The base points of a disjoint union are those of its pieces. -/
def basepointEquiv {M N P : XManifold.{u} X x 1} (D : M.DisjointUnion N P) :
    M.basepoints ⊕ N.basepoints ≃ P.basepoints :=
  Equiv.ofBijective
    (Sum.elim (fun b => ⟨D.i b, D.basepoints.ge (.inl ⟨b, b.2, rfl⟩)⟩)
      fun b => ⟨D.j b, D.basepoints.ge (.inr ⟨b, b.2, rfl⟩)⟩) <| by
    have hd : ∀ m n, D.i m ≠ D.j n := fun m n h =>
      Set.disjoint_left.1 D.isCompl_range.disjoint ⟨m, rfl⟩ ⟨n, h.symm⟩
    refine ⟨?_, fun ⟨b, hb⟩ => ?_⟩
    · rintro (a | a) (b | b) h
      · exact congrArg Sum.inl (Subtype.ext (D.injective_i (congrArg Subtype.val h)))
      · exact (hd _ _ (congrArg Subtype.val h)).elim
      · exact (hd _ _ (congrArg Subtype.val h).symm).elim
      · exact congrArg Sum.inr (Subtype.ext (D.injective_j (congrArg Subtype.val h)))
    · obtain ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ := D.basepoints.le hb
      exacts [⟨.inl ⟨a, ha⟩, rfl⟩, ⟨.inr ⟨a, ha⟩, rfl⟩]

/-- The split points on the components of a disjoint union, with their elements. -/
def pieces {M N P : XManifold.{u} X x 1} (D : M.DisjointUnion N P) (sM : M.Splitting)
    (sN : N.Splitting) : M.basepoints ⊕ N.basepoints →
      Σ n, (Fin n → P.M) × (Fin n → (FundamentalGroup X x)ᵐᵒᵖ) :=
  Sum.elim (fun b => ⟨sM.n b, D.i ∘ sM.point b, sM.label b⟩)
    fun b => ⟨sN.n b, D.j ∘ sN.point b, sN.label b⟩

/-- The splitting of a disjoint union given by splittings of its pieces. -/
def union {M N P : XManifold.{u} X x 1} (D : M.DisjointUnion N P) (sM : M.Splitting)
    (sN : N.Splitting) : P.Splitting where
  n b := (pieces D sM sN ((basepointEquiv D).symm b)).1
  n_pos b := by
    have h : ∀ c, 0 < (pieces D sM sN c).1 := by
      rintro (c | c)
      exacts [sM.n_pos c, sN.n_pos c]
    exact h _
  point b := (pieces D sM sN ((basepointEquiv D).symm b)).2.1
  label b := (pieces D sM sN ((basepointEquiv D).symm b)).2.2
  isSplit b := by
    have hr := D.isCompl_range
    have hi : IsClosed (range D.i) := by
      rw [← hr.symm.compl_eq]
      exact D.isLocalDiffeomorph_j.isLocalHomeomorph.isOpenMap.isOpen_range.isClosed_compl
    have hj : IsClosed (range D.j) := by
      rw [← hr.compl_eq]
      exact D.isLocalDiffeomorph_i.isLocalHomeomorph.isOpenMap.isOpen_range.isClosed_compl
    have h : ∀ c, IsSplitAt P (basepointEquiv D c).2 (pieces D sM sN c).2.1
        (pieces D sM sN c).2.2 := by
      rintro (c | c)
      · exact IsSplitAt.map D.isLocalDiffeomorph_i D.injective_i D.isPreserving_i hi D.charMap_i
          (basepointEquiv D (.inl c)).2 (hb := c.2) (sM.isSplit c)
      · exact IsSplitAt.map D.isLocalDiffeomorph_j D.injective_j D.isPreserving_j hj D.charMap_j
          (basepointEquiv D (.inr c)).2 (hb := c.2) (sN.isSplit c)
    have h' := h ((basepointEquiv D).symm b)
    rw [Equiv.apply_symm_apply] at h'
    exact h'

/-- The split points of a disjoint union are those of its pieces. -/
def splitPointEquiv {M N P : XManifold.{u} X x 1} (D : M.DisjointUnion N P) (sM : M.Splitting)
    (sN : N.Splitting) : (union D sM sN).SplitPoint ≃ sM.SplitPoint ⊕ sN.SplitPoint :=
  (Equiv.sigmaCongrLeft (β := fun c => Fin (pieces D sM sN c).1) (basepointEquiv D).symm).trans
    (Equiv.sumSigmaDistrib _)

/-- A split point of a piece, with its element, in the disjoint union. -/
theorem splitPointEquiv_symm {M N P : XManifold.{u} X x 1} (D : M.DisjointUnion N P)
    (sM : M.Splitting) (sN : N.Splitting) (p : sM.SplitPoint ⊕ sN.SplitPoint) :
    ((union D sM sN).point ((splitPointEquiv D sM sN).symm p).1
        ((splitPointEquiv D sM sN).symm p).2,
      (union D sM sN).label ((splitPointEquiv D sM sN).symm p).1
        ((splitPointEquiv D sM sN).symm p).2) =
      Sum.elim (fun p => (D.i (sM.point p.1 p.2), sM.label p.1 p.2))
        (fun p => (D.j (sN.point p.1 p.2), sN.label p.1 p.2)) p := by
  obtain ⟨a, rfl⟩ := (splitPointEquiv D sM sN).surjective p
  rw [Equiv.symm_apply_apply]
  have h : ∀ c : Σ c, Fin (pieces D sM sN c).1,
      ((pieces D sM sN c.1).2.1 c.2, (pieces D sM sN c.1).2.2 c.2) =
        Sum.elim (fun p : sM.SplitPoint => (D.i (sM.point p.1 p.2), sM.label p.1 p.2))
          (fun p : sN.SplitPoint => (D.j (sN.point p.1 p.2), sN.label p.1 p.2))
          (Equiv.sumSigmaDistrib _ c) := by
    rintro ⟨c | c, i⟩ <;> rfl
  exact h ⟨(basepointEquiv D).symm a.1, a.2⟩

end ComplementaryLemmas.SplittingUnion
