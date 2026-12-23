/-
Oriented smooth structures of slices.
-/
import Canon.Geometry.Manifold.Stratified.Oriented
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Slices of an oriented smooth manifold

A subset `T` of an oriented smooth manifold that is given, in charts around its points, by the
vanishing of all but the last `j` coordinates is a smooth manifold of dimension `j`.  It is oriented
when the first coordinates of any two of these charts differ by a positive factor.

## Main definitions

* `SignedModel.resize`: the first coordinates are left out, or zeros are put in front.
* `MaximalAtlas.IsSlice`: charts that show a subset as a slice.
* `MaximalAtlas.slice`: the oriented smooth structure of a slice.

## Main result

* `MaximalAtlas.IsIsoAt.slice`: isomorphisms restrict to slices.
-/

open Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

namespace SignedModel

/-- The last `n` of `m` coordinates, with zeros in front of them if `m < n`. -/
def resize (m n : ℕ) : (Fin m → ℝ) →L[ℝ] Fin n → ℝ :=
  ContinuousLinearMap.pi fun i =>
    if h : n ≤ i + m then ContinuousLinearMap.proj ⟨i + m - n, by omega⟩ else 0

variable {m n j : ℕ}

theorem resize_apply_of_le (z : Fin m → ℝ) {i : Fin n} (h : n ≤ i + m) :
    resize m n z i = z ⟨i + m - n, by omega⟩ := by
  simp [resize, h]

theorem resize_apply_of_lt (z : Fin m → ℝ) {i : Fin n} (h : i + m < n) : resize m n z i = 0 := by
  simp [resize, h.not_ge]

theorem resize_resize (hj : j ≤ n) (y : Fin j → ℝ) : resize n j (resize j n y) = y := by
  ext i
  rw [resize_apply_of_le _ (by omega), resize_apply_of_le _ (by simp; omega)]
  exact congrArg y (Fin.ext (by simp; omega))

theorem resize_resize_of_forall {z : Fin n → ℝ} (hz : ∀ i : Fin n, i + j < n → z i = 0) :
    resize j n (resize n j z) = z := by
  ext i
  obtain h | h := lt_or_ge (i + j : ℕ) n
  · rw [resize_apply_of_lt _ h, hz i h]
  · rw [resize_apply_of_le _ h, resize_apply_of_le _ (by simp; omega)]
    exact congrArg z (Fin.ext (by simp; omega))

/-- The determinant of an endomorphism of `ℝ^n` that multiplies the first coordinates by `ν`. -/
theorem det_eq_of_forall_lt (hj : j ≤ n) {D : (Fin n → ℝ) →L[ℝ] Fin n → ℝ} {ν : ℝ}
    (h : ∀ w (i : Fin n), i + j < n → D w i = ν * w i) :
    D.det = ν ^ (n - j) * ((resize n j).comp (D.comp (resize j n))).det := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  let B := LinearMap.toMatrix' D.toLinearMap
  let C := B.submatrix (finSumFinEquiv (m := k) (n := j)) finSumFinEquiv
  have hC : C = Matrix.fromBlocks (ν • 1) 0 C.toBlocks₂₁ C.toBlocks₂₂ := by
    rw [← Matrix.fromBlocks_toBlocks C]
    congr 1
    · ext a b
      simp [C, B, Matrix.toBlocks₁₁, LinearMap.toMatrix'_apply, h, Matrix.one_apply,
        Pi.single_apply]
    · ext a b
      have hab : Fin.castAdd j a ≠ Fin.natAdd k b := fun e => by
        have := congrArg Fin.val e
        simp only [Fin.val_natAdd, Fin.val_castAdd] at this
        omega
      simp [C, B, Matrix.toBlocks₁₂, LinearMap.toMatrix'_apply, h, Pi.single_eq_of_ne hab]
  have h1 : D.det = C.det := by
    rw [Matrix.det_submatrix_equiv_self, LinearMap.det_toMatrix']
  have h2 : ((resize (k + j) j).comp (D.comp (resize j (k + j)))).det = C.toBlocks₂₂.det := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix']
    congr 1
    ext a b
    have hb : resize j (k + j) (Pi.single b 1) = Pi.single (Fin.natAdd k b) 1 := by
      ext i
      obtain hi | hi := lt_or_ge (i + j : ℕ) (k + j)
      · have hib : i ≠ Fin.natAdd k b := fun e => by
          have := congrArg Fin.val e
          simp only [Fin.val_natAdd] at this
          omega
        rw [resize_apply_of_lt _ hi, Pi.single_eq_of_ne hib]
      · rw [resize_apply_of_le _ hi]
        simp only [Pi.single_apply, Fin.ext_iff, Fin.val_natAdd]
        exact if_congr (by omega) rfl rfl
    simp only [LinearMap.toMatrix'_apply, C, B, Matrix.toBlocks₂₂, Matrix.of_apply,
      Matrix.submatrix_apply, finSumFinEquiv_apply_right, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.comp_apply, hb]
    rw [resize_apply_of_le _ (by omega)]
    exact congrArg (D _) (Fin.ext (by simp; omega))
  rw [h1, h2, hC, Matrix.det_fromBlocks_zero₁₂]
  simp

/-- The derivative of a function that is a multiple of a coordinate, at a zero of it. -/
theorem hasFDerivAt_mul_coord {ν : (Fin n → ℝ) → ℝ} {z : Fin n → ℝ} (hν : ContinuousAt ν z)
    {i : Fin n} (hz : z i = 0) : HasFDerivAt (fun w => ν w * w i)
      (ν z • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)) z := by
  rw [hasFDerivAt_iff_isLittleO]
  have h1 : (fun w => ν w - ν z) =o[𝓝 z] fun _ => (1 : ℝ) :=
    (Asymptotics.isLittleO_one_iff ℝ).2 (by simpa using hν.sub_const (ν z))
  have h2 : (fun w : Fin n → ℝ => w i) =O[𝓝 z] fun w => ‖w - z‖ :=
    Asymptotics.IsBigO.of_bound 1 (.of_forall fun w => by
      simpa [hz] using norm_le_pi_norm (w - z) i)
  refine .of_norm_right (((h1.mul_isBigO h2).congr (fun w => ?_) fun w => one_mul _))
  simp [hz]
  ring

end SignedModel

namespace MaximalAtlas

open SignedModel OrientedStratified

variable {n j : ℕ} {M : Type*} [TopologicalSpace M]

/-- In the chart `c` the set `T` is given by the vanishing of all but the last `j` coordinates. -/
def IsSliceChart (j : ℕ) (T : Set M) (c : OpenPartialHomeomorph M (SignedModel (fullSpace n))) :
    Prop :=
  ∀ y ∈ c.source, y ∈ T ↔ ∀ i : Fin n, i + j < n → ((c y).2 : Fin n → ℝ) i = 0

/-- Near `x` all but the last `j` coordinates of `c'` are those of `c` times a positive factor. -/
def IsNormalAt (j : ℕ) (c c' : M → SignedModel (fullSpace n)) (x : M) : Prop :=
  ∃ ν : M → ℝ, ContinuousAt ν x ∧ 0 < ν x ∧
    ∀ᶠ y in 𝓝 x, ∀ i : Fin n, i + j < n →
      ((c' y).2 : Fin n → ℝ) i = ν y * ((c y).2 : Fin n → ℝ) i

variable {T : Set M} {c c' : OpenPartialHomeomorph M (SignedModel (fullSpace n))}

theorem mem_of_slice (hc : IsSliceChart j T c) {p : SignedModel (fullSpace j)}
    (hp : ((p.1, ⟨resize j n p.2, trivial⟩) : SignedModel (fullSpace n)) ∈ c.target) :
    c.symm (p.1, ⟨resize j n p.2, trivial⟩) ∈ T :=
  (hc _ (c.map_target hp)).2 fun i hi => by
    rw [c.right_inv hp]
    exact resize_apply_of_lt _ hi

/-- The chart of a slice. -/
def sliceChart (hj : j ≤ n) (hc : IsSliceChart j T c) (b : T) :
    OpenPartialHomeomorph T (SignedModel (fullSpace j)) := by
  classical
  exact
  { toFun := fun y => ((c y).1, ⟨resize n j (c y).2, trivial⟩)
    invFun := fun p => if h : c.symm (p.1, ⟨resize j n p.2, trivial⟩) ∈ T then ⟨_, h⟩ else b
    source := Subtype.val ⁻¹' c.source
    target := {p | ((p.1, ⟨resize j n p.2, trivial⟩) : SignedModel (fullSpace n)) ∈ c.target}
    map_source' := fun y hy => by
      change (((c y).1, ⟨resize j n (resize n j (c y).2), trivial⟩) :
        SignedModel (fullSpace n)) ∈ c.target
      rw [show (((c y).1, ⟨resize j n (resize n j (c y).2), trivial⟩) :
        SignedModel (fullSpace n)) = c y from
        Prod.ext rfl (Subtype.ext (resize_resize_of_forall ((hc y hy).1 y.2)))]
      exact c.map_source hy
    map_target' := fun p hp => by
      have h := mem_of_slice hc hp
      simp only [dif_pos h]
      exact c.map_target hp
    left_inv' := fun y hy => by
      have h : (((c y).1, ⟨resize j n (resize n j (c y).2), trivial⟩) :
          SignedModel (fullSpace n)) = c y :=
        Prod.ext rfl (Subtype.ext (resize_resize_of_forall ((hc y hy).1 y.2)))
      ext1
      simp only [h, c.left_inv hy, y.2, dif_pos]
    right_inv' := fun p hp => by
      have h := mem_of_slice hc hp
      simp only [dif_pos h, c.right_inv hp]
      exact Prod.ext rfl (Subtype.ext (resize_resize hj _))
    open_source := c.open_source.preimage continuous_subtype_val
    open_target := c.open_target.preimage (by fun_prop)
    continuousOn_toFun := by
      have h : ContinuousOn (fun y : T => c y) (Subtype.val ⁻¹' c.source) :=
        c.continuousOn.comp continuous_subtype_val.continuousOn fun _ hy => hy
      exact h.fst.prodMk (IsInducing.subtypeVal.continuousOn_iff.2
        ((resize n j).continuous.comp_continuousOn
          (continuous_subtype_val.comp_continuousOn h.snd)))
    continuousOn_invFun := by
      refine IsInducing.subtypeVal.continuousOn_iff.2 ((c.continuousOn_symm.comp
        (f := fun p : SignedModel (fullSpace j) =>
          ((p.1, ⟨resize j n p.2, trivial⟩) : SignedModel (fullSpace n)))
        (by fun_prop) fun _ hp => hp).congr fun p hp => ?_)
      simp only [Function.comp_apply, dif_pos (mem_of_slice hc hp)] }

theorem sliceChart_source (hj : j ≤ n) (hc : IsSliceChart j T c) (b : T) :
    (sliceChart hj hc b).source = Subtype.val ⁻¹' c.source := rfl

/-- The charts of a slice: those of the manifold without their first coordinates. -/
def sliceCharts (j : ℕ) (T : Set M)
    (A : Set (OpenPartialHomeomorph M (SignedModel (fullSpace n)))) :
    Set (OpenPartialHomeomorph T (SignedModel (fullSpace j))) :=
  {d | ∃ c ∈ A, MapsTo Subtype.val d.source c.source ∧
    ∀ y ∈ d.source, d y = ((c y).1, ⟨resize n j (c y).2, trivial⟩)}

variable {a : MaximalAtlas (smoothGroupoid (fullSpace n)) M}

/-- The change from one chart of a slice to another. -/
theorem isSmoothChangeAt_slice (hj : j ≤ n) (hc : c ∈ a.charts) (hc' : c' ∈ a.charts)
    (hcT : IsSliceChart j T c) {d d' : OpenPartialHomeomorph T (SignedModel (fullSpace j))}
    (hd : MapsTo Subtype.val d.source c.source ∧
      ∀ y ∈ d.source, d y = ((c y).1, ⟨resize n j (c y).2, trivial⟩))
    (hd' : MapsTo Subtype.val d'.source c'.source ∧
      ∀ y ∈ d'.source, d' y = ((c' y).1, ⟨resize n j (c' y).2, trivial⟩))
    {p : SignedModel (fullSpace j)} (hp : p ∈ (d.symm ≫ₕ d').source)
    (h : IsNormalAt j c c' (d.symm p)) : IsSmoothChangeAt 1 (d.symm ≫ₕ d') p := by
  set x := d.symm p with hxdef
  have hx : x ∈ d.source := d.map_target hp.1
  have hxc : (x : M) ∈ c.source := hd.1 hx
  have hxc' : (x : M) ∈ c'.source := hd'.1 hp.2
  let ι : SignedModel (fullSpace j) → SignedModel (fullSpace n) :=
    fun q => (q.1, ⟨resize j n q.2, trivial⟩)
  have hι : Continuous ι := by fun_prop
  have key : ∀ q ∈ d.target, c (d.symm q) = ι q := fun q hq => by
    have h1 := hd.2 _ (d.map_target hq)
    rw [d.right_inv hq] at h1
    have h2 := resize_resize_of_forall
      ((hcT _ (hd.1 (d.map_target hq))).1 (d.symm q).2)
    exact Prod.ext (congrArg Prod.fst h1).symm (Subtype.ext (h2.symm.trans
      (congrArg (fun r : SignedModel (fullSpace j) => resize j n r.2) h1).symm))
  have hxι : c x = ι p := key p hp.1
  obtain ⟨-, g, hg, hgs, hgd⟩ := (a.compatible c hc c' hc').1 (c x)
    ⟨c.map_source hxc, by
      change c.symm (c x) ∈ c'.source
      rwa [c.left_inv hxc]⟩
  have hz : ∀ i : Fin n, i + j < n → ((c x).2 : Fin n → ℝ) i = 0 := (hcT _ hxc).1 x.2
  -- the first coordinates of `g`
  obtain ⟨ν, hν, hν0, hνc⟩ := h
  have hD : ∀ w (i : Fin n), i + j < n → fderiv ℝ g (c x).2 w i = ν x * w i := by
    intro w i hi
    let κ : (Fin n → ℝ) → M := fun z => c.symm ((c x).1, ⟨z, trivial⟩)
    have hκx : κ (c x).2 = x := c.left_inv hxc
    have hs : Continuous fun z : Fin n → ℝ =>
        (((c x).1, ⟨z, trivial⟩) : SignedModel (fullSpace n)) := by fun_prop
    have hκ : ContinuousAt κ (c x).2 :=
      ContinuousAt.comp (f := fun z : Fin n → ℝ =>
        (((c x).1, ⟨z, trivial⟩) : SignedModel (fullSpace n)))
        (c.continuousAt_symm (c.map_source hxc)) hs.continuousAt
    have h1 : HasFDerivAt (fun z => ν (κ z) * z i)
        (ν (κ (c x).2) • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)) (c x).2 :=
      hasFDerivAt_mul_coord (ContinuousAt.comp (by rwa [hκx]) hκ) (hz i hi)
    have h2 : HasFDerivAt (fun z => g z i)
        ((ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).comp (fderiv ℝ g (c x).2)) (c x).2 :=
      hasFDerivAt_pi'.1 (hgs.differentiableAt (by simp)).hasFDerivAt i
    have h3 : (fun z => g z i) =ᶠ[𝓝 ((c x).2 : Fin n → ℝ)] fun z => ν (κ z) * z i := by
      filter_upwards [hs.continuousAt.eventually hg,
        hs.continuousAt.eventually (c.open_target.mem_nhds (c.map_source hxc)),
        hκ.eventually (hκx.symm ▸ hνc)] with z hz1 hz2 hz3
      rw [← hz1.2]
      refine (hz3 i hi).trans ?_
      rw [c.right_inv hz2]
    have h4 := h2.unique (h1.congr_of_eventuallyEq h3)
    rw [hκx] at h4
    exact congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ => L w) h4
  have hfst : (c x).1 = p.1 := congrArg Prod.fst hxι
  have hsnd : ((c x).2 : Fin n → ℝ) = resize j n p.2 :=
    congrArg (fun r : SignedModel (fullSpace n) => (r.2 : Fin n → ℝ)) hxι
  have hval : ∀ q ∈ (d.symm ≫ₕ d').source, (d.symm ≫ₕ d') q =
      (((c.symm ≫ₕ c') (ι q)).1, ⟨resize n j ((c.symm ≫ₕ c') (ι q)).2, trivial⟩) := by
    intro q hq
    have h1 : c.symm (ι q) = d.symm q := by
      rw [← key q hq.1, c.left_inv (hd.1 (d.map_target hq.1))]
    rw [show (c.symm ≫ₕ c') (ι q) = c' (d.symm q) from congrArg c' h1]
    exact hd'.2 _ hq.2
  refine ⟨by simp [KeepsInterior, fullSpace], resize n j ∘ g ∘ resize j n, ?_, ?_, ?_⟩
  · rw [hxι] at hg
    filter_upwards [(d.symm ≫ₕ d').open_source.mem_nhds hp, hι.continuousAt.eventually hg]
      with q hq hq'
    rw [hval q hq, hval p hp]
    exact ⟨hq'.1, congrArg (resize n j) hq'.2⟩
  · rw [hsnd] at hgs
    exact (resize n j).contDiff.contDiffAt.comp _ (hgs.comp _ (resize j n).contDiff.contDiffAt)
  · have hdet := det_eq_of_forall_lt hj hD
    rw [hdet, hxι, mul_left_comm] at hgd
    have hF : fderiv ℝ (resize n j ∘ g ∘ resize j n) p.2 =
        (resize n j).comp ((fderiv ℝ g (c x).2).comp (resize j n)) := by
      rw [hsnd]
      rw [hsnd] at hgs
      exact ((resize n j).hasFDerivAt.comp _ ((hgs.differentiableAt (by simp)).hasFDerivAt.comp _
        (resize j n).hasFDerivAt)).fderiv
    rw [hF, hval p hp, hxι]
    exact pos_of_mul_pos_right hgd (pow_pos hν0 _).le

theorem IsNormalAt.symm {c c' : M → SignedModel (fullSpace n)} {x : M} (h : IsNormalAt j c c' x) :
    IsNormalAt j c' c x := by
  obtain ⟨ν, hν, h0, h⟩ := h
  refine ⟨fun y => (ν y)⁻¹, hν.inv₀ h0.ne', inv_pos.2 h0, ?_⟩
  filter_upwards [h, hν.eventually (lt_mem_nhds h0)] with y hy hy0 i hi
  rw [hy i hi, inv_mul_cancel_left₀ hy0.ne']

theorem slice_symm_trans_mem (hc : c ∈ a.charts) (hc' : c' ∈ a.charts) (hcT : IsSliceChart j T c)
    (hcT' : IsSliceChart j T c') (hj : T.Nonempty → j ≤ n)
    {d d' : OpenPartialHomeomorph T (SignedModel (fullSpace j))}
    (hd : MapsTo Subtype.val d.source c.source ∧
      ∀ y ∈ d.source, d y = ((c y).1, ⟨resize n j (c y).2, trivial⟩))
    (hd' : MapsTo Subtype.val d'.source c'.source ∧
      ∀ y ∈ d'.source, d' y = ((c' y).1, ⟨resize n j (c' y).2, trivial⟩))
    (h : ∀ x ∈ T, x ∈ c.source → x ∈ c'.source → IsNormalAt j c c' x) :
    d.symm ≫ₕ d' ∈ smoothGroupoid (fullSpace j) :=
  ⟨fun p hp => isSmoothChangeAt_slice (hj ⟨_, (d.symm p).2⟩) hc hc' hcT hd hd' hp
      (h _ (d.symm p).2 (hd.1 (d.map_target hp.1)) (hd'.1 hp.2)),
    fun p hp => isSmoothChangeAt_slice (hj ⟨_, (d'.symm p).2⟩) hc' hc hcT' hd' hd hp
      (h _ (d'.symm p).2 (hd.1 hp.2) (hd'.1 (d'.map_target hp.1))).symm⟩

/-- The charts `A` show `T` as a slice of dimension `j`, oriented coherently. -/
structure IsSlice (a : MaximalAtlas (smoothGroupoid (fullSpace n)) M) (j : ℕ) (T : Set M)
    (A : Set (OpenPartialHomeomorph M (SignedModel (fullSpace n)))) : Prop where
  subset : A ⊆ a.charts
  le : T.Nonempty → j ≤ n
  isSliceChart : ∀ c ∈ A, IsSliceChart j T c
  exists_mem_source : ∀ x ∈ T, ∃ c ∈ A, x ∈ c.source
  isNormalAt : ∀ c ∈ A, ∀ c' ∈ A, ∀ x ∈ T, x ∈ c.source → x ∈ c'.source → IsNormalAt j c c' x

variable {A : Set (OpenPartialHomeomorph M (SignedModel (fullSpace n)))}

/-- The oriented smooth structure of a slice. -/
def slice (h : a.IsSlice j T A) : MaximalAtlas (smoothGroupoid (fullSpace j)) T :=
  generate (sliceCharts j T A)
    (fun x => by
      obtain ⟨c, hc, hx⟩ := h.exists_mem_source x x.2
      exact ⟨sliceChart (h.le ⟨x, x.2⟩) (h.isSliceChart c hc) x,
        ⟨c, hc, fun _ hy => hy, fun _ _ => rfl⟩, hx⟩)
    fun d ⟨c, hc, hd⟩ d' ⟨c', hc', hd'⟩ =>
      slice_symm_trans_mem (h.subset hc) (h.subset hc') (h.isSliceChart c hc)
        (h.isSliceChart c' hc') h.le hd hd' (h.isNormalAt c hc c' hc')

/-- A chart of the manifold that shows `T` as a slice and is coherently oriented gives a chart of
the slice. -/
theorem mem_charts_slice (h : a.IsSlice j T A) (hc : c ∈ a.charts) (hcT : IsSliceChart j T c)
    (hn : ∀ c' ∈ A, ∀ x ∈ T, x ∈ c.source → x ∈ c'.source → IsNormalAt j c c' x)
    {d : OpenPartialHomeomorph T (SignedModel (fullSpace j))}
    (hd : MapsTo Subtype.val d.source c.source ∧
      ∀ y ∈ d.source, d y = ((c y).1, ⟨resize n j (c y).2, trivial⟩)) : d ∈ (slice h).charts :=
  fun _ ⟨c', hc', hd'⟩ => slice_symm_trans_mem hc (h.subset hc') hcT (h.isSliceChart c' hc') h.le
    hd hd' (hn c' hc')

variable {N : Type*} [TopologicalSpace N] {b : MaximalAtlas (smoothGroupoid (fullSpace n)) N}
  {T' : Set N} {A' : Set (OpenPartialHomeomorph N (SignedModel (fullSpace n)))}

/-- An isomorphism that carries one slice to another, and the first coordinates to positive
multiples of them, restricts to an isomorphism of the slices. -/
theorem IsIsoAt.slice (h : a.IsSlice j T A) (h' : b.IsSlice j T' A') {f : M → N} {x : T}
    (hf : a.IsIsoAt b f x) (hT : ∀ᶠ y in 𝓝 (x : M), f y ∈ T' ↔ y ∈ T)
    (hn : ∀ c' ∈ A', f x ∈ c'.source → ∀ᶠ y in 𝓝 (x : M), y ∈ T → ∀ c ∈ A, y ∈ c.source →
      IsNormalAt j (c' ∘ f) c y)
    {φ : T → T'} (hφ : ∀ᶠ y in 𝓝 x, (φ y : N) = f y) : (slice h).IsIsoAt (slice h') φ x := by
  obtain ⟨e, he, e₂, he₂, hxe, hm, heq⟩ := hf
  have hfx : f x ∈ T' := hT.self_of_nhds.2 x.2
  obtain ⟨c', hc', hxc'⟩ := h'.exists_mem_source (f x) hfx
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 (hT.and (hn c' hc' hxc'))
  obtain ⟨W, hW, hWo, hxW⟩ := eventually_nhds_iff.1 hφ
  have hinv : ∀ y ∈ e.source, e₂.symm (e y) = f y := fun y hy => by
    rw [show e y = e₂ (f y) from (heq hy).symm, e₂.left_inv (hm hy)]
  let c := (e ≫ₕ (e₂.symm ≫ₕ c')).restr U
  have hcs : ∀ y, y ∈ c.source ↔ y ∈ e.source ∧ f y ∈ c'.source ∧ y ∈ U := fun y => by
    rw [show c.source = _ from OpenPartialHomeomorph.restr_source' _ _ hUo]
    refine ⟨fun ⟨⟨h1, _, h2⟩, h3⟩ => ⟨h1, ?_, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, ?_, ?_⟩, h3⟩⟩
    · rwa [← hinv y h1]
    · change e y ∈ e₂.target
      rw [show e y = e₂ (f y) from (heq h1).symm]
      exact e₂.map_source (hm h1)
    · change e₂.symm (e y) ∈ c'.source
      rwa [hinv y h1]
  have hce : ∀ y ∈ c.source, c y = c' (f y) := fun y hy =>
    congrArg c' (hinv y ((hcs y).1 hy).1)
  have hca : c ∈ a.charts :=
    a.restr_mem (a.trans_mem he (b.compatible e₂ he₂ c' (h'.subset hc'))) hUo
  have hcT : IsSliceChart j T c := fun y hy => by
    obtain ⟨-, h1, h2⟩ := (hcs y).1 hy
    rw [hce y hy, ← h'.isSliceChart c' hc' (f y) h1, (hU y h2).1]
  have hcn : ∀ c₀ ∈ A, ∀ y ∈ T, y ∈ c.source → y ∈ c₀.source → IsNormalAt j c c₀ y := by
    intro c₀ hc₀ y hyT hy hy₀
    obtain ⟨ν, hν, h0, hc⟩ := (hU y ((hcs y).1 hy).2.2).2 hyT c₀ hc₀ hy₀
    refine ⟨ν, hν, h0, ?_⟩
    filter_upwards [hc, c.open_source.mem_nhds hy] with z hz hz' i hi
    rw [hz i hi, hce z hz', Function.comp_apply]
  have hd := mem_charts_slice h hca hcT hcn (d := sliceChart (h.le ⟨x, x.2⟩) hcT x)
    ⟨fun _ hy => hy, fun _ _ => rfl⟩
  have hxc : (x : M) ∈ c.source := (hcs x).2 ⟨hxe, hxc', hxU⟩
  refine ⟨_, (MaximalAtlas.slice h).restr_mem hd hWo,
    sliceChart (h.le ⟨x, x.2⟩) (h'.isSliceChart c' hc') (φ x),
    subset_generate _ _ ⟨c', hc', fun _ hy => hy, fun _ _ => rfl⟩, ?_, ?_, ?_⟩
  all_goals rw [OpenPartialHomeomorph.restr_source' _ _ hWo]
  · exact ⟨hxc, hxW⟩
  · rintro y ⟨hy, hyW⟩
    change (φ y : N) ∈ c'.source
    rw [hW y hyW]
    exact ((hcs y).1 hy).2.1
  · rintro y ⟨hy, hyW⟩
    change ((c' (φ y)).1, (⟨resize n j (c' (φ y)).2, trivial⟩ : fullSpace j)) =
      ((c y).1, ⟨resize n j (c y).2, trivial⟩)
    rw [hW y hyW, hce y hy]

end MaximalAtlas

end
