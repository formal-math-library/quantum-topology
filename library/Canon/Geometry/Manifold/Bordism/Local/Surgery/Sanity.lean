import Canon.Geometry.Manifold.Bordism.Local.Surgery

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace StructuredManifoldSite.FEmb

variable {S : StructuredManifoldSite} {d : ℕ} {X : S.FEmb d}

/-- Fiberwise transversality is symmetric in the two functions.
Catalogue: qt-def-transversally-compatible-cuts. -/
theorem IsFiberwiseTransversalAt.symm {h h' : X.redTotal → ℝ} {x : X.redTotal}
    (ht : X.IsFiberwiseTransversalAt h h' x) : X.IsFiberwiseTransversalAt h' h x := by
  intro w w'
  obtain ⟨v, hv, hv₁, hv₂⟩ := ht w' w
  exact ⟨v, hv, hv₂, hv₁⟩

/-- Two fibre-tangent vectors dual to `(dh_x, dh'_x)` make `h` and `h'` fiberwise transversal
at `x` (the two lines crossing in a plane fibre).
Catalogue: qt-def-transversally-compatible-cuts. -/
theorem isFiberwiseTransversalAt_of_dual (h h' : X.redTotal → ℝ) (x : X.redTotal)
    (v₁ v₂ : TangentSpace (𝓡 X.redTotal.dim) x)
    (hv₁ : mfderiv (𝓡 X.redTotal.dim) (𝓡 X.redBase.dim) X.redProj x v₁ = 0)
    (hv₂ : mfderiv (𝓡 X.redTotal.dim) (𝓡 X.redBase.dim) X.redProj x v₂ = 0)
    (h₁₁ : mfderiv (𝓡 X.redTotal.dim) 𝓘(ℝ, ℝ) h x v₁ = (1 : ℝ))
    (h₁₂ : mfderiv (𝓡 X.redTotal.dim) 𝓘(ℝ, ℝ) h' x v₁ = 0)
    (h₂₁ : mfderiv (𝓡 X.redTotal.dim) 𝓘(ℝ, ℝ) h x v₂ = 0)
    (h₂₂ : mfderiv (𝓡 X.redTotal.dim) 𝓘(ℝ, ℝ) h' x v₂ = (1 : ℝ)) :
    X.IsFiberwiseTransversalAt h h' x := by
  intro w w'
  refine ⟨w • v₁ + w' • v₂, ?_, ?_, ?_⟩
  · rw [map_add, map_smul, map_smul, hv₁, hv₂, smul_zero, smul_zero, add_zero]
  · rw [map_add, map_smul, map_smul, h₁₁, h₂₁]
    change w * 1 + w' * 0 = w
    ring
  · rw [map_add, map_smul, map_smul, h₁₂, h₂₂]
    change w * 0 + w' * 1 = w'
    ring

/-- Non-instance: where the fibre of `ℜ(p)` is at most a line, no two functions are fiberwise
transversal (two hypersurfaces of a 1-dimensional fibre cannot cross transversally).
Catalogue: qt-def-transversally-compatible-cuts. -/
theorem not_isFiberwiseTransversalAt_of_fiber_le_line (h h' : X.redTotal → ℝ) (x : X.redTotal)
    (u : TangentSpace (𝓡 X.redTotal.dim) x)
    (hu : ∀ v : TangentSpace (𝓡 X.redTotal.dim) x,
      mfderiv (𝓡 X.redTotal.dim) (𝓡 X.redBase.dim) X.redProj x v = 0 → ∃ c : ℝ, v = c • u) :
    ¬ X.IsFiberwiseTransversalAt h h' x := by
  intro ht
  obtain ⟨v₀, hv₀, a₀, b₀⟩ := ht 1 0
  obtain ⟨v₁, hv₁, -, b₁⟩ := ht 0 1
  obtain ⟨c₀, rfl⟩ := hu v₀ hv₀
  obtain ⟨c₁, rfl⟩ := hu v₁ hv₁
  rw [map_smul] at a₀ b₀ b₁
  change c₀ * _ = 1 at a₀
  change c₀ * _ = 0 at b₀
  change c₁ * _ = 1 at b₁
  have hc : c₀ ≠ 0 := left_ne_zero_of_mul_eq_one a₀
  rw [(mul_eq_zero.mp b₀).resolve_left hc, mul_zero] at b₁
  exact zero_ne_one b₁

/-- Agreement on all of `ℜ(M)` is equality of cuts.
Catalogue: qt-def-transversally-compatible-cuts. -/
theorem Cut.eqOn_univ_iff (C C' : X.Cut) : C.EqOn C' univ ↔ C = C' := by
  constructor
  · rintro ⟨hlt, heq, hgt⟩
    simp only [inter_univ] at hlt heq hgt
    exact Cut.ext hlt heq hgt
  · rintro rfl
    exact ⟨rfl, rfl, rfl⟩

/-- Agreement on a set is symmetric.
Catalogue: qt-def-transversally-compatible-cuts. -/
theorem Cut.EqOn.symm {C C' : X.Cut} {A : Set X.redTotal} (hA : C.EqOn C' A) : C'.EqOn C A :=
  ⟨hA.1.symm, hA.2.1.symm, hA.2.2.symm⟩

/-- Agreement on a set passes to subsets.
Catalogue: qt-def-transversally-compatible-cuts. -/
theorem Cut.EqOn.mono {C C' : X.Cut} {A A' : Set X.redTotal} (hA : C.EqOn C' A) (hA' : A' ⊆ A) :
    C.EqOn C' A' := by
  obtain ⟨hlt, heq, hgt⟩ := hA
  refine ⟨?_, ?_, ?_⟩
  · rw [← inter_eq_right.mpr hA', ← inter_assoc, hlt, inter_assoc]
  · rw [← inter_eq_right.mpr hA', ← inter_assoc, heq, inter_assoc]
  · rw [← inter_eq_right.mpr hA', ← inter_assoc, hgt, inter_assoc]

/-- Near a zero `x` of a cut, `C_>` and `C_<` differ on every neighbourhood of `x` (otherwise
both are empty there and `x` is a local maximum of a height function, so `0` is not
fiberwise-regular): a cut never agrees with its reversal near its hypersurface.
Catalogue: qt-def-transversally-compatible-cuts. -/
theorem Cut.gt_inter_ne_lt_inter (C : X.Cut) {x : X.redTotal} (hx : x ∈ C.eq)
    {A : Set X.redTotal} (hA : A ∈ 𝓝 x) : C.gt ∩ A ≠ C.lt ∩ A := by
  intro hgl
  obtain ⟨h, hh⟩ := C.exists_height
  have h0 : h x = 0 := by
    rw [← hh.2.2.1] at hx
    exact hx
  have hmax : IsLocalMax h x := by
    filter_upwards [hA] with y hy
    rw [h0]
    by_contra hpos
    have hyg : y ∈ C.gt ∩ A := ⟨by rw [← hh.2.2.2]; exact lt_of_not_ge hpos, hy⟩
    rw [hgl, ← hh.2.1] at hyg
    exact hpos (le_of_lt hyg.1)
  exact hh.1.not_isLocalMax h0 hmax

/-- Cuts with the same germ at `b` agree on an open set containing the whole fibre over `b`
(a germ, not only the restriction to the fibre).
Catalogue: qt-def-transversally-compatible-cuts. -/
theorem Cut.GermEqAt.exists_isOpen {C C' : X.Cut} {b : X.redBase} (hC : C.GermEqAt C' b) :
    ∃ O : Set X.redTotal, IsOpen O ∧ X.redProj ⁻¹' {b} ⊆ O ∧ C.EqOn C' O := by
  obtain ⟨B, hB, hCC'⟩ := hC
  refine ⟨X.redProj ⁻¹' interior B, isOpen_interior.preimage (ContMDiffMap.contMDiff _).continuous,
    fun x hx => ?_, hCC'.mono (preimage_mono interior_subset)⟩
  have hx' : X.redProj x = b := hx
  show X.redProj x ∈ interior B
  rw [hx']
  exact mem_interior_iff_mem_nhds.mpr hB

/-- Non-instance: a cut `C` and a cut `C'` with `C'_> = C_<` (for instance its reversal: same
`C_=`, sides swapped) do not have the same germ at a point below a zero of `C`.
Catalogue: qt-def-transversally-compatible-cuts. -/
theorem Cut.not_germEqAt_reverse (C C' : X.Cut) (hgt : C'.gt = C.lt)
    (x : X.redTotal) (hx : x ∈ C.eq) : ¬ C.GermEqAt C' (X.redProj x) := by
  rintro ⟨B, hB, -, -, hgtB⟩
  exact C.gt_inter_ne_lt_inter hx
    ((ContMDiffMap.contMDiff _).continuous.continuousAt.preimage_mem_nhds hB)
    (hgtB.trans (by rw [hgt]))

/-- Germ locality: cuts with the same germ at `b` are transversally compatible at `b` (take
`N' = ∅`); in particular every cut is compatible with itself.
Catalogue: qt-def-transversally-compatible-cuts. -/
theorem Cut.GermEqAt.isTransversallyCompatibleAt {C C' : X.Cut} {b : X.redBase}
    (hC : C.GermEqAt C' b) : C.IsTransversallyCompatibleAt C' b := by
  obtain ⟨B, hB, hCC'⟩ := hC
  obtain ⟨h, hh⟩ := C.exists_height
  obtain ⟨h', hh'⟩ := C'.exists_height
  refine ⟨interior B, interior_mem_nhds.mpr hB, ∅, X.redProj ⁻¹' interior B, isOpen_empty,
    isOpen_interior.preimage (ContMDiffMap.contMDiff _).continuous, fun x hx => Or.inr hx,
    hCC'.mono (preimage_mono interior_subset), h, h', hh, hh', fun x hx => ?_⟩
  exact absurd hx.1 (notMem_empty x)

/-- Transversal compatibility is symmetric.
Catalogue: qt-def-transversally-compatible-cuts. -/
theorem Cut.IsTransversallyCompatibleAt.symm {C C' : X.Cut} {b : X.redBase}
    (hC : C.IsTransversallyCompatibleAt C' b) : C'.IsTransversallyCompatibleAt C b := by
  obtain ⟨B, hB, N', O, hN', hO, hcov, hCC', h, h', hh, hh', ht⟩ := hC
  exact ⟨B, hB, N', O, hN', hO, hcov, hCC'.symm, h', h, hh', hh,
    fun x hx h0' h0 => (ht x hx h0 h0').symm⟩

/-- Cuts whose hypersurfaces `C_=` and `C'_=` are disjoint (parallel cuts) are transversally
compatible at every point, with `N' = ℜ(M)`, as Definition 6.6.3 reads.
Catalogue: qt-def-transversally-compatible-cuts. -/
theorem Cut.isTransversallyCompatibleAt_of_disjoint (C C' : X.Cut) (hCC' : C.eq ∩ C'.eq = ∅)
    (b : X.redBase) : C.IsTransversallyCompatibleAt C' b := by
  obtain ⟨h, hh⟩ := C.exists_height
  obtain ⟨h', hh'⟩ := C'.exists_height
  refine ⟨univ, Filter.univ_mem, univ, ∅, isOpen_univ, isOpen_empty, fun x _ => Or.inl trivial,
    ⟨by simp only [inter_empty], by simp only [inter_empty], by simp only [inter_empty]⟩, h, h', hh,
    hh', fun x _ h0 h0' => ?_⟩
  have hx : x ∈ C.eq ∩ C'.eq := by
    rw [← hh.2.2.1, ← hh'.2.2.1]
    exact ⟨h0, h0'⟩
  rw [hCC'] at hx
  exact absurd hx (notMem_empty x)

/-- Test (crossing lines): over a point (`dim ℜ(U) = 0`), a fibre `ℜ(M)` identified with the
plane by a diffeomorphism `e` and cut by the two coordinate lines `{e x 1 = 0}` and
`{e x 0 = 0}` carries a pair of transversally compatible cuts at every point (`N' = ℜ(M)`,
`O = ∅`, height functions the two coordinates of `e`).
Catalogue: qt-def-transversally-compatible-cuts. -/
theorem Cut.isTransversallyCompatibleAt_of_crossing_lines (X : S.FEmb d)
    (e : X.redTotal ≃ₘ^∞⟮𝓡 X.redTotal.dim, 𝓡 2⟯ EuclideanSpace ℝ (Fin 2))
    (hB : X.redBase.dim = 0) (C C' : X.Cut)
    (hlt : C.lt = {x | e x 1 < 0}) (heq : C.eq = {x | e x 1 = 0}) (hgt : C.gt = {x | 0 < e x 1})
    (hlt' : C'.lt = {x | e x 0 < 0}) (heq' : C'.eq = {x | e x 0 = 0})
    (hgt' : C'.gt = {x | 0 < e x 0}) (b : X.redBase) :
    C.IsTransversallyCompatibleAt C' b := by
  have hbase : ∀ (x : X.redTotal) (v : TangentSpace (𝓡 X.redTotal.dim) x),
      mfderiv (𝓡 X.redTotal.dim) (𝓡 X.redBase.dim) X.redProj x v = 0 := by
    intro x v
    refine PiLp.ext fun i => ?_
    exact absurd i.2 (by omega)
  have hd : ∀ (i : Fin 2) (x : X.redTotal) (v : TangentSpace (𝓡 X.redTotal.dim) x),
      mfderiv (𝓡 X.redTotal.dim) 𝓘(ℝ, ℝ) (fun y => e y i) x v =
        WithLp.ofLp (mfderiv (𝓡 X.redTotal.dim) (𝓡 2) e x v) i := by
    intro i x v
    have he : MDifferentiableAt (𝓡 X.redTotal.dim) (𝓡 2) e x :=
      e.contMDiff.mdifferentiableAt (by exact_mod_cast ENat.top_ne_zero)
    have hc := mfderiv_comp_apply x
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) i).mdifferentiableAt he v
    rw [ContinuousLinearMap.mfderiv_eq] at hc
    exact hc
  have htr : ∀ x, X.IsFiberwiseTransversalAt (fun y => e y 1) (fun y => e y 0) x := by
    intro x w w'
    let L := e.mfderivToContinuousLinearEquiv (by exact_mod_cast ENat.top_ne_zero) x
    have hL : mfderiv (𝓡 X.redTotal.dim) (𝓡 2) e x (L.symm (WithLp.toLp 2 ![w', w])) =
        WithLp.toLp 2 ![w', w] :=
      L.apply_symm_apply _
    refine ⟨L.symm (WithLp.toLp 2 ![w', w]), hbase x _, ?_, ?_⟩
    · rw [hd, hL]
      rfl
    · rw [hd, hL]
      rfl
  have hsmooth : ∀ i : Fin 2, ContMDiff (𝓡 X.redTotal.dim) 𝓘(ℝ, ℝ) ∞ (fun y => e y i) :=
    fun i => (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) i).contMDiff.comp e.contMDiff
  refine ⟨univ, Filter.univ_mem, univ, ∅, isOpen_univ, isOpen_empty,
    fun x _ => Or.inl trivial,
    ⟨by simp only [inter_empty], by simp only [inter_empty], by simp only [inter_empty]⟩,
    fun y => e y 1, fun y => e y 0, ⟨FEmb.isHeightFunction_of_mem_nhds (hsmooth 1)
      (Filter.univ_mem' fun t u x _ _ w => (htr x w 0).imp fun _ hv => ⟨hv.1, hv.2.1⟩), ?_, ?_, ?_⟩,
    ⟨FEmb.isHeightFunction_of_mem_nhds (hsmooth 0)
      (Filter.univ_mem' fun t u x _ _ w => (htr x 0 w).imp fun _ hv => ⟨hv.1, hv.2.2⟩), ?_, ?_, ?_⟩,
    fun x _ _ _ => htr x⟩
  · rw [hlt]; rfl
  · rw [heq]; rfl
  · rw [hgt]; rfl
  · rw [hlt']; rfl
  · rw [heq']; rfl
  · rw [hgt']; rfl

/-- Non-instance: where the fibre is at most a line, a cut `C` is not transversally compatible
with a cut `C'` having `C'_= = C_=` and `C'_> = C_<` (for instance its reversal) at a point
below a zero of `C`.
Catalogue: qt-def-transversally-compatible-cuts. -/
theorem Cut.not_isTransversallyCompatibleAt_reverse (C C' : X.Cut) (heq : C'.eq = C.eq)
    (hgt : C'.gt = C.lt) (x : X.redTotal) (hx : x ∈ C.eq)
    (u : TangentSpace (𝓡 X.redTotal.dim) x)
    (hu : ∀ v : TangentSpace (𝓡 X.redTotal.dim) x,
      mfderiv (𝓡 X.redTotal.dim) (𝓡 X.redBase.dim) X.redProj x v = 0 → ∃ c : ℝ, v = c • u) :
    ¬ C.IsTransversallyCompatibleAt C' (X.redProj x) := by
  rintro ⟨B, hB, N', O, hN', hO, hcov, ⟨-, -, hgtO⟩, h, h', hh, hh', ht⟩
  have h0 : h x = 0 := by
    rw [← hh.2.2.1] at hx
    exact hx
  rcases hcov (mem_of_mem_nhds hB : X.redProj x ∈ B) with hxN | hxO
  · have h0' : h' x = 0 := by
      have hx' : x ∈ C'.eq := heq ▸ hx
      rw [← hh'.2.2.1] at hx'
      exact hx'
    exact not_isFiberwiseTransversalAt_of_fiber_le_line h h' x u hu
      (ht x ⟨hxN, (mem_of_mem_nhds hB : X.redProj x ∈ B)⟩ h0 h0')
  · exact C.gt_inter_ne_lt_inter hx (hO.mem_nhds hxO) (hgtO.trans (by rw [hgt]))

/-- Test (crossing off a disc): cuts that agree outside the closed unit disc `{‖e x‖ ≤ 1}`
and, for given height functions, cross fiberwise transversally at every common zero inside
`{‖e x‖ < 2}` are transversally compatible at every point (`N' = {‖e x‖ < 2}`,
`O = {1 < ‖e x‖}`).
Catalogue: qt-def-transversally-compatible-cuts. -/
theorem Cut.isTransversallyCompatibleAt_of_eqOn_off_disc (X : S.FEmb d)
    (e : X.redTotal ≃ₘ^∞⟮𝓡 X.redTotal.dim, 𝓡 2⟯ EuclideanSpace ℝ (Fin 2))
    (C C' : X.Cut) (h h' : X.redTotal → ℝ)
    (hh : X.IsHeightFunctionFor h C.lt C.eq C.gt)
    (hh' : X.IsHeightFunctionFor h' C'.lt C'.eq C'.gt)
    (hout : C.EqOn C' {x | 1 < ‖e x‖})
    (htr : ∀ x, ‖e x‖ < 2 → h x = 0 → h' x = 0 → X.IsFiberwiseTransversalAt h h' x)
    (b : X.redBase) :
    C.IsTransversallyCompatibleAt C' b := by
  have hc : Continuous fun x => ‖e x‖ := continuous_norm.comp e.continuous
  refine ⟨univ, Filter.univ_mem, {x | ‖e x‖ < 2}, {x | 1 < ‖e x‖},
    isOpen_lt hc continuous_const, isOpen_lt continuous_const hc, fun x _ => ?_, hout, h, h',
    hh, hh', fun x hx h0 h0' => htr x hx.1 h0 h0'⟩
  by_cases hx : 1 < ‖e x‖
  · exact Or.inr hx
  · exact Or.inl (show ‖e x‖ < 2 by linarith [not_lt.mp hx])

/-- Test, non-instance (tangent hypersurfaces): if `x` is a common zero of `C` and `C'` at
which no pair of height functions is fiberwise transversal, and the cuts disagree on every
neighbourhood of `x`, then `C` and `C'` are not transversally compatible at `ℜ(p)(x)`: the cover
`N' ∪ O` puts `x` in `N'` (transversality fails) or in the open `O` (agreement near `x` fails).
Catalogue: qt-def-transversally-compatible-cuts. -/
theorem Cut.not_isTransversallyCompatibleAt_of_tangent (X : S.FEmb d) (C C' : X.Cut)
    (x : X.redTotal) (hx : x ∈ C.eq ∩ C'.eq)
    (hnt : ∀ h h', X.IsHeightFunctionFor h C.lt C.eq C.gt →
      X.IsHeightFunctionFor h' C'.lt C'.eq C'.gt → ¬ X.IsFiberwiseTransversalAt h h' x)
    (hne : ∀ A ∈ 𝓝 x, ¬ C.EqOn C' A) :
    ¬ C.IsTransversallyCompatibleAt C' (X.redProj x) := by
  rintro ⟨B, hB, N', O, -, hO, hcov, hCO, h, h', hh, hh', ht⟩
  have hxB : X.redProj x ∈ B := mem_of_mem_nhds hB
  rcases hcov hxB with hxN | hxO
  · have h0 : h x = 0 := by
      have := hx.1
      rw [← hh.2.2.1] at this
      exact this
    have h0' : h' x = 0 := by
      have := hx.2
      rw [← hh'.2.2.1] at this
      exact this
    exact hnt h h' hh hh' (ht x ⟨hxN, hxB⟩ h0 h0')
  · exact hne O (hO.mem_nhds hxO) hCO

end StructuredManifoldSite.FEmb
