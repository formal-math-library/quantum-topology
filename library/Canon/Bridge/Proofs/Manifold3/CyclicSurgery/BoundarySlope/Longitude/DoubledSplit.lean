/-
The split along two parallel copies of a surface that does not separate.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.CollarLevels
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Setting

/-!
# The doubled split

In a manifold bounded by a torus let a connected proper surface with a collar not separate and
meet the torus in `n` circles of one slope, all crossed in one sense.  The outside of the open
band and the closed band of the collar give a flat split with `2 n` circles whose surface is two
copies of the given one.  Neighbouring circles lie on different copies, so the surface tubed along
any annulus is connected.

## Main results

* `CyclicSurgery.doubled_circles`: the circles of the two levels of the collar on the torus.
* `CyclicSurgery.exists_coherent_of_levels`: coherence of the circles `z ^ d = c`.
* `CyclicSurgery.exists_split_of_coherent`: the split.
-/

open Set Metric Topology Real
open scoped unitInterval NNReal

noncomputable section

namespace CyclicSurgery

/-- The point of parameter `x` on the circle of `n` units. -/
def markAt (n : ℕ) (x : ℝ) : Circle := Circle.exp (2 * π * x / n)

/-- The marks of the circle of `n` units. -/
def marks (n : ℕ) : Set Circle := (fun k : ℕ => Circle.exp (2 * π * k / n)) '' Iio n

theorem continuous_markAt (n : ℕ) : Continuous (markAt n) :=
  Circle.exp.continuous.comp (by fun_prop)

theorem markAt_add (n : ℕ) (x y : ℝ) : markAt n (x + y) = markAt n x * markAt n y := by
  rw [markAt, markAt, markAt, ← Circle.exp_add]
  congr 1
  ring

theorem markAt_eq_iff {n : ℕ} (hn : 0 < n) {x y : ℝ} :
    markAt n x = markAt n y ↔ ∃ j : ℤ, x = y + j * n := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  refine Circle.exp_eq_exp.trans (exists_congr fun j => ⟨fun h => ?_, fun h => ?_⟩)
  · field_simp at h
    nlinarith [pi_pos]
  · rw [h]
    field_simp

theorem mem_marks_iff {n : ℕ} (hn : 0 < n) {z : Circle} :
    z ∈ marks n ↔ ∃ k : ℤ, markAt n k = z := by
  constructor
  · rintro ⟨k, -, rfl⟩
    exact ⟨k, by simp [markAt]⟩
  · rintro ⟨k, rfl⟩
    have h0 : 0 ≤ k % n := Int.emod_nonneg k (by omega)
    refine ⟨(k % n).toNat, ?_, (markAt_eq_iff hn).2 ⟨-(k / n), ?_⟩⟩
    · show (k % n).toNat < n
      have := Int.emod_lt_of_pos k (show (0 : ℤ) < n by omega)
      omega
    · have h' : ((k % n).toNat : ℤ) = k - (k / n) * n := by
        rw [Int.toNat_of_nonneg h0]
        linarith [Int.mul_ediv_add_emod k n]
      have e : ((k % n).toNat : ℝ) = (k : ℝ) - (k / n : ℤ) * n := by exact_mod_cast h'
      rw [e]
      push_cast
      ring

theorem ncard_marks {n : ℕ} (hn : 0 < n) : (marks n).ncard = n := by
  rw [marks, InjOn.ncard_image, ncard_Iio_nat]
  intro i hi j hj hij
  obtain ⟨k, hk⟩ := (markAt_eq_iff hn).1 hij
  have h : (i : ℤ) = j + k * n := by exact_mod_cast hk
  have hi' : i < n := hi
  have hj' : j < n := hj
  rcases lt_trichotomy k 0 with hk0 | rfl | hk0
  · nlinarith
  · omega
  · nlinarith

/-- A preconnected set off the marks that meets the arc after a mark stays in it. -/
theorem subset_arc {n : ℕ} (hn : 0 < n) {S : Set Circle} (hS : IsPreconnected S)
    (hoff : Disjoint S (marks n)) {j : ℤ}
    (hmeet : (S ∩ markAt n '' Ioo (j : ℝ) (j + 1)).Nonempty) :
    S ⊆ markAt n '' Ioo (j : ℝ) (j + 1) := by
  have hopen : IsOpen (markAt n '' Ioo (j : ℝ) (j + 1)) := by
    have hn' : (2 * π / (n : ℝ)) ≠ 0 :=
      div_ne_zero two_pi_pos.ne' (by exact_mod_cast hn.ne')
    have : markAt n '' Ioo (j : ℝ) (j + 1) =
        Circle.exp '' (Homeomorph.mulLeft₀ _ hn' '' Ioo (j : ℝ) (j + 1)) := by
      rw [image_image]
      refine image_congr fun t _ => congrArg Circle.exp ?_
      show 2 * π * t / n = 2 * π / n * t
      ring
    rw [this]
    exact Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap _
      ((Homeomorph.mulLeft₀ _ _).isOpen_image.2 isOpen_Ioo)
  refine hS.subset_of_closure_inter_subset hopen hmeet ?_
  rintro z ⟨hz, hzS⟩
  have hcl : closure (markAt n '' Ioo (j : ℝ) (j + 1)) ⊆ markAt n '' Icc (j : ℝ) (j + 1) :=
    closure_minimal (image_mono Ioo_subset_Icc_self)
      (isCompact_Icc.image (continuous_markAt n)).isClosed
  obtain ⟨t, ht, rfl⟩ := hcl hz
  have hne : ∀ k : ℤ, t ≠ k := fun k hk =>
    hoff.le_bot ⟨hzS, (mem_marks_iff hn).2 ⟨k, by rw [hk]⟩⟩
  refine ⟨t, ⟨lt_of_le_of_ne ht.1 (hne j).symm, lt_of_le_of_ne ht.2 ?_⟩, rfl⟩
  exact_mod_cast hne (j + 1)

/-- Arcs that meet follow the same mark. -/
theorem markAt_eq_of_mem_arcs {n : ℕ} (hn : 0 < n) {z : Circle} {i j : ℤ}
    (hi : z ∈ markAt n '' Ioo (i : ℝ) (i + 1)) (hj : z ∈ markAt n '' Ioo (j : ℝ) (j + 1)) :
    markAt n i = markAt n j := by
  obtain ⟨x, hx, rfl⟩ := hi
  obtain ⟨y, hy, hxy⟩ := hj
  obtain ⟨k, rfl⟩ := (markAt_eq_iff hn).1 hxy
  have h1 : (i : ℤ) < j + 1 - k * n := by
    have : (i : ℝ) < j + 1 - k * n := by linarith [hx.1, hy.2]
    exact_mod_cast this
  have h2 : (j : ℤ) - k * n < i + 1 := by
    have : (j : ℝ) - k * n < i + 1 := by linarith [hx.2, hy.1]
    exact_mod_cast this
  obtain rfl : j = i + k * n := by omega
  exact (markAt_eq_iff hn).2 ⟨-k, by push_cast; ring⟩

variable {M : Type*} [TopologicalSpace M] (C : Canon.TwoSidedCut M)
  (hC : TopManifold.IsProperSubmanifold 3 2 C.surface)

/-- The circles over the roots of `z ^ d = c`, in coordinates whose forward side is the positive
one of the collar, are coherent. -/
theorem exists_coherent_of_levels {τ : Circle × Circle → M}
    {ψ : Circle × Circle ≃ₜ Circle × Circle} {d : ℤ} (hd : d ≠ 0) {c : Circle}
    (htrace : ∀ z u, τ (ψ (z, u)) ∈ C.surface ↔ z ^ d = c)
    (hsign : ∀ z u, z ^ d = c → ∀ᶠ θ in 𝓝 (0 : ℝ), ∃ s t,
      C.collar (s, t) = τ (ψ (z * Circle.exp (θ / d), u)) ∧
        (0 < θ → 0 < t) ∧ (θ < 0 → t < 0)) :
    ∃ (h : Circle × Circle ≃ₜ Circle × Circle) (ε : ℝ),
      h '' (univ ×ˢ ((fun k : ℕ => Circle.exp (2 * π * k / d.natAbs)) '' Iio d.natAbs)) =
        τ ⁻¹' C.surface ∧
      (∀ k : ℤ, ∀ᶠ x in 𝓝[>] (k : ℝ), ∃ (s : C.surface) (r : ℝ), 0 < ε * r ∧
        τ (h (1, Circle.exp (2 * π * x / d.natAbs))) = C.collar (s, r)) ∧
      ∀ k : ℤ, ∀ᶠ x in 𝓝[<] (k : ℝ), ∃ (s : C.surface) (r : ℝ), ε * r < 0 ∧
        τ (h (1, Circle.exp (2 * π * x / d.natAbs))) = C.collar (s, r) := by
  have hdr : (d : ℝ) ≠ 0 := Int.cast_ne_zero.2 hd
  have hn : 0 < d.natAbs := Int.natAbs_pos.2 hd
  obtain ⟨α, rfl⟩ := Circle.exp_surjective c
  let z₀ : Circle := Circle.exp (α / d)
  have hpow : ∀ x : ℝ, (z₀ * markAt d.natAbs x) ^ d =
      Circle.exp α * Circle.exp (2 * π * (x * (d / d.natAbs))) := fun x => by
    simp only [z₀, markAt, mul_zpow, ← Circle.exp_zsmul, zsmul_eq_mul]
    congr 2 <;> field_simp
  obtain ⟨e, he, hde⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ (d : ℝ) / d.natAbs = e := by
    rcases Int.natAbs_eq d with h | h
    · refine ⟨1, .inl rfl, ?_⟩
      rw [show (d : ℝ) = (d.natAbs : ℝ) from
        (congrArg (Int.cast : ℤ → ℝ) h).trans (Int.cast_natCast _)]
      field_simp
      simp
    · refine ⟨-1, .inr rfl, ?_⟩
      rw [show (d : ℝ) = -(d.natAbs : ℝ) from (congrArg (Int.cast : ℤ → ℝ) h).trans (by
        rw [Int.cast_neg, Int.cast_natCast])]
      field_simp
      simp
  have hee : (e : ℝ) * e = 1 := by rcases he with rfl | rfl <;> norm_num
  let h : Circle × Circle ≃ₜ Circle × Circle :=
    ((Homeomorph.refl Circle).prodCongr (Homeomorph.mulLeft z₀)).trans
      ((Homeomorph.prodComm Circle Circle).trans ψ)
  have hh : ∀ u w, h (u, w) = ψ (z₀ * w, u) := fun u w => rfl
  refine ⟨h, e, ?_, fun k => ?_, fun k => ?_⟩
  · show h '' (univ ×ˢ marks d.natAbs) = _
    ext q
    obtain ⟨⟨u, w⟩, rfl⟩ := h.surjective q
    rw [h.injective.mem_set_image, mem_preimage, hh, htrace]
    obtain ⟨x, rfl⟩ : ∃ x, markAt d.natAbs x = w := by
      obtain ⟨y, rfl⟩ := Circle.exp_surjective w
      exact ⟨y * d.natAbs / (2 * π), congrArg Circle.exp (by field_simp)⟩
    rw [hpow, hde, mul_eq_left, Circle.exp_eq_one, mem_prod, mem_marks_iff hn]
    constructor
    · rintro ⟨-, k, hk⟩
      obtain ⟨j, hj⟩ := (markAt_eq_iff hn).1 hk
      refine ⟨(k - j * d.natAbs) * e, ?_⟩
      rw [Int.cast_mul, Int.cast_sub, Int.cast_mul, Int.cast_natCast, hj]
      ring
    · rintro ⟨j, hj⟩
      refine ⟨mem_univ _, j * e, ?_⟩
      have : x = j * e := by
        have h' : x * e = j := by nlinarith [pi_pos]
        rw [← h', mul_assoc, hee, mul_one]
      rw [this]
      push_cast
      rfl
  all_goals
    have hk : (z₀ * markAt d.natAbs k) ^ d = Circle.exp α := by
      rw [hpow, hde, mul_eq_left, show 2 * π * ((k : ℝ) * e) = ((k * e : ℤ) : ℝ) * (2 * π) by
        push_cast; ring, Circle.exp_int_mul_two_pi]
    have hev := (show Continuous fun x : ℝ => 2 * π * e * (x - k) by fun_prop).tendsto' (k : ℝ) 0
      (by simp) |>.eventually (hsign _ 1 hk)
    filter_upwards [hev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with x ⟨s, t, hst, hpos, hneg⟩ hx
    refine ⟨s, t, ?_, ?_⟩
    swap
    · show τ (h (1, markAt d.natAbs x)) = _
      rw [hst, hh, mul_assoc]
      congr 4
      rw [markAt, markAt, ← Circle.exp_add]
      congr 1
      have : (d : ℝ) = e * d.natAbs := by rw [← hde]; field_simp
      rw [this]
      rcases he with rfl | rfl <;> push_cast <;> field_simp <;> ring
    rcases he with rfl | rfl
  · have : 0 < t := hpos (by
      push_cast; nlinarith [pi_pos, (show (k : ℝ) < x from hx)])
    push_cast; linarith
  · have : t < 0 := hneg (by
      push_cast; nlinarith [pi_pos, (show (k : ℝ) < x from hx)])
    push_cast; linarith
  · have : t < 0 := hneg (by
      push_cast; nlinarith [pi_pos, (show x < (k : ℝ) from hx)])
    push_cast; linarith
  · have : 0 < t := hpos (by
      push_cast; nlinarith [pi_pos, (show x < (k : ℝ) from hx)])
    push_cast; linarith

include hC in
/-- **The circles of the two levels.** With `n` coherent circles, a position of the band with
`2 m` circles has `m = n`, and neighbouring circles lie on different levels. -/
theorem doubled_circles {τ : Circle × Circle → M} (hτ : IsEmbedding τ)
    (hbd : range τ = TopManifold.boundary 3 M) {n : ℕ} (hn : 0 < n)
    {h : Circle × Circle ≃ₜ Circle × Circle} (hcirc : h '' (univ ×ˢ marks n) = τ ⁻¹' C.surface)
    {ε : ℝ}
    (hright : ∀ k : ℤ, ∀ᶠ x in 𝓝[>] (k : ℝ), ∃ (s : C.surface) (r : ℝ), 0 < ε * r ∧
      τ (h (1, markAt n x)) = C.collar (s, r))
    (hleft : ∀ k : ℤ, ∀ᶠ x in 𝓝[<] (k : ℝ), ∃ (s : C.surface) (r : ℝ), ε * r < 0 ∧
      τ (h (1, markAt n x)) = C.collar (s, r))
    {m : ℕ} (hm : 0 < m) (Ψ : Circle × Circle ≃ₜ Circle × Circle)
    (hside : ∀ q, (τ (Ψ q) ∈ (collarBand C (Ioo (-1) 1))ᶜ ↔ ((q.2 : ℂ) ^ m).im ≤ 0) ∧
      (τ (Ψ q) ∈ collarBand C (Icc (-1) 1) ↔ 0 ≤ ((q.2 : ℂ) ^ m).im)) :
    m = n ∧ ∃ sg : ℝ, (sg = 1 ∨ sg = -1) ∧ ∀ (l : ℕ) (u : Circle),
      τ (Ψ (u, Circle.exp (π * l / m))) ∈ collarBand C {(-1) ^ l * sg} := by
  have hsurfpt : ∀ (u : Circle) (k : ℤ), τ (h (u, markAt n k)) ∈ C.surface := fun u k =>
    hcirc.subset ⟨(u, markAt n k), ⟨mem_univ _, (mem_marks_iff hn).2 ⟨k, rfl⟩⟩, rfl⟩
  have : Nonempty (C.surface × ℝ) := ⟨(⟨_, hsurfpt 1 0⟩, 0)⟩
  -- collar coordinates of the torus
  let c : OpenPartialHomeomorph (C.surface × ℝ) M :=
    C.isOpenEmbedding.toOpenPartialHomeomorph C.collar
  have hc : ∀ p, c.symm (C.collar p) = p := fun p => c.left_inv (x := p) (by simp [c])
  let B : Set (Circle × Circle) := τ ⁻¹' range C.collar
  have hBopen : IsOpen B := C.isOpenEmbedding.isOpen_range.preimage hτ.continuous
  let a : Circle × Circle → C.surface × ℝ := fun q => c.symm (τ q)
  have ha : ∀ {q p}, τ q = C.collar p → a q = p := fun {q p} h => by
    show c.symm (τ q) = p
    rw [h, hc]
  have hcol : ∀ q ∈ B, C.collar (a q) = τ q := fun q ⟨p, hp⟩ => by rw [ha hp.symm, hp]
  have hac : ContinuousOn a B :=
    c.continuousOn_symm.comp hτ.continuous.continuousOn fun q hq => by
      rw [IsOpenEmbedding.toOpenPartialHomeomorph_target]
      exact hq
  -- the circle below a point
  let b : Circle × Circle → Circle × Circle := fun q => Function.invFun τ ((a q).1 : M)
  have hb : ∀ q ∈ B, τ (b q) = ((a q).1 : M) := fun q hq => Function.invFun_eq (by
    show ((a q).1 : M) ∈ range τ
    rw [hbd, ← collar_mem_boundary_iff C hC _ (a q).2, hcol q hq, ← hbd]
    exact mem_range_self _)
  have hbc : ContinuousOn b B := hτ.isInducing.continuousOn_iff.2
    ((continuous_subtype_val.comp_continuousOn hac.fst).congr fun q hq => hb q hq)
  let J : Circle × Circle → Circle := fun q => (h.symm q).2
  have hJ : ∀ q, τ q ∈ C.surface ↔ J q ∈ marks n := fun q => by
    rw [← mem_preimage, ← hcirc, h.image_eq_preimage_symm]
    exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
  let K : Circle × Circle → Circle := fun q => J (b q)
  have hK : ∀ q ∈ B, K q ∈ marks n := fun q hq => (hJ _).1 (hb q hq ▸ (a q).1.2)
  have hKc : ContinuousOn K B := (continuous_snd.comp h.symm.continuous).comp_continuousOn hbc
  have hmarks : (marks n).Finite := (finite_Iio n).image _
  -- a point beside a mark decides the arc of all points beside it
  have hcore : ∀ (δ : ℝ) (j k : ℤ) (x : ℝ), x ∈ Ioo (j : ℝ) (j + 1) → h (1, markAt n x) ∈ B →
      K (h (1, markAt n x)) = markAt n k → 0 < δ * (a (h (1, markAt n x))).2 →
      ∀ q ∈ B, K q = markAt n k → 0 < δ * (a q).2 → J q ∈ markAt n '' Ioo (j : ℝ) (j + 1) := by
    intro δ j k x hx hxB hxK hxr
    have hrange : ∀ (u : Circle) (r : ℝ), C.collar (⟨_, hsurfpt u k⟩, r) ∈ range τ := fun u r => by
      rw [hbd, collar_mem_boundary_iff C hC, ← hbd]
      exact mem_range_self _
    let L : Circle × ℝ → Circle × Circle := fun p => hτ.toHomeomorph.symm ⟨_, hrange p.1 p.2⟩
    have hτL : ∀ p, τ (L p) = C.collar (⟨_, hsurfpt p.1 k⟩, p.2) := fun p =>
      congrArg Subtype.val (hτ.toHomeomorph.apply_symm_apply ⟨_, hrange p.1 p.2⟩)
    have hmk : Continuous fun p : Circle × ℝ =>
        ((⟨τ (h (p.1, markAt n k)), hsurfpt p.1 k⟩, p.2) : C.surface × ℝ) :=
      ((hτ.continuous.comp (h.continuous.comp (continuous_fst.prodMk continuous_const))).subtype_mk
        _).prodMk continuous_snd
    have hLc : Continuous L := hτ.toHomeomorph.symm.continuous.comp
      ((C.isOpenEmbedding.continuous.comp hmk).subtype_mk _)
    have hcover : ∀ q ∈ B, K q = markAt n k → L ((h.symm (b q)).1, (a q).2) = q := fun q hq hqk =>
      hτ.injective (by
        rw [hτL, ← hcol q hq]
        refine congrArg C.collar (Prod.ext (Subtype.ext ?_) rfl)
        show τ (h ((h.symm (b q)).1, markAt n k)) = _
        rw [← hqk]
        show τ (h (h.symm (b q))) = _
        rw [h.apply_symm_apply, hb q hq])
    let T : Set (Circle × ℝ) := univ ×ˢ {r | 0 < δ * r}
    have hT : IsPreconnected T := isPreconnected_univ.prod
      ((convex_Ioi (0 : ℝ)).linear_preimage (LinearMap.mulLeft ℝ δ)).isPreconnected
    have hsub : (fun p => J (L p)) '' T ⊆ markAt n '' Ioo (j : ℝ) (j + 1) := by
      refine subset_arc hn (hT.image _ (((continuous_snd.comp h.symm.continuous).comp hLc :
        Continuous fun p => J (L p))).continuousOn) (disjoint_left.2 ?_)
        ⟨J (h (1, markAt n x)),
          ⟨((h.symm (b (h (1, markAt n x)))).1, (a (h (1, markAt n x))).2), ⟨mem_univ _, hxr⟩,
            congrArg J (hcover _ hxB hxK)⟩, ?_⟩
      · rintro _ ⟨p, ⟨-, hp⟩, rfl⟩ hmem
        change J (L p) ∈ marks n at hmem
        rw [← hJ, hτL, C.collar_mem_surface_iff] at hmem
        replace hp : 0 < δ * p.2 := hp
        simp [hmem] at hp
      · show (h.symm (h (1, markAt n x))).2 ∈ _
        rw [h.symm_apply_apply]
        exact mem_image_of_mem _ hx
    intro q hq hqk hqr
    exact hsub ⟨((h.symm (b q)).1, (a q).2), ⟨mem_univ _, hqr⟩, congrArg J (hcover q hq hqk)⟩
  -- near a mark the circle below is that of the mark
  have hnear : ∀ k : ℤ, ∀ᶠ x in 𝓝 (k : ℝ),
      h (1, markAt n x) ∈ B ∧ K (h (1, markAt n x)) = markAt n k := by
    intro k
    let γ : ℝ → Circle × Circle := fun x => h (1, markAt n x)
    have hγ : Continuous γ := h.continuous.comp (continuous_const.prodMk (continuous_markAt n))
    have h0 : a (γ k) = (⟨_, hsurfpt 1 k⟩, 0) := ha (C.collar_zero ⟨_, hsurfpt 1 k⟩).symm
    have hkB : γ k ∈ B := ⟨(⟨_, hsurfpt 1 k⟩, 0), C.collar_zero _⟩
    have hKk : K (γ k) = markAt n k := by
      have : b (γ k) = γ k := hτ.injective (by rw [hb _ hkB, h0])
      show (h.symm (b (γ k))).2 = _
      rw [this, h.symm_apply_apply]
    have ht : ContinuousAt (fun x => K (γ x)) k :=
      (hKc.continuousAt (hBopen.mem_nhds hkB)).comp hγ.continuousAt
    filter_upwards [hγ.continuousAt.preimage_mem_nhds (hBopen.mem_nhds hkB),
      ht.preimage_mem_nhds ((hmarks.sdiff (t := {markAt n k})).isClosed.isOpen_compl.mem_nhds
        (show K (γ k) ∈ (marks n \ {markAt n k})ᶜ from fun h => h.2 hKk))] with x hxB hxK
    exact ⟨hxB, by_contra fun hne => hxK ⟨hK _ hxB, hne⟩⟩
  -- the arcs beside the levels
  have harc : ∀ q ∈ B, ∀ k : ℤ, K q = markAt n k →
      (0 < ε * (a q).2 → J q ∈ markAt n '' Ioo (k : ℝ) (k + 1)) ∧
      (ε * (a q).2 < 0 → J q ∈ markAt n '' Ioo ((k - 1 : ℤ) : ℝ) ((k - 1 : ℤ) + 1)) := by
    intro q hq k hqk
    refine ⟨fun hr => ?_, fun hr => ?_⟩
    · obtain ⟨x, ⟨s, r, hr', hxc⟩, ⟨hxB, hxK⟩, hxI⟩ :=
        ((hright k).and (((hnear k).filter_mono nhdsWithin_le_nhds).and
          (Ioo_mem_nhdsGT (show (k : ℝ) < k + 1 by linarith)))).exists
      exact hcore ε k k x hxI hxB hxK (by rw [ha hxc]; exact hr') q hq hqk hr
    · obtain ⟨x, ⟨s, r, hr', hxc⟩, ⟨hxB, hxK⟩, hxI⟩ :=
        ((hleft k).and (((hnear k).filter_mono nhdsWithin_le_nhds).and
          (Ioo_mem_nhdsLT (show (k : ℝ) - 1 < k by linarith)))).exists
      refine hcore (-ε) (k - 1) k x ?_ hxB hxK ?_ q hq hqk (by linarith)
      · push_cast
        exact ⟨hxI.1, by linarith [hxI.2]⟩
      · rw [ha hxc]
        show 0 < -ε * r
        linarith
  have hε : ε ≠ 0 := by
    obtain ⟨x, s, r, hr, -⟩ := (hright 0).exists
    exact left_ne_zero_of_mul hr.ne'
  -- the levels
  have hlev : ∀ q, τ q ∈ collarBand C {-1, 1} →
      q ∈ B ∧ ((a q).2 = -1 ∨ (a q).2 = 1) ∧ (((Ψ.symm q).2 : ℂ) ^ m).im = 0 := by
    intro q hq
    obtain ⟨h1, h2⟩ := (compl_collarBand_inter C).symm.subset hq
    have hs := hside (Ψ.symm q)
    rw [Ψ.apply_symm_apply] at hs
    obtain ⟨⟨s, r⟩, ⟨-, hr⟩, hp⟩ := hq
    refine ⟨⟨_, hp⟩, ?_, le_antisymm (hs.1.1 h1) (hs.2.1 h2)⟩
    rw [ha hp.symm]
    exact hr
  have hlevΨ : ∀ u z : Circle, ((z : ℂ) ^ m).im = 0 → τ (Ψ (u, z)) ∈ collarBand C {-1, 1} :=
    fun u z hz =>
    (compl_collarBand_inter C).subset ⟨(hside (u, z)).1.2 hz.le, (hside (u, z)).2.2 hz.ge⟩
  obtain ⟨eZ⟩ := exists_equiv_im_pow_eq_zero hm
  have hZ : {z : Circle | ((z : ℂ) ^ m).im = 0}.Finite :=
    finite_coe_iff.1 (Finite.of_equiv _ eZ.symm)
  -- a level over a circle is one circle
  have hone : ∀ q q', τ q ∈ collarBand C {-1, 1} → τ q' ∈ collarBand C {-1, 1} →
      K q = K q' → (a q).2 = (a q').2 → (Ψ.symm q).2 = (Ψ.symm q').2 := by
    intro q q' hq hq' hKe hre
    obtain ⟨k, hk⟩ := (mem_marks_iff hn).1 (hK q (hlev q hq).1)
    have hrange : ∀ u : Circle, C.collar (⟨_, hsurfpt u k⟩, (a q).2) ∈ range τ := fun u => by
      rw [hbd, collar_mem_boundary_iff C hC, ← hbd]
      exact mem_range_self _
    let L : Circle → Circle × Circle := fun u => hτ.toHomeomorph.symm ⟨_, hrange u⟩
    have hτL : ∀ u, τ (L u) = C.collar (⟨_, hsurfpt u k⟩, (a q).2) := fun u =>
      congrArg Subtype.val (hτ.toHomeomorph.apply_symm_apply ⟨_, hrange u⟩)
    have hmk : Continuous fun u : Circle =>
        ((⟨τ (h (u, markAt n k)), hsurfpt u k⟩, (a q).2) : C.surface × ℝ) :=
      ((hτ.continuous.comp (h.continuous.comp (continuous_id.prodMk continuous_const))).subtype_mk
        _).prodMk continuous_const
    have hLc : Continuous L := hτ.toHomeomorph.symm.continuous.comp
      ((C.isOpenEmbedding.continuous.comp hmk).subtype_mk _)
    have hcover : ∀ p, τ p ∈ collarBand C {-1, 1} → K p = markAt n k → (a p).2 = (a q).2 →
        L (h.symm (b p)).1 = p := fun p hp hpk hpr => hτ.injective (by
      rw [hτL, ← hcol p (hlev p hp).1]
      refine congrArg C.collar (Prod.ext (Subtype.ext ?_) hpr.symm)
      show τ (h ((h.symm (b p)).1, markAt n k)) = _
      rw [← hpk]
      show τ (h (h.symm (b p))) = _
      rw [h.apply_symm_apply, hb p (hlev p hp).1])
    rw [← hcover q hq hk.symm rfl, ← hcover q' hq' (hKe.symm.trans hk.symm) hre.symm]
    refine eq_of_continuousOn_finite isPreconnected_univ (f := fun u => (Ψ.symm (L u)).2)
      (continuous_snd.comp (Ψ.symm.continuous.comp hLc)).continuousOn hZ (fun u _ => ?_)
      (mem_univ _) (mem_univ _)
    refine (hlev _ ?_).2.2
    rw [hτL, collar_mem_collarBand]
    exact (hlev q hq).2.1
  -- circle and level do not change along a circle
  have hconst : ∀ u z : Circle, ((z : ℂ) ^ m).im = 0 →
      (K (Ψ (u, z)), (a (Ψ (u, z))).2) = (K (Ψ (1, z)), (a (Ψ (1, z))).2) := fun u z hz => by
    refine eq_of_continuousOn_finite (f := fun u => (K (Ψ (u, z)), (a (Ψ (u, z))).2))
      isPreconnected_univ ?_ (hmarks.prod ((finite_singleton (1 : ℝ)).insert (-1)))
      (fun v _ => ⟨hK _ (hlev _ (hlevΨ v z hz)).1, (hlev _ (hlevΨ v z hz)).2.1⟩)
      (mem_univ u) (mem_univ 1)
    exact ((hKc.prodMk hac.snd).comp_continuous (f := fun v => Ψ (v, z)) (by fun_prop)
      fun v => (hlev _ (hlevΨ v z hz)).1).continuousOn
  have him : ∀ t : ℝ, ((Circle.exp (π * t / m) : ℂ) ^ m).im = sin (π * t) := fun t => by
    rw [TubedPosition.im_exp_pow]
    congr 1
    field_simp
  have hzero : ∀ l : ℕ, ((Circle.exp (π * l / m) : ℂ) ^ m).im = 0 := fun l => by
    rw [him, mul_comm, sin_nat_mul_pi]
  let r : ℕ → ℝ := fun l => (a (Ψ (1, Circle.exp (π * l / m)))).2
  have hr1 : ∀ l, r l = -1 ∨ r l = 1 := fun l => (hlev _ (hlevΨ 1 _ (hzero l))).2.1
  -- neighbours lie on different levels
  have hadj : ∀ l, r (l + 1) = -r l := by
    intro l
    suffices hne : r l ≠ r (l + 1) by
      rcases hr1 l with e | e <;> rcases hr1 (l + 1) with e' | e' <;> simp_all
    intro he
    let γ : ℝ → Circle × Circle := fun t => Ψ (1, Circle.exp (π * t / m))
    have hγc : Continuous γ :=
      Ψ.continuous.comp (continuous_const.prodMk (Circle.exp.continuous.comp (by fun_prop)))
    have hl0 : τ (γ l) ∈ collarBand C {-1, 1} := hlevΨ 1 _ (hzero l)
    have hl1 : τ (γ (l + 1 : ℕ)) ∈ collarBand C {-1, 1} := hlevΨ 1 _ (hzero (l + 1))
    have hl : (l : ℝ) ∈ Icc (l : ℝ) (l + 1) := ⟨le_rfl, by linarith⟩
    have hl' : ((l + 1 : ℕ) : ℝ) ∈ Icc (l : ℝ) (l + 1) := ⟨by push_cast; linarith, by simp⟩
    suffices hKe : K (γ l) = K (γ (l + 1 : ℕ)) by
      have hz := hone _ _ hl0 hl1 hKe he
      simp only [γ, Ψ.symm_apply_apply] at hz
      obtain ⟨i, hi⟩ := Circle.exp_eq_exp.1 hz
      field_simp at hi
      have hi' : (l : ℝ) = ((l + 1 : ℕ) : ℝ) + i * (2 * m) := by nlinarith [pi_pos]
      have hi'' : (l : ℤ) = ((l + 1 : ℕ) : ℤ) + i * (2 * m) := by exact_mod_cast hi'
      rcases lt_trichotomy i 0 with hi0 | rfl | hi0
      · push_cast at hi''
        nlinarith
      · omega
      · push_cast at hi''
        nlinarith
    rcases Nat.even_or_odd l with hev | hodd
    · have hB : ∀ t ∈ Icc (l : ℝ) (l + 1), γ t ∈ B := fun t ht => by
        refine image_subset_range C.collar _ ((hside _).2.2 ?_)
        rw [him]
        simpa [hev.neg_one_pow] using Split.neg_one_pow_mul_sin_nonneg ht
      exact eq_of_continuousOn_finite isPreconnected_Icc (f := fun t => K (γ t))
        (hKc.comp hγc.continuousOn hB) hmarks (fun t ht => hK _ (hB t ht)) hl hl'
    · have hoff : ∀ t ∈ Icc (l : ℝ) (l + 1), J (γ t) ∉ marks n := fun t ht hmem => by
        have hA : τ (γ t) ∈ (collarBand C (Ioo (-1) 1))ᶜ := by
          refine (hside _).1.2 ?_
          rw [him]
          have := Split.neg_one_pow_mul_sin_nonneg ht
          rwa [hodd.neg_one_pow, neg_one_mul, neg_nonneg] at this
        rw [← hJ, surface_eq_collarBand] at hmem
        exact hA (collarBand_mono C (by norm_num) hmem)
      have hpre : IsPreconnected ((fun t => J (γ t)) '' Icc (l : ℝ) (l + 1)) :=
        isPreconnected_Icc.image _
          ((continuous_snd.comp h.symm.continuous).comp hγc).continuousOn
      obtain ⟨j, hjl⟩ : ∃ j : ℤ, J (γ l) ∈ markAt n '' Ioo (j : ℝ) (j + 1) := by
        obtain ⟨k, hk⟩ := (mem_marks_iff hn).1 (hK _ (hlev _ hl0).1)
        rcases (mul_ne_zero hε (show r l ≠ 0 by rcases hr1 l with e | e <;> simp [e])).lt_or_gt
          with h' | h'
        · exact ⟨k - 1, (harc _ (hlev _ hl0).1 k hk.symm).2 h'⟩
        · exact ⟨k, (harc _ (hlev _ hl0).1 k hk.symm).1 h'⟩
      have hjl' : J (γ (l + 1 : ℕ)) ∈ markAt n '' Ioo (j : ℝ) (j + 1) :=
        subset_arc hn hpre (disjoint_left.2 (by rintro _ ⟨t, ht, rfl⟩; exact hoff t ht))
          ⟨_, ⟨_, hl, rfl⟩, hjl⟩ ⟨_, hl', rfl⟩
      obtain ⟨k, hk⟩ := (mem_marks_iff hn).1 (hK _ (hlev _ hl0).1)
      obtain ⟨k', hk'⟩ := (mem_marks_iff hn).1 (hK _ (hlev _ hl1).1)
      rw [← hk, ← hk']
      rcases (mul_ne_zero hε (show r l ≠ 0 by rcases hr1 l with e | e <;> simp [e])).lt_or_gt
        with h' | h'
      · have e : markAt n ((k - 1 : ℤ) : ℝ) = markAt n ((k' - 1 : ℤ) : ℝ) :=
          (markAt_eq_of_mem_arcs hn ((harc _ (hlev _ hl0).1 k hk.symm).2 h') hjl).trans
            (markAt_eq_of_mem_arcs hn ((harc _ (hlev _ hl1).1 k' hk'.symm).2
              (show ε * r (l + 1) < 0 by rwa [← he])) hjl').symm
        have e' := congrArg (· * markAt n 1) e
        simpa [← markAt_add] using e'
      · exact (markAt_eq_of_mem_arcs hn ((harc _ (hlev _ hl0).1 k hk.symm).1 h') hjl).trans
          (markAt_eq_of_mem_arcs hn ((harc _ (hlev _ hl1).1 k' hk'.symm).1
            (show 0 < ε * r (l + 1) by rwa [← he])) hjl').symm
  refine ⟨?_, r 0, (hr1 0).symm, fun l u => ?_⟩
  · -- the circles correspond to circles of the surface and levels
    let f : {z : Circle | ((z : ℂ) ^ m).im = 0} → (marks n ×ˢ ({-1, 1} : Set ℝ) : Set _) :=
      fun z => ⟨(K (Ψ (1, z)), (a (Ψ (1, z))).2),
        hK _ (hlev _ (hlevΨ 1 z z.2)).1, (hlev _ (hlevΨ 1 z z.2)).2.1⟩
    have hf : Function.Bijective f := by
      refine ⟨fun z z' he => Subtype.ext ?_, fun ⟨⟨y, e⟩, hy, he⟩ => ?_⟩
      · obtain ⟨h1, h2⟩ := Prod.mk.inj (congrArg Subtype.val he)
        simpa using hone _ _ (hlevΨ 1 z z.2) (hlevΨ 1 z' z'.2) h1 h2
      · obtain ⟨k, rfl⟩ := (mem_marks_iff hn).1 hy
        obtain ⟨q, hq⟩ : C.collar (⟨_, hsurfpt 1 k⟩, e) ∈ range τ := by
          rw [hbd, collar_mem_boundary_iff C hC, ← hbd]
          exact mem_range_self _
        have hql : τ q ∈ collarBand C {-1, 1} := hq ▸ (collar_mem_collarBand C).2 he
        refine ⟨⟨(Ψ.symm q).2, (hlev q hql).2.2⟩, Subtype.ext ?_⟩
        show (K (Ψ (1, (Ψ.symm q).2)), (a (Ψ (1, (Ψ.symm q).2))).2) = _
        rw [← hconst (Ψ.symm q).1 _ (hlev q hql).2.2, Prod.mk.eta, Ψ.apply_symm_apply]
        refine Prod.ext ?_ (by rw [ha hq])
        have hbq : b q = h (1, markAt n k) := hτ.injective (by rw [hb q (hlev q hql).1, ha hq])
        show (h.symm (b q)).2 = _
        rw [hbq, h.symm_apply_apply]
    have hcard := Nat.card_congr (eZ.symm.trans (Equiv.ofBijective f hf))
    rw [Nat.card_fin, Nat.card_coe_set_eq, ncard_prod, ncard_marks hn,
      ncard_pair (show (-1 : ℝ) ≠ 1 by norm_num)] at hcard
    omega
  · have hl : r l = (-1) ^ l * r 0 := by
      induction l with
      | zero => simp
      | succ l ih => rw [hadj, ih, pow_succ]; ring
    have hq := hlevΨ u _ (hzero l)
    rw [← hcol _ (hlev _ hq).1, ← Prod.mk.eta (p := a _), collar_mem_collarBand, mem_singleton_iff,
      (Prod.mk.inj (hconst u _ (hzero l))).2, ← hl]

include hC in
/-- **The doubled split.** A connected proper surface that does not separate, with `n` circles of
slope `±(a, b)` on the torus, all crossed in one sense, gives a flat split with `2 n` circles: the
outside of the open band and the closed band, whose common part is two copies of the surface with
neighbouring circles on different copies. -/
theorem exists_split_of_coherent [CompactSpace M]
    (hM : TopManifold.IsTopologicalManifold 3 M) {τ : Circle × Circle → M} (hτ : IsEmbedding τ)
    (hbd : range τ = TopManifold.boundary 3 M) {a b : ℤ} (hab : IsCoprime a b)
    (hslope : HasSlope τ a b C.surface) (hconn : IsPathConnected C.surface)
    (hcompl : IsPreconnected C.surfaceᶜ) {n : ℕ} (hn : 0 < n)
    {h : Circle × Circle ≃ₜ Circle × Circle}
    (hcirc : h '' (univ ×ˢ ((fun k : ℕ => Circle.exp (2 * π * k / n)) '' Iio n)) = τ ⁻¹' C.surface)
    {ε : ℝ}
    (hright : ∀ k : ℤ, ∀ᶠ x in 𝓝[>] (k : ℝ), ∃ (s : C.surface) (r : ℝ), 0 < ε * r ∧
      τ (h (1, Circle.exp (2 * π * x / n))) = C.collar (s, r))
    (hleft : ∀ k : ℤ, ∀ᶠ x in 𝓝[<] (k : ℝ), ∃ (s : C.surface) (r : ℝ), ε * r < 0 ∧
      τ (h (1, Circle.exp (2 * π * x / n))) = C.collar (s, r)) :
    ∃ (P : Split M) (R : C(M, M)) (Ψ : Circle × Circle ≃ₜ Circle × Circle),
      P.num = n ∧ (∀ q, P.torus q = τ (Ψ q)) ∧
      (((Ψ : C(Circle × Circle, Circle × Circle)).comp ⟨fun u => (u, 1), by fun_prop⟩).Homotopic
          ⟨fun z => (z ^ a, z ^ b), by fun_prop⟩ ∨
        ((Ψ : C(Circle × Circle, Circle × Circle)).comp ⟨fun u => (u, 1), by fun_prop⟩).Homotopic
          ⟨fun z => (z ^ (-a), z ^ (-b)), by fun_prop⟩) ∧
      P.pieceOne = R ⁻¹' (collarBand C (Ioo (-1) 1))ᶜ ∧
      P.pieceTwo = R ⁻¹' collarBand C (Icc (-1) 1) ∧
      P.surface = R ⁻¹' collarBand C {-1, 1} ∧ (∀ q, R (τ q) = τ q) ∧
      R.HomotopicRel (ContinuousMap.id M) (range τ) ∧ (∃ e : C(M, M), ∀ y, R (e y) = y) ∧
      range P.torus = TopManifold.boundary 3 M ∧
      IsPathConnected P.pieceOne ∧ IsPathConnected P.pieceTwo ∧
      (∀ c : ℝ, IsPathConnected (R ⁻¹' collarBand C {c})) ∧
      (∀ A : Set M, Manifold3.IsPi1Injective A → Manifold3.IsPi1Injective (R ⁻¹' A)) ∧
      (∃ sg : ℝ, (sg = 1 ∨ sg = -1) ∧
        ∀ l u, P.circle l u ∈ R ⁻¹' collarBand C {(-1) ^ l * sg}) ∧
      (∀ l, IsPathConnected (P.tubedAt l)) ∧
      ∀ y ∈ P.surface, y ∉ range P.collar →
        ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2) × ℝ), y ∈ Φ.source ∧
          ∀ z ∈ Φ.source, (z ∈ P.pieceOne ↔ 0 ≤ (Φ z).2) ∧ (z ∈ P.pieceTwo ↔ (Φ z).2 ≤ 0) := by
  have := hM.t2Space
  have := hM.locallyPathConnectedSpace
  have h₁ : IsClosed (collarBand C (Ioo (-1) 1))ᶜ := (isOpen_collarBand C isOpen_Ioo).isClosed_compl
  have h₂ : IsClosed (collarBand C (Icc (-1) 1)) := isClosed_collarBand C isCompact_Icc
  have hu : (collarBand C (Ioo (-1) 1))ᶜ ∪ collarBand C (Icc (-1) 1) = univ :=
    eq_univ_of_forall fun x => (em (x ∈ collarBand C (Ioo (-1) 1))).symm.imp id
      fun hx => collarBand_mono C Ioo_subset_Icc_self hx
  have hint := compl_collarBand_inter C
  obtain ⟨ι, _, γ, hinj, hdis, hU⟩ := exists_circleFamily hτ hbd (hint ▸ h₁.inter h₂)
    fun x hx hxT => by
      obtain ⟨Φ, hxΦ, h0, hΦ⟩ := exists_bandChart_boundary C hC hx (hbd ▸ hxT)
      refine ⟨Φ, hxΦ, h0, fun y hy => ?_⟩
      rw [← hint, mem_inter_iff, (hΦ y hy).1, (hΦ y hy).2, le_antisymm_iff, and_comm]
  have hlevslope := hasSlope_collarBand C hC hτ hbd hslope
    ((finite_singleton (1 : ℝ)).insert (-1))
  obtain ⟨q₀, hq₀⟩ : ∃ q₀, τ q₀ ∈ collarBand C {-1, 1} := by
    have hs : τ (h (1, Circle.exp (2 * π * (0 : ℕ) / n))) ∈ C.surface :=
      hcirc.subset ⟨_, ⟨mem_univ _, ⟨0, hn, rfl⟩⟩, rfl⟩
    obtain ⟨q, hq⟩ : C.collar (⟨_, hs⟩, 1) ∈ range τ := by
      rw [hbd, collar_mem_boundary_iff C hC, ← hbd]
      exact mem_range_self _
    exact ⟨q, hq ▸ (collar_mem_collarBand C).2 (by simp)⟩
  have : Nonempty ι := by
    obtain ⟨i, -⟩ := mem_iUnion.1 (hU.symm.subset hq₀)
    exact ⟨i⟩
  have hess : ∀ i, ¬ (γ i).Nullhomotopic := fun i => by
    rcases hlevslope (γ i) (hinj i) (fun z => hU.subset (mem_iUnion.2 ⟨i, z, rfl⟩)) with h | h
    · exact not_nullhomotopic_of_homotopic_zpow hab h
    · exact not_nullhomotopic_of_homotopic_zpow hab.neg_neg h
  obtain ⟨n', g, hn', hg⟩ := exists_homeomorph_parallelCircles γ hinj hdis hess
  rw [hU, ← hint] at hg
  have hτg : IsEmbedding (τ ∘ g) := hτ.comp g.isEmbedding
  have hbdg : range (τ ∘ g) = TopManifold.boundary 3 M := by
    rw [EquivLike.range_comp, hbd]
  have hcharts : ∀ x ∈ (collarBand C (Ioo (-1) 1))ᶜ ∩ collarBand C (Icc (-1) 1),
      x ∈ TopManifold.boundary 3 M →
      ∃ Φ : OpenPartialHomeomorph M (EuclideanHalfSpace 3), x ∈ Φ.source ∧ (Φ x).1 0 = 0 ∧
        ∀ y ∈ Φ.source, (y ∈ (collarBand C (Ioo (-1) 1))ᶜ ↔ 0 ≤ (Φ y).1 2) ∧
          (y ∈ collarBand C (Icc (-1) 1) ↔ (Φ y).1 2 ≤ 0) := fun x hx hxb =>
    exists_bandChart_boundary C hC (hint ▸ hx) hxb
  obtain ⟨m, c, hm, -, hside⟩ := exists_turn_alternating hτg hbdg h₁ h₂ hu
    (fun x hx hxT => hcharts x hx (hbdg ▸ hxT)) hn' (by
      rw [preimage_comp, ← hg, preimage_image_eq _ g.injective])
  let Ψ : Circle × Circle ≃ₜ Circle × Circle :=
    ((Homeomorph.refl Circle).prodCongr (Homeomorph.mulLeft c)).trans g
  have hbdΨ : range (τ ∘ Ψ) = TopManifold.boundary 3 M := by
    rw [EquivLike.range_comp, hbd]
  obtain ⟨rfl, sg, hsg, hcircles⟩ := doubled_circles C hC hτ hbd hn (h := h) hcirc hright hleft hm Ψ
    fun q => hside q.1 q.2
  obtain ⟨P, e, R, H, hnum, htorus, hP₁, hP₂, hRe, hH0, hH1, hRH, hRτ,
      ⟨K, hK0, hK1, hKτ⟩, hPflat⟩ :=
    exists_split_of_straight hM (hτ.comp Ψ.isEmbedding) hbdΨ h₁ h₂ hu hm
      (fun q => hside q.1 q.2) (fun x hx hxT => hcharts x hx (hbdΨ ▸ hxT))
      (fun x hx hxT => exists_bandChart C hC (hint ▸ hx) (hbdΨ ▸ hxT))
  have hsurf : P.surface = R ⁻¹' collarBand C {-1, 1} := by
    rw [Split.surface, hP₁, hP₂, ← preimage_inter, hint]
  have hRτ' : ∀ q, R (τ q) = τ q := fun q => by simpa using hRτ (Ψ.symm q)
  have hpc : ∀ A : Set M, IsPathConnected A → IsPathConnected (R ⁻¹' A) := fun A hA =>
    isPathConnected_preimage_section hRe hH0 hH1 hRH hA
  have hhalf : ∀ c : ℝ, IsPathConnected (R ⁻¹' collarBand C {c}) := fun c =>
    hpc _ (isPathConnected_collarBand C hconn (isPathConnected_singleton c))
  have hcirc' : ∀ l u, P.circle l u ∈ R ⁻¹' collarBand C {(-1) ^ l * sg} := fun l u => by
    rw [mem_preimage, show P.circle l u = P.torus (u, Circle.exp (π * l / P.num)) from rfl,
      htorus, hnum, Function.comp_apply, hRτ']
    exact hcircles l u
  refine ⟨P, R, Ψ, hnum, fun q => htorus q, hlevslope _ ?_ fun z => ?_, hP₁, hP₂, hsurf,
    hRτ', ?_, ⟨⟨e, e.continuous⟩, hRe⟩, ?_,
    hP₁ ▸ hpc _ (isPathConnected_compl_collarBand C hconn.nonempty hcompl),
    hP₂ ▸ hpc _ (isPathConnected_collarBand C hconn
      ((convex_Icc (-1 : ℝ) 1).isPathConnected (nonempty_Icc.2 (by norm_num)))),
    hhalf, fun A hA => isPi1Injective_preimage_section hRe hH0 hH1 hRH hA, ⟨sg, hsg, hcirc'⟩,
    fun l => ?_, hPflat⟩
  · exact fun u v huv => congrArg Prod.fst (Ψ.injective huv)
  · exact hint.subset ⟨(hside z 1).1.2 (by simp), (hside z 1).2.2 (by simp)⟩
  · refine ⟨{ toContinuousMap := K, map_zero_left := hK0, map_one_left := hK1, prop' := ?_ }⟩
    rintro t _ ⟨q, rfl⟩
    show K (t, τ q) = R (τ q)
    have hq := hKτ t (Ψ.symm q)
    simp only [Function.comp_apply, Homeomorph.apply_symm_apply] at hq
    rw [hq, hRτ']
  · rw [show (P.torus : Circle × Circle → M) = τ ∘ Ψ from funext htorus, hbdΨ]
  · -- the annulus joins the two copies
    have hann : IsPathConnected (P.annulus l) := by
      refine IsPathConnected.image ?_ (P.torus.continuous.comp (continuous_fst.prodMk
        (Circle.exp.continuous.comp (by fun_prop))))
      have hI : IsPathConnected (Icc (l : ℝ) (l + 1)) :=
        (convex_Icc _ _).isPathConnected (nonempty_Icc.2 (by linarith))
      refine ⟨((1 : Circle), (l : ℝ)), ⟨mem_univ _, le_rfl, by linarith⟩, fun {p} hp => ?_⟩
      obtain ⟨γ, hγ⟩ := hI.joinedIn (l : ℝ) ⟨le_rfl, by linarith⟩ p.2 hp.2
      exact ⟨(PathConnectedSpace.somePath (1 : Circle) p.1).prod γ,
        fun t => ⟨mem_univ _, hγ t⟩⟩
    have hend : ∀ i : ℕ, (i : ℝ) ∈ Icc (l : ℝ) (l + 1) → P.circle i 1 ∈ P.annulus l :=
      fun i hi => ⟨(1, i), ⟨mem_univ _, hi⟩, rfl⟩
    have e : P.tubedAt l = R ⁻¹' collarBand C {(-1) ^ l * sg} ∪ P.annulus l ∪
        R ⁻¹' collarBand C {(-1) ^ (l + 1) * sg} := by
      have hpair : collarBand C {-1, 1} = collarBand C {(-1) ^ l * sg} ∪
          collarBand C {(-1) ^ (l + 1) * sg} := by
        rw [collarBand, collarBand, collarBand, ← image_union, ← prod_union, singleton_union]
        congr 2
        rw [pow_succ]
        rcases hsg with rfl | rfl <;> rcases neg_one_pow_eq_or ℝ l with e | e <;>
          simp [e, pair_comm]
      rw [Split.tubedAt, hsurf, hpair, preimage_union, union_right_comm]
    rw [e]
    refine ((hhalf _).union hann ⟨P.circle l 1, hcirc' l 1, hend l ⟨le_rfl, by linarith⟩⟩).union
      (hhalf _) ⟨P.circle (l + 1) 1, .inr (hend (l + 1) ⟨by simp, by simp⟩), hcirc' (l + 1) 1⟩

end CyclicSurgery
