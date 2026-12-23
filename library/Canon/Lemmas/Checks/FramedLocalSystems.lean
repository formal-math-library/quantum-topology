import Canon.Lemmas.FockGoncharov.WeylImage
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting

/-!
# Framings of a local system at its punctures

Fock and Goncharov (moduli spaces of local systems, p. 8 and p. 36) choose a framing at a puncture
by a flag over a nearby point that is invariant under the monodromy around the puncture; over a
generic local system there are as many framings as the `n`-th power of the order of the Weyl group,
for `n` punctures. Here both are proved for `FockGoncharov.FramedLocalSystem`.

## Main statements

* `Checks.FramedLocalSystems.exists_framings`: up to equality near the punctures, the framings of
  a local system are the families of flags fixed by the monodromies around the punctures.
* `Checks.FramedLocalSystems.ncard_fixed`: for monodromies with `m` different eigenvalues there are
  `m ! ^ n` of them.
-/

open CategoryTheory Filter FockGoncharov HigherTeichmuller Matrix Topology
open scoped MatrixGroups unitInterval

noncomputable section

namespace Checks.FramedLocalSystems

universe u v

variable {K : Type v} [Field K] {m : ℕ} {M : Type u} [TopologicalSpace M] {P : Finset M} {p : P}
  {φ : ℂ → M}

/-- The map `φ` is a coordinate on an open disc around the puncture `p` without other punctures:
the disc is the plane in it, and `p` the origin. -/
structure IsDisc (p : P) (φ : ℂ → M) : Prop where
  isOpenEmbedding : IsOpenEmbedding φ
  apply_zero : φ 0 = p
  eq_zero_of_mem : ∀ z, φ z ∈ P → z = 0

/-- The plane is such a disc around its origin. -/
theorem isDisc_id : IsDisc (⟨0, Finset.mem_singleton_self 0⟩ : ({0} : Finset ℂ)) id :=
  ⟨IsOpenEmbedding.id, rfl, fun _ => Finset.mem_singleton.1⟩

namespace IsDisc

/-- The universal covering of the punctured disc, by the exponential function. -/
def cover (h : IsDisc p φ) (w : ℂ) : ↥((P : Set M)ᶜ) :=
  ⟨φ (Complex.exp w), fun hw => Complex.exp_ne_zero w (h.eq_zero_of_mem _ hw)⟩

/-- The covering of the punctured disc is continuous. -/
theorem continuous_cover (h : IsDisc p φ) : Continuous h.cover :=
  (h.isOpenEmbedding.continuous.comp Complex.continuous_exp).subtype_mk _

/-- Two points of the plane have the same image in the punctured disc exactly when their
exponentials are equal. -/
theorem cover_eq_cover (h : IsDisc p φ) {a b : ℂ} :
    h.cover a = h.cover b ↔ Complex.exp a = Complex.exp b := by
  rw [cover, cover, Subtype.mk.injEq, h.isOpenEmbedding.injective.eq_iff]

/-- The loop `t ↦ φ (exp (2 π i t))` around the puncture. -/
def circle (h : IsDisc p φ) : Path (h.cover 0) (h.cover 0) where
  toFun t := h.cover (t * (2 * Real.pi * Complex.I))
  continuous_toFun := h.continuous_cover.comp (by fun_prop)
  source' := by simp
  target' := by simp [cover_eq_cover, Complex.exp_two_pi_mul_I]

/-- The transport along the image of the paths from `a` to `b` in the covering. -/
def along (h : IsDisc p φ) {G : Type*} [Group G]
    (ρ : FundamentalGroupoid ↥((P : Set M)ᶜ) ⥤ SingleObj G) (a b : ℂ) : G :=
  transport ρ ((PathConnectedSpace.somePath a b).map h.continuous_cover)

section Transport

variable {G : Type*} [Group G] (ρ : FundamentalGroupoid ↥((P : Set M)ᶜ) ⥤ SingleObj G)

/-- The transport along a path that lifts to the covering depends only on the ends of the lifted
path. -/
theorem transport_eq_along (h : IsDisc p φ) {a b : ℂ} (δ : Path a b) {x y : ↥((P : Set M)ᶜ)}
    (γ : Path x y) (hγ : ∀ t, γ t = h.cover (δ t)) : transport ρ γ = h.along ρ a b := by
  obtain rfl : h.cover a = x := by simpa using (hγ 0).symm
  obtain rfl : h.cover b = y := by simpa using (hγ 1).symm
  obtain rfl : γ = δ.map h.continuous_cover := Path.ext (funext hγ)
  exact congrArg ρ.map (congrArg FundamentalGroupoid.fromPath (Quotient.sound
    ((SimplyConnectedSpace.paths_homotopic δ (PathConnectedSpace.somePath a b)).map
      ⟨h.cover, h.continuous_cover⟩)))

/-- Transport from `a` to `b` and then from `b` to `c` is transport from `a` to `c`. -/
theorem along_mul (h : IsDisc p φ) (a b c : ℂ) :
    h.along ρ b c * h.along ρ a b = h.along ρ a c := by
  rw [← h.transport_eq_along ρ ((PathConnectedSpace.somePath a b).trans
    (PathConnectedSpace.somePath b c)) (Path.map _ h.continuous_cover) fun _ => rfl, Path.map_trans]
  exact (ρ.map_comp (FundamentalGroupoid.fromPath ⟦_⟧) (FundamentalGroupoid.fromPath ⟦_⟧)).symm

/-- The covering has period `2 π i`, and so has the transport. -/
theorem along_add (h : IsDisc p φ) (a b : ℂ) :
    h.along ρ (a + 2 * Real.pi * Complex.I) (b + 2 * Real.pi * Complex.I) = h.along ρ a b := by
  refine (h.transport_eq_along ρ ((PathConnectedSpace.somePath a b).map
    (f := fun w => w + 2 * Real.pi * Complex.I) (by fun_prop))
    ((PathConnectedSpace.somePath a b).map h.continuous_cover) fun t => ?_).symm
  simp [cover_eq_cover, Complex.exp_add, Complex.exp_two_pi_mul_I]

/-- The monodromy around the puncture is the transport from `0` to `2 π i`. -/
theorem transport_circle (h : IsDisc p φ) :
    transport ρ h.circle = h.along ρ 0 (2 * Real.pi * Complex.I) :=
  h.transport_eq_along ρ ⟨⟨fun t => t * (2 * Real.pi * Complex.I), by fun_prop⟩, by simp, by simp⟩
    _ fun _ => rfl

/-- A turn around the puncture multiplies the transport by the monodromy. -/
theorem along_zero_add (h : IsDisc p φ) (b : ℂ) :
    h.along ρ 0 (b + 2 * Real.pi * Complex.I) = h.along ρ 0 b * transport ρ h.circle := by
  rw [h.transport_circle, ← h.along_mul ρ 0 (2 * Real.pi * Complex.I), ← h.along_add ρ 0 b,
    zero_add]

/-- A path of the punctured disc lifts to the covering. -/
theorem exists_transport_eq (h : IsDisc p φ) (a : ℂ) {y : ↥((P : Set M)ᶜ)} (γ : Path (h.cover a) y)
    (hγ : ∀ t, (γ t : M) ∈ Set.range φ) : ∃ b, h.cover b = y ∧ transport ρ γ = h.along ρ a b := by
  let ψ := h.isOpenEmbedding.toIsEmbedding.toHomeomorph
  have hψ : ∀ t, φ (ψ.symm ⟨γ t, hγ t⟩) = γ t := fun t =>
    congrArg Subtype.val (ψ.apply_symm_apply ⟨γ t, hγ t⟩)
  let α : C(I, {z : ℂ // z ≠ 0}) := ⟨fun t => ⟨ψ.symm ⟨γ t, hγ t⟩, fun h0 => (γ t).2 <| by
    rw [← hψ t, h0, h.apply_zero]
    exact p.2⟩, by fun_prop⟩
  have hα : α 0 = ⟨Complex.exp a, Complex.exp_ne_zero a⟩ :=
    Subtype.ext <| h.isOpenEmbedding.injective <| (hψ 0).trans (congrArg Subtype.val γ.source)
  let δ := Complex.isCoveringMap_exp.liftPath α a hα
  have hδ : ∀ t, h.cover (δ t) = γ t := fun t => Subtype.ext <| by
    rw [← hψ t]
    exact congrArg φ (congrArg Subtype.val (congrFun
      (Complex.isCoveringMap_exp.liftPath_lifts α a hα) t))
  exact ⟨δ 1, (hδ 1).trans γ.target, h.transport_eq_along ρ
    ⟨δ, Complex.isCoveringMap_exp.liftPath_zero α a hα, rfl⟩ γ fun t => (hδ t).symm⟩

end Transport

/-- What holds near the puncture holds on a half plane of the covering, and conversely. -/
theorem eventually_iff (h : IsDisc p φ) {Q : ↥((P : Set M)ᶜ) → Prop} :
    (∀ᶠ y in comap Subtype.val (𝓝 (p : M)), Q y) ↔ ∃ R : ℝ, ∀ b : ℂ, b.re < R → Q (h.cover b) := by
  rw [← h.apply_zero, ← h.isOpenEmbedding.map_nhds_eq]
  constructor
  · intro hQ
    obtain ⟨U, hU, hUQ⟩ := hQ
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
    refine ⟨Real.log ε, fun b hb => hUQ (hεU ?_)⟩
    rw [mem_ball_zero_iff, Complex.norm_exp]
    exact (Real.lt_log_iff_exp_lt hε).1 hb
  · rintro ⟨R, hR⟩
    refine ⟨φ '' Metric.ball 0 (Real.exp R),
      image_mem_map (Metric.ball_mem_nhds 0 (Real.exp_pos R)), ?_⟩
    rintro y ⟨z, hz, hzy⟩
    have hz0 : z ≠ 0 := by
      rintro rfl
      exact y.2 (hzy ▸ h.apply_zero ▸ p.2)
    have e : h.cover (Complex.log z) = y :=
      Subtype.ext ((congrArg φ (Complex.exp_log hz0)).trans hzy)
    refine e ▸ hR _ ?_
    rw [Complex.log_re, Real.log_lt_iff_lt_exp (norm_pos_iff.2 hz0)]
    exact mem_ball_zero_iff.1 hz

/-- Points of the covering over one point of the disc have the same real part. -/
theorem re_eq_of_cover_eq (h : IsDisc p φ) {a b : ℂ} (e : h.cover a = h.cover b) : a.re = b.re := by
  have := congrArg norm (h.cover_eq_cover.1 e)
  rwa [Complex.norm_exp, Complex.norm_exp, Real.exp_eq_exp] at this

/-- The framing of `L` at `p` is **given by the flag** `F` over the base point of the disc: near `p`
its flags are those that come from `F` by transport along the paths of the disc. -/
def HasFlag (h : IsDisc p φ) (L : FramedLocalSystem K m P) (F : Flag K m) : Prop :=
  ∀ᶠ y in comap Subtype.val (𝓝 (p : M)), ∀ γ : Path (h.cover 0) y,
    (∀ t, (γ t : M) ∈ Set.range φ) → L.flag p y = transport L.localSystem γ • F

/-- The framing is given by the flag `F` exactly when on a half plane of the covering its flags are
those that transport from `0` makes of `F`. -/
theorem hasFlag_iff (h : IsDisc p φ) {L : FramedLocalSystem K m P} {F : Flag K m} :
    h.HasFlag L F ↔ ∃ R : ℝ, ∀ b : ℂ, b.re < R →
      L.flag p (h.cover b) = h.along L.localSystem 0 b • F := by
  rw [HasFlag, h.eventually_iff]
  refine exists_congr fun R => ⟨fun hR b hb => ?_, fun hR b hb γ hγ => ?_⟩
  · exact hR b hb ((PathConnectedSpace.somePath 0 b).map h.continuous_cover) fun t => ⟨_, rfl⟩
  · obtain ⟨b', hb', e⟩ := h.exists_transport_eq L.localSystem 0 γ hγ
    rw [e, ← hb', hR b' (h.re_eq_of_cover_eq hb' ▸ hb)]

/-- Far out in the covering the flags of a framing are carried to one another. -/
theorem exists_flat (h : IsDisc p φ) (L : FramedLocalSystem K m P) :
    ∃ R : ℝ, ∀ a b : ℂ, a.re < R → b.re < R →
      L.flag p (h.cover b) = h.along L.localSystem a b • L.flag p (h.cover a) := by
  obtain ⟨U, hU, hflat⟩ := L.flag_flat p
  obtain ⟨R, hR⟩ := h.eventually_iff.1 (preimage_mem_comap hU)
  refine ⟨R, fun a b ha hb => ?_⟩
  let δ : Path a b :=
    ⟨⟨fun t => (1 - (t : ℝ) : ℝ) • a + (t : ℝ) • b, by fun_prop⟩, by simp, by simp⟩
  rw [← h.transport_eq_along L.localSystem δ (δ.map h.continuous_cover) fun _ => rfl]
  exact hflat _ _ _ fun t => hR (δ t) (convex_halfSpace_re_lt R ha hb (by linarith [t.2.2]) t.2.1
    (by ring))

/-- **Every framing is given by exactly one flag over the base point.** -/
theorem existsUnique_hasFlag (h : IsDisc p φ) (L : FramedLocalSystem K m P) :
    ∃! F, h.HasFlag L F := by
  obtain ⟨R, hR⟩ := h.exists_flat L
  let a : ℂ := ((R - 1 : ℝ) : ℂ)
  have ha : a.re < R := by simp [a]
  refine ⟨(h.along L.localSystem 0 a)⁻¹ • L.flag p (h.cover a), h.hasFlag_iff.2 ⟨R, fun b hb => ?_⟩,
    fun F hF => ?_⟩
  · rw [hR a b ha hb, ← h.along_mul L.localSystem 0 a b, mul_smul, smul_inv_smul]
  · obtain ⟨R', hR'⟩ := h.hasFlag_iff.1 hF
    let b : ℂ := ((min R R' - 1 : ℝ) : ℂ)
    have hb : b.re < R := by rw [Complex.ofReal_re]; linarith [min_le_left R R']
    have hb' : b.re < R' := by rw [Complex.ofReal_re]; linarith [min_le_right R R']
    rw [eq_inv_smul_iff, hR b a hb ha, hR' b hb', ← mul_smul, h.along_mul]

/-- **That flag is invariant under the monodromy around the puncture.** -/
theorem HasFlag.circle_smul {h : IsDisc p φ} {L : FramedLocalSystem K m P} {F : Flag K m}
    (hF : h.HasFlag L F) : transport L.localSystem h.circle • F = F := by
  obtain ⟨R, hR⟩ := h.hasFlag_iff.1 hF
  let b : ℂ := ((R - 1 : ℝ) : ℂ)
  have hb : b.re < R := by simp [b]
  have e : h.cover (b + 2 * Real.pi * Complex.I) = h.cover b := by
    simp [cover_eq_cover, Complex.exp_add, Complex.exp_two_pi_mul_I]
  have h1 := hR (b + 2 * Real.pi * Complex.I) (by simpa using hb)
  rw [e, hR b hb, h.along_zero_add, mul_smul] at h1
  exact (smul_left_cancel _ h1).symm

/-- A flag invariant under the monodromy has the same transport to all points of the covering over
one point. -/
theorem along_smul_eq (h : IsDisc p φ)
    (ρ : FundamentalGroupoid ↥((P : Set M)ᶜ) ⥤ SingleObj PGL(m, K)) {F : Flag K m}
    (hF : transport ρ h.circle • F = F) {a b : ℂ} (e : h.cover a = h.cover b) :
    h.along ρ 0 a • F = h.along ρ 0 b • F := by
  have step (c : ℂ) : h.along ρ 0 (c + 2 * Real.pi * Complex.I) • F = h.along ρ 0 c • F := by
    rw [h.along_zero_add, mul_smul, hF]
  obtain ⟨n, rfl⟩ := Complex.exp_eq_exp_iff_exists_int.1 (h.cover_eq_cover.1 e)
  clear e
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    exact (congrArg (h.along ρ 0 · • F) (by push_cast; ring)).trans ((step _).trans ih)
  | pred n ih =>
    exact (step _).symm.trans ((congrArg (h.along ρ 0 · • F) (by push_cast; ring)).trans ih)

end IsDisc

/-- **The framings of a local system at its punctures are the flags fixed by the monodromies.**
Let `h p` be a disc around each puncture `p` without other punctures. A framing of `ρ` is given by
one flag over the base point of each disc, framings with the same flags are those that agree near
the punctures, and the families of flags that occur are those invariant under the monodromies
around the punctures. -/
theorem exists_framings {φ : P → ℂ → M} (h : ∀ p, IsDisc p (φ p))
    (ρ : FundamentalGroupoid ↥((P : Set M)ᶜ) ⥤ SingleObj PGL(m, K)) :
    ∃ Θ : {L : FramedLocalSystem K m P // L.localSystem = ρ} → P → FockGoncharov.Flag K m,
      (∀ L p, (h p).HasFlag L.1 (Θ L p)) ∧
      (∀ L L', Θ L = Θ L' ↔
        ∀ p : P, ∀ᶠ y in comap Subtype.val (𝓝 (p : M)), L.1.flag p y = L'.1.flag p y) ∧
      Set.range Θ = {F | ∀ p, transport ρ (h p).circle • F p = F p} := by
  choose! Θ hΘ huniq using fun (L : {L : FramedLocalSystem K m P // L.localSystem = ρ}) p =>
    (h p).existsUnique_hasFlag L.1
  refine ⟨Θ, hΘ, fun L L' => ⟨fun e p => ?_, fun e => funext fun p => ?_⟩, Set.ext fun F =>
    ⟨?_, fun hF => ?_⟩⟩
  · obtain ⟨R, hR⟩ := (h p).hasFlag_iff.1 (hΘ L p)
    obtain ⟨R', hR'⟩ := (h p).hasFlag_iff.1 (hΘ L' p)
    refine (h p).eventually_iff.2 ⟨min R R', fun b hb => ?_⟩
    rw [hR b (hb.trans_le (min_le_left R R')), hR' b (hb.trans_le (min_le_right R R')), e, L.2,
      L'.2]
  · refine (huniq L p (Θ L' p) ?_).symm
    filter_upwards [e p, hΘ L' p] with y hy hF γ hγ
    rw [hy, hF γ hγ, L.2, L'.2]
  · rintro ⟨L, rfl⟩ p
    exact L.2 ▸ (hΘ L p).circle_smul
  · classical
    let β (p : P) (y : ↥((P : Set M)ᶜ)) : FockGoncharov.Flag K m :=
      if hy : ∃ b, (h p).cover b = y then (h p).along ρ 0 hy.choose • F p else (1 : GL (Fin m) K)
    have hβ : ∀ p b, β p ((h p).cover b) = (h p).along ρ 0 b • F p := fun p b => by
      have hy : ∃ b', (h p).cover b' = (h p).cover b := ⟨b, rfl⟩
      exact (dif_pos hy).trans ((h p).along_smul_eq ρ (hF p) hy.choose_spec)
    let L : FramedLocalSystem K m P := ⟨ρ, β, fun p => ⟨Set.range (φ p), ?_, fun x y γ hγ => ?_⟩⟩
    · exact ⟨⟨L, rfl⟩, funext fun p => (huniq ⟨L, rfl⟩ p (F p)
        ((h p).hasFlag_iff.2 ⟨0, fun b _ => hβ p b⟩)).symm⟩
    · exact (h p).isOpenEmbedding.isOpen_range.mem_nhds ⟨0, (h p).apply_zero⟩
    · obtain ⟨z, hz⟩ := hγ 0
      rw [γ.source] at hz
      have hz0 : z ≠ 0 := by
        rintro rfl
        exact x.2 (hz ▸ (h p).apply_zero ▸ p.2)
      obtain rfl : (h p).cover (Complex.log z) = x :=
        Subtype.ext ((congrArg (φ p) (Complex.exp_log hz0)).trans hz)
      obtain ⟨b, rfl, e⟩ := (h p).exists_transport_eq ρ _ γ hγ
      rw [hβ, hβ, e, ← mul_smul, (h p).along_mul]

/-- The classes of the permutation matrices are different flags. -/
theorem injective_permGL (g : GL (Fin m) K) : Function.Injective fun w : Equiv.Perm (Fin m) =>
    ((g * permGL w : GL (Fin m) K) : FockGoncharov.Flag K m) := by
  have key : ∀ v w : Equiv.Perm (Fin m), ((g * permGL v : GL (Fin m) K) : FockGoncharov.Flag K m) =
      (g * permGL w : GL (Fin m) K) → ∀ i j, v i = w j → i ≤ j := fun v w e i j hij => by
    by_contra hlt
    have hB := QuotientGroup.eq.1 e
    rw [_root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left] at hB
    have h0 : ((1 : Matrix (Fin m) (Fin m) K).submatrix v id *
        (1 : Matrix (Fin m) (Fin m) K).submatrix id w) i j = 0 := hB (not_le.1 hlt)
    rw [← submatrix_mul _ _ v id w Function.bijective_id, one_mul, submatrix_apply, hij,
      one_apply_eq] at h0
    exact one_ne_zero h0
  intro v w e
  refine Equiv.ext fun j => ?_
  obtain ⟨i, hi⟩ := v.surjective (w j)
  rw [← hi, le_antisymm (key v w e i j hi) (key w v e.symm j i hi.symm)]

/-- The flags fixed by a matrix with `m` different eigenvalues are those spanned by its eigenlines
in some order, so that there are `m !` of them, the order of the Weyl group. -/
theorem ncard_fixed_flags {d : Fin m → Kˣ} (hd : Function.Injective d) (g : GL (Fin m) K) :
    {F : FockGoncharov.Flag K m |
      ProjGenLinGroup.mk (g * diagonalGL d * g⁻¹) • F = F}.ncard = Nat.factorial m := by
  have hrange : {F : FockGoncharov.Flag K m | ProjGenLinGroup.mk (g * diagonalGL d * g⁻¹) • F = F} =
      Set.range fun w : Equiv.Perm (Fin m) =>
        ((g * permGL w : GL (Fin m) K) : FockGoncharov.Flag K m) := by
    refine Set.Subset.antisymm (fun F hF => ?_) ?_
    · induction F using QuotientGroup.induction_on with
      | H a =>
        have hU := (projGenLinGroup_smul_flag_eq_iff _ a).1 hF
        set U := a⁻¹ * (g * diagonalGL d * g⁻¹) * a
        set H := a⁻¹ * g
        have e : U * H = H * diagonalGL d := by simp only [U, H]; group
        have hlast : ∀ i, ∃ k, (U : Matrix (Fin m) (Fin m) K) k k = d i ∧
            ∀ l, k < l → (H : Matrix (Fin m) (Fin m) K) l i = 0 := fun i => by
          classical
          obtain ⟨l, hl⟩ : ∃ l, (H : Matrix (Fin m) (Fin m) K) l i ≠ 0 := by
            by_contra! h0
            exact H.det_ne_zero (det_eq_zero_of_column_eq_zero i h0)
          obtain ⟨k, hk, hmax⟩ := (Finset.univ.filter fun l =>
            (H : Matrix (Fin m) (Fin m) K) l i ≠ 0).exists_max_image id ⟨l, by simpa using hl⟩
          have hk0 : ∀ l, k < l → (H : Matrix (Fin m) (Fin m) K) l i = 0 := fun l hkl => by
            by_contra h
            exact hkl.not_ge (hmax l (by simpa using h))
          refine ⟨k, mul_right_cancel₀ (Finset.mem_filter.1 hk).2 ?_, hk0⟩
          have h1 : ((U : Matrix (Fin m) (Fin m) K) * (H : Matrix (Fin m) (Fin m) K)) k i =
            ((H : Matrix (Fin m) (Fin m) K) * diagonal fun i => (d i : K)) k i :=
            congrArg (fun A : GL (Fin m) K => (A : Matrix (Fin m) (Fin m) K) k i) e
          rw [mul_diagonal, Matrix.mul_apply, Finset.sum_eq_single k, mul_comm _ (d i : K)] at h1
          · exact h1
          · intro l _ hlk
            rcases lt_or_gt_of_ne hlk with h | h
            · rw [show (U : Matrix (Fin m) (Fin m) K) k l = 0 from hU h, zero_mul]
            · rw [hk0 l h, mul_zero]
          · simp
        choose k hk hk0 using hlast
        have hkinj : Function.Injective k := fun i j hij =>
          hd (Units.ext ((hk i).symm.trans (hij ▸ hk j)))
        let w := (Equiv.ofBijective k (Finite.injective_iff_bijective.1 hkinj)).symm
        refine ⟨w, (QuotientGroup.eq.2 ?_).symm⟩
        rw [← mul_assoc]
        intro l j hlj
        show ((H * permGL w : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) l j = 0
        rw [mul_permGL, submatrix_apply]
        refine hk0 _ _ ?_
        rw [show k (w j) = j from (Equiv.ofBijective k _).apply_symm_apply j]
        exact hlj
    · rintro _ ⟨w, rfl⟩
      refine (projGenLinGroup_smul_flag_eq_iff _ _).2 ?_
      rw [show (g * permGL w)⁻¹ * (g * diagonalGL d * g⁻¹) * (g * permGL w) =
        (permGL w)⁻¹ * (diagonalGL d * permGL w) by group]
      intro i j hij
      show ((1 : Matrix (Fin m) (Fin m) K).submatrix w id *
        ((diagonalGL d * permGL w : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)) i j = 0
      rw [mul_permGL, ← submatrix_mul _ _ w id w Function.bijective_id, one_mul, submatrix_apply]
      exact diagonal_apply_ne _ (w.injective.ne (ne_of_gt hij))
  rw [hrange, Set.ncard_range_of_injective (injective_permGL g), Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_fin]

/-- **Over a generic local system there are `m ! ^ n` framings**, for `n` punctures: if each
monodromy around a puncture has `m` different eigenvalues, this is the number of the families of
invariant flags, to which the framings correspond by `exists_framings`. -/
theorem ncard_fixed {φ : P → ℂ → M} (h : ∀ p, IsDisc p (φ p))
    (ρ : FundamentalGroupoid ↥((P : Set M)ᶜ) ⥤ SingleObj PGL(m, K))
    (hρ : ∀ p, ∃ (g : GL (Fin m) K) (d : Fin m → Kˣ), Function.Injective d ∧
      transport ρ (h p).circle = ProjGenLinGroup.mk (g * diagonalGL d * g⁻¹)) :
    {F : P → FockGoncharov.Flag K m | ∀ p, transport ρ (h p).circle • F p = F p}.ncard =
      Nat.factorial m ^ P.card := by
  have e : {F : P → FockGoncharov.Flag K m | ∀ p, transport ρ (h p).circle • F p = F p} =
      Set.pi Set.univ fun p => {F | transport ρ (h p).circle • F = F} := by ext; simp
  rw [e, ← Nat.card_coe_set_eq, Nat.card_congr (Equiv.Set.univPi _), Nat.card_pi]
  have hcard : ∀ p, Nat.card {F : FockGoncharov.Flag K m | transport ρ (h p).circle • F = F} =
      Nat.factorial m := fun p => by
    obtain ⟨g, d, hd, hp⟩ := hρ p
    rw [hp, Nat.card_coe_set_eq, ncard_fixed_flags hd]
  rw [Finset.prod_congr rfl fun p _ => hcard p, Finset.prod_const, Finset.card_univ,
    Fintype.card_coe]

end Checks.FramedLocalSystems
