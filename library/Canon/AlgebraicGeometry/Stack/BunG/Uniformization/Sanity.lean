import Canon.AlgebraicGeometry.Stack.BunG.Uniformization
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Tactic.LinearCombination

noncomputable section

open Pointwise Topology LinearEquiv Matrix.GeneralLinearGroup

namespace UniformizationSanity

section Disk

variable {X : Type*} [TopologicalSpace X] {x : X} (D : EmbeddedDisk X x)

/-- The centre `x` of the removed disk is not in `S`.
Catalogue: rt-con-punctured-topological-surface-s-x-d. -/
theorem center_not_mem_puncturedSurface : x ∉ D.puncturedSurface := by
  exact fun h => h ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩, by simp, D.map_center⟩

/-- `S = X \ D°` is closed in `X` (an open disk is removed).
Catalogue: rt-con-punctured-topological-surface-s-x-d. -/
theorem isClosed_puncturedSurface : IsClosed D.puncturedSurface :=
  D.isOpen_interior.isClosed_compl

/-- The unit disk in `ℂ`, centred at `0`. -/
def unitDisk : EmbeddedDisk ℂ 0 where
  toFun := (↑)
  isEmbedding := IsEmbedding.subtypeVal
  map_center := rfl
  isOpen_interior := by
    rw [Subtype.image_preimage_coe, Set.inter_eq_right.2 Metric.ball_subset_closedBall]
    exact Metric.isOpen_ball

/-- For the unit disk in `ℂ`: `1/2 ∈ D°` is removed, the boundary point `1` is kept.
Catalogue: rt-con-punctured-topological-surface-s-x-d. -/
theorem unitDisk_puncturedSurface :
    ((1 / 2 : ℝ) : ℂ) ∉ unitDisk.puncturedSurface ∧
      ((1 : ℝ) : ℂ) ∈ unitDisk.puncturedSurface := by
  simp only [EmbeddedDisk.puncturedSurface, unitDisk, Subtype.image_preimage_coe,
    Set.mem_compl_iff, Set.mem_inter_iff, Metric.mem_ball, Metric.mem_closedBall,
    dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
  norm_num

/-- The closed unit disk around `x = 2` in the Riemann sphere `ℙ¹(ℂ) = OnePoint ℂ`, embedded
by `z ↦ z + 2`: the source's `D ⊆ X` for the smooth projective curve `X = ℙ¹`.
See more: ben-zvi-nadler-betti, §4.5, unnumbered (pdf p. 25).
Catalogue: rt-con-punctured-topological-surface-s-x-d. -/
def riemannSphereDisk : EmbeddedDisk (OnePoint ℂ) ((2 : ℂ) : OnePoint ℂ) where
  toFun z := ((z.1 + 2 : ℂ) : OnePoint ℂ)
  isEmbedding :=
    OnePoint.isOpenEmbedding_coe.isEmbedding.comp
      ((Homeomorph.addRight (2 : ℂ)).isEmbedding.comp IsEmbedding.subtypeVal)
  map_center := by simp
  isOpen_interior := by
    have h : (fun z : Metric.closedBall (0 : ℂ) 1 => ((z.1 + 2 : ℂ) : OnePoint ℂ)) ''
        ((↑) ⁻¹' Metric.ball (0 : ℂ) 1) =
        ((↑) : ℂ → OnePoint ℂ) '' ((fun z : ℂ => z + 2) '' Metric.ball (0 : ℂ) 1) := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z.1 + 2, ⟨z.1, hz, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        exact ⟨⟨w, Metric.ball_subset_closedBall hw⟩, hw, rfl⟩
    rw [h]
    exact OnePoint.isOpenMap_coe _
      ((Homeomorph.addRight (2 : ℂ)).isOpenMap _ Metric.isOpen_ball)

/-- `S = ℙ¹ \ D°` for `riemannSphereDisk`: the centre `2` is removed, the boundary point `3`
and the point `∞` are kept.
Catalogue: rt-con-punctured-topological-surface-s-x-d. -/
theorem riemannSphereDisk_puncturedSurface :
    ((2 : ℂ) : OnePoint ℂ) ∉ riemannSphereDisk.puncturedSurface ∧
      ((3 : ℂ) : OnePoint ℂ) ∈ riemannSphereDisk.puncturedSurface ∧
      (OnePoint.infty : OnePoint ℂ) ∈ riemannSphereDisk.puncturedSurface := by
  refine ⟨center_not_mem_puncturedSurface riemannSphereDisk, ?_, ?_⟩
  · rintro ⟨z, hz, hz3⟩
    have h1 : z.1 + 2 = 3 := OnePoint.coe_injective hz3
    have h2 : z.1 = 1 := by linear_combination h1
    simp [h2] at hz
  · rintro ⟨z, -, hz⟩
    exact OnePoint.coe_ne_infty _ hz

end Disk

section Unipotent

variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]

/-- The flag `0 ⊂ L ⊂ M = M = ⋯`. -/
def twoStep (L : Submodule A M) : ℕ →o Submodule A M where
  toFun i := if i = 0 then ⊥ else if i = 1 then L else ⊤
  monotone' i j hij := by
    dsimp only
    split_ifs <;> first | exact bot_le | exact le_rfl | exact le_top | omega

@[simp] lemma twoStep_zero (L : Submodule A M) : twoStep L 0 = ⊥ := rfl

@[simp] lemma twoStep_one (L : Submodule A M) : twoStep L 1 = L := rfl

lemma twoStep_of_two_le (L : Submodule A M) {i : ℕ} (h : 2 ≤ i) : twoStep L i = ⊤ := by
  show (if i = 0 then ⊥ else if i = 1 then L else ⊤) = ⊤
  rw [if_neg (by omega), if_neg (by omega)]

/-- Rank one (`k = 1`, flag `0 ⊂ A`): the unipotent group is trivial.
Catalogue: rt-def-unipotent-group-scheme-n-k-d-y-group-indscheme-n-k-d-y. -/
theorem unipotentSubgroup_rankOne : unipotentSubgroup (twoStep (⊤ : Submodule A A)) = ⊥ := by
  refine eq_bot_iff.2 fun g hg => Subgroup.mem_bot.2 (LinearEquiv.ext fun m => ?_)
  have h := (hg 0 m (by simp)).1
  rw [twoStep_zero, Submodule.mem_bot, sub_eq_zero] at h
  exact h

variable {K : Type*} [Field K]

/-- The shear `(a, b) ↦ (a + c b, b)`. -/
def shear (c : K) : (K × K) ≃ₗ[K] (K × K) where
  toFun p := (p.1 + c * p.2, p.2)
  invFun p := (p.1 - c * p.2, p.2)
  map_add' p q := by
    ext
    · simp only [Prod.fst_add, Prod.snd_add]; ring
    · rfl
  map_smul' a p := by
    ext
    · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring
    · rfl
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

lemma shear_apply (c : K) (p : K × K) : shear c p = (p.1 + c * p.2, p.2) := rfl

lemma shear_symm_apply (c : K) (p : K × K) : (shear c).symm p = (p.1 - c * p.2, p.2) := rfl

/-- The shear is unipotent for the upper flag `0 ⊂ K × 0 ⊂ K²`.
Catalogue: rt-def-unipotent-group-scheme-n-k-d-y-group-indscheme-n-k-d-y. -/
theorem shear_mem_unipotentSubgroup (c : K) :
    shear c ∈ unipotentSubgroup (twoStep (LinearMap.ker (LinearMap.snd K K K))) := by
  intro i m hm
  rcases i with _ | _ | i
  · simp only [zero_add, twoStep_one, LinearMap.mem_ker, LinearMap.snd_apply] at hm
    simp [shear_apply, shear_symm_apply, Prod.ext_iff, hm]
  · simp [shear_apply, shear_symm_apply]
  · rw [twoStep_of_two_le _ (by omega)]
    exact ⟨Submodule.mem_top, Submodule.mem_top⟩

/-- The shear is not unipotent for the lower flag `0 ⊂ 0 × K ⊂ K²` (`c ≠ 0`).
Catalogue: rt-def-unipotent-group-scheme-n-k-d-y-group-indscheme-n-k-d-y. -/
theorem shear_not_mem_unipotentSubgroup_lower {c : K} (hc : c ≠ 0) :
    shear c ∉ unipotentSubgroup (twoStep (LinearMap.ker (LinearMap.fst K K K))) := by
  intro h
  have := (h 0 (0, 1) (by simp)).1
  simp [shear_apply, hc] at this

variable {O K' V : Type*} [CommRing O] [CommRing K'] [Algebra O K'] [AddCommGroup V]
  [Module K' V] [Module O V] [IsScalarTower O K' V]

omit [Algebra O K'] [IsScalarTower O K' V] in
/-- `N^i_{k,D*_y} ⊆ N_{k,D*_y}` (and `N_{k,D_y} ⊆ N_{k,D*_y}`).
Catalogue: rt-def-unipotent-group-scheme-n-k-d-y-group-indscheme-n-k-d-y. -/
theorem unipotentLatticeStabilizer_le (F : ℕ →o Submodule K' V) (L : Submodule O V) :
    unipotentLatticeStabilizer F L ≤ unipotentSubgroup F :=
  inf_le_left

/-- `N^0_{k,D*_y} = N_{k,D_y}` once the flag reaches `V`.
Catalogue: rt-def-unipotent-group-scheme-n-k-d-y-group-indscheme-n-k-d-y. -/
theorem heckeLattice_zero (t : O) (Λ : Submodule O V) (F : ℕ →o Submodule K' V) (k : ℕ)
    (hk : F k = ⊤) :
    unipotentLatticeStabilizer F (Λ.heckeLattice t F 0) = unipotentLatticeStabilizer F Λ := by
  have h : Λ.heckeLattice t F 0 = Λ := by
    unfold Submodule.heckeLattice
    refine le_antisymm (iSup_le fun j => ?_) (le_iSup_of_le k ?_)
    · simp
    · simp [hk]
  rw [h]

/-- The toy lattice `ℤ² ⊆ ℚ²`. -/
def intLattice : Submodule ℤ (ℚ × ℚ) :=
  LinearMap.range ((Algebra.linearMap ℤ ℚ).prodMap (Algebra.linearMap ℤ ℚ))

/-- The upper flag on `ℚ²`. -/
abbrev upperFlag : ℕ →o Submodule ℚ (ℚ × ℚ) :=
  twoStep (LinearMap.ker (LinearMap.snd ℚ ℚ ℚ))

/-- `{(a, b) | b ∈ 4ℤ}` in `ℚ²`. -/
def fourLattice : Submodule ℤ (ℚ × ℚ) where
  carrier := {p | ∃ z : ℤ, p.2 = 4 * z}
  add_mem' := by
    rintro p q ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, by rw [Prod.snd_add, ha, hb]; push_cast; ring⟩
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := by
    rintro n p ⟨a, ha⟩
    exact ⟨n * a, by rw [Prod.smul_snd, ha, zsmul_eq_mul]; push_cast; ring⟩

lemma mem_intLattice {p : ℚ × ℚ} :
    p ∈ intLattice ↔ ∃ a b : ℤ, ((a : ℚ), (b : ℚ)) = p := by
  simp only [intLattice, LinearMap.mem_range, Prod.exists, LinearMap.prodMap_apply,
    Algebra.linearMap_apply, eq_intCast]

/-- `Λ_1 = Σ_j 2^j (ℤ² ∩ F_j) = 2ℤ × 4ℤ` for `t = 2`: `(0, 2) ∉ Λ_1` (entry `(1,2)`
may have a pole of order `1`, the lower-left direction none).
Catalogue: rt-def-unipotent-group-scheme-n-k-d-y-group-indscheme-n-k-d-y. -/
theorem heckeLattice_one_toy :
    ((0 : ℚ), (2 : ℚ)) ∉ intLattice.heckeLattice (2 : ℤ) upperFlag 1 := by
  have hW : intLattice.heckeLattice (2 : ℤ) upperFlag 1 ≤ fourLattice := by
    refine iSup_le fun j x hx => ?_
    obtain ⟨b, ⟨hbΛ, hbF⟩, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hx
    obtain ⟨a₁, a₂, rfl⟩ := mem_intLattice.1 hbΛ
    show ∃ z : ℤ, (2 ^ (1 * j) • ((a₁ : ℚ), (a₂ : ℚ))).2 = 4 * z
    rcases j with _ | _ | j
    · change ((a₁ : ℚ), (a₂ : ℚ)) ∈ (⊥ : Submodule ℚ (ℚ × ℚ)) at hbF
      rw [Submodule.mem_bot, Prod.mk_eq_zero] at hbF
      exact ⟨0, by simp [hbF.2]⟩
    · change ((a₁ : ℚ), (a₂ : ℚ)) ∈ LinearMap.ker (LinearMap.snd ℚ ℚ ℚ) at hbF
      rw [LinearMap.mem_ker, LinearMap.snd_apply] at hbF
      have h2 : (a₂ : ℚ) = 0 := hbF
      exact ⟨0, by simp [Int.cast_eq_zero.1 h2]⟩
    · refine ⟨2 ^ j * a₂, ?_⟩
      rw [Prod.smul_snd, zsmul_eq_mul]
      push_cast
      ring
  intro h
  obtain ⟨y, hy⟩ := hW h
  have h2 : ((4 * y : ℤ) : ℚ) = ((2 : ℤ) : ℚ) := by push_cast; linarith [hy]
  have := Int.cast_injective h2
  omega

/-- A rank-one point (`k = 1`): `HN^y_1` is a single point.
Catalogue: rt-def-hecke-type-ind-scheme-hn-y-k-unipotent-group. -/
theorem unipotentHecke_rankOne_subsingleton (Λ : Submodule O K') :
    Subsingleton (unipotentHecke (twoStep (⊤ : Submodule K' K')) Λ) := by
  have hs : Subsingleton (unipotentSubgroup (twoStep (⊤ : Submodule K' K'))) :=
    ⟨fun a b => Subtype.ext <| (Subgroup.mem_bot.1 (unipotentSubgroup_rankOne.le a.2)).trans
      (Subgroup.mem_bot.1 (unipotentSubgroup_rankOne.le b.2)).symm⟩
  refine ⟨fun a b => ?_⟩
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
  rw [Subsingleton.elim x y]

/-- Toy `ℤ² ⊆ ℚ²`, `t = 2`: the shear by `1/2 = t⁻¹` gives a point of `HN^y_2` other
than the base point `N(O)`.
Catalogue: rt-def-hecke-type-ind-scheme-hn-y-k-unipotent-group. -/
theorem unipotentHecke_toy_ne_one :
    (QuotientGroup.mk 1 : unipotentHecke upperFlag intLattice) ≠
      QuotientGroup.mk ⟨shear (1 / 2 : ℚ), shear_mem_unipotentSubgroup _⟩ := by
  intro h
  rw [QuotientGroup.eq, inv_one, one_mul, Subgroup.mem_subgroupOf] at h
  rw [unipotentLatticeStabilizer, Subgroup.mem_inf, MulAction.mem_stabilizer_iff] at h
  have hst : shear (1 / 2 : ℚ) • (intLattice : Set (ℚ × ℚ)) = intLattice := h.2
  have h01 : ((0 : ℚ), (1 : ℚ)) ∈ (intLattice : Set (ℚ × ℚ)) :=
    mem_intLattice.2 ⟨0, 1, by simp⟩
  have hmem : shear (1 / 2 : ℚ) • ((0 : ℚ), (1 : ℚ)) ∈
      shear (1 / 2 : ℚ) • (intLattice : Set _) :=
    Set.smul_mem_smul_set h01
  rw [hst] at hmem
  obtain ⟨a, b, hab⟩ := mem_intLattice.1 hmem
  simp only [LinearEquiv.smul_def, shear_apply, Prod.mk.injEq] at hab
  have h2 : ((2 * a : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by push_cast; linarith [hab.1]
  have := Int.cast_injective h2
  omega

/-- `HN^{0,y}_k` is a single point once the flag reaches `V` (`N^0 = N_{k,D_y}`).
Catalogue: rt-def-hecke-type-ind-scheme-hn-y-k-unipotent-group. -/
theorem unipotentHeckeFiltration_zero_subsingleton (t : O) (F : ℕ →o Submodule K' V)
    (Λ : Submodule O V) (k : ℕ) (hk : F k = ⊤) :
    Subsingleton (unipotentHeckeFiltration t F Λ 0) := by
  unfold unipotentHeckeFiltration
  rw [heckeLattice_zero t Λ F k hk, Subgroup.subgroupOf_self]
  exact QuotientGroup.subsingleton_quotient_top

/-- `{(a, b) | a ∈ 2ℤ, b ∈ 4ℤ}` in `ℚ²`. -/
def twoFourLattice : Submodule ℤ (ℚ × ℚ) where
  carrier := {p | (∃ z : ℤ, p.1 = 2 * z) ∧ ∃ z : ℤ, p.2 = 4 * z}
  add_mem' := by
    rintro p q ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ⟨⟨c, hc⟩, ⟨d, hd⟩⟩
    exact ⟨⟨a + c, by rw [Prod.fst_add, ha, hc]; push_cast; ring⟩,
      ⟨b + d, by rw [Prod.snd_add, hb, hd]; push_cast; ring⟩⟩
  zero_mem' := ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
  smul_mem' := by
    rintro n p ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨⟨n * a, by rw [Prod.smul_fst, ha, zsmul_eq_mul]; push_cast; ring⟩,
      ⟨n * b, by rw [Prod.smul_snd, hb, zsmul_eq_mul]; push_cast; ring⟩⟩

lemma mem_twoFourLattice {p : ℚ × ℚ} :
    p ∈ twoFourLattice ↔ (∃ z : ℤ, p.1 = 2 * z) ∧ ∃ z : ℤ, p.2 = 4 * z :=
  Iff.rfl

/-- `Λ_1 = Σ_j 2^j (ℤ² ∩ F_j) = 2ℤ × 4ℤ` for the toy `ℤ² ⊆ ℚ²`, the upper flag
and `t = 2`. -/
lemma heckeLattice_one_toy_eq :
    intLattice.heckeLattice (2 : ℤ) upperFlag 1 = twoFourLattice := by
  refine le_antisymm (iSup_le fun j x hx => ?_) ?_
  · obtain ⟨b, ⟨hbΛ, hbF⟩, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hx
    obtain ⟨a₁, a₂, rfl⟩ := mem_intLattice.1 hbΛ
    rw [mem_twoFourLattice]
    rcases j with _ | _ | j
    · change ((a₁ : ℚ), (a₂ : ℚ)) ∈ (⊥ : Submodule ℚ (ℚ × ℚ)) at hbF
      rw [Submodule.mem_bot, Prod.mk_eq_zero] at hbF
      exact ⟨⟨0, by simp [hbF.1]⟩, ⟨0, by simp [hbF.2]⟩⟩
    · change ((a₁ : ℚ), (a₂ : ℚ)) ∈ LinearMap.ker (LinearMap.snd ℚ ℚ ℚ) at hbF
      rw [LinearMap.mem_ker, LinearMap.snd_apply] at hbF
      have h2 : (a₂ : ℚ) = 0 := hbF
      refine ⟨⟨a₁, ?_⟩, ⟨0, by simp [Int.cast_eq_zero.1 h2]⟩⟩
      rw [Prod.smul_fst, zsmul_eq_mul]
      push_cast
      ring
    · refine ⟨⟨2 ^ (j + 1) * a₁, ?_⟩, ⟨2 ^ j * a₂, ?_⟩⟩
      · rw [Prod.smul_fst, zsmul_eq_mul]
        push_cast
        ring
      · rw [Prod.smul_snd, zsmul_eq_mul]
        push_cast
        ring
  · rintro p ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    have hp : p = (2 : ℤ) ^ (1 * 1) • ((a : ℚ), (0 : ℚ)) +
        (2 : ℤ) ^ (1 * 2) • ((0 : ℚ), (b : ℚ)) := by
      ext
      · rw [Prod.fst_add, Prod.smul_fst, Prod.smul_fst, zsmul_eq_mul, zsmul_eq_mul, ha]
        push_cast
        ring
      · rw [Prod.snd_add, Prod.smul_snd, Prod.smul_snd, zsmul_eq_mul, zsmul_eq_mul, hb]
        push_cast
        ring
    rw [hp]
    refine add_mem (Submodule.mem_iSup_of_mem 1 (Submodule.smul_mem_pointwise_smul _ _ _
      (Submodule.mem_inf.2 ⟨mem_intLattice.2 ⟨a, 0, by simp⟩, ?_⟩)))
      (Submodule.mem_iSup_of_mem 2 (Submodule.smul_mem_pointwise_smul _ _ _
        (Submodule.mem_inf.2 ⟨mem_intLattice.2 ⟨0, b, by simp⟩, ?_⟩)))
    · change ((a : ℚ), (0 : ℚ)) ∈ LinearMap.ker (LinearMap.snd ℚ ℚ ℚ)
      rw [LinearMap.mem_ker, LinearMap.snd_apply]
    · change ((0 : ℚ), (b : ℚ)) ∈ upperFlag 2
      rw [twoStep_of_two_le _ le_rfl]
      exact Submodule.mem_top

/-- The shear by `1/2 = t⁻¹` lies in `N^1` for the toy: it preserves `Λ_1 = 2ℤ × 4ℤ`. -/
lemma shear_half_mem_heckeFiltration :
    shear (1 / 2 : ℚ) ∈
      unipotentLatticeStabilizer upperFlag (intLattice.heckeLattice (2 : ℤ) upperFlag 1) := by
  refine Subgroup.mem_inf.2 ⟨shear_mem_unipotentSubgroup _, MulAction.mem_stabilizer_iff.2 ?_⟩
  rw [heckeLattice_one_toy_eq]
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    dsimp only
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := mem_twoFourLattice.1 hq
    refine mem_twoFourLattice.2 ⟨⟨a + b, ?_⟩, ⟨b, ?_⟩⟩
    · rw [LinearEquiv.smul_def, shear_apply, ha, hb]
      push_cast
      ring
    · rw [LinearEquiv.smul_def, shear_apply, hb]
  · intro hp
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := mem_twoFourLattice.1 hp
    refine ⟨(shear (1 / 2 : ℚ)).symm p,
      mem_twoFourLattice.2 ⟨⟨a - b, ?_⟩, ⟨b, ?_⟩⟩, ?_⟩
    · rw [shear_symm_apply, ha, hb]
      push_cast
      ring
    · rw [shear_symm_apply, hb]
    · dsimp only
      rw [LinearEquiv.smul_def, LinearEquiv.apply_symm_apply]

/-- Test (`ℤ² ⊆ ℚ²`, upper flag, `t = 2`, `i = 1`, so `Λ_1 = 2ℤ × 4ℤ`): the shear by
`1/2` (entry `(1, 2)` with a pole of order `1 ≤ i(2 - 1)`) gives a point of `HN^{1,y}_2` other
than the base point `N(O)`, while the shear by `1/4` (pole order `2`) is not in `N^1`.
Catalogue: rt-def-hecke-type-ind-scheme-hn-y-k-unipotent-group. -/
theorem unipotentHeckeFiltration_toy :
    (QuotientGroup.mk 1 : unipotentHeckeFiltration (2 : ℤ) upperFlag intLattice 1) ≠
        QuotientGroup.mk ⟨shear (1 / 2 : ℚ), shear_half_mem_heckeFiltration⟩ ∧
      shear (1 / 4 : ℚ) ∉
        unipotentLatticeStabilizer upperFlag (intLattice.heckeLattice (2 : ℤ) upperFlag 1) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [QuotientGroup.eq, inv_one, one_mul, Subgroup.mem_subgroupOf] at h
    rw [unipotentLatticeStabilizer, Subgroup.mem_inf, MulAction.mem_stabilizer_iff] at h
    have hst : shear (1 / 2 : ℚ) • (intLattice : Set (ℚ × ℚ)) = intLattice := h.2
    have h01 : ((0 : ℚ), (1 : ℚ)) ∈ (intLattice : Set (ℚ × ℚ)) :=
      mem_intLattice.2 ⟨0, 1, by simp⟩
    have hmem : shear (1 / 2 : ℚ) • ((0 : ℚ), (1 : ℚ)) ∈
        shear (1 / 2 : ℚ) • (intLattice : Set _) :=
      Set.smul_mem_smul_set h01
    rw [hst] at hmem
    obtain ⟨a, b, hab⟩ := mem_intLattice.1 hmem
    simp only [LinearEquiv.smul_def, shear_apply, Prod.mk.injEq] at hab
    have h2 : ((2 * a : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by push_cast; linarith [hab.1]
    have := Int.cast_injective h2
    omega
  · have hst := MulAction.mem_stabilizer_iff.1 (Subgroup.mem_inf.1 h).2
    rw [heckeLattice_one_toy_eq] at hst
    have h04 : ((0 : ℚ), (4 : ℚ)) ∈ (twoFourLattice : Set (ℚ × ℚ)) :=
      mem_twoFourLattice.2 ⟨⟨0, by simp⟩, ⟨1, by simp⟩⟩
    have hmem := Set.smul_mem_smul_set (a := shear (1 / 4 : ℚ)) h04
    rw [hst] at hmem
    obtain ⟨⟨a, ha⟩, -⟩ := mem_twoFourLattice.1 hmem
    rw [LinearEquiv.smul_def, shear_apply] at ha
    have h2 : ((2 * a : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by push_cast; linarith [ha]
    have := Int.cast_injective h2
    omega

/-- The inclusion `HN^{i,y}_k → HN^y_k` is injective, for every `t` (`N_{k,D_y} ⊆ N^i`).
Catalogue: rt-def-hecke-type-ind-scheme-hn-y-k-unipotent-group. -/
theorem toUnipotentHecke_injective (t : O) (F : ℕ →o Submodule K' V) (Λ : Submodule O V)
    (i : ℕ) : Function.Injective (unipotentHeckeFiltration.toUnipotentHecke t F Λ i) := by
  intro a b h
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
  have h' : (QuotientGroup.mk (Subgroup.inclusion (unipotentLatticeStabilizer_le F _) a) :
      unipotentHecke F Λ) =
        QuotientGroup.mk (Subgroup.inclusion (unipotentLatticeStabilizer_le F _) b) := h
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf] at h' ⊢
  exact h'

end Unipotent

section CohFunction

/-- The scalar `c ∈ GL_1(ℚ)`. -/
def scalarGL (c : ℚ) (hc : c ≠ 0) : GL (Fin 1) ℚ :=
  Units.map (algebraMap ℚ (Matrix (Fin 1) (Fin 1) ℚ)).toMonoidHom (Units.mk0 c hc)

lemma scalarGL_apply (c : ℚ) (hc : c ≠ 0) (i j : Fin 1) :
    (scalarGL c hc : Matrix (Fin 1) (Fin 1) ℚ) i j = c := by
  simp [scalarGL, Matrix.algebraMap_matrix_apply, Subsingleton.elim i j]

/-- Extension by zero: `L_{E,x}(1/2) = 0`, as `1/2 ∉ GL_1(ℚ)^+` (`O = ℤ`), even for `φ = 1`.
Catalogue: rt-con-l-e-x-function-coh-n-associated-l-e-m-x. -/
theorem cohFunction_half :
    cohFunction (O := ℤ) (fun _ => (1 : ℤ)) (scalarGL (1 / 2) (by norm_num)) = 0 := by
  rw [cohFunction, if_neg]
  intro h
  obtain ⟨y, hy⟩ := h 0 0
  rw [scalarGL_apply, algebraMap_int_eq, eq_intCast] at hy
  have h2 : ((2 * y : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by push_cast; linarith [hy]
  have := Int.cast_injective h2
  omega

open Classical in
/-- `L_{E,x}(2) = φ(2ℤ) = 1` for `φ(L) = [O/L ≠ 0]`: the point `ℤ/2` of `Coh_1`, not
`O/O = 0`.
Catalogue: rt-con-l-e-x-function-coh-n-associated-l-e-m-x. -/
theorem cohFunction_two :
    cohFunction (O := ℤ) (fun L => if (fun _ => 1 : Fin 1 → ℤ) ∈ L then (0 : ℤ) else 1)
      (scalarGL 2 (by norm_num)) = 1 := by
  have hint : ∀ i j, (scalarGL 2 (by norm_num) : Matrix (Fin 1) (Fin 1) ℚ) i j ∈
      Set.range (algebraMap ℤ ℚ) := fun i j => ⟨2, by rw [scalarGL_apply]; simp⟩
  have hnot : (fun _ => 1 : Fin 1 → ℤ) ∉ lattice (O := ℤ) (scalarGL 2 (by norm_num)) := by
    intro h
    obtain ⟨w, hw⟩ := LinearMap.mem_range.1 (Submodule.mem_comap.1 h)
    have h0 := congrFun hw 0
    change (scalarGL 2 (by norm_num) : Matrix (Fin 1) (Fin 1) ℚ).mulVec
      (fun i => algebraMap ℤ ℚ (w i)) 0 = algebraMap ℤ ℚ 1 at h0
    simp [Matrix.mulVec, dotProduct, scalarGL_apply] at h0
    have h2 : ((2 * w 0 : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by push_cast; linarith [h0]
    have := Int.cast_injective h2
    omega
  rw [cohFunction, if_pos hint, if_neg hnot]

end CohFunction

end UniformizationSanity
