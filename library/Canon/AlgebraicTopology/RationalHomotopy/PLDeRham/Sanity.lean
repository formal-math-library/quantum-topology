import Canon.AlgebraicTopology.RationalHomotopy.PLDeRham
import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.TensorProduct.Decomposition
import Mathlib.RingTheory.Congruence.Hom
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.TensorProduct.Maps

open scoped TensorProduct

namespace BigradedDGAlgebraTower

section General

variable {R : Type*} [CommRing R] {A : ℕ → Type*} [∀ n, Ring (A n)] [∀ n, Algebra R (A n)]
  (T : BigradedDGAlgebraTower R A)

/-- Elements of `Ω(X, ℤ_ℓ)` are compatible sequences: `π_n(x_{n+1}) = x_n` for every level `n`. -/
theorem projLimit_compatible {x : ∀ n, A n} (hx : x ∈ T.projLimit) (n : ℕ) :
    T.transition n (x (n + 1)) = x n :=
  Submodule.iSup_induction _ (motive := fun x => ∀ n, T.transition n (x (n + 1)) = x n)
    (show x ∈ ⨆ a, T.limitDeg a from hx) (fun _ _ hu n => (hu n).1) (fun n => by simp)
    (fun u v hu hv n => by simp [hu n, hv n]) n

/-- The limit is bigraded, not the limit of the total algebras: every element of `Ω(X, ℤ_ℓ)` has
bihomogeneous components in one finite set of bidegrees, uniformly over all levels `n`. -/
theorem projLimit_finite_support {x : ∀ n, A n} (hx : x ∈ T.projLimit) :
    ∃ s : Finset (ℕ × ℕ), ∀ n, x n ∈ ⨆ a ∈ s, T.deg n a := by
  refine Submodule.iSup_induction _
    (motive := fun x => ∃ s : Finset (ℕ × ℕ), ∀ n, x n ∈ ⨆ a ∈ s, T.deg n a)
    (show x ∈ ⨆ a, T.limitDeg a from hx) (fun a u hu => ⟨{a}, fun n => by simpa using (hu n).2⟩)
    ⟨∅, fun n => zero_mem _⟩ ?_
  rintro u v ⟨s, hs⟩ ⟨t, ht⟩
  refine ⟨s ∪ t, fun n => add_mem ?_ ?_⟩
  · exact (show (⨆ a ∈ s, T.deg n a) ≤ ⨆ a ∈ s ∪ t, T.deg n a from
      biSup_mono fun a ha => Finset.mem_union_left t ha) (hs n)
  · exact (show (⨆ a ∈ t, T.deg n a) ≤ ⨆ a ∈ s ∪ t, T.deg n a from
      biSup_mono fun a ha => Finset.mem_union_right s ha) (ht n)

/-- The differential of `Ω(X, ℤ_ℓ)` squares to zero. -/
theorem limitD_comp_limitD : T.limitD ∘ₗ T.limitD = 0 :=
  LinearMap.ext fun x => funext fun n => by
    simpa [limitD] using LinearMap.congr_fun (T.d_comp_d n) (x n)

/-- The differential of `Ω(X, ℤ_ℓ)` has bidegree `(1, 0)` on the limit pieces. -/
theorem limitD_mem_limitDeg {i p : ℕ} {x : ∀ n, A n} (hx : x ∈ T.limitDeg (i, p)) :
    T.limitD x ∈ T.limitDeg (i + 1, p) := fun n =>
  ⟨by simp [limitD, T.transition_d, (hx n).1], T.d_mem n (hx n).2⟩

variable (K : Type*) [CommRing K] [Algebra R K]

/-- In `A(X)` an element of `t`-degree `p` is identified with its product by `Ω` in degree
`p + 1`. -/
theorem rationalised_of_omega {p : ℕ} (x : K ⊗[R] T.projLimit) (hx : x ∈ T.rationalisedPiece K p)
    (hx' : T.omegaMul.baseChange K x ∈ T.rationalisedPiece K (p + 1)) :
    (Module.DirectLimit.of K ℕ _ _ (p + 1) ⟨_, hx'⟩ : T.rationalisedColimit K) =
      Module.DirectLimit.of K ℕ _ _ p ⟨x, hx⟩ := by
  rw [← Module.DirectLimit.of_f (hij := Nat.le_succ p)]
  congr 1
  ext1
  simp [Submodule.shiftMap]

/-- If `Ω` acts by zero then `lim_→ (Ω(X, ℤ_ℓ) ⊗ K) = 0`: the colimit inverts `Ω`. -/
theorem rationalised_subsingleton_of_omega_eq_zero (h : ∀ n, T.omega n = 0) :
    Subsingleton (T.rationalisedColimit K) := by
  have hω : T.omegaMul = 0 :=
    LinearMap.ext fun x => Subtype.ext (funext fun n => by simp [omegaMul, omegaLim, h])
  have key : ∀ z : T.rationalisedColimit K, z = 0 := by
    intro z
    obtain ⟨p, x, rfl⟩ := Module.DirectLimit.exists_of z
    rw [← Module.DirectLimit.of_f (hij := Nat.le_succ p)]
    refine (congrArg (Module.DirectLimit.of K ℕ _ _ (p + 1)) ?_).trans (map_zero _)
    ext1
    simp [Submodule.shiftMap, hω]
  exact ⟨fun a b => (key a).trans (key b).symm⟩

end General

/-- Rationalisation kills torsion: over `ℤ → ℚ`, an `m`-torsion element (`m ≠ 0`) of `t`-degree `p`
maps to `0` in `A(X)`. -/
theorem rationalised_of_torsion {A : ℕ → Type*} [∀ n, Ring (A n)] (T : BigradedDGAlgebraTower ℤ A)
    {p : ℕ} (x : T.weightPiece p) {m : ℤ} (hm : m ≠ 0) (hx : m • x = 0) :
    (Module.DirectLimit.of ℚ ℕ _ _ p ⟨(T.weightPiece p).subtype.baseChange ℚ (1 ⊗ₜ x),
      LinearMap.mem_range_self _ _⟩ : T.rationalisedColimit ℚ) = 0 := by
  refine (congrArg (Module.DirectLimit.of ℚ ℕ _ _ p) ?_).trans (map_zero _)
  ext1
  have hx' : m • ((x : T.projLimit)) = 0 := by simpa using congrArg Subtype.val hx
  have h1 : (1 : ℚ) = (m : ℚ)⁻¹ • (m • (1 : ℚ)) := by
    rw [zsmul_eq_mul, mul_one, smul_eq_mul, inv_mul_cancel₀ (Int.cast_ne_zero.2 hm)]
  simp only [LinearMap.baseChange_tmul, Submodule.subtype_apply, ZeroMemClass.coe_zero]
  rw [h1, ← TensorProduct.smul_tmul', TensorProduct.smul_tmul, hx', TensorProduct.tmul_zero,
    smul_zero]

/-- The trivially bigraded piece: everything in bidegree `(0, 0)`. -/
def trivialDeg (a : ℕ × ℕ) : Submodule ℤ ℤ := if a = (0, 0) then ⊤ else ⊥

/-- The constant tower `n ↦ ℤ` with identity transitions, concentrated in bidegree `(0, 0)`,
with `d = 0` and `Ω = 0`. -/
def trivialTower : BigradedDGAlgebraTower ℤ (fun _ => ℤ) where
  deg _ := trivialDeg
  isInternal _ := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_def.2 fun a => by
      by_cases ha : a = (0, 0)
      · subst ha
        refine Disjoint.mono_right (iSup₂_le fun j hj => ?_) disjoint_bot_right
        simp [trivialDeg, hj]
      · simp [trivialDeg, ha])
    (eq_top_iff.2 (le_iSup_of_le (0, 0) (by simp [trivialDeg])))
  one_mem _ := by simp [trivialDeg]
  mul_mem := @fun _ a b x y hx hy => by
    by_cases ha : a = (0, 0)
    · by_cases hb : b = (0, 0)
      · subst ha hb; simp [trivialDeg]
      · simp only [trivialDeg, hb, if_false, Submodule.mem_bot] at hy; simp [hy]
    · simp only [trivialDeg, ha, if_false, Submodule.mem_bot] at hx; simp [hx]
  mul_comm' := @fun _ a b x y hx hy => by
    by_cases ha : a = (0, 0)
    · subst ha; simp [mul_comm]
    · simp only [trivialDeg, ha, if_false, Submodule.mem_bot] at hx; simp [hx]
  d _ := 0
  d_mem _ _ := by simp
  d_comp_d _ := by simp
  d_mul _ _ _ := by simp
  omega _ := 0
  omega_mem _ := zero_mem _
  d_omega _ := by simp
  transition _ := AlgHom.id ℤ ℤ
  transition_deg := @fun _ _ _ hx => hx
  transition_d _ _ := by simp
  transition_omega _ := by simp

/-- Non-instance: the incompatible sequence `(1, 0, 0, …)` is not in the projective limit of the
constant tower `ℤ` (it lies in the product of the levels, not in their limit). -/
theorem single_not_mem_projLimit_trivialTower :
    (Pi.single 0 1 : ℕ → ℤ) ∉ trivialTower.projLimit := fun h => by
  have := projLimit_compatible trivialTower h 0
  simp [trivialTower] at this

/-- Agreement: for the constant tower on `ℤ`, `Ω(X, ℤ_ℓ)` is the constant sequences, i.e. `ℤ`. -/
theorem mem_projLimit_trivialTower_iff (x : ℕ → ℤ) :
    x ∈ trivialTower.projLimit ↔ ∀ n, x n = x 0 := by
  constructor
  · intro h n
    induction n with
    | zero => rfl
    | succ n ih => simpa [trivialTower, ih] using projLimit_compatible trivialTower h n
  · intro h
    refine Submodule.mem_iSup_of_mem (0, 0) fun n => ⟨?_, by simp [trivialTower, trivialDeg]⟩
    simp [trivialTower, h n, h (n + 1)]

/-- For the trivially bigraded tower, nothing has `t`-degree `1`: the `t`-degree pieces of
`Ω(X, ℤ_ℓ)` are the second index of the bigrading. -/
theorem weightPiece_one_trivialTower : trivialTower.weightPiece 1 = ⊥ := by
  have h0 : ⨆ i, trivialTower.limitDeg (i, 1) = ⊥ := iSup_eq_bot.2 fun i =>
    eq_bot_iff.2 fun y hy => by
      rw [Submodule.mem_bot]
      funext n
      simpa [trivialTower, trivialDeg] using (hy n).2
  refine eq_bot_iff.2 fun x hx => ?_
  rw [weightPiece, Submodule.mem_comap, h0, Submodule.mem_bot] at hx
  rw [Submodule.mem_bot]
  exact Subtype.ext hx

section OmegaTower

open AddMonoidAlgebra

/-- The level `(ℤ/ℓⁿ⁺¹)[Ω]`, written as the additive monoid algebra of `ℕ`. -/
abbrev OmegaLevel (ℓ n : ℕ) : Type := AddMonoidAlgebra (ZMod (ℓ ^ (n + 1))) ℕ

/-- The bidegree of `Ω^p` is `(0, p)`. -/
def omegaBidegree : ℕ →+ ℕ × ℕ := AddMonoidHom.inr ℕ ℕ

/-- The bidegree-`a` piece of `(ℤ/ℓⁿ⁺¹)[Ω]`: the span of the `Ω^p` with `(0, p) = a`. -/
noncomputable def omegaDeg (ℓ n : ℕ) (a : ℕ × ℕ) : Submodule ℤ (OmegaLevel ℓ n) :=
  (gradeBy (ZMod (ℓ ^ (n + 1))) omegaBidegree a).restrictScalars ℤ

theorem eq_zero_of_mem_omegaDeg {ℓ n : ℕ} {a : ℕ × ℕ} {x : OmegaLevel ℓ n}
    (hx : x ∈ omegaDeg ℓ n a) (ha : a.1 ≠ 0) : x = 0 := by
  ext m
  by_contra h
  have := hx m (Finsupp.mem_support_iff.2 h)
  exact ha (by simp [← this, omegaBidegree])

/-- The reduction `ℤ/ℓⁿ⁺² → ℤ/ℓⁿ⁺¹` on coefficients. -/
noncomputable def omegaTransition (ℓ n : ℕ) : OmegaLevel ℓ (n + 1) →ₐ[ℤ] OmegaLevel ℓ n :=
  (mapRingHom ℕ (ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ (n + 1)))
    (ZMod (ℓ ^ (n + 1))))).toIntAlgHom

theorem omegaTransition_apply (ℓ n : ℕ) (x : OmegaLevel ℓ (n + 1)) :
    omegaTransition ℓ n x = mapRingHom ℕ (ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ (n + 1)))
      (ZMod (ℓ ^ (n + 1)))) x :=
  rfl

/-- The tower `n ↦ (ℤ/ℓⁿ⁺¹)[Ω]` with `Ω^p` in bidegree `(0, p)`, `d = 0` and reduction of
coefficients as transitions: the coefficient tower `ℤ/ℓⁿ[Ω]` of Weil II (5.2.1.4), whose bigraded
projective limit is `ℤ_ℓ[Ω]`. -/
noncomputable def omegaTower (ℓ : ℕ) : BigradedDGAlgebraTower ℤ (OmegaLevel ℓ) where
  deg n := omegaDeg ℓ n
  isInternal n := gradeBy.isInternal omegaBidegree
  one_mem n := SetLike.GradedOne.one_mem (A := gradeBy (ZMod (ℓ ^ (n + 1))) omegaBidegree)
  mul_mem n := fun hx hy =>
    SetLike.GradedMul.mul_mem (A := gradeBy (ZMod (ℓ ^ (n + 1))) omegaBidegree) hx hy
  mul_comm' n := @fun a b x y hx _ => by
    by_cases ha : a.1 = 0
    · simp [ha, mul_comm]
    · simp [eq_zero_of_mem_omegaDeg hx ha]
  d _ := 0
  d_mem _ _ := by simp
  d_comp_d _ := by simp
  d_mul _ _ _ := by simp
  omega _ := single 1 1
  omega_mem n := single_mem_gradeBy (R := ZMod (ℓ ^ (n + 1))) omegaBidegree 1 1
  d_omega _ := by simp
  transition n := omegaTransition ℓ n
  transition_deg n := @fun a x hx m hm => by
    refine hx m ?_
    rw [Finsupp.mem_support_iff] at hm ⊢
    intro h
    apply hm
    simp [omegaTransition_apply, h]
  transition_d _ _ := by simp
  transition_omega n := by rw [omegaTransition_apply, mapRingHom_single, map_one]

/-- The coefficient tower `n ↦ (ℤ/3ⁿ⁺¹)[Ω]` of Weil II (5.2.1.4) at `ℓ = 3` (Deligne, La
conjecture de Weil II, (5.2.1.4), p. 237). -/
noncomputable def omegaTowerThree : BigradedDGAlgebraTower ℤ (OmegaLevel 3) := omegaTower 3

/-- Non-degeneracy: at every level `Ω ≠ 0`, so `A(X)` of this tower is not forced to vanish. -/
theorem omegaTowerThree_omega_ne_zero (n : ℕ) : omegaTowerThree.omega n ≠ 0 := by
  have : Fact (1 < 3 ^ (n + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero n) (by norm_num)⟩
  show (single 1 1 : OmegaLevel 3 n) ≠ 0
  simp

/-- Non-degeneracy: the transitions are not injective (`ℓⁿ⁺¹ · 1 ↦ 0`). -/
theorem omegaTowerThree_transition_not_injective (n : ℕ) :
    ¬ Function.Injective (omegaTowerThree.transition n) := by
  intro h
  have h1 : omegaTowerThree.transition n (single 0 ((3 ^ (n + 1) : ℕ) : ZMod (3 ^ (n + 1 + 1))))
      = omegaTowerThree.transition n 0 := by
    show omegaTransition 3 n _ = _
    rw [omegaTransition_apply, mapRingHom_single, map_natCast, ZMod.natCast_self, single_zero,
      map_zero]
  have h2 := h h1
  rw [single_eq_zero, ZMod.natCast_eq_zero_iff] at h2
  exact absurd (Nat.le_of_dvd (by positivity) h2)
    (not_le.2 (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)))

end OmegaTower

section Comparison

variable {R : Type*} [CommRing R] {A : ℕ → Type*} [∀ n, Ring (A n)] [∀ n, Algebra R (A n)]
  (T : BigradedDGAlgebraTower R A) (K : Type*) [CommRing K] [Algebra R K]

/-- `Ω = (Ω_n)_n` lies in the bidegree-`(0, 1)` piece of the limit. -/
theorem omegaLim_mem_limitDeg : (T.omegaLim : ∀ n, A n) ∈ T.limitDeg (0, 1) := fun n =>
  ⟨T.transition_omega n, T.omega_mem n⟩

/-- `Ω` has `t`-degree `1`. -/
theorem omegaLim_mem_weightPiece : T.omegaLim ∈ T.weightPiece 1 :=
  Submodule.mem_iSup_of_mem 0 (omegaLim_mem_limitDeg T)

/-- The differential of `Ω(X, ℤ_ℓ)` squares to zero on `Ω(X, ℤ_ℓ)`. -/
theorem projLimitD_comp_projLimitD : T.projLimitD ∘ₗ T.projLimitD = 0 :=
  LinearMap.ext fun x => Subtype.ext <| funext fun n =>
    LinearMap.congr_fun (T.d_comp_d n) (x.1 n)

/-- `dΩ = 0` in `Ω(X, ℤ_ℓ)`. -/
theorem projLimitD_omegaLim : T.projLimitD T.omegaLim = 0 :=
  Subtype.ext <| funext fun n => T.d_omega n

/-- Graded commutativity with its sign: an element of odd exterior degree squares to minus its
square (so to `0` when `2` is invertible). -/
theorem mul_self_eq_neg_of_odd {n : ℕ} {a : ℕ × ℕ} {x : A n} (hx : x ∈ T.deg n a)
    (ha : Odd a.1) : x * x = -(x * x) := by
  have := T.mul_comm' n hx hx
  rwa [(ha.mul ha).neg_one_pow, neg_one_smul] at this

/-- In `A(X)`, `Ω` is the unit: the class of `1 ⊗ Ω` is `1`. -/
theorem rationalisedMk_omegaLim : T.rationalisedMk K ((1 : K) ⊗ₜ T.omegaLim) = 1 := by
  rw [← sub_eq_zero, ← map_one (T.rationalisedMk K), ← map_sub]
  exact (RingCon.eq _).2 ⟨1, by rw [sub_zero, mul_one]⟩

/-- The unit of `A(X)` is the class of `1`, of exterior degree `0`. -/
theorem one_mem_rationalisedDeg : (1 : T.rationalised K) ∈ T.rationalisedDeg K 0 := by
  have h1 : (1 : T.projLimit) ∈ (⨆ p, T.limitDeg (0, p)).comap T.projLimit.val.toLinearMap :=
    Submodule.mem_iSup_of_mem 0 fun n => ⟨map_one _, T.one_mem n⟩
  refine Submodule.mem_map.2 ⟨(1 : K) ⊗ₜ 1, ⟨(1 : K) ⊗ₜ[R] ⟨_, h1⟩, rfl⟩, ?_⟩
  rw [← Algebra.TensorProduct.one_def]
  exact map_one (T.rationalisedMk K)

/-- The differential of `A(X)` squares to zero. -/
theorem rationalisedD_comp_rationalisedD : T.rationalisedD K ∘ₗ T.rationalisedD K = 0 := by
  refine LinearMap.ext fun z => ?_
  obtain ⟨y, rfl⟩ := RingCon.mkₐ_surjective (α := K) _ z
  show T.rationalisedMk K (T.projLimitD.baseChange K (T.projLimitD.baseChange K y)) = 0
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, projLimitD_comp_projLimitD,
    LinearMap.baseChange_zero, LinearMap.zero_apply, map_zero]

/-- The bidegree pieces of the projective limit are independent. -/
theorem iSupIndep_limitDeg : iSupIndep T.limitDeg := by
  rw [iSupIndep_def]
  intro a
  rw [Submodule.disjoint_def]
  intro x hxa hx
  funext n
  have key : ∀ j, (T.limitDeg j).map (LinearMap.proj n) ≤ T.deg n j := by
    rintro j _ ⟨y, hy, rfl⟩
    exact (hy n).2
  have h2 : x n ∈ ⨆ j, ⨆ (_ : j ≠ a), T.deg n j := by
    have : x n ∈ (⨆ j, ⨆ (_ : j ≠ a), T.limitDeg j).map (LinearMap.proj n) := ⟨x, hx, rfl⟩
    simp_rw [Submodule.map_iSup] at this
    exact (iSup_mono fun j => iSup_mono fun _ => key j) this
  exact Submodule.disjoint_def.mp (iSupIndep_def.mp (T.isInternal n).submodule_iSupIndep a)
    _ (hxa n).2 h2

/-- `Ω(X, ℤ_ℓ)` is the direct sum of its `t`-degree pieces `M_p`. -/
theorem isInternal_weightPiece : DirectSum.IsInternal T.weightPiece := by
  have hW : iSupIndep fun p => ⨆ i, T.limitDeg (i, p) := by
    rw [iSupIndep_def]
    intro p
    have h1 : (⨆ i, T.limitDeg (i, p)) ≤ ⨆ a ∈ {a : ℕ × ℕ | a.2 = p}, T.limitDeg a :=
      iSup_le fun i => le_biSup T.limitDeg (show (i, p).2 = p from rfl)
    have h2 : (⨆ q, ⨆ (_ : q ≠ p), ⨆ i, T.limitDeg (i, q)) ≤
        ⨆ a ∈ {a : ℕ × ℕ | a.2 ≠ p}, T.limitDeg a :=
      iSup₂_le fun q hq => iSup_le fun i => le_biSup T.limitDeg (show (i, q).2 ≠ p from hq)
    exact ((iSupIndep_limitDeg T).disjoint_biSup_biSup
      (s := {a : ℕ × ℕ | a.2 = p}) (t := {a : ℕ × ℕ | a.2 ≠ p})
      (Set.disjoint_left.2 @fun a ha hb => hb ha)).mono h1 h2
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · rw [iSupIndep_def]
    intro p
    rw [Submodule.disjoint_def]
    intro x hx hx'
    have h : (x : ∀ n, A n) ∈ ⨆ q, ⨆ (_ : q ≠ p), ⨆ i, T.limitDeg (i, q) :=
      (iSup₂_le fun q hq => Submodule.comap_mono (le_iSup₂_of_le q hq le_rfl) :
        (⨆ q, ⨆ (_ : q ≠ p), T.weightPiece q) ≤
          (⨆ q, ⨆ (_ : q ≠ p), ⨆ i, T.limitDeg (i, q)).comap T.projLimit.val.toLinearMap) hx'
    exact Subtype.ext (Submodule.disjoint_def.1 (iSupIndep_def.1 hW p) _ hx h)
  · refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨x, hx⟩ := x
    exact Submodule.iSup_induction' (motive := fun y hy =>
        (⟨y, hy⟩ : T.projLimit) ∈ ⨆ p, T.weightPiece p) T.limitDeg
      (fun a y hy => Submodule.mem_iSup_of_mem a.2
        (Submodule.mem_iSup_of_mem (p := fun i => T.limitDeg (i, a.2)) a.1 hy))
      (zero_mem _) (fun _ _ _ _ hy hz => add_mem hy hz) hx

/-- As a `K`-module, `A(X)` is `lim_→ (Ω(X, ℤ_ℓ) ⊗ ℚ_ℓ)`, the colimit of the `t`-degree components
along `Ω`: the dehomogenisation `M[Ω⁻¹]_0 = M / (Ω - 1) M` (Weil II (5.1.7), (5.2.1.6)). -/
theorem nonempty_rationalisedColimit_equiv :
    Nonempty (T.rationalisedColimit K ≃ₗ[K] T.rationalised K) := by
  classical
  set P := T.rationalisedPiece K
  set w : K ⊗[R] T.projLimit := (1 : K) ⊗ₜ T.omegaLim
  have hw : ∀ y, T.omegaMul.baseChange K y = w * y := fun y => by
    induction y using TensorProduct.induction_on with
    | zero => rw [map_zero, mul_zero]
    | tmul k m => rw [LinearMap.baseChange_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]; rfl
    | add y z hy hz => rw [map_add, hy, hz, mul_add]
  have hpow : ∀ k y, ((T.omegaMul.baseChange K) ^ k) y = w ^ k * y := fun k y => by
    induction k with
    | zero => rw [pow_zero, pow_zero, one_mul]; rfl
    | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, hw, pow_succ', mul_assoc]
  have hmk : T.rationalisedMk K w = 1 := rationalisedMk_omegaLim T K
  have ht : ∀ p, ∀ x ∈ P p, T.omegaMul.baseChange K x ∈ P (p + 1) := by
    rintro p _ ⟨y, rfl⟩
    refine ⟨(T.omegaMulPiece p).baseChange K y, ?_⟩
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
      ← LinearMap.baseChange_comp]
    rfl
  let f : T.rationalisedColimit K →ₗ[K] T.rationalised K :=
    Module.DirectLimit.lift K ℕ _ _ (fun p => (T.rationalisedMk K).toLinearMap ∘ₗ (P p).subtype)
      fun p q h x => by
        show T.rationalisedMk K (((T.omegaMul.baseChange K) ^ (q - p)) x) = T.rationalisedMk K x
        rw [hpow, map_mul, map_pow, hmk, one_pow, one_mul]
  have hint : DirectSum.IsInternal P := (isInternal_weightPiece T).baseChange (S := K)
  have htop : ∀ y, y ∈ ⨆ p, P p := fun y => hint.submodule_iSup_eq_top ▸ Submodule.mem_top
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap P) hint
  let ψ : K ⊗[R] T.projLimit →ₗ[K] T.rationalisedColimit K :=
    DirectSum.toModule K ℕ _ (fun p => Module.DirectLimit.of K ℕ _ _ p) ∘ₗ e.symm.toLinearMap
  have hψ : ∀ p y (hy : y ∈ P p), ψ y = Module.DirectLimit.of K ℕ _ _ p ⟨y, hy⟩ :=
    fun p y hy => by
      have : e.symm y = DirectSum.lof K ℕ (fun p => ↥(P p)) p ⟨y, hy⟩ := by
        rw [LinearEquiv.symm_apply_eq]
        exact (DirectSum.coeLinearMap_of P p ⟨y, hy⟩).symm
      simp only [ψ, LinearMap.comp_apply, LinearEquiv.coe_coe, this]
      exact DirectSum.toModule_lof K _ _
  have hψw : ∀ y, ψ (w * y) = ψ y := fun y =>
    Submodule.iSup_induction P (motive := fun y => ψ (w * y) = ψ y) (htop y)
      (fun p y hy => by
        have hy' : w * y ∈ P (p + 1) := hw y ▸ ht p y hy
        rw [hψ (p + 1) _ hy', hψ p y hy, ← Module.DirectLimit.of_f (hij := Nat.le_succ p)]
        congr 1
        ext1
        show w * y = ((T.omegaMul.baseChange K) ^ (p + 1 - p)) y
        rw [Nat.add_sub_cancel_left, pow_one, hw])
      (by rw [mul_zero]) fun y z hy hz => by rw [mul_add, map_add, map_add, hy, hz]
  let g : T.rationalised K →ₗ[K] T.rationalisedColimit K :=
    { toFun := Quotient.lift ψ fun x y h => by
        obtain ⟨z, hz⟩ := h
        rw [← sub_eq_zero, ← map_sub, hz, sub_mul, one_mul, map_sub, hψw, sub_self]
      map_add' := by rintro ⟨x⟩ ⟨y⟩; exact map_add ψ x y
      map_smul' := by rintro k ⟨x⟩; exact map_smul ψ k x }
  refine ⟨LinearEquiv.ofLinearMap f g ?_ ?_⟩
  · refine LinearMap.ext fun z => ?_
    obtain ⟨y, rfl⟩ := RingCon.mkₐ_surjective (α := K) _ z
    show f (ψ y) = T.rationalisedMk K y
    exact Submodule.iSup_induction P (motive := fun y => f (ψ y) = T.rationalisedMk K y) (htop y)
      (fun p y hy => by rw [hψ p y hy, Module.DirectLimit.lift_of]; rfl)
      (by rw [map_zero, map_zero, map_zero]) fun y z hy hz => by
        rw [map_add, map_add, hy, hz, map_add]
  · refine Module.DirectLimit.hom_ext fun p => LinearMap.ext fun x => ?_
    show g (f (Module.DirectLimit.of K ℕ _ _ p x)) = Module.DirectLimit.of K ℕ _ _ p x
    rw [Module.DirectLimit.lift_of]
    exact hψ p x.1 x.2

end Comparison

section PolyTower

/-- The constant tower `n ↦ ℤ[Ω]` (identity transitions, `Ω^p` in bidegree `(0, p)`, `d = 0`): the
tower of `X` a point with the divided powers dropped, over `ℤ`. -/
noncomputable def polyTower : BigradedDGAlgebraTower ℤ (fun _ : ℕ => AddMonoidAlgebra ℤ ℕ) where
  deg _ a := AddMonoidAlgebra.gradeBy ℤ (AddMonoidHom.inr ℕ ℕ) a
  isInternal _ := AddMonoidAlgebra.gradeBy.isInternal _
  one_mem _ := SetLike.GradedOne.one_mem
  mul_mem _ _ _ _ _ hx hy := SetLike.GradedMul.mul_mem hx hy
  mul_comm' _ a b x y hx hy := by
    rcases Nat.even_or_odd (a.1 * b.1) with h | h
    · rw [h.neg_one_pow, one_smul, mul_comm]
    · have ha : a.1 ≠ 0 := fun h0 => by simp [h0] at h
      have hx0 : x = 0 := by
        rw [← AddMonoidAlgebra.coeff_eq_zero, ← Finsupp.support_eq_empty,
          Finset.eq_empty_iff_forall_notMem]
        intro m hm
        exact ha (by rw [← hx m hm]; rfl)
      simp [hx0]
  d _ := 0
  d_mem _ _ _ _ := zero_mem _
  d_comp_d _ := by simp
  d_mul _ _ _ _ _ := by simp
  omega _ := AddMonoidAlgebra.single 1 1
  omega_mem _ := AddMonoidAlgebra.single_mem_gradeBy _ _ _
  d_omega _ := rfl
  transition _ := AlgHom.id ℤ _
  transition_deg _ _ _ hx := hx
  transition_d _ _ := rfl
  transition_omega _ := rfl

/-- Test (Weil II (5.2.1.8) at `X` a point: `A(pt) = ℚ_ℓ` in degree `0`): `A(pt)` is not zero;
evaluation at `Ω = 1` on level `0` is a ring map `A(pt) → ℚ` sending `1 ↦ 1`. -/
theorem nontrivial_rationalised_polyTower : Nontrivial (polyTower.rationalised ℚ) := by
  let g : polyTower.projLimit →ₐ[ℤ] ℚ := (AddMonoidAlgebra.lift ℤ ℚ ℕ 1).comp
    ((Pi.evalAlgHom ℤ (fun _ : ℕ => AddMonoidAlgebra ℤ ℕ) 0).comp polyTower.projLimit.val)
  let G : ℚ ⊗[ℤ] polyTower.projLimit →ₐ[ℚ] ℚ :=
    Algebra.TensorProduct.lift (Algebra.ofId ℚ ℚ) g fun _ _ => Commute.all _ _
  have hG : G ((1 : ℚ) ⊗ₜ polyTower.omegaLim - 1) = 0 := by
    rw [map_sub, map_one, Algebra.TensorProduct.lift_tmul, map_one, one_mul, sub_eq_zero]
    show AddMonoidAlgebra.lift ℤ ℚ ℕ 1 (AddMonoidAlgebra.single 1 1) = 1
    rw [AddMonoidAlgebra.lift_single, MonoidHom.one_apply, one_smul]
  refine ⟨⟨1, 0, fun h => ?_⟩⟩
  obtain ⟨y, hy⟩ := (RingCon.eq _).1
    (show ((1 : ℚ ⊗[ℤ] polyTower.projLimit) : polyTower.rationalised ℚ) =
      ((0 : ℚ ⊗[ℤ] polyTower.projLimit) : polyTower.rationalised ℚ) from h)
  have := congrArg G hy
  rw [sub_zero, map_one, map_mul, hG, zero_mul] at this
  exact one_ne_zero this

/-- The colimit `lim_→ (Ω(pt, ℤ) ⊗ ℚ)` is not zero either. -/
theorem nontrivial_rationalisedColimit_polyTower :
    Nontrivial (polyTower.rationalisedColimit ℚ) := by
  obtain ⟨e⟩ := nonempty_rationalisedColimit_equiv polyTower ℚ
  have := nontrivial_rationalised_polyTower
  exact e.toEquiv.nontrivial

/-- Test (Weil II (5.2.1.8) at `X` a point: `A(pt) = ℚ_ℓ` in degree `0`), in full for the point
tower over `ℤ → ℚ`: `A(pt) ≃ ℚ` as `ℚ`-algebras. Evaluation at `Ω = 1` on level `0` descends to
`A(pt) → ℚ`; every element of `Ω(pt, ℤ)` is a polynomial in `Ω`, so every class is a scalar. -/
theorem nonempty_rationalised_polyTower_algEquiv :
    Nonempty (polyTower.rationalised ℚ ≃ₐ[ℚ] ℚ) := by
  let ε : AddMonoidAlgebra ℤ ℕ →ₐ[ℤ] ℚ := AddMonoidAlgebra.lift ℤ ℚ ℕ 1
  let g : polyTower.projLimit →ₐ[ℤ] ℚ := ε.comp
    ((Pi.evalAlgHom ℤ (fun _ : ℕ => AddMonoidAlgebra ℤ ℕ) 0).comp polyTower.projLimit.val)
  let G : ℚ ⊗[ℤ] polyTower.projLimit →ₐ[ℚ] ℚ :=
    Algebra.TensorProduct.lift (Algebra.ofId ℚ ℚ) g fun _ _ => Commute.all _ _
  have hG : G ((1 : ℚ) ⊗ₜ polyTower.omegaLim - 1) = 0 := by
    rw [map_sub, map_one, Algebra.TensorProduct.lift_tmul, map_one, one_mul, sub_eq_zero]
    show AddMonoidAlgebra.lift ℤ ℚ ℕ 1 (AddMonoidAlgebra.single 1 1) = 1
    rw [AddMonoidAlgebra.lift_single, MonoidHom.one_apply, one_smul]
  let Gbar : polyTower.rationalised ℚ →ₐ[ℚ] ℚ :=
    RingCon.liftₐ _ G fun x y h => by
      obtain ⟨z, hz⟩ := h
      show G x = G y
      rw [← sub_eq_zero, ← map_sub, hz, map_mul, hG, zero_mul]
  let φ : AddMonoidAlgebra ℤ ℕ →ₐ[ℤ] polyTower.projLimit :=
    AddMonoidAlgebra.lift ℤ _ ℕ (powersHom _ polyTower.omegaLim)
  have hφ : ∀ n, (Pi.evalAlgHom ℤ (fun _ : ℕ => AddMonoidAlgebra ℤ ℕ) n).comp
      (polyTower.projLimit.val.comp φ) = AlgHom.id ℤ _ := fun n => by
    refine AddMonoidAlgebra.algHom_ext (fun k => ?_) (Subsingleton.elim _ _)
    simp only [AlgHom.comp_apply, Pi.evalAlgHom_apply, Subalgebra.coe_val, AlgHom.id_apply, φ,
      AddMonoidAlgebra.lift_single, powersHom_apply, one_smul, SubmonoidClass.coe_pow,
      Pi.pow_apply, toAdd_ofAdd]
    show (AddMonoidAlgebra.single 1 1 : AddMonoidAlgebra ℤ ℕ) ^ k = _
    rw [AddMonoidAlgebra.single_pow, one_pow, smul_eq_mul, mul_one]
  have hconst : ∀ (m : polyTower.projLimit) n, m.1 n = m.1 0 := fun m n => by
    induction n with
    | zero => rfl
    | succ n ih => exact (projLimit_compatible polyTower m.2 n).trans ih
  have hm : ∀ m : polyTower.projLimit, m = φ (m.1 0) := fun m =>
    Subtype.ext <| funext fun n => by
      rw [hconst m n]
      exact (AlgHom.congr_fun (hφ n) (m.1 0)).symm
  have hψ : ((polyTower.rationalisedMk ℚ).restrictScalars ℤ).comp
      ((Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ)).comp φ) =
      (IsScalarTower.toAlgHom ℤ ℚ (polyTower.rationalised ℚ)).comp ε := by
    refine AddMonoidAlgebra.algHom_ext (fun k => ?_) (Subsingleton.elim _ _)
    have hk : (1 : ℚ) ⊗ₜ[ℤ] (polyTower.omegaLim ^ k) = ((1 : ℚ) ⊗ₜ polyTower.omegaLim) ^ k := by
      rw [Algebra.TensorProduct.tmul_pow, one_pow]
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, φ, ε,
      Algebra.TensorProduct.includeRight_apply, IsScalarTower.coe_toAlgHom',
      AddMonoidAlgebra.lift_single, powersHom_apply, one_smul, toAdd_ofAdd, MonoidHom.one_apply]
    rw [hk, map_pow, rationalisedMk_omegaLim, one_pow, map_one]
  have key : ∀ y, polyTower.rationalisedMk ℚ y = algebraMap ℚ _ (G y) := fun y => by
    induction y using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, map_zero]
    | tmul k m =>
      have := AlgHom.congr_fun hψ (m.1 0)
      simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
        Algebra.TensorProduct.includeRight_apply, IsScalarTower.coe_toAlgHom'] at this
      rw [← hm] at this
      rw [← mul_one k, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul, map_smul, this,
        Algebra.TensorProduct.lift_tmul, map_one, one_mul, Algebra.smul_def, ← map_mul]
      congr 2
    | add y z hy hz => rw [map_add, map_add, map_add, hy, hz]
  refine ⟨AlgEquiv.ofAlgHom Gbar (Algebra.ofId ℚ _) (AlgHom.ext fun c => ?_) ?_⟩
  · exact AlgHom.commutes Gbar c
  · refine AlgHom.ext fun z => ?_
    obtain ⟨y, rfl⟩ := RingCon.mkₐ_surjective (α := ℚ) _ z
    exact (key y).symm

end PolyTower

section SimplexTower

open MvPolynomial TrivSqZeroExt

/-- The coefficient ring `ℤ/ℓⁿ⁺¹[x₀, x₁]` of the level-`n` forms on the 1-simplex. -/
abbrev SimplexPoly (ℓ n : ℕ) : Type := MvPolynomial (Fin 2) (ZMod (ℓ ^ (n + 1)))

/-- Level `n`: `ℤ/ℓⁿ⁺¹[x₀, x₁] ⊗ Λ(dx₀)`, the dual numbers `f + g · dx₀` (`dx₀ ∧ dx₀ = 0`). -/
abbrev SimplexLevel (ℓ n : ℕ) : Type := TrivSqZeroExt (SimplexPoly ℓ n) (SimplexPoly ℓ n)

/-- Homogeneous polynomials of degree `p`, as a `ℤ`-submodule. -/
noncomputable abbrev simplexHom (ℓ n p : ℕ) : Submodule ℤ (SimplexPoly ℓ n) :=
  (homogeneousSubmodule (Fin 2) (ZMod (ℓ ^ (n + 1))) p).restrictScalars ℤ

/-- The bidegree-`(i, p)` piece: `f` homogeneous of degree `p` for `(0, p)`, `g · dx₀` with `g`
homogeneous of degree `p` for `(1, p + 1)` (`xᵢ` of bidegree `(0, 1)`, `dx₀` of bidegree
`(1, 1)`), and `0` otherwise. -/
noncomputable def simplexDeg (ℓ n : ℕ) : ℕ × ℕ → Submodule ℤ (SimplexLevel ℓ n)
  | (0, p) => (simplexHom ℓ n p).map
      (inlHom (SimplexPoly ℓ n) (SimplexPoly ℓ n)).toAddMonoidHom.toIntLinearMap
  | (1, p + 1) => (simplexHom ℓ n p).map
      ((inrHom (SimplexPoly ℓ n) (SimplexPoly ℓ n)).restrictScalars ℤ)
  | _ => ⊥

theorem simplexDeg_cases {ℓ n : ℕ} {a : ℕ × ℕ} {x : SimplexLevel ℓ n}
    (hx : x ∈ simplexDeg ℓ n a) :
    (∃ p f, a = (0, p) ∧ f ∈ simplexHom ℓ n p ∧ x = inl f) ∨
      (∃ p g, a = (1, p + 1) ∧ g ∈ simplexHom ℓ n p ∧ x = inr g) ∨ x = 0 := by
  obtain ⟨_ | _ | i, _ | p⟩ := a
  · obtain ⟨f, hf, rfl⟩ := hx; exact Or.inl ⟨_, f, rfl, hf, rfl⟩
  · obtain ⟨f, hf, rfl⟩ := hx; exact Or.inl ⟨_, f, rfl, hf, rfl⟩
  · exact Or.inr (Or.inr ((Submodule.mem_bot ℤ).1 hx))
  · obtain ⟨g, hg, rfl⟩ := hx; exact Or.inr (Or.inl ⟨_, g, rfl, hg, rfl⟩)
  · exact Or.inr (Or.inr ((Submodule.mem_bot ℤ).1 hx))
  · exact Or.inr (Or.inr ((Submodule.mem_bot ℤ).1 hx))

theorem inl_mem_simplexDeg {ℓ n p : ℕ} {f : SimplexPoly ℓ n} (hf : f.IsHomogeneous p) :
    (inl f : SimplexLevel ℓ n) ∈ simplexDeg ℓ n (0, p) := ⟨f, hf, rfl⟩

theorem inr_mem_simplexDeg {ℓ n p : ℕ} {g : SimplexPoly ℓ n} (hg : g.IsHomogeneous p) :
    (inr g : SimplexLevel ℓ n) ∈ simplexDeg ℓ n (1, p + 1) := ⟨g, hg, rfl⟩

theorem fst_eq_zero_of_mem_simplexDeg {ℓ n : ℕ} {a : ℕ × ℕ} {x : SimplexLevel ℓ n}
    (hx : x ∈ simplexDeg ℓ n a) (ha : a.1 ≠ 0) : x.fst = 0 := by
  obtain ⟨p, f, rfl, -, rfl⟩ | ⟨p, g, rfl, -, rfl⟩ | rfl := simplexDeg_cases hx
  · exact absurd rfl ha
  · rfl
  · rfl

theorem simplexDeg_isInternal (ℓ n : ℕ) : DirectSum.IsInternal (simplexDeg ℓ n) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · rw [iSupIndep_def]
    intro a
    rw [Submodule.disjoint_def]
    intro x hx hx'
    obtain ⟨p, f, rfl, hf, rfl⟩ | ⟨p, g, rfl, hg, rfl⟩ | rfl := simplexDeg_cases hx
    · let π : SimplexLevel ℓ n →ₗ[ℤ] SimplexPoly ℓ n :=
        ((homogeneousComponent p).restrictScalars ℤ) ∘ₗ
          (fstHom ℤ (SimplexPoly ℓ n) (SimplexPoly ℓ n)).toLinearMap
      have hπ : ∀ b, b ≠ (0, p) → simplexDeg ℓ n b ≤ LinearMap.ker π := fun b hb y hy => by
        obtain ⟨q, f', rfl, hf', rfl⟩ | ⟨q, g', rfl, hg', rfl⟩ | rfl := simplexDeg_cases hy
        · have hpq : p ≠ q := fun h => hb (h ▸ rfl)
          simp [π, homogeneousComponent_of_mem hf', hpq]
        · simp [π]
        · exact zero_mem _
      have h0 : π (inl f) = 0 := (iSup₂_le hπ) hx'
      simp [π, homogeneousComponent_of_mem hf] at h0
      simp [h0]
    · let π : SimplexLevel ℓ n →ₗ[ℤ] SimplexPoly ℓ n :=
        ((homogeneousComponent p).restrictScalars ℤ) ∘ₗ
          ((sndHom (SimplexPoly ℓ n) (SimplexPoly ℓ n)).restrictScalars ℤ)
      have hπ : ∀ b, b ≠ (1, p + 1) → simplexDeg ℓ n b ≤ LinearMap.ker π := fun b hb y hy => by
        obtain ⟨q, f', rfl, hf', rfl⟩ | ⟨q, g', rfl, hg', rfl⟩ | rfl := simplexDeg_cases hy
        · simp [π]
        · have hpq : p ≠ q := fun h => hb (h ▸ rfl)
          simp [π, homogeneousComponent_of_mem hg', hpq]
        · exact zero_mem _
      have h0 : π (inr g) = 0 := (iSup₂_le hπ) hx'
      simp [π, homogeneousComponent_of_mem hg] at h0
      simp [h0]
    · rfl
  · refine eq_top_iff.2 fun x _ => ?_
    have hl : ∀ (s : Finset ℕ) (f : ℕ → SimplexPoly ℓ n), (inl (∑ i ∈ s, f i) : SimplexLevel ℓ n) =
        ∑ i ∈ s, inl (f i) := fun s f => map_sum (inlHom (SimplexPoly ℓ n) (SimplexPoly ℓ n)) f s
    have hr : ∀ (s : Finset ℕ) (f : ℕ → SimplexPoly ℓ n), (inr (∑ i ∈ s, f i) : SimplexLevel ℓ n) =
        ∑ i ∈ s, inr (f i) := fun s f => map_sum (inrHom (SimplexPoly ℓ n) (SimplexPoly ℓ n)) f s
    rw [← inl_fst_add_inr_snd_eq x, ← sum_homogeneousComponent x.fst,
      ← sum_homogeneousComponent x.snd, hl, hr]
    exact add_mem (Submodule.sum_mem _ fun p _ => Submodule.mem_iSup_of_mem (0, p)
      (inl_mem_simplexDeg (homogeneousComponent_isHomogeneous p _)))
      (Submodule.sum_mem _ fun p _ => Submodule.mem_iSup_of_mem (1, p + 1)
        (inr_mem_simplexDeg (homogeneousComponent_isHomogeneous p _)))

/-- The derivation `∂/∂x₀ - ∂/∂x₁`: `df = (∂₀f - ∂₁f) dx₀` as `dx₁ = -dx₀` (`dt = 0`). -/
noncomputable def simplexDer (ℓ n : ℕ) :
    Derivation (ZMod (ℓ ^ (n + 1))) (SimplexPoly ℓ n) (SimplexPoly ℓ n) :=
  pderiv 0 - pderiv 1

/-- The differential `f + g · dx₀ ↦ (∂₀f - ∂₁f) · dx₀`. -/
noncomputable def simplexD (ℓ n : ℕ) : SimplexLevel ℓ n →ₗ[ℤ] SimplexLevel ℓ n :=
  ((inrHom (SimplexPoly ℓ n) (SimplexPoly ℓ n)).restrictScalars ℤ) ∘ₗ
    ((simplexDer ℓ n).toLinearMap.restrictScalars ℤ) ∘ₗ
      (fstHom ℤ (SimplexPoly ℓ n) (SimplexPoly ℓ n)).toLinearMap

theorem simplexD_apply (ℓ n : ℕ) (x : SimplexLevel ℓ n) :
    simplexD ℓ n x = inr (simplexDer ℓ n x.fst) := rfl

/-- Reduction of coefficients `ℤ/ℓⁿ⁺² → ℤ/ℓⁿ⁺¹` on polynomials. -/
noncomputable def simplexMap (ℓ n : ℕ) : SimplexPoly ℓ (n + 1) →+* SimplexPoly ℓ n :=
  MvPolynomial.map (ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ (n + 1))) (ZMod (ℓ ^ (n + 1))))

/-- The transition `Ω_{n+1} → Ω_n`: reduction of coefficients on both components. -/
noncomputable def simplexTransition (ℓ n : ℕ) : SimplexLevel ℓ (n + 1) →ₐ[ℤ] SimplexLevel ℓ n :=
  RingHom.toIntAlgHom
    { toFun := fun x => inl (simplexMap ℓ n x.fst) + inr (simplexMap ℓ n x.snd)
      map_one' := by ext <;> simp
      map_mul' := fun x y => by
        ext
        · simp only [fst_mul, fst_add, fst_inl, fst_inr, add_zero, map_mul]
        · simp only [snd_mul, snd_add, snd_inl, snd_inr, fst_add, fst_inl, fst_inr, zero_add,
            add_zero, map_add, map_mul, smul_eq_mul, op_smul_eq_mul]
      map_zero' := by ext <;> simp
      map_add' := fun x y => by ext <;> simp }

theorem simplexTransition_fst (ℓ n : ℕ) (x : SimplexLevel ℓ (n + 1)) :
    (simplexTransition ℓ n x).fst = simplexMap ℓ n x.fst := by
  show (inl (simplexMap ℓ n x.fst) + inr (simplexMap ℓ n x.snd) : SimplexLevel ℓ n).fst = _
  rw [fst_add, fst_inl, fst_inr, add_zero]

theorem simplexTransition_inl (ℓ n : ℕ) (f : SimplexPoly ℓ (n + 1)) :
    simplexTransition ℓ n (inl f) = inl (simplexMap ℓ n f) := by
  show inl (simplexMap ℓ n (inl f : SimplexLevel ℓ (n + 1)).fst) +
    inr (simplexMap ℓ n (inl f : SimplexLevel ℓ (n + 1)).snd) = _
  rw [fst_inl, snd_inl, map_zero, inr_zero, add_zero]

theorem simplexTransition_inr (ℓ n : ℕ) (g : SimplexPoly ℓ (n + 1)) :
    simplexTransition ℓ n (inr g) = inr (simplexMap ℓ n g) := by
  show inl (simplexMap ℓ n (inr g : SimplexLevel ℓ (n + 1)).fst) +
    inr (simplexMap ℓ n (inr g : SimplexLevel ℓ (n + 1)).snd) = _
  rw [fst_inr, snd_inr, map_zero, inl_zero, zero_add]

/-- The tower for the 1-simplex built from ordinary (not divided) polynomials. Level `n` is the
algebra `ℤ/ℓⁿ⁺¹[x₀, x₁] ⊗ Λ(dx₀)`, with `xᵢ` of bidegree `(0, 1)` and `dx₀` of bidegree `(1, 1)`.
The grading, multiplication and differential are given below, and the transition maps are
reduction of coefficients.
This is the analogue, without divided powers, of Deligne's `Ω(Δ[1], ℤ/ℓⁿ)`: Deligne's `Ω(σ)`
(Weil II (5.1.6.1), (5.1.7), (5.1.8)) uses the integral divided powers `ℤ{xᵢ}`, where
`x₀^ℓ = 0` over `ℤ/ℓ`, whereas `x₀^ℓ ≠ 0` here. -/
noncomputable def simplexTower (ℓ : ℕ) : BigradedDGAlgebraTower ℤ (SimplexLevel ℓ) where
  deg n := simplexDeg ℓ n
  isInternal n := simplexDeg_isInternal ℓ n
  one_mem n := by simpa using inl_mem_simplexDeg (ℓ := ℓ) (n := n) (isHomogeneous_one _ _)
  mul_mem n := @fun a b x y hx hy => by
    obtain ⟨p, f, rfl, hf, rfl⟩ | ⟨p, f, rfl, hf, rfl⟩ | rfl := simplexDeg_cases hx
    · obtain ⟨q, g, rfl, hg, rfl⟩ | ⟨q, g, rfl, hg, rfl⟩ | rfl := simplexDeg_cases hy
      · simpa [← inl_mul_inl] using inl_mem_simplexDeg (ℓ := ℓ) (n := n) (hf.mul hg)
      · have h := inr_mem_simplexDeg (ℓ := ℓ) (n := n) (hf.mul hg)
        rw [show (0, p) + (1, q + 1) = (1, p + q + 1) by simp [Prod.ext_iff]; omega]
        simpa [inl_mul_inr] using h
      · simpa using zero_mem _
    · obtain ⟨q, g, rfl, hg, rfl⟩ | ⟨q, g, rfl, hg, rfl⟩ | rfl := simplexDeg_cases hy
      · have h := inr_mem_simplexDeg (ℓ := ℓ) (n := n) (hf.mul hg)
        rw [show (1, p + 1) + (0, q) = (1, p + q + 1) by simp [Prod.ext_iff]; omega,
          inr_mul_inl, op_smul_eq_mul]
        exact h
      · simpa using zero_mem _
      · simpa using zero_mem _
    · simpa using zero_mem _
  mul_comm' n := @fun a b x y hx hy => by
    rcases Nat.even_or_odd (a.1 * b.1) with h | h
    · rw [h.neg_one_pow, one_smul, mul_comm]
    · have h1 := fst_eq_zero_of_mem_simplexDeg hx (Nat.odd_mul.1 h).1.pos.ne'
      have h2 := fst_eq_zero_of_mem_simplexDeg hy (Nat.odd_mul.1 h).2.pos.ne'
      have hxy : ∀ u v : SimplexLevel ℓ n, u.fst = 0 → v.fst = 0 → u * v = 0 :=
        fun u v hu hv => by ext <;> simp [hu, hv]
      rw [hxy x y h1 h2, hxy y x h2 h1, smul_zero]
  d n := simplexD ℓ n
  d_mem n := @fun a x hx => by
    obtain ⟨p, f, rfl, hf, rfl⟩ | ⟨p, g, rfl, hg, rfl⟩ | rfl := simplexDeg_cases hx
    · rcases p with _ | p
      · obtain ⟨c, rfl⟩ : ∃ c, f = C c :=
          ⟨_, totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_zero_iff_isHomogeneous _).2 hf)⟩
        simp [simplexD_apply, simplexDer]
      · refine inr_mem_simplexDeg (p := p) ?_
        exact (hf.pderiv (i := 0)).sub (hf.pderiv (i := 1))
    · simp [simplexD_apply]
    · simp
  d_comp_d n := LinearMap.ext fun x => by simp [simplexD_apply]
  d_mul n := @fun a x y hx => by
    have hs : (-1 : ℤ) ^ a.1 • (x * simplexD ℓ n y) = x * simplexD ℓ n y := by
      rcases Nat.even_or_odd a.1 with h | h
      · rw [h.neg_one_pow, one_smul]
      · have h0 := fst_eq_zero_of_mem_simplexDeg hx h.pos.ne'
        rw [show x * simplexD ℓ n y = 0 by ext <;> simp [simplexD_apply, h0], smul_zero]
    rw [hs]
    refine TrivSqZeroExt.ext ?_ ?_
    · simp [simplexD_apply]
    · simp only [simplexD_apply, snd_add, snd_mul, fst_inr, snd_inr, fst_mul, zero_smul,
        add_zero, op_smul_eq_mul, smul_eq_mul, Derivation.leibniz,
        MulOpposite.op_zero]
      ring
  omega n := inl (X 0 + X 1)
  omega_mem n := inl_mem_simplexDeg ((isHomogeneous_X _ 0).add (isHomogeneous_X _ 1))
  d_omega n := by simp [simplexD_apply, simplexDer, pderiv_X]
  transition n := simplexTransition ℓ n
  transition_deg n := @fun a x hx => by
    obtain ⟨p, f, rfl, hf, rfl⟩ | ⟨p, g, rfl, hg, rfl⟩ | rfl := simplexDeg_cases hx
    · rw [simplexTransition_inl]; exact inl_mem_simplexDeg (hf.map _)
    · rw [simplexTransition_inr]; exact inr_mem_simplexDeg (hg.map _)
    · simpa using zero_mem _
  transition_d n x := by
    show simplexTransition ℓ n (inr (simplexDer ℓ (n + 1) x.fst)) =
      inr (simplexDer ℓ n (simplexTransition ℓ n x).fst)
    rw [simplexTransition_inr, simplexTransition_fst]
    simp only [simplexDer, simplexMap, Derivation.coe_sub, Pi.sub_apply, map_sub, pderiv_map]
  transition_omega n := by rw [simplexTransition_inl]; simp [simplexMap]

/-- The 1-simplex tower at `ℓ = 3`: `ℤ/3ⁿ⁺¹[x₀, x₁] ⊗ Λ(dx₀)`. This is an analogue, without
divided powers, of Deligne's `Ω(Δ[1], ℤ/3ⁿ)` (Weil II (5.1.6.1) uses the divided powers
`ℤ{xᵢ}`, where `x₀³ = 0` over `ℤ/3`; here `x₀³ ≠ 0`). -/
noncomputable def simplexTowerThree : BigradedDGAlgebraTower ℤ (SimplexLevel 3) := simplexTower 3

/-- Non-degeneracy: `d x₀ = dx₀ ≠ 0`, an element of exterior degree `1`. -/
theorem simplexTowerThree_d_ne_zero (n : ℕ) :
    simplexTowerThree.d n (inl (X 0)) ≠ 0 ∧
      simplexTowerThree.d n (inl (X 0)) ∈ simplexTowerThree.deg n (1, 1) := by
  have : Fact (1 < 3 ^ (n + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero n) (by norm_num)⟩
  refine ⟨fun h => ?_, simplexTowerThree.d_mem n (inl_mem_simplexDeg (isHomogeneous_X _ 0))⟩
  have := congrArg TrivSqZeroExt.snd h
  simp [simplexTowerThree, simplexTower, simplexD_apply, simplexDer, pderiv_X] at this

/-- The sign of `d x₁`: `d x₁ = -d x₀`, as `d t = 0` for `t = x₀ + x₁`. -/
theorem simplexTower_d_X_one (ℓ n : ℕ) :
    (simplexTower ℓ).d n (inl (X 1)) = -(simplexTower ℓ).d n (inl (X 0)) := by
  ext <;> simp [simplexTower, simplexD_apply, simplexDer, pderiv_X]

/-- The Leibniz rule in the model: `d(x₀ · dx₀) = dx₀ · dx₀ + x₀ · d(dx₀) = 0`. -/
theorem simplexTower_d_X_mul_dX (ℓ n : ℕ) :
    (simplexTower ℓ).d n (inl (X 0) * (simplexTower ℓ).d n (inl (X 0))) = 0 := by
  rw [(simplexTower ℓ).d_mul n _ (inl_mem_simplexDeg (isHomogeneous_X _ 0))]
  ext <;> simp [simplexTower, simplexD_apply]

end SimplexTower

end BigradedDGAlgebraTower
