import Canon.AlgebraicTopology.Spectrum.LMS.Universe
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Topology.Algebra.Constructions

universe u

noncomputable section

namespace CoordinateFree.LMSUniverseWidening.FamilyWidth

open CoordinateFree

/-- `ℝ^∞`: the span of the standard basis vectors `eₙ` of `ℓ²(ℕ)`.

See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, Definitions 2.3(i), pdf p. 37.
Catalogue: ht-def-the-families-u-u-and-u-u-associated-to-a-pair-of-g-universes. -/
abbrev realInfty : Submodule ℝ (lp (fun _ : ℕ => ℝ) 2) :=
  Submodule.span ℝ (Set.range fun n : ℕ => lp.single 2 n (1 : ℝ))

/-- The standard basis vectors of `ℓ²(ℕ)` are orthonormal.

See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, Definitions 2.3(i), pdf p. 37.
Catalogue: ht-def-the-families-u-u-and-u-u-associated-to-a-pair-of-g-universes. -/
theorem orthonormal_single : Orthonormal ℝ fun n : ℕ => lp.single 2 n (1 : ℝ) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [lp.inner_single_left, lp.single_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

/-- `ℝ^∞` has countably infinite dimension.

See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, Definitions 2.3(i), pdf p. 37.
Catalogue: ht-def-the-families-u-u-and-u-u-associated-to-a-pair-of-g-universes. -/
theorem isUniverse_realInfty : IsUniverse realInfty :=
  ⟨(rank_span orthonormal_single.linearIndependent).trans
    ((Cardinal.mk_range_eq _ orthonormal_single.linearIndependent.injective).trans
      Cardinal.mk_nat)⟩

/-- In a universe, every finite-dimensional inner-product space embeds isometrically orthogonally
to any finite-dimensional subspace.

See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, Definitions 2.3(i), pdf p. 37.
Catalogue: ht-def-the-families-u-u-and-u-u-associated-to-a-pair-of-g-universes. -/
theorem exists_isometry_orthogonal {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [IsUniverse U] (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (W : Submodule ℝ U) [FiniteDimensional ℝ W] :
    ∃ f : V →ₗᵢ[ℝ] U, ∀ v, f v ∈ Wᗮ := by
  have : CompleteSpace W := FiniteDimensional.complete ℝ W
  have hc : IsCompl W Wᗮ := Submodule.isCompl_orthogonal W
  have hr := Submodule.rank_sup_add_rank_inf_eq W Wᗮ
  rw [hc.sup_eq_top, hc.inf_eq_bot, rank_top, rank_bot, add_zero,
    IsUniverse.rank_eq_aleph0 (U := U)] at hr
  have hperp : (Module.finrank ℝ V : Cardinal) ≤ Module.rank ℝ Wᗮ := by
    by_contra h
    exact (Cardinal.add_lt_aleph0 (Module.rank_lt_aleph0 ℝ W)
      ((not_le.1 h).trans Cardinal.natCast_lt_aleph0)).ne hr.symm
  obtain ⟨s, hs, hli⟩ := le_rank_iff_exists_linearIndependent_finset.1 hperp
  have hS : Module.finrank ℝ (Submodule.span ℝ (s : Set Wᗮ)) = Module.finrank ℝ V := by
    rw [finrank_span_finset_eq_card hli, hs]
  let e : V ≃ₗᵢ[ℝ] Submodule.span ℝ (s : Set Wᗮ) := (stdOrthonormalBasis ℝ V).repr.trans
    ((stdOrthonormalBasis ℝ (Submodule.span ℝ (s : Set Wᗮ))).reindex (finCongr hS)).repr.symm
  exact ⟨Wᗮ.subtypeₗᵢ.comp ((Submodule.span ℝ (s : Set Wᗮ)).subtypeₗᵢ.comp e.toLinearIsometry),
    fun v => ((e v : Submodule.span ℝ (s : Set Wᗮ)) : Wᗮ).2⟩

section Sign

variable {P : Type u} [NormedAddCommGroup P] [InnerProductSpace ℝ P]

omit [NormedAddCommGroup P] [InnerProductSpace ℝ P] in
/-- Points of `P ⊕ P` agree when their coordinates do.

See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, Definitions 2.3(i), pdf p. 37.
Catalogue: ht-def-the-families-u-u-and-u-u-associated-to-a-pair-of-g-universes. -/
theorem dbl_ext {x y : WithLp 2 (P × P)} (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) : x = y :=
  (WithLp.ext_iff 2).2 (Prod.ext h₁ h₂)

/-- `σ(x, y) = (x, -y)` on `P ⊕ P`.

See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, Definitions 2.3(i), pdf p. 37.
Catalogue: ht-def-the-families-u-u-and-u-u-associated-to-a-pair-of-g-universes. -/
def flipSnd : WithLp 2 (P × P) ≃ₗᵢ[ℝ] WithLp 2 (P × P) where
  toFun x := WithLp.toLp 2 (x.fst, -x.snd)
  invFun x := WithLp.toLp 2 (x.fst, -x.snd)
  map_add' x y := dbl_ext rfl (neg_add _ _)
  map_smul' c x := dbl_ext rfl (smul_neg c _).symm
  left_inv x := dbl_ext rfl (neg_neg _)
  right_inv x := dbl_ext rfl (neg_neg _)
  norm_map' x := by simp [WithLp.prod_norm_eq_of_L2]

/-- The action of `ℤˣ` on `P ⊕ P`: trivial on the first summand, by sign on the second.

See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, Definitions 2.3(i), pdf p. 37.
Catalogue: ht-def-the-families-u-u-and-u-u-associated-to-a-pair-of-g-universes. -/
def signAct : ℤˣ →* (WithLp 2 (P × P) ≃ₗᵢ[ℝ] WithLp 2 (P × P)) where
  toFun g := if (g : ℤ) = 1 then 1 else flipSnd
  map_one' := if_pos rfl
  map_mul' a b := by
    rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
      refine LinearIsometryEquiv.ext fun x => dbl_ext ?_ ?_ <;>
      simp [LinearIsometryEquiv.coe_mul, flipSnd]

/-- `ℤˣ` fixes the first coordinate.

See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, Definitions 2.3(i), pdf p. 37.
Catalogue: ht-def-the-families-u-u-and-u-u-associated-to-a-pair-of-g-universes. -/
theorem signAct_fst (g : ℤˣ) (x : WithLp 2 (P × P)) : (signAct g x).fst = x.fst := by
  rcases Int.units_eq_one_or g with rfl | rfl <;> simp [signAct, flipSnd]

/-- `ℤˣ` acts on the second coordinate by sign.

See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, Definitions 2.3(i), pdf p. 37.
Catalogue: ht-def-the-families-u-u-and-u-u-associated-to-a-pair-of-g-universes. -/
theorem signAct_snd (g : ℤˣ) (x : WithLp 2 (P × P)) :
    (signAct g x).snd = ((g : ℤ) : ℝ) • x.snd := by
  rcases Int.units_eq_one_or g with rfl | rfl <;> simp [signAct, flipSnd]

/-- A finite-dimensional subspace lies in a finite-dimensional invariant one, for a finite
group: the sum of its translates.

See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, Definitions 2.3(i), pdf p. 37.
Catalogue: ht-def-the-families-u-u-and-u-u-associated-to-a-pair-of-g-universes. -/
theorem exists_invariant_le_of_finite {G : Type*} [Group G] [Finite G] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ρ : G →* (E ≃ₗᵢ[ℝ] E))
    (W : Submodule ℝ E) (hW : FiniteDimensional ℝ W) : ∃ V : Submodule ℝ E,
      FiniteDimensional ℝ V ∧ (∀ g, ∀ v ∈ V, ρ g v ∈ V) ∧ W ≤ V := by
  refine ⟨⨆ g, W.map (ρ g).toLinearEquiv.toLinearMap, inferInstance, fun g v hv => ?_,
    fun w hw => Submodule.mem_iSup_of_mem 1 ⟨w, hw, by simp⟩⟩
  refine Submodule.iSup_induction _ (motive := fun v => ρ g v ∈ _) hv ?_ ?_ ?_
  · rintro h _ ⟨w, hw, rfl⟩
    exact Submodule.mem_iSup_of_mem (g * h) ⟨w, hw, by simp [LinearIsometryEquiv.coe_mul]⟩
  · simp
  · intro x y hx hy
    simpa using add_mem hx hy

variable [IsUniverse P]

/-- `P ⊕ P` is a universe when `P` is.

See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, Definitions 2.3(i), pdf p. 37.
Catalogue: ht-def-the-families-u-u-and-u-u-associated-to-a-pair-of-g-universes. -/
theorem isUniverse_dbl : IsUniverse (WithLp 2 (P × P)) :=
  ⟨by rw [(WithLp.linearEquiv 2 ℝ (P × P)).rank_eq, rank_prod', IsUniverse.rank_eq_aleph0,
    Cardinal.aleph0_add_aleph0]⟩

/-- The `ℤˣ`-universe `P ⊕ P^σ` on a universe `P` with a nonzero vector `e`: `ℤˣ` acts
trivially on the first summand and by sign on the second.

See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, Definitions 2.3(i), pdf p. 37.
Catalogue: ht-def-the-families-u-u-and-u-u-associated-to-a-pair-of-g-universes. -/
def signUniverse (e : P) (he : e ≠ 0) : GUniverse ℤˣ (WithLp 2 (P × P)) where
  act := signAct
  continuous_act _ := continuous_of_discreteTopology
  isUniverse := isUniverse_dbl
  exists_invariant_le W hW := exists_invariant_le_of_finite signAct W hW
  exists_fixed := ⟨WithLp.toLp 2 (e, 0), fun h => he (congrArg WithLp.fst h),
    fun g => dbl_ext (signAct_fst g _) (by rw [signAct_snd]; simp)⟩
  exists_copy V W hV hW _ := by
    let V₁ := V.map (WithLp.fstₗ 2 ℝ P P)
    let V₂ := V.map (WithLp.sndₗ 2 ℝ P P)
    let W₁ := W.map (WithLp.fstₗ 2 ℝ P P)
    let W₂ := W.map (WithLp.sndₗ 2 ℝ P P)
    obtain ⟨f₁, hf₁⟩ := exists_isometry_orthogonal V₁ W₁
    obtain ⟨f₂, hf₂⟩ := exists_isometry_orthogonal V₂ W₂
    let g₁ : V →ₗ[ℝ] V₁ := (WithLp.fstₗ 2 ℝ P P).restrict fun x hx => Submodule.mem_map_of_mem hx
    let g₂ : V →ₗ[ℝ] V₂ := (WithLp.sndₗ 2 ℝ P P).restrict fun x hx => Submodule.mem_map_of_mem hx
    let F : V →ₗ[ℝ] WithLp 2 (P × P) := (WithLp.linearEquiv 2 ℝ (P × P)).symm.toLinearMap ∘ₗ
      (f₁.toLinearMap ∘ₗ g₁).prod (f₂.toLinearMap ∘ₗ g₂)
    have hF₁ : ∀ v, (F v).fst = f₁ (g₁ v) := fun _ => rfl
    have hF₂ : ∀ v, (F v).snd = f₂ (g₂ v) := fun _ => rfl
    refine ⟨⟨F, fun v => ?_⟩, fun g v v' hv => dbl_ext ?_ ?_, fun v => ?_⟩
    · change ‖F v‖ = ‖(v : WithLp 2 (P × P))‖
      rw [WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2, hF₁, hF₂,
        f₁.norm_map, f₂.norm_map]
      rfl
    · change (F v').fst = (signAct g (F v)).fst
      rw [signAct_fst, hF₁, hF₁]
      congr 1
      have h := congrArg WithLp.fst hv
      rw [signAct_fst] at h
      exact Subtype.ext h
    · change (F v').snd = (signAct g (F v)).snd
      rw [signAct_snd, hF₂, hF₂, ← map_smul]
      congr 1
      have h := congrArg WithLp.snd hv
      rw [signAct_snd] at h
      exact Subtype.ext h
    · rw [Submodule.mem_orthogonal]
      intro w hw
      change inner ℝ w (F v) = 0
      rw [WithLp.prod_inner_apply]
      change inner ℝ w.fst (F v).fst + inner ℝ w.snd (F v).snd = 0
      have h₁ : inner ℝ w.fst (f₁ (g₁ v)) = 0 :=
        Submodule.inner_right_of_mem_orthogonal (Submodule.mem_map_of_mem hw) (hf₁ _)
      have h₂ : inner ℝ w.snd (f₂ (g₂ v)) = 0 :=
        Submodule.inner_right_of_mem_orthogonal (Submodule.mem_map_of_mem hw) (hf₂ _)
      rw [hF₁, hF₂, h₁, h₂, add_zero]

end Sign

/-- The first standard basis vector of `ℝ^∞`.

See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, Definitions 2.3(i), pdf p. 37.
Catalogue: ht-def-the-families-u-u-and-u-u-associated-to-a-pair-of-g-universes. -/
def basisZero : ↥realInfty := ⟨lp.single 2 0 1, Submodule.subset_span (Set.mem_range_self 0)⟩

/-- `e₀ ≠ 0`.

See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, Definitions 2.3(i), pdf p. 37.
Catalogue: ht-def-the-families-u-u-and-u-u-associated-to-a-pair-of-g-universes. -/
theorem basisZero_ne_zero : basisZero ≠ 0 :=
  fun h => orthonormal_single.ne_zero 0 (congrArg Subtype.val h)

/-- The `ℤˣ`-universe `ℝ^∞ ⊕ (ℝ^∞)^σ`, `-1` acting by `(x, y) ↦ (x, -y)`.

See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, Definitions 2.3(i), pdf p. 37.
Catalogue: ht-def-the-families-u-u-and-u-u-associated-to-a-pair-of-g-universes. -/
def signRealUniverse : GUniverse ℤˣ (WithLp 2 (↥realInfty × ↥realInfty)) :=
  haveI := isUniverse_realInfty
  signUniverse basisZero basisZero_ne_zero

/-- The parity homomorphism `ℤ → ℤˣ`, `n ↦ (-1)ⁿ`, continuous since `ℤ` is discrete.

See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, Definitions 2.3(i), pdf p. 37.
Catalogue: ht-def-the-families-u-u-and-u-u-associated-to-a-pair-of-g-universes. -/
def parity : Multiplicative ℤ →ₜ* ℤˣ where
  toMonoidHom := zpowersHom ℤˣ (-1)
  continuous_toFun := continuous_of_discreteTopology

/-- The `ℤ`-universe `U = ℝ^∞ ⊕ ℝ^∞`, `n` acting by `(x, y) ↦ (x, (-1)ⁿ y)` (the restriction
along `parity` of the `ℤˣ`-universe `ℝ^∞ ⊕ (ℝ^∞)^σ`).
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, Definitions 2.3(i), pdf p. 37.
Catalogue: ht-def-the-families-u-u-and-u-u-associated-to-a-pair-of-g-universes. -/
def intSignUniverse : GUniverse (Multiplicative ℤ) (WithLp 2 (↥realInfty × ↥realInfty)) :=
  signRealUniverse.restrict parity

/-- In `intSignUniverse` the generator `1 ∈ ℤ` acts by `(x, y) ↦ (x, -y)`.

See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, Definitions 2.3(i), pdf p. 37.
Catalogue: ht-def-the-families-u-u-and-u-u-associated-to-a-pair-of-g-universes. -/
theorem intSignUniverse_act_ofAdd_one (x : WithLp 2 (↥realInfty × ↥realInfty)) :
    intSignUniverse.act (Multiplicative.ofAdd 1) x = WithLp.toLp 2 (x.fst, -x.snd) := by
  refine dbl_ext ?_ ?_
  · exact signAct_fst _ x
  · change (signAct (parity (Multiplicative.ofAdd 1)) x).snd = -x.snd
    rw [signAct_snd]
    have : parity (Multiplicative.ofAdd 1) = -1 := by
      change zpowersHom ℤˣ (-1) (Multiplicative.ofAdd 1) = -1
      simp
    rw [this]
    simp

/-- Even integers act trivially on `intSignUniverse`.

See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, Definitions 2.3(i), pdf p. 37.
Catalogue: ht-def-the-families-u-u-and-u-u-associated-to-a-pair-of-g-universes. -/
theorem intSignUniverse_act_even (k : ℤ) (x : WithLp 2 (↥realInfty × ↥realInfty)) :
    intSignUniverse.act (Multiplicative.ofAdd 2 ^ k) x = x := by
  have h : parity (Multiplicative.ofAdd 2 ^ k) = 1 := by
    change zpowersHom ℤˣ (-1) (Multiplicative.ofAdd 2 ^ k) = 1
    rw [map_zpow, zpowersHom_apply, toAdd_ofAdd, zpow_two, neg_one_mul, neg_neg, one_zpow]
  change signAct (parity (Multiplicative.ofAdd 2 ^ k)) x = x
  rw [h, map_one]
  rfl

/-- The `ℤ`-universe `U' = ℝ^∞ ⊕ ℝ^∞` with the trivial action.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, Definitions 2.3(i), pdf p. 37.
Catalogue: ht-def-the-families-u-u-and-u-u-associated-to-a-pair-of-g-universes. -/
def intTrivialUniverse : GUniverse (Multiplicative ℤ) (WithLp 2 (↥realInfty × ↥realInfty)) :=
  haveI := isUniverse_realInfty
  haveI : IsUniverse (WithLp 2 (↥realInfty × ↥realInfty)) := isUniverse_dbl
  { act := 1
    continuous_act := fun _ => continuous_const
    isUniverse := isUniverse_dbl
    exists_invariant_le := fun W hW => ⟨W, hW, fun _ _ hv => hv, le_rfl⟩
    exists_fixed := ⟨WithLp.toLp 2 (basisZero, 0),
      fun h => basisZero_ne_zero (congrArg WithLp.fst h), fun _ => rfl⟩
    exists_copy := fun V W _ _ _ =>
      let ⟨f, hf⟩ := exists_isometry_orthogonal V W
      ⟨f, fun _ v v' h => show f v' = f v from congrArg f (Subtype.ext h), hf⟩ }

/-- The closed subgroup `2ℤ ≤ ℤ` (closed: `ℤ` is discrete).
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, Definitions 2.3(i), pdf p. 37.
Catalogue: ht-def-the-families-u-u-and-u-u-associated-to-a-pair-of-g-universes. -/
def evenSubgroup : ClosedSubgroup (Multiplicative ℤ) :=
  ⟨Subgroup.zpowers (Multiplicative.ofAdd 2), isClosed_discrete _⟩

/-- The whole group `ℤ` as a closed subgroup.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, Definitions 2.3(i), pdf p. 37.
Catalogue: ht-def-the-families-u-u-and-u-u-associated-to-a-pair-of-g-universes. -/
def topSubgroup : ClosedSubgroup (Multiplicative ℤ) :=
  ⟨⊤, isClosed_univ⟩

/-- `2ℤ ∈ ℋ(U, U')`: the identity of `ℝ^∞ ⊕ ℝ^∞` is a `2ℤ`-isomorphism, even integers acting
trivially on both.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, Definitions 2.3(i), pdf p. 37.
Catalogue: ht-def-the-families-u-u-and-u-u-associated-to-a-pair-of-g-universes. -/
theorem evenSubgroup_mem_isoFamily :
    evenSubgroup ∈ intSignUniverse.isoFamily intTrivialUniverse := by
  refine ⟨LinearIsometryEquiv.refl ℝ _, fun g hg u => ?_⟩
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hg
  rw [intSignUniverse_act_even]
  rfl

/-- `ℤ ∉ 𝒥(U, U')`: a `ℤ`-linear isometry `f : U → U'` would satisfy `f(-v) = f(v)` at
`v = (0, e₀)`, so `f v = 0`, while `‖f v‖ = ‖v‖ = 1`.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, Definitions 2.3(i), pdf p. 37.
Catalogue: ht-def-the-families-u-u-and-u-u-associated-to-a-pair-of-g-universes. -/
theorem top_not_mem_isometryFamily :
    topSubgroup ∉ intSignUniverse.isometryFamily intTrivialUniverse := by
  rintro ⟨f, hf⟩
  let v : WithLp 2 (↥realInfty × ↥realInfty) := WithLp.toLp 2 (0, basisZero)
  have hσ : intSignUniverse.act (Multiplicative.ofAdd 1) v = -v := by
    rw [intSignUniverse_act_ofAdd_one]
    exact dbl_ext (by simp [v]) rfl
  have h := hf (Multiplicative.ofAdd 1) (Subgroup.mem_top _) v
  rw [hσ, map_neg] at h
  change -f v = f v at h
  have h₃ : (2 : ℝ) • f v = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h]
    exact neg_add_cancel _
  have h₀ : f v = 0 := (smul_eq_zero.1 h₃).resolve_left two_ne_zero
  have hv : v = 0 := by
    rw [← norm_eq_zero, ← f.norm_map, h₀, norm_zero]
  exact basisZero_ne_zero (congrArg WithLp.snd hv)

/-- The source's standing assumption fails for the group of `intSignUniverse`: `ℤ` is not
compact.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, Definitions 2.3(i), pdf p. 37.
Catalogue: ht-def-the-families-u-u-and-u-u-associated-to-a-pair-of-g-universes. -/
theorem not_compactSpace_int : ¬ CompactSpace (Multiplicative ℤ) := fun _ => by
  have : Finite (Multiplicative ℤ) := finite_of_compact_of_discrete
  exact not_finite (Multiplicative ℤ)

end CoordinateFree.LMSUniverseWidening.FamilyWidth
