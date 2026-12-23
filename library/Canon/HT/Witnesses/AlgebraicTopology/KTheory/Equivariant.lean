import Canon.AlgebraicTopology.KTheory.Equivariant
import Canon.AlgebraicTopology.KTheory.Equivariant.EInfinity
import Canon.AlgebraicTopology.KTheory.Equivariant.Sanity

noncomputable section

open Filter Topology

namespace HT.Witnesses.AlgebraicTopology.KTheory.Equivariant

section Escape

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U] {A : Type} {a₀ : A}

/-- A configuration is determined by its orthogonal projections. -/
theorem orthogonalConfiguration_eq_of_projection {E₁ E₂ : OrthogonalConfiguration U A a₀}
    (h : ∀ a, E₁.projection a = E₂.projection a) : E₁ = E₂ := by
  refine OrthogonalConfiguration.ext (funext fun a => Submodule.ext fun v => ?_)
  have := congrArg (fun P : U →L[ℂ] U => P v = v) (h a)
  simp only [OrthogonalConfiguration.projection, Submodule.starProjection_eq_self_iff] at this
  exact Iff.of_eq this

/-- A set of configurations meeting every finite-dimensional piece in a finite set is closed. -/
theorem isClosed_of_finite (T : Set (OrthogonalConfiguration U A a₀))
    (hT : ∀ W : Submodule ℂ U, FiniteDimensional ℂ W →
      {E | E ∈ T ∧ ∀ a, E.space a ≤ W}.Finite) : IsClosed T := by
  refine isClosed_iSup_iff.2 fun W => isClosed_coinduced.2 ?_
  let _ : TopologicalSpace {E : OrthogonalConfiguration U A a₀ // ∀ a, E.space a ≤ W.1} :=
    .induced (fun E a => E.1.projection a) inferInstance
  have : T2Space {E : OrthogonalConfiguration U A a₀ // ∀ a, E.space a ≤ W.1} :=
    T2Space.of_injective_continuous (f := fun E a => E.1.projection a)
      (fun E₁ E₂ h => Subtype.ext (orthogonalConfiguration_eq_of_projection fun a =>
        congrFun h a)) continuous_induced_dom
  exact (((hT W.1 W.2).preimage Subtype.val_injective.injOn).subset
    fun E hE => ⟨hE, E.2⟩).isClosed

end Escape

variable {G : Type} [Group G] [TopologicalSpace G]

/-- In `F_G(1₊)` a sequence whose subspaces eventually leave every finite-dimensional `W ≤ U`
converges to no point. -/
theorem not_tendsto_of_escape (𝒰 : UnitaryRepresentation G)
    {x : ℕ → (GammaSpace.invariantSubspaces 𝒰).obj.obj (FinBasedSet.plus 1)}
    (y : (GammaSpace.invariantSubspaces 𝒰).obj.obj (FinBasedSet.plus 1))
    (hx : ∀ W : Submodule ℂ 𝒰.carrier, FiniteDimensional ℂ W →
      ∀ᶠ k in atTop, ¬ (x k).1.space (some 0) ≤ W) :
    ¬ Tendsto x atTop (𝓝 y) := by
  intro hxy
  have hy := y.1.finiteDimensional_iSup
  let K : Set ℕ := {k | ¬ (x k).1.space (some 0) ≤ ⨆ a, y.1.space a}
  have hfin : ∀ W : Submodule ℂ 𝒰.carrier, FiniteDimensional ℂ W →
      {k | (x k).1.space (some 0) ≤ W}.Finite := fun W hW => by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hx W hW)
    exact (Set.finite_Iio N).subset fun k hk => not_le.1 fun h => hN k h hk
  have hT : IsClosed ((fun k => (x k).1) '' K) :=
    isClosed_of_finite _ fun W hW => ((hfin W hW).image fun k => (x k).1).subset
      fun E ⟨⟨k, _, hk⟩, hE⟩ => ⟨k, by rw [← hk] at hE; exact hE (some 0), hk⟩
  have hS : IsClosed (Subtype.val ⁻¹' ((fun k => (x k).1) '' K) :
      Set ((GammaSpace.invariantSubspaces 𝒰).obj.obj (FinBasedSet.plus 1))) :=
    hT.preimage continuous_subtype_val
  have hyS : y ∉ Subtype.val ⁻¹' ((fun k => (x k).1) '' K) := fun ⟨k, hk, he⟩ =>
    hk (by
      have he' : (x k).1.space (some 0) = y.1.space (some 0) :=
        congrArg (fun E : GammaSpace.SubspaceTuple 𝒰.carrier (FinBasedSet.plus 1) =>
          E.space (some 0)) he
      rw [he']
      exact le_iSup (fun a => y.1.space a) (some 0))
  have h₁ : ∀ᶠ k in atTop, x k ∈ (Subtype.val ⁻¹' ((fun k => (x k).1) '' K))ᶜ :=
    hxy (hS.isOpen_compl.mem_nhds hyS)
  obtain ⟨k, hk₁, hk₂⟩ := (h₁.and (hx _ hy)).exists
  exact hk₁ ⟨k, hk₂, rfl⟩

/-- In an `EquivariantDirectSumEInfinity`, a convergent sequence `c k → c₀` in `C(1)` cannot
carry a point `E` of `ku^{BG}(1₊)` out of every finite-dimensional `W ≤ U`: `θ(c k; E)` would
converge to `θ(c₀; E)` by continuity of `θ`. -/
theorem not_tendsto_of_incl_escape [IsTopologicalGroup G] [CompactSpace G]
    {𝒰 : {𝒰 : UnitaryRepresentation G // 𝒰.IsCompleteUniverse}} {C : Operad.{0}}
    (T : GammaSpace.EquivariantDirectSumEInfinity 𝒰 C) {c : ℕ → C.ops 1} (c₀ : C.ops 1)
    (E : (GammaSpace.equivariantKTheory 𝒰).obj.obj (FinBasedSet.plus 1))
    (hE : ∀ W : Submodule ℂ 𝒰.1.carrier, FiniteDimensional ℂ W →
      ∀ᶠ k in atTop, ¬ (E.1.space (some 0)).map (T.incl (c k) 0).toLinearMap ≤ W) :
    ¬ Tendsto c atTop (𝓝 c₀) := by
  intro hc
  have hθ := ((T.alg.continuous_act 1).tendsto (c₀, fun _ => E)).comp
    (hc.prodMk_nhds tendsto_const_nhds)
  refine not_tendsto_of_escape 𝒰.1 _ (fun W hW => (hE W hW).mono fun k hk h => hk ?_) hθ
  have h' : (T.alg.act (c k) fun _ => E).1.space (some 0) ≤ W := h
  rw [T.space_act] at h'
  exact (le_iSup (fun i : Fin 1 => ((E.1.space (some 0)).map (T.incl (c k) i).toLinearMap)) 0).trans
    h'

section Coordinates

open EquivariantKTheorySanity GammaSpace

/-- The `m`-th coordinate `ℂ^∞ → ℂ`. -/
def coord (m : ℕ) : Cinf →ₗ[ℂ] ℂ where
  toFun x := (x : lp (fun _ : ℕ => ℂ) 2) m
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Every vector of `ℂ^∞` has only finitely many nonzero coordinates. -/
theorem exists_coord_eq_zero (x : Cinf) : ∃ N, ∀ m, N ≤ m → coord m x = 0 := by
  obtain ⟨x, hx⟩ := x
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    refine ⟨i + 1, fun m hm => ?_⟩
    change (lp.single 2 i (1 : ℂ) : lp (fun _ : ℕ => ℂ) 2) m = 0
    rw [lp.single_apply, Pi.single_eq_of_ne (by omega)]
  | zero => exact ⟨0, fun _ _ => rfl⟩
  | add y z hy hz ihy ihz =>
    obtain ⟨N₁, h₁⟩ := ihy
    obtain ⟨N₂, h₂⟩ := ihz
    refine ⟨max N₁ N₂, fun m hm => ?_⟩
    have e : coord m ⟨y + z, Submodule.add_mem _ hy hz⟩ =
        coord m ⟨y, hy⟩ + coord m ⟨z, hz⟩ := map_add (coord m) ⟨y, hy⟩ ⟨z, hz⟩
    rw [e, h₁ m (le_of_max_le_left hm), h₂ m (le_of_max_le_right hm), add_zero]
  | smul a y hy ih =>
    obtain ⟨N, h⟩ := ih
    refine ⟨N, fun m hm => ?_⟩
    have e : coord m ⟨a • y, Submodule.smul_mem _ a hy⟩ = a • coord m ⟨y, hy⟩ :=
      map_smul (coord m) a ⟨y, hy⟩
    rw [e, h m hm, smul_zero]

/-- Every finite-dimensional subspace of `ℂ^∞` lies in the span of the first `N` coordinates. -/
theorem exists_coord_eq_zero_of_finiteDimensional (W : Submodule ℂ Cinf) [FiniteDimensional ℂ W] :
    ∃ N, ∀ w ∈ W, ∀ m, N ≤ m → coord m w = 0 := by
  let b := Module.finBasis ℂ W
  choose N hN using fun j => exists_coord_eq_zero (b j : Cinf)
  refine ⟨Finset.univ.sup N, fun w hw m hm => ?_⟩
  have hw' : w = ((∑ j, b.repr ⟨w, hw⟩ j • b j : W) : Cinf) :=
    (congrArg Subtype.val (b.sum_repr ⟨w, hw⟩)).symm
  rw [hw', Submodule.coe_sum, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Submodule.coe_smul, map_smul, hN j m ((Finset.le_sup (Finset.mem_univ j)).trans hm),
    smul_zero]

/-- `ℂ·e₀` is a point of `ku^{S₂}(1₊)` for the sign universe (`e₀` is fixed by the swap). -/
def lineZero : (equivariantKTheory signUniverse').obj.obj (FinBasedSet.plus 1) :=
  ⟨single1 (ℂ ∙ unitVector 0), fun a => (EquivariantKTheorySanity.isInvariant_iff _ _).2 fun g => by
    rcases a with _ | _
    · exact bot_le
    · refine Submodule.span_le.2 ?_
      rintro _ rfl
      refine Submodule.mem_comap.2 (Submodule.mem_span_singleton.2 ⟨1, ?_⟩)
      rcases perm2_cases g with rfl | rfl
      · simp only [map_one, one_smul]; rfl
      · rw [one_smul]
        change unitVector 0 = signAct swapS (unitVector 0)
        rw [signAct_swapS, sgn, ofOrthonormal_unitVector, pow_zero, one_smul]⟩

/-- For the sign universe, no `EquivariantDirectSumEInfinity` has a convergent sequence
`c k → c₀` in `C(1)` with `ι(c k) e₀` having a nonzero coordinate beyond any given index, e.g.
`ι(c k) e₀ = cos(1/k) e₀ + sin(1/k) e_{2k}` (rotations, which converge to `1` pointwise). -/
theorem not_tendsto_of_coord_escape {C : Operad.{0}}
    (T : EquivariantDirectSumEInfinity signUniverse' C) {c : ℕ → C.ops 1} (c₀ : C.ops 1)
    (hc : ∀ N, ∀ᶠ k in atTop, ∃ m, N ≤ m ∧ coord m (T.incl (c k) 0 (unitVector 0)) ≠ 0) :
    ¬ Tendsto c atTop (𝓝 c₀) := by
  refine not_tendsto_of_incl_escape T c₀ lineZero fun W hW => ?_
  obtain ⟨N, hN⟩ := exists_coord_eq_zero_of_finiteDimensional W
  refine (hc N).mono fun k ⟨m, hm, hne⟩ h => hne (hN _ (h ?_) m hm)
  exact Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self (unitVector 0))

end Coordinates

section Rotations

open EquivariantKTheorySanity GammaSpace
open scoped InnerProductSpace

/-- The angle `1/(k+1)`. -/
def angle (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

/-- The unit vector `v_k = cos(t) e₀ + sin(t) e_{2k+2}`, `t = 1/(k+1)`. -/
def tilted (k : ℕ) : Cinf :=
  (Real.cos (angle k) : ℂ) • unitVector 0 + (Real.sin (angle k) : ℂ) • unitVector (2 * k + 2)

/-- The rotation `ρ_k = refl(ℂ e₀) ∘ refl(ℂ v_k)` of `ℂ^∞` in the plane of `e₀, e_{2k+2}`. -/
def rotation (k : ℕ) : Cinf ≃ₗᵢ[ℂ] Cinf :=
  (ℂ ∙ tilted k).reflection.trans (ℂ ∙ unitVector 0).reflection

theorem inner_unitVector (i j : ℕ) :
    ⟪unitVector i, unitVector j⟫_ℂ = if i = j then 1 else 0 :=
  orthonormal_iff_ite.1 orthonormal_unitVector i j

theorem coord_eq_inner (m : ℕ) (x : Cinf) : coord m x = ⟪unitVector m, x⟫_ℂ := by
  rw [Submodule.coe_inner]
  change (x : lp (fun _ : ℕ => ℂ) 2) m = ⟪lp.single 2 m (1 : ℂ), (x : lp (fun _ : ℕ => ℂ) 2)⟫_ℂ
  rw [lp.inner_single_left]
  simp

theorem sgn_unitVector_even (k : ℕ) : sgn (unitVector (2 * k)) = unitVector (2 * k) := by
  rw [sgn, ofOrthonormal_unitVector, pow_mul, neg_one_sq, one_pow, one_smul]

theorem sgn_tilted (k : ℕ) : sgn (tilted k) = tilted k := by
  have h0 := sgn_unitVector_even 0
  have h1 := sgn_unitVector_even (k + 1)
  rw [mul_zero] at h0
  rw [show 2 * (k + 1) = 2 * k + 2 by ring] at h1
  rw [tilted, map_add, map_smul, map_smul, h0, h1]

/-- A reflection in a `sgn`-fixed line commutes with `sgn`. -/
theorem reflection_sgn {v : Cinf} (hv : sgn v = v) (x : Cinf) :
    (ℂ ∙ v).reflection (sgn x) = sgn ((ℂ ∙ v).reflection x) := by
  rw [Submodule.reflection_apply, Submodule.reflection_apply, Submodule.starProjection_singleton,
    Submodule.starProjection_singleton, map_sub, map_nsmul, map_smul, hv]
  congr 4
  rw [← sgn.inner_map_map v x, hv]

theorem rotation_sgn (k : ℕ) (x : Cinf) : rotation k (sgn x) = sgn (rotation k x) := by
  have h0 := sgn_unitVector_even 0
  rw [mul_zero] at h0
  change (ℂ ∙ unitVector 0).reflection ((ℂ ∙ tilted k).reflection (sgn x)) =
    sgn ((ℂ ∙ unitVector 0).reflection ((ℂ ∙ tilted k).reflection x))
  rw [reflection_sgn (sgn_tilted k), reflection_sgn h0]

/-- `ρ_k` is `S₂`-equivariant for the sign universe. -/
theorem rotation_signAct (k : ℕ) (g : Perm2) (x : Cinf) :
    rotation k (signAct g x) = signAct g (rotation k x) := by
  rcases perm2_cases g with rfl | rfl
  · simp only [map_one, LinearIsometryEquiv.coe_one, id_eq]
  · rw [signAct_swapS, signAct_swapS, rotation_sgn]

theorem angle_pos (k : ℕ) : 0 < angle k := by
  unfold angle; positivity

theorem angle_le_one (k : ℕ) : angle k ≤ 1 := by
  unfold angle
  rw [div_le_one (by positivity)]
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  linarith

theorem tendsto_angle : Tendsto angle atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- `v_k → e₀` in norm. -/
theorem tendsto_tilted : Tendsto tilted atTop (𝓝 (unitVector 0)) := by
  have hc : Tendsto (fun k => ((Real.cos (angle k) : ℂ) - 1)) atTop (𝓝 0) := by
    have := ((Complex.continuous_ofReal.comp Real.continuous_cos).tendsto 0).comp tendsto_angle
    simpa only [Function.comp_def, Real.cos_zero, Complex.ofReal_one, sub_self] using
      this.sub_const 1
  have hs : Tendsto (fun k => (Real.sin (angle k) : ℂ)) atTop (𝓝 0) := by
    have := ((Complex.continuous_ofReal.comp Real.continuous_sin).tendsto 0).comp tendsto_angle
    simpa only [Function.comp_def, Real.sin_zero, Complex.ofReal_zero] using this
  have hn : ∀ i, ‖unitVector i‖ = 1 := fun i => orthonormal_unitVector.1 i
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
    (g := fun k => ‖(Real.cos (angle k) : ℂ) - 1‖ + ‖(Real.sin (angle k) : ℂ)‖)
    (fun k => ?_) (by simpa only [norm_zero, add_zero] using (hc.norm.add hs.norm)))
  calc ‖tilted k - unitVector 0‖
      = ‖((Real.cos (angle k) : ℂ) - 1) • unitVector 0 +
          (Real.sin (angle k) : ℂ) • unitVector (2 * k + 2)‖ := by
        rw [tilted, sub_smul, one_smul]; congr 1; abel
    _ ≤ ‖(Real.cos (angle k) : ℂ) - 1‖ + ‖(Real.sin (angle k) : ℂ)‖ := by
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_smul, norm_smul, hn, hn, mul_one, mul_one]

theorem norm_unitVector (i : ℕ) : ‖unitVector i‖ = 1 := orthonormal_unitVector.1 i

theorem inner_smul_left_cinf (a : ℂ) (x y : Cinf) :
    ⟪a • x, y⟫_ℂ = (starRingEnd ℂ) a * ⟪x, y⟫_ℂ := by
  rw [Submodule.coe_inner, Submodule.coe_smul, inner_smul_left, ← Submodule.coe_inner]

theorem inner_smul_right_cinf (a : ℂ) (x y : Cinf) : ⟪x, a • y⟫_ℂ = a * ⟪x, y⟫_ℂ := by
  rw [Submodule.coe_inner, Submodule.coe_smul, inner_smul_right, ← Submodule.coe_inner]

theorem norm_tilted (k : ℕ) : ‖tilted k‖ = 1 := by
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    ((Real.cos (angle k) : ℂ) • unitVector 0) ((Real.sin (angle k) : ℂ) • unitVector (2 * k + 2))
    (show ⟪(Real.cos (angle k) : ℂ) • unitVector 0,
      (Real.sin (angle k) : ℂ) • unitVector (2 * k + 2)⟫_ℂ = 0 by
      rw [inner_smul_left_cinf, inner_smul_right_cinf, inner_unitVector, if_neg (by omega),
        mul_zero, mul_zero])
  rw [norm_smul, norm_smul, norm_unitVector, norm_unitVector, mul_one, mul_one, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul_abs_self,
    abs_mul_abs_self] at h
  rw [tilted]
  nlinarith [norm_nonneg ((Real.cos (angle k) : ℂ) • unitVector 0 +
    (Real.sin (angle k) : ℂ) • unitVector (2 * k + 2)), Real.cos_sq_add_sin_sq (angle k)]

/-- The reflection in a line, as a function of the spanning vector. -/
theorem reflection_singleton_apply (v x : Cinf) : (ℂ ∙ v).reflection x =
    (⟪v, x⟫_ℂ / ((‖v‖ ^ 2 : ℝ) : ℂ)) • v + (⟪v, x⟫_ℂ / ((‖v‖ ^ 2 : ℝ) : ℂ)) • v - x := by
  rw [Submodule.reflection_apply, Submodule.starProjection_singleton, two_nsmul]
  rfl

/-- `ρ_k → 1` pointwise (in norm): `ρ_k x = refl(ℂe₀)(refl(ℂ v_k) x) → refl(ℂe₀)² x = x`. -/
theorem tendsto_rotation (x : Cinf) : Tendsto (fun k => rotation k x) atTop (𝓝 x) := by
  let F : Cinf → Cinf := fun v =>
    (⟪v, x⟫_ℂ / ((‖v‖ ^ 2 : ℝ) : ℂ)) • v + (⟪v, x⟫_ℂ / ((‖v‖ ^ 2 : ℝ) : ℂ)) • v - x
  have hq : ContinuousAt (fun v : Cinf => ⟪v, x⟫_ℂ / ((‖v‖ ^ 2 : ℝ) : ℂ)) (unitVector 0) := by
    refine ContinuousAt.div
      (continuous_inner.comp (continuous_id.prodMk continuous_const)).continuousAt
      (Complex.continuous_ofReal.comp (continuous_norm.pow 2)).continuousAt ?_
    rw [norm_unitVector]
    norm_num
  have hF : ContinuousAt F (unitVector 0) :=
    ((hq.smul continuousAt_id).add (hq.smul continuousAt_id)).sub continuousAt_const
  have h := ((ℂ ∙ unitVector 0).reflection.continuous.tendsto _).comp
    ((hF.tendsto).comp tendsto_tilted)
  have e : (ℂ ∙ unitVector 0).reflection (F (unitVector 0)) = x := by
    rw [show F (unitVector 0) = (ℂ ∙ unitVector 0).reflection x from
      (reflection_singleton_apply _ x).symm, Submodule.reflection_reflection]
  rw [e] at h
  refine h.congr fun k => ?_
  change (ℂ ∙ unitVector 0).reflection (F (tilted k)) =
    (ℂ ∙ unitVector 0).reflection ((ℂ ∙ tilted k).reflection x)
  rw [reflection_singleton_apply (tilted k) x]

/-- `⟪e_{2k+2}, ρ_k e₀⟫ = -2 cos(t) sin(t) ≠ 0`: `ρ_k` moves `e₀` off `ℂ e₀`. -/
theorem inner_rotation_ne_zero (k : ℕ) :
    ⟪unitVector (2 * k + 2), rotation k (unitVector 0)⟫_ℂ ≠ 0 := by
  have hc : 0 < Real.cos (angle k) := Real.cos_pos_of_le_one
    (by rw [abs_of_pos (angle_pos k)]; exact angle_le_one k)
  have hs : 0 < Real.sin (angle k) := Real.sin_pos_of_pos_of_le_one (angle_pos k)
    (angle_le_one k)
  change ⟪unitVector (2 * k + 2),
    (ℂ ∙ unitVector 0).reflection ((ℂ ∙ tilted k).reflection (unitVector 0))⟫_ℂ ≠ 0
  rw [reflection_singleton_apply, reflection_singleton_apply, norm_tilted, norm_unitVector]
  have hm0 : ⟪unitVector (2 * k + 2), unitVector 0⟫_ℂ = 0 := by
    rw [inner_unitVector, if_neg (by omega)]
  have hv0 : ⟪tilted k, unitVector 0⟫_ℂ = (Real.cos (angle k) : ℂ) := by
    rw [tilted, inner_add_left, inner_smul_left_cinf, inner_smul_left_cinf, inner_unitVector,
      inner_unitVector, if_pos rfl, if_neg (by omega), Complex.conj_ofReal, mul_one, mul_zero,
      add_zero]
  have hmv : ⟪unitVector (2 * k + 2), tilted k⟫_ℂ = (Real.sin (angle k) : ℂ) := by
    rw [tilted, inner_add_right, inner_smul_right_cinf, inner_smul_right_cinf, inner_unitVector,
      inner_unitVector, if_pos rfl, if_neg (by omega), mul_one, mul_zero, zero_add]
  rw [inner_sub_right, inner_add_right, inner_smul_right_cinf, hm0, mul_zero, add_zero, zero_sub,
    inner_sub_right, inner_add_right, inner_smul_right_cinf, hmv, hm0, sub_zero, hv0, one_pow,
    Complex.ofReal_one, div_one, ← two_mul, neg_ne_zero]
  exact mul_ne_zero two_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.2 hc.ne')
    (Complex.ofReal_ne_zero.2 hs.ne'))
/-- So `C(1)` cannot
carry the pointwise topology on equivariant isometries. -/
theorem not_tendsto_of_incl_eq_rotation {C : Operad.{0}}
    (T : EquivariantDirectSumEInfinity signUniverse' C) {c : ℕ → C.ops 1} (c₀ : C.ops 1)
    (hc : ∀ k, ∀ x, T.incl (c k) 0 x = rotation k x) :
    ¬ Tendsto c atTop (𝓝 c₀) :=
  not_tendsto_of_coord_escape T c₀ fun N => (eventually_ge_atTop N).mono fun k hk =>
    ⟨2 * k + 2, by omega, by rw [hc, coord_eq_inner]; exact inner_rotation_ne_zero k⟩

end Rotations

end HT.Witnesses.AlgebraicTopology.KTheory.Equivariant
