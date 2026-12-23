/-
The image of a matrix group under an embedding of matrix algebras.
-/
import Canon.Gauge.ChernSimonsValues
import Canon.Gauge.SimpleGroup.Sanity
import Canon.Gauge.DynkinIndex.Sanity
import Canon.Gauge.ChernSimons.Sanity

/-!
# A group of matrices in another representation

Let `D` be an injective homomorphism of complex algebras from the `n × n` matrices to the
`m × m` matrices, for instance `X ↦ diag (X, X)`.  The image `G.map D` of a group `G` of
`n × n` matrices is the same Lie group given by other matrices.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace Gauge

variable {n m : ℕ} (D : Matrix (Fin n) (Fin n) ℂ →ₐ[ℂ] Matrix (Fin m) (Fin m) ℂ)

/-- A homomorphism of matrix algebras as a continuous real linear map. -/
def algHomCLM : Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin m) (Fin m) ℂ :=
  LinearMap.toContinuousLinearMap (D.toLinearMap.restrictScalars ℝ)

theorem algHomCLM_apply (X : Matrix (Fin n) (Fin n) ℂ) : algHomCLM D X = D X := rfl

theorem continuous_algHom : Continuous D := (algHomCLM D).continuous

theorem algHom_real_smul (t : ℝ) (X : Matrix (Fin n) (Fin n) ℂ) : D (t • X) = t • D X :=
  (algHomCLM D).map_smul t X

/-- A homomorphism of matrix algebras commutes with the exponential. -/
theorem exp_smul_algHom (t : ℝ) (X : Matrix (Fin n) (Fin n) ℂ) :
    NormedSpace.exp (t • D X) = D (NormedSpace.exp (t • X)) := by
  rw [← algHom_real_smul]
  exact (NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) D (continuous_algHom D) (t • X)
    ((NormedSpace.expSeries_radius_eq_top ℂ (Matrix (Fin n) (Fin n) ℂ)).symm ▸
      edist_lt_top _ _)).symm

variable {D}

/-- The Lie algebra of the image of a group under an embedding of matrix algebras is the image
of its Lie algebra. -/
theorem lieAlgebra_map_algHom (hD : Function.Injective D)
    (G : Submonoid (Matrix (Fin n) (Fin n) ℂ)) :
    lieAlgebra (G.map D) = D '' lieAlgebra G := by
  ext Y
  constructor
  · intro hY
    obtain ⟨P, hP⟩ := LinearMap.exists_leftInverse_of_injective D.toLinearMap
      (LinearMap.ker_eq_bot.2 hD)
    have hPD : ∀ X, P (D X) = X := fun X => LinearMap.congr_fun hP X
    -- the linear map measuring the failure of lying in the range of `D`
    let L : Matrix (Fin m) (Fin m) ℂ →ₗ[ℝ] Matrix (Fin m) (Fin m) ℂ :=
      (LinearMap.id - D.toLinearMap.comp P).restrictScalars ℝ
    have hL : ∀ Z, L Z = Z - D (P Z) := fun Z => rfl
    have hL0 : ∀ t : ℝ, L (NormedSpace.exp (t • Y)) = 0 := by
      intro t
      obtain ⟨g, -, hg⟩ := hY t
      rw [hL, ← hg, hPD, sub_self]
    have hd : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • Y)) Y 0 := by
      have := hasDerivAt_exp_smul_const (𝕂 := ℝ) Y (0 : ℝ)
      simpa using this
    have hd2 : HasDerivAt (fun t : ℝ => L (NormedSpace.exp (t • Y))) (L Y) 0 :=
      (LinearMap.toContinuousLinearMap L).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
    have hd3 : HasDerivAt (fun t : ℝ => L (NormedSpace.exp (t • Y))) 0 0 := by
      have : (fun t : ℝ => L (NormedSpace.exp (t • Y))) = fun _ => 0 := funext hL0
      rw [this]
      exact hasDerivAt_const _ _
    have hLY : L Y = 0 := hd2.unique hd3
    have hY' : Y = D (P Y) := sub_eq_zero.1 (by rw [← hL]; exact hLY)
    refine ⟨P Y, fun t => ?_, hY'.symm⟩
    obtain ⟨g, hg, hgY⟩ := hY t
    rw [hY', exp_smul_algHom] at hgY
    rw [← hD hgY]
    exact hg
  · rintro ⟨X, hX, rfl⟩ t
    rw [exp_smul_algHom]
    exact Submonoid.mem_map_of_mem _ (hX t)

/-- The image of a compact, simple, simply connected group under an embedding of matrix
algebras is a compact, simple, simply connected group. -/
theorem IsCompactSimplyConnectedSimple.map_algHom (hD : Function.Injective D)
    {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)} (hG : IsCompactSimplyConnectedSimple G) :
    IsCompactSimplyConnectedSimple (G.map D) where
  isUnit := by
    rintro _ ⟨g, hg, rfl⟩
    exact (hG.isUnit g hg).map D
  isCompact := by
    rw [Submonoid.coe_map]
    exact hG.isCompact.image (continuous_algHom D)
  simplyConnectedSpace := by
    have := hG.simplyConnectedSpace
    have : CompactSpace G := isCompact_iff_compactSpace.mp hG.isCompact
    let f : G → G.map D := fun g => ⟨D g, Submonoid.mem_map_of_mem _ g.2⟩
    have hf : Continuous f :=
      ((continuous_algHom D).comp continuous_subtype_val).subtype_mk _
    have hbij : Function.Bijective f :=
      ⟨fun a b h => Subtype.ext (hD (congrArg Subtype.val h)),
        fun ⟨_, g, hg, rfl⟩ => ⟨⟨g, hg⟩, rfl⟩⟩
    exact (hf.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective f hbij)).symm.toHomotopyEquiv.simplyConnectedSpace
  exists_mul_ne_mul := by
    obtain ⟨X, hX, Y, hY, hne⟩ := hG.exists_mul_ne_mul
    rw [lieAlgebra_map_algHom hD]
    exact ⟨D X, ⟨X, hX, rfl⟩, D Y, ⟨Y, hY, rfl⟩,
      fun h => hne (hD (by rw [map_mul, map_mul, h]))⟩
  eq_bot_or_eq_of_ideal := by
    intro J hJ hideal
    rw [lieAlgebra_map_algHom hD] at hJ hideal ⊢
    let K : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ) := J.comap (algHomCLM D).toLinearMap
    have hK : (K : Set (Matrix (Fin n) (Fin n) ℂ)) ⊆ lieAlgebra G := by
      intro X hX
      obtain ⟨X', hX', h⟩ := hJ (show D X ∈ J from hX)
      rw [← hD h]
      exact hX'
    have hKideal : ∀ X ∈ lieAlgebra G, ∀ Y ∈ K, X * Y - Y * X ∈ K := by
      intro X hX Y hY
      show D (X * Y - Y * X) ∈ J
      rw [map_sub, map_mul, map_mul]
      exact hideal (D X) ⟨X, hX, rfl⟩ (D Y) hY
    rcases hG.eq_bot_or_eq_of_ideal K hK hKideal with h | h
    · left
      rw [Submodule.eq_bot_iff]
      intro Z hZ
      obtain ⟨X, -, rfl⟩ := hJ hZ
      have hXK : X ∈ K := hZ
      rw [h, Submodule.mem_bot] at hXK
      rw [hXK, map_zero]
    · right
      refine Set.Subset.antisymm hJ ?_
      rintro _ ⟨X, hX, rfl⟩
      have hXK : X ∈ (K : Set (Matrix (Fin n) (Fin n) ℂ)) := h ▸ hX
      exact hXK

/-- An embedding of matrix algebras preserves and reflects `sl₂`-triples. -/
theorem isSl2Triple_algHom_iff (hD : Function.Injective D)
    {h e f : Matrix (Fin n) (Fin n) ℂ} :
    IsSl2Triple (D h) (D e) (D f) ↔ IsSl2Triple h e f := by
  constructor
  · intro t
    refine ⟨fun h0 => t.h_ne_zero (by rw [h0, map_zero]), hD ?_, hD ?_, hD ?_⟩
    · rw [Ring.lie_def, map_sub, map_mul, map_mul, ← Ring.lie_def]
      exact t.lie_e_f
    · rw [Ring.lie_def, map_sub, map_mul, map_mul, ← Ring.lie_def, map_nsmul]
      exact t.lie_h_e_nsmul
    · rw [Ring.lie_def, map_sub, map_mul, map_mul, ← Ring.lie_def, map_neg, map_nsmul]
      exact t.lie_h_f_nsmul
  · intro t
    refine ⟨fun h0 => t.h_ne_zero (hD (by rw [h0, map_zero])), ?_, ?_, ?_⟩
    · rw [Ring.lie_def, ← map_mul, ← map_mul, ← map_sub, ← Ring.lie_def, t.lie_e_f]
    · rw [Ring.lie_def, ← map_mul, ← map_mul, ← map_sub, ← Ring.lie_def, t.lie_h_e_nsmul,
        map_nsmul]
    · rw [Ring.lie_def, ← map_mul, ← map_mul, ← map_sub, ← Ring.lie_def, t.lie_h_f_nsmul,
        map_neg, map_nsmul]

/-- **The Dynkin index of another representation.**  If the embedding `D` of matrix algebras
multiplies traces by `κ > 0`, the Dynkin index of the image of a group is `κ` times the Dynkin
index of the group. -/
theorem dynkinIndex_map_algHom (hD : Function.Injective D) {κ : ℝ} (hκ0 : 0 < κ)
    (hκ : ∀ X, (D X).trace = κ * X.trace) (G : Submonoid (Matrix (Fin n) (Fin n) ℂ)) :
    dynkinIndex (G.map D) = κ * dynkinIndex G := by
  have hspan : Submodule.span ℂ (lieAlgebra (G.map D)) =
      (Submodule.span ℂ (lieAlgebra G)).map D.toLinearMap := by
    rw [lieAlgebra_map_algHom hD, Submodule.map_span]
    rfl
  have hκc : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hκ0.ne'
  unfold dynkinIndex
  rw [← smul_eq_mul, ← Real.sInf_smul_of_nonneg hκ0.le, hspan]
  congr 1
  ext r
  rw [Set.mem_smul_set]
  constructor
  · rintro ⟨h, hh, e, he, f, hf, ht, htr⟩
    obtain ⟨h₀, hh₀, rfl⟩ := Submodule.mem_map.1 hh
    obtain ⟨e₀, he₀, rfl⟩ := Submodule.mem_map.1 he
    obtain ⟨f₀, hf₀, rfl⟩ := Submodule.mem_map.1 hf
    refine ⟨r / κ, ⟨h₀, hh₀, e₀, he₀, f₀, hf₀, (isSl2Triple_algHom_iff hD).1 ht, ?_⟩, ?_⟩
    · have h1 : (D (h₀ * h₀)).trace = ((2 * r : ℝ) : ℂ) := by
        rw [map_mul]
        exact htr
      rw [hκ] at h1
      have h2 : (h₀ * h₀).trace = ((2 * r : ℝ) : ℂ) / κ := by
        rw [eq_div_iff hκc, mul_comm]
        exact h1
      rw [h2]
      push_cast
      ring
    · rw [smul_eq_mul]
      field_simp
  · rintro ⟨r₀, ⟨h₀, hh₀, e₀, he₀, f₀, hf₀, ht, htr⟩, rfl⟩
    refine ⟨D h₀, Submodule.mem_map_of_mem hh₀, D e₀, Submodule.mem_map_of_mem he₀, D f₀,
      Submodule.mem_map_of_mem hf₀, (isSl2Triple_algHom_iff hD).2 ht, ?_⟩
    show (D h₀ * D h₀).trace = _
    rw [← map_mul, hκ, htr, smul_eq_mul]
    push_cast
    ring

section Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}

/-- The image of a connection under an embedding `D` of matrix algebras: the connection of the
image group whose form is `D ∘ A`. -/
def Connection.mapAlgHom (hD : Function.Injective D) (A : Connection I M G) :
    Connection I M (G.map D) where
  toFun x := (algHomCLM D).compContinuousAlternatingMap (A.toFun x)
  smooth' := Manifold.DifferentialFormSanity.isSmoothForm_compContinuousAlternatingMap
    (algHomCLM D) A.smooth'
  mem_lieAlgebra' x v := by
    rw [lieAlgebra_map_algHom hD]
    exact ⟨A.toFun x v, A.mem_lieAlgebra' x v, rfl⟩

omit [IsManifold I ∞ M] in
/-- An embedding of matrix algebras commutes with the wedge product of forms. -/
theorem wedgeOne_mul_algHom {k : ℕ}
    (α : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ)
    (β : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] Matrix (Fin n) (Fin n) ℂ) :
    Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ (Matrix (Fin m) (Fin m) ℂ))
        (fun y => (algHomCLM D).compContinuousAlternatingMap (α y))
        (fun y => (algHomCLM D).compContinuousAlternatingMap (β y)) =
      fun y => (algHomCLM D).compContinuousAlternatingMap
        (Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ)) α β y) := by
  funext y
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [Manifold.wedgeOne_apply]
  show _ = algHomCLM D
    (Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ)) α β y v)
  rw [Manifold.wedgeOne_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul]
  simp only [ContinuousLinearMap.mul_apply']
  rw [algHomCLM_apply, map_mul]
  rfl

/-- The curvature of the image of a connection is the image of its curvature. -/
theorem Connection.curvature_mapAlgHom (hD : Function.Injective D) (A : Connection I M G)
    (x : M) :
    (A.mapAlgHom hD).curvature x =
      (algHomCLM D).compContinuousAlternatingMap (A.curvature x) := by
  have hd := Manifold.extDeriv_comp_continuousLinearMap (algHomCLM D) A.smooth' x
  have hw := congrFun (wedgeOne_mul_algHom (D := D) A.toFun A.toFun) x
  refine ContinuousAlternatingMap.ext fun v => ?_
  show Manifold.extDeriv I (fun y => (algHomCLM D).compContinuousAlternatingMap (A.toFun y)) x v +
      Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ (Matrix (Fin m) (Fin m) ℂ))
        (fun y => (algHomCLM D).compContinuousAlternatingMap (A.toFun y))
        (fun y => (algHomCLM D).compContinuousAlternatingMap (A.toFun y)) x v =
    algHomCLM D (Manifold.extDeriv I A.toFun x v +
      Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ))
        A.toFun A.toFun x v)
  rw [hd, hw, map_add]
  rfl

/-- A connection is flat exactly when its image under an embedding of matrix algebras is. -/
theorem Connection.isFlat_mapAlgHom_iff (hD : Function.Injective D) (A : Connection I M G) :
    (A.mapAlgHom hD).IsFlat ↔ A.IsFlat := by
  constructor
  · intro h x
    have h1 := h x
    rw [Connection.curvature_mapAlgHom] at h1
    refine ContinuousAlternatingMap.ext fun v => hD ?_
    have h2 : D (A.curvature x v) = 0 := congrArg (fun c => c v) h1
    rw [h2]
    exact (map_zero D).symm
  · intro h x
    rw [Connection.curvature_mapAlgHom, h x]
    refine ContinuousAlternatingMap.ext fun v => ?_
    exact map_zero (algHomCLM D)

/-- Every connection of the image group is the image of a connection of the group. -/
theorem Connection.exists_mapAlgHom_eq (hD : Function.Injective D)
    (B : Connection I M (G.map D)) : ∃ A : Connection I M G, A.mapAlgHom hD = B := by
  obtain ⟨P, hP⟩ := LinearMap.exists_leftInverse_of_injective
    (D.toLinearMap.restrictScalars ℝ) (LinearMap.ker_eq_bot.2 hD)
  have hPD : ∀ X, P (D X) = X := fun X => LinearMap.congr_fun hP X
  have hB : ∀ (x : M) (v : Fin 1 → TangentSpace I x),
      ∃ X ∈ lieAlgebra G, D X = B.toFun x v := fun x v => by
    have h := B.mem_lieAlgebra' x v
    rw [lieAlgebra_map_algHom hD] at h
    exact h
  refine ⟨⟨fun x => (LinearMap.toContinuousLinearMap P).compContinuousAlternatingMap (B.toFun x),
    Manifold.DifferentialFormSanity.isSmoothForm_compContinuousAlternatingMap _ B.smooth',
    fun x v => ?_⟩, ?_⟩
  · obtain ⟨X, hX, hXe⟩ := hB x v
    show P (B.toFun x v) ∈ lieAlgebra G
    rw [← hXe, hPD]
    exact hX
  · refine Connection.eq_of_toFun_eq (funext fun x => ContinuousAlternatingMap.ext fun v => ?_)
    obtain ⟨X, -, hXe⟩ := hB x v
    show D (P (B.toFun x v)) = B.toFun x v
    rw [← hXe, hPD]

/-- The Chern–Simons form of the image of a connection under an embedding of matrix algebras
that multiplies traces by `κ` is `κ` times its Chern–Simons form. -/
theorem chernSimons_form_mapAlgHom (hD : Function.Injective D) {κ : ℝ}
    (hκ : ∀ X, (D X).trace = κ * X.trace) (A : Connection I M G) (x : M) :
    chernSimons.form (A.mapAlgHom hD) x = κ • chernSimons.form A x := by
  have hd : Manifold.extDeriv I (fun y => (algHomCLM D).compContinuousAlternatingMap (A.toFun y)) =
      fun y => (algHomCLM D).compContinuousAlternatingMap (Manifold.extDeriv I A.toFun y) :=
    funext fun y => Manifold.extDeriv_comp_continuousLinearMap (algHomCLM D) A.smooth' y
  have hA : (A.mapAlgHom hD).toFun =
      fun y => (algHomCLM D).compContinuousAlternatingMap (A.toFun y) := rfl
  unfold chernSimons.form
  rw [hA, hd, wedgeOne_mul_algHom, wedgeOne_mul_algHom, wedgeOne_mul_algHom]
  refine ContinuousAlternatingMap.ext fun v => ?_
  show Matrix.trace (D _ + (2 / 3 : ℝ) • D _) =
    κ • Matrix.trace (_ + (2 / 3 : ℝ) • _ : Matrix (Fin n) (Fin n) ℂ)
  rw [← algHom_real_smul, ← map_add, hκ, Complex.real_smul]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [T2Space M]
  [SigmaCompactSpace M]

/-- **The Chern–Simons functional in another representation.**  The Chern–Simons functional of
the image of a connection under an embedding of matrix algebras that multiplies traces by `κ`
is `κ` times its Chern–Simons functional. -/
theorem chernSimons_mapAlgHom (hD : Function.Injective D) {κ : ℝ}
    (hκ : ∀ X, (D X).trace = κ * X.trace) (o : Manifold.Orientation I M)
    (A : Connection I M G) :
    chernSimons o (A.mapAlgHom hD) = κ * chernSimons o A := by
  unfold chernSimons
  rw [show chernSimons.form (A.mapAlgHom hD) = fun x => κ • chernSimons.form A x from
    funext (chernSimons_form_mapAlgHom hD hκ A), Manifold.integral_smul, Complex.real_smul]
  ring

end Connection

section Values

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}

/-- The functional in the basic form of a connection and of its image under an embedding of
matrix algebras that multiplies traces by `κ > 0` are equal, when the Dynkin index of the group
is not zero. -/
theorem flatChernSimonsValues_basic_mapAlgHom (hD : Function.Injective D) {κ : ℝ}
    (hκ0 : 0 < κ) (hκ : ∀ X, (D X).trace = κ * X.trace) (o : Manifold.Orientation I M)
    (A : Connection I M G) (hj : dynkinIndex G ≠ 0) :
    flatChernSimonsValues.basic o (A.mapAlgHom hD) = flatChernSimonsValues.basic o A := by
  have hκc : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hκ0.ne'
  have hjc : (dynkinIndex G : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hj
  unfold flatChernSimonsValues.basic
  rw [dynkinIndex_map_algHom hD hκ0 hκ, chernSimons_mapAlgHom hD hκ, if_neg hj,
    if_neg (mul_ne_zero hκ0.ne' hj)]
  push_cast
  field_simp

/-- The classes of the functional in the basic form on the flat connections of a group and of
its image under an embedding of matrix algebras are the same. -/
theorem flatChernSimonsValues_ofGroup_map_algHom (hD : Function.Injective D) {κ : ℝ}
    (hκ0 : 0 < κ) (hκ : ∀ X, (D X).trace = κ * X.trace) (o : Manifold.Orientation I M)
    (G : Submonoid (Matrix (Fin n) (Fin n) ℂ)) (hj : dynkinIndex G ≠ 0) :
    flatChernSimonsValues.ofGroup o (G.map D) = flatChernSimonsValues.ofGroup o G := by
  ext c
  constructor
  · rintro ⟨B, x, hB, hx, rfl⟩
    obtain ⟨A, rfl⟩ := Connection.exists_mapAlgHom_eq hD B
    exact ⟨A, x, (Connection.isFlat_mapAlgHom_iff hD A).1 hB, by
      rw [← flatChernSimonsValues_basic_mapAlgHom hD hκ0 hκ o A hj, hx], rfl⟩
  · rintro ⟨A, x, hA, hx, rfl⟩
    exact ⟨A.mapAlgHom hD, x, (Connection.isFlat_mapAlgHom_iff hD A).2 hA, by
      rw [flatChernSimonsValues_basic_mapAlgHom hD hκ0 hκ o A hj, hx], rfl⟩

end Values

/-! ### The block diagonal embedding `X ↦ diag (X, X)` -/

/-- The embedding `X ↦ diag (X, X)` of the `2 × 2` matrices in the `4 × 4` matrices. -/
def doubleAlgHom : Matrix (Fin 2) (Fin 2) ℂ →ₐ[ℂ] Matrix (Fin 4) (Fin 4) ℂ :=
  (Matrix.reindexAlgEquiv ℂ ℂ (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4)).toAlgHom.comp
    (AlgHom.ofLinearMap
      { toFun := fun X => Matrix.fromBlocks X 0 0 X
        map_add' := fun X Y => by rw [Matrix.fromBlocks_add]; simp
        map_smul' := fun c X => by simp [Matrix.fromBlocks_smul] }
      Matrix.fromBlocks_one
      (fun X Y => by simp [Matrix.fromBlocks_multiply]))

theorem doubleAlgHom_apply (X : Matrix (Fin 2) (Fin 2) ℂ) :
    doubleAlgHom X =
      Matrix.reindex (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4) finSumFinEquiv
        (Matrix.fromBlocks X 0 0 X) := rfl

theorem doubleAlgHom_injective : Function.Injective doubleAlgHom := by
  intro X Y h
  rw [doubleAlgHom_apply, doubleAlgHom_apply] at h
  exact (Matrix.fromBlocks_inj.1 ((Matrix.reindex _ _).injective h)).1

theorem trace_doubleAlgHom (X : Matrix (Fin 2) (Fin 2) ℂ) :
    (doubleAlgHom X).trace = (2 : ℝ) * X.trace := by
  have h : ((Matrix.fromBlocks X 0 0 X).submatrix (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4).symm
      (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4).symm).trace =
        (Matrix.fromBlocks X 0 0 X).trace :=
    Equiv.sum_comp (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4).symm
      fun i => Matrix.fromBlocks X 0 0 X i i
  have h2 : (Matrix.fromBlocks X 0 0 X).trace = X.trace + X.trace := by
    simp [Matrix.trace, Fintype.sum_sum_type]
  rw [doubleAlgHom_apply, Matrix.reindex_apply, h, h2]
  push_cast
  ring

/-! ### Conjugation by an invertible matrix -/

/-- The conjugation `X ↦ S X T` of the `n × n` matrices by an invertible matrix `S` with inverse
`T`. -/
def conjAlgHom {S T : Matrix (Fin n) (Fin n) ℂ} (hST : S * T = 1) (hTS : T * S = 1) :
    Matrix (Fin n) (Fin n) ℂ →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
  AlgHom.ofLinearMap
    { toFun := fun X => S * X * T
      map_add' := fun X Y => by rw [mul_add, add_mul]
      map_smul' := fun c X => by simp }
    (by
      show S * 1 * T = 1
      rw [mul_one, hST])
    (fun X Y => by
      show S * (X * Y) * T = S * X * T * (S * Y * T)
      rw [show S * X * T * (S * Y * T) = S * X * (T * S) * Y * T by simp only [mul_assoc], hTS,
        mul_one]
      simp only [mul_assoc])

theorem conjAlgHom_apply {S T : Matrix (Fin n) (Fin n) ℂ} (hST : S * T = 1) (hTS : T * S = 1)
    (X : Matrix (Fin n) (Fin n) ℂ) : conjAlgHom hST hTS X = S * X * T := rfl

theorem conjAlgHom_injective {S T : Matrix (Fin n) (Fin n) ℂ} (hST : S * T = 1)
    (hTS : T * S = 1) : Function.Injective (conjAlgHom hST hTS) := by
  intro X Y h
  rw [conjAlgHom_apply, conjAlgHom_apply] at h
  have h2 : T * (S * X * T) * S = T * (S * Y * T) * S := congrArg (fun Z => T * Z * S) h
  rwa [show T * (S * X * T) * S = (T * S) * X * (T * S) by simp only [mul_assoc],
    show T * (S * Y * T) * S = (T * S) * Y * (T * S) by simp only [mul_assoc], hTS, one_mul,
    mul_one, one_mul, mul_one] at h2

theorem trace_conjAlgHom {S T : Matrix (Fin n) (Fin n) ℂ} (hST : S * T = 1) (hTS : T * S = 1)
    (X : Matrix (Fin n) (Fin n) ℂ) : (conjAlgHom hST hTS X).trace = (1 : ℝ) * X.trace := by
  rw [conjAlgHom_apply, Matrix.trace_mul_cycle, hTS, one_mul, Complex.ofReal_one, one_mul]

end Gauge
