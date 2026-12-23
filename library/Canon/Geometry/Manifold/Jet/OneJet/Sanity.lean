import Canon.Geometry.Manifold.GenericMap.Cerf.Sanity
import Canon.Geometry.Manifold.Jet.OneJet
import Canon.Lemmas.Geometry.Manifold.NormalFormJet
import Canon.Lemmas.Geometry.Manifold.StrataCongr

/-!
# Tests for the kernel bundle over the minimal-corank locus

* The normal space of `S_(0,0,1)` is a line and that of `S_(0,1,1)` a plane, so over the locus of
  minimal corank the fibres of the bundle have dimensions `2` and `1`, on every 3-manifold, and
  the rank of the map to the normal space is then full.
* For the fold `(± x₀², x₁, x₂)` the fibre at the origin is the plane `x₀ = 0`, tangent to its
  fold surface; for the 2D Morse map `(x₀, ± x₀² ± x₁², x₂)` it is the axis of `x₂`.
* The linear map `(0, x₁, x₂)`, with the differential of the fold, lies over `S_(0,0,1)` but
  outside the locus of minimal corank, and the identity lies over neither stratum.
* A map `ℝ³ → ℝ² × [0, 1]` with a fold at the origin gives a point of the base of the bundle, and
  the fibre there is the plane `v₀ = 0`; one with a 2D Morse point gives a point of the base of
  `C_(0,1,1)` whose fibre is the axis of `x₂`, and a linear one a jet outside the base.
* The tangent spaces of the strata in a fibre are those of orbits of linear changes of
  coordinates and the sets of velocities of the curves which keep the three coranks: a vector is in
  the fibre exactly when `D²σ(v, -)` is such a velocity.  For `X = Σ × [0, 1]` this is the source's
  bundle.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Manifold.JetSpace.KernelBundleSanity

open KernelSymbol

/-- There are two symbols. -/
theorem eq_fold_or_morse (α : KernelSymbol) : α = .fold ∨ α = .morse := by
  fin_cases α
  · exact Or.inl rfl
  · exact Or.inr rfl

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ (Fin 3 → ℝ) H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- The tangent space of a stratum in a fibre contains the velocities `φ ∘ X` of the
reparametrisations of the source, which keep the stratum. -/
theorem comp_mem_fibreTangent (α : KernelSymbol) (φ : E →L[ℝ] Fin 3 → ℝ) (X : E →ₗ[ℝ] E) :
    φ.toLinearMap ∘ₗ X ∈ α.fibreTangent φ :=
  fun u _ => ⟨X u, rfl⟩

/-- The composite to the normal space does not see a change of the second derivative by terms in
the image of the differential, as a change of coordinates on the source produces. -/
theorem normalMap_eq_of_sub_mem (α : KernelSymbol) (σ : JetSpace I I' M N 2) (v : E)
    (A : E →ₗ[ℝ] Fin 3 → ℝ) (X : E →ₗ[ℝ] E)
    (h : A - secondDerivative σ v = (differential one_le_two σ).toLinearMap ∘ₗ X) :
    (α.fibreTangent (differential one_le_two σ)).mkQ A = α.normalMap σ v := by
  refine (Submodule.Quotient.eq _).2 ?_
  rw [h]
  exact comp_mem_fibreTangent α _ X

variable [FiniteDimensional ℝ E]

/-- Over the two strata of a 3-manifold the normal spaces have dimensions `1` and `2`. -/
theorem finrank_normalSpace_of_mem (hE : Module.finrank ℝ E = 3) (α : KernelSymbol)
    (σ : JetSpace I I' M N 2) (h : truncate one_le_two σ ∈ α.stratum) :
    Module.finrank ℝ (α.NormalSpace σ) = match α with | .fold => 1 | .morse => 2 := by
  rw [finrank_normalSpace]
  match α with
  | .fold =>
    obtain ⟨h1, h2⟩ := finrank_of_mem_thomBoardmanStratum_one hE h.2
    rw [h2, mul_one]
    exact h1
  | .morse =>
    obtain ⟨-, h2⟩ := finrank_of_mem_thomBoardmanStratum_one hE h.2
    have hs : Module.finrank ℝ (LinearMap.range ((ContinuousLinearMap.pi fun i : Fin 2 =>
        ContinuousLinearMap.proj i.succ : (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ).comp
          (differential one_le_two σ) : E →ₗ[ℝ] Fin 2 → ℝ)) + 1 =
        min (Module.finrank ℝ E) (Module.finrank ℝ (Fin 2 → ℝ)) := by
      rw [← differential_truncate le_rfl one_le_two σ]
      exact h.1.2
    rw [hE, Module.finrank_fin_fun] at hs
    rw [h2, mul_one]
    have hn := LinearMap.finrank_range_add_finrank_ker
      ((ContinuousLinearMap.pi fun i : Fin 2 => ContinuousLinearMap.proj i.succ :
        (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ).comp (differential one_le_two σ) : E →ₗ[ℝ] Fin 2 → ℝ)
    rw [hE] at hn
    have e : kernelDirections .morse (differential one_le_two σ) =
        LinearMap.ker ((ContinuousLinearMap.pi fun i : Fin 2 => ContinuousLinearMap.proj i.succ :
          (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ).comp (differential one_le_two σ)).toLinearMap :=
      Submodule.ext fun u => by
        simp [kernelDirections, flagProjection, funext_iff, Fin.forall_fin_succ]
    rw [e]
    change Module.finrank ℝ (LinearMap.ker ((ContinuousLinearMap.pi fun i : Fin 2 =>
      ContinuousLinearMap.proj i.succ : (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ).comp
        (differential one_le_two σ) : E →ₗ[ℝ] Fin 2 → ℝ)) = 2
    have : min 3 2 = 2 := rfl
    rw [this] at hs
    omega

/-- **The table of dimensions.**  Over the locus of minimal corank of a 3-manifold the kernel is a
plane for `(0,0,1)` and a line for `(0,1,1)`. -/
theorem finrank_normalKernel (hE : Module.finrank ℝ E = 3) (α : KernelSymbol)
    (σ : JetSpace I I' M N 2) (h : σ ∈ α.minimalCorankLocus) :
    Module.finrank ℝ (α.normalKernel σ) = match α with | .fold => 2 | .morse => 1 := by
  have hν := finrank_normalSpace_of_mem hE α σ h.1
  have hc := h.2
  have hn := LinearMap.finrank_range_add_finrank_ker (α.normalMap σ)
  simp only [LinearMap.corankLocus, mem_ofPred_eq, hE, hν] at hc
  rw [hE] at hn
  change Module.finrank ℝ (LinearMap.ker (α.normalMap σ)) = _
  rcases eq_fold_or_morse α with rfl | rfl <;> simp only at hc ⊢ <;> omega

/-- Over the locus of minimal corank the map to the normal space is onto: this is transversality
of the 1-jet to the stratum. -/
theorem surjective_normalMap (hE : Module.finrank ℝ E = 3) (α : KernelSymbol)
    (σ : JetSpace I I' M N 2) (h : σ ∈ α.minimalCorankLocus) :
    Function.Surjective (α.normalMap σ) := by
  refine LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq ?_)
  have hν := finrank_normalSpace_of_mem hE α σ h.1
  have hc := h.2
  simp only [LinearMap.corankLocus, mem_ofPred_eq, hE, hν] at hc
  rw [hν]
  rcases eq_fold_or_morse α with rfl | rfl <;> simp only at hc ⊢ <;> omega

/-- The two loci are disjoint. -/
theorem disjoint_minimalCorankLocus :
    Disjoint (KernelSymbol.fold.minimalCorankLocus : Set (JetSpace I I' M N 2))
      KernelSymbol.morse.minimalCorankLocus := by
  refine Set.disjoint_left.2 fun σ h h' => ?_
  have h1 := h.1.1.2
  have h2 := h'.1.1.2
  simp only [LinearMap.corankLocus, mem_ofPred_eq] at h1 h2
  omega

end General

/-! ### Maps of `ℝ³` -/

/-- Jets of `ℝ³`. -/
abbrev J (F : C^∞⟮𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ; 𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ⟯) :
    JetSpace 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) (Fin 3 → ℝ) 2 :=
  jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 2 F 0

variable (F : C^∞⟮𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ; 𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ⟯)

/-- The tangent spaces of the strata contain the velocities of the reparametrisations of `ℝ³`. -/
theorem comp_mem_fibreTangent_three : ∀ (α : KernelSymbol) (φ : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ)
    (X : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)), φ.toLinearMap ∘ₗ X ∈ α.fibreTangent φ :=
  comp_mem_fibreTangent

/-- The map to the normal space is the derivative of `z ↦ DF(z)`, modulo the tangent space of the
stratum. -/
theorem normalMap_jet (α : KernelSymbol) (v : Fin 3 → ℝ) :
    α.normalMap (J F) v =
      (α.fibreTangent (differential one_le_two (J F))).mkQ
        (fderiv ℝ (fderiv ℝ F) 0 v : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ).toLinearMap := by
  refine congrArg (Submodule.mkQ _) (LinearMap.ext fun u => ?_)
  change iteratedDerivative 2 le_rfl (J F) ![v, u] = _
  rw [iteratedDerivative_jet_vec, iteratedFDeriv_two_apply]
  rfl

/-- The kernel at a quadratic map `p ↦ φ p + B p p`. -/
theorem mem_normalKernel_quadratic {φ : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ}
    {B : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ} (hF : ∀ p, F p = φ p + B p p)
    (α : KernelSymbol) (v : Fin 3 → ℝ) :
    v ∈ LinearMap.ker (α.normalMap (J F)) ↔
      ∀ u ∈ α.kernelDirections φ, B v u + B u v ∈ LinearMap.range φ.toLinearMap := by
  rw [LinearMap.mem_ker]
  change Submodule.Quotient.mk (secondDerivative (J F) v) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  change (∀ u ∈ α.kernelDirections (differential one_le_two (J F)),
    iteratedDerivative 2 le_rfl (J F) ![v, u] ∈
      LinearMap.range (differential one_le_two (J F)).toLinearMap) ↔ _
  simp only [iteratedDerivative_two_jet_quadratic le_rfl F hF,
    differential_jet_zero_of_quadratic F hF one_le_two]
  rfl

/-- The flag type of a 1-jet of `ℝ³` with a coordinate projection as differential. -/
theorem mem_flagStratum_of_differential
    {τ : JetSpace 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) (Fin 3 → ℝ) 1}
    {s : Finset (Fin 3)} (hd : differential le_rfl τ = coordProj s) {r s' t : ℕ}
    (hr : (if (2 : Fin 3) ∈ s then 1 else 0) + r = 1)
    (hs : (Finset.univ.filter fun i : Fin 2 => i.succ ∈ s).card + s' = 2)
    (ht : s.card + t = 3) : τ ∈ flagStratum r s' t := by
  simp only [flagStratum, thomBoardmanStratum, LinearMap.corankLocus, mem_inter_iff, mem_ofPred_eq]
  rw [hd, finrank_range_coordProj, finrank_range_proj_comp_coordProj,
    finrank_range_pi_comp_coordProj Fin.succ (Fin.succ_injective 2), Module.finrank_fin_fun,
    Module.finrank_fin_fun, Module.finrank_self]
  simp only [min_self] at *
  exact ⟨⟨by simpa using hr, by simpa using hs⟩, ht⟩

/-- The fold stratum contains the 1-jets with differential `(0, x₁, x₂)`. -/
theorem mem_stratum_fold {B : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ}
    (hF : ∀ p, F p = coordProj {1, 2} p + B p p) :
    truncate one_le_two (J F) ∈ KernelSymbol.fold.stratum := by
  have hd : differential le_rfl (truncate one_le_two (J F)) = coordProj {1, 2} :=
    differential_jet_zero_of_quadratic F hF le_rfl
  exact mem_flagStratum_of_differential hd (by decide) (by decide) (by decide)

/-- The stratum `(0,1,1)` contains the 1-jets with differential `(x₀, 0, x₂)`. -/
theorem mem_stratum_morse {B : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ}
    (hF : ∀ p, F p = coordProj {0, 2} p + B p p) :
    truncate one_le_two (J F) ∈ KernelSymbol.morse.stratum := by
  have hd : differential le_rfl (truncate one_le_two (J F)) = coordProj {0, 2} :=
    differential_jet_zero_of_quadratic F hF le_rfl
  exact mem_flagStratum_of_differential hd (by decide) (by decide) (by decide)

/-- **The fold.**  The fibre is the plane `x₀ = 0`. -/
theorem normalKernel_fold (ε : ℤˣ)
    (hF : ∀ p, F p = GenericMap.SingularityType.fold.normalForm ε p) (v : Fin 3 → ℝ) :
    v ∈ LinearMap.ker (KernelSymbol.fold.normalMap (J F)) ↔ v 0 = 0 := by
  rw [mem_normalKernel_quadratic F (fun p => (hF p).trans (fold_normalForm_eq ε p))]
  constructor
  · intro h
    have := (mem_range_coordProj _ _).1 (h (Pi.single 0 1) ((coordProj_eq_zero_iff _ _).2
      (by simp))) 0 (by decide)
    rcases Int.units_eq_one_or ε with rfl | rfl <;>
      simpa [coordMonomial_apply] using this
  · intro hv u _
    refine (mem_range_coordProj _ _).2 fun i hi => ?_
    simp [coordMonomial_apply, hv]

/-- The fold lies in the locus of minimal corank. -/
theorem fold_mem (ε : ℤˣ) (hF : ∀ p, F p = GenericMap.SingularityType.fold.normalForm ε p) :
    J F ∈ KernelSymbol.fold.minimalCorankLocus := by
  have hs := mem_stratum_fold F fun p => (hF p).trans (fold_normalForm_eq ε p)
  refine ⟨hs, ?_⟩
  have hν := finrank_normalSpace_of_mem (Module.finrank_fin_fun ℝ) .fold (J F) hs
  have hne : KernelSymbol.fold.normalMap (J F) ≠ 0 := fun h0 => by
    have h := (normalKernel_fold F ε hF (Pi.single 0 1)).1 (by rw [h0]; simp)
    simp at h
  simp only [LinearMap.corankLocus, mem_ofPred_eq, hν, Module.finrank_fin_fun]
  show _ + 0 = min 3 1
  have hle := Submodule.finrank_le (LinearMap.range (KernelSymbol.fold.normalMap (J F)))
  replace hle : Module.finrank ℝ (LinearMap.range (KernelSymbol.fold.normalMap (J F))) ≤ 1 :=
    hle.trans_eq hν
  have hpos : Module.finrank ℝ (LinearMap.range (KernelSymbol.fold.normalMap (J F))) ≠ 0 :=
    fun h => hne (LinearMap.range_eq_bot.1 (Submodule.finrank_eq_zero.1 h))
  omega

/-- **The 2D Morse map.**  The fibre is the axis of `x₂`. -/
theorem normalKernel_morse (ε : ℤˣ × ℤˣ)
    (hF : ∀ p, F p = GenericMap.SingularityType.morse2D.normalForm ε p) (v : Fin 3 → ℝ) :
    v ∈ LinearMap.ker (KernelSymbol.morse.normalMap (J F)) ↔ v 0 = 0 ∧ v 1 = 0 := by
  rw [mem_normalKernel_quadratic F (fun p => (hF p).trans (morse2D_normalForm_eq ε p))]
  constructor
  · intro h
    have hK : ∀ u : Fin 3 → ℝ, u 2 = 0 →
        u ∈ KernelSymbol.morse.kernelDirections (coordProj {0, 2}) := by
      intro u hu
      refine LinearMap.mem_ker.2 (funext fun i => ?_)
      fin_cases i <;> simp [flagProjection, coordProj_apply, hu]
    have a0 := (mem_range_coordProj _ _).1 (h _ (hK (Pi.single 0 1) (by simp))) 1 (by decide)
    have a1 := (mem_range_coordProj _ _).1 (h _ (hK (Pi.single 1 1) (by simp))) 1 (by decide)
    obtain ⟨ε₁, ε₂⟩ := ε
    rcases Int.units_eq_one_or ε₁ with rfl | rfl <;>
      rcases Int.units_eq_one_or ε₂ with rfl | rfl <;>
      exact ⟨by simpa [coordMonomial_apply] using a0, by simpa [coordMonomial_apply] using a1⟩
  · rintro ⟨h0, h1⟩ u _
    refine (mem_range_coordProj _ _).2 fun i hi => ?_
    simp [coordMonomial_apply, h0, h1]

/-- The linear map `(0, x₁, x₂)` lies over `S_(0,0,1)`, outside the locus of minimal corank. -/
theorem linear_notMem (hF : ∀ p, F p = coordProj {1, 2} p) :
    truncate one_le_two (J F) ∈ KernelSymbol.fold.stratum ∧
      J F ∉ KernelSymbol.fold.minimalCorankLocus := by
  have hq : ∀ p, F p = coordProj {1, 2} p +
      (0 : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ) p p :=
    fun p => (hF p).trans (linear_eq_add_zero _ p)
  refine ⟨mem_stratum_fold F hq, fun h => ?_⟩
  have h2 := finrank_normalKernel (Module.finrank_fin_fun ℝ) .fold (J F) h
  have htop : LinearMap.ker (KernelSymbol.fold.normalMap (J F)) = ⊤ :=
    eq_top_iff.2 fun v _ => (mem_normalKernel_quadratic F hq _ v).2 fun u _ => by simp
  change Module.finrank ℝ (LinearMap.ker (KernelSymbol.fold.normalMap (J F))) = 2 at h2
  rw [htop, finrank_top, Module.finrank_fin_fun] at h2
  omega

/-- The identity lies in neither locus. -/
theorem id_notMem (α : KernelSymbol) (hF : ∀ p, F p = p) :
    J F ∉ α.minimalCorankLocus := by
  intro h
  have hd : differential le_rfl (truncate one_le_two (J F)) =
      coordProj (Finset.univ : Finset (Fin 3)) :=
    (differential_jet_of_linear F (ContinuousLinearMap.id ℝ _) hF 0 le_rfl).trans
      coordProj_univ.symm
  have key := mem_thomBoardmanStratum_iff_of_differential hd 1
  rcases eq_fold_or_morse α with rfl | rfl <;> simpa using key.1 h.1.2

/-! ### The bundle -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {hE : Module.finrank ℝ E = 3} {α : KernelSymbol}

/-- The fibre of the bundle over a jet consists of the tangent vectors at its source that the map
to the normal space kills: the second derivatives along the directions in which the rank drops lie
in the image of the differential. -/
theorem mem_fibre_iff (σ : ↥(α.minimalCorankLocus :
    Set (JetSpace I spaceTimeModel M ((Fin 2 → ℝ) × unitInterval) 2))) (v : E) :
    v ∈ (show Submodule ℝ E from (StratumTangentBundle I M hE α).1 σ) ↔
      ∀ u ∈ α.kernelDirections (differential one_le_two σ.1),
        iteratedDerivative 2 le_rfl σ.1 ![v, u] ∈
          LinearMap.range (differential one_le_two σ.1).toLinearMap :=
  mem_ker_normalMap α σ.1 v

/-- The bundle has rank two for `(0,0,1)` and one for `(0,1,1)`. -/
theorem finrank_fibre (σ : ↥(α.minimalCorankLocus :
    Set (JetSpace I spaceTimeModel M ((Fin 2 → ℝ) × unitInterval) 2))) :
    Module.finrank ℝ ↥((StratumTangentBundle I M hE α).1 σ) = 2 - α.val := by
  have h := finrank_normalKernel hE α σ.1 σ.2
  rcases eq_fold_or_morse α with rfl | rfl <;> exact h

/-- The map to the normal space depends on the differential and the second derivative. -/
theorem normal_congr (α : KernelSymbol) {φ ψ : E →L[ℝ] Fin 3 → ℝ}
    {S T : E →ₗ[ℝ] E →ₗ[ℝ] Fin 3 → ℝ} (h : φ = ψ) (h' : S = T) :
    ((α.fibreTangent ψ).mkQ ∘ₗ T ∈ LinearMap.corankLocus ℝ E _ 0 →
      (α.fibreTangent φ).mkQ ∘ₗ S ∈ LinearMap.corankLocus ℝ E _ 0) ∧
    ∀ v : E, v ∈ LinearMap.ker ((α.fibreTangent φ).mkQ ∘ₗ S) ↔
      v ∈ LinearMap.ker ((α.fibreTangent ψ).mkQ ∘ₗ T) := by
  subst h h'
  exact ⟨id, fun _ => Iff.rfl⟩

omit [IsManifold I ∞ M] in
/-- Jets with the same derivatives into two targets have the same locus and the same kernel. -/
theorem congr {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ (Fin 3 → ℝ) H₁}
    {N₁ : Type*} [TopologicalSpace N₁] [ChartedSpace H₁ N₁] {H₂ : Type*} [TopologicalSpace H₂]
    {I₂ : ModelWithCorners ℝ (Fin 3 → ℝ) H₂} {N₂ : Type*} [TopologicalSpace N₂]
    [ChartedSpace H₂ N₂] {σ : JetSpace I I₁ M N₁ 2} {τ : JetSpace I I₂ M N₂ 2}
    (h : HaveSameDerivatives σ τ) (α : KernelSymbol) :
    (τ ∈ α.minimalCorankLocus → σ ∈ α.minimalCorankLocus) ∧
      ∀ v : E, v ∈ LinearMap.ker (α.normalMap σ) ↔ v ∈ LinearMap.ker (α.normalMap τ) := by
  have hd := h.differential_eq one_le_two
  have hs : secondDerivative σ = secondDerivative τ := LinearMap.ext fun v => LinearMap.ext fun u =>
    congrArg (fun D : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) (Fin 3 → ℝ) => D ![v, u])
      (h.iteratedDerivative_eq 2 le_rfl one_le_two)
  refine ⟨fun hτ => ⟨?_, (normal_congr α hd hs).1 hτ.2⟩, (normal_congr α hd hs).2⟩
  have := hτ.1
  rcases eq_fold_or_morse α with rfl | rfl <;> exact ((h.truncate one_le_two).mem_flagStratum_iff _ _ _).2 this

/-- The fold of `ℝ³` as a smooth map. -/
def foldMap : C^∞⟮𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ; 𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ⟯ :=
  ⟨GenericMap.SingularityType.fold.normalForm 1,
    (contDiff_quadratic (fold_normalForm_eq 1)).contMDiff⟩

/-- **A point and its fibre.**  A map `ℝ³ → ℝ² × [0, 1]` with a fold at the origin has a 2-jet in
the base of `C_(0,0,1)`; a vector `v` lies in the fibre exactly when `v₀ = 0`. -/
theorem exists_base_point :
    ∃ σ : ↥(KernelSymbol.fold.minimalCorankLocus : Set (JetSpace 𝓘(ℝ, Fin 3 → ℝ) spaceTimeModel
        (Fin 3 → ℝ) ((Fin 2 → ℝ) × unitInterval) 2)),
      ∀ v : Fin 3 → ℝ,
        v ∈ (show Submodule ℝ (Fin 3 → ℝ) from (StratumTangentBundle 𝓘(ℝ, Fin 3 → ℝ)
          (Fin 3 → ℝ) (Module.finrank_fin_fun ℝ) KernelSymbol.fold).1 σ) ↔ v 0 = 0 := by
  have h0 : foldMap 0 2 = 0 := by
    show GenericMap.SingularityType.fold.normalForm 1 0 2 = 0
    simp
  have hsame := SpaceTimeSanity.haveSameDerivatives_jet (show 2 ≤ 4 by norm_num) foldMap h0
  have hmem : J foldMap ∈ KernelSymbol.fold.minimalCorankLocus :=
    fold_mem foldMap 1 fun _ => rfl
  refine ⟨⟨_, (congr hsame .fold).1 hmem⟩, fun v => ?_⟩
  rw [← normalKernel_fold foldMap 1 (fun _ => rfl) v, ← (congr hsame .fold).2 v]
  exact Iff.rfl

/-- The 2D Morse normal form of `ℝ³` as a smooth map. -/
def morseMap : C^∞⟮𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ; 𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ⟯ :=
  ⟨GenericMap.SingularityType.morse2D.normalForm (1, 1),
    (contDiff_quadratic (morse2D_normalForm_eq (1, 1))).contMDiff⟩

/-- The 2D Morse normal forms lie in the locus of minimal corank of `(0,1,1)`. -/
theorem morse_mem (ε : ℤˣ × ℤˣ)
    (hF : ∀ p, F p = GenericMap.SingularityType.morse2D.normalForm ε p) :
    J F ∈ KernelSymbol.morse.minimalCorankLocus := by
  have hs := mem_stratum_morse F fun p => (hF p).trans (morse2D_normalForm_eq ε p)
  refine ⟨hs, ?_⟩
  have hν := finrank_normalSpace_of_mem (Module.finrank_fin_fun ℝ) .morse (J F) hs
  have hker : LinearMap.ker (KernelSymbol.morse.normalMap (J F)) =
      Submodule.span ℝ {(Pi.single 2 1 : Fin 3 → ℝ)} := by
    ext v
    rw [normalKernel_morse F ε hF, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨h0, h1⟩
      exact ⟨v 2, funext fun i => by fin_cases i <;> simp [h0, h1]⟩
    · rintro ⟨a, rfl⟩
      simp
  have hk : Module.finrank ℝ (LinearMap.ker (KernelSymbol.morse.normalMap (J F))) = 1 := by
    rw [hker]
    exact finrank_span_singleton (by simp)
  have hn := LinearMap.finrank_range_add_finrank_ker (KernelSymbol.morse.normalMap (J F))
  rw [hk, Module.finrank_fin_fun] at hn
  simp only [LinearMap.corankLocus, mem_ofPred_eq, hν, Module.finrank_fin_fun]
  show _ + 0 = min 3 2
  omega

/-- **A Morse point and its fibre.**  A map `ℝ³ → ℝ² × [0, 1]` with a 2D Morse point at the
origin has a 2-jet in the base of `C_(0,1,1)`; a vector `v` lies in the fibre there exactly when
`v₀ = v₁ = 0`, so the fibre is the axis of `x₂`. -/
theorem exists_base_point_morse :
    ∃ σ : ↥(KernelSymbol.morse.minimalCorankLocus : Set (JetSpace 𝓘(ℝ, Fin 3 → ℝ) spaceTimeModel
        (Fin 3 → ℝ) ((Fin 2 → ℝ) × unitInterval) 2)),
      ∀ v : Fin 3 → ℝ,
        v ∈ (show Submodule ℝ (Fin 3 → ℝ) from (StratumTangentBundle 𝓘(ℝ, Fin 3 → ℝ)
          (Fin 3 → ℝ) (Module.finrank_fin_fun ℝ) KernelSymbol.morse).1 σ) ↔
          v 0 = 0 ∧ v 1 = 0 := by
  have h0 : morseMap 0 2 = 0 := by
    show GenericMap.SingularityType.morse2D.normalForm (1, 1) 0 2 = 0
    simp
  have hsame := SpaceTimeSanity.haveSameDerivatives_jet (show 2 ≤ 4 by norm_num) morseMap h0
  have hmem : J morseMap ∈ KernelSymbol.morse.minimalCorankLocus :=
    morse_mem morseMap (1, 1) fun _ => rfl
  refine ⟨⟨_, (congr hsame .morse).1 hmem⟩, fun v => ?_⟩
  rw [← normalKernel_morse morseMap (1, 1) (fun _ => rfl) v, ← (congr hsame .morse).2 v]
  exact Iff.rfl

/-- **Jets outside the base.**  Some 2-jet of a map `ℝ³ → ℝ² × [0, 1]` lies over `S_(0,0,1)` and
not in the base of `C_(0,0,1)`: its second derivative is zero, so the minimal-corank condition
cuts the base down from the whole preimage of the stratum. -/
theorem exists_over_stratum_not_base :
    ∃ σ : JetSpace 𝓘(ℝ, Fin 3 → ℝ) spaceTimeModel (Fin 3 → ℝ) ((Fin 2 → ℝ) × unitInterval) 2,
      truncate one_le_two σ ∈ KernelSymbol.fold.stratum ∧
        σ ∉ KernelSymbol.fold.minimalCorankLocus := by
  let G : C^∞⟮𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ; 𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ⟯ :=
    ⟨coordProj {1, 2}, (coordProj _).contMDiff⟩
  have h0 : G 0 2 = 0 := by
    show coordProj {1, 2} (0 : Fin 3 → ℝ) 2 = 0
    simp
  have hsame := SpaceTimeSanity.haveSameDerivatives_jet (show 2 ≤ 4 by norm_num) G h0
  obtain ⟨hs, hn⟩ := linear_notMem G fun _ => rfl
  refine ⟨_, ((hsame.truncate one_le_two).mem_flagStratum_iff _ _ _).2 hs, fun h => hn ?_⟩
  exact (congr (show HaveSameDerivatives (J G) _ from
    ⟨fun hk => (hsame.differential_eq hk).symm,
      fun n hn' h1 => (hsame.iteratedDerivative_eq n hn' h1).symm⟩) .fold).1 h

omit [FiniteDimensional ℝ E] in
/-- **The quotient is the normal space of the stratum.**  The stratum in a fibre is an orbit of
the linear changes of coordinates of the source and of those of the target which keep the
subspace killed by the flag projection, so its tangent space at `φ` consists of the velocities
`Y ∘ φ + φ ∘ X`. -/
theorem mem_fibreTangent_iff_orbit (α : KernelSymbol) (φ : E →L[ℝ] Fin 3 → ℝ)
    (A : E →ₗ[ℝ] Fin 3 → ℝ) :
    A ∈ α.fibreTangent φ ↔ ∃ (X : E →ₗ[ℝ] E)
      (Y : (Fin 3 → ℝ) →ₗ[ℝ] Fin 3 → ℝ),
      (∀ z, α.flagProjection z = 0 → Y z ∈ Submodule.span ℝ {z}) ∧
        A = Y ∘ₗ φ.toLinearMap + φ.toLinearMap ∘ₗ X := by
  constructor
  · intro hA
    let K := α.kernelDirections φ
    let R := LinearMap.range φ.toLinearMap
    obtain ⟨s, hs⟩ := φ.toLinearMap.rangeRestrict.exists_rightInverse_of_surjective
      (LinearMap.range_rangeRestrict _)
    let a : K →ₗ[ℝ] R := (A ∘ₗ K.subtype).codRestrict R fun u => hA u.1 u.2
    obtain ⟨X, hX⟩ := (s ∘ₗ a).exists_extend
    have hXK : ∀ u ∈ K, φ (X u) = A u := by
      intro u hu
      have h1 : X u = s (a ⟨u, hu⟩) := LinearMap.congr_fun hX ⟨u, hu⟩
      have h2 := congrArg Subtype.val (LinearMap.congr_fun hs (a ⟨u, hu⟩))
      rw [h1]
      exact h2
    let P := (α.flagProjection.comp φ).toLinearMap
    obtain ⟨t, ht⟩ := P.rangeRestrict.exists_rightInverse_of_surjective
      (LinearMap.range_rangeRestrict _)
    let B := A - φ.toLinearMap ∘ₗ X
    obtain ⟨Y, hY⟩ := (B ∘ₗ t).exists_extend
    refine ⟨X, Y ∘ₗ α.flagProjection.toLinearMap, fun z hz => ?_, LinearMap.ext fun v => ?_⟩
    · simp [hz]
    · have hw : v - t (P.rangeRestrict v) ∈ K := by
        show α.flagProjection (φ (v - t (P.rangeRestrict v))) = 0
        have := congrArg Subtype.val (LinearMap.congr_fun ht (P.rangeRestrict v))
        change P (t (P.rangeRestrict v)) = P v at this
        change P (v - t (P.rangeRestrict v)) = 0
        rw [map_sub, this, sub_self]
      have hB : B v = B (t (P.rangeRestrict v)) := by
        have h := hXK _ hw
        rw [← sub_eq_zero, ← map_sub]
        change A (v - t (P.rangeRestrict v)) - φ (X (v - t (P.rangeRestrict v))) = 0
        rw [h, sub_self]
      have hY' : Y (P v) = B (t (P.rangeRestrict v)) :=
        LinearMap.congr_fun hY (P.rangeRestrict v)
      change A v = Y (P v) + φ (X v)
      rw [hY', ← hB]
      change A v = A v - φ (X v) + φ (X v)
      rw [sub_add_cancel]
  · rintro ⟨X, Y, hY, rfl⟩ u hu
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hY (φ u) hu)
    refine ⟨c • u + X u, ?_⟩
    change φ (c • u + X u) = Y (φ u) + φ (X u)
    rw [map_add, map_smul, hc]

omit [FiniteDimensional ℝ E] in
/-- A family of linear maps onto a finite-dimensional space stays onto near a parameter where it
is onto. -/
theorem eventually_finrank_range_eq {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {f : ℝ → E →L[ℝ] W} (hf : ContinuousAt f 0)
    (h : LinearMap.range (f 0).toLinearMap = ⊤) :
    ∀ᶠ t in nhds 0, LinearMap.range (f t).toLinearMap = ⊤ := by
  have := FiniteDimensional.complete ℝ W
  obtain ⟨s, hs⟩ := (f 0).toLinearMap.exists_rightInverse_of_surjective h
  have hc : ContinuousAt (fun t => (f t).comp s.toContinuousLinearMap) 0 :=
    hf.clm_comp continuousAt_const
  have h0 : (f 0).comp s.toContinuousLinearMap = 1 :=
    ContinuousLinearMap.ext fun w => LinearMap.congr_fun hs w
  have hu : ∀ᶠ t in nhds 0, IsUnit ((f t).comp s.toContinuousLinearMap) := by
    refine hc.eventually (Units.isOpen.mem_nhds ?_)
    show IsUnit ((f 0).comp s.toContinuousLinearMap)
    rw [h0]
    exact isUnit_one
  filter_upwards [hu] with t ht
  obtain ⟨g, hg⟩ := isUnit_iff_exists.1 ht
  exact LinearMap.range_eq_top.2 fun w =>
    ⟨s (g w), DFunLike.congr_fun hg.1 w⟩

/-- **The quotient is by the tangent space of the stratum.**  At a differential `φ` with the
coranks of `(0,0,1)` or `(0,1,1)` a linear map `A` is in `fibreTangent φ` exactly when it is the
velocity at `φ` of a curve of linear maps along which the three ranks, those of `d(t∘f)`, `d(pf)`
and `df`, keep their values at `φ`. -/
theorem mem_fibreTangent_iff_hasDerivAt (α : KernelSymbol) (φ : E →L[ℝ] Fin 3 → ℝ)
    (h₁ : Module.finrank ℝ (LinearMap.range
      ((ContinuousLinearMap.proj 2 : (Fin 3 → ℝ) →L[ℝ] ℝ).comp φ).toLinearMap) = 1)
    (h₂ : Module.finrank ℝ (LinearMap.range ((ContinuousLinearMap.pi fun i : Fin 2 =>
      ContinuousLinearMap.proj i.succ : (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ).comp φ).toLinearMap) +
        α.val = 2)
    (h₃ : Module.finrank ℝ (LinearMap.range φ.toLinearMap) = 2) (A : E →L[ℝ] Fin 3 → ℝ) :
    A.toLinearMap ∈ α.fibreTangent φ ↔
      ∃ c : ℝ → E →L[ℝ] Fin 3 → ℝ, c 0 = φ ∧ HasDerivAt c A 0 ∧ ∀ᶠ t in nhds 0,
        Module.finrank ℝ (LinearMap.range
          ((ContinuousLinearMap.proj 2 : (Fin 3 → ℝ) →L[ℝ] ℝ).comp (c t)).toLinearMap) = 1 ∧
        Module.finrank ℝ (LinearMap.range ((ContinuousLinearMap.pi fun i : Fin 2 =>
          ContinuousLinearMap.proj i.succ : (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ).comp (c t)).toLinearMap)
            + α.val = 2 ∧
        Module.finrank ℝ (LinearMap.range (c t).toLinearMap) = 2 := by
  have := FiniteDimensional.complete ℝ E
  let q : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 2
  let p : (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ :=
    ContinuousLinearMap.pi fun i : Fin 2 => ContinuousLinearMap.proj i.succ
  let π := α.flagProjection
  have hker : ∀ z, π z = 0 ↔ z = 0 ∨ α = .morse ∧ p z = 0 := by
    intro z
    rcases eq_fold_or_morse α with rfl | rfl
    · simp [π, flagProjection, KernelSymbol.fold, KernelSymbol.morse]
    · refine ⟨fun hz => Or.inr ⟨rfl, funext fun i => ?_⟩, ?_⟩
      · have := congrFun hz i.succ
        fin_cases i <;> simpa [π, p, flagProjection, KernelSymbol.morse] using this
      · rintro (rfl | ⟨-, hz⟩)
        · simp
        · funext i
          have a := congrFun hz 0
          have b := congrFun hz 1
          fin_cases i <;> simp_all [π, p, flagProjection, KernelSymbol.morse]
  constructor
  · intro hA
    obtain ⟨X, Y, hY, hAXY⟩ := (mem_fibreTangent_iff_orbit α φ A.toLinearMap).1 hA
    let X' := X.toContinuousLinearMap
    let Y' := Y.toContinuousLinearMap
    let c : ℝ → E →L[ℝ] Fin 3 → ℝ := fun t =>
      φ + t • (Y'.comp φ + φ.comp X') + t ^ 2 • Y'.comp (φ.comp X')
    have hc : ∀ t, c t = (1 + t • Y').comp (φ.comp (1 + t • X')) := fun t => by
      ext v
      simp [c, pow_two, smul_smul]
      ring
    have hA' : A = Y'.comp φ + φ.comp X' :=
      ContinuousLinearMap.ext fun v => LinearMap.congr_fun hAXY v
    have hd : HasDerivAt c A 0 := by
      rw [hA']
      have := (((hasDerivAt_id (0 : ℝ)).smul_const (Y'.comp φ + φ.comp X')).const_add φ).add
        ((hasDerivAt_pow 2 (0 : ℝ)).smul_const (Y'.comp (φ.comp X')))
      exact (this.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => by simp [c])).congr_deriv (by simp)
    have h0 : c 0 = φ := by simp [c]
    have hX : ∀ᶠ t : ℝ in nhds 0, Function.Surjective (1 + t • X' : E →L[ℝ] E) := by
      have h : ContinuousAt (fun t : ℝ => (1 + t • X' : E →L[ℝ] E)) 0 :=
        continuousAt_const.add (continuousAt_id.smul continuousAt_const)
      filter_upwards [h.eventually (Units.isOpen.mem_nhds (by simp))] with t ht
      obtain ⟨g, hg⟩ := isUnit_iff_exists.1 ht
      exact fun v => ⟨g v, DFunLike.congr_fun hg.1 v⟩
    have hY0 : ∀ᶠ t : ℝ in nhds 0,
        Function.Injective (1 + t • Y' : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ) := by
      have h : ContinuousAt (fun t : ℝ => (1 + t • Y' : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ)) 0 :=
        continuousAt_const.add (continuousAt_id.smul continuousAt_const)
      filter_upwards [h.eventually (Units.isOpen.mem_nhds (by simp))] with t ht
      obtain ⟨g, hg⟩ := isUnit_iff_exists.1 ht
      exact Function.LeftInverse.injective (g := g) fun v => DFunLike.congr_fun hg.2 v
    have hq : ∀ᶠ t in nhds 0, LinearMap.range (q.comp (c t)).toLinearMap = ⊤ := by
      refine eventually_finrank_range_eq (continuousAt_const.clm_comp hd.continuousAt) ?_
      rw [h0]
      refine Submodule.eq_top_of_finrank_eq ?_
      rw [Module.finrank_self]
      exact h₁
    have hpr : ∀ᶠ t in nhds 0, Module.finrank ℝ (LinearMap.range (p.comp (c t)).toLinearMap)
        + α.val = 2 := by
      rcases eq_fold_or_morse α with hα | hα
      · have hp : ∀ᶠ t in nhds 0, LinearMap.range (p.comp (c t)).toLinearMap = ⊤ := by
          refine eventually_finrank_range_eq (continuousAt_const.clm_comp hd.continuousAt) ?_
          rw [h0]
          refine Submodule.eq_top_of_finrank_eq ?_
          rw [Module.finrank_fin_fun]
          subst hα
          exact h₂
        filter_upwards [hp] with t ht
        rw [ht, finrank_top, Module.finrank_fin_fun, hα]
        rfl
      · filter_upwards [hX, hY0] with t htX htY
        have hpinj : ∀ z, p ((1 + t • Y' : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ) z) = 0 ↔ p z = 0 := by
          intro z
          have hsp : ∀ w, p w = 0 → p (Y w) = 0 := fun w hw => by
            obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1
              (hY w ((hker w).2 (Or.inr ⟨hα, hw⟩)))
            rw [← ha, map_smul, hw, smul_zero]
          have himp : ∀ w, p w = 0 → p ((1 + t • Y' : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ) w) = 0 := by
            intro w hw
            show p (w + t • Y w) = 0
            rw [map_add, map_smul, hw, hsp w hw, smul_zero, add_zero]
          refine ⟨fun hz => ?_, himp z⟩
          -- an injective map which carries a line into itself carries it onto itself
          let G : LinearMap.ker p.toLinearMap →ₗ[ℝ] LinearMap.ker p.toLinearMap :=
            ((1 + t • Y' : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ).toLinearMap).restrict
              fun w hw => himp w hw
          have hG : Function.Injective G := fun u v huv =>
            Subtype.ext (htY (congrArg Subtype.val huv))
          obtain ⟨w, hw⟩ := LinearMap.surjective_of_injective hG
            ⟨(1 + t • Y' : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ) z, hz⟩
          rw [← htY (congrArg Subtype.val hw)]
          exact w.2
        have e : LinearMap.ker (p.comp (c t)).toLinearMap =
            (LinearMap.ker (p.comp φ).toLinearMap).comap (1 + t • X' : E →L[ℝ] E).toLinearMap := by
          ext v
          show p (c t v) = 0 ↔ p (φ ((1 + t • X' : E →L[ℝ] E) v)) = 0
          rw [hc]
          exact hpinj _
        have hXe := LinearEquiv.ofBijective (1 + t • X' : E →L[ℝ] E).toLinearMap
          ⟨LinearMap.injective_iff_surjective.2 htX, htX⟩
        have hk : Module.finrank ℝ (LinearMap.ker (p.comp (c t)).toLinearMap) =
            Module.finrank ℝ (LinearMap.ker (p.comp φ).toLinearMap) := by
          rw [e]
          exact (LinearEquiv.ofBijective
            ((1 + t • X' : E →L[ℝ] E).toLinearMap.restrict
              fun v (hv : v ∈ (LinearMap.ker (p.comp φ).toLinearMap).comap
                (1 + t • X' : E →L[ℝ] E).toLinearMap) => hv)
            ⟨fun u v huv => Subtype.ext (LinearMap.injective_iff_surjective.2 htX
              (congrArg Subtype.val huv)), fun v => by
                obtain ⟨u, hu⟩ := htX v.1
                exact ⟨⟨u, show (1 + t • X' : E →L[ℝ] E) u ∈ _ from hu ▸ v.2⟩,
                  Subtype.ext hu⟩⟩).finrank_eq
        have r1 := LinearMap.finrank_range_add_finrank_ker (p.comp (c t)).toLinearMap
        have r2 := LinearMap.finrank_range_add_finrank_ker (p.comp φ).toLinearMap
        change Module.finrank ℝ (LinearMap.range (p.comp φ).toLinearMap) + α.val = 2 at h₂
        omega
    refine ⟨c, h0, hd, ?_⟩
    filter_upwards [hX, hY0, hq, hpr] with t htX htY htq htp
    refine ⟨?_, htp, ?_⟩
    · show Module.finrank ℝ (LinearMap.range (q.comp (c t)).toLinearMap) = 1
      rw [htq, finrank_top, Module.finrank_self]
    · have e : LinearMap.range (c t).toLinearMap = (LinearMap.range φ.toLinearMap).map
          (1 + t • Y' : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ).toLinearMap := by
        rw [hc]
        ext z
        constructor
        · rintro ⟨v, rfl⟩
          exact ⟨_, ⟨_, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
          obtain ⟨v, rfl⟩ := htX w
          exact ⟨v, rfl⟩
      rw [e, ← (Submodule.equivMapOfInjective _ htY _).finrank_eq]
      exact h₃
  · rintro ⟨c, h0, hd, hr⟩ u hu
    have hrank : ∀ᶠ t in nhds 0, Module.finrank ℝ (LinearMap.range (π.comp (c t)).toLinearMap) =
        Module.finrank ℝ (LinearMap.range (π.comp (c 0)).toLinearMap) := by
      have key : ∀ ψ : E →L[ℝ] Fin 3 → ℝ,
          Module.finrank ℝ (LinearMap.range (p.comp ψ).toLinearMap) + α.val = 2 →
          Module.finrank ℝ (LinearMap.range ψ.toLinearMap) = 2 →
          Module.finrank ℝ (LinearMap.range (π.comp ψ).toLinearMap) + α.val = 2 := by
        intro ψ hp hψ
        rcases eq_fold_or_morse α with hα | hα
        · subst hα
          exact hψ
        · have e : LinearMap.ker (π.comp ψ).toLinearMap = LinearMap.ker (p.comp ψ).toLinearMap :=
            Submodule.ext fun v => by
              show π (ψ v) = 0 ↔ p (ψ v) = 0
              rw [hker]
              exact ⟨fun h => h.elim (fun h => by rw [h, map_zero]) And.right,
                fun h => Or.inr ⟨hα, h⟩⟩
          have r1 := LinearMap.finrank_range_add_finrank_ker (π.comp ψ).toLinearMap
          have r2 := LinearMap.finrank_range_add_finrank_ker (p.comp ψ).toLinearMap
          rw [e] at r1
          omega
      filter_upwards [hr] with t ht
      have h' := key (c t) ht.2.1 ht.2.2
      have h'' := key (c 0) (by rw [h0]; exact h₂) (by rw [h0]; exact h₃)
      omega
    obtain ⟨P, Q, hP, -, hPK⟩ := LinearFamily.exists_contDiffAt_projections
      (fun t => π.comp (c t)) 0 (continuousAt_const.clm_comp hd.continuousAt) hrank
    obtain ⟨w, hw⟩ : u ∈ LinearMap.range (P (π.comp (c 0))).toLinearMap := by
      rw [hPK.self_of_nhds.1, h0]
      exact hu
    have hπc : DifferentiableAt ℝ (fun t => π.comp (c t)) 0 :=
      (differentiableAt_const π).clm_comp hd.differentiableAt
    have hg : DifferentiableAt ℝ (fun t => P (π.comp (c t)) w) 0 :=
      ((hP.differentiableAt (by simp)).comp 0 hπc).clm_apply (differentiableAt_const w)
    have hy : HasDerivAt (fun t => c t (P (π.comp (c t)) w))
        (A u + φ (deriv (fun t => P (π.comp (c t)) w) 0)) 0 := by
      have h := hd.clm_apply hg.hasDerivAt
      rw [h0] at h
      rwa [show P (π.comp φ) w = u from by rw [← h0]; exact hw] at h
    have hz : (fun t => π (c t (P (π.comp (c t)) w))) =ᶠ[nhds 0] fun _ => 0 := by
      filter_upwards [hPK] with t ht
      exact ht.1.le ⟨w, rfl⟩
    have h4 := ((π.hasFDerivAt.comp_hasDerivAt 0 hy).congr_of_eventuallyEq hz.symm).unique
      (hasDerivAt_const 0 0)
    have hin : ∀ z, π z = 0 → z ∈ LinearMap.range φ.toLinearMap := by
      intro z hz
      rcases (hker z).1 hz with rfl | ⟨hα, hpz⟩
      · exact zero_mem _
      · -- the image of `φ` has dimension `2` and its projection dimension `1`
        obtain ⟨v, hv, hv0⟩ : ∃ v, p (φ v) = 0 ∧ φ v ≠ 0 := by
          by_contra! hno
          have e : LinearMap.ker (p.comp φ).toLinearMap = LinearMap.ker φ.toLinearMap :=
            Submodule.ext fun v => ⟨fun h => hno v h, fun h => by
              show p (φ v) = 0
              rw [show φ v = 0 from h, map_zero]⟩
          have r1 := LinearMap.finrank_range_add_finrank_ker (p.comp φ).toLinearMap
          have r2 := LinearMap.finrank_range_add_finrank_ker φ.toLinearMap
          change Module.finrank ℝ (LinearMap.range (p.comp φ).toLinearMap) + α.val = 2 at h₂
          rw [e] at r1
          subst hα
          change _ + 1 = 2 at h₂
          omega
        have h0' : ∀ y : Fin 3 → ℝ, p y = 0 → y 1 = 0 ∧ y 2 = 0 := fun y hy =>
          ⟨congrFun hy 0, congrFun hy 1⟩
        have hv1 := h0' _ hv
        have hz1 := h0' _ hpz
        have hne : φ v 0 ≠ 0 := fun h => hv0 (funext fun i => by
          fin_cases i
          · exact h
          · exact hv1.1
          · exact hv1.2)
        refine ⟨(z 0 / φ v 0) • v, ?_⟩
        show φ ((z 0 / φ v 0) • v) = z
        rw [map_smul]
        funext i
        fin_cases i
        · simp [hne]
        · simp [hv1.1, hz1.1]
        · simp [hv1.2, hz1.2]
    have := sub_mem (hin _ h4)
      (LinearMap.mem_range_self φ.toLinearMap (deriv (fun t => P (π.comp (c t)) w) 0))
    simpa using this

/-- **The source's map to the normal space.**  A vector is in the fibre of the bundle at a jet
exactly when its image under the differential of the 1-jet, `D²σ(v, -)`, is tangent to the
stratum: it is the velocity at the differential of the jet of a curve of linear maps along which
the coranks of `d(t∘f)`, `d(pf)` and `df` are those of `(0,0,1)` or `(0,1,1)`. -/
theorem mem_fibre_iff_tangent (σ : ↥(α.minimalCorankLocus :
    Set (JetSpace I spaceTimeModel M ((Fin 2 → ℝ) × unitInterval) 2))) (v : E) :
    v ∈ (show Submodule ℝ E from (StratumTangentBundle I M hE α).1 σ) ↔
      ∃ c : ℝ → E →L[ℝ] Fin 3 → ℝ, c 0 = differential one_le_two σ.1 ∧
        HasDerivAt c (secondDerivative σ.1 v).toContinuousLinearMap 0 ∧ ∀ᶠ t in nhds 0,
          Module.finrank ℝ (LinearMap.range
            ((ContinuousLinearMap.proj 2 : (Fin 3 → ℝ) →L[ℝ] ℝ).comp (c t)).toLinearMap) = 1 ∧
          Module.finrank ℝ (LinearMap.range ((ContinuousLinearMap.pi fun i : Fin 2 =>
            ContinuousLinearMap.proj i.succ : (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ).comp
              (c t)).toLinearMap) + α.val = 2 ∧
          Module.finrank ℝ (LinearMap.range (c t).toLinearMap) = 2 := by
  have hs := σ.2.1
  have hd : differential le_rfl (truncate one_le_two σ.1) = differential one_le_two σ.1 :=
    differential_truncate le_rfl one_le_two σ.1
  set φ := differential one_le_two σ.1 with hφ
  have h123 : Module.finrank ℝ (LinearMap.range
        ((ContinuousLinearMap.proj 2 : (Fin 3 → ℝ) →L[ℝ] ℝ).comp φ).toLinearMap) = 1 ∧
      Module.finrank ℝ (LinearMap.range ((ContinuousLinearMap.pi fun i : Fin 2 =>
        ContinuousLinearMap.proj i.succ : (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ).comp φ).toLinearMap) +
          α.val = 2 ∧
      Module.finrank ℝ (LinearMap.range φ.toLinearMap) = 2 := by
    have hkey : ∀ s : ℕ, truncate one_le_two σ.1 ∈ flagStratum 0 s 1 →
        Module.finrank ℝ (LinearMap.range
          ((ContinuousLinearMap.proj 2 : (Fin 3 → ℝ) →L[ℝ] ℝ).comp φ).toLinearMap) = 1 ∧
        Module.finrank ℝ (LinearMap.range ((ContinuousLinearMap.pi fun i : Fin 2 =>
          ContinuousLinearMap.proj i.succ : (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ).comp φ).toLinearMap) +
            s = 2 ∧
        Module.finrank ℝ (LinearMap.range φ.toLinearMap) + 1 = 3 := by
      intro s h
      simp only [flagStratum, thomBoardmanStratum, LinearMap.corankLocus, mem_inter_iff,
        mem_ofPred_eq, hE, Module.finrank_self, Module.finrank_fin_fun] at h
      rw [← hd]
      simpa [and_assoc] using h
    rcases eq_fold_or_morse α with rfl | rfl
    · obtain ⟨a, b, c⟩ := hkey 0 hs
      exact ⟨a, b, by omega⟩
    · obtain ⟨a, b, c⟩ := hkey 1 hs
      exact ⟨a, b, by omega⟩
  rw [← mem_fibreTangent_iff_hasDerivAt α φ h123.1 h123.2.1 h123.2.2]
  exact mem_ker_normalMap α σ.1 v

/-- **The source's setting.**  For `X = Σ × [0, 1]`, with `Σ` a surface with or without boundary,
the bundle is defined, with fibres of dimensions `2` and `1`. -/
theorem finrank_fibre_surfaceTime {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H} {S : Type*} [TopologicalSpace S]
    [ChartedSpace H S] [IsManifold I ∞ S] (α : KernelSymbol)
    (σ : ↥(α.minimalCorankLocus : Set (JetSpace (I.prod (𝓡∂ 1)) spaceTimeModel
      (S × unitInterval) ((Fin 2 → ℝ) × unitInterval) 2))) :
    Module.finrank ℝ ↥((StratumTangentBundle (I.prod (𝓡∂ 1)) (S × unitInterval)
      SpaceTimeSanity.finrank_surfaceTimeModel α).1 σ) = match α with | .fold => 2 | .morse => 1 :=
  by
  have h := finrank_normalKernel SpaceTimeSanity.finrank_surfaceTimeModel α σ.1 σ.2
  rcases eq_fold_or_morse α with rfl | rfl <;> exact h

end Manifold.JetSpace.KernelBundleSanity

end
