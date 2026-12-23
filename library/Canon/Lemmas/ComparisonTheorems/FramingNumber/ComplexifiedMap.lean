/-
Maps from the complexification of a real vector bundle to a complex vector bundle.
-/
import Canon.Lemmas.ComparisonTheorems.FramingNumber.BundleMap
import Canon.Lemmas.ComparisonTheorems.FramingNumber.ComplexSections

/-!
# Maps from the complexification of a real vector bundle

The vectors `v ⊗ 1` span the complexification of a real vector space.  So a family of complex
linear maps from the complexifications of the fibres of a real vector bundle to the fibres of a
complex vector bundle is determined by its values on these vectors, and it is continuous as soon as
these values are.

## Main results

* `ComparisonTheorems.FramingNumber.complexified_hom_ext`: complex linear maps that agree on the vectors
  `v ⊗ 1` are equal.
* `ComparisonTheorems.FramingNumber.exists_complexifiedEquiv`: a basis of the real space is a basis of the
  complexification.
* `ComparisonTheorems.FramingNumber.continuousAt_complexified`,
  `ComparisonTheorems.FramingNumber.continuous_complexified_total`: continuity.
-/

open Bundle Module Set Topology

noncomputable section

namespace ComparisonTheorems.FramingNumber

attribute [local instance] ringHomIsometric_algebraMap finiteDimensional_complexified

section Fibre

variable {T : Type} [AddCommGroup T] [Module ℝ T] [TopologicalSpace T] [ContinuousSMul ℝ T]

/-- A vector of the complexification is the combination of the vectors `b ⊗ 1` for a basis `b` of
the real space, with its values at the dual basis as coefficients. -/
theorem eq_sum_realVector {ι : Type*} [Fintype ι] (b : ι → T) (b' : ι → T →L[ℝ] ℝ)
    (h : ∀ v, v = ∑ i, b' i v • b i) (L : Complexified T) :
    L = ∑ i, L (b' i) • realVector (b i) := by
  refine ContinuousLinearMap.ext fun ℓ => ?_
  have hℓ : ℓ = ∑ i, ℓ (b i) • b' i := ContinuousLinearMap.ext fun v => by
    conv_lhs => rw [h v]
    rw [map_sum, sum_apply]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_smul, smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
  rw [sum_apply]
  conv_lhs => rw [hℓ, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smulₛₗ, smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
  rfl

/-- **Complex linear maps of the complexification that agree on the vectors `v ⊗ 1` are equal.** -/
theorem complexified_hom_ext {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (e : T ≃L[ℝ] F) {U : Type*} [AddCommMonoid U] [Module ℂ U]
    {f g : Complexified T →ₗ[ℂ] U} (h : ∀ v, f (realVector v) = g (realVector v)) : f = g := by
  let β := finBasis ℝ F
  refine LinearMap.ext fun L => ?_
  rw [eq_sum_realVector (fun i => e.symm (β i))
    (fun i => (β.coord i).toContinuousLinearMap.comp (e : T →L[ℝ] F)) (fun v => ?_) L, map_sum,
    map_sum]
  · exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, h]
  · conv_lhs => rw [← e.symm_apply_apply v, ← β.sum_repr (e v), map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul]; rfl

/-- The vectors `v ⊗ 1` of a combination with real coefficients. -/
theorem realVector_sum {ι : Type*} [Fintype ι] (c : ι → ℝ) (v : ι → T) :
    realVector (∑ i, c i • v i) = ∑ i, (c i : ℂ) • realVector (v i) := by
  refine ContinuousLinearMap.ext fun ℓ => ?_
  rw [sum_apply]
  change ((ℓ (∑ i, c i • v i) : ℝ) : ℂ) = _
  rw [map_sum, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_smul, smul_eq_mul, Complex.ofReal_mul]
    rfl

/-- **A basis of the real space is one of the complexification.** -/
theorem exists_complexifiedEquiv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (e : T ≃L[ℝ] F) {ι : Type*} [Fintype ι] (β : Basis ι ℝ T) :
    ∃ L : (ι → ℂ) ≃ₗ[ℂ] Complexified T, ∀ z, L z = ∑ i, z i • realVector (β i) := by
  classical
  let b' (i : ι) : T →L[ℝ] ℝ :=
    ((β.map e.toLinearEquiv).coord i).toContinuousLinearMap.comp (e : T →L[ℝ] F)
  have hb' (i : ι) (v : T) : b' i v = β.repr v i := by
    change (β.map e.toLinearEquiv).repr (e v) i = _
    rw [Basis.map_repr]
    exact congrArg (fun w => β.repr w i) (e.symm_apply_apply v)
  refine ⟨{ toFun := fun z => ∑ i, z i • realVector (β i)
            map_add' := fun z w => by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun i _ => add_smul (z i) (w i) (realVector (β i))
            map_smul' := fun c z => by
              rw [Finset.smul_sum]
              exact Finset.sum_congr rfl fun i _ => mul_smul c (z i) (realVector (β i))
            invFun := fun L i => L (b' i)
            left_inv := fun z => funext fun i => ?_
            right_inv := fun L => (eq_sum_realVector (fun i => β i) b' (fun v => ?_) L).symm },
    fun z => rfl⟩
  · change (∑ i, z i • realVector (β i)) (b' i) = z i
    rw [sum_apply, Finset.sum_eq_single i (fun j _ hj => ?_)
      fun hi => (hi (Finset.mem_univ i)).elim]
    · change z i * ((b' i (β i) : ℝ) : ℂ) = z i
      rw [hb', β.repr_self, Finsupp.single_eq_same, Complex.ofReal_one, mul_one]
    · change z j * ((b' i (β j) : ℝ) : ℂ) = 0
      rw [hb', β.repr_self, Finsupp.single_eq_of_ne hj.symm, Complex.ofReal_zero, mul_zero]
  · conv_lhs => rw [← β.sum_repr v]
    exact Finset.sum_congr rfl fun i _ => by rw [hb']

end Fibre

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- The trivialisation of the bundle of functionals is that of the bundle, transposed. -/
theorem symmL_trivializationAt_functionals {x₀ x : X} (hx : x ∈ (trivializationAt F E x₀).baseSet)
    (ℓ : F →L[ℝ] ℝ) :
    (trivializationAt (F →L[ℝ] ℝ) (fun b => E b →L[ℝ] ℝ) x₀).symmL ℝ x ℓ =
      ℓ.comp ((trivializationAt F E x₀).continuousLinearMapAt ℝ x) := by
  set e := trivializationAt F E x₀
  set e' := trivializationAt (F →L[ℝ] ℝ) (fun b => E b →L[ℝ] ℝ) x₀
  have hx' : x ∈ e'.baseSet := ⟨hx, mem_univ _⟩
  have h : (e' ⟨x, ℓ.comp (e.continuousLinearMapAt ℝ x)⟩).2 = ℓ := by
    refine ContinuousLinearMap.ext fun w => ?_
    change (Trivial.trivialization X ℝ).continuousLinearMapAt ℝ x
      (ℓ (e.continuousLinearMapAt ℝ x (e.symmL ℝ x w))) = ℓ w
    rw [Trivial.continuousLinearMapAt_trivialization, e.continuousLinearMapAt_symmL hx]
    rfl
  rw [e'.symmL_apply hx', ← e'.symm_apply_apply_mk hx' (ℓ.comp _), h]

variable [FiniteDimensional ℝ F] [∀ b, ContinuousSMul ℝ (E b)]
  {B : Type} [TopologicalSpace B] {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℂ F']
  {V : B → Type} [∀ b, AddCommGroup (V b)] [∀ b, Module ℂ (V b)] [∀ b, TopologicalSpace (V b)]
  [TopologicalSpace (TotalSpace F' V)] [FiberBundle F' V] [VectorBundle ℂ F' V]

/-- **A family of complex linear maps of the complexifications is continuous at a point as soon as
it is so on the families of vectors `v ⊗ 1`.** -/
theorem continuousAt_complexified {Y : Type*} [TopologicalSpace Y] {y₀ : Y} {g : Y → X} {b : Y → B}
    (φ : ∀ y, Complexified (E (g y)) →ₗ[ℂ] V (b y))
    (hφ : ∀ v : ∀ y, E (g y), ContinuousAt (fun y => (⟨g y, v y⟩ : TotalSpace F E)) y₀ →
      ContinuousAt (fun y => (⟨b y, φ y (realVector (v y))⟩ : TotalSpace F' V)) y₀)
    {c : ∀ y, Complexified (E (g y))} (hc : ContinuousAt (fun y => (⟨g y, c y⟩ :
      TotalSpace (Complexified F) fun x => Complexified (E x))) y₀) :
    ContinuousAt (fun y => (⟨b y, φ y (c y)⟩ : TotalSpace F' V)) y₀ := by
  let β := finBasis ℝ F
  let e := trivializationAt F E (g y₀)
  let t := trivializationAt F' V (b y₀)
  have hy₀ : g y₀ ∈ e.baseSet := mem_baseSet_trivializationAt F E (g y₀)
  obtain ⟨hg, h₀⟩ := (continuousAt_hom_bundle (algebraMap ℝ ℂ) (E₁ := fun b => E b →L[ℝ] ℝ)
    (E₂ := Trivial X ℂ) _).1 hc
  have hu (i) : ContinuousAt (fun y => (⟨g y, e.symm (g y) (β i)⟩ : TotalSpace F E)) y₀ :=
    ContinuousAt.comp (f := fun y => (g y, β i)) (x := y₀)
      (e.continuousOn_symm.continuousAt
        ((e.open_baseSet.prod isOpen_univ).mem_nhds ⟨hy₀, mem_univ _⟩))
      (hg.prodMk continuousAt_const)
  have hb : ContinuousAt b y₀ := by
    have h := hφ (fun y => e.symm (g y) 0) (ContinuousAt.comp (f := fun y => (g y, (0 : F)))
      (x := y₀) (e.continuousOn_symm.continuousAt
        ((e.open_baseSet.prod isOpen_univ).mem_nhds ⟨hy₀, mem_univ _⟩))
      (hg.prodMk continuousAt_const))
    exact ((FiberBundle.continuousAt_totalSpace F' _).1 h).1
  refine (FiberBundle.continuousAt_totalSpace F' _).2 ⟨hb, ?_⟩
  have hw (i) := ((FiberBundle.continuousAt_totalSpace F' _).1 (hφ _ (hu i))).2
  have hc' (i) : ContinuousAt (fun y => ContinuousLinearMap.inCoordinates (F →L[ℝ] ℝ)
      (fun b => E b →L[ℝ] ℝ) ℂ (Trivial X ℂ) (g y₀) (g y) (g y₀) (g y) (c y)
        (β.coord i).toContinuousLinearMap) y₀ :=
    (continuous_eval_const (F := Complexified F)
      (β.coord i).toContinuousLinearMap).continuousAt.comp h₀
  refine ContinuousAt.congr (tendsto_finsetSum Finset.univ fun i _ => (hc' i).smul (hw i)) ?_
  filter_upwards [hg (e.open_baseSet.mem_nhds hy₀),
    hb (t.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F' V (b y₀)))] with y hy hy'
  have hv (v : E (g y)) : v = ∑ i, (β.coord i).toContinuousLinearMap.comp
      (e.continuousLinearMapAt ℝ (g y)) v • e.symmL ℝ (g y) (β i) := by
    conv_lhs => rw [← e.symmL_continuousLinearMapAt (R := ℝ) hy v,
      ← β.sum_repr (e.continuousLinearMapAt ℝ (g y) v), map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul]; rfl
  have ht (u : V (b y)) : (t ⟨b y, u⟩).2 = t.linearMapAt ℂ (b y) u :=
    (congrFun (t.coe_linearMapAt_of_mem (R := ℂ) hy') u).symm
  rw [ht]
  conv_rhs => rw [eq_sum_realVector (fun i => e.symmL ℝ (g y) (β i)) _ hv (c y), map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, ← ht]
  refine congrArg₂ (fun (a : ℂ) (u : F') => a • u) ?_ ?_
  · change (Trivial.trivialization X ℂ).continuousLinearMapAt ℂ (g y)
      (c y ((trivializationAt (F →L[ℝ] ℝ) (fun b => E b →L[ℝ] ℝ) (g y₀)).symmL ℝ (g y) _)) = _
    rw [Trivial.continuousLinearMapAt_trivialization, symmL_trivializationAt_functionals hy]
    rfl
  · rw [e.symmL_apply hy]

/-- **A family of complex linear maps of the complexifications is continuous as soon as its values
on the vectors `v ⊗ 1` are.** -/
theorem continuous_complexified_total {g : X → B} (φ : ∀ x, Complexified (E x) →ₗ[ℂ] V (g x))
    (hφ : Continuous fun p : TotalSpace F E =>
      (⟨g p.proj, φ p.proj (realVector p.2)⟩ : TotalSpace F' V)) :
    Continuous fun p : TotalSpace (Complexified F) (fun x => Complexified (E x)) =>
      (⟨g p.proj, φ p.proj p.2⟩ : TotalSpace F' V) :=
  continuous_iff_continuousAt.2 fun _ => continuousAt_complexified (fun p => φ p.proj)
    (fun _ hv => hφ.continuousAt.comp hv) continuousAt_id

/-- The map of the complexifications on the vectors `v ⊗ 1`. -/
theorem BundleMap.complexified_realVector {X' : Type} [TopologicalSpace X'] {G : Type}
    [NormedAddCommGroup G] [NormedSpace ℝ G] {E' : X' → Type} [∀ b, AddCommGroup (E' b)]
    [∀ b, Module ℝ (E' b)] [∀ b, TopologicalSpace (E' b)] [∀ b, ContinuousSMul ℝ (E' b)]
    [TopologicalSpace (TotalSpace G E')] [FiberBundle G E'] [VectorBundle ℝ G E']
    (Φ : BundleMap ℝ F E G E') (x : X) (v : E x) :
    (BundleMap.complexified Φ).fiberEquiv x (realVector v) = realVector (Φ.fiberEquiv x v) := by
  refine ContinuousLinearMap.ext fun ℓ => ?_
  have h : (BundleMap.fiberL (BundleMap.functionals Φ (RingHom.id ℝ)) x).symm ℓ =
      ℓ.comp (BundleMap.fiberL Φ x : E x →L[ℝ] E' (Φ.baseMap x)) := by
    refine (ContinuousLinearEquiv.symm_apply_eq _).2 (ContinuousLinearMap.ext fun w => ?_)
    rw [BundleMap.fiberL_apply]
    exact congrArg ℓ ((BundleMap.fiberL Φ x).apply_symm_apply w).symm
  change (((BundleMap.fiberL (BundleMap.functionals Φ (RingHom.id ℝ)) x).symm ℓ v : ℝ) : ℂ) =
    ((ℓ (Φ.fiberEquiv x v) : ℝ) : ℂ)
  rw [h, ← BundleMap.fiberL_apply]
  rfl

end ComparisonTheorems.FramingNumber
