/-
The canonical line bundle over infinite complex projective space.
-/
import Canon.AlgebraicTopology.CharacteristicClass.Universal
import Canon.Lemmas.Topology.InfiniteStiefel.Contraction
import Canon.Topology.VectorBundle.Constructions

/-!
# The canonical line bundle over `CP^∞`

`ℂ^∞` is a topological vector space over `ℂ`.  A line on which the coordinate `i` does not vanish
has exactly one vector with coordinate `1` there, and this vector depends continuously on the line.
So the lines of `ℂ^∞` form a complex line bundle over `CP^∞`.

## Main definitions

* `ComplementaryLemmas.canonicalLine`: the canonical line bundle over `CP^∞`, a complex vector bundle with
  fibre `ℂ¹`.
-/

open Bundle Topology RealInfinity
open scoped LinearAlgebra.Projectivization

noncomputable section

namespace ComplementaryLemmas

namespace ComplexInfinity

/-- The coordinates of a vector of `ℂ^∞`. -/
def coordinate (i : ℕ) : ComplexInfinity →ₗ[ℂ] ℂ :=
  Finsupp.lapply i

/-- Two vectors with the same coordinates are equal. -/
theorem ext_coordinate {v w : ComplexInfinity} (h : ∀ i, coordinate i v = coordinate i w) : v = w :=
  Finsupp.ext h

instance isTopologicalAddGroup : IsTopologicalAddGroup ComplexInfinity :=
  topologicalAddGroup_induced ComplexInfinity.realify

/-- Real linear maps out of `ℂ^∞` are continuous. -/
theorem continuous_linearMap {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    [IsTopologicalAddGroup W] [ContinuousSMul ℝ W] (f : ComplexInfinity →ₗ[ℝ] W) :
    Continuous f := by
  have h : (f : ComplexInfinity → W) =
      (f ∘ₗ ComplexInfinity.realify.symm.toLinearMap) ∘ ComplexInfinity.realify := by
    ext v
    simp
  rw [h]
  exact (RealInfinity.continuous_linearMap _).comp continuous_induced_dom

instance continuousSMul_real : ContinuousSMul ℝ ComplexInfinity :=
  continuousSMul_induced ComplexInfinity.realify

instance continuousSMul : ContinuousSMul ℂ ComplexInfinity where
  continuous_smul := by
    let J : ComplexInfinity →ₗ[ℝ] ComplexInfinity :=
      (LinearMap.lsmul ℂ ComplexInfinity Complex.I).restrictScalars ℝ
    have h : (fun p : ℂ × ComplexInfinity => p.1 • p.2) =
        fun p => p.1.re • p.2 + p.1.im • J p.2 := by
      ext1 p
      conv_lhs => rw [← Complex.re_add_im p.1, add_smul, mul_smul]
      rfl
    rw [h]
    exact ((Complex.continuous_re.comp continuous_fst).smul continuous_snd).add
      ((Complex.continuous_im.comp continuous_fst).smul
        ((continuous_linearMap J).comp continuous_snd))

/-- The coordinates are continuous. -/
theorem continuous_coordinate (i : ℕ) : Continuous (coordinate i) :=
  continuous_linearMap ((coordinate i).restrictScalars ℝ)

end ComplexInfinity

/-- The **canonical line bundle** over `CP^∞`: the fibre over a line of `ℂ^∞` is that line. -/
abbrev canonicalLine : ℙ ℂ ComplexInfinity → Type :=
  Projectivization.Tautological ℂ ComplexInfinity

namespace canonicalLine

open ComplementaryLemmas.ComplexInfinity

/-- The model of the fibres, `ℂ¹`. -/
abbrev ComplexLine : Type := EuclideanSpace ℂ (Fin 1)

/-- The vectors of the lines as pairs of a line and a vector of `ℂ^∞`. -/
def inclusion (p : TotalSpace ComplexLine canonicalLine) :
    ℙ ℂ ComplexInfinity × ComplexInfinity :=
  (p.proj, (p.snd : ComplexInfinity))

instance topologicalSpace : TopologicalSpace (TotalSpace ComplexLine canonicalLine) :=
  TopologicalSpace.induced inclusion inferInstance

theorem isInducing_inclusion : IsInducing inclusion :=
  ⟨rfl⟩

theorem continuous_inclusion : Continuous inclusion :=
  isInducing_inclusion.continuous

/-- The vector with coordinate `1` at `i` on a line where that coordinate does not vanish. -/
def unitVector (i : ℕ) (L : ℙ ℂ ComplexInfinity) : ComplexInfinity :=
  (coordinate i L.rep)⁻¹ • L.rep

/-- The lines on which the coordinate `i` does not vanish. -/
def domain (i : ℕ) : Set (ℙ ℂ ComplexInfinity) :=
  {L | coordinate i L.rep ≠ 0}

/-- The chosen vector of a line lies on it. -/
theorem rep_mem (L : ℙ ℂ ComplexInfinity) : L.rep ∈ L.submodule := by
  rw [Projectivization.submodule_eq]
  exact Submodule.mem_span_singleton_self _

theorem unitVector_mem (i : ℕ) (L : ℙ ℂ ComplexInfinity) : unitVector i L ∈ L.submodule :=
  Submodule.smul_mem _ _ (rep_mem L)

/-- Some coordinate does not vanish on a line. -/
theorem exists_mem_domain (L : ℙ ℂ ComplexInfinity) : ∃ i, L ∈ domain i := by
  by_contra! h
  exact L.rep_nonzero (ext_coordinate fun i => (not_not.1 (h i)).trans (map_zero _).symm)

/-- A vector of a line is the multiple of the unit vector by its coordinate. -/
theorem eq_smul_unitVector {i : ℕ} {L : ℙ ℂ ComplexInfinity} (hL : L ∈ domain i)
    {v : ComplexInfinity} (hv : v ∈ L.submodule) : v = coordinate i v • unitVector i L := by
  rw [Projectivization.submodule_eq] at hv
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hv
  rw [unitVector, map_smul, smul_eq_mul, smul_smul, mul_assoc, mul_inv_cancel₀ hL, mul_one]

theorem coordinate_unitVector {i : ℕ} {L : ℙ ℂ ComplexInfinity} (hL : L ∈ domain i) :
    coordinate i (unitVector i L) = 1 := by
  rw [unitVector, map_smul, smul_eq_mul, inv_mul_cancel₀ hL]

/-- The line through a vector. -/
theorem unitVector_mk {i : ℕ} {v : ComplexInfinity} (hv : v ≠ 0)
    (hL : Projectivization.mk ℂ v hv ∈ domain i) :
    unitVector i (Projectivization.mk ℂ v hv) = (coordinate i v)⁻¹ • v := by
  have h := eq_smul_unitVector hL (v := v) (by
    rw [Projectivization.submodule_mk]
    exact Submodule.mem_span_singleton_self _)
  have h0 : coordinate i v ≠ 0 := fun h0 => hv (by rw [h, h0, zero_smul])
  conv_rhs => rw [h]
  rw [map_smul, smul_eq_mul, coordinate_unitVector hL, mul_one, smul_smul, inv_mul_cancel₀ h0,
    one_smul]

theorem mk_mem_domain_iff {i : ℕ} {v : ComplexInfinity} (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ domain i ↔ coordinate i v ≠ 0 := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  show coordinate i (Projectivization.mk ℂ v hv).rep ≠ 0 ↔ _
  rw [← ha, Units.smul_def, map_smul, smul_eq_mul]
  simp

/-- `CP^∞` has the quotient topology of the nonzero vectors. -/
theorem isQuotientMap_mk : IsQuotientMap fun v : {v : ComplexInfinity // v ≠ 0} =>
    Projectivization.mk ℂ v.1 v.2 :=
  isQuotientMap_quot_mk

theorem isOpen_domain (i : ℕ) : IsOpen (domain i) := by
  refine isQuotientMap_mk.isOpen_preimage.1 ?_
  have h : (fun v : {v : ComplexInfinity // v ≠ 0} => Projectivization.mk ℂ v.1 v.2) ⁻¹' domain i =
      {v | coordinate i v.1 ≠ 0} :=
    Set.ext fun v => mk_mem_domain_iff v.2
  rw [h]
  exact isOpen_ne_fun ((continuous_coordinate i).comp continuous_subtype_val) continuous_const

/-- The unit vector depends continuously on the line. -/
theorem continuousOn_unitVector (i : ℕ) : ContinuousOn (unitVector i) (domain i) := by
  refine (isQuotientMap_mk.continuousOn_isOpen_iff (isOpen_domain i)).2 ?_
  have h : ContinuousOn (fun v : {v : ComplexInfinity // v ≠ 0} => (coordinate i v.1)⁻¹ • v.1)
      ((fun v : {v : ComplexInfinity // v ≠ 0} => Projectivization.mk ℂ v.1 v.2) ⁻¹' domain i) :=
    ((((continuous_coordinate i).comp continuous_subtype_val).continuousOn).inv₀
      fun v hv => (mk_mem_domain_iff v.2).1 hv).smul continuous_subtype_val.continuousOn
  exact h.congr fun v hv => unitVector_mk v.2 hv

/-- The chart of the canonical line bundle by the coordinate `i`. -/
def chart (i : ℕ) : Trivialization ComplexLine (π ComplexLine canonicalLine) where
  toFun p := (p.proj, WithLp.toLp 2 fun _ => coordinate i p.2.1)
  invFun q := ⟨q.1, q.2 0 • ⟨unitVector i q.1, unitVector_mem i q.1⟩⟩
  source := π ComplexLine canonicalLine ⁻¹' domain i
  target := domain i ×ˢ Set.univ
  map_source' p hp := ⟨hp, Set.mem_univ _⟩
  map_target' q hq := hq.1
  left_inv' p hp := by
    refine congrArg (TotalSpace.mk p.proj) (Subtype.ext ?_)
    refine Eq.trans ?_ (eq_smul_unitVector hp p.2.2).symm
    simp
  right_inv' q hq := by
    refine Prod.ext rfl (PiLp.ext fun j => ?_)
    have h := coordinate_unitVector hq.1
    fin_cases j
    simp [h]
  open_source := (isOpen_domain i).preimage (continuous_fst.comp continuous_inclusion)
  open_target := (isOpen_domain i).prod isOpen_univ
  continuousOn_toFun := by
    refine Continuous.continuousOn ?_
    refine (continuous_fst.comp continuous_inclusion).prodMk ?_
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ =>
      (continuous_coordinate i).comp (continuous_snd.comp continuous_inclusion))
  continuousOn_invFun := by
    refine isInducing_inclusion.continuousOn_iff.2 ?_
    refine continuous_fst.continuousOn.prodMk ?_
    have h : Continuous fun q : ℙ ℂ ComplexInfinity × ComplexLine => q.2 0 := by fun_prop
    exact h.continuousOn.smul ((continuousOn_unitVector i).comp continuous_fst.continuousOn
      fun q hq => hq.1)
  baseSet := domain i
  open_baseSet := isOpen_domain i
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

instance fiberBundle : FiberBundle ComplexLine canonicalLine where
  totalSpaceMk_isInducing' L := by
    refine (isInducing_inclusion.of_comp_iff (f := TotalSpace.mk L)).1 ?_
    exact (isInducing_prodMkRight L).comp Topology.IsInducing.subtypeVal
  trivializationAtlas' := Set.range chart
  trivializationAt' L := chart (exists_mem_domain L).choose
  mem_baseSet_trivializationAt' L := (exists_mem_domain L).choose_spec
  trivialization_mem_atlas' _ := Set.mem_range_self _

instance isLinear_chart (i : ℕ) : (chart i).IsLinear ℂ where
  linear _ _ := ⟨fun v w => PiLp.ext fun _ => map_add (coordinate i) v.1 w.1,
    fun a v => PiLp.ext fun _ => map_smul (coordinate i) a v.1⟩

instance vectorBundle : VectorBundle ℂ ComplexLine canonicalLine where
  trivialization_linear' := by
    rintro _ ⟨i, rfl⟩
    infer_instance
  continuousOn_coordChange' := by
    rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
    have h : ContinuousOn
        (fun L => coordinate j (unitVector i L) • ContinuousLinearMap.id ℂ ComplexLine)
        ((chart i).baseSet ∩ (chart j).baseSet) :=
      (((continuous_coordinate j).comp_continuousOn (continuousOn_unitVector i)).mono
        Set.inter_subset_left).smul continuousOn_const
    refine h.congr fun L hL => ContinuousLinearMap.ext fun v => ?_
    refine (Trivialization.coordChangeL_apply' (chart i) (chart j) hL v).trans ?_
    refine PiLp.ext fun k => ?_
    rw [Subsingleton.elim k 0]
    exact (map_smul (coordinate j) (v 0) (unitVector i L)).trans (mul_comm _ _)

end canonicalLine

end ComplementaryLemmas
