/-
Tests for the Liouville measure of the Goldman pairing.
-/
import Canon.Goldman.LiouvilleMeasure
import Canon.FockGoncharov.HigherTeichmuller.Hitchin
import Canon.Lemmas.SU2Rep.Invariant
import Canon.Lemmas.WittenVolume.SU2Mass
import Canon.SU2Rep.Irreducible
import Canon.Lemmas.Goldman.Ergodicity.LiouvilleInvariance
import Canon.Lemmas.Goldman.Ergodicity.PairingDensity
import Canon.Lemmas.Goldman.LieGroup.PlaneReflection
import Canon.Lemmas.Goldman.LieGroup.QuaternionSwitch
import Canon.Lemmas.Goldman.Representation.QuaternionFreePair
import Canon.Lemmas.Goldman.Symplectic.CentraliserOpen
import Canon.Lemmas.Goldman.Symplectic.FundamentalChain
import Canon.Lemmas.Goldman.Symplectic.SurfaceGroupIso
import Canon.Lemmas.WittenVolume.LiouvilleExistence
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Tests for `Goldman.IsLiouvilleMeasure`

* The quotient topology: the class map is continuous, and a set of classes is open exactly when
  its preimage is; for a commutative group it is a homeomorphism, and classes of representations
  of `ℤ × ℤ` converge exactly when the values at the generators do.  For `GL₂(ℝ)` it is not
  Hausdorff: the class of the identity is not separated from the class of a shear.
* The space of classes of representations in higher Teichmüller theory is the same space, and the
  classes with a property that conjugation preserves form a subspace of it.
* The central locus: everything for a commutative group; the trivial representation exactly when
  the group is commutative; every surjective representation; the pair `(i, j)` of quaternions,
  whose image is finite; it is open for a compact Lie group.
* The pairing of the torus is alternating, and nondegenerate when `B` is; the density is
  `|ω (τ 0, τ 1)|`.  The density does not see the sign of `B`.
* The torus: for `π = ℤ × ℤ` with its fundamental cycle and the multiplicative group of the reals,
  the classes of the positive representations form the plane of the pairs of logarithms, the
  pairing is `B (1, 1)` times the standard area form, and the Liouville measures are exactly the
  multiple `|B (1, 1)|` of Lebesgue measure transported to the classes and extended by zero.  So
  a Liouville measure exists and is unique here, and the zero measure is none, when
  `B (1, 1) ≠ 0`.  When `B (1, 1) = 0` the pairing is not symplectic and there is none at all.
  There is none either for the chain `[a|a] + [b|b]`, whose pairing is not alternating.
* A pairing that is not zero on coboundaries is not symplectic on `H¹`, and has no Liouville
  measure.
* The trivial group has one representation and no tangent vectors: the measure is a point mass
  one.  On the empty set of representations the only measure is zero.
* Any two Liouville measures are equal, a class with tangent vectors is null, and the irrational
  points of a line, which no countable family of parametrisations covers, have no Liouville
  measure.
* The source's domain: for a closed surface, an invariant inner product, a fundamental cycle and
  the representations with central centraliser in a compact connected group with finite centre,
  there is exactly one Liouville measure, the density does not depend on the cycle, and the
  automorphisms of the fundamental group that keep the fundamental class preserve the measure.
-/

namespace Goldman.LiouvilleMeasureSanity

open MeasureTheory
open CharacterVariety (HomConj)
open scoped Manifold ContDiff ENNReal Topology

noncomputable section

/-! ### The topology and the central locus -/

variable {π G : Type*} [Group π] [Group G]

/-- A set of classes is open exactly when its preimage among representations is. -/
theorem isOpen_homConj_iff [TopologicalSpace G] (s : Set (HomConj π G)) :
    IsOpen[homConjTopology π G] s ↔ IsOpen[homTopology π G] (HomConj.mk ⁻¹' s) :=
  Iff.rfl

/-- The class map is continuous. -/
theorem continuous_mk [TopologicalSpace G] :
    Continuous[homTopology π G, homConjTopology π G] (HomConj.mk (π := π) (G := G)) :=
  continuous_coinduced_rng

/-- A continuous class function gives continuous functions on the classes, one for each element
of `π`: for a matrix group, the trace functions `[φ] ↦ tr φ(γ)`. -/
theorem exists_continuous_classFunction [TopologicalSpace G] {X : Type*} [TopologicalSpace X]
    (f : G → X) (hf : Continuous f) (hconj : ∀ h a : G, f (h * a * h⁻¹) = f a) (γ : π) :
    ∃ F : HomConj π G → X, Continuous[homConjTopology π G, _] F ∧
      ∀ φ : π →* G, F (HomConj.mk φ) = f (φ γ) := by
  refine ⟨Quotient.lift (fun φ : π →* G => f (φ γ)) ?_, ?_, fun _ => rfl⟩
  · rintro φ ψ ⟨h, rfl⟩
    exact (hconj h (φ γ)).symm
  · let : TopologicalSpace (π →* G) := homTopology π G
    exact continuous_coinduced_dom.2 (hf.comp ((continuous_apply γ).comp
      (Topology.IsInducing.induced fun φ : π →* G => (φ : π → G)).continuous))

/-- For a commutative group the central locus is everything. -/
theorem centralLocus_eq_univ {G : Type*} [CommGroup G] :
    centralLocus π G = Set.univ :=
  Set.eq_univ_of_forall fun _ h _ => Subgroup.mem_center_iff.2 fun g => mul_comm g h

/-- The trivial representation has the whole group as centraliser, so it is in the locus exactly
when the group is commutative. -/
theorem one_mem_centralLocus_iff :
    (1 : π →* G) ∈ centralLocus π G ↔ ∀ g h : G, g * h = h * g := by
  constructor
  · intro h g k
    exact Subgroup.mem_center_iff.1 (h k (MonoidHom.ext fun _ => by simp)) g
  · intro hc h _
    exact Subgroup.mem_center_iff.2 fun g => hc g h

/-- A surjective representation is in the locus. -/
theorem mem_centralLocus_of_surjective (φ : π →* G) (hφ : Function.Surjective φ) :
    φ ∈ centralLocus π G := fun h hh => Subgroup.mem_center_iff.2 fun g => by
  obtain ⟨γ, rfl⟩ := hφ g
  have e : h * φ γ * h⁻¹ = φ γ := DFunLike.congr_fun hh γ
  calc φ γ * h = (h * φ γ * h⁻¹) * h := by rw [e]
    _ = h * φ γ := by group

/-- The trivial representation in the permutations of three letters is outside the locus. -/
theorem one_notMem_centralLocus_perm :
    (1 : π →* Equiv.Perm (Fin 3)) ∉ centralLocus π (Equiv.Perm (Fin 3)) := fun h =>
  absurd (one_mem_centralLocus_iff.1 h (Equiv.swap 0 1) (Equiv.swap 1 2)) (by decide)

/-- The pair `(i, j)` of quaternions is in the central locus though its image is finite. -/
theorem pair_mem_centralLocus :
    QuaternionFreePair.pair ∈ centralLocus (FreeGroup (Fin 2)) (Quaternion ℝ)ˣ :=
  QuaternionFreePair.pair_mem_centralLocus

/-- **The source's locus.**  In `SU(2)` the central locus consists of the irreducible
representations, those without an invariant line. -/
theorem centralLocus_su2 {Γ : Type*} [Group Γ]
    (ρ : Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    ρ ∈ centralLocus Γ (Matrix.specialUnitaryGroup (Fin 2) ℂ) ↔ SU2Rep.IsIrreducible ρ := by
  refine Iff.trans ?_ ((SU2Rep.forall_conj_eq_iff_exists_not_commute ρ).trans
    (SU2Rep.forall_invariant_iff_exists_not_commute ρ).symm)
  exact forall_congr' fun h => imp_congr DFunLike.ext_iff SU2Rep.mem_center_su2_iff

/-- For a compact Lie group the locus is open. -/
theorem isOpen_centralLocus_manifold {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace G] [ChartedSpace E G] [Group G]
    [LieGroup 𝓘(ℝ, E) ∞ G] [T2Space G] [CompactSpace G] {π : Type} [Group π] :
    IsOpen[homTopology π G] (centralLocus π G) :=
  isOpen_centralLocus_of_compact (E := E) π

/-- For a commutative group a class is one representation and the class map is a homeomorphism. -/
theorem isHomeomorph_mk {G : Type*} [CommGroup G] [TopologicalSpace G] :
    @IsHomeomorph _ _ (homTopology π G) (homConjTopology π G) (HomConj.mk (π := π) (G := G)) := by
  let : TopologicalSpace (π →* G) := homTopology π G
  let : TopologicalSpace (HomConj π G) := homConjTopology π G
  have hinj : Function.Injective (HomConj.mk (π := π) (G := G)) := fun φ ψ h => by
    obtain ⟨g, hg⟩ := Quotient.exact h
    rw [hg]
    exact MonoidHom.ext fun γ => by simp
  refine ⟨continuous_coinduced_rng, fun s hs => ?_, hinj, Quotient.mk_surjective⟩
  show IsOpen (HomConj.mk ⁻¹' (HomConj.mk '' s))
  rwa [Set.preimage_image_eq _ hinj]

/-- The shear `(x, y) ↦ (x + t y, y)` as an invertible matrix. -/
def shear (t : ℝ) : (Matrix (Fin 2) (Fin 2) ℝ)ˣ :=
  ⟨!![1, t; 0, 1], !![1, -t; 0, 1], by ext i j; fin_cases i <;> fin_cases j <;> simp,
    by ext i j; fin_cases i <;> fin_cases j <;> simp⟩

/-- The quotient is not Hausdorff, as Goldman notes. -/
theorem homConjTopology_not_separated :
    ∃ φ ψ : Multiplicative ℤ →* (Matrix (Fin 2) (Fin 2) ℝ)ˣ,
      HomConj.mk φ ≠ HomConj.mk ψ ∧
        ∀ s, IsOpen[homConjTopology _ _] s → HomConj.mk φ ∈ s → HomConj.mk ψ ∈ s := by
  refine ⟨zpowersHom _ (shear 0), zpowersHom _ (shear 1), fun h => ?_, fun s hs h0 => ?_⟩
  · obtain ⟨g, hg⟩ := Quotient.exact h
    have h1 := DFunLike.congr_fun hg (Multiplicative.ofAdd 1)
    have h2 : shear 0 = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [shear]
    simp [h2] at h1
    have := congrArg (fun u : (Matrix (Fin 2) (Fin 2) ℝ)ˣ => (u : Matrix (Fin 2) (Fin 2) ℝ) 0 1) h1
    simp [shear] at this
  · let : TopologicalSpace (Multiplicative ℤ →* (Matrix (Fin 2) (Fin 2) ℝ)ˣ) :=
      homTopology _ _
    have hc : Continuous fun t : ℝ => zpowersHom _ (shear t) := by
      refine continuous_induced_rng.2 (continuous_pi fun n => ?_)
      have hs : Continuous shear := Units.continuous_iff.2
        ⟨by change Continuous fun t : ℝ => !![1, t; 0, 1]; fun_prop,
         by change Continuous fun t : ℝ => !![1, -t; 0, 1]; fun_prop⟩
      exact hs.zpow (Multiplicative.toAdd n)
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (hc.isOpen_preimage _ hs) 0 h0
    have hmem := hb (show (ε / 2) ∈ Metric.ball (0 : ℝ) ε by
      simp [abs_of_pos hε]; linarith)
    have he : HomConj.mk (zpowersHom _ (shear 1)) = HomConj.mk (zpowersHom _ (shear (ε / 2))) := by
      refine Quotient.sound ⟨⟨!![ε / 2, 0; 0, 1], !![(ε / 2)⁻¹, 0; 0, 1],
        by ext i j; fin_cases i <;> fin_cases j <;> simp [hε.ne'],
        by ext i j; fin_cases i <;> fin_cases j <;> simp [hε.ne']⟩, ?_⟩
      refine MonoidHom.ext_mint ?_
      ext i j
      fin_cases i <;> fin_cases j <;> simp [shear, hε.ne']
    rw [he]
    exact hmem

/-! ### The spaces of classes of Fock and Goncharov -/

section ConjClassSpace

open FockGoncharov (ConjClassSpace RepSubspace conjClass instTopologicalSpaceConjClassSpace)

/-- The class of a homomorphism with the property `P`, among the classes of all. -/
noncomputable def ofConjClassSpace [TopologicalSpace G] (P : (π →* G) → Prop) :
    ConjClassSpace P → HomConj π G :=
  Quotient.lift (s := FockGoncharov.conjSetoid P) (fun f => HomConj.mk f.2.choose)
    fun f f' ⟨g, hg⟩ => Quotient.sound ⟨g, MonoidHom.ext fun γ => by
      have h := congrFun f.2.choose_spec.2 γ
      have h' := congrFun f'.2.choose_spec.2 γ
      simp only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.toMonoidHom_eq_coe,
        MonoidHom.coe_coe, MulAut.conj_apply, h, h', hg γ]⟩

theorem ofConjClassSpace_conjClass [TopologicalSpace G] {P : (π →* G) → Prop} {φ : π →* G}
    (h : P φ) : ofConjClassSpace P (conjClass φ h) = HomConj.mk φ :=
  congrArg HomConj.mk <| DFunLike.coe_injective
    (show ∃ ρ : π →* G, P ρ ∧ ⇑ρ = φ from ⟨φ, h, rfl⟩).choose_spec.2

theorem exists_conjClass_eq [TopologicalSpace G] {P : (π →* G) → Prop} (c : ConjClassSpace P) :
    ∃ (φ : π →* G) (h : P φ), conjClass φ h = c := by
  obtain ⟨⟨_, φ, h, rfl⟩, rfl⟩ := Quotient.exists_rep (s := FockGoncharov.conjSetoid P) c
  exact ⟨φ, h, rfl⟩

theorem ofConjClassSpace_injective [TopologicalSpace G] (P : (π →* G) → Prop) :
    Function.Injective (ofConjClassSpace P) := fun c c' h => by
  obtain ⟨φ, hφ, rfl⟩ := exists_conjClass_eq c
  obtain ⟨ψ, hψ, rfl⟩ := exists_conjClass_eq c'
  rw [ofConjClassSpace_conjClass, ofConjClassSpace_conjClass] at h
  obtain ⟨g, hg⟩ := Quotient.exact h
  exact Quotient.sound ⟨g, fun γ => by simp [hg]⟩

theorem continuous_ofConjClassSpace [TopologicalSpace G] (P : (π →* G) → Prop) :
    Continuous[instTopologicalSpaceConjClassSpace P, homConjTopology π G]
      (ofConjClassSpace P) := by
  let : TopologicalSpace (π →* G) := homTopology π G
  let : TopologicalSpace (HomConj π G) := homConjTopology π G
  refine continuous_coinduced_dom.2 (continuous_coinduced_rng.comp (continuous_induced_rng.2 ?_) :
    Continuous fun f : RepSubspace P => HomConj.mk f.2.choose)
  exact continuous_subtype_val.congr fun f => f.2.choose_spec.2.symm

/-- **The space of classes of higher Teichmüller theory.**  The space of the classes of all
representations of Fock and Goncharov is the same space. -/
theorem exists_isHomeomorph_conjClassSpace [TopologicalSpace G] :
    ∃ e : ConjClassSpace (fun _ : π →* G => True) → HomConj π G,
      @IsHomeomorph _ _ (instTopologicalSpaceConjClassSpace _) (homConjTopology π G) e ∧
      ∀ φ : π →* G, e (conjClass φ trivial) = HomConj.mk φ := by
  let : TopologicalSpace (π →* G) := homTopology π G
  let : TopologicalSpace (HomConj π G) := homConjTopology π G
  refine ⟨ofConjClassSpace _, ⟨continuous_ofConjClassSpace _, fun U hU => ?_,
    ofConjClassSpace_injective _, fun c => ?_⟩, fun φ => ofConjClassSpace_conjClass trivial⟩
  · have hc : Continuous fun φ : π →* G => conjClass φ trivial :=
      continuous_coinduced_rng.comp (continuous_induced_dom.subtype_mk _)
    show IsOpen (HomConj.mk ⁻¹' (ofConjClassSpace _ '' U))
    refine (congrArg IsOpen (Set.ext fun φ => ?_)).mp (hU.preimage hc)
    refine ⟨fun h => ⟨_, h, ofConjClassSpace_conjClass trivial⟩, fun ⟨c, h, e⟩ => ?_⟩
    obtain rfl := ofConjClassSpace_injective _ (e.trans (ofConjClassSpace_conjClass trivial).symm)
    exact h
  · obtain ⟨φ, rfl⟩ := Quotient.exists_rep c
    exact ⟨conjClass φ trivial, ofConjClassSpace_conjClass trivial⟩

/-- The classes of the representations with a property that conjugation preserves, such as the
reductive ones among which the Hitchin component lies, form a subspace. -/
theorem exists_isEmbedding_conjClassSpace [TopologicalSpace G] [IsTopologicalGroup G]
    (P : (π →* G) → Prop) (hP : ∀ φ g, P φ → P ((MulAut.conj g).toMonoidHom.comp φ)) :
    ∃ e : ConjClassSpace P → HomConj π G,
      @Topology.IsEmbedding _ _ (instTopologicalSpaceConjClassSpace P) (homConjTopology π G) e ∧
      (∀ φ (h : P φ), e (conjClass φ h) = HomConj.mk φ) ∧
      Set.range e = HomConj.mk '' {φ | P φ} := by
  let : TopologicalSpace (π →* G) := homTopology π G
  let : TopologicalSpace (HomConj π G) := homConjTopology π G
  refine ⟨ofConjClassSpace P, ⟨⟨le_antisymm (continuous_ofConjClassSpace P).le_induced ?_⟩,
    ofConjClassSpace_injective P⟩, fun _ h => ofConjClassSpace_conjClass h, ?_⟩
  · intro U hU
    obtain ⟨W, hW, hWU⟩ := isOpen_induced_iff.1
      (show IsOpen (Quotient.mk (FockGoncharov.conjSetoid P) ⁻¹' U) from hU)
    refine isOpen_induced_iff.2 ⟨HomConj.mk '' {φ | ⇑φ ∈ W}, ?_, ?_⟩
    · have h : HomConj.mk ⁻¹' (HomConj.mk '' {φ : π →* G | ⇑φ ∈ W}) =
          ⋃ g : G, {φ | ⇑((MulAut.conj g).toMonoidHom.comp φ) ∈ W} := by
        ext φ
        refine ⟨fun ⟨ψ, hψ, e⟩ => ?_, fun h => ?_⟩
        · obtain ⟨g, rfl⟩ : ∃ g : G, ψ = (MulAut.conj g).toMonoidHom.comp φ :=
            Quotient.exact e.symm
          exact Set.mem_iUnion.2 ⟨g, hψ⟩
        · obtain ⟨g, hg⟩ := Set.mem_iUnion.1 h
          exact ⟨_, hg, (Quotient.sound (s := CharacterVariety.homConjSetoid π G) ⟨g, rfl⟩).symm⟩
      show IsOpen (HomConj.mk ⁻¹' (HomConj.mk '' {φ : π →* G | ⇑φ ∈ W}))
      refine h ▸ isOpen_iUnion fun g => hW.preimage (continuous_pi fun γ => ?_)
      exact (IsTopologicalGroup.continuous_conj g).comp
        ((continuous_apply γ).comp continuous_induced_dom)
    · ext c
      obtain ⟨φ, h, rfl⟩ := exists_conjClass_eq c
      rw [Set.mem_preimage, ofConjClassSpace_conjClass]
      constructor
      · rintro ⟨ψ, hψ, e⟩
        obtain ⟨g, rfl⟩ := Quotient.exact e.symm
        have h' : conjClass φ h = conjClass _ (hP φ g h) := Quotient.sound ⟨g, fun _ => rfl⟩
        rw [h']
        exact (hWU ▸ hψ :
          (⟨_, _, hP φ g h, rfl⟩ : RepSubspace P) ∈ Quotient.mk (FockGoncharov.conjSetoid P) ⁻¹' U)
      · intro hc
        exact ⟨φ, (hWU ▸ hc : (⟨φ, φ, h, rfl⟩ : RepSubspace P) ∈ Subtype.val ⁻¹' W), rfl⟩
  · ext c
    constructor
    · rintro ⟨c, rfl⟩
      obtain ⟨φ, h, rfl⟩ := exists_conjClass_eq c
      exact ⟨φ, h, (ofConjClassSpace_conjClass h).symm⟩
    · rintro ⟨φ, h, rfl⟩
      exact ⟨_, ofConjClassSpace_conjClass h⟩

end ConjClassSpace

/-! ### The torus and the multiplicative group of the reals -/

/-- The group `ℤ × ℤ`, written multiplicatively. -/
abbrev Z2 : Type := Multiplicative (ℤ × ℤ)

/-- The first generator. -/
def genA : Z2 := Multiplicative.ofAdd (1, 0)

/-- The second generator. -/
def genB : Z2 := Multiplicative.ofAdd (0, 1)

/-- The fundamental cycle `[a|b] - [b|a]` of the torus. -/
def torusCycle : Z2 × Z2 →₀ ℤ := Finsupp.single (genA, genB) 1 - Finsupp.single (genB, genA) 1

/-- The plane of parameters. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The additive function `(m, n) ↦ m x + n y`. -/
def lin (x y : ℝ) (γ : Z2) : ℝ := (γ.toAdd.1 : ℝ) * x + (γ.toAdd.2 : ℝ) * y

/-- The positive representation with logarithms `x 0`, `x 1` on the generators. -/
def expRep (x : Plane) : Z2 →* ℝˣ where
  toFun γ := Units.mk0 (Real.exp (lin (x 0) (x 1) γ)) (Real.exp_ne_zero _)
  map_one' := by ext; simp [lin]
  map_mul' γ δ := by
    ext
    simp only [Units.val_mk0, Units.val_mul, ← Real.exp_add]
    congr 1
    simp [lin]
    ring

/-- The positive representations. -/
def positive : Set (Z2 →* ℝˣ) := {φ | ∀ γ, 0 < ((φ γ : ℝˣ) : ℝ)}

/-- The logarithms of the values at the generators. -/
def logs (φ : Z2 →* ℝˣ) : Plane :=
  WithLp.toLp 2 ![Real.log ((φ genA : ℝˣ) : ℝ), Real.log ((φ genB : ℝˣ) : ℝ)]

/-- The positive representations are the exponentials. -/
theorem expRep_logs {φ : Z2 →* ℝˣ} (hφ : φ ∈ positive) : expRep (logs φ) = φ := by
  refine MonoidHom.ext fun γ => Units.ext ?_
  have hg : γ = genA ^ γ.toAdd.1 * genB ^ γ.toAdd.2 := by
    apply Multiplicative.toAdd.injective
    ext <;> simp [genA, genB]
  have h : ((φ γ : ℝˣ) : ℝ) =
      ((φ genA : ℝˣ) : ℝ) ^ γ.toAdd.1 * ((φ genB : ℝˣ) : ℝ) ^ γ.toAdd.2 := by
    conv_lhs => rw [hg]
    simp
  rw [h]
  simp only [expRep, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk0, lin, logs]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← Real.log_zpow, ← Real.log_zpow, ← Real.log_mul (zpow_ne_zero _ (hφ genA).ne')
    (zpow_ne_zero _ (hφ genB).ne'), Real.exp_log (mul_pos (zpow_pos (hφ genA) _)
    (zpow_pos (hφ genB) _))]

/-- The exponentials are positive. -/
theorem expRep_mem (x : Plane) : expRep x ∈ positive := fun _ => Real.exp_pos _

/-- The logarithms of an exponential. -/
theorem logs_expRep (x : Plane) : logs (expRep x) = x := by
  ext i
  fin_cases i <;> simp [logs, expRep, lin, genA, genB]

/-- Conjugation is trivial, so a class is one representation. -/
theorem conj_comp_eq (g : ℝˣ) (φ : Z2 →* ℝˣ) : (MulAut.conj g).toMonoidHom.comp φ = φ :=
  MonoidHom.ext fun γ => by simp

/-- The logarithms of a class. -/
def classLogs : HomConj Z2 ℝˣ → Plane :=
  Quotient.lift logs fun φ ψ ⟨g, h⟩ => by rw [h, conj_comp_eq]

/-- The class of an exponential. -/
def classOf (x : Plane) : HomConj Z2 ℝˣ := HomConj.mk (expRep x)

theorem classLogs_classOf (x : Plane) : classLogs (classOf x) = x := logs_expRep x

theorem classOf_injective : Function.Injective classOf :=
  Function.LeftInverse.injective classLogs_classOf

theorem range_classOf : Set.range classOf = HomConj.mk '' positive := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, expRep_mem x, rfl⟩
  · rintro ⟨φ, hφ, rfl⟩
    exact ⟨logs φ, by rw [classOf, expRep_logs hφ]⟩

local instance : TopologicalSpace (Z2 →* ℝˣ) := homTopology Z2 ℝˣ

local instance : TopologicalSpace (HomConj Z2 ℝˣ) := homConjTopology Z2 ℝˣ

local instance : MeasurableSpace (HomConj Z2 ℝˣ) := borel _

local instance : BorelSpace (HomConj Z2 ℝˣ) := ⟨rfl⟩

theorem continuous_value (γ : Z2) : Continuous fun φ : Z2 →* ℝˣ => ((φ γ : ℝˣ) : ℝ) :=
  Units.continuous_val.comp ((continuous_apply γ).comp continuous_induced_dom)

theorem continuous_classOf : Continuous classOf := by
  refine continuous_coinduced_rng.comp ?_
  refine continuous_induced_rng.2 (continuous_pi fun γ => ?_)
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · show Continuous fun x : Plane => Real.exp (lin (x 0) (x 1) γ)
    unfold lin
    fun_prop
  · show Continuous fun x : Plane => (Real.exp (lin (x 0) (x 1) γ))⁻¹
    unfold lin
    exact Continuous.inv₀ (by fun_prop) fun x => Real.exp_ne_zero _

/-- The value at `γ` of a class. -/
def classVal (γ : Z2) : HomConj Z2 ℝˣ → ℝ :=
  Quotient.lift (fun φ => ((φ γ : ℝˣ) : ℝ)) fun φ ψ ⟨g, h⟩ => by rw [h, conj_comp_eq]

theorem continuous_classVal (γ : Z2) : Continuous (classVal γ) :=
  continuous_coinduced_dom.2 (continuous_value γ)

theorem measurable_classLogs : Measurable classLogs := by
  have he : classLogs = fun y =>
      WithLp.toLp 2 ![Real.log (classVal genA y), Real.log (classVal genB y)] := by
    funext y
    induction y using Quotient.inductionOn
    rfl
  rw [he]
  refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_lambda _ fun i => ?_)
  fin_cases i
  · exact Real.measurable_log.comp (continuous_classVal genA).measurable
  · exact Real.measurable_log.comp (continuous_classVal genB).measurable

theorem measurableSet_range_classOf : MeasurableSet (Set.range classOf) := by
  have h : Set.range classOf = ⋂ γ : Z2, {y | 0 < classVal γ y} := by
    rw [range_classOf]
    ext y
    induction y using Quotient.inductionOn with
    | _ φ =>
      constructor
      · rintro ⟨ψ, hψ, h⟩
        obtain ⟨g, hg⟩ := Quotient.exact h
        rw [conj_comp_eq] at hg
        subst hg
        exact Set.mem_iInter.2 fun γ => hψ γ
      · intro h
        exact ⟨φ, fun γ => Set.mem_iInter.1 h γ, rfl⟩
  rw [h]
  have : Countable Z2 := inferInstanceAs (Countable (ℤ × ℤ))
  exact MeasurableSet.iInter fun γ =>
    (isOpen_lt continuous_const (continuous_classVal γ)).measurableSet

theorem measurableSet_image_classOf {S : Set Plane} (hS : MeasurableSet S) :
    MeasurableSet (classOf '' S) := by
  have h : classOf '' S = Set.range classOf ∩ classLogs ⁻¹' S := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, rfl⟩, by rwa [Set.mem_preimage, classLogs_classOf]⟩
    · rintro ⟨⟨x, rfl⟩, hx⟩
      exact ⟨x, by rwa [Set.mem_preimage, classLogs_classOf] at hx, rfl⟩
  rw [h]
  exact measurableSet_range_classOf.inter (measurable_classLogs hS)

/-- Classes of representations of `ℤ × ℤ` in a commutative group converge exactly when their
values at the two generators do. -/
theorem tendsto_mk_iff_generators {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] {ι : Type*} {l : Filter ι} (φ : ι → (Z2 →* G)) (ψ : Z2 →* G) :
    Filter.Tendsto (fun i => HomConj.mk (φ i)) l (@nhds _ (homConjTopology Z2 G) (HomConj.mk ψ)) ↔
      Filter.Tendsto (fun i => φ i genA) l (𝓝 (ψ genA)) ∧
        Filter.Tendsto (fun i => φ i genB) l (𝓝 (ψ genB)) := by
  let : TopologicalSpace (Z2 →* G) := homTopology Z2 G
  let : TopologicalSpace (HomConj Z2 G) := homConjTopology Z2 G
  have hh := isHomeomorph_mk (π := Z2) (G := G)
  rw [show (fun i => HomConj.mk (φ i)) = HomConj.mk ∘ φ from rfl,
    ← hh.isEmbedding.tendsto_nhds_iff, Topology.IsInducing.tendsto_nhds_iff (f := φ) ⟨rfl⟩,
    tendsto_pi_nhds]
  refine ⟨fun h => ⟨h genA, h genB⟩, fun h γ => ?_⟩
  have hg : γ = genA ^ γ.toAdd.1 * genB ^ γ.toAdd.2 := by
    apply Multiplicative.toAdd.injective
    ext <;> simp [genA, genB]
  rw [hg]
  simp only [Function.comp_apply, map_mul, map_zpow]
  exact (((continuous_zpow _).tendsto _).comp h.1).mul (((continuous_zpow _).tendsto _).comp h.2)

/-- The adjoint action of the commutative group is trivial. -/
theorem ad_eq (g : ℝˣ) (v : GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ) :
    LieGroup.adRepresentation 𝓘(ℝ, ℝ) ℝˣ g v = v := by
  show mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x : ℝˣ => g * x * g⁻¹) 1 v = v
  rw [show (fun x : ℝˣ => g * x * g⁻¹) = id from funext fun x => by simp, mfderiv_id]
  rfl

/-- The tangent dimension at every representation is two. -/
theorem finrank_h1 (φ : Z2 →* ℝˣ) : Module.finrank ℝ (groupCohomology.H1
    (Rep.of ((LieGroup.adRepresentation 𝓘(ℝ, ℝ) ℝˣ).comp φ))) = 2 := by
  let A : Rep ℝ Z2 := Rep.of ((LieGroup.adRepresentation 𝓘(ℝ, ℝ) ℝˣ).comp φ)
  have : A.ρ.IsTrivial := ⟨fun g => LinearMap.ext fun v => ad_eq (φ g) v⟩
  let e : (Additive Z2 →+ ℝ) ≃ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun f => (f (Additive.ofMul genA), f (Additive.ofMul genB))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun v => AddMonoidHom.mk' (fun a => lin v.1 v.2 (Additive.toMul a)) fun a b => by
        simp [lin]
        ring
      left_inv := fun f => AddMonoidHom.ext fun a => by
        have ha : a = (Additive.toMul a).toAdd.1 • Additive.ofMul genA +
            (Additive.toMul a).toAdd.2 • Additive.ofMul genB := by
          apply Additive.toMul.injective
          apply Multiplicative.toAdd.injective
          ext <;> simp [genA, genB]
        conv_rhs => rw [ha]
        simp [lin, zsmul_eq_mul]
      right_inv := fun v => by ext <;> simp [lin, genA, genB] }
  exact ((groupCohomology.H1IsoOfIsTrivial A).toLinearEquiv.trans e).finrank_eq.trans (by simp)

variable (B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ))

/-- The value of the form on the unit vectors. -/
def unitValue : ℝ := B (1 : ℝ) (1 : ℝ)

theorem bilin_apply (s t : ℝ) :
    (show LinearMap.BilinForm ℝ ℝ from B) s t = s * t * unitValue B := by
  let B' : LinearMap.BilinForm ℝ ℝ := B
  show B' s t = s * t * B' 1 1
  calc B' s t = B' (s • (1 : ℝ)) (t • (1 : ℝ)) := by simp
    _ = s * t * B' 1 1 := by
      rw [map_smul B', LinearMap.smul_apply, map_smul (B' 1), smul_eq_mul, smul_eq_mul]
      ring

/-- An element of the Lie algebra of the units as a real number. -/
def re (v : GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ) : ℝ := v

/-- The pairing of the torus cycle on two cochains. -/
theorem cupPairing_torus (φ : Z2 →* ℝˣ) (u v : Z2 → GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ) :
    cupPairing 𝓘(ℝ, ℝ) B φ torusCycle u v =
      (re (u genA) * re (v genB) - re (u genB) * re (v genA)) * unitValue B := by
  rw [cupPairing, torusCycle, Finsupp.sum_sub_index fun _ _ _ => sub_smul _ _ _,
    Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), one_smul, one_smul,
    ad_eq, ad_eq]
  show (show LinearMap.BilinForm ℝ ℝ from B) (re (u genA)) (re (v genB)) -
    (show LinearMap.BilinForm ℝ ℝ from B) (re (u genB)) (re (v genA)) = _
  rw [bilin_apply, bilin_apply]
  ring

/-- The pairing of the torus is alternating. -/
theorem cupPairing_torus_self (φ : Z2 →* ℝˣ) (u : Z2 → GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ) :
    cupPairing 𝓘(ℝ, ℝ) B φ torusCycle u u = 0 := by
  rw [cupPairing_torus]
  ring

/-- The pairing of the torus is nondegenerate on cocycles when the form is: only `0` pairs to zero
with every cocycle. -/
theorem cupPairing_torus_nondegenerate (hB : unitValue B ≠ 0) (φ : Z2 →* ℝˣ)
    (u : Z2 → GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ)
    (hu : ∀ γ δ, re (u (γ * δ)) = re (u γ) + re (u δ))
    (h : ∀ v : Z2 → GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ,
      (∀ γ δ, re (v (γ * δ)) = re (v γ) + re (v δ)) →
        cupPairing 𝓘(ℝ, ℝ) B φ torusCycle u v = 0) :
    ∀ γ, re (u γ) = 0 := by
  have hlin : ∀ a b : ℝ, ∀ γ δ : Z2, lin a b (γ * δ) = lin a b γ + lin a b δ := fun a b γ δ => by
    simp [lin]
    ring
  have ha := (cupPairing_torus B φ u fun γ => lin 0 1 γ).symm.trans (h _ (hlin 0 1))
  have hb := (cupPairing_torus B φ u fun γ => lin 1 0 γ).symm.trans (h _ (hlin 1 0))
  rw [show re (lin 0 1 genA) = 0 by simp [re, lin, genA],
    show re (lin 0 1 genB) = 1 by simp [re, lin, genB]] at ha
  rw [show re (lin 1 0 genA) = 1 by simp [re, lin, genA],
    show re (lin 1 0 genB) = 0 by simp [re, lin, genB]] at hb
  simp [hB] at ha hb
  let f : Additive Z2 →+ ℝ := AddMonoidHom.mk' (fun a => re (u (Additive.toMul a))) fun a b => hu _ _
  intro γ
  have hg : γ = genA ^ γ.toAdd.1 * genB ^ γ.toAdd.2 := by
    apply Multiplicative.toAdd.injective
    ext <;> simp [genA, genB]
  show f (Additive.ofMul γ) = 0
  rw [hg, ofMul_mul, ofMul_zpow, ofMul_zpow, map_add, map_zsmul, map_zsmul,
    show f (Additive.ofMul genA) = 0 from ha, show f (Additive.ofMul genB) = 0 from hb]
  simp

/-- The pairing of the torus is symplectic on first cohomology when the form is not zero. -/
theorem isSymplecticPairingAt_torus (hB : unitValue B ≠ 0) (φ : Z2 →* ℝˣ) :
    IsSymplecticPairingAt 𝓘(ℝ, ℝ) B torusCycle φ := by
  intro u
  have hadd : ∀ w : groupCohomology.cocycles₁
      (Rep.of ((LieGroup.adRepresentation 𝓘(ℝ, ℝ) ℝˣ).comp φ)),
      ∀ γ δ, re (w (γ * δ)) = re (w γ) + re (w δ) := fun w γ δ =>
    (((groupCohomology.mem_cocycles₁_iff _).1 w.2 γ δ).trans
      (congrArg (· + w γ) (ad_eq (φ γ) (w δ)))).trans (add_comm _ _)
  refine ⟨cupPairing_torus_self B φ u, fun h => ⟨0, fun γ => ?_⟩, ?_⟩
  · have h0 := cupPairing_torus_nondegenerate B hB φ u (hadd u) (fun v hv => h
      ⟨v, (groupCohomology.mem_cocycles₁_iff _).2 fun γ δ => (hv γ δ).trans
        ((add_comm _ _).trans (congrArg (· + v γ) (ad_eq (φ γ) (v δ)).symm))⟩) γ
    rw [map_zero, sub_zero]
    exact h0
  · rintro ⟨X, hX⟩ v
    have h0 : ∀ γ, re (u γ) = 0 := fun γ => by
      rw [hX γ, ad_eq, sub_self]
      rfl
    rw [cupPairing_torus, h0, h0]
    ring

/-- For a form with `B (1, 1) = 0` the pairing is not symplectic: it has no Liouville measure. -/
theorem not_isLiouvilleMeasure_of_degenerate (hB : unitValue B = 0)
    (ν : Measure (HomConj Z2 ℝˣ)) :
    ¬ IsLiouvilleMeasure 𝓘(ℝ, ℝ) B torusCycle positive ν := fun h => by
  let w : Z2 → GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ := fun γ => lin 1 0 γ
  have hw : w ∈ groupCohomology.cocycles₁
      (Rep.of ((LieGroup.adRepresentation 𝓘(ℝ, ℝ) ℝˣ).comp (expRep 0))) :=
    (groupCohomology.mem_cocycles₁_iff _).2 fun γ δ => by
      refine Eq.trans ?_ (congrArg (· + w γ) (ad_eq _ (w δ)).symm)
      show lin 1 0 (γ * δ) = lin 1 0 δ + lin 1 0 γ
      simp [lin]
      ring
  obtain ⟨X, hX⟩ := ((h.1 _ (expRep_mem 0) ⟨w, hw⟩).2).1 fun v => by
    rw [cupPairing_torus, hB, mul_zero]
  have h1 := (hX genA).trans (by rw [ad_eq, sub_self])
  exact one_ne_zero (α := ℝ) (Eq.trans (show (1 : ℝ) = lin 1 0 genA by simp [lin, genA]) h1)

/-- The chain `[a|a] + [b|b]`, which is no cycle. -/
def squares : Z2 × Z2 →₀ ℤ := Finsupp.single (genA, genA) 1 + Finsupp.single (genB, genB) 1

/-- The chain `[a|a] + [b|b]` pairs `u` and `v` to `B (1, 1)` times `u(a) v(a) + u(b) v(b)`.  This
is nondegenerate but not alternating, so the pairing is not symplectic and has no Liouville
measure. -/
theorem not_isSymplecticPairingAt_squares (hB : unitValue B ≠ 0) :
    (∀ φ : Z2 →* ℝˣ, ¬ IsSymplecticPairingAt 𝓘(ℝ, ℝ) B squares φ) ∧
      ∀ ν : Measure (HomConj Z2 ℝˣ), ¬ IsLiouvilleMeasure 𝓘(ℝ, ℝ) B squares positive ν := by
  have h (φ : Z2 →* ℝˣ) : ¬ IsSymplecticPairingAt 𝓘(ℝ, ℝ) B squares φ := fun h => by
    let w : Z2 → GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ := fun γ => lin 1 0 γ
    have hw : w ∈ groupCohomology.cocycles₁
        (Rep.of ((LieGroup.adRepresentation 𝓘(ℝ, ℝ) ℝˣ).comp φ)) :=
      (groupCohomology.mem_cocycles₁_iff _).2 fun γ δ => by
        refine Eq.trans ?_ (congrArg (· + w γ) (ad_eq _ (w δ)).symm)
        show lin 1 0 (γ * δ) = lin 1 0 δ + lin 1 0 γ
        simp [lin]
        ring
    refine hB ?_
    have h₁ := (h ⟨w, hw⟩).1
    rw [cupPairing, squares, Finsupp.sum_add_index' (by simp) fun _ _ _ => add_smul _ _ _,
      Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), one_smul, one_smul,
      ad_eq, ad_eq] at h₁
    have h₂ : (show LinearMap.BilinForm ℝ ℝ from B) (lin 1 0 genA) (lin 1 0 genA) +
      (show LinearMap.BilinForm ℝ ℝ from B) (lin 1 0 genB) (lin 1 0 genB) = 0 := h₁
    rw [bilin_apply, bilin_apply] at h₂
    simpa [lin, genA, genB] using h₂
  exact ⟨h, fun ν hν => h _ (hν.1 _ (expRep_mem 0))⟩

/-- **The pairing descends to cohomology.**  The group `{1, -1}` acts on the plane by complex
conjugation; for an alternating form and the chain `[-1|-1]`, which is no cycle, the pairing is
alternating on cocycles and every cocycle is a coboundary, but coboundaries do not pair to zero.  So
the pairing is not symplectic on `H¹`, and no set with this representation has a Liouville
measure. -/
theorem not_isSymplecticPairingAt_reflection :
    ¬ IsSymplecticPairingAt 𝓘(ℝ, ℂ →L[ℝ] ℂ) PlaneReflection.form
        (Finsupp.single ((-1 : ℤˣ), (-1 : ℤˣ)) 1) PlaneReflection.rep ∧
      ∀ U, PlaneReflection.rep ∈ U → ∀ ν, ¬ IsLiouvilleMeasure 𝓘(ℝ, ℂ →L[ℝ] ℂ)
        PlaneReflection.form (Finsupp.single ((-1 : ℤˣ), (-1 : ℤˣ)) 1) U ν := by
  have h : ¬ IsSymplecticPairingAt 𝓘(ℝ, ℂ →L[ℝ] ℂ) PlaneReflection.form
      (Finsupp.single ((-1 : ℤˣ), (-1 : ℤˣ)) 1) PlaneReflection.rep := fun h => by
    obtain ⟨X, Y, hXY⟩ := PlaneReflection.exists_cupPairing_ne_zero
    exact hXY ((h ⟨_, groupCohomology.coboundaries₁_le_cocycles₁ _ ⟨X, rfl⟩⟩).2.2
      ⟨X, fun _ => rfl⟩ ⟨_, groupCohomology.coboundaries₁_le_cocycles₁ _ ⟨Y, rfl⟩⟩)
  exact ⟨h, fun U hU ν hν => h (hν.1 _ hU)⟩

/-- The velocity of a curve in the units read through the inclusion in the reals. -/
theorem mfderiv_units {f : ℝ → ℝˣ} {s : ℝ} (hf : DifferentiableAt ℝ (fun t => (f t : ℝ)) s) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f s = fderiv ℝ (fun t => (f t : ℝ)) s := by
  have hc : ContinuousAt f s := (Units.isOpenEmbedding_val.toIsInducing.continuousAt_iff).2
    hf.continuousAt
  have hm : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f s :=
    (mdifferentiableAt_iff _ _).2 ⟨hc, by
      simp only [writtenInExtChartAt, Function.comp_def, mfld_simps]
      exact hf.differentiableWithinAt⟩
  refine hm.mfderiv.trans ?_
  simp [writtenInExtChartAt, Function.comp_def, chartAt_self_eq]
  rfl

/-- In logarithmic coordinates the density is `|B (1, 1)|` times the absolute Jacobian. -/
theorem pairingDensity_eq {ρ : Plane → (Z2 →* ℝˣ)} {V : Set Plane} (hV : IsOpen V)
    (hsm : ∀ γ : Z2, ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ) ∞ (fun x => ρ x γ) V)
    (hU : ∀ x ∈ V, ρ x ∈ positive) {x : Plane} (hx : x ∈ V) :
    DifferentiableAt ℝ (fun y => logs (ρ y)) x ∧
      pairingDensity 𝓘(ℝ, ℝ) B torusCycle ρ x =
        |(fderiv ℝ (fun y => logs (ρ y)) x).det| * |unitValue B| := by
  have hval : ∀ γ : Z2, DifferentiableAt ℝ (fun y => ((ρ y γ : ℝˣ) : ℝ)) x := fun γ => by
    have h := (Units.contMDiff_val (𝕜 := ℝ) (n := ∞)).comp_contMDiffOn (hsm γ)
    exact (h.contDiffOn.contDiffAt (hV.mem_nhds hx)).differentiableAt (by simp)
  have hd : DifferentiableAt ℝ (fun y => logs (ρ y)) x := by
    refine differentiableAt_euclidean.2 fun i => ?_
    fin_cases i
    · exact (hval genA).log (hU x hx genA).ne'
    · exact (hval genB).log (hU x hx genB).ne'
  refine ⟨hd, ?_⟩
  set D := fderiv ℝ (fun y => logs (ρ y)) x with hD
  have hvel : ∀ (i : Fin 2) (γ : Z2),
      velocity 𝓘(ℝ, ℝ) (fun t : ℝ => ρ (x + t • EuclideanSpace.single i 1)) γ =
        lin (D (EuclideanSpace.single i 1) 0) (D (EuclideanSpace.single i 1) 1) γ := by
    intro i γ
    set e : Plane := EuclideanSpace.single i 1
    have h1 : HasDerivAt (fun t : ℝ => logs (ρ (x + t • e))) (D e) 0 := by
      have hl : HasDerivAt (fun t : ℝ => x + t • e) e 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
      exact (hd.hasFDerivAt).comp_hasDerivAt_of_eq 0 hl (by simp)
    have hcoord : ∀ k : Fin 2, HasDerivAt (fun t : ℝ => logs (ρ (x + t • e)) k) (D e k) 0 :=
      fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt 0 h1
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (lin (logs (ρ (x + t • e)) 0)
        (logs (ρ (x + t • e)) 1) γ) * (((ρ x γ : ℝˣ) : ℝ))⁻¹) (lin (D e 0) (D e 1) γ) 0 := by
      have h := ((((hcoord 0).const_mul (γ.toAdd.1 : ℝ)).add
        ((hcoord 1).const_mul (γ.toAdd.2 : ℝ))).exp).mul_const (((ρ x γ : ℝˣ) : ℝ))⁻¹
      have h0 : Real.exp ((γ.toAdd.1 : ℝ) * logs (ρ x) 0 + (γ.toAdd.2 : ℝ) * logs (ρ x) 1) =
          ((ρ x γ : ℝˣ) : ℝ) := by
        conv_rhs => rw [← expRep_logs (hU x hx)]
        rfl
      simp only [Pi.add_apply, zero_smul, add_zero, h0] at h
      refine HasDerivAt.congr_deriv h ?_
      field_simp
      rfl
    have h3 : (fun t : ℝ => ((ρ (x + t • e) γ * (ρ (x + (0 : ℝ) • e) γ)⁻¹ : ℝˣ) : ℝ)) =ᶠ[nhds 0]
        fun t : ℝ => Real.exp (lin (logs (ρ (x + t • e)) 0) (logs (ρ (x + t • e)) 1) γ) *
          (((ρ x γ : ℝˣ) : ℝ))⁻¹ := by
      have hn : ∀ᶠ t : ℝ in nhds 0, x + t • e ∈ V :=
        (Continuous.continuousAt (by fun_prop)).eventually_mem (hV.mem_nhds (by simpa using hx))
      filter_upwards [hn] with t ht
      rw [zero_smul, add_zero, Units.val_mul, Units.val_inv_eq_inv_val]
      conv_lhs => rw [← expRep_logs (hU _ ht)]
      rfl
    have h4 := h2.congr_of_eventuallyEq h3
    show mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) _ 0 (1 : ℝ) = _
    rw [mfderiv_units h4.differentiableAt]
    exact h4.deriv
  have hcup : ∀ i j : Fin 2, cupPairing 𝓘(ℝ, ℝ) B (ρ x) torusCycle
      (velocity 𝓘(ℝ, ℝ) fun t : ℝ => ρ (x + t • EuclideanSpace.single i 1))
      (velocity 𝓘(ℝ, ℝ) fun t : ℝ => ρ (x + t • EuclideanSpace.single j 1)) =
        (D (EuclideanSpace.single i 1) 0 * D (EuclideanSpace.single j 1) 1 -
          D (EuclideanSpace.single i 1) 1 * D (EuclideanSpace.single j 1) 0) * unitValue B := by
    intro i j
    have hv : ∀ k : Fin 2, velocity 𝓘(ℝ, ℝ) (fun t : ℝ => ρ (x + t • EuclideanSpace.single k 1)) =
        fun γ => lin (D (EuclideanSpace.single k 1) 0) (D (EuclideanSpace.single k 1) 1) γ :=
      fun k => funext (hvel k)
    rw [hv, hv]
    refine (cupPairing_torus B _ _ _).trans ?_
    simp [re, lin, genA, genB]
  have hdet : D.det = D (EuclideanSpace.single 0 1) 0 * D (EuclideanSpace.single 1 1) 1 -
      D (EuclideanSpace.single 1 1) 0 * D (EuclideanSpace.single 0 1) 1 := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,
      Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply]
  rw [pairingDensity, Matrix.det_fin_two]
  simp only [Matrix.of_apply, hcup]
  rw [← Real.sqrt_sq (mul_nonneg (abs_nonneg D.det) (abs_nonneg (unitValue B)))]
  congr 1
  rw [mul_pow, sq_abs, sq_abs, hdet]
  ring_nf
  exact abs_of_nonneg (by nlinarith [mul_self_nonneg (unitValue B *
    (D (EuclideanSpace.single 0 1) 0 * D (EuclideanSpace.single 1 1) 1 -
      D (EuclideanSpace.single 1 1) 0 * D (EuclideanSpace.single 0 1) 1))])

/-- The density of the torus is the symplectic area density `|ω (τ 0, τ 1)|`. -/
theorem pairingDensity_eq_abs_pairing (ρ : Plane → (Z2 →* ℝˣ)) (x : Plane) :
    pairingDensity 𝓘(ℝ, ℝ) B torusCycle ρ x = |cupPairing 𝓘(ℝ, ℝ) B (ρ x) torusCycle
      (velocity 𝓘(ℝ, ℝ) fun t : ℝ => ρ (x + t • EuclideanSpace.single 0 1))
      (velocity 𝓘(ℝ, ℝ) fun t : ℝ => ρ (x + t • EuclideanSpace.single 1 1))| := by
  rw [pairingDensity, Matrix.det_fin_two]
  simp only [Matrix.of_apply, cupPairing_torus]
  have key : ∀ a b c d k : ℝ, Real.sqrt |(a * b - b * a) * k * ((c * d - d * c) * k) -
      (a * d - b * c) * k * ((c * b - d * a) * k)| = |(a * d - b * c) * k| := fun a b c d k => by
    rw [show (a * b - b * a) * k * ((c * d - d * c) * k) -
      (a * d - b * c) * k * ((c * b - d * a) * k) = ((a * d - b * c) * k) ^ 2 by ring,
      abs_of_nonneg (sq_nonneg _), Real.sqrt_sq_eq_abs]
  exact key _ _ _ _ _

/-- The group `ℤ⁴`, written multiplicatively. -/
abbrev Z4 : Type := Multiplicative (Fin 4 → ℤ)

/-- The generators. -/
def gen (i : Fin 4) : Z4 := Multiplicative.ofAdd (Pi.single i 1)

/-- The cycle `[a|b] - [b|a] + [c|d] - [d|c]` on the generators `a, b, c, d`. -/
def twoTori : Z4 × Z4 →₀ ℤ :=
  (Finsupp.single (gen 0, gen 1) 1 - Finsupp.single (gen 1, gen 0) 1) +
    (Finsupp.single (gen 2, gen 3) 1 - Finsupp.single (gen 3, gen 2) 1)

/-- The positive representation with the logarithms `x` on the generators. -/
def expRepFour (x : EuclideanSpace ℝ (Fin 4)) : Z4 →* ℝˣ where
  toFun γ := Units.mk0 (Real.exp (∑ i, γ.toAdd i * x i)) (Real.exp_ne_zero _)
  map_one' := by ext; simp
  map_mul' γ δ := by
    ext
    simp [add_mul, Finset.sum_add_distrib, Real.exp_add]

/-- **A value in dimension four**: on the family of all positive representations of `ℤ⁴` the
density of two tori is `B (1, 1) ^ 2`, the Pfaffian, with no factor `m! = 2`. -/
theorem pairingDensity_twoTori (x : EuclideanSpace ℝ (Fin 4)) :
    pairingDensity 𝓘(ℝ, ℝ) B twoTori expRepFour x = unitValue B ^ 2 := by
  have hv (i : Fin 4) (γ : Z4) : velocity 𝓘(ℝ, ℝ)
      (fun t : ℝ => expRepFour (x + t • EuclideanSpace.single i 1)) γ = (γ.toAdd i : ℝ) := by
    have hf : (fun t : ℝ => ((expRepFour (x + t • EuclideanSpace.single i 1) γ *
        (expRepFour (x + (0 : ℝ) • EuclideanSpace.single i 1) γ)⁻¹ : ℝˣ) : ℝ)) =
          fun t => Real.exp (γ.toAdd i * t) := funext fun t => by
      simp [expRepFour, ← Real.exp_neg, ← Real.exp_add, mul_add, Finset.sum_add_distrib]
    have hd : HasDerivAt (fun t : ℝ => Real.exp (γ.toAdd i * t)) (γ.toAdd i : ℝ) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (γ.toAdd i : ℝ)).exp
    rw [← hf] at hd
    show mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) _ 0 (1 : ℝ) = _
    rw [mfderiv_units hd.differentiableAt]
    exact hd.deriv
  set b := unitValue B
  have hcup (u v : Z4 → GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ) :
      cupPairing 𝓘(ℝ, ℝ) B (expRepFour x) twoTori u v =
        (B (u (gen 0)) (v (gen 1)) - B (u (gen 1)) (v (gen 0))) +
          (B (u (gen 2)) (v (gen 3)) - B (u (gen 3)) (v (gen 2))) := by
    refine (Finsupp.linearCombination_apply ℤ (v := fun ab : Z4 × Z4 => B (u ab.1)
      (LieGroup.adRepresentation 𝓘(ℝ, ℝ) ℝˣ (expRepFour x ab.1) (v ab.2))) twoTori).symm.trans ?_
    simp only [twoTori, map_add, map_sub, Finsupp.linearCombination_single, one_smul, ad_eq]
  have hm : (Matrix.of fun i j : Fin 4 => cupPairing 𝓘(ℝ, ℝ) B (expRepFour x) twoTori
      (velocity 𝓘(ℝ, ℝ) fun t : ℝ => expRepFour (x + t • EuclideanSpace.single i 1))
      (velocity 𝓘(ℝ, ℝ) fun t : ℝ => expRepFour (x + t • EuclideanSpace.single j 1))) =
      !![0, b, 0, 0; -b, 0, 0, 0; 0, 0, 0, b; 0, 0, -b, 0] := by
    ext i j
    rw [Matrix.of_apply, hcup]
    simp only [hv]
    show (show LinearMap.BilinForm ℝ ℝ from B) _ _ - (show LinearMap.BilinForm ℝ ℝ from B) _ _ +
      ((show LinearMap.BilinForm ℝ ℝ from B) _ _ - (show LinearMap.BilinForm ℝ ℝ from B) _ _) = _
    simp only [bilin_apply, gen]
    fin_cases i <;> fin_cases j <;> simp [b]
  rw [pairingDensity, hm]
  have hdet : (!![0, b, 0, 0; -b, 0, 0, 0; 0, 0, 0, b; 0, 0, -b, 0] :
      Matrix (Fin 4) (Fin 4) ℝ).det = (b ^ 2) ^ 2 := by
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    ring
  rw [hdet, abs_of_nonneg (sq_nonneg _), Real.sqrt_sq (sq_nonneg b)]

/-- The exponentials are a smooth family. -/
theorem contMDiffOn_expRep (γ : Z2) :
    ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ) ∞ (fun x => expRep x γ) Set.univ := by
  refine contMDiffOn_univ.2 ?_
  have hp : ∀ k : Fin 2, ContDiff ℝ ∞ fun x : Plane => x k := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  have hc : ContDiff ℝ ∞ fun x : Plane => Real.exp (lin (x 0) (x 1) γ) := by
    unfold lin
    exact ((contDiff_const.mul (hp 0)).add (contDiff_const.mul (hp 1))).exp
  exact ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val hc.contMDiff

/-- One chart, that of the exponentials, covers the positive classes. -/
theorem isCoveredByParametrizations_positive :
    IsCoveredByParametrizations 𝓘(ℝ, ℝ) positive :=
  ⟨fun _ => 2, fun _ => Set.univ, fun _ => Set.univ, fun _ => expRep,
    fun _ => ⟨isOpen_univ, contMDiffOn_expRep, fun x _ => ⟨expRep_mem x, finrank_h1 _⟩,
      subset_rfl, MeasurableSet.univ, classOf_injective.injOn,
      measurableSet_image_classOf MeasurableSet.univ⟩,
    fun y hy => Set.mem_iUnion.2 ⟨0, by
      rw [← range_classOf, ← Set.image_univ] at hy
      exact hy⟩⟩

/-- Lebesgue measure times `|B (1, 1)|`, carried to the positive classes and extended by zero. -/
def torusMeasure : Measure (HomConj Z2 ℝˣ) :=
  Measure.map classOf (ENNReal.ofReal |unitValue B| • (volume : Measure Plane))

/-- A real example: it is the Liouville measure of the pairing on the positive classes. -/
theorem isLiouvilleMeasure_torusMeasure (hB : unitValue B ≠ 0) :
    IsLiouvilleMeasure 𝓘(ℝ, ℝ) B torusCycle positive (torusMeasure B) := by
  refine ⟨fun φ _ => isSymplecticPairingAt_torus B hB φ, ?_,
    fun n V ρ hV hsm hmem A hAV hA hinj => ?_, isCoveredByParametrizations_positive⟩
  · rw [← range_classOf, torusMeasure, Measure.map_apply continuous_classOf.measurable
      measurableSet_range_classOf.compl, Set.preimage_compl, Set.preimage_range, Set.compl_univ]
    exact measure_empty
  · rcases A.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · simp
    have hn : n = 2 := ((hmem x₀ (hAV hx₀)).2).symm.trans (finrank_h1 _)
    subst hn
    have hU : ∀ x ∈ V, ρ x ∈ positive := fun x hx => (hmem x hx).1
    have hinj' : Set.InjOn (fun x => logs (ρ x)) A := fun x hx y hy h => hinj hx hy (by
      show HomConj.mk (ρ x) = HomConj.mk (ρ y)
      rw [← expRep_logs (hU x (hAV hx)), ← expRep_logs (hU y (hAV hy)), show logs (ρ x) = logs (ρ y)
        from h])
    have hd : ∀ x ∈ A, HasFDerivWithinAt (fun y => logs (ρ y))
        (fderiv ℝ (fun y => logs (ρ y)) x) A x := fun x hx =>
      ((pairingDensity_eq B hV hsm hU (hAV hx)).1).hasFDerivAt.hasFDerivWithinAt
    have himage : (fun x => HomConj.mk (ρ x)) '' A = classOf '' ((fun x => logs (ρ x)) '' A) := by
      rw [Set.image_image]
      exact Set.image_congr fun x hx => by rw [classOf, expRep_logs (hU x (hAV hx))]
    have hS : MeasurableSet ((fun x => logs (ρ x)) '' A) :=
      hA.image_of_continuousOn_injOn (fun x hx => (hd x hx).continuousWithinAt) hinj'
    rw [himage, torusMeasure, Measure.map_apply continuous_classOf.measurable
      (measurableSet_image_classOf hS), Set.preimage_image_eq _ classOf_injective,
      Measure.smul_apply, smul_eq_mul, ← lintegral_abs_det_fderiv_eq_addHaar_image volume hA hd hinj',
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun hA fun x hx => ?_
    rw [(pairingDensity_eq B hV hsm hU (hAV hx)).2, ENNReal.ofReal_mul (abs_nonneg _), mul_comm]

/-- Uniqueness: every Liouville measure of the pairing on the positive classes is this one. -/
theorem isLiouvilleMeasure_iff (hB : unitValue B ≠ 0) (ν : Measure (HomConj Z2 ℝˣ)) :
    IsLiouvilleMeasure 𝓘(ℝ, ℝ) B torusCycle positive ν ↔ ν = torusMeasure B := by
  refine ⟨fun h => ?_, fun h => h ▸ isLiouvilleMeasure_torusMeasure B hB⟩
  have h' := isLiouvilleMeasure_torusMeasure B hB
  refine Measure.ext fun S hS => ?_
  have key : ∀ μ : Measure (HomConj Z2 ℝˣ), IsLiouvilleMeasure 𝓘(ℝ, ℝ) B torusCycle positive μ →
      μ S = ∫⁻ x in classOf ⁻¹' S,
        ENNReal.ofReal (pairingDensity 𝓘(ℝ, ℝ) B torusCycle expRep x) := by
    intro μ hμ
    have h0 : μ (Set.range classOf)ᶜ = 0 := by rw [range_classOf]; exact hμ.2.1
    rw [← hμ.2.2.1 2 Set.univ expRep isOpen_univ (fun γ => contMDiffOn_expRep γ)
      (fun x _ => ⟨expRep_mem x, finrank_h1 _⟩) _ (Set.subset_univ _)
      (continuous_classOf.measurable hS) (classOf_injective.injOn)]
    show μ S = μ (classOf '' (classOf ⁻¹' S))
    rw [Set.image_preimage_eq_inter_range, measure_inter_conull h0]
  rw [key ν h, key _ h']

/-- When the form is not zero, the zero measure is not a Liouville measure. -/
theorem not_isLiouvilleMeasure_zero (hB : unitValue B ≠ 0) :
    ¬ IsLiouvilleMeasure 𝓘(ℝ, ℝ) B torusCycle positive 0 := by
  rw [isLiouvilleMeasure_iff B hB]
  intro h
  have h1 := congrArg (fun μ : Measure (HomConj Z2 ℝˣ) => μ Set.univ) h
  simp [torusMeasure, Measure.map_apply continuous_classOf.measurable MeasurableSet.univ, hB] at h1

/-- The total mass is infinite when the form is not zero: the plane has infinite area. -/
theorem torusMeasure_univ (hB : unitValue B ≠ 0) : torusMeasure B Set.univ = ⊤ := by
  rw [torusMeasure, Measure.map_apply continuous_classOf.measurable MeasurableSet.univ]
  simp [hB]

/-! ### A set of classes that no parametrisation fills -/

/-- Positive representations with irrational logarithm at the first generator and value one at
the second. -/
def irrationalLine : Set (Z2 →* ℝˣ) :=
  {φ | φ ∈ positive ∧ Irrational (logs φ 0) ∧ logs φ 1 = 0}

/-- A continuous function on an open set with irrational values takes countably many values. -/
theorem countable_image_of_irrational {n : ℕ} {V : Set (EuclideanSpace ℝ (Fin n))}
    (hV : IsOpen V) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContinuousOn f V)
    (hirr : ∀ x ∈ V, Irrational (f x)) : (f '' V).Countable := by
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense (EuclideanSpace ℝ (Fin n))
  refine ((hDc.mono Set.inter_subset_left).image f (s := D ∩ V)).mono ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hV x hx
  obtain ⟨q, hqD, hq⟩ := hD.exists_mem_open Metric.isOpen_ball ⟨x, Metric.mem_ball_self hε⟩
  refine ⟨q, ⟨hqD, hsub hq⟩, ?_⟩
  have hJ : IsPreconnected (f '' Metric.ball x ε) :=
    (convex_ball x ε).isPreconnected.image f (hf.mono hsub)
  have hxJ : f x ∈ f '' Metric.ball x ε := Set.mem_image_of_mem f (Metric.mem_ball_self hε)
  have hqJ : f q ∈ f '' Metric.ball x ε := Set.mem_image_of_mem f hq
  have key : ∀ a ∈ f '' Metric.ball x ε, ∀ b ∈ f '' Metric.ball x ε, ¬ a < b := by
    intro a ha b hb hab
    obtain ⟨r, har, hrb⟩ := exists_rat_btwn hab
    obtain ⟨y, hy, hyr⟩ := hJ.Icc_subset ha hb ⟨har.le, hrb.le⟩
    exact hirr y (hsub hy) ⟨r, hyr.symm⟩
  exact le_antisymm (not_lt.1 (key _ hxJ _ hqJ)) (not_lt.1 (key _ hqJ _ hxJ))

/-- No countable family of parametrisations covers the irrational line, so it has no Liouville
measure: an atomless measure on it would otherwise pass whatever its mass. -/
theorem not_isLiouvilleMeasure_irrationalLine (ν : Measure (HomConj Z2 ℝˣ)) :
    ¬ IsLiouvilleMeasure 𝓘(ℝ, ℝ) B torusCycle irrationalLine ν := fun h => by
  obtain ⟨n, V, A, ρ, hk, hcov⟩ := h.2.2.2
  have hc : ∀ k, ((fun x => classLogs (HomConj.mk (ρ k x)) 0) '' V k).Countable := by
    intro k
    obtain ⟨hV, hsm, hmem, -⟩ := hk k
    refine countable_image_of_irrational hV ?_ fun x hx => (hmem x hx).1.2.1
    intro x hx
    have hg : ContinuousWithinAt (fun y => ((ρ k y genA : ℝˣ) : ℝ)) (V k) x :=
      Units.continuous_val.continuousAt.comp_continuousWithinAt ((hsm genA).continuousOn x hx)
    exact hg.log (ne_of_gt ((hmem x hx).1.1 genA))
  have hall : {t : ℝ | Irrational t} ⊆ ⋃ k, (fun x => classLogs (HomConj.mk (ρ k x)) 0) '' V k := by
    intro t ht
    let x : Plane := WithLp.toLp 2 ![t, 0]
    have hx : expRep x ∈ irrationalLine := ⟨expRep_mem x, by rw [logs_expRep]; exact ht,
      by rw [logs_expRep]; rfl⟩
    obtain ⟨k, y, hy, hye⟩ := Set.mem_iUnion.1 (hcov ⟨_, hx, rfl⟩)
    refine Set.mem_iUnion.2 ⟨k, y, (hk k).2.2.2.1 hy, ?_⟩
    show classLogs _ 0 = t
    rw [show HomConj.mk (ρ k y) = classOf x from hye, classLogs_classOf]
    rfl
  refine Set.not_countable_univ (α := ℝ) (((Set.countable_iUnion hc).mono hall).union
    (Set.countable_range ((↑) : ℚ → ℝ)) |>.mono fun t _ => ?_)
  by_cases ht : Irrational t
  · exact Or.inl ht
  · exact Or.inr (not_not.1 ht)

/-! ### No tangent vectors and no representations -/

local instance : TopologicalSpace (HomConj Unit ℝˣ) := homConjTopology Unit ℝˣ

local instance : MeasurableSpace (HomConj Unit ℝˣ) := borel _

/-- The trivial group has no tangent vectors. -/
theorem finrank_h1_unit (φ : Unit →* ℝˣ) : Module.finrank ℝ (groupCohomology.H1
    (Rep.of ((LieGroup.adRepresentation 𝓘(ℝ, ℝ) ℝˣ).comp φ))) = 0 := by
  let A : Rep ℝ Unit := Rep.of ((LieGroup.adRepresentation 𝓘(ℝ, ℝ) ℝˣ).comp φ)
  have : Subsingleton (groupCohomology.cocycles₁ A) := ⟨fun u v => Subtype.ext (funext fun _ =>
    (groupCohomology.cocycles₁_map_one u).trans (groupCohomology.cocycles₁_map_one v).symm)⟩
  have : Subsingleton (groupCohomology.H1 A) :=
    ((ModuleCat.epi_iff_surjective (groupCohomology.H1π A)).1 inferInstance).subsingleton
  exact Module.finrank_zero_of_subsingleton

/-- The pairing on the trivial group is symplectic, as there is nothing to pair. -/
theorem isSymplecticPairingAt_unit (B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ))
    (c : Unit × Unit →₀ ℤ) (φ : Unit →* ℝˣ) : IsSymplecticPairingAt 𝓘(ℝ, ℝ) B c φ := by
  intro u
  have h0 : ∀ γ, u γ = 0 := fun _ => groupCohomology.cocycles₁_map_one u
  have hp : ∀ v, cupPairing 𝓘(ℝ, ℝ) B φ c u v = 0 := fun v => by
    rw [cupPairing, show (⇑u) = 0 from funext h0]
    simp
  exact ⟨hp _, fun _ => ⟨0, fun γ => by rw [h0, map_zero, sub_zero]⟩, fun _ v => hp _⟩

/-- The one representation of the trivial group carries mass one. -/
theorem isLiouvilleMeasure_unit_iff (B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ))
    (c : Unit × Unit →₀ ℤ) (ν : Measure (HomConj Unit ℝˣ)) :
    IsLiouvilleMeasure 𝓘(ℝ, ℝ) B c Set.univ ν ↔ ν = Measure.dirac (HomConj.mk 1) := by
  have h1 : ∀ y : HomConj Unit ℝˣ, y = HomConj.mk 1 := fun y => by
    induction y using Quotient.inductionOn with
    | _ φ => exact congrArg HomConj.mk (MonoidHom.ext fun _ => map_one φ)
  have hu : ∀ S : Set (HomConj Unit ℝˣ), S.Nonempty → S = Set.univ := fun S ⟨y, hy⟩ =>
    Set.eq_univ_of_forall fun z => (h1 z).trans (h1 y).symm ▸ hy
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin 0))) Set.univ = 1 := by
    rw [volume_euclideanSpace_eq_dirac]
    exact measure_univ
  constructor
  · intro h
    have h0 := h.2.2.1 0 Set.univ (fun _ => 1) isOpen_univ (fun γ => contMDiffOn_const)
      (fun x _ => ⟨Set.mem_univ _, finrank_h1_unit _⟩) Set.univ subset_rfl MeasurableSet.univ
      (Set.injOn_of_injective (Function.injective_of_subsingleton _))
    rw [hu _ (Set.univ_nonempty.image _)] at h0
    simp [pairingDensity, hvol] at h0
    refine Measure.ext fun S hS => ?_
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    · rw [hu S hne, h0, measure_univ]
  · rintro rfl
    refine ⟨fun φ _ => isSymplecticPairingAt_unit B c φ, ?_, fun n V ρ hV hρ hmem A hAV hA hi => ?_,
      ⟨fun _ => 0, fun _ => Set.univ, fun _ => Set.univ, fun _ _ => 1,
        fun _ => ⟨isOpen_univ, fun _ => contMDiffOn_const,
          fun _ _ => ⟨Set.mem_univ _, finrank_h1_unit _⟩, subset_rfl, MeasurableSet.univ,
          Set.injOn_of_injective (Function.injective_of_subsingleton _), by
            rw [hu _ (Set.univ_nonempty.image _)]; exact MeasurableSet.univ⟩,
        fun y _ => Set.mem_iUnion.2 ⟨0, 0, trivial, (h1 y).symm⟩⟩⟩
    · rw [show (HomConj.mk '' (Set.univ : Set (Unit →* ℝˣ))) = Set.univ from
        hu _ (Set.univ_nonempty.image _), Set.compl_univ, measure_empty]
    · rcases A.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · simp
      have hn : n = 0 := ((hmem x (hAV hx)).2).symm.trans (finrank_h1_unit _)
      subst hn
      rw [hu _ (Set.Nonempty.image _ ⟨x, hx⟩), measure_univ,
        show A = Set.univ from Set.eq_univ_of_forall fun z => Subsingleton.elim x z ▸ hx]
      simp [pairingDensity, hvol]

/-- On the empty set of representations the measure is zero. -/
theorem isLiouvilleMeasure_empty_iff (B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ))
    (ν : Measure (HomConj Z2 ℝˣ)) :
    IsLiouvilleMeasure 𝓘(ℝ, ℝ) B torusCycle ∅ ν ↔ ν = 0 := by
  refine ⟨fun h => ?_, ?_⟩
  · simpa using h.2.1
  · rintro rfl
    refine ⟨fun _ h => h.elim, by simp, fun n V ρ _ _ hmem A hAV _ _ => ?_,
      ⟨fun _ => 0, fun _ => ∅, fun _ => ∅, fun _ _ => 1,
        fun _ => ⟨isOpen_empty, fun _ => contMDiffOn_const, fun _ h => h.elim, subset_rfl,
          MeasurableSet.empty, Set.injOn_empty _, by simp⟩, by simp⟩⟩
    rw [show A = ∅ from Set.eq_empty_of_forall_notMem fun x hx => (hmem x (hAV hx)).1]
    simp

/-! ### The adjoint action is taken at the parameter itself -/

open scoped Quaternion
open Goldman.QuaternionSwitch

/-- The form `(a, b) ↦ a₁ b₁` of the coefficients of `i`. -/
def imIForm : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ) :=
  show LinearMap.BilinForm ℝ ℍ[ℝ] from LinearMap.mk₂ ℝ (fun a b => a.imI * b.imI)
    (fun _ _ _ => by simp [add_mul]) (fun _ _ _ => by simp [mul_assoc])
    (fun _ _ _ => by simp [mul_add]) (fun _ _ _ => by simp [mul_left_comm])

/-- On the switching family of quaternionic representations the density at `1` is `1`: the
velocity is `i` and the adjoint action there is trivial. -/
theorem pairingDensity_switch : pairingDensity 𝓘(ℝ, ℍ[ℝ]) imIForm
    (Finsupp.single (Multiplicative.ofAdd (1 : ℤ), Multiplicative.ofAdd (1 : ℤ)) 1) family point =
      1 := by
  rw [pairingDensity, Matrix.det_fin_one, Matrix.of_apply, cupPairing,
    Finsupp.sum_single_index (by simp), one_smul]
  dsimp only
  have hv : velocity 𝓘(ℝ, ℍ[ℝ]) (fun t : ℝ => family (point + t • EuclideanSpace.single 0 1))
      (Multiplicative.ofAdd 1) = genI := mfderiv_family
  rw [hv, family_point_gen, map_one]
  show Real.sqrt |genI.imI * genI.imI| = 1
  rw [show genI.imI = 1 from rfl]
  simp

/-- Four times the form doubles the density: the density is the square root of the determinant. -/
theorem pairingDensity_switch_four : pairingDensity 𝓘(ℝ, ℍ[ℝ]) ((4 : ℝ) • imIForm)
    (Finsupp.single (Multiplicative.ofAdd (1 : ℤ), Multiplicative.ofAdd (1 : ℤ)) 1) family point =
      2 := by
  rw [pairingDensity, Matrix.det_fin_one, Matrix.of_apply, cupPairing,
    Finsupp.sum_single_index (by simp), one_smul]
  dsimp only
  have hv : velocity 𝓘(ℝ, ℍ[ℝ]) (fun t : ℝ => family (point + t • EuclideanSpace.single 0 1))
      (Multiplicative.ofAdd 1) = genI := mfderiv_family
  rw [hv, family_point_gen, map_one]
  show Real.sqrt |(4 : ℝ) * (genI.imI * genI.imI)| = 2
  rw [show genI.imI = 1 from rfl, Real.sqrt_eq_iff_eq_sq (abs_nonneg _) two_pos.le]
  norm_num

/-- The negative form has the same density: the absolute value of the determinant is taken. -/
theorem pairingDensity_switch_neg : pairingDensity 𝓘(ℝ, ℍ[ℝ]) (-imIForm)
    (Finsupp.single (Multiplicative.ofAdd (1 : ℤ), Multiplicative.ofAdd (1 : ℤ)) 1) family point =
      1 := by
  rw [pairingDensity, Matrix.det_fin_one, Matrix.of_apply, cupPairing,
    Finsupp.sum_single_index (by simp), one_smul]
  dsimp only
  have hv : velocity 𝓘(ℝ, ℍ[ℝ]) (fun t : ℝ => family (point + t • EuclideanSpace.single 0 1))
      (Multiplicative.ofAdd 1) = genI := mfderiv_family
  rw [hv, family_point_gen, map_one]
  show Real.sqrt |-(genI.imI * genI.imI)| = 1
  rw [show genI.imI = 1 from rfl]
  simp
/-! ### The conditions determine the measure -/

/-- A smooth family gives a continuous map to the classes. -/
theorem continuousOn_mk_family {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] {π : Type} [Group π] {n : ℕ}
    {V : Set (EuclideanSpace ℝ (Fin n))} {ρ : EuclideanSpace ℝ (Fin n) → (π →* G)}
    (hρ : ∀ γ, ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) ∞ (fun x => ρ x γ) V) :
    letI := homConjTopology π G
    ContinuousOn (fun x => HomConj.mk (ρ x)) V := by
  let _ := homTopology π G
  let _ := homConjTopology π G
  refine continuous_coinduced_rng.comp_continuousOn ?_
  rw [(Topology.IsInducing.induced fun φ : π →* G => (φ : π → G)).continuousOn_iff]
  exact continuousOn_pi.2 fun γ => (hρ γ).continuousOn

/-- **Uniqueness.**  For any group, Lie group, form, chain and set of representations, two
Liouville measures are equal: the values on parametrised parts determine the measure. -/
theorem isLiouvilleMeasure_unique {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
    {π : Type} [Group π] (B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
    (c : π × π →₀ ℤ) (U : Set (π →* G))
    (ν ν' : letI : TopologicalSpace (HomConj π G) := homConjTopology π G
      @Measure (HomConj π G) (borel (HomConj π G)))
    (hν : IsLiouvilleMeasure 𝓘(ℝ, E) B c U ν) (hν' : IsLiouvilleMeasure 𝓘(ℝ, E) B c U ν') :
    ν = ν' := by
  let _ := homConjTopology π G
  let _ : MeasurableSpace (HomConj π G) := borel _
  have : BorelSpace (HomConj π G) := ⟨rfl⟩
  obtain ⟨n, V, A, ρ, hk, hcov⟩ := hν.2.2.2
  set P : ℕ → Set (HomConj π G) := fun k => (fun x => HomConj.mk (ρ k x)) '' A k with hP
  have hPm : ∀ k, MeasurableSet (P k) := fun k => (hk k).2.2.2.2.2.2
  have hQm : ∀ k, MeasurableSet (disjointed P k) := fun k => MeasurableSet.disjointed hPm k
  refine Measure.ext fun S hS => ?_
  have hm : ∀ k, MeasurableSet (A k ∩ (fun x => HomConj.mk (ρ k x)) ⁻¹' (S ∩ disjointed P k)) := by
    intro k
    have hc := ((continuousOn_mk_family (hk k).2.1).mono (hk k).2.2.2.1).domRestrict.measurable
      (hS.inter (hQm k))
    convert (hk k).2.2.2.2.1.subtype_image hc using 1
    ext q
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image, Subtype.exists, exists_and_left,
      exists_prop, exists_eq_right_right, Set.domRestrict_apply]
    tauto
  have key : ∀ μ : Measure (HomConj π G), IsLiouvilleMeasure 𝓘(ℝ, E) B c U μ →
      μ S = ∑' k, ∫⁻ x in A k ∩ (fun x => HomConj.mk (ρ k x)) ⁻¹' (S ∩ disjointed P k),
        ENNReal.ofReal (pairingDensity 𝓘(ℝ, E) B c (ρ k) x) := by
    intro μ hμ
    have hnull : μ (S \ ⋃ k, disjointed P k) = 0 :=
      measure_mono_null (fun y hy => by
        rw [iUnion_disjointed] at hy
        exact fun hyU => hy.2 (hcov hyU)) hμ.2.1
    rw [← measure_inter_add_sdiff (s := S) (μ := μ) (MeasurableSet.iUnion hQm), hnull, add_zero,
      Set.inter_iUnion, measure_iUnion
        (fun i j hij => (disjoint_disjointed P hij).mono Set.inter_subset_right
          Set.inter_subset_right) fun k => hS.inter (hQm k)]
    refine tsum_congr fun k => ?_
    rw [← hμ.2.2.1 (n k) (V k) (ρ k) (hk k).1 (hk k).2.1 (hk k).2.2.1 _
      (Set.inter_subset_left.trans (hk k).2.2.2.1) (hm k)
      ((hk k).2.2.2.2.2.1.mono Set.inter_subset_left), Set.image_inter_preimage,
      Set.inter_eq_right.2 fun y hy => show y ∈ P k from disjointed_subset P k hy.2]
  rw [key ν hν, key ν' hν']

/-- Where the pairing is symplectic `H¹` is finite-dimensional, even for a group that is not
finitely generated: a cocycle vanishing on the chain is a coboundary.  So the dimension `n` of a
parametrised part is never the default value of `finrank`. -/
theorem finiteDimensional_H1_of_isSymplecticPairingAt {E G : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace G] [ChartedSpace E G] [Group G]
    [LieGroup 𝓘(ℝ, E) ∞ G] {π : Type} [Group π]
    {B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)} {c : π × π →₀ ℤ} {φ : π →* G}
    (h : IsSymplecticPairingAt 𝓘(ℝ, E) B c φ) :
    FiniteDimensional ℝ
      (groupCohomology.H1 (Rep.of ((LieGroup.adRepresentation 𝓘(ℝ, E) G).comp φ))) := by
  have : FiniteDimensional ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) := ‹FiniteDimensional ℝ E›
  set A : Rep ℝ π := Rep.of ((LieGroup.adRepresentation 𝓘(ℝ, E) G).comp φ) with hA
  let L : groupCohomology.cocycles₁ A →ₗ[ℝ] (c.support → GroupLieAlgebra 𝓘(ℝ, E) G) :=
    { toFun := fun u p => u p.1.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hker : LinearMap.ker L ≤ LinearMap.ker (groupCohomology.H1π A).hom := fun u hu => by
    obtain ⟨X, hX⟩ := (h u).2.1 fun v => Finset.sum_eq_zero fun p hp => by
      have h0 : u p.1 = 0 := congrFun (LinearMap.mem_ker.1 hu) ⟨p, hp⟩
      simp only [h0, map_zero, LinearMap.zero_apply, smul_zero]
    exact LinearMap.mem_ker.2 ((groupCohomology.H1π_eq_zero_iff u).2
      ⟨X, funext fun γ => (hX γ).symm⟩)
  have : Module.Finite ℝ (groupCohomology.cocycles₁ A ⧸ LinearMap.ker L) :=
    Module.Finite.equiv L.quotKerEquivRange.symm
  exact Module.Finite.of_surjective ((LinearMap.ker L).liftQ (groupCohomology.H1π A).hom hker)
    fun y => groupCohomology.H1_induction_on y fun u =>
      ⟨Submodule.Quotient.mk u, rfl⟩

/-- A single class of `U` has measure zero when it has tangent vectors, whether the space is
smooth there or not: so no mass can sit at a singular class, such as a trivial representation. -/
theorem measure_mk_eq_zero {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
    {π : Type} [Group π] (B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
    (c : π × π →₀ ℤ) (U : Set (π →* G))
    (ν : letI : TopologicalSpace (HomConj π G) := homConjTopology π G
      @Measure (HomConj π G) (borel (HomConj π G)))
    (hν : IsLiouvilleMeasure 𝓘(ℝ, E) B c U ν) {φ : π →* G} (hφ : φ ∈ U)
    (hpos : 0 < Module.finrank ℝ
      (groupCohomology.H1 (Rep.of ((LieGroup.adRepresentation 𝓘(ℝ, E) G).comp φ)))) :
    ν {HomConj.mk φ} = 0 := by
  let _ := homConjTopology π G
  let _ : MeasurableSpace (HomConj π G) := borel _
  set n := Module.finrank ℝ
    (groupCohomology.H1 (Rep.of ((LieGroup.adRepresentation 𝓘(ℝ, E) G).comp φ))) with hn
  have : Nonempty (Fin n) := ⟨⟨0, hpos⟩⟩
  have h := hν.2.2.1 n Set.univ (fun _ => φ) isOpen_univ (fun _ => contMDiffOn_const)
    (fun _ _ => ⟨hφ, hn.symm⟩) {0} (Set.subset_univ _) (measurableSet_singleton _)
    (Set.injOn_singleton _ _)
  rwa [Set.image_singleton, setLIntegral_measure_zero _ _ (measure_singleton _)] at h

/-! ### The source's domain -/

section Surface

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] (oS : Manifold.Orientation (𝓡 2) S) {x : S} {g : ℕ}
  (hS : Surface.IsOfType S g 0 0) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {G : Type} [TopologicalSpace G] [ChartedSpace E G] [Group G]
  [LieGroup 𝓘(ℝ, E) ∞ G] (B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
  (hsymm : B.IsSymm)
  (hinv : ∀ (h : G) X Y, B (LieGroup.adRepresentation 𝓘(ℝ, E) G h X)
    (LieGroup.adRepresentation 𝓘(ℝ, E) G h Y) = B X Y)
  {c c' : (FundamentalGroup S x)ᵐᵒᵖ × (FundamentalGroup S x)ᵐᵒᵖ →₀ ℤ}
  (hc : IsFundamentalGroupCycle oS x c) (hc' : IsFundamentalGroupCycle oS x c')

include hS hsymm hinv hc in
/-- **The source's measure.**  An invariant inner product and a representative of the fundamental
class have exactly one Liouville measure on the classes with central centraliser. -/
theorem existsUnique_isLiouvilleMeasure_surface [T2Space G] [CompactSpace G] [ConnectedSpace G]
    [Finite (Subgroup.center G)] (hg : 1 ≤ g) (hpos : ∀ X, X ≠ 0 → 0 < B X X) :
    ∃! ν, IsLiouvilleMeasure 𝓘(ℝ, E) B c (centralLocus (FundamentalGroup S x)ᵐᵒᵖ G) ν := by
  obtain ⟨e⟩ := nonempty_fundamentalGroup_mulOpposite_mulEquiv hS x
  obtain ⟨r, hr, hval⟩ := exists_forall_linearCombination_eq_handleSum oS ℝ hS hg e
  obtain ⟨ν, hν, huniq⟩ := exists_isLiouvilleMeasure_centralLocus e B hsymm hpos hinv one_pos c
    (fun h => hc.linearCombination_coboundary oS hS h) hr (hval c hc)
  rw [one_smul] at hν
  exact ⟨ν, hν, fun ν' hν' => huniq ν' (by rwa [one_smul])⟩

include hS hinv hc hc' in
/-- The density of a smooth family does not depend on the representative of the fundamental
class. -/
theorem pairingDensity_eq_of_cycles (hg : 1 ≤ g) {n : ℕ}
    {ρ : EuclideanSpace ℝ (Fin n) → ((FundamentalGroup S x)ᵐᵒᵖ →* G)}
    {y : EuclideanSpace ℝ (Fin n)}
    (hρ : ∀ γ, ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) ∞ (fun w => ρ w γ) y) :
    pairingDensity 𝓘(ℝ, E) B c' ρ y = pairingDensity 𝓘(ℝ, E) B c ρ y := by
  let Bl : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := B
  let Bc : E →L[ℝ] E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] E →L[ℝ] ℝ).toLinearMap ∘ₗ Bl)
  have hBc : ∀ (k : G) (a b : E), Bc (LieGroup.ChartCalculus.chartAd 𝓘(ℝ, E) k a)
      (LieGroup.ChartCalculus.chartAd 𝓘(ℝ, E) k b) = Bc a b := fun k a b =>
    (congrArg₂ (fun s t : E => Bl s t) (adRepresentation_apply k a)
      (adRepresentation_apply k b)).symm.trans (hinv k a b)
  obtain ⟨e⟩ := nonempty_fundamentalGroup_mulOpposite_mulEquiv hS x
  obtain ⟨r, -, hval⟩ := exists_forall_linearCombination_eq_handleSum oS ℝ hS hg e
  have hlc : ∀ (d : (FundamentalGroup S x)ᵐᵒᵖ × (FundamentalGroup S x)ᵐᵒᵖ →₀ ℤ)
      (f : (FundamentalGroup S x)ᵐᵒᵖ × (FundamentalGroup S x)ᵐᵒᵖ → ℝ),
      Finsupp.linearCombination ℤ f d = ∑ ab ∈ d.support, (d ab : ℝ) * f ab := fun d f => by
    simp [Finsupp.linearCombination_apply, Finsupp.sum, zsmul_eq_mul]
  rw [pairingDensity_eq_sqrt_cupSum B Bc (fun _ _ => rfl) _ hρ,
    pairingDensity_eq_sqrt_cupSum B Bc (fun _ _ => rfl) _ hρ]
  refine congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => Real.sqrt |M.det|) ?_
  ext i j
  let u : Fin n → (FundamentalGroup S x)ᵐᵒᵖ → E := fun k γ =>
    LieGroup.ChartCalculus.rightLogDeriv 𝓘(ℝ, E) (fun w => ρ w γ) y (EuclideanSpace.single k 1)
  have hu : ∀ k a b, u k (a * b) =
      u k a + LieGroup.ChartCalculus.chartAd 𝓘(ℝ, E) (ρ y a) (u k b) := fun k a b =>
    DFunLike.congr_fun (LieGroup.ChartCalculus.rightLogDeriv_map_mul 𝓘(ℝ, E) hρ a b) _
  let f : (FundamentalGroup S x)ᵐᵒᵖ → (FundamentalGroup S x)ᵐᵒᵖ → ℝ := fun a b =>
    Bc (u i a) (LieGroup.ChartCalculus.chartAd 𝓘(ℝ, E) (ρ y a) (u j b))
  have hf : ∀ a b k, f b k + f a (b * k) = f (a * b) k + f a b := cup_cocycle hBc (hu i) (hu j)
  have hf1 : f 1 1 = 0 := by
    show Bc (u i 1) _ = 0
    rw [adCocycle_one (hu i), map_zero]
    rfl
  exact ((hlc c' fun ab => f ab.1 ab.2).symm.trans ((hval c' hc' f hf hf1).trans
    (hval c hc f hf hf1).symm)).trans (hlc c _)

include hS hsymm hinv hc in
/-- **Mapping classes preserve the measure.**  An automorphism of the fundamental group that
carries the fundamental class to itself preserves the Liouville measure of the classes with central
centraliser. -/
theorem map_outAction_eq [T2Space G] [CompactSpace G] [ConnectedSpace G]
    [Finite (Subgroup.center G)] (hg : 1 ≤ g) (hpos : ∀ X, X ≠ 0 → 0 < B X X)
    {ν : letI : TopologicalSpace (HomConj (FundamentalGroup S x)ᵐᵒᵖ G) := homConjTopology _ G
      @Measure (HomConj (FundamentalGroup S x)ᵐᵒᵖ G) (borel _)}
    (hν : IsLiouvilleMeasure 𝓘(ℝ, E) B c (centralLocus (FundamentalGroup S x)ᵐᵒᵖ G) ν)
    (α : MulAut (FundamentalGroup S x)ᵐᵒᵖ)
    (hα : IsFundamentalGroupCycle oS x (c.mapDomain (Prod.map α α))) :
    letI : TopologicalSpace (HomConj (FundamentalGroup S x)ᵐᵒᵖ G) := homConjTopology _ G
    letI : MeasurableSpace (HomConj (FundamentalGroup S x)ᵐᵒᵖ G) := borel _
    Measure.map (CharacterVariety.outAction (QuotientGroup.mk α)) ν = ν := by
  let Bl : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := B
  let Bc : E →L[ℝ] E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] E →L[ℝ] ℝ).toLinearMap ∘ₗ Bl)
  have hBc : ∀ (k : G) (a b : E), Bc (LieGroup.ChartCalculus.chartAd 𝓘(ℝ, E) k a)
      (LieGroup.ChartCalculus.chartAd 𝓘(ℝ, E) k b) = Bc a b := fun k a b =>
    (congrArg₂ (fun s t : E => Bl s t) (adRepresentation_apply k a)
      (adRepresentation_apply k b)).symm.trans (hinv k a b)
  have hnd : ∀ a : E, (∀ b, Bc a b = 0) → a = 0 := fun a ha => by
    by_contra hne
    exact (hpos a hne).ne' (ha a)
  obtain ⟨e⟩ := nonempty_fundamentalGroup_mulOpposite_mulEquiv hS x
  obtain ⟨r, -, hval⟩ := exists_forall_linearCombination_eq_handleSum oS ℝ hS hg e
  refine isLiouvilleMeasure_unique B c _ _ _ (hν.map_outAction e (fun _ _ => rfl) hBc
    (fun a b => hsymm.eq a b) hnd centralLocus_subset_minimal α (fun φ => ?_)
    fun φ _ u v hu hv => ?_) hν
  · refine forall_congr' fun k => ?_
    rw [← MonoidHom.comp_assoc]
    exact imp_congr_left (MonoidHom.cancel_right α.surjective)
  · let f : (FundamentalGroup S x)ᵐᵒᵖ → (FundamentalGroup S x)ᵐᵒᵖ → ℝ := fun a b =>
      Bc (u a) (LieGroup.ChartCalculus.chartAd 𝓘(ℝ, E) (φ a) (v b))
    have hf : ∀ a b k, f b k + f a (b * k) = f (a * b) k + f a b := cup_cocycle hBc hu hv
    have hf1 : f 1 1 = 0 := by
      show Bc (u 1) _ = 0
      rw [adCocycle_one hu, map_zero]
      rfl
    let f' : (FundamentalGroup S x)ᵐᵒᵖ → (FundamentalGroup S x)ᵐᵒᵖ → ℝ := fun a b =>
      f ((α⁻¹ : MulAut _) a) ((α⁻¹ : MulAut _) b)
    have hf' : ∀ a b k, f' b k + f' a (b * k) = f' (a * b) k + f' a b := fun a b k => by
      simpa only [f', map_mul] using hf _ _ _
    have hf1' : f' 1 1 = 0 := by simpa only [f', map_one] using hf1
    have hlc : ∀ F : (FundamentalGroup S x)ᵐᵒᵖ × (FundamentalGroup S x)ᵐᵒᵖ → ℝ,
        Finsupp.linearCombination ℤ F c = ∑ ab ∈ c.support, (c ab : ℝ) * F ab := fun F => by
      simp [Finsupp.linearCombination_apply, Finsupp.sum, zsmul_eq_mul]
    have key := (hval c hc f' hf' hf1').trans (hval _ hα f' hf' hf1').symm
    rw [Finsupp.linearCombination_mapDomain, hlc, hlc] at key
    refine key.trans (Finset.sum_congr rfl fun ab _ => ?_)
    simp [f', f]

end Surface

end

end Goldman.LiouvilleMeasureSanity
