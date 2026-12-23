/-
The Liouville measures of SU(2) and of Lie groups isomorphic to it.
-/
import Canon.Lemmas.SU2Rep.LiouvilleMeasure
import Canon.Lemmas.WittenVolume.CycleSign
import Canon.Lemmas.WittenVolume.LiouvilleExistence
import Canon.Lemmas.WittenVolume.LiouvilleTransfer
import Canon.Lemmas.WittenVolume.SU2Goldman
import Canon.Lemmas.WittenVolume.SU2Mass

/-!
# The two Liouville measures for `SU(2)`

The library has the Liouville measure of the classes of representations of a surface group twice:
`SU2Rep.liouvilleMeasure` for matrices in `SU(2)`, and `Goldman.IsLiouvilleMeasure` for any Lie
group and any invariant form.  This file proves that they agree.

## Main results

* `Checks.SU2Measure.classHomeomorph`: the two spaces of classes are homeomorphic.
* `Checks.SU2Measure.isLiouvilleMeasure_iff_map_eq`: the two measures agree.
-/

open Function Matrix MeasureTheory Topology Goldman LieGroup WittenVolume
open CharacterVariety (HomConj)
open scoped Manifold ContDiff Matrix.Norms.L2Operator

noncomputable section

namespace Checks.SU2Measure

section Classes

variable (Γ : Type*) [Group Γ] {G : Type*} [TopologicalSpace G] [Group G]
  (ψ : G ≃ₜ* specialUnitaryGroup (Fin 2) ℂ)

/-- The classes of representations in a topological group isomorphic to `SU(2)` are the classes of
representations in `SU(2)`. -/
def classHomeomorph :
    letI := homConjTopology Γ G
    HomConj Γ G ≃ₜ SU2Rep.RepSpace Γ :=
  letI := homConjTopology Γ G
  { toFun := Quotient.map (fun φ => (ψ : G →* specialUnitaryGroup (Fin 2) ℂ).comp φ) (by
      rintro φ _ ⟨h, rfl⟩
      exact ⟨ψ h, MonoidHom.ext fun γ => by simp [SU2Rep.conj]⟩)
    invFun := Quotient.map (fun ρ => (ψ.symm : specialUnitaryGroup (Fin 2) ℂ →* G).comp ρ) (by
      rintro ρ _ ⟨h, rfl⟩
      exact ⟨ψ.symm h, MonoidHom.ext fun γ => by simp [SU2Rep.conj]⟩)
    left_inv := Quotient.ind fun φ => congrArg (Quotient.mk _) (MonoidHom.ext fun γ => by simp)
    right_inv := Quotient.ind fun ρ => congrArg (Quotient.mk _) (MonoidHom.ext fun γ => by simp)
    continuous_toFun := by
      let _ := homTopology Γ G
      let _ := SU2Rep.homTopology Γ
      have h : Continuous fun φ : Γ →* G =>
          (ψ : G →* specialUnitaryGroup (Fin 2) ℂ).comp φ :=
        continuous_iInf_rng.2 fun γ => continuous_induced_rng.2 (ψ.continuous.comp
          ((continuous_apply γ).comp continuous_induced_dom))
      exact continuous_coinduced_dom.2 (Continuous.comp (g := SU2Rep.RepSpace.mk)
        continuous_coinduced_rng h)
    continuous_invFun := by
      let _ := homTopology Γ G
      let _ := SU2Rep.homTopology Γ
      have h : Continuous fun ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ =>
          (ψ.symm : specialUnitaryGroup (Fin 2) ℂ →* G).comp ρ :=
        continuous_induced_rng.2 (continuous_pi fun γ => ψ.symm.continuous.comp
          (continuous_iInf_dom (i := γ) continuous_induced_dom))
      exact continuous_coinduced_dom.2 (Continuous.comp (g := HomConj.mk)
        continuous_coinduced_rng h) }

end Classes

section Group

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type} [TopologicalSpace G] [CompactSpace G] [T2Space G] [ChartedSpace E G] [Group G]
  [LieGroup 𝓘(ℝ, E) ∞ G] (ψ : G ≃ₜ* specialUnitaryGroup (Fin 2) ℂ)

/-- The elements of a group isomorphic to `SU(2)` as matrices. -/
def matrixHom : G →* Matrix (Fin 2) (Fin 2) ℂ :=
  (Submonoid.subtype (specialUnitaryGroup (Fin 2) ℂ)).comp
    (ψ : G →* specialUnitaryGroup (Fin 2) ℂ)

omit [CompactSpace G] [T2Space G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] in
/-- The matrix of a group element depends continuously on the element. -/
theorem continuous_matrixHom : Continuous (matrixHom ψ) :=
  continuous_subtype_val.comp ψ.continuous

omit [CompactSpace G] [T2Space G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] in
/-- Different group elements have different matrices. -/
theorem matrixHom_injective : Injective (matrixHom ψ) :=
  Subtype.val_injective.comp ψ.injective

omit [CompactSpace G] [T2Space G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] in
/-- The Lie algebra of the image. -/
theorem mem_su2_iff_mem_lieAlgebra_matrixHom (X : Matrix (Fin 2) (Fin 2) ℂ) :
    X ∈ SU2Rep.su2 ↔ X ∈ Gauge.lieAlgebra (MonoidHom.mrange (matrixHom ψ)) := by
  rw [mem_su2_iff_mem_lieAlgebra]
  have h : MonoidHom.mrange (matrixHom ψ) =
      MonoidHom.mrange (Submonoid.subtype (specialUnitaryGroup (Fin 2) ℂ)) := by
    rw [matrixHom, MonoidHom.mrange_comp, MonoidHom.mrange_eq_map (Submonoid.subtype _)]
    exact congrArg _ (MonoidHom.mrange_eq_top.2 ψ.surjective)
  rw [h]

omit [CompactSpace G] [T2Space G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] in
/-- The adjoint matrices of the group are those of `SU(2)`. -/
theorem adMatrix_matrixHom (p : G) :
    adMatrix (mem_su2_iff_mem_lieAlgebra_matrixHom ψ) su2Basis p =
      adMatrix mem_su2_iff_mem_lieAlgebra su2Basis (ψ p) :=
  congrArg (LinearMap.toMatrix su2Basis su2Basis) (LinearMap.ext fun X => Subtype.ext (by
    show conjCLM (matrixHom ψ) p X.1 = conjCLM (Submonoid.subtype _) (ψ p) X.1
    simp [conjCLM_apply, matrixHom]))

/-- The orthonormal basis of `su(2)` in the Lie algebra of the group. -/
theorem exists_basis_matrixHom : ∃ b : Module.Basis (Fin 3) ℝ E,
    ∀ w, ofCoordCLM su2Basis w = repDeriv (matrixHom ψ) (b.equivFun.symm w) := by
  have hφ := continuous_matrixHom ψ
  have hinj := matrixHom_injective ψ
  have hr := range_repDeriv (E := E) hφ hinj
  have hmem : ∀ v : E, (repDeriv (matrixHom ψ)).toLinearMap v ∈ SU2Rep.su2 := fun v =>
    (mem_su2_iff_mem_lieAlgebra_matrixHom ψ _).2 (hr ▸ Set.mem_range_self v)
  let Φ : E ≃ₗ[ℝ] SU2Rep.su2 := LinearEquiv.ofBijective
    ((repDeriv (matrixHom ψ)).toLinearMap.codRestrict SU2Rep.su2 hmem)
    ⟨fun v v' h => repDeriv_injective hφ hinj (congrArg Subtype.val h), fun X => by
      obtain ⟨v, hv⟩ := hr.ge ((mem_su2_iff_mem_lieAlgebra_matrixHom ψ _).1 X.2)
      exact ⟨v, Subtype.ext hv⟩⟩
  refine ⟨su2Basis.map Φ.symm, fun w => ?_⟩
  have h : (su2Basis.map Φ.symm).equivFun.symm w = Φ.symm (su2Basis.equivFun.symm w) := by
    simp [Module.Basis.equivFun_symm_apply]
  rw [h]
  exact (congrArg Subtype.val (Φ.apply_symm_apply (su2Basis.equivFun.symm w))).symm

omit [FiniteDimensional ℝ E] [CompactSpace G] [T2Space G] [LieGroup 𝓘(ℝ, E) ∞ G] in
/-- The trace form in the coordinates of the orthonormal basis. -/
theorem re_trace_repDeriv_mul {b : Module.Basis (Fin 3) ℝ E}
    (hb : ∀ w, ofCoordCLM su2Basis w = repDeriv (matrixHom ψ) (b.equivFun.symm w)) (v v' : E) :
    -((repDeriv (matrixHom ψ) v * repDeriv (matrixHom ψ) v').trace).re =
      ∑ i, b.repr v i * b.repr v' i := by
  have h : ∀ v : E, repDeriv (matrixHom ψ) v = ofCoordCLM su2Basis (b.equivFun v) := fun v => by
    rw [hb, LinearEquiv.symm_apply_apply]
  rw [h, h, re_trace_ofCoordCLM_mul]
  rfl

/-- The generators of the surface group are standard generators. -/
theorem isStandardGenerators_surfaceGroup (g : ℕ) :
    SU2Rep.IsStandardGenerators (surfaceA g) (surfaceB g) := by
  have hr : SU2Rep.commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j : Fin g ⊕ Fin g))
      (fun j => FreeGroup.of (Sum.inr j)) g = SurfaceGroup.relator g := by
    rw [SurfaceGroup.relator, SU2Rep.commutatorProd, List.take_of_length_le (by simp)]
    rfl
  have e : FreeGroup.lift (Sum.elim (surfaceA g) (surfaceB g)) =
      PresentedGroup.mk {SurfaceGroup.relator g} := by
    ext (j | j) <;> simp [PresentedGroup.of, surfaceA, surfaceB]
  rw [SU2Rep.IsStandardGenerators, e, hr]
  exact ⟨PresentedGroup.mk_surjective _, QuotientGroup.ker_mk' _⟩

section Density

variable {Γ : Type*} [Group Γ] {n : ℕ}
  {ρ : EuclideanSpace ℝ (Fin n) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
  {x : EuclideanSpace ℝ (Fin n)}
  (hρ : ∀ (γ : Γ) (p q : Fin 2), ContDiffAt ℝ ∞ (fun y => (ρ y γ).1 p q) x)

include hρ in
/-- A family with smooth entries is smooth as a family of matrices. -/
theorem contDiffAt_coe (γ : Γ) : ContDiffAt ℝ ∞ (fun y => (ρ y γ).1) x := by
  have h : (fun y => (ρ y γ).1) =
      fun y => ∑ p, ∑ q, (ρ y γ).1 p q • Matrix.single p q (1 : ℂ) := by
    funext y
    conv_lhs => rw [matrix_eq_sum_single (ρ y γ).1]
    simp
  rw [h]
  exact ContDiffAt.sum fun p _ => ContDiffAt.sum fun q _ => (hρ γ p q).smul contDiffAt_const

include hρ in
/-- The tangents of a family by the derivative of the family of matrices. -/
theorem tangentCocycle_eq (m : Fin n) (γ : Γ) : SU2Rep.tangentCocycle ρ x m γ =
    fderiv ℝ (fun y => (ρ y γ).1) x (EuclideanSpace.single m 1) * ((ρ x γ)⁻¹).1 := by
  rw [SU2Rep.tangentCocycle]
  congr 1
  ext p q
  have h := ((Matrix.entryLinearMap ℝ ℂ p q).toContinuousLinearMap.hasFDerivAt.comp x
    ((contDiffAt_coe hρ γ).differentiableAt (by simp)).hasFDerivAt).fderiv
  exact DFunLike.congr_fun h _

end Density

/-- A family with smooth entries is smooth as a family of representations in the group. -/
theorem contMDiffAt_comp_symm {Γ : Type*} [Group Γ] {n : ℕ}
    {ρ : EuclideanSpace ℝ (Fin n) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hρ : ∀ (γ : Γ) (p q : Fin 2), ContDiffAt ℝ ∞ (fun y => (ρ y γ).1 p q) x) (γ : Γ) :
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) ∞
      (fun y => (ψ.symm : specialUnitaryGroup (Fin 2) ℂ →* G).comp (ρ y) γ) x := by
  refine contMDiffAt_of_contDiffAt_repComp (continuous_matrixHom ψ) (matrixHom_injective ψ) ?_
  refine (contDiffAt_coe hρ γ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
  exact congrArg Subtype.val (ψ.apply_symm_apply (ρ y γ))

/-- The densities of a family of representations in the two groups agree. -/
theorem pairingDensity_eq_familyDensity {B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)}
    (hB : ∀ X Y : E, B X Y =
      -((repDeriv (matrixHom ψ) X * repDeriv (matrixHom ψ) Y).trace).re)
    {Γ : Type} [Group Γ] {g : ℕ} (e : Γ ≃* SurfaceGroup g) {c : Γ × Γ →₀ ℤ}
    (hc : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ f : Γ → Γ → ℝ,
      (∀ a b d, f b d + f a (b * d) = f (a * b) d + f a b) → f 1 1 = 0 →
      Finsupp.linearCombination ℤ (fun ab => f ab.1 ab.2) c =
        s * handleSum (surfaceA g) (surfaceB g) fun a b => f (e.symm a) (e.symm b))
    (k : ℝ) {n : ℕ} {ρ : EuclideanSpace ℝ (Fin n) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hρ : ∀ (γ : Γ) (p q : Fin 2), ContDiffAt ℝ ∞ (fun y => (ρ y γ).1 p q) x) :
    pairingDensity 𝓘(ℝ, E) (k • B) c
        (fun y => (ψ.symm : specialUnitaryGroup (Fin 2) ℂ →* G).comp (ρ y)) x =
      √|k| ^ n * SU2Rep.familyDensity (fun j => e.symm (surfaceA g j))
        (fun j => e.symm (surfaceB g j)) ρ x := by
  obtain ⟨b, hb⟩ := exists_basis_matrixHom (E := E) ψ
  have hι := continuous_matrixHom ψ
  have hinj := matrixHom_injective ψ
  have hval : ∀ y γ, matrixHom ψ ((ψ.symm : specialUnitaryGroup (Fin 2) ℂ →* G).comp (ρ y) γ) =
      (ρ y γ).1 := fun y γ => by simp [matrixHom]
  obtain ⟨H, hH, hd⟩ := exists_pairingDensity_eq_sqrt_det hι hinj
    (mem_su2_iff_mem_lieAlgebra_matrixHom ψ) hb
    (fun v v' => (hB v v').trans (re_trace_repDeriv_mul ψ hb v v'))
    (fun p => by rw [adMatrix_matrixHom]; exact adMatrix_mul_transpose _) e hc k
    (contMDiffAt_comp_symm ψ hρ)
  have hgen : ∀ (φ : Γ →* G) p, genTuple e φ p =
      φ (generatorAt (fun j => e.symm (surfaceA g j)) (fun j => e.symm (surfaceB g j)) p) := by
    rintro φ ⟨j, q⟩
    fin_cases q <;> rfl
  have hab : SU2Rep.IsStandardGenerators (fun j => e.symm (surfaceA g j))
      (fun j => e.symm (surfaceB g j)) :=
    (isStandardGenerators_surfaceGroup g).map_mulEquiv e.symm
  have hτ : ∀ m, SU2Rep.tangentCocycle ρ x m ∈ SU2Rep.cocycles (ρ x) := fun m =>
    SU2Rep.tangentCocycle_mem_cocycles ρ (fun γ p q => (hρ γ p q).differentiableAt (by simp)) m
  have hHτ : ∀ m p, SU2Rep.tangentCocycle ρ x m (generatorAt (fun j => e.symm (surfaceA g j))
      (fun j => e.symm (surfaceB g j)) p) = ofCoordCLM su2Basis fun c => H (p, c) m := by
    intro m p
    have h := hH p m
    simp only [hgen, hval] at h
    rw [tangentCocycle_eq hρ, h, mul_assoc, ← Submonoid.coe_mul, mul_inv_cancel,
      Submonoid.coe_one, mul_one]
  have key : SU2Rep.familyDensity (fun j => e.symm (surfaceA g j)) (fun j => e.symm (surfaceB g j))
      ρ x = √|(Hᵀ * SymplecticVolume.cupMatrix (fun p => adMatrix mem_su2_iff_mem_lieAlgebra
        su2Basis (ρ x (generatorAt (fun j => e.symm (surfaceA g j))
          (fun j => e.symm (surfaceB g j)) p))) * H).det| := by
    rw [← SU2Rep.symplecticDensity_eq_familyDensity hab ρ x (fun m => ⟨_, hτ m⟩) fun _ => rfl]
    exact symplecticDensity_eq_cupMatrix hab (ρ x) (fun m => ⟨_, hτ m⟩) H hHτ
  have hM : (fun i => adMatrix (mem_su2_iff_mem_lieAlgebra_matrixHom ψ) su2Basis
      (genTuple e ((ψ.symm : specialUnitaryGroup (Fin 2) ℂ →* G).comp (ρ x)) i)) =
      fun p => adMatrix mem_su2_iff_mem_lieAlgebra su2Basis
        (ρ x (generatorAt (fun j => e.symm (surfaceA g j))
          (fun j => e.symm (surfaceB g j)) p)) := funext fun p => by
    rw [adMatrix_matrixHom, hgen]
    exact congrArg _ (ψ.apply_symm_apply _)
  rw [hd, key, hM]

omit [CompactSpace G] [T2Space G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] in
/-- The central locus consists of the irreducible representations. -/
theorem mem_centralLocus_iff_isIrreducible {Γ : Type*} [Group Γ] (φ : Γ →* G) :
    φ ∈ centralLocus Γ G ↔
      SU2Rep.IsIrreducible ((ψ : G →* specialUnitaryGroup (Fin 2) ℂ).comp φ) := by
  set ρ := (ψ : G →* specialUnitaryGroup (Fin 2) ℂ).comp φ
  refine Iff.trans ?_ ((SU2Rep.forall_conj_eq_iff_exists_not_commute ρ).trans
    (SU2Rep.forall_invariant_iff_exists_not_commute ρ).symm)
  refine ψ.toEquiv.forall_congr fun h => imp_congr ?_ ?_
  · refine DFunLike.ext_iff.trans (forall_congr' fun γ => ?_)
    rw [← ψ.injective.eq_iff]
    simp only [MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe,
      MulAut.conj_apply, map_mul, map_inv]
    exact Iff.rfl
  · refine Iff.trans ?_ SU2Rep.mem_center_su2_iff
    rw [Subgroup.mem_center_iff, Subgroup.mem_center_iff]
    refine ψ.toEquiv.forall_congr fun k => ?_
    rw [← ψ.injective.eq_iff, map_mul, map_mul]
    exact Iff.rfl

/-- A Liouville measure for the group, read in `SU(2)`, is a Liouville measure there. -/
theorem isLiouvilleMeasure_map {B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)}
    (hB : ∀ X Y : E, B X Y =
      -((repDeriv (matrixHom ψ) X * repDeriv (matrixHom ψ) Y).trace).re)
    {Γ : Type} [Group Γ] {g : ℕ} (e : Γ ≃* SurfaceGroup g) {c : Γ × Γ →₀ ℤ}
    (hc : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ f : Γ → Γ → ℝ,
      (∀ a b d, f b d + f a (b * d) = f (a * b) d + f a b) → f 1 1 = 0 →
      Finsupp.linearCombination ℤ (fun ab => f ab.1 ab.2) c =
        s * handleSum (surfaceA g) (surfaceB g) fun a b => f (e.symm a) (e.symm b))
    (hd : ∀ φ ∈ centralLocus Γ G, Module.finrank ℝ (groupCohomology.H1
      (Rep.of ((LieGroup.adRepresentation 𝓘(ℝ, E) G).comp φ))) = 6 * g - 6)
    {ν : letI := homConjTopology Γ G
      @Measure (HomConj Γ G) (borel (HomConj Γ G))}
    (hν : IsLiouvilleMeasure 𝓘(ℝ, E) ((4 * Real.pi ^ 2)⁻¹ • B) c (centralLocus Γ G) ν)
    [MeasurableSpace (SU2Rep.RepSpace Γ)] [BorelSpace (SU2Rep.RepSpace Γ)] :
    letI := homConjTopology Γ G
    letI : MeasurableSpace (HomConj Γ G) := borel (HomConj Γ G)
    SU2Rep.IsLiouvilleMeasure g (Measure.map (classHomeomorph Γ ψ) ν) := by
  let _ := homConjTopology Γ G
  let _ : MeasurableSpace (HomConj Γ G) := borel (HomConj Γ G)
  have : BorelSpace (HomConj Γ G) := ⟨rfl⟩
  have hmap : ∀ s, Measure.map (classHomeomorph Γ ψ) ν s = ν (classHomeomorph Γ ψ ⁻¹' s) :=
    fun s => (classHomeomorph Γ ψ).toMeasurableEquiv.map_apply s
  refine (((isStandardGenerators_surfaceGroup g).map_mulEquiv e.symm).isLiouvilleMeasure_iff _).2
    ⟨?_, fun V ρ hV hρ hirr hinj W hWV hW => ?_⟩
  · rw [hmap]
    refine measure_mono_null ?_ hν.2.1
    rintro _ hx ⟨φ, hφ, rfl⟩
    exact hx ⟨_, rfl, (mem_centralLocus_iff_isIrreducible ψ φ).1 hφ⟩
  · set σ : EuclideanSpace ℝ (Fin (6 * g - 6)) → Γ →* G :=
      fun y => (ψ.symm : specialUnitaryGroup (Fin 2) ℂ →* G).comp (ρ y) with hσ
    have hσρ : ∀ y, (ψ : G →* specialUnitaryGroup (Fin 2) ℂ).comp (σ y) = ρ y := fun y =>
      MonoidHom.ext fun γ => ψ.apply_symm_apply _
    have hΦ : ∀ y, classHomeomorph Γ ψ (HomConj.mk (σ y)) = SU2Rep.RepSpace.mk (ρ y) := fun y =>
      congrArg SU2Rep.RepSpace.mk (hσρ y)
    have hat : ∀ x ∈ V, ∀ (γ : Γ) (p q : Fin 2), ContDiffAt ℝ ∞ (fun y => (ρ y γ).1 p q) x :=
      fun x hx γ p q => (hρ γ p q).contDiffAt (hV.mem_nhds hx)
    have hpre : classHomeomorph Γ ψ ⁻¹' {x | ∃ y ∈ W, x = SU2Rep.RepSpace.mk (ρ y)} =
        (fun y => HomConj.mk (σ y)) '' W := by
      refine Set.ext fun q => ⟨?_, ?_⟩
      · rintro ⟨y, hy, h⟩
        exact ⟨y, hy, (classHomeomorph Γ ψ).injective ((hΦ y).trans h.symm)⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y, hy, hΦ y⟩
    have hk : √|(4 * Real.pi ^ 2)⁻¹| ^ (6 * g - 6) = ((4 * Real.pi ^ 2) ^ (3 * g - 3))⁻¹ := by
      rw [show 6 * g - 6 = 2 * (3 * g - 3) by omega, pow_mul, Real.sq_sqrt (abs_nonneg _),
        abs_of_nonneg (by positivity), inv_pow]
    have hU : ∀ x ∈ V, σ x ∈ centralLocus Γ G := fun x hx =>
      (mem_centralLocus_iff_isIrreducible ψ _).2 (by rw [hσρ]; exact hirr x hx)
    rw [hmap, hpre, hν.2.2.1 (6 * g - 6) V σ hV ?_ (fun x hx => ⟨hU x hx, hd _ (hU x hx)⟩) W hWV hW
      ?_]
    · refine setLIntegral_congr_fun hW fun x hx => ?_
      rw [pairingDensity_eq_familyDensity ψ hB e hc _ (hat x (hWV hx)), hk]
    · exact fun γ x hx => (contMDiffAt_comp_symm ψ (hat x hx) γ).contMDiffWithinAt
    · exact fun x hx y hy h => hinj (hWV hx) (hWV hy)
        ((hΦ x).symm.trans ((congrArg (classHomeomorph Γ ψ) h).trans (hΦ y)))

end Group

section Surface

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] (oS : Manifold.Orientation (𝓡 2) S) {x : S} {g : ℕ}
  (hS : Surface.IsOfType S g 0 0) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {G : Type} [TopologicalSpace G] [ChartedSpace E G] [Group G]
  [LieGroup 𝓘(ℝ, E) ∞ G] (ψ : G ≃ₜ* specialUnitaryGroup (Fin 2) ℂ)

include hS in
/-- **The two Liouville measures agree.**  For a closed oriented surface, a Lie group isomorphic to
`SU(2)` and the form `-Re tr (X Y) / (4 π²)`, a measure on the classes of representations is the
Liouville measure of `Goldman.IsLiouvilleMeasure` exactly when it is `SU2Rep.liouvilleMeasure` read
through the isomorphism. -/
theorem isLiouvilleMeasure_iff_map_eq (hg : 1 ≤ g)
    {B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)}
    (hB : ∀ X Y : E, B X Y = -((repDeriv (matrixHom ψ) X * repDeriv (matrixHom ψ) Y).trace).re /
      (4 * Real.pi ^ 2))
    {c : (FundamentalGroup S x)ᵐᵒᵖ × (FundamentalGroup S x)ᵐᵒᵖ →₀ ℤ}
    (hc : IsFundamentalGroupCycle oS x c)
    (ν : letI := homConjTopology (FundamentalGroup S x)ᵐᵒᵖ G
      @Measure (HomConj (FundamentalGroup S x)ᵐᵒᵖ G) (borel _))
    [MeasurableSpace (SU2Rep.RepSpace (FundamentalGroup S x)ᵐᵒᵖ)]
    [BorelSpace (SU2Rep.RepSpace (FundamentalGroup S x)ᵐᵒᵖ)] :
    letI := homConjTopology (FundamentalGroup S x)ᵐᵒᵖ G
    letI : MeasurableSpace (HomConj (FundamentalGroup S x)ᵐᵒᵖ G) := borel _
    IsLiouvilleMeasure 𝓘(ℝ, E) B c (centralLocus (FundamentalGroup S x)ᵐᵒᵖ G) ν ↔
      Measure.map (classHomeomorph (FundamentalGroup S x)ᵐᵒᵖ ψ) ν =
        SU2Rep.liouvilleMeasure g (FundamentalGroup S x)ᵐᵒᵖ := by
  let _ := homConjTopology (FundamentalGroup S x)ᵐᵒᵖ G
  let _ : MeasurableSpace (HomConj (FundamentalGroup S x)ᵐᵒᵖ G) := borel _
  have : BorelSpace (HomConj (FundamentalGroup S x)ᵐᵒᵖ G) := ⟨rfl⟩
  have := SU2Rep.compactSpace_su2
  have : CompactSpace G := ψ.toHomeomorph.symm.compactSpace
  have : T2Space G := ψ.toHomeomorph.symm.t2Space
  have := Gauge.simplyConnectedSpace_specialUnitaryGroup_two
  have : ConnectedSpace G := ψ.toHomeomorph.symm.surjective.connectedSpace
    ψ.toHomeomorph.symm.continuous
  have : Finite (Subgroup.center (specialUnitaryGroup (Fin 2) ℂ)) :=
    Nat.finite_of_card_ne_zero (by rw [SU2Rep.natCard_center_su2]; norm_num)
  have : Finite (Subgroup.center G) :=
    Finite.of_equiv _ (Subgroup.centerCongr ψ.toMulEquiv).symm.toEquiv
  obtain ⟨e⟩ := nonempty_fundamentalGroup_mulOpposite_mulEquiv hS x
  obtain ⟨s, hs, hval⟩ := exists_sign_linearCombination_eq_handleSum oS hS hg e
  have hval' := hval c hc
  set B₀ : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) := (4 * Real.pi ^ 2) • B with hB₀
  have hpi : 4 * Real.pi ^ 2 ≠ 0 := by positivity
  have hB0 : ∀ X Y : E, B₀ X Y =
      -((repDeriv (matrixHom ψ) X * repDeriv (matrixHom ψ) Y).trace).re := fun X Y => by
    show (4 * Real.pi ^ 2) * B X Y = _
    rw [hB, mul_div_cancel₀ _ hpi]
  have hBk : B = (4 * Real.pi ^ 2)⁻¹ • B₀ := by
    rw [hB₀, smul_smul, inv_mul_cancel₀ hpi, one_smul]
  obtain ⟨b, hb⟩ := exists_basis_matrixHom (E := E) ψ
  have hBb : ∀ X Y : E, B₀ X Y = ∑ i, b.repr X i * b.repr Y i := fun X Y =>
    (hB0 X Y).trans (re_trace_repDeriv_mul ψ hb X Y)
  have hsymm : B₀.IsSymm := ⟨fun X Y => by
    refine (hBb X Y).trans (Eq.trans ?_ (hBb Y X).symm)
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _⟩
  have hpos : ∀ X, X ≠ 0 → 0 < B₀ X X := fun X hX => by
    obtain ⟨i, hi⟩ : ∃ i, b.repr (@id E X) i ≠ 0 := by
      by_contra! h
      exact hX (b.repr.map_eq_zero_iff.1 (Finsupp.ext h))
    rw [show B₀ X X = _ from hBb X X]
    exact Finset.sum_pos' (fun i _ => mul_self_nonneg _) ⟨i, Finset.mem_univ i, mul_self_pos.2 hi⟩
  have hinv : ∀ (h : G) X Y, B₀ (LieGroup.adRepresentation 𝓘(ℝ, E) G h X)
      (LieGroup.adRepresentation 𝓘(ℝ, E) G h Y) = B₀ X Y := fun h X Y => by
    refine (hB0 _ _).trans (Eq.trans ?_ (hB0 X Y).symm)
    have h1 : matrixHom ψ h⁻¹ * matrixHom ψ h = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    have hAd := repDeriv_adRepresentation (E := E) (continuous_matrixHom ψ) h
    have htr : ∀ P Q : Matrix (Fin 2) (Fin 2) ℂ, (matrixHom ψ h * P * matrixHom ψ h⁻¹ *
        (matrixHom ψ h * Q * matrixHom ψ h⁻¹)).trace = (P * Q).trace := fun P Q => by
      rw [show matrixHom ψ h * P * matrixHom ψ h⁻¹ * (matrixHom ψ h * Q * matrixHom ψ h⁻¹) =
        matrixHom ψ h * P * (matrixHom ψ h⁻¹ * matrixHom ψ h) * Q * matrixHom ψ h⁻¹ by
          simp only [mul_assoc], h1, mul_one, trace_mul_comm, ← mul_assoc, ← mul_assoc, h1, one_mul]
    exact (congrArg₂ (fun P Q : Matrix (Fin 2) (Fin 2) ℂ => -((P * Q).trace).re) (hAd X)
      (hAd Y)).trans (by rw [htr])
  obtain ⟨ν₀, hν₀, -⟩ := exists_isLiouvilleMeasure_centralLocus e B₀ hsymm hpos hinv
    (k := (4 * Real.pi ^ 2)⁻¹) (by positivity) c (fun h => hc.linearCombination_coboundary oS hS h)
    (r := s) (by rcases hs with rfl | rfl <;> norm_num) hval'
  have hd : ∀ φ ∈ centralLocus (FundamentalGroup S x)ᵐᵒᵖ G, Module.finrank ℝ (groupCohomology.H1
      (Rep.of ((LieGroup.adRepresentation 𝓘(ℝ, E) G).comp φ))) = 6 * g - 6 := by
    let B' : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := B₀
    let Bc : E →L[ℝ] E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      ((LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] E →L[ℝ] ℝ).toLinearMap ∘ₗ B')
    refine (exists_isSmoothQuotient_centralLocus e Bc ?_ ?_ ?_ ?_).2
    · exact fun k X Y => (congrArg₂ (fun v w : E => B' v w) (adRepresentation_apply (E := E) k X)
        (adRepresentation_apply (E := E) k Y)).symm.trans (hinv k X Y)
    · exact fun X Y => hsymm.eq X Y
    · exact fun X hX => by_contra fun h => (hpos X h).ne' (hX X)
    · rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
      omega
  have hmap := fun {ν} => isLiouvilleMeasure_map ψ hB0 e ⟨s, hs, hval'⟩ hd (ν := ν)
  constructor
  · intro hν
    rw [hBk] at hν
    exact (hmap hν).eq_liouvilleMeasure
  · intro hν
    have h : ν = ν₀ := MeasurableEquiv.map_measurableEquiv_injective
      (classHomeomorph (FundamentalGroup S x)ᵐᵒᵖ ψ).toMeasurableEquiv
      (hν.trans (hmap hν₀).eq_liouvilleMeasure.symm)
    rw [hBk, h]
    exact hν₀

end Surface

end Checks.SU2Measure

end
