/-
The coordinate ring of a root datum is the ring of regular functions on the reductive group of
matrices with this root datum.
-/
import Canon.ChainFactorization.ClassicalFunctions
import Canon.Lemmas.LinearAlgebraicGroup.HasRootDatum
import Canon.Lemmas.LinearAlgebraicGroup.Integration
import Canon.Lemmas.LinearAlgebraicGroup.RationalWeights

/-!
# The coordinate ring of a root datum as the functions on a group of matrices

Let `G` be a connected reductive group of matrices and `D` its root datum.  The ring
`ClassicalFunctions D` consists of functionals on the enveloping algebra `U(𝔤)`, the matrix
coefficients of its finite-dimensional modules with weights in the weight lattice.  These modules
are the differentials of the rational representations `R` of `G`, and a vector and a linear form of
such a module give both a functional `a ↦ ψ (a v)` on `U(𝔤)` and a regular function
`g ↦ ψ (R g v)` on `G`.  As `G` is connected, a subspace is stable under `G` if and only if it is
stable under `U(𝔤)`, so the functional and the function determine each other.  Every regular
function on `G` is such a coefficient, as the matrix entries and the inverse of the determinant are.

* `ChainFactorization.ClassicalFunctions.exists_algHom_groupFunctions`: `ClassicalFunctions D` is
  the Hopf algebra of the regular functions on `G`.
-/

noncomputable section

open scoped Matrix.Norms.L2Operator TensorProduct
open LinearAlgebraicGroup QuantumGroup QuantumGroup.ReductiveDatum
  QuantumGroup.ReductiveDatum.envelopingAlgebra Published2.ReductiveGroup WithConv

attribute [local instance] LieRing.ofAssociativeRing

namespace ChainFactorization

namespace GroupFunctions

variable {n : Type*} [Fintype n] [DecidableEq n] {I : Type*} [Fintype I] {Λ : Type*}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {G T : Subgroup (GL n ℂ)}
  {D : ReductiveDatum I Λ} {w : Λ →+ Module.Dual ℂ (lieSubalgebra G T)}
  {φ : D.lieAlgebra ℂ →ₗ⁅ℂ⁆ lieAlgebra G}

/-- The rational representation `R` of the group integrates the module `M` of the enveloping
algebra: its differential is the action of the Lie algebra on `M`. -/
def Integrates (φ : D.lieAlgebra ℂ →ₗ⁅ℂ⁆ lieAlgebra G) (M : Hopf.FDRep ℂ (D.envelopingAlgebra ℂ))
    (R : Representation ℂ G M.V) : Prop :=
  IsRational G R ∧ ∃ σ : lieAlgebra G →ₗ⁅ℂ⁆ Module.End ℂ M.V,
    IsDifferential G R σ ∧ ∀ x, M.ρ (ι D ℂ x) = σ (φ x)

variable {M N : Hopf.FDRep ℂ (D.envelopingAlgebra ℂ)} {R : Representation ℂ G M.V}
  {S : Representation ℂ G N.V}

/-- The direct sum of two modules. -/
abbrev directSum (M N : Hopf.FDRep ℂ (D.envelopingAlgebra ℂ)) :
    Hopf.FDRep ℂ (D.envelopingAlgebra ℂ) where
  V := M.V × N.V
  ρ := Hopf.prodRep M.ρ N.ρ

/-- A direct sum of representations integrates the direct sum of the modules. -/
theorem Integrates.directSum (hR : Integrates φ M R) (hS : Integrates φ N S) :
    Integrates φ (directSum M N) (R.prod S) := by
  obtain ⟨hr, σ, hd, hσ⟩ := hR
  obtain ⟨hr', τ, hd', hτ⟩ := hS
  refine ⟨fun v ψ => ?_, prodHom σ τ, fun A γ hγ v ψ => ?_, fun x => LinearMap.ext fun v => ?_⟩
  · obtain ⟨f, hf, hfR⟩ := hr v.1 (ψ ∘ₗ LinearMap.inl ℂ M.V N.V)
    obtain ⟨f', hf', hfS⟩ := hr' v.2 (ψ ∘ₗ LinearMap.inr ℂ M.V N.V)
    refine ⟨f + f', add_mem hf hf', fun g => ?_⟩
    rw [Pi.add_apply, ← hfR, ← hfS]
    simp [Representation.prod, ← map_add]
  · have h := (hd A γ hγ v.1 (ψ ∘ₗ LinearMap.inl ℂ M.V N.V)).add
      (hd' A γ hγ v.2 (ψ ∘ₗ LinearMap.inr ℂ M.V N.V))
    simp only [LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply, ← map_add,
      Prod.mk_add_mk, add_zero, zero_add] at h
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    simp [Representation.prod, ← map_add]
  · exact Prod.ext (LinearMap.congr_fun (hσ x) v.1) (LinearMap.congr_fun (hτ x) v.2)

open CategoryTheory MonoidalCategory in
/-- A tensor product of representations integrates the tensor product of the modules. -/
theorem Integrates.tensor (hR : Integrates φ M R) (hS : Integrates φ N S) :
    Integrates φ (M ⊗ N) (R.tprod S) := by
  obtain ⟨hr, σ, hd, hσ⟩ := hR
  obtain ⟨hr', τ, hd', hτ⟩ := hS
  refine ⟨isRational_tprod G hr hr', tensorHom σ τ, isDifferential_tprod G hd hd',
    fun x => TensorProduct.ext' fun v v' => ?_⟩
  have e : (M ⊗ N).ρ (ι D ℂ x) = Hopf.tensorRep M.ρ N.ρ (ι D ℂ x) := rfl
  rw [e, Hopf.tensorRep_apply, comul_ι]
  simp only [map_add, Algebra.TensorProduct.map_tmul, map_one, hσ, hτ]
  rfl

open CategoryTheory MonoidalCategory in
/-- The trivial representation integrates the trivial module. -/
theorem integrates_unit : Integrates φ (𝟙_ (Hopf.FDRep ℂ (D.envelopingAlgebra ℂ)))
    (Representation.trivial ℂ G ℂ) :=
  ⟨isRational_trivial G, 0, isDifferential_trivial G, fun x => LinearMap.ext fun c => by
    change Coalgebra.counit (R := ℂ) (ι D ℂ x) * c = 0
    rw [counit_ι, zero_mul]⟩

/-- A module with weights in the weight lattice integrates to a representation of the group. -/
theorem exists_integrates (h : HasRootDatum G T D w φ) (hM : isGroupRep D M) :
    ∃ R : Representation ℂ G M.V, Integrates φ M R := by
  obtain ⟨t, ht, hφ⟩ := h.exists_coweightHom
  let e := LieEquiv.ofBijective φ h.bijective
  let σ₀ : D.lieAlgebra ℂ →ₗ⁅ℂ⁆ Module.End ℂ M.V :=
    { M.ρ.toLinearMap ∘ₗ ιLinear D ℂ with
      map_lie' := fun {x y} => by
        change M.ρ (ι D ℂ ⁅x, y⁆) = _
        rw [ι_lie, map_sub, map_mul, map_mul]
        rfl }
  let σ : lieAlgebra G →ₗ⁅ℂ⁆ Module.End ℂ M.V := σ₀.comp e.symm.toLieHom
  have hσ : ∀ x, M.ρ (ι D ℂ x) = σ (φ x) := fun x => by
    change _ = σ₀ (e.symm (e x))
    rw [LieEquiv.symm_apply_apply]
    rfl
  have hle : ∀ x, weightSpace D ℂ M.ρ x ≤ torusEigen T σ (w x) := fun x v hv =>
    mem_torusEigen.2 fun H => by
      have hH := Published5.GroupRootDatum.eq_sum_coweight h.isMaximalTorus h.range_eq ht H
      have hx := congrArg (fun y => w y H) ((Module.Free.chooseBasis ℤ Λ).sum_repr x)
      simp only [map_sum, map_zsmul, LinearMap.sum_apply, LinearMap.smul_apply] at hx
      conv_lhs => rw [hH]
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, map_sum, map_smul, ← hφ, ← hσ,
        LinearMap.sum_apply, LinearMap.smul_apply, mem_weightSpace.1 hv]
      rw [← hx, Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul, mul_comm, zsmul_eq_mul]
      rfl
  obtain ⟨R, hR, hd⟩ := isIntegrable_of_iSup_torusEigen h.isReductive h.isConnected
    h.isMaximalTorus σ (eq_top_iff.2 (hM.ge.trans (iSup_le fun x =>
      (hle x).trans (le_iSup₂_of_le (w x) (h.range_eq ▸ ⟨x, rfl⟩) le_rfl))))
  exact ⟨R, hR, σ, hd, hσ⟩

/-- The weights of a representation of the group lie in the weight lattice. -/
theorem Integrates.isGroupRep (h : HasRootDatum G T D w φ) (hR : Integrates φ M R) :
    isGroupRep D M := by
  obtain ⟨hr, σ, hd, hσ⟩ := hR
  obtain ⟨P, hP⟩ := h.isMaximalTorus.1.2.2
  have hsup := hd.iSup_iInf_eigenspace_characterLattice hr h.isMaximalTorus.2.1
    h.isMaximalTorus.1.1 hP
  refine eq_top_iff.2 (hsup.ge.trans (iSup_le fun ⟨l, hl⟩ => ?_))
  obtain ⟨x, rfl⟩ : l ∈ w.range := h.range_eq ▸ hl
  refine le_iSup_of_le x fun v hv => mem_weightSpace.2 fun μ => ?_
  obtain ⟨H, hH, hw⟩ := h.exists_coweight μ
  have := (Submodule.mem_iInf _).1 hv H
  rw [Module.End.mem_eigenspace_iff] at this
  rw [hσ, ← hH, this, hw]

/-- **A coefficient vanishes on the enveloping algebra if and only if it vanishes on the group**, as
the group is connected. -/
theorem Integrates.coeff_eq_zero_iff (h : HasRootDatum G T D w φ) (hR : Integrates φ M R) (v : M.V)
    (ψ : Module.Dual ℂ M.V) : M.coeff v ψ = 0 ↔ ∀ g, ψ (R g v) = 0 := by
  obtain ⟨hr, σ, hd, hσ⟩ := hR
  constructor
  · intro h0 g
    let S : Submodule ℂ M.V := LinearMap.range (M.ρ.toLinearMap.flip v)
    have hS : IsStable σ S := by
      rintro A _ ⟨u, rfl⟩
      obtain ⟨x, rfl⟩ := h.surjective A
      refine ⟨ι D ℂ x * u, ?_⟩
      rw [← hσ]
      exact congrArg (fun f : Module.End ℂ M.V => f v) (map_mul M.ρ (ι D ℂ x) u)
    obtain ⟨u, hu⟩ := hS.le_comap_of_isConnected h.isReductive.1 h.isConnected hr hd g
      (⟨1, congrArg (fun f : Module.End ℂ M.V => f v) (map_one M.ρ)⟩ : v ∈ S)
    rw [← hu]
    exact LinearMap.congr_fun h0 u
  · intro h0
    let S : Submodule ℂ M.V := Submodule.span ℂ (Set.range fun g => R g v)
    have hS : ∀ g, ∀ s ∈ S, R g s ∈ S := fun g s hs => by
      induction hs using Submodule.span_induction with
      | mem s hs =>
        obtain ⟨k, rfl⟩ := hs
        exact Submodule.subset_span ⟨g * k,
          congrArg (fun f : Module.End ℂ M.V => f v) (map_mul R g k)⟩
      | zero => rw [map_zero]; exact zero_mem _
      | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
      | smul c a _ ha => rw [map_smul]; exact S.smul_mem c ha
    have hσS : ∀ A, ∀ s ∈ S, σ A s ∈ S := fun A s hs => by
      by_contra hne
      obtain ⟨χ, hχ, hχS⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hne inferInstance
      obtain ⟨γ, hγ⟩ := exists_oneParameter_of_isClosed_zariski h.isReductive.1 A
      refine hχ ((hd A γ hγ s χ).unique ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq
        (.of_forall fun t => ?_)))
      rw [← Submodule.mem_bot ℂ, ← hχS]
      exact Submodule.mem_map_of_mem (hS _ s hs)
    have hψ : S ≤ LinearMap.ker ψ := Submodule.span_le.2 (by rintro _ ⟨g, rfl⟩; exact h0 g)
    refine LinearMap.ext fun u => hψ ?_
    have hx : ∀ x, ∀ s ∈ S, M.ρ (ι D ℂ x) s ∈ S := fun x s hs => by
      rw [hσ]
      exact hσS _ s hs
    exact map_mem_of_generators M.ρ S (fun _ => hx _) (fun _ => hx _) (fun _ => hx _) u
      (Submodule.subset_span ⟨1,
        congrArg (fun f : Module.End ℂ M.V => f v) (map_one R)⟩)

open CategoryTheory MonoidalCategory in
/-- The pairs of a functional on the enveloping algebra and a function on the group that are the
same coefficient of a representation. -/
def graph (φ : D.lieAlgebra ℂ →ₗ⁅ℂ⁆ lieAlgebra G) :
    Subalgebra ℂ (ClassicalFunctions D × (G → ℂ)) where
  carrier := {p | ∃ (M : Hopf.FDRep ℂ (D.envelopingAlgebra ℂ)) (R : Representation ℂ G M.V)
    (v : M.V) (ψ : Module.Dual ℂ M.V), Integrates φ M R ∧ p.1.1 = toConv (M.coeff v ψ) ∧
      ∀ g, p.2 g = ψ (R g v)}
  mul_mem' := by
    rintro ⟨a, f⟩ ⟨b, k⟩ ⟨M, R, v, ψ, hR, ha, hf⟩ ⟨N, S, v', ψ', hS, hb, hk⟩
    refine ⟨M ⊗ N, R.tprod S, v ⊗ₜ v', TensorProduct.dualDistrib ℂ M.V N.V (ψ ⊗ₜ ψ'),
      hR.tensor hS, ?_, fun g => ?_⟩
    · exact (congrArg₂ (· * ·) ha hb).trans (Hopf.FDRep.toConv_coeff_mul_toConv_coeff M N v ψ v' ψ')
    · exact congrArg₂ (· * ·) (hf g) (hk g)
  add_mem' := by
    rintro ⟨a, f⟩ ⟨b, k⟩ ⟨M, R, v, ψ, hR, ha, hf⟩ ⟨N, S, v', ψ', hS, hb, hk⟩
    refine ⟨directSum M N, R.prod S, (v, v'), ψ.coprod ψ', hR.directSum hS, ?_, fun g => ?_⟩
    · exact congrArg₂ (· + ·) ha hb
    · exact congrArg₂ (· + ·) (hf g) (hk g)
  algebraMap_mem' c := by
    refine ⟨𝟙_ _, _, (1 : ℂ), c • (LinearMap.id : ℂ →ₗ[ℂ] ℂ), integrates_unit, ?_, fun g => ?_⟩
    · have e : ((algebraMap ℂ (ClassicalFunctions D) c).1 :
          WithConv (D.envelopingAlgebra ℂ →ₗ[ℂ] ℂ)) = c • 1 := Algebra.algebraMap_eq_smul_one c
      exact e.trans (congrArg (c • ·) Hopf.FDRep.one_eq_toConv_coeff)
    · simp

theorem mem_graph {a : ClassicalFunctions D} {f : G → ℂ} : (a, f) ∈ graph φ ↔
    ∃ (M : Hopf.FDRep ℂ (D.envelopingAlgebra ℂ)) (R : Representation ℂ G M.V)
      (v : M.V) (ψ : Module.Dual ℂ M.V), Integrates φ M R ∧ a.1 = toConv (M.coeff v ψ) ∧
        ∀ g, f g = ψ (R g v) :=
  Iff.rfl

/-- The function on the group and the functional determine each other. -/
theorem eq_zero_iff_of_mem_graph (h : HasRootDatum G T D w φ) {a : ClassicalFunctions D}
    {f : G → ℂ} (hp : (a, f) ∈ graph φ) : a = 0 ↔ f = 0 := by
  obtain ⟨M, R, v, ψ, hR, ha, hf⟩ := mem_graph.1 hp
  have h1 : a = 0 ↔ M.coeff v ψ = 0 :=
    ⟨fun e => congrArg ofConv (ha.symm.trans (congrArg Subtype.val e)),
      fun e => Subtype.ext (ha.trans (congrArg toConv e))⟩
  rw [h1, hR.coeff_eq_zero_iff h, funext_iff]
  exact forall_congr' fun g => by rw [hf, Pi.zero_apply]

/-- A functional in the coordinate ring is a function on the group. -/
theorem exists_mem_graph (h : HasRootDatum G T D w φ) (a : ClassicalFunctions D) :
    ∃ f, (a, f) ∈ graph φ := by
  obtain ⟨x, hx⟩ := a
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨M, hM, v, ψ, rfl⟩ := hx
    obtain ⟨R, hR⟩ := exists_integrates h hM
    exact ⟨_, M, R, v, ψ, hR, rfl, fun g => rfl⟩
  | zero => exact ⟨_, zero_mem (graph φ)⟩
  | add x y _ _ hx hy =>
    obtain ⟨f, hf⟩ := hx
    obtain ⟨k, hk⟩ := hy
    exact ⟨_, add_mem hf hk⟩
  | smul c x _ hx =>
    obtain ⟨f, hf⟩ := hx
    exact ⟨_, (graph φ).smul_mem hf c⟩

/-- The coefficients of a rational representation. -/
theorem exists_mem_graph_of_isRational (h : HasRootDatum G T D w φ) {V : Type*} [AddCommGroup V]
    [Module ℂ V] [Module.Finite ℂ V] {R : Representation ℂ G V} (hR : IsRational G R) (v : V)
    (ψ : Module.Dual ℂ V) : ∃ a, (a, fun g : G => ψ (R g v)) ∈ graph φ := by
  let e := (Module.finBasis ℂ V).equivFun
  let R' : Representation ℂ G (Fin (Module.finrank ℂ V) → ℂ) :=
    { toFun := fun g => e.toLinearMap ∘ₗ R g ∘ₗ e.symm.toLinearMap
      map_one' := LinearMap.ext fun v => by simp
      map_mul' := fun g k => LinearMap.ext fun v => by simp }
  have hR' : IsRational G R' := fun v ψ => hR (e.symm v) (ψ ∘ₗ e.toLinearMap)
  obtain ⟨σ, hσ⟩ := hR'.exists_lieHom_isDifferential h.isReductive.1
  let M : Hopf.FDRep ℂ (D.envelopingAlgebra ℂ) :=
    { V := Fin (Module.finrank ℂ V) → ℂ
      ρ := lift D ℂ (σ.comp φ) }
  have hM : Integrates φ M R' := ⟨hR', σ, hσ, lift_ι D ℂ (σ.comp φ)⟩
  refine ⟨⟨_, Hopf.FDRep.toConv_coeff_mem_coeffSpan (hM.isGroupRep h) (e v)
    (ψ ∘ₗ e.symm.toLinearMap)⟩, M, R', _, _, hM, rfl, fun g => ?_⟩
  simp [R']

/-- A regular function is a coefficient. -/
theorem exists_mem_graph_of_regular (h : HasRootDatum G T D w φ) {F : GL n ℂ → ℂ}
    (hF : F ∈ regularFunctions n ℂ) : ∃ a, (a, fun g : G => F g) ∈ graph φ := by
  induction hF using Algebra.adjoin_induction with
  | mem F hF =>
    obtain ⟨p, rfl⟩ | rfl := hF
    · let R : Representation ℂ G (n → ℂ) :=
        { toFun := fun g => Matrix.toLin' ((g : GL n ℂ) : Matrix n n ℂ)
          map_one' := LinearMap.ext fun v => by simp
          map_mul' := fun g k => LinearMap.ext fun v => by simp }
      have hR : IsRational G R := fun v ψ =>
        ⟨∑ i, ∑ j, (v j * ψ fun l => if i = l then 1 else 0) •
          fun g : GL n ℂ => (g : Matrix n n ℂ) i j,
          sum_mem fun i _ => sum_mem fun j _ => Subalgebra.smul_mem _
            (entry_mem_regularFunctions ℂ i j) _, fun g => by
          rw [LinearMap.pi_apply_eq_sum_univ ψ]
          simp [R, Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc, mul_comm, mul_left_comm]⟩
      obtain ⟨a, ha⟩ := exists_mem_graph_of_isRational h hR (Pi.single p.2 1) (LinearMap.proj p.1)
      exact ⟨a, by simpa [R] using ha⟩
    · let R : Representation ℂ G ℂ :=
        { toFun := fun g => ((g : GL n ℂ) : Matrix n n ℂ).det⁻¹ • LinearMap.id
          map_one' := LinearMap.ext fun v => by simp
          map_mul' := fun g k => LinearMap.ext fun v => by simp; ring }
      have hR : IsRational G R := fun v ψ =>
        ⟨ψ v • fun g : GL n ℂ => (g : Matrix n n ℂ).det⁻¹,
          Subalgebra.smul_mem _ (det_inv_mem_regularFunctions ℂ) _, fun g =>
            (map_smul ψ _ v).trans (mul_comm _ _)⟩
      obtain ⟨a, ha⟩ := exists_mem_graph_of_isRational h hR 1 LinearMap.id
      exact ⟨a, by simpa [R] using ha⟩
  | algebraMap c => exact ⟨_, (graph φ).algebraMap_mem c⟩
  | add F K _ _ hF hK =>
    obtain ⟨a, ha⟩ := hF
    obtain ⟨b, hb⟩ := hK
    exact ⟨_, add_mem ha hb⟩
  | mul F K _ _ hF hK =>
    obtain ⟨a, ha⟩ := hF
    obtain ⟨b, hb⟩ := hK
    exact ⟨_, mul_mem ha hb⟩

/-- The coefficient of a module with weights in the weight lattice. -/
def coefficient (hM : isGroupRep D M) (v : M.V) (ψ : Module.Dual ℂ M.V) : ClassicalFunctions D :=
  ⟨toConv (M.coeff v ψ), Hopf.FDRep.toConv_coeff_mem_coeffSpan hM v ψ⟩

/-- The coproduct of a coefficient. -/
theorem comul_coefficient (hM : isGroupRep D M) (v : M.V) (ψ : Module.Dual ℂ M.V) :
    Coalgebra.comul (R := ℂ) (coefficient hM v ψ) =
      ∑ i, coefficient hM (Module.finBasis ℂ M.V i) ψ ⊗ₜ[ℂ]
        coefficient hM v ((Module.finBasis ℂ M.V).coord i) := by
  refine Hopf.DualSubalgebra.comul_eq
    (Hopf.FDRep.isClosed_coeffSubalgebra (isGroupRep_dual D)) fun x y => ?_
  refine (LinearMap.congr_fun (map_sum (Hopf.DualSubalgebra.tensor
    (Hopf.FDRep.coeffSubalgebra (isGroupRep D))) _ _) _).trans ?_
  rw [LinearMap.sum_apply]
  exact (Hopf.FDRep.coeff_mul_eq_sum M v ψ x y).symm

end GroupFunctions

open GroupFunctions

variable {n : Type*} [Fintype n] [DecidableEq n] {I : Type*} [Fintype I] {Λ : Type*}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {G T : Subgroup (GL n ℂ)}
  {D : ReductiveDatum I Λ} {w : Λ →+ Module.Dual ℂ (lieSubalgebra G T)}
  {φ : D.lieAlgebra ℂ →ₗ⁅ℂ⁆ lieAlgebra G}

/-- **The coordinate ring of a root datum is the ring of regular functions on the group.**  Let `G`
be a connected reductive group of matrices with root datum `D`.  Then `ClassicalFunctions D` is the
algebra of the functions on `G` that are restrictions of regular functions on `GL n ℂ`, with the
pointwise product.  Its coproduct, counit and antipode are the transposes of the product, the unit
and the inverse of `G`.  The coefficient of a module `V` at a vector `v` and a linear form `ψ` is
the function `g ↦ ψ (R g v)`, for the rational representation `R` of `G` on `V` whose differential
is the action of the Lie algebra. -/
theorem ClassicalFunctions.exists_algHom_groupFunctions (h : HasRootDatum G T D w φ) :
    ∃ e : ClassicalFunctions D →ₐ[ℂ] (G → ℂ), Function.Injective e ∧
      (∀ f, f ∈ e.range ↔ ∃ F ∈ regularFunctions n ℂ, ∀ g : G, f g = F g) ∧
      (∀ a g k, e a (g * k) = LinearMap.mul' ℂ ℂ (TensorProduct.map
        (LinearMap.proj g ∘ₗ e.toLinearMap) (LinearMap.proj k ∘ₗ e.toLinearMap)
          (Coalgebra.comul a))) ∧
      (∀ a, (Coalgebra.counit : ClassicalFunctions D →ₗ[ℂ] ℂ) a = e a 1) ∧
      (∀ a g, e (HopfAlgebra.antipode ℂ a) g = e a g⁻¹) ∧
      ∀ (V : ClassicalRep D ℂ) [Module.Finite ℂ V.V], ∃ R : Representation ℂ G V.V,
        IsRational G R ∧ (∃ σ : lieAlgebra G →ₗ⁅ℂ⁆ Module.End ℂ V.V, IsDifferential G R σ ∧
          ∀ x, V.ρ (ι D ℂ x) = σ (φ x)) ∧ ∀ v ψ g, e (coeff V v ψ) g = ψ (R g v) := by
  have hinj : ∀ p ∈ graph φ, p.1 = 0 → p = 0 := fun p hp h1 =>
    Prod.ext h1 ((eq_zero_iff_of_mem_graph h hp).1 h1)
  let π : graph φ →ₐ[ℂ] ClassicalFunctions D := (AlgHom.fst ℂ _ _).comp (graph φ).val
  have hπ : Function.Bijective π := by
    refine ⟨(injective_iff_map_eq_zero π).2 fun p hp => Subtype.ext (hinj p p.2 hp),
      fun a => ?_⟩
    obtain ⟨f, hf⟩ := exists_mem_graph h a
    exact ⟨⟨_, hf⟩, rfl⟩
  let e : ClassicalFunctions D →ₐ[ℂ] (G → ℂ) :=
    (AlgHom.snd ℂ _ _).comp ((graph φ).val.comp (AlgEquiv.ofBijective π hπ).symm.toAlgHom)
  have he : ∀ {a f}, (a, f) ∈ graph φ → e a = f := fun {a f} hp => by
    have h1 : (AlgEquiv.ofBijective π hπ).symm a = ⟨(a, f), hp⟩ :=
      (AlgEquiv.symm_apply_eq _).2 rfl
    exact congrArg (fun p : graph φ => p.1.2) h1
  have hcoeff : ∀ a : ClassicalFunctions D, ∃ (M : Hopf.FDRep ℂ (D.envelopingAlgebra ℂ))
      (R : Representation ℂ G M.V) (hM : isGroupRep D M) (v : M.V) (ψ : Module.Dual ℂ M.V),
        a = coefficient hM v ψ ∧ ∀ v ψ g, e (coefficient hM v ψ) g = ψ (R g v) := fun a => by
    obtain ⟨f, M, R, v, ψ, hR, ha, hfR⟩ := exists_mem_graph h a
    exact ⟨M, R, hR.isGroupRep h, v, ψ, Subtype.ext ha, fun v ψ g =>
      congrFun (he (mem_graph.2 ⟨M, R, v, ψ, hR, rfl, fun g => rfl⟩)) g⟩
  have hmul : ∀ a g k, e a (g * k) = LinearMap.mul' ℂ ℂ (TensorProduct.map
      (LinearMap.proj g ∘ₗ e.toLinearMap) (LinearMap.proj k ∘ₗ e.toLinearMap)
        (Coalgebra.comul a)) := fun a g k => by
    obtain ⟨M, R, hM, v, ψ, rfl, hR⟩ := hcoeff a
    rw [comul_coefficient, map_sum, map_sum, hR, map_mul, Module.End.mul_apply]
    conv_lhs => rw [← (Module.finBasis ℂ M.V).sum_repr (R k v), map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, smul_eq_mul, mul_comm]
    exact congrArg₂ (· * ·) (hR _ ψ g).symm (hR v ((Module.finBasis ℂ M.V).coord i) k).symm
  have hone : ∀ a, Coalgebra.counit (R := ℂ) a = e a 1 := fun a => by
    obtain ⟨M, R, hM, v, ψ, rfl, hR⟩ := hcoeff a
    rw [hR, map_one]
    exact congrArg (fun f : Module.End ℂ M.V => ψ (f v)) (map_one M.ρ)
  refine ⟨e, (injective_iff_map_eq_zero e).2 fun a ha => ?_, fun f => ⟨?_, ?_⟩, hmul, hone, ?_, ?_⟩
  · obtain ⟨f, hf⟩ := exists_mem_graph h a
    exact (eq_zero_iff_of_mem_graph h hf).2 ((he hf).symm.trans ha)
  · rintro ⟨a, rfl⟩
    obtain ⟨f, hf⟩ := exists_mem_graph h a
    obtain ⟨M, R, v, ψ, hR, -, hfR⟩ := mem_graph.1 hf
    obtain ⟨F, hF, hFR⟩ := hR.1 v ψ
    exact ⟨F, hF, fun g => (congrFun (he hf) g).trans ((hfR g).trans (hFR g))⟩
  · rintro ⟨F, hF, hf⟩
    obtain ⟨a, ha⟩ := exists_mem_graph_of_regular h hF
    exact ⟨a, (he ha).trans (funext fun g => (hf g).symm)⟩
  · let χ : G →* WithConv (ClassicalFunctions D →ₐ[ℂ] ℂ) :=
      { toFun := fun g => toConv ((Pi.evalAlgHom ℂ _ g).comp e)
        map_one' := WithConv.ext (AlgHom.ext fun a => (hone a).symm)
        map_mul' := fun g k => WithConv.ext (AlgHom.ext fun a => hmul a g k) }
    intro a g
    exact (DFunLike.congr_fun (congrArg ofConv (map_inv χ g)) a).symm
  · intro V _
    obtain ⟨R, hR⟩ := exists_integrates h (isGroupRep_of_classicalRep D V)
    exact ⟨R, hR.1, hR.2, fun v ψ g =>
      congrFun (he (mem_graph.2 ⟨_, R, v, ψ, hR, rfl, fun g => rfl⟩)) g⟩

end ChainFactorization

end
