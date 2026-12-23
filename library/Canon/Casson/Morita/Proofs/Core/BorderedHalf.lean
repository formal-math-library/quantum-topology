/-
Morita's core of the Casson invariant on a surface with one boundary circle.
-/
import Canon.Casson.Morita.Proofs.Core.BorderedCore
import Canon.Casson.Morita.Proofs.Core.ClosedHomomorphisms
import Canon.Casson.Morita.Proofs.Core.FrameBijective
import Canon.Casson.Morita.Proofs.Core.Integrality
import Canon.Casson.Morita.Proofs.JohnsonKernel.SeparatingTwistValue
import Canon.Surface.JohnsonFiltration

/-!
# The core on a bordered surface

In a boundary word frame the mapping classes are the stabiliser of the surface word, the Torelli
group what acts trivially on the classes and the Johnson kernel lies in what the crossed
homomorphism of the word model kills.  There the core of every extension of the contracted
Johnson homomorphism is, up to a sign, that of the word model: an integral homomorphism, not zero
on an element of the third term and zero on the third lower central term of the Torelli group.

## Main results

* `FiniteTypeFoundations.MoritaCore.mk_mem_johnsonFiltration_iff_frame`: the filtration in a frame;
* `FiniteTypeFoundations.MoritaCore.bordered_coreCassonInvariant`: the core.
-/

open AlgebraicTopology Function Set
open FundamentalGroup (mapOfEq circleLoop fromPath)
open scoped Manifold ContDiff commutatorElement

noncomputable section

namespace FiniteTypeFoundations.MoritaCore

open Surface.Johnson (wordStabilizer)

variable {g : ℕ} {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {x₀ : S}
  (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S)
  (E : FundamentalGroup S x₀ ≃* FreeGroup (Fin g ⊕ Fin g)) (γ : Path x₀ x₀)
  (hγ : ∀ t, γ t ∈ (𝓡∂ 2).boundary S)
  (hE : E (fromPath (Path.Homotopic.Quotient.mk γ)) = Surface.surfaceRelator g)

/-- **The Johnson filtration in a frame.** -/
theorem mk_mem_johnsonFiltration_iff_frame (k : ℕ) (φ : Surface.Mod o (∅ : Set S)) :
    φ ∈ Surface.johnsonFiltration o x₀ hx₀ k ↔
      ∀ x, (frameHom o hx₀ E γ hγ hE φ : Aut g) x * x⁻¹ ∈
        (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries k := by
  have key : ∀ f : Surface.diffeoGroup o (∅ : Set S),
      QuotientGroup.map _ _ (mapOfEq ((f : S ≃ₜ S) : C(S, S)) (f.2.1.2 x₀ hx₀))
          (Group.lowerCentralSeries_le_comap _ k) = MonoidHom.id _ ↔
        ∀ x, (frameHom o hx₀ E γ hγ hE (QuotientGroup.mk f) : Aut g) x * x⁻¹ ∈
          (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries k := by
    refine fun f => ⟨fun h x => ?_, fun h =>
      QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun y => ?_)⟩
    · have hq := DFunLike.congr_fun h (QuotientGroup.mk (E.symm x))
      simp only [QuotientGroup.map_mk, MonoidHom.id_apply] at hq
      have hmem : mapOfEq ((f : S ≃ₜ S) : C(S, S)) (f.2.1.2 x₀ hx₀) (E.symm x) * (E.symm x)⁻¹ ∈
          (⊤ : Subgroup (FundamentalGroup S x₀)).lowerCentralSeries k := by
        rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hq,
          mul_inv_cancel]
      have h' := Subgroup.map_mem_lowerCentralSeries E.toMonoidHom le_top hmem
      rw [map_mul, map_inv, MulEquiv.coe_toMonoidHom, E.apply_symm_apply] at h'
      exact h'
    · have hq := h (E y)
      rw [frameHom_mk, E.symm_apply_apply, ← map_inv, ← map_mul] at hq
      have h' := Subgroup.map_mem_lowerCentralSeries E.symm.toMonoidHom le_top hq
      rw [MulEquiv.coe_toMonoidHom, E.symm_apply_apply, ← QuotientGroup.eq_one_iff,
        QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_inv_eq_one] at h'
      exact h'
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
  refine ⟨?_, fun h => ⟨f, rfl, (key f).2 h⟩⟩
  rintro ⟨f', he, hf'⟩
  have h := (key f').1 hf'
  rwa [he] at h

variable [PathConnectedSpace S]
  {Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))} {k₀ : ℤ} (hk₀ : k₀ * k₀ = 1)
  (hQv : ∀ u v, Q (frameVec E u) (frameVec E v) = k₀ * omega u v)

include hk₀ hQv in
omit [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- A symplectic basis for the form. -/
theorem exists_basis_form : ∃ b : Module.Basis (Fin g ⊕ Fin g) ℤ
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S)),
    ∀ i j, Q (b i) (b j) = -Matrix.J (Fin g) ℤ i j := by
  classical
  let b₀ := (Pi.basisFun ℤ (Fin g ⊕ Fin g)).map
    (LinearEquiv.ofBijective (frameVec E) ⟨frameVec_injective E hk₀ hQv, frameVec_surjective E⟩)
  have hb₀ : ∀ i, b₀ i = frameVec E (Pi.single i 1) := fun i => by
    simp [b₀]
    rfl
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hk₀ with rfl | rfl
  · refine ⟨b₀, fun i j => ?_⟩
    rw [hb₀, hb₀, hQv, omega_eq_dotProduct]
    simp [omegaMatrix]
  · refine ⟨b₀.reindex (Equiv.sumComm _ _), fun i j => ?_⟩
    rw [Module.Basis.reindex_apply, Module.Basis.reindex_apply, hb₀, hb₀, hQv, omega_eq_dotProduct]
    rcases i with i | i <;> rcases j with j | j <;>
      simp [omegaMatrix, Matrix.J, Matrix.one_apply, eq_comm] <;> split_ifs <;> simp

variable [T2Space S]

include hγ hE hk₀ hQv in
/-- A class in the third term is in the Johnson kernel. -/
theorem johnsonFiltration_three_le_map_ker (hS : Surface.IsOfType S g 1 0) (hg : 1 ≤ g)
    {τ : Surface.torelliGroup o →* Multiplicative (⋀[ℤ]^3
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S)))}
    (hτ : Surface.IsJohnsonHomomorphism o x₀ hx₀ τ) :
    Surface.johnsonFiltration o x₀ hx₀ 3 ≤ τ.ker.map (Surface.torelliGroup o).subtype := by
  intro φ hφ
  rw [mk_mem_johnsonFiltration_iff_frame hx₀ E γ hγ hE] at hφ
  have h2 := fun x => Subgroup.lowerCentralSeries_antitone _ (show 2 ≤ 3 by omega) (hφ x)
  have hmem : φ ∈ Surface.torelliGroup o := by
    rw [mem_torelliGroup_iff_classMatrix hx₀ E γ hγ hE hk₀ hQv]
    refine Matrix.ext_of_mulVec_single fun a => ?_
    rw [Matrix.one_mulVec, ← cl_of, ← cl_apply]
    have h := (formFun_eq_zero_of_mem (h2 (FreeGroup.of a))).1
    rwa [cl_mul, cl_inv, add_neg_eq_zero] at h
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
  obtain ⟨Q', hQ', hval⟩ := hτ
  have hzero := JohnsonKernel.eq_zero_of_isJohnsonValue hS hg hx₀ (fun a => by
    have h := h2 (E a)
    rw [frameHom_mk, E.symm_apply_apply, ← map_inv, ← map_mul] at h
    simpa using Subgroup.map_mem_lowerCentralSeries E.symm.toMonoidHom le_top h) hQ'
    (hval ⟨_, hmem⟩ f rfl)
  exact ⟨⟨_, hmem⟩, MonoidHom.mem_ker.2 (Multiplicative.toAdd.injective
    (hzero.trans toAdd_one.symm)), rfl⟩

include hγ hE hk₀ hQv in
/-- The properties of a core that agrees with the signed function of the word model where the
action and the crossed homomorphism of the model vanish. -/
theorem core_properties (hS : Surface.IsOfType S g 1 0) (hg : 2 ≤ g)
    (hbij : Bijective (frameHom o hx₀ E γ hγ hE))
    (huniq : ∀ Q', Manifold.IsHomologyIntersectionForm o (k := 1) Q' → Q' = Q)
    {τ : Surface.torelliGroup o →* Multiplicative (⋀[ℤ]^3
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S)))}
    (hτ : Surface.IsJohnsonHomomorphism o x₀ hx₀ τ) {d : Surface.Mod o (∅ : Set S) → ℚ}
    (hdval : ∀ dA : wordStabilizer g → ℚ, IsCoreFun 3 dA → ∀ φ,
      classMatrix (frameHom o hx₀ E γ hγ hE φ : Aut g) = 1 →
      crossed (frameHom o hx₀ E γ hγ hE φ : Aut g) = 0 →
      d φ = k₀ * dA (frameHom o hx₀ E γ hγ hE φ)) :
    (∃ f : τ.ker.map (Surface.torelliGroup o).subtype →* Multiplicative ℤ,
      ∀ φ, d φ.1 = (Multiplicative.toAdd (f φ) : ℤ)) ∧
    Surface.johnsonFiltration o x₀ hx₀ 3 ≤ τ.ker.map (Surface.torelliGroup o).subtype ∧
    (∃ φ ∈ Surface.johnsonFiltration o x₀ hx₀ 3, d φ ≠ 0) ∧
    (∀ φ ∈ (Surface.torelliGroup o).lowerCentralSeries 2, d φ = 0) ∧
    (Surface.torelliGroup o).lowerCentralSeries 2 ≤ Surface.johnsonFiltration o x₀ hx₀ 3 ∧
    ((Surface.torelliGroup o).lowerCentralSeries 2).relIndex
      (Surface.johnsonFiltration o x₀ hx₀ 3) = 0 := by
  classical
  have hg1 : 1 ≤ g := by omega
  set α := frameHom o hx₀ E γ hγ hE
  obtain ⟨dA, hdA, hval⟩ := exists_isCoreFun_blockTwist g
  have hker : ∀ {φ}, φ ∈ τ.ker.map (Surface.torelliGroup o).subtype → α φ ∈ trivialSubgroup g :=
    fun hφ => crossed_eq_zero_of_mem_ker hx₀ E γ hγ hE hk₀ hQv hτ huniq hφ
  have hdk : ∀ {φ}, α φ ∈ trivialSubgroup g → d φ = k₀ * dA (α φ) := fun h =>
    hdval dA hdA _ h.1 h.2
  -- the image of the Torelli group acts trivially on the classes
  let T : Subgroup (wordStabilizer g) := (Surface.torelliGroup o).map α
  have hT : ∀ a ∈ T, classMatrix (a : Aut g) = 1 := by
    rintro _ ⟨φ, hφ, rfl⟩
    exact (mem_torelliGroup_iff_classMatrix hx₀ E γ hγ hE hk₀ hQv φ).1 hφ
  have hlcs : ∀ {φ}, φ ∈ (Surface.torelliGroup o).lowerCentralSeries 2 →
      α φ ∈ T.lowerCentralSeries 2 := fun {φ} hφ => by
    rw [← Subgroup.map_lowerCentralSeries]
    exact Subgroup.mem_map_of_mem α hφ
  have hzero : ∀ φ ∈ (Surface.torelliGroup o).lowerCentralSeries 2, d φ = 0 := fun φ hφ => by
    have h := hdA.mem_zeroSubgroup.1 (hdA.apply_lowerCentralSeries_two hT (hlcs hφ))
    rw [hdk h.1, h.2, mul_zero]
  -- the element of the third term
  obtain ⟨a, ha, ha3, hane⟩ := exists_thirdTerm_apply_ne_zero hg
  obtain ⟨φ₀, hφ₀⟩ := hbij.2 a
  have hatriv := normalClosure_blockTwists_le ha
  have hk₀0 : k₀ ≠ 0 := fun h => by simp [h] at hk₀
  have hφ₀3 : φ₀ ∈ Surface.johnsonFiltration o x₀ hx₀ 3 := by
    rw [mk_mem_johnsonFiltration_iff_frame hx₀ E γ hγ hE]
    intro x
    rw [show frameHom o hx₀ E γ hγ hE φ₀ = a from hφ₀]
    exact ha3 x
  have hadd : ∀ φ ψ : τ.ker.map (Surface.torelliGroup o).subtype,
      d (φ * ψ : Surface.Mod o (∅ : Set S)) = d φ + d ψ := fun φ ψ => by
    rw [hdk (hker (mul_mem φ.2 ψ.2)), hdk (hker φ.2), hdk (hker ψ.2), map_mul,
      hdA.apply_mul_of_trivial_right (hker ψ.2).1 (hker ψ.2).2, mul_add]
  choose n hn using fun φ : τ.ker.map (Surface.torelliGroup o).subtype =>
    hdA.exists_int hg (α φ)
  have hfn : ∀ φ, d φ.1 = ((k₀ * n φ : ℤ) : ℚ) := fun φ => by
    rw [hdk (hker φ.2), hn, Int.cast_mul]
  refine ⟨⟨MonoidHom.mk' (fun φ => Multiplicative.ofAdd (k₀ * n φ))
    fun φ ψ => ?_, hfn⟩, johnsonFiltration_three_le_map_ker hx₀ E γ hγ hE hk₀ hQv hS hg1 hτ,
    ⟨φ₀, hφ₀3, ?_⟩, hzero, fun φ hφ => ?_, ?_⟩
  · rw [← ofAdd_add]
    refine congrArg Multiplicative.ofAdd ((Int.cast_inj (α := ℚ)).1 ?_)
    rw [Int.cast_add, ← hfn, ← hfn, ← hfn, ← hadd, Subgroup.coe_mul]
  · rw [hdk (hφ₀.symm ▸ hatriv), hφ₀]
    exact mul_ne_zero (by exact_mod_cast hk₀0) (hane dA hdA hval)
  · rw [mk_mem_johnsonFiltration_iff_frame hx₀ E γ hγ hE]
    exact trivial_of_mem_lowerCentralSeries hT 2 _ (hlcs hφ)
  · by_contra hne
    obtain ⟨m, hm0, -, hm⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero hne hφ₀3
    have h := hlcs hm.1
    rw [map_pow, hφ₀, ← zpow_natCast] at h
    have := zpow_mem_lowerCentralSeries_two hdA hT hatriv (hane dA hdA hval) h
    omega

include hγ hE hk₀ hQv in
/-- The core in a frame that identifies the mapping classes with the stabiliser. -/
theorem frame_core (hS : Surface.IsOfType S g 1 0) (hg : 2 ≤ g)
    (hbij : Bijective (frameHom o hx₀ E γ hγ hE))
    (huniq : ∀ Q', Manifold.IsHomologyIntersectionForm o (k := 1) Q' → Q' = Q)
    (hQ : Manifold.IsHomologyIntersectionForm o (k := 1) Q)
    {b : Module.Basis (Fin g ⊕ Fin g) ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))} (hb : Surface.IsSymplecticBasis o b)
    {τ : Surface.torelliGroup o →* Multiplicative (⋀[ℤ]^3
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S)))}
    (hτ : Surface.IsJohnsonHomomorphism o x₀ hx₀ τ) :
    (∃ k : groupCohomology.cocycles₁
        (Rep.of ((Surface.HomeoMod.homologyAction o).comp (Surface.Mod.toHomeoMod o ∅))),
      ∀ φ : Surface.torelliGroup o, k (φ : Surface.Mod o (∅ : Set S)) =
        exteriorPower.tripleContraction Q (Multiplicative.toAdd (τ φ))) ∧
    ∀ k : groupCohomology.cocycles₁
        (Rep.of ((Surface.HomeoMod.homologyAction o).comp (Surface.Mod.toHomeoMod o ∅))),
      (∀ φ : Surface.torelliGroup o, k (φ : Surface.Mod o (∅ : Set S)) =
        exteriorPower.tripleContraction Q (Multiplicative.toAdd (τ φ))) →
      (fun p : Surface.Mod o (∅ : Set S) × Surface.Mod o (∅ : Set S) => Q (k p.1⁻¹) (k p.2)) ∈
        groupCohomology.cocycles₂ (Rep.trivial ℤ (Surface.Mod o (∅ : Set S)) ℤ) ∧
      ∃ d : Surface.Mod o (∅ : Set S) → ℚ,
        (∀ φ ψ, d φ + d ψ - d (φ * ψ) = Surface.coreCocycle o hQ hb k (φ, ψ)) ∧
        (∀ d' : Surface.Mod o (∅ : Set S) → ℚ,
          (∀ φ ψ, d' φ + d' ψ - d' (φ * ψ) = Surface.coreCocycle o hQ hb k (φ, ψ)) → d' = d) ∧
        (∃ f : τ.ker.map (Surface.torelliGroup o).subtype →* Multiplicative ℤ,
          ∀ φ, d φ.1 = (Multiplicative.toAdd (f φ) : ℤ)) ∧
        Surface.johnsonFiltration o x₀ hx₀ 3 ≤ τ.ker.map (Surface.torelliGroup o).subtype ∧
        (∃ φ ∈ Surface.johnsonFiltration o x₀ hx₀ 3, d φ ≠ 0) ∧
        (∀ φ ∈ (Surface.torelliGroup o).lowerCentralSeries 2, d φ = 0) ∧
        (Surface.torelliGroup o).lowerCentralSeries 2 ≤
          Surface.johnsonFiltration o x₀ hx₀ 3 ∧
        ((Surface.torelliGroup o).lowerCentralSeries 2).relIndex
          (Surface.johnsonFiltration o x₀ hx₀ 3) = 0 :=
  (bordered_core hx₀ E γ hγ hE hk₀ hQv hg hbij hQ huniq hb hτ).imp_right fun hall k hk =>
    (hall k hk).imp_right fun ⟨d, hd, hduniq, hdval⟩ =>
      ⟨d, hd, hduniq, core_properties hx₀ E γ hγ hE hk₀ hQv hS hg hbij huniq hτ hdval⟩

omit [PathConnectedSpace S] in
/-- A boundary word frame with the form in it. -/
theorem exists_frameData (hS : Surface.IsOfType S g 1 0) (hg : 2 ≤ g)
    (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S) :
    ∃ (E : FundamentalGroup S x₀ ≃* FreeGroup (Fin g ⊕ Fin g)) (γ : Path x₀ x₀)
      (hγ : ∀ t, γ t ∈ (𝓡∂ 2).boundary S)
      (hE : E (fromPath (Path.Homotopic.Quotient.mk γ)) = Surface.surfaceRelator g)
      (Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))) (k₀ : ℤ),
      Bijective (frameHom o hx₀ E γ hγ hE) ∧ Manifold.IsHomologyIntersectionForm o (k := 1) Q ∧
      (∀ Q', Manifold.IsHomologyIntersectionForm o (k := 1) Q' → Q' = Q) ∧ k₀ * k₀ = 1 ∧
      ∀ u v, Q (frameVec E u) (frameVec E v) = k₀ * omega u v := by
  have := hS.pathConnectedSpace
  obtain ⟨E, c, hc, hci, hcr, hE, -⟩ := Surface.exists_boundaryWordBasis o (by omega) hS hx₀
  obtain ⟨Q, hQ, huniq, k₀, hk₀, hQg⟩ :=
    hS.exists_isHomologyIntersectionForm_of_boundaryWord o c hci hcr hc E hE
  exact ⟨E, _, fun t => hcr ▸ mem_range_self _, hE, Q, k₀,
    bijective_frameHom hS hg hx₀ c hc hci hcr E _ _ rfl hE, hQ, huniq, hk₀,
    form_frameVec E hQg⟩

omit [PathConnectedSpace S] in
/-- **Morita's core of the Casson invariant, for one boundary circle.** -/
theorem bordered_coreCassonInvariant (hS : Surface.IsOfType S g 1 0) (hg : 2 ≤ g)
    (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S) :
    (∃! Q, Manifold.IsHomologyIntersectionForm o (k := 1) Q) ∧
    (∃ b : Module.Basis (Fin g ⊕ Fin g) ℤ
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S)), Surface.IsSymplecticBasis o b) ∧
    (∃! τ, Surface.IsJohnsonHomomorphism o x₀ hx₀ τ) ∧
    ∀ Q b τ, ∀ (hQ : Manifold.IsHomologyIntersectionForm o (k := 1) Q)
      (hb : Surface.IsSymplecticBasis o (g := g) b),
      Surface.IsJohnsonHomomorphism o x₀ hx₀ τ →
      (∃ k : groupCohomology.cocycles₁
          (Rep.of ((Surface.HomeoMod.homologyAction o).comp (Surface.Mod.toHomeoMod o ∅))),
        ∀ φ : Surface.torelliGroup o, k (φ : Surface.Mod o (∅ : Set S)) =
          exteriorPower.tripleContraction Q (Multiplicative.toAdd (τ φ))) ∧
      ∀ k : groupCohomology.cocycles₁
          (Rep.of ((Surface.HomeoMod.homologyAction o).comp (Surface.Mod.toHomeoMod o ∅))),
        (∀ φ : Surface.torelliGroup o, k (φ : Surface.Mod o (∅ : Set S)) =
          exteriorPower.tripleContraction Q (Multiplicative.toAdd (τ φ))) →
        (fun p : Surface.Mod o (∅ : Set S) × Surface.Mod o (∅ : Set S) => Q (k p.1⁻¹) (k p.2)) ∈
          groupCohomology.cocycles₂ (Rep.trivial ℤ (Surface.Mod o (∅ : Set S)) ℤ) ∧
        ∃ d : Surface.Mod o (∅ : Set S) → ℚ,
          (∀ φ ψ, d φ + d ψ - d (φ * ψ) = Surface.coreCocycle o hQ hb k (φ, ψ)) ∧
          (∀ d' : Surface.Mod o (∅ : Set S) → ℚ,
            (∀ φ ψ, d' φ + d' ψ - d' (φ * ψ) = Surface.coreCocycle o hQ hb k (φ, ψ)) → d' = d) ∧
          (∃ f : τ.ker.map (Surface.torelliGroup o).subtype →* Multiplicative ℤ,
            ∀ φ, d φ.1 = (Multiplicative.toAdd (f φ) : ℤ)) ∧
          Surface.johnsonFiltration o x₀ hx₀ 3 ≤ τ.ker.map (Surface.torelliGroup o).subtype ∧
          (∃ φ ∈ Surface.johnsonFiltration o x₀ hx₀ 3, d φ ≠ 0) ∧
          (∀ φ ∈ (Surface.torelliGroup o).lowerCentralSeries 2, d φ = 0) ∧
          (Surface.torelliGroup o).lowerCentralSeries 2 ≤
            Surface.johnsonFiltration o x₀ hx₀ 3 ∧
          ((Surface.torelliGroup o).lowerCentralSeries 2).relIndex
            (Surface.johnsonFiltration o x₀ hx₀ 3) = 0 := by
  have := hS.pathConnectedSpace
  obtain ⟨E, γ, hγ, hE, Q, k₀, hbij, hQ, huniq, hk₀, hQv⟩ :=
    exists_frameData (o := o) hS hg hx₀
  obtain ⟨b₀, hb₀⟩ := exists_basis_form E hk₀ hQv
  exact ⟨⟨Q, hQ, huniq⟩, ⟨b₀, Q, hQ, hb₀⟩,
    JohnsonKernel.existsUnique_isJohnsonHomomorphism hS (by omega) hx₀,
    fun Q' _ _ hQ' hb hτ => frame_core hx₀ E γ hγ hE hk₀
      (fun u v => by rw [huniq Q' hQ', hQv]) hS hg hbij
      (fun Q'' h => (huniq Q'' h).trans (huniq Q' hQ').symm) hQ' hb hτ⟩

end FiniteTypeFoundations.MoritaCore
