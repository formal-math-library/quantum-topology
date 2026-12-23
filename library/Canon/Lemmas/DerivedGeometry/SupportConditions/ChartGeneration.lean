import Canon.Lemmas.DerivedGeometry.SupportConditions.CoherentBuilt
import Canon.Lemmas.DerivedGeometry.SupportConditions.LocalGeneration
import Canon.Lemmas.DerivedGeometry.SupportConditions.PolynomialRealised

/-!
# Generation on a Koszul chart

On a Koszul chart the coherent modules with singular support in a conic closed set `N` are built
from the resolved Koszul duals of graded modules killed by finitely many forms, and these
themselves have singular support in `N`.  The forms include equations for the linear relations of
the classes, so every prime of the polynomial algebra containing them is a point of `N`.

## Main results

* `DerivedGeometry.SupportConditions.exists_evalHom_of_linearRelations`: primes over the relations.
* `DerivedGeometry.SupportConditions.exists_forms_generate`.
-/

universe u

open CategoryTheory DirectSum

namespace DerivedGeometry.SupportConditions

open DGModule (homClass homCycleOfHom homCycles homId)
open SemifreeModule

variable {k : Type u} [CommRing k] {C : Type u} [CommRing C] [Algebra k C] {n : ℕ}
  {R : CommDGAlgCat.{u} k}

/-- A map of the polynomial algebra vanishing on the linear relations of the classes factors
through the functions on the singularities. -/
theorem exists_evalHom_of_linearRelations [Fact (IsSemifree R)]
    (e : CommDGAlgCat.zeroHomology R ≃ₐ[k] C)
    (ξ : Fin n → homCycles (DG.differentials R) (DGModule.self R.obj) (-1))
    (hspan : Submodule.span R.zeroHomology (Set.range fun j => homClass (ξ j)) = ⊤)
    {A : Type u} [CommRing A] (π : MvPolynomial (Fin n) C →+* A)
    (hπ : ∀ c : Fin n → C, ∑ j, e.symm (c j) • homClass (ξ j) = 0 →
      π (∑ j, MvPolynomial.C (c j) * MvPolynomial.X j) = 0) :
    ∃ χ : DG.SingularityRing R →+* A, χ.comp (chartForm e ξ) = π := by
  let : Algebra R.zeroHomology A :=
    (π.comp (MvPolynomial.C.comp e.toAlgHom.toRingHom)).toAlgebra
  let T : (Fin n → R.zeroHomology) →ₗ[R.zeroHomology] DG.DegreeTwoClass R :=
    Fintype.linearCombination R.zeroHomology fun j => homClass (ξ j)
  let T' : (Fin n → R.zeroHomology) →ₗ[R.zeroHomology] A :=
    Fintype.linearCombination R.zeroHomology fun j => π (MvPolynomial.X j)
  have hT : Function.Surjective T := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hspan]
  have hker : LinearMap.ker T ≤ LinearMap.ker T' := fun c hc => by
    rw [LinearMap.mem_ker, Fintype.linearCombination_apply] at hc ⊢
    rw [← hπ (fun j => e (c j)) (by simpa only [e.symm_apply_apply] using hc), map_sum]
    simp only [Algebra.smul_def, map_mul]
    rfl
  let l : DG.DegreeTwoClass R →ₗ[R.zeroHomology] A :=
    ((LinearMap.ker T).liftQ T' hker).comp (T.quotKerEquivOfSurjective hT).symm.toLinearMap
  have hl : ∀ c, l (T c) = T' c := fun c => by
    simp only [l, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [show T c = T.quotKerEquivOfSurjective hT (Submodule.Quotient.mk c) from rfl,
      LinearEquiv.symm_apply_apply, Submodule.liftQ_apply]
  refine ⟨(SymmetricAlgebra.lift l).toRingHom, MvPolynomial.ringHom_ext (fun c => ?_) fun j => ?_⟩
  · rw [RingHom.comp_apply, chartForm_C]
    refine ((SymmetricAlgebra.lift l).commutes _).trans ?_
    show π (MvPolynomial.C (e (e.symm c))) = _
    rw [e.apply_symm_apply]
  · rw [RingHom.comp_apply, chartForm_X]
    refine (SymmetricAlgebra.lift_ι_apply _ _).trans ?_
    simpa [T, T', Pi.single_apply] using hl (Pi.single j 1)

/-- **Generation on a chart.**  For a coherent module with singular support in `N` there are forms
such that the resolved Koszul duals of the modules they kill build it under cofibres and retracts
and have singular support in `N`, and the primes containing the forms are points of `N`. -/
theorem exists_forms_generate [Fact (IsSemifree R)] [IsNoetherianRing C]
    (hR : ∀ e < 0, R.obj.deg e = ⊥) (ρ : R ⟶ exteriorDG k C (Fin n → C))
    (e : CommDGAlgCat.zeroHomology R ≃ₐ[k] C)
    (hρ : ∀ a : CommDGAlgCat.zeroCycles R, ρ.hom.toAlgHom a.1 =
      algebraMap C (ExteriorAlgebra C (Fin n → C)) (e (CommDGAlgCat.toZeroHomology R a)))
    (ξ : Fin n → homCycles (DG.differentials R) (DGModule.self R.obj) (-1))
    (hξ : ∀ j a, ρ.hom.toAlgHom ((DG.derivationOfCycle (ξ j)).1 a) =
      (contractionDerivation k (LinearMap.proj j : (Fin n → C) →ₗ[C] C)).1 (ρ.hom.toAlgHom a))
    (hspan : Submodule.span R.zeroHomology (Set.range fun j => homClass (ξ j)) = ⊤)
    {N : Set (PrimeSpectrum (DG.SingularityRing R))} (hN : DG.IsConicClosed N)
    (c : SemifreeModule R.obj) (hc : c.toDGModule.IsCoherent) (hcN : DG.mapSupport c ⊆ N) :
    ∃ Z : Set (MvPolynomial (Fin n) C), Z.Finite ∧
      (∀ g ∈ Z, ∃ p, g.IsHomogeneous p) ∧
      (∀ X : SemifreeModule R.obj, IsKoszulResolved ρ.hom Z X → DG.mapSupport X ⊆ N) ∧
      (∀ P : Ideal (MvPolynomial (Fin n) C), P.IsPrime → Z ⊆ P →
        ∃ p ∈ N, p.asIdeal.comap (chartForm e ξ) = P) ∧
      ∀ Q : SemifreeModule R.obj → Prop, IsCofibreClosed Q →
        (∀ {M L : SemifreeModule R.obj} (a : M.toDGModule ⟶ L.toDGModule)
          (b : L.toDGModule ⟶ M.toDGModule),
          homClass (homCycleOfHom (a ≫ b)) = homId M.toDGModule → Q L → Q M) →
        (∀ X, IsKoszulResolved ρ.hom Z X → Q X) → Q c := by
  classical
  have : IsNoetherianRing (CommDGAlgCat.zeroHomology R) :=
    isNoetherianRing_of_ringEquiv C e.symm.toRingEquiv
  have : Module.Finite R.zeroHomology (DG.DegreeTwoClass R) :=
    Module.Finite.of_fg_top (hspan ▸ Submodule.fg_span (Set.finite_range _))
  have : IsNoetherianRing (DG.SingularityRing R) := SymmetricAlgebra.isNoetherianRing_of_finite
  obtain ⟨T, hT, hTN⟩ := hN.exists_finite_generators
  -- the linear relations of the classes
  let rel : (Fin n → C) →+ DG.DegreeTwoClass R := AddMonoidHom.mk'
    (fun c => ∑ j, e.symm (c j) • homClass (ξ j))
    fun c c' => by simp [add_smul, Finset.sum_add_distrib]
  let K : Submodule C (Fin n → C) :=
    { rel.ker with
      smul_mem' := fun a c (hc : rel c = 0) => by
        show ∑ j, e.symm (a * c j) • homClass (ξ j) = 0
        simp only [map_mul, ← smul_smul, ← Finset.smul_sum]
        exact (congrArg (e.symm a • ·) hc).trans (smul_zero _) }
  obtain ⟨r, u, hu⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian K)
  let lin : Fin r → MvPolynomial (Fin n) C := fun l =>
    ∑ j, MvPolynomial.C (u l j) * MvPolynomial.X j
  have hlin : ∀ l, (lin l).IsHomogeneous 1 ∧ chartForm e ξ (lin l) = 0 := fun l =>
    ⟨MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => MvPolynomial.isHomogeneous_C_mul_X _ _, by
      have h : u l ∈ K := hu ▸ Submodule.subset_span (Set.mem_range_self l)
      rw [chartForm_sum_C_mul_X, show ∑ j, e.symm (u l j) • homClass (ξ j) = 0 from h, map_zero]⟩
  -- the functions: equations of `N`, and zero for the relations
  let t : Fin (T.card + r) → ℕ × DG.SingularityRing R :=
    Fin.append (fun i => (T.equivFin.symm i).1) fun _ => (1, 0)
  have ht : ∀ i, (t i).2 ∈ DG.degreeTwoPart R ^ (t i).1 ∧
      (t i).2 ∈ PrimeSpectrum.vanishingIdeal N := fun i => by
    induction i using Fin.addCases with
    | left i =>
      simp only [t, Fin.append_left]
      exact hT _ (T.equivFin.symm i).2
    | right l =>
      simp only [t, Fin.append_right]
      exact ⟨zero_mem _, zero_mem _⟩
  obtain ⟨m, hm⟩ := exists_pow_prop_of_support (ρ := ρ.hom) (w := fun i => (t i).1)
    (f := fun i => (t i).2) (fun hQ hG c hc => prop_of_isCoherent hR ρ.hom e hρ hQ hG c hc)
    (fun i => (ht i).1) (fun i => (ht i).2) c hc hcN
  choose g₀ hg₀ hg₀eq using fun i : Fin T.card => exists_chartForm_eq e ξ hspan
    (DG.pow_mem_degreeTwoPart_pow (hT _ (T.equivFin.symm i).2).1 m)
  let g : Fin (T.card + r) → MvPolynomial (Fin n) C := Fin.append g₀ fun l => lin l ^ m
  have hg : ∀ i, (g i).IsHomogeneous ((t i).1 * m) ∧ chartForm e ξ (g i) = (t i).2 ^ m :=
      fun i => by
    induction i using Fin.addCases with
    | left i =>
      simp only [g, t, Fin.append_left]
      exact ⟨hg₀ i, hg₀eq i⟩
    | right l =>
      simp only [g, t, Fin.append_right, one_mul, map_pow, (hlin l).2, and_true]
      simpa using (hlin l).1.pow m
  refine ⟨Set.range g, Set.finite_range g, by rintro _ ⟨i, rfl⟩; exact ⟨_, (hg i).1⟩,
    fun X hX => DG.mapSupport_subset_of_forall_pow hN.1 hTN X ?_, fun P hP hZ => ?_,
    fun Q hQ hret hG => hm g (fun i => ⟨(hg i).1,
      (hg i).2 ▸ isRealisedOnDuals_chartForm ρ e ξ hρ hξ (hg i).1⟩) Q hQ hret hG⟩
  · rintro _ ⟨s, hs, rfl⟩
    refine ⟨m, ?_⟩
    have h := hX.pow_smul_id_eq_zero (hg₀ (T.equivFin ⟨s, hs⟩))
      (hg₀eq _ ▸ isRealisedOnDuals_chartForm ρ e ξ hρ hξ (hg₀ _))
      (Set.mem_range.2 ⟨Fin.castAdd r _, Fin.append_left _ _ _⟩)
    simpa using h
  obtain ⟨χ, hχ⟩ := exists_evalHom_of_linearRelations e ξ hspan (Ideal.Quotient.mk P) fun c hc => by
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun C).1
      (hu.symm ▸ (hc : c ∈ K) : c ∈ Submodule.span C (Set.range u))
    have hmem : ∀ l, lin l ∈ P := fun l =>
      hP.mem_of_pow_mem m (hZ ⟨Fin.natAdd T.card l, Fin.append_right _ _ _⟩)
    rw [Ideal.Quotient.eq_zero_iff_mem]
    suffices h : ∑ j, MvPolynomial.C (c j) * MvPolynomial.X j =
        ∑ l, MvPolynomial.C (a l) * lin l from
      h ▸ P.sum_mem fun l _ => P.mul_mem_left _ (hmem l)
    simp only [lin, ← ha, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul,
      Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  have := hP
  refine ⟨⟨RingHom.ker χ, RingHom.ker_isPrime χ⟩, ?_, ?_⟩
  · rw [← hN.1.closure_eq, ← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure,
      PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]
    refine hTN.trans (Ideal.span_le.2 ?_)
    rintro _ ⟨s, hs, rfl⟩
    refine (RingHom.ker_isPrime χ).mem_of_pow_mem m ?_
    have h : g₀ (T.equivFin ⟨s, hs⟩) ∈ P := hZ ⟨Fin.castAdd r _, Fin.append_left _ _ _⟩
    rw [show s.2 ^ m = chartForm e ξ (g₀ (T.equivFin ⟨s, hs⟩)) by simp [hg₀eq], RingHom.mem_ker,
      ← RingHom.comp_apply, hχ]
    exact Ideal.Quotient.eq_zero_iff_mem.2 h
  · show Ideal.comap (chartForm e ξ) (RingHom.ker χ) = P
    rw [RingHom.comap_ker, hχ, Ideal.mk_ker]

end DerivedGeometry.SupportConditions
