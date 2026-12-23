import Canon.Lemmas.DerivedGeometry.SingularSupport.PrescribedSupport.Action
import Canon.Lemmas.DerivedGeometry.SupportConditions.KoszulOperatorCone

/-!
# Homogeneous elements of the singularity ring act by polynomials

On a chart with classes over the coordinate contractions, a form in the variables gives a function
on the singularities: the same form in the classes.  On the Koszul duals of graded modules over the
polynomial algebra multiplication by the form realises this function.  When the classes span,
every homogeneous function is the function of a form of its degree.

## Main definitions and results

* `DerivedGeometry.SupportConditions.chartForm`: forms as functions on the singularities.
* `DerivedGeometry.SupportConditions.isRealisedOnDuals_chartForm`: forms realise their functions.
* `DerivedGeometry.SupportConditions.exists_polynomial_isRealised`: the polynomial of an element.
-/

universe u

open CategoryTheory DirectSum DerivedGeometry.DGModule DerivedGeometry.DG

namespace DerivedGeometry.SupportConditions

open PolyGrading (familyWedge_vectorAction familyWedge_commutator differential)

variable {k : Type u} [CommRing k] {C : Type u} [CommRing C] [Algebra k C] {n : ℕ}
  {R : CommDGAlgCat.{u} k} (ρ : R ⟶ exteriorDG k C (Fin n → C))
  (e : R.zeroHomology ≃ₐ[k] C)
  (ξ : Fin n → homCycles (differentials R) (DGModule.self R.obj) (-1))
  (hρ : ∀ a : R.zeroCycles, ρ.hom.toAlgHom a.1 =
    algebraMap C (ExteriorAlgebra C (Fin n → C)) (e (CommDGAlgCat.toZeroHomology R a)))
  (hξ : ∀ j a, ρ.hom.toAlgHom ((derivationOfCycle (ξ j)).1 a) =
    (contractionDerivation k (LinearMap.proj j : (Fin n → C) →ₗ[C] C)).1 (ρ.hom.toAlgHom a))
  (hspan : Submodule.span R.zeroHomology (Set.range fun j => homClass (ξ j)) = ⊤)

section Realised

variable {N : Type u} [AddCommGroup N] [Module C N] [Module (MvPolynomial (Fin n) C) N]
  [IsScalarTower C (MvPolynomial (Fin n) C) N] (G : PolyGrading C n N) {F : SemifreeModule R.obj}
  (q : homCycles F.toDGModule ((G.koszulDual k).restrictScalars ρ.hom) 0)

include hρ in
/-- An element of degree zero is realised by the constant it reads as on the chart. -/
theorem isRealised_algebraMap_C [Fact (IsSemifree R)] (r : R.zeroHomology) {d : ℤ} (hd : d = 0)
    (Φ : homCycles ((G.koszulDual k).restrictScalars ρ.hom)
      ((G.koszulDual k).restrictScalars ρ.hom) d)
    (hΦ : ∀ η : Finset (Fin n) → N, Φ.1 η = fun s => (MvPolynomial.C (e r) :
      MvPolynomial (Fin n) C) • η s) :
    IsRealised q (algebraMap _ (DG.SingularityRing R) r) (homClass Φ) := by
  subst hd
  obtain ⟨a, rfl⟩ := DG.toZeroHomology_surjective r
  rw [show Φ = scalarCycle ((G.koszulDual k).restrictScalars ρ.hom) a from
    Subtype.ext (AddMonoidHom.ext fun (η : Finset (Fin n) → N) => by
      refine (hΦ η).trans (Eq.trans ?_
        (congrArg (fun b => G.exteriorAction.act b η) (hρ a)).symm)
      rw [AlgHom.commutes]
      exact funext fun s => algebraMap_smul (MvPolynomial (Fin n) C) _ (η s))]
  exact isRealised_algebraMap a

include hξ in
/-- A class over a coordinate contraction is realised by the variable. -/
theorem isRealised_X [Fact (IsSemifree R)] (j : Fin n) {d : ℤ} (hd : d = -2)
    (Φ : homCycles ((G.koszulDual k).restrictScalars ρ.hom)
      ((G.koszulDual k).restrictScalars ρ.hom) d)
    (hΦ : ∀ η : Finset (Fin n) → N,
      Φ.1 η = fun s => (MvPolynomial.X j : MvPolynomial (Fin n) C) • η s) :
    IsRealised q (SymmetricAlgebra.ι _ _ (homClass (ξ j))) (homClass Φ) := by
  subst hd
  let ψ : Module.End C (Finset (Fin n) → N) :=
    (familyWedge (MvPolynomial (Fin n) C) N j).restrictScalars C
  have h := isRealised_ι (q := q) (ξ j) ψ.toAddMonoidHom
    (fun hη => G.familyWedge_mem j hη)
    (fun a x => G.exteriorAction.map_smul_pullback (LinearMap.proj j) ψ
      (fun v η => familyWedge_vectorAction j v η) ρ _ (hξ j) a x)
  convert h using 2
  refine Subtype.ext (AddMonoidHom.ext fun (η : Finset (Fin n) → N) => ?_)
  refine (hΦ η).trans ((familyWedge_commutator j η).symm.trans ?_)
  change _ = differential C n N (ψ η) -
    ((-1 : ℤ).negOnePow : ℤ) • ψ (differential C n N η)
  rw [Int.negOnePow_neg, Int.negOnePow_one, Units.val_neg, Units.val_one, neg_smul,
    one_smul, sub_neg_eq_add]
  rfl

include hρ hξ in
/-- A combination of the classes over the coordinate contractions is realised by the same
combination of the variables. -/
theorem isRealised_linearForm [Fact (IsSemifree R)] (hq : IsQuasiIsoMap q)
    (c : Fin n → R.zeroHomology) (t : Finset (Fin n))
    (Φ : homCycles ((G.koszulDual k).restrictScalars ρ.hom)
      ((G.koszulDual k).restrictScalars ρ.hom) (-2 * (1 : ℕ)))
    (hΦ : ∀ η : Finset (Fin n) → N, Φ.1 η = fun s =>
      (∑ j ∈ t, MvPolynomial.C (e (c j)) * MvPolynomial.X j : MvPolynomial (Fin n) C) • η s) :
    IsRealised q (∑ j ∈ t, c j • SymmetricAlgebra.ι _ _ (homClass (ξ j))) (homClass Φ) := by
  induction t using Finset.induction_on generalizing Φ with
  | empty =>
    rw [show Φ = 0 from Subtype.ext (AddMonoidHom.ext fun (η : Finset (Fin n) → N) =>
      (hΦ η).trans (funext fun s => by rw [Finset.sum_empty, zero_smul]; rfl)), Finset.sum_empty]
    exact isRealised_zero _
  | @insert j t hjt ih =>
    obtain ⟨Φc, hΦc⟩ := exists_mulCycle ρ.hom G
      (MvPolynomial.isHomogeneous_C (Fin n) (e (c j)))
    obtain ⟨Φx, hΦx⟩ := exists_mulCycle ρ.hom G (MvPolynomial.isHomogeneous_X C j)
    obtain ⟨Φt, hΦt⟩ := exists_mulCycle ρ.hom G (MvPolynomial.IsHomogeneous.sum t
      (fun i => MvPolynomial.C (e (c i)) * MvPolynomial.X i) 1
      fun i _ => MvPolynomial.isHomogeneous_C_mul_X _ _)
    have hd : -2 * ((1 : ℕ) : ℤ) + -2 * ((0 : ℕ) : ℤ) = -2 * ((1 : ℕ) : ℤ) := by norm_num
    rw [show Φ = ⟨Φc.1.comp Φx.1, comp_mem_homCycles hd Φc.2 Φx.2⟩ + Φt from
      Subtype.ext (AddMonoidHom.ext fun (η : Finset (Fin n) → N) => (hΦ η).trans
        ((funext fun s => by rw [Finset.sum_insert hjt, add_smul, mul_smul]; rfl).trans
          (congrArg₂ (· + ·) ((congrArg Φc.1 (hΦx η)).trans (hΦc _)) (hΦt η)).symm)),
      Finset.sum_insert hjt, Algebra.smul_def]
    exact (IsRealised.mul hq hd (isRealised_algebraMap_C ρ e hρ G q (c j) (by simp) Φc hΦc)
      (isRealised_X ρ ξ hξ G q j (by simp) Φx hΦx)).add (ih Φt hΦt)

end Realised

/-- A polynomial on the chart as a function on the singularities: the constants read through the
chart, the variables go to the classes. -/
noncomputable def chartForm [Fact (IsSemifree R)] :
    MvPolynomial (Fin n) C →+* DG.SingularityRing R :=
  MvPolynomial.eval₂Hom ((algebraMap _ _).comp e.symm.toAlgHom.toRingHom)
    fun j => SymmetricAlgebra.ι _ _ (homClass (ξ j))

theorem chartForm_C [Fact (IsSemifree R)] (c : C) :
    chartForm e ξ (MvPolynomial.C c) = algebraMap _ (DG.SingularityRing R) (e.symm c) :=
  MvPolynomial.eval₂Hom_C _ _ _

theorem chartForm_X [Fact (IsSemifree R)] (j : Fin n) :
    chartForm e ξ (MvPolynomial.X j) = SymmetricAlgebra.ι _ _ (homClass (ξ j)) :=
  MvPolynomial.eval₂Hom_X' _ _ _

include hspan in
/-- When the classes span, every function comes from a polynomial. -/
theorem chartForm_surjective [Fact (IsSemifree R)] :
    Function.Surjective (chartForm e ξ) := fun f => by
  induction f using SymmetricAlgebra.induction with
  | algebraMap r => exact ⟨MvPolynomial.C (e r), by rw [chartForm_C, e.symm_apply_apply]⟩
  | ι ζ =>
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R.zeroHomology).1
      (hspan ▸ Submodule.mem_top : ζ ∈ Submodule.span R.zeroHomology _)
    exact ⟨∑ j, MvPolynomial.C (e (c j)) * MvPolynomial.X j, by
      simp [chartForm_C, chartForm_X, ← hc, Algebra.smul_def]⟩
  | mul a b ha hb =>
    obtain ⟨a, rfl⟩ := ha
    obtain ⟨b, rfl⟩ := hb
    exact ⟨a * b, map_mul _ _ _⟩
  | add a b ha hb =>
    obtain ⟨a, rfl⟩ := ha
    obtain ⟨b, rfl⟩ := hb
    exact ⟨a + b, map_add _ _ _⟩

/-- A linear form goes to the combination of the classes. -/
theorem chartForm_sum_C_mul_X [Fact (IsSemifree R)] (c : Fin n → C) :
    chartForm e ξ (∑ j, MvPolynomial.C (c j) * MvPolynomial.X j) =
      SymmetricAlgebra.ι _ _ (∑ j, e.symm (c j) • homClass (ξ j)) := by
  simp [chartForm_C, chartForm_X, Algebra.smul_def]

include hspan in
/-- Every homogeneous function is the function of a form of its degree. -/
theorem exists_chartForm_eq [Fact (IsSemifree R)] {p : ℕ} {f : DG.SingularityRing R}
    (hf : f ∈ DG.degreeTwoPart R ^ p) :
    ∃ g : MvPolynomial (Fin n) C, g.IsHomogeneous p ∧ chartForm e ξ g = f := by
  induction hf using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    exact ⟨MvPolynomial.C (e r), MvPolynomial.isHomogeneous_C _ _, by
      rw [chartForm_C, e.symm_apply_apply]⟩
  | add a b l _ _ iha ihb =>
    obtain ⟨g, hg, rfl⟩ := iha
    obtain ⟨g', hg', rfl⟩ := ihb
    exact ⟨g + g', hg.add hg', map_add _ _ _⟩
  | mem_mul m hm l a _ ih =>
    obtain ⟨ζ, rfl⟩ := hm
    obtain ⟨g, hg, rfl⟩ := ih
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R.zeroHomology).1
      (hspan ▸ Submodule.mem_top : ζ ∈ Submodule.span R.zeroHomology _)
    refine ⟨(∑ j, MvPolynomial.C (e (c j)) * MvPolynomial.X j) * g,
      Nat.add_comm 1 l ▸ (MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ =>
        MvPolynomial.isHomogeneous_C_mul_X _ _).mul hg, ?_⟩
    rw [map_mul, chartForm_sum_C_mul_X]
    simp only [e.symm_apply_apply, hc]

section Realised

variable [Fact (IsSemifree R)] {ρ : R.obj ⟶ (exteriorDG k C (Fin n → C)).obj} {p p' : ℕ}
  {f f' : DG.SingularityRing R} {g g' : MvPolynomial (Fin n) C}

/-- A product of realised functions is realised by the product of the forms. -/
theorem IsRealisedOnDuals.mul (hg : g.IsHomogeneous p) (hg' : g'.IsHomogeneous p')
    (h : IsRealisedOnDuals ρ f p g) (h' : IsRealisedOnDuals ρ f' p' g') :
    IsRealisedOnDuals ρ (f * f') (p + p') (g * g') := by
  intro N _ _ _ _ G F q hq Φ hΦ
  obtain ⟨Φ₁, hΦ₁⟩ := exists_mulCycle ρ G hg
  obtain ⟨Φ₂, hΦ₂⟩ := exists_mulCycle ρ G hg'
  have hde : -2 * (p' : ℤ) + -2 * (p : ℤ) = -2 * ((p + p' : ℕ) : ℤ) := by push_cast; ring
  rw [show homClass Φ = homComp hde (homClass Φ₁) (homClass Φ₂) from
    congrArg homClass (Subtype.ext (AddMonoidHom.ext fun (η : Finset (Fin n) → N) =>
      (hΦ η).trans ((funext fun s => mul_smul g g' (η s)).trans
        ((congrArg Φ₁.1 (hΦ₂ η)).trans (hΦ₁ _)).symm)))]
  exact IsRealised.mul hq hde (h G q hq Φ₁ hΦ₁) (h' G q hq Φ₂ hΦ₂)

/-- The power of exponent `m + 1` of a realised function is realised by that power of the form. -/
theorem IsRealisedOnDuals.pow (hg : g.IsHomogeneous p) (h : IsRealisedOnDuals ρ f p g) (m : ℕ) :
    IsRealisedOnDuals ρ (f ^ (m + 1)) (p * (m + 1)) (g ^ (m + 1)) := by
  induction m with
  | zero =>
    rw [show p * (0 + 1) = p by omega, pow_one, pow_one]
    exact h
  | succ m ih =>
    rw [pow_succ f, pow_succ g, Nat.mul_succ]
    exact ih.mul (hg.pow (m + 1)) hg h

end Realised

include hρ hξ in
/-- A form realises its function. -/
theorem isRealisedOnDuals_chartForm [Fact (IsSemifree R)] {p : ℕ} {g : MvPolynomial (Fin n) C}
    (hg : g.IsHomogeneous p) :
    IsRealisedOnDuals ρ.hom (chartForm e ξ g) p g := by
  have h : g ∈ MvPolynomial.homogeneousSubmodule (Fin n) C 1 ^ p := by
    rw [MvPolynomial.homogeneousSubmodule_one_pow]
    exact hg
  clear hg
  induction h using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    intro N _ _ _ _ G F q _ Φ hΦ
    rw [MvPolynomial.algebraMap_eq, chartForm_C]
    exact isRealised_algebraMap_C ρ e hρ G q (e.symm r) (by simp) Φ
      (by simpa only [e.apply_symm_apply, MvPolynomial.algebraMap_eq] using hΦ)
  | add a b l ha hb iha ihb =>
    rw [MvPolynomial.homogeneousSubmodule_one_pow] at ha hb
    intro N _ _ _ _ G F q hq Φ hΦ
    obtain ⟨Φa, hΦa⟩ := exists_mulCycle ρ.hom G ha
    obtain ⟨Φb, hΦb⟩ := exists_mulCycle ρ.hom G hb
    rw [show Φ = Φa + Φb from Subtype.ext (AddMonoidHom.ext fun (η : Finset (Fin n) → N) =>
      (hΦ η).trans ((funext fun s => add_smul a b (η s)).trans
        (congrArg₂ (· + ·) (hΦa η) (hΦb η)).symm)), map_add]
    exact (iha G q hq Φa hΦa).add (ihb G q hq Φb hΦb)
  | mem_mul m hm l a ha ih =>
    rw [MvPolynomial.homogeneousSubmodule_one_pow] at ha
    have hm' := hm
    rw [MvPolynomial.homogeneousSubmodule_one_eq_span_X,
      Submodule.mem_span_range_iff_exists_fun] at hm'
    obtain ⟨c, rfl⟩ := hm'
    simp only [MvPolynomial.smul_eq_C_mul] at hm ⊢
    have hL : IsRealisedOnDuals ρ.hom
        (chartForm e ξ (∑ j, MvPolynomial.C (c j) * MvPolynomial.X j)) 1
        (∑ j, MvPolynomial.C (c j) * MvPolynomial.X j) := by
      intro N _ _ _ _ G F q hq Φ hΦ
      rw [chartForm_sum_C_mul_X, map_sum]
      simp only [map_smul]
      exact isRealised_linearForm ρ e ξ hρ hξ G q hq _ Finset.univ Φ
        (by simpa only [e.apply_symm_apply] using hΦ)
    rw [map_mul, Nat.succ_eq_one_add]
    intro N _ _ _ _
    exact IsRealisedOnDuals.mul hm ha hL ih (N := N)

include hρ hξ hspan in
/-- An element of degree `2p` of the singularity ring is realised on the Koszul dual of every
graded module by multiplication by one form of degree `p`. -/
theorem exists_polynomial_isRealised [Fact (IsSemifree R)] {p : ℕ} {f : DG.SingularityRing R}
    (hf : f ∈ DG.degreeTwoPart R ^ p) :
    ∃ g : MvPolynomial (Fin n) C, g.IsHomogeneous p ∧ IsRealisedOnDuals ρ.hom f p g := by
  obtain ⟨g, hg, rfl⟩ := exists_chartForm_eq e ξ hspan hf
  exact ⟨g, hg, isRealisedOnDuals_chartForm ρ e ξ hρ hξ hg⟩

end DerivedGeometry.SupportConditions
