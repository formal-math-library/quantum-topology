/-
Copies of hat complexes with integer gradings are carried along equivalences.
-/
import Canon.Lemmas.FloerAnalysis.ALG.HatEquivalence
import Canon.Lemmas.FloerAnalysis.ALG.HatPartners
import Canon.Lemmas.FloerAnalysis.BP.MoveChain
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves
import Canon.FloerAnalysis.TensorV

/-!
# Copies of hat complexes along equivalences

Suppose that any two generators of two diagrams are joined by classes with one multiplicity at
all basepoints, and that their hat complexes are equivalent.  If the second complex has a copy
with integer gradings and homology, then the first has one too: the equivalence relates some
generators, so its relative grading is single-valued as well.  All copies are then equivalent up
to one shift of each grading.

## Main results

* `FloerAnalysis.BP.ClassesJoin`: any two generators are joined by such classes.
* `FloerAnalysis.BP.exists_isHatComplex_of_areEquivalent`: the copy.
* `FloerAnalysis.BP.exists_equivalent_shift_of_areEquivalent`: its uniqueness up to shifts.
-/

open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.BP

open HeegaardFloer GridConcordance

/-- Any two generators of the diagram are joined by a class with one multiplicity at all
basepoints, multiplicities at the further points and a Maslov index. -/
def ClassesJoin (D : PointedDiagram) (z : Finset D.Surface) : Prop :=
  ∀ x y : D.Generator,
    ∃ (φ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) y) (c : ℤ) (n : D.Surface → ℤ) (μ : ℤ),
      (∀ i, IsClassMultiplicity (Set.range ∘ D.lower) (Set.range ∘ D.upper) (D.w i) φ c) ∧
        (∀ p ∈ z, IsClassMultiplicity (Set.range ∘ D.lower) (Set.range ∘ D.upper) p φ (n p)) ∧
        IsMaslovIndex (Set.range ∘ D.lower) (Set.range ∘ D.upper) φ μ

variable {D D' : PointedDiagram} {z : Finset D.Surface} {z' : Finset D'.Surface}
  {J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  {J' : ℝ → ∀ x : SymmetricProductSpace D'.Surface D'.d,
    TangentSpace 𝓘(ℝ, Fin D'.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D'.d → ℂ) x}

/-- Joined generators have a relative degree. -/
theorem ClassesJoin.exists_hasDegreeDifference (h : ClassesJoin D z) (x y : D.Generator) :
    ∃ m, D.HasDegreeDifference x y m := by
  obtain ⟨φ, c, -, μ, hw, -, hμ⟩ := h x y
  exact ⟨_, φ, μ, fun _ => c, hμ, hw, rfl⟩

/-- Joined generators are joined in the sense of the comparison of copies. -/
theorem ClassesJoin.exists_class (h : ClassesJoin D z) (x y : D.Generator) :
    ∃ (φ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) y) (c : ℤ) (n : D.Surface → ℤ),
      (∀ i, IsClassMultiplicity (Set.range ∘ D.lower) (Set.range ∘ D.upper) (D.w i) φ c) ∧
        ∀ p ∈ z, IsClassMultiplicity (Set.range ∘ D.lower) (Set.range ∘ D.upper) p φ (n p) :=
  let ⟨φ, c, n, _, hw, hn, _⟩ := h x y
  ⟨φ, c, n, hw, hn⟩

/-- A complex equivalent to one with homology is related to it by some pair of generators. -/
theorem exists_related {G : Type*} {d : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)}
    {deg : G → G → ℤ → Prop} {C : FilteredComplex}
    (h : AreFilteredHomotopyEquivalent d deg (fun _ => (0 : ℤ)) C.d
      (fun x y m => C.maslov x - C.maslov y = m) (fun _ => (0 : ℤ)))
    (hC : ∃ e, ¬ Subsingleton (degreeHomology C e)) :
    ∃ (x : G) (x' : C.Generator), ∀ m, deg x x m ↔ C.maslov x' - C.maslov x' = m := by
  classical
  obtain ⟨-, -, f, g, k, k', R, hf, -, hR, -, hk', -, -, -, r'⟩ := h
  by_contra hno
  have hno' : ∀ x x', ¬ R x x' := fun x x' hx => hno ⟨x, x', fun m => hR x x' x x' m hx hx⟩
  obtain ⟨e, he⟩ := hC
  refine he (Submodule.Quotient.subsingleton_iff.2 (eq_top_iff.2 fun v _ => ?_))
  obtain ⟨hv, hker⟩ := Submodule.mem_inf.1 v.2
  have hf0 : ∀ w, f w = 0 := by
    have : f = 0 := Finsupp.lhom_ext fun x a => by
      rw [← Finsupp.smul_single_one, map_smul, map_smul,
        show f (Finsupp.single x 1) = 0 from Finsupp.support_eq_empty.1
          (Finset.eq_empty_of_forall_notMem fun x' hx' => hno' x x' (hf x x' hx').1)]
      simp
    simp [this]
  have hk := LinearMap.congr_fun r' (v : C.Generator →₀ ZMod 2)
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
    hf0, zero_sub, LinearMap.mem_ker.1 hker, map_zero, add_zero] at hk
  refine ⟨-k' v, Submodule.neg_mem _ ?_, by rw [map_neg, hk, neg_neg]; rfl⟩
  exact FilteredComplex.mem_grading_of_forall C C k'
    (fun x y hy => by have := (hk' x y hy).1; omega) e _ hv

/-- A copy of the hat complex as a relatively graded complex without levels. -/
theorem areFilteredHomotopyEquivalent_copy
    (h : IsRelativelyGradedComplex (D'.hatDifferential J') D'.HasDegreeDifference
      fun _ => (0 : ℤ))
    (hdeg : ∀ x y, ∃ m, D'.HasDegreeDifference x y m) {C : FilteredComplex}
    (hC : IsHatComplex D' J' z' C) :
    AreFilteredHomotopyEquivalent C.d (fun x y m => C.maslov x - C.maslov y = m)
      (fun _ => (0 : ℤ)) (D'.hatDifferential J') D'.HasDegreeDifference (fun _ => (0 : ℤ)) := by
  classical
  obtain ⟨e, heM, -, hed⟩ := hC
  refine AreFilteredHomotopyEquivalent.of_generatorEquiv
    ((isRelativelyGradedComplex_filteredComplex C).map_levels (φ := fun _ => (0 : ℤ))
      monotone_const) h e (fun x y m => ⟨fun hm => ?_, heM x y m⟩) (fun _ => rfl) fun x => ?_
  · obtain ⟨m', hm'⟩ := hdeg (e x) (e y)
    obtain rfl : m' = m := (heM x y m' hm').symm.trans hm
    exact hm'
  · refine Finsupp.ext fun y => ?_
    rw [← e.apply_symm_apply y, Finsupp.mapDomain_apply e.injective, hed]

/-- **Copies are carried along equivalences.** -/
theorem exists_isHatComplex_of_areEquivalent (h : AreHatEquivalent D J z D' J' z')
    (hz : D.VanishesOnPeriodic z) (hj : ClassesJoin D z) (hj' : ClassesJoin D' z')
    {C' : FilteredComplex} (hC' : IsHatComplex D' J' z' C')
    (hne : ∃ e, ¬ Subsingleton (degreeHomology C' e)) :
    ∃ C, IsHatComplex D J z C := by
  classical
  obtain ⟨x₀, x₀', hiff⟩ := exists_related
    (h.1.trans (areFilteredHomotopyEquivalent_copy h.1.2.1 hj'.exists_hasDegreeDifference hC').symm)
    hne
  have hrg := h.1.1
  have hdeg := hj.exists_hasDegreeDifference
  have hzero : ∀ x m, D.HasDegreeDifference x x m → m = 0 := by
    intro x m hm
    obtain ⟨a, ha⟩ := hdeg x x₀
    have h1 := hrg.deg_add _ _ _ _ _ (hrg.deg_add _ _ _ _ _ (hrg.deg_symm _ _ _ ha) hm) ha
    have := (hiff _).1 h1
    omega
  have huniq : ∀ x y a b, D.HasDegreeDifference x y a → D.HasDegreeDifference x y b → a = b := by
    intro x y a b ha hb
    have := hzero x _ (hrg.deg_add _ _ _ _ _ ha (hrg.deg_symm _ _ _ hb))
    omega
  choose M hM using fun x => hdeg x x₀
  obtain ⟨A, hA⟩ := (h.2.1 hz).2.1
  obtain ⟨A', -, hequiv⟩ := (h.2.1 hz).2.2 A hA
  have hMdiff : ∀ x y m, D.HasDegreeDifference x y m → M x - M y = m := fun x y m hm => by
    have := huniq x x₀ _ _ (hrg.deg_add _ _ _ _ _ hm (hM y)) (hM x)
    omega
  let C : FilteredComplex :=
    { Generator := D.Generator
      finite_generator := D.finite_generator
      maslov := M
      level := A
      d := D.hatDifferential J
      d_comp_d := hrg.d_comp_d
      maslov_of_mem_support := fun x y hy => by
        have := hMdiff x y 1 (hrg.deg_of_mem_support x y hy)
        omega
      level_le_of_mem_support := hequiv.1.level_le_of_mem_support }
  exact ⟨C, Equiv.refl _, hMdiff, hA, fun _ _ => rfl⟩

/-- **Copies are unique up to shifts.** -/
theorem exists_equivalent_shift_of_areEquivalent (h : AreHatEquivalent D J z D' J' z')
    (hz : D.VanishesOnPeriodic z) (hj : ClassesJoin D z) (hj' : ClassesJoin D' z')
    {C C' : FilteredComplex} (hC : IsHatComplex D J z C) (hC' : IsHatComplex D' J' z' C') :
    ∃ m a : ℤ, C.Equivalent (shift C' m a) :=
  IsHatComplex.exists_equivalent_shiftComplex hC hC' h hz hj.exists_hasDegreeDifference
    hj'.exists_hasDegreeDifference hj'.exists_class

end FloerAnalysis.BP

end
