/-
Multiplicities, domains and indices of juxtaposed classes of Whitney disks.
-/
import Canon.FloerAnalysis.Domain
import Canon.FloerAnalysis.Juxtaposition
import Canon.Lemmas.FloerAnalysis.CLS.MaslovSplice
import Canon.Lemmas.FloerAnalysis.CLS.Representative

/-!
# Juxtaposed classes

Read as paths of arcs, juxtaposition of classes is composition of paths.  So it is associative,
has inverses, and adds multiplicities, domains and Maslov indices.

## Main results

* `FloerAnalysis.classEquiv_juxtapose`: juxtaposition and composition of paths.
* `FloerAnalysis.juxtapose_assoc`: associativity.
* `FloerAnalysis.isClassMultiplicity_juxtapose`, `FloerAnalysis.isDomain_juxtapose`,
  `FloerAnalysis.isMaslovIndex_juxtapose`: the sums.
* `FloerAnalysis.isWFree_juxtapose_iff`: the basepoints.
* `FloerAnalysis.exists_inverse_class`: inverse classes.
-/

open Set Metric Complex HeegaardFloer HeegaardFloer.WhitneyPath
open scoped Manifold Topology

noncomputable section

namespace FloerAnalysis

section Paths

variable {X : Type*} [TopologicalSpace X] {Tα Tβ : Set X} {x y z w : X}

/-- As paths of arcs the juxtaposition of two classes is their composite. -/
theorem classEquiv_juxtapose (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tα ∩ Tβ) (hz : z ∈ Tα ∩ Tβ)
    (φ : WhitneyClass Tα Tβ x y) (ψ : WhitneyClass Tα Tβ y z) :
    classEquiv hx hz (juxtapose φ ψ) =
      (classEquiv hx hy φ).trans (classEquiv hy hz ψ) := by
  induction φ using Quot.ind with
  | mk u =>
    induction ψ using Quot.ind with
    | mk v =>
      rw [← classEquiv_splice (hx := hx) (hy := hy) (hz := hz) u v]
      refine congrArg (fun r => classEquiv hx hz (Quot.mk _ r))
        (Subtype.ext (ContinuousMap.ext fun p => ?_))
      rw [← CLS.diskExtension_apply (splice u v hx hy hz).1 p]
      change (if (p : ℂ).im ≤ 0 then u.1 (lowerHalf p) else v.1 (upperHalf p)) = _
      split_ifs with h
      · rw [MaslovSplice.diskExtension_splice_lower hx hy hz u v p.2 h,
          show MaslovSplice.lowerMap p = (lowerHalf p : ℂ) by
            (apply Complex.ext <;> simp [MaslovSplice.lowerMap, coe_lowerHalf]); ring,
          CLS.diskExtension_apply]
      · rw [MaslovSplice.diskExtension_splice_upper hx hy hz u v p.2 (not_le.1 h).le,
          show MaslovSplice.upperMap p = (upperHalf p : ℂ) by
            (apply Complex.ext <;> simp [MaslovSplice.upperMap, coe_upperHalf]); ring,
          CLS.diskExtension_apply]

/-- Juxtaposition of classes is associative. -/
theorem juxtapose_assoc (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tα ∩ Tβ) (hz : z ∈ Tα ∩ Tβ)
    (hw : w ∈ Tα ∩ Tβ) (φ : WhitneyClass Tα Tβ x y) (ψ : WhitneyClass Tα Tβ y z)
    (χ : WhitneyClass Tα Tβ z w) :
    juxtapose (juxtapose φ ψ) χ = juxtapose φ (juxtapose ψ χ) := by
  apply (classEquiv hx hw).injective
  rw [classEquiv_juxtapose hx hz hw, classEquiv_juxtapose hx hy hz, classEquiv_juxtapose hx hy hw,
    classEquiv_juxtapose hy hz hw, Path.Homotopic.Quotient.trans_assoc]

/-- The class of the constant disk is neutral. -/
theorem juxtapose_refl (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tα ∩ Tβ) (φ : WhitneyClass Tα Tβ x y) :
    juxtapose φ ((classEquiv hy hy).symm (Path.Homotopic.Quotient.refl _)) = φ ∧
      juxtapose ((classEquiv hx hx).symm (Path.Homotopic.Quotient.refl _)) φ = φ := by
  constructor <;> apply (classEquiv hx hy).injective
  · rw [classEquiv_juxtapose hx hy hy, Equiv.apply_symm_apply,
      Path.Homotopic.Quotient.trans_refl]
  · rw [classEquiv_juxtapose hx hx hy, Equiv.apply_symm_apply,
      Path.Homotopic.Quotient.refl_trans]

end Paths

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

section Multiplicity

variable {a b : Fin d → Set S} {x y z : SymmetricProductSpace S d}

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- A point off the curves lies on no curve. -/
theorem notMem_of_mem_offCurves {p : S} (hp : p ∈ offCurves a b) :
    (∀ k, p ∉ a k) ∧ ∀ k, p ∉ b k := by
  simp only [offCurves, curveUnion, mem_compl_iff, mem_union, mem_iUnion, not_or,
    not_exists] at hp
  exact hp

/-- At a point off the curves the multiplicities of two classes add under juxtaposition. -/
theorem isClassMultiplicity_juxtapose {p : S} (hp : p ∈ offCurves a b)
    (hx : x ∈ torus a ∩ torus b) (hy : y ∈ torus a ∩ torus b) (hz : z ∈ torus a ∩ torus b)
    {φ : WhitneyClass (torus a) (torus b) x y} {ψ : WhitneyClass (torus a) (torus b) y z}
    {n m : ℤ} (hn : IsClassMultiplicity a b p φ n) (hm : IsClassMultiplicity a b p ψ m) :
    IsClassMultiplicity a b p (juxtapose φ ψ) (n + m) := by
  obtain ⟨hpa, hpb⟩ := notMem_of_mem_offCurves hp
  obtain ⟨r, hr⟩ := CLS.exists_hasClassMultiplicity hpa hpb (juxtapose φ ψ)
  exact hasClassMultiplicity_trans SymmetricProductSpace.isQuotientMap_mk
    SymmetricProductSpace.mk_eq_mk_iff hpa hpb hx hy hz (classEquiv_juxtapose hx hy hz φ ψ)
    hn hm hr ▸ hr

/-- The domain of a juxtaposition is the sum of the domains. -/
theorem isDomain_juxtapose (hx : x ∈ torus a ∩ torus b) (hy : y ∈ torus a ∩ torus b)
    (hz : z ∈ torus a ∩ torus b) {φ : WhitneyClass (torus a) (torus b) x y}
    {ψ : WhitneyClass (torus a) (torus b) y z} {f g : S → ℤ} (hf : IsDomain a b φ f)
    (hg : IsDomain a b ψ g) : IsDomain a b (juxtapose φ ψ) (f + g) := by
  intro p hp n
  have h := isClassMultiplicity_juxtapose hp hx hy hz ((hf p hp _).2 rfl) ((hg p hp _).2 rfl)
  obtain ⟨hpa, hpb⟩ := notMem_of_mem_offCurves hp
  exact ⟨fun hn => DiagramClasses.hasClassMultiplicity_unique hpa hpb hn h, fun hn => hn ▸ h⟩

omit [Nonempty S] in
/-- Off the curves a class is `w`-free exactly when its multiplicities at the basepoints
vanish. -/
theorem isWFree_iff {k : ℕ} {w : Fin k → S} (hw : ∀ i, w i ∈ offCurves a b)
    {φ : WhitneyClass (torus a) (torus b) x y} :
    IsWFree a b w φ ↔ ∀ i, IsClassMultiplicity a b (w i) φ 0 := by
  refine ⟨fun h i => (h i 0).2 rfl, fun h i n => ?_⟩
  obtain ⟨hpa, hpb⟩ := notMem_of_mem_offCurves (hw i)
  exact ⟨fun hn => DiagramClasses.hasClassMultiplicity_unique hpa hpb hn (h i),
    fun hn => hn ▸ h i⟩

/-- When one of two classes is `w`-free, so is the juxtaposition exactly when the other is. -/
theorem isWFree_juxtapose_iff {k : ℕ} {w : Fin k → S} (hw : ∀ i, w i ∈ offCurves a b)
    (hx : x ∈ torus a ∩ torus b) (hy : y ∈ torus a ∩ torus b) (hz : z ∈ torus a ∩ torus b)
    (φ : WhitneyClass (torus a) (torus b) x y) (ψ : WhitneyClass (torus a) (torus b) y z) :
    (IsWFree a b w φ → (IsWFree a b w (juxtapose φ ψ) ↔ IsWFree a b w ψ)) ∧
      (IsWFree a b w ψ → (IsWFree a b w (juxtapose φ ψ) ↔ IsWFree a b w φ)) := by
  simp only [isWFree_iff hw]
  have key : ∀ i, ∃ n m, IsClassMultiplicity a b (w i) φ n ∧ IsClassMultiplicity a b (w i) ψ m ∧
      ∀ r, IsClassMultiplicity a b (w i) (juxtapose φ ψ) r ↔ r = n + m := fun i => by
    obtain ⟨hpa, hpb⟩ := notMem_of_mem_offCurves (hw i)
    obtain ⟨n, hn⟩ := CLS.exists_hasClassMultiplicity hpa hpb φ
    obtain ⟨m, hm⟩ := CLS.exists_hasClassMultiplicity hpa hpb ψ
    have h := isClassMultiplicity_juxtapose (hw i) hx hy hz hn hm
    exact ⟨n, m, hn, hm, fun r =>
      ⟨fun hr => DiagramClasses.hasClassMultiplicity_unique hpa hpb hr h, fun hr => hr ▸ h⟩⟩
  have uniq : ∀ i {r s : ℤ} {u v : SymmetricProductSpace S d}
      {χ : WhitneyClass (torus a) (torus b) u v}, IsClassMultiplicity a b (w i) χ r →
        IsClassMultiplicity a b (w i) χ s → r = s := fun i _ _ _ _ _ hr hs =>
    DiagramClasses.hasClassMultiplicity_unique (notMem_of_mem_offCurves (hw i)).1
      (notMem_of_mem_offCurves (hw i)).2 hr hs
  constructor
  all_goals
    intro h
    refine ⟨fun h' i => ?_, fun h' i => ?_⟩ <;>
      obtain ⟨n, m, hn, hm, hr⟩ := key i
  · have e1 := uniq i hn (h i)
    have e2 := (hr 0).1 (h' i)
    rwa [show (0 : ℤ) = m by omega]
  · have e1 := uniq i hn (h i)
    have e2 := uniq i hm (h' i)
    exact (hr 0).2 (by omega)
  · have e1 := uniq i hm (h i)
    have e2 := (hr 0).1 (h' i)
    rwa [show (0 : ℤ) = n by omega]
  · have e1 := uniq i hm (h i)
    have e2 := uniq i hn (h' i)
    exact (hr 0).2 (by omega)

end Multiplicity

section Index

variable {a b : Fin d → Circle → S} (ha : CurveFamily.IsCurveFamily a)
  (hb : CurveFamily.IsCurveFamily b) (hab : CurveFamily.Crosses a b)
  {x y z : SymmetricProductSpace S d}
  (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b)) (hy : y ∈ torus (range ∘ a) ∩ torus (range ∘ b))
  (hz : z ∈ torus (range ∘ a) ∩ torus (range ∘ b))

include ha hb hab hx hy hz in
/-- The Maslov index of a juxtaposition is the sum of the indices. -/
theorem isMaslovIndex_juxtapose {φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y}
    {ψ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) y z} {μ ν : ℤ}
    (hμ : IsMaslovIndex (range ∘ a) (range ∘ b) φ μ)
    (hν : IsMaslovIndex (range ∘ a) (range ∘ b) ψ ν) (ρ : ℤ) :
    IsMaslovIndex (range ∘ a) (range ∘ b) (juxtapose φ ψ) ρ ↔ ρ = μ + ν := by
  obtain ⟨r, hr, huniq⟩ :=
    DiagramClasses.existsUnique_hasClassMaslovIndex ha hb hab (juxtapose φ ψ)
  have e : r = μ + ν := by
    refine MaslovSplice.maslovIndex_trans ha hb hab hx hy hz hμ hν ?_
    rw [← classEquiv_juxtapose hx hy hz]
    exact ((classEquiv hx hz).symm_apply_apply _).symm ▸ hr
  exact ⟨fun h => e ▸ huniq ρ h, fun h => by rw [h, ← e]; exact hr⟩

include ha hb hab hx hy in
/-- Every class has an inverse, with the opposite domain and Maslov index. -/
theorem exists_inverse_class (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y) :
    ∃ ψ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) y x,
      juxtapose φ ψ = (classEquiv hx hx).symm (Path.Homotopic.Quotient.refl _) ∧
      juxtapose ψ φ = (classEquiv hy hy).symm (Path.Homotopic.Quotient.refl _) ∧
      (∀ f, IsDomain (range ∘ a) (range ∘ b) φ f → IsDomain (range ∘ a) (range ∘ b) ψ (-f)) ∧
      ∀ μ, IsMaslovIndex (range ∘ a) (range ∘ b) φ μ →
        IsMaslovIndex (range ∘ a) (range ∘ b) ψ (-μ) := by
  refine ⟨(classEquiv hy hx).symm (classEquiv hx hy φ).symm, ?_, ?_, ?_, fun μ hμ =>
    MaslovSplice.maslovIndex_symm ha hb hab hx hy hμ⟩
  · rw [Equiv.eq_symm_apply, classEquiv_juxtapose hx hy hx, Equiv.apply_symm_apply,
      Path.Homotopic.Quotient.trans_symm]
  · rw [Equiv.eq_symm_apply, classEquiv_juxtapose hy hx hy, Equiv.apply_symm_apply,
      Path.Homotopic.Quotient.symm_trans]
  · intro f hf p hp n
    obtain ⟨hpa, hpb⟩ := notMem_of_mem_offCurves hp
    obtain ⟨m, hm⟩ := CLS.exists_hasClassMultiplicity hpa hpb
      ((classEquiv hy hx).symm (classEquiv hx hy φ).symm)
    have e := hasClassMultiplicity_symm SymmetricProductSpace.isQuotientMap_mk
      SymmetricProductSpace.mk_eq_mk_iff hpa hpb hx hy (Equiv.apply_symm_apply _ _)
      ((hf p hp _).2 rfl) hm
    exact ⟨fun hn => (DiagramClasses.hasClassMultiplicity_unique hpa hpb hn hm).trans e,
      fun hn => by rw [hn, Pi.neg_apply, ← e]; exact hm⟩

end Index

end FloerAnalysis
