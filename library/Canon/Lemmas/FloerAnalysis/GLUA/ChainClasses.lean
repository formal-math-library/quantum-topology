/-
Classes of chains of Whitney disks, their indices and their basepoints.
-/
import Canon.Lemmas.FloerAnalysis.CLS.JuxtaposeClass
import Canon.Lemmas.FloerAnalysis.CPT.ChainClass
import Mathlib.Algebra.BigOperators.Fin

/-!
# Classes of chains

The class of a chain of `m + 1` classes through the points `y 0, …, y (m + 1)` is their iterated
juxtaposition.  Its Maslov index is the sum of the indices and its multiplicity at a point off the
curves the sum of the multiplicities.  So a chain of index two all of whose members have index at
least one has one or two members, and when its class is free of the basepoints and the members
have non-negative multiplicities there, every member is free of them.

## Main results

* `FloerAnalysis.GLUA.juxtaposeChain`: the iterated juxtaposition.
* `FloerAnalysis.GLUA.length_le_two_of_index_two`
* `FloerAnalysis.GLUA.isWFree_of_juxtaposeChain`
-/

open Set HeegaardFloer

noncomputable section

namespace FloerAnalysis.GLUA

/-- The iterated juxtaposition of a non-empty chain of classes. -/
def juxtaposeChain {X : Type*} [TopologicalSpace X] {Tα Tβ : Set X} :
    ∀ {m : ℕ} (y : Fin (m + 2) → X),
      (∀ i : Fin (m + 1), WhitneyClass Tα Tβ (y i.castSucc) (y i.succ)) →
        WhitneyClass Tα Tβ (y 0) (y (Fin.last (m + 1)))
  | 0, _, ψ => ψ 0
  | m + 1, y, ψ =>
    juxtapose (juxtaposeChain (fun j => y j.castSucc) fun i => ψ i.castSucc) (ψ (Fin.last (m + 1)))

/-- Read in the paths of arcs, the class of a chain of classes is the composite of any
representing paths. -/
theorem classEquiv_juxtaposeChain {X : Type*} [TopologicalSpace X] {Tα Tβ : Set X} {m : ℕ}
    {y : Fin (m + 2) → X} (hy : ∀ j, y j ∈ Tα ∩ Tβ)
    (ψ : ∀ i : Fin (m + 1), WhitneyClass Tα Tβ (y i.castSucc) (y i.succ))
    (γ : ∀ i : Fin (m + 1), Path (WhitneyPath.constArc (y i.castSucc) (hy i.castSucc))
      (WhitneyPath.constArc (y i.succ) (hy i.succ)))
    (hγ : ∀ i, WhitneyPath.classEquiv (hy i.castSucc) (hy i.succ) (ψ i) =
      Path.Homotopic.Quotient.mk (γ i)) :
    WhitneyPath.classEquiv (hy 0) (hy (Fin.last (m + 1))) (juxtaposeChain y ψ) =
      Path.Homotopic.Quotient.mk
        (Path.concat (fun j => WhitneyPath.constArc (y j) (hy j)) γ) := by
  induction m with
  | zero =>
    refine (hγ 0).trans ?_
    exact (Path.Homotopic.Quotient.eq.2
      (Path.Homotopic.concat_one (fun j => WhitneyPath.constArc (y j) (hy j)) γ)).symm
  | succ m ih =>
    rw [Path.concat_succ]
    erw [Path.Homotopic.Quotient.mk_trans]
    refine (classEquiv_juxtapose (hy _) (hy (Fin.last (m + 1)).castSucc) (hy _) _ _).trans ?_
    exact congrArg₂ Path.Homotopic.Quotient.trans
      (ih (y := fun j => y j.castSucc) (fun j => hy j.castSucc) (fun i => ψ i.castSucc)
        (fun i => γ i.castSucc) fun i => hγ i.castSucc) (hγ (Fin.last (m + 1)))

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

section Index

variable {a b : Fin d → Circle → S} (ha : CurveFamily.IsCurveFamily a)
  (hb : CurveFamily.IsCurveFamily b) (hab : CurveFamily.Crosses a b)

include ha hb hab in
/-- The index of a chain is the sum of the indices of its members. -/
theorem isMaslovIndex_juxtaposeChain {m : ℕ} {y : Fin (m + 2) → SymmetricProductSpace S d}
    (hy : ∀ j, y j ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    {ψ : ∀ i : Fin (m + 1), WhitneyClass (torus (range ∘ a)) (torus (range ∘ b))
      (y i.castSucc) (y i.succ)} {μ : Fin (m + 1) → ℤ}
    (hμ : ∀ i, IsMaslovIndex (range ∘ a) (range ∘ b) (ψ i) (μ i)) :
    IsMaslovIndex (range ∘ a) (range ∘ b) (juxtaposeChain y ψ) (∑ i, μ i) := by
  induction m with
  | zero => simpa [juxtaposeChain] using hμ 0
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    exact (isMaslovIndex_juxtapose ha hb hab (hy _) (hy (Fin.last (m + 1)).castSucc) (hy _)
      (ih (y := fun j => y j.castSucc) (fun j => hy j.castSucc) fun i => hμ i.castSucc)
      (hμ (Fin.last (m + 1))) _).2 rfl

include ha hb hab in
/-- A chain of index two whose members have index at least one has at most two members. -/
theorem length_le_two_of_index_two {m : ℕ} {y : Fin (m + 2) → SymmetricProductSpace S d}
    (hy : ∀ j, y j ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    {ψ : ∀ i : Fin (m + 1), WhitneyClass (torus (range ∘ a)) (torus (range ∘ b))
      (y i.castSucc) (y i.succ)}
    (h2 : IsMaslovIndex (range ∘ a) (range ∘ b) (juxtaposeChain y ψ) 2)
    (h1 : ∀ i μ, IsMaslovIndex (range ∘ a) (range ∘ b) (ψ i) μ → 1 ≤ μ) : m ≤ 1 := by
  choose μ hμ _ using fun i => DiagramClasses.existsUnique_hasClassMaslovIndex ha hb hab (ψ i)
  obtain ⟨r, -, huniq⟩ :=
    DiagramClasses.existsUnique_hasClassMaslovIndex ha hb hab (juxtaposeChain y ψ)
  have e : (∑ i, μ i) = 2 :=
    (huniq _ (isMaslovIndex_juxtaposeChain ha hb hab hy hμ)).trans (huniq 2 h2).symm
  have h : ((Fintype.card (Fin (m + 1)) : ℕ) : ℤ) ≤ ∑ i, μ i := by
    simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => h1 i (μ i) (hμ i)
  rw [Fintype.card_fin, e] at h
  omega

include ha hb hab in
/-- The two members of a chain of index two, each of index at least one, have index one. -/
theorem isMaslovIndex_one_of_two {y : Fin 3 → SymmetricProductSpace S d}
    (hy : ∀ j, y j ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    {ψ : ∀ i : Fin 2, WhitneyClass (torus (range ∘ a)) (torus (range ∘ b))
      (y i.castSucc) (y i.succ)}
    (h2 : IsMaslovIndex (range ∘ a) (range ∘ b) (juxtaposeChain y ψ) 2)
    (h1 : ∀ i μ, IsMaslovIndex (range ∘ a) (range ∘ b) (ψ i) μ → 1 ≤ μ) (i : Fin 2) :
    IsMaslovIndex (range ∘ a) (range ∘ b) (ψ i) 1 := by
  choose μ hμ _ using fun i => DiagramClasses.existsUnique_hasClassMaslovIndex ha hb hab (ψ i)
  obtain ⟨r, -, huniq⟩ :=
    DiagramClasses.existsUnique_hasClassMaslovIndex ha hb hab (juxtaposeChain y ψ)
  have e : (∑ i, μ i) = 2 :=
    (huniq _ (isMaslovIndex_juxtaposeChain ha hb hab hy hμ)).trans (huniq 2 h2).symm
  rw [Fin.sum_univ_two] at e
  have h0 := h1 0 _ (hμ 0)
  have h1' := h1 1 _ (hμ 1)
  have hone : μ i = 1 := by fin_cases i <;> simp <;> omega
  exact hone ▸ hμ i

end Index

section Multiplicity

variable {a b : Fin d → Set S}

/-- The multiplicity of a chain is the sum of the multiplicities of its members. -/
theorem isClassMultiplicity_juxtaposeChain {p : S} (hp : p ∈ offCurves a b) {m : ℕ}
    {y : Fin (m + 2) → SymmetricProductSpace S d} (hy : ∀ j, y j ∈ torus a ∩ torus b)
    {ψ : ∀ i : Fin (m + 1), WhitneyClass (torus a) (torus b) (y i.castSucc) (y i.succ)}
    {n : Fin (m + 1) → ℤ} (hn : ∀ i, IsClassMultiplicity a b p (ψ i) (n i)) :
    IsClassMultiplicity a b p (juxtaposeChain y ψ) (∑ i, n i) := by
  induction m with
  | zero => simpa [juxtaposeChain] using hn 0
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    exact isClassMultiplicity_juxtapose hp (hy _) (hy (Fin.last (m + 1)).castSucc) (hy _)
      (ih (y := fun j => y j.castSucc) (fun j => hy j.castSucc) fun i => hn i.castSucc)
      (hn (Fin.last (m + 1)))

/-- When a chain is free of the basepoints and its members have non-negative multiplicities
there, every member is free of them. -/
theorem isWFree_of_juxtaposeChain {k : ℕ} {w : Fin k → S} (hw : ∀ i, w i ∈ offCurves a b)
    {m : ℕ} {y : Fin (m + 2) → SymmetricProductSpace S d} (hy : ∀ j, y j ∈ torus a ∩ torus b)
    {ψ : ∀ i : Fin (m + 1), WhitneyClass (torus a) (torus b) (y i.castSucc) (y i.succ)}
    (hfree : IsWFree a b w (juxtaposeChain y ψ))
    (hpos : ∀ i l n, IsClassMultiplicity a b (w l) (ψ i) n → 0 ≤ n) (i : Fin (m + 1)) :
    IsWFree a b w (ψ i) := by
  refine (isWFree_iff hw).2 fun l => ?_
  obtain ⟨hpa, hpb⟩ := notMem_of_mem_offCurves (hw l)
  choose n hn using fun j => CLS.exists_hasClassMultiplicity hpa hpb (ψ j)
  have e : (∑ j, n j) = 0 := (hfree l _).1 (isClassMultiplicity_juxtaposeChain (hw l) hy hn)
  have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hpos j l (n j) (hn j)).1 e i
    (Finset.mem_univ i)
  exact this ▸ hn i

/-- When the members of a chain have non-negative multiplicities at some points, each has at most
the multiplicities of the chain there. -/
theorem multiplicity_le_of_juxtaposeChain {k : ℕ} {w : Fin k → S}
    (hw : ∀ i, w i ∈ offCurves a b)
    {m : ℕ} {y : Fin (m + 2) → SymmetricProductSpace S d} (hy : ∀ j, y j ∈ torus a ∩ torus b)
    {ψ : ∀ i : Fin (m + 1), WhitneyClass (torus a) (torus b) (y i.castSucc) (y i.succ)}
    {n₀ : Fin k → ℤ}
    (hle : ∀ l n, IsClassMultiplicity a b (w l) (juxtaposeChain y ψ) n → n ≤ n₀ l)
    (hpos : ∀ i l n, IsClassMultiplicity a b (w l) (ψ i) n → 0 ≤ n) (i : Fin (m + 1)) (l : Fin k)
    (r : ℤ) (hr : IsClassMultiplicity a b (w l) (ψ i) r) : r ≤ n₀ l := by
  obtain ⟨hpa, hpb⟩ := notMem_of_mem_offCurves (hw l)
  choose n hn using fun j => CLS.exists_hasClassMultiplicity hpa hpb (ψ j)
  obtain rfl := DiagramClasses.hasClassMultiplicity_unique hpa hpb hr (hn i)
  exact (Finset.single_le_sum (fun j _ => hpos j l (n j) (hn j)) (Finset.mem_univ i)).trans
    (hle l _ (isClassMultiplicity_juxtaposeChain (hw l) hy hn))

/-- A class whose multiplicities at some points are non-negative and non-positive avoids them. -/
theorem isWFree_of_le_zero {k : ℕ} {w : Fin k → S} (hw : ∀ i, w i ∈ offCurves a b)
    {x y : SymmetricProductSpace S d} {ψ : WhitneyClass (torus a) (torus b) x y}
    (hle : ∀ l n, IsClassMultiplicity a b (w l) ψ n → n ≤ 0)
    (hpos : ∀ l n, IsClassMultiplicity a b (w l) ψ n → 0 ≤ n) : IsWFree a b w ψ := by
  refine (isWFree_iff hw).2 fun l => ?_
  obtain ⟨hpa, hpb⟩ := notMem_of_mem_offCurves (hw l)
  obtain ⟨n, hn⟩ := CLS.exists_hasClassMultiplicity hpa hpb ψ
  obtain rfl := le_antisymm (hle l n hn) (hpos l n hn)
  exact hn

end Multiplicity

end FloerAnalysis.GLUA
