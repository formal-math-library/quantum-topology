/-
Discs of index one on the diagram of a grid diagram are counted by rectangles.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Domain
import Canon.Lemmas.FloerAnalysis.Grid.ClassDomain
import Canon.Lemmas.FloerAnalysis.Grid.DomainIndexOne
import Canon.Lemmas.FloerAnalysis.Grid.RectangleClass
import Canon.Lemmas.FloerAnalysis.Grid.RectanglePolygon
import Canon.Lemmas.FloerAnalysis.Grid.TorusDiagram
import Canon.Lemmas.FloerAnalysis.HAT.Differential
import Canon.Lemmas.Grid.CountOp
import Canon.Lemmas.HeegaardFloer.BigonModuli
import Mathlib.Data.Set.Card.Arithmetic

/-!
# The count of discs of index one on a grid

On the torus of a grid diagram a class of discs of index one that carries a disc and has
non-negative chain has as domain the chain of an empty rectangle.  So, given the index formula
and the parity of the discs over each rectangle, the discs are counted by rectangles
(Manolescu, Ozsváth and Sarkar, proof of Theorem 1.1).

## Main results

* `FloerAnalysis.Grid.index_eq_pointSum`: the index formula on a grid.
* `FloerAnalysis.Grid.diskCount_eq_card`: discs of index one are counted by rectangles.
-/

noncomputable section

namespace FloerAnalysis.Grid

open Set HeegaardFloer
open _root_.Grid (EmptyRectB State)
open scoped Manifold ContDiff

variable {n : ℕ}

/-- The classes of discs between two grid states. -/
abbrev GridClass (n : ℕ) (x y : State n) : Type :=
  WhitneyClass (torus (range ∘ horizontal n)) (torus (range ∘ vertical n))
    (SymmetricProductSpace.mk (stateTuple n x)) (SymmetricProductSpace.mk (stateTuple n y))

/-- The index formula of Lipshitz on the diagram of a grid diagram: the index is a quarter of
the sum of the point sums. -/
theorem index_eq_pointSum (hn : 2 ≤ n)
    (hindex : ∀ (x y : State n) (φ : GridClass n x y) (μ : ℤ) (f : AngleTorus → ℤ),
      IsMaslovIndex (range ∘ horizontal n) (range ∘ vertical n) φ μ →
      IsDomain (range ∘ horizontal n) (range ∘ vertical n) φ f →
        (μ : ℚ) = eulerMeasure (range ∘ horizontal n) (range ∘ vertical n) f +
          pointMeasure (range ∘ horizontal n) (range ∘ vertical n) f
            (SymmetricProductSpace.mk (stateTuple n x)) +
          pointMeasure (range ∘ horizontal n) (range ∘ vertical n) f
            (SymmetricProductSpace.mk (stateTuple n y)))
    {x y : State n} {φ : GridClass n x y} {μ : ℤ} {f : AngleTorus → ℤ}
    (hμ : IsMaslovIndex (range ∘ horizontal n) (range ∘ vertical n) φ μ)
    (hf : IsDomain (range ∘ horizontal n) (range ∘ vertical n) φ f) :
    4 * μ = pointSum (cellValue n f) x + pointSum (cellValue n f) y := by
  have h := hindex x y φ μ f hμ hf
  have he : eulerMeasure (range ∘ horizontal n) (range ∘ vertical n) f = 0 :=
    eulerMeasure_eq_zero hn f
  have hm : ∀ z : State n, pointMeasure (range ∘ horizontal n) (range ∘ vertical n) f
      (SymmetricProductSpace.mk (stateTuple n z)) = (pointSum (cellValue n f) z : ℚ) / 4 :=
    fun z => pointMeasure_mk hn (eq_cellValue_of_isDomain hf) z
  rw [he, hm, hm, zero_add] at h
  have h4 : ((4 * μ : ℤ) : ℚ) =
      ((pointSum (cellValue n f) x + pointSum (cellValue n f) y : ℤ) : ℚ) := by
    push_cast
    linarith
  exact_mod_cast h4

/-- A class avoids the `O`s exactly when its chain vanishes at their cells. -/
theorem isWFree_whitePoint_iff (G : _root_.Grid.Diagram n) {x y : State n} {φ : GridClass n x y}
    {f : AngleTorus → ℤ} (hf : IsDomain (range ∘ horizontal n) (range ∘ vertical n) φ f) :
    IsWFree (range ∘ horizontal n) (range ∘ vertical n) (whitePoint G) φ ↔
      ∀ i, cellValue n f (i, G.O i) = 0 :=
  hf.isWFree_iff fun i => squareCentre_notMem i (G.O i)

/-- The unparametrised moduli spaces of different classes are disjoint. -/
theorem disjoint_unparametrizedModuli {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] [IsManifold I ∞ X]
    {J : ℝ → ∀ p : X, TangentSpace I p →L[ℝ] TangentSpace I p} {Tα Tβ : Set X} {x y : X}
    {φ ψ : WhitneyClass Tα Tβ x y} (h : φ ≠ ψ) :
    Disjoint (unparametrizedModuli I J Tα Tβ x y φ) (unparametrizedModuli I J Tα Tβ x y ψ) := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨u, ⟨-, hu, rfl, -⟩, rfl⟩ ⟨v, ⟨-, hv, rfl, -⟩, he⟩
  have huv : IsTranslate u v :=
    (Set.ext_iff.1 he v).2 (IsTranslate.refl v)
  exact h (huv.whitneyClass_eq hu hv)

/-- Two functions that are the domains of classes agree off the circles when their chains are
equal. -/
theorem isDomain_of_cellValue_eq {x y x' y' : State n} {φ : GridClass n x y}
    {ψ : GridClass n x' y'} {f g : AngleTorus → ℤ}
    (hf : IsDomain (range ∘ horizontal n) (range ∘ vertical n) φ f)
    (hg : IsDomain (range ∘ horizontal n) (range ∘ vertical n) ψ g)
    (h : cellValue n f = cellValue n g) (hn : n ≠ 0) :
    IsDomain (range ∘ horizontal n) (range ∘ vertical n) ψ f := by
  intro q hq m
  obtain ⟨i, j, hij⟩ := exists_mem_openSquare hn hq
  rw [hg q hq m, eq_cellValue_of_isDomain hg i j q hij, eq_cellValue_of_isDomain hf i j q hij, h]

/-- **Discs of index one on a grid are counted by rectangles.**  Let the index formula hold, let
a condition on classes of index one be a condition on their chains, let the chains of the classes
with discs among these be non-negative, and let the classes of every rectangle with the condition
carry an odd number of discs together.  Then the count of the discs between two states is the
number of these rectangles. -/
theorem diskCount_eq_card (hn : 2 ≤ n)
    {J : ℝ → ∀ p : SymmetricProductSpace AngleTorus n,
      TangentSpace 𝓘(ℝ, Fin n → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin n → ℂ) p}
    (hindex : ∀ (x y : State n) (φ : GridClass n x y),
      (∃! μ : ℤ, IsMaslovIndex (range ∘ horizontal n) (range ∘ vertical n) φ μ) ∧
        ∀ (μ : ℤ) (f : AngleTorus → ℤ),
          IsMaslovIndex (range ∘ horizontal n) (range ∘ vertical n) φ μ →
          IsDomain (range ∘ horizontal n) (range ∘ vertical n) φ f →
            (μ : ℚ) = eulerMeasure (range ∘ horizontal n) (range ∘ vertical n) f +
              pointMeasure (range ∘ horizontal n) (range ∘ vertical n) f
                (SymmetricProductSpace.mk (stateTuple n x)) +
              pointMeasure (range ∘ horizontal n) (range ∘ vertical n) f
                (SymmetricProductSpace.mk (stateTuple n y)))
    {x y : State n} {C : (Fin n × Fin n → ℤ) → Prop} [DecidablePred C]
    {P : GridClass n x y → Prop}
    (hP : ∀ (φ : GridClass n x y) (f : AngleTorus → ℤ),
      IsMaslovIndex (range ∘ horizontal n) (range ∘ vertical n) φ 1 →
      IsDomain (range ∘ horizontal n) (range ∘ vertical n) φ f → (P φ ↔ C (cellValue n f)))
    (hnn : ∀ φ : GridClass n x y,
      IsMaslovIndex (range ∘ horizontal n) (range ∘ vertical n) φ 1 → P φ →
      (moduliSpace 𝓘(ℝ, Fin n → ℂ) J (torus (range ∘ horizontal n))
        (torus (range ∘ vertical n)) _ _ φ).Nonempty →
      ∀ f, IsDomain (range ∘ horizontal n) (range ∘ vertical n) φ f → ∀ p, 0 ≤ cellValue n f p)
    (hodd : ∀ r : EmptyRectB n, r.src = x → r.tgt = y → C r.rect.chain →
      ∀ (φ : GridClass n x y) (f : AngleTorus → ℤ),
      IsDomain (range ∘ horizontal n) (range ∘ vertical n) φ f →
      cellValue n f = r.rect.chain →
      IsMaslovIndex (range ∘ horizontal n) (range ∘ vertical n) φ 1 →
      Odd (⋃ (ψ : GridClass n x y)
          (_ : IsDomain (range ∘ horizontal n) (range ∘ vertical n) ψ f),
        unparametrizedModuli 𝓘(ℝ, Fin n → ℂ) J (torus (range ∘ horizontal n))
          (torus (range ∘ vertical n)) _ _ ψ).ncard) :
    diskCount SymmetricProductSpace.mk (range ∘ horizontal n) (range ∘ vertical n) J
        (SymmetricProductSpace.mk (stateTuple n x)) (SymmetricProductSpace.mk (stateTuple n y)) P =
      ((Finset.univ.filter fun r : EmptyRectB n =>
        r.src = x ∧ r.tgt = y ∧ C r.rect.chain).card : ZMod 2) := by
  classical
  set a := range ∘ horizontal n
  set b := range ∘ vertical n
  let M : GridClass n x y → Set (Set C(Metric.closedBall (0 : ℂ) 1,
      SymmetricProductSpace AngleTorus n)) := fun φ =>
    unparametrizedModuli 𝓘(ℝ, Fin n → ℂ) J (torus a) (torus b) _ _ φ
  let Q : GridClass n x y → Prop := fun φ => IsMaslovIndex a b φ 1 ∧ P φ
  have hform : ∀ {φ : GridClass n x y} {μ : ℤ} {f}, IsMaslovIndex a b φ μ → IsDomain a b φ f →
      4 * μ = pointSum (cellValue n f) x + pointSum (cellValue n f) y :=
    fun h h' => index_eq_pointSum hn (fun x y φ => (hindex x y φ).2) h h'
  let R : Finset (EmptyRectB n) := Finset.univ.filter fun r =>
    r.src = x ∧ r.tgt = y ∧ C r.rect.chain
  let U : EmptyRectB n → Set (Set C(Metric.closedBall (0 : ℂ) 1,
      SymmetricProductSpace AngleTorus n)) := fun r =>
    ⋃ (ψ : GridClass n x y) (_ : ∀ g, IsDomain a b ψ g → cellValue n g = r.rect.chain), M ψ
  have hclass : ∀ r ∈ R, ∀ ψ : GridClass n x y,
      (∀ g, IsDomain a b ψ g → cellValue n g = r.rect.chain) → Q ψ := by
    intro r hr ψ hψ
    obtain ⟨hs, ht, hc⟩ := (Finset.mem_filter.1 hr).2
    obtain ⟨g, hg⟩ := exists_isDomain ψ
    obtain ⟨μ, hμ, -⟩ := (hindex x y ψ).1
    have h4 := hform hμ hg
    have hp : pointSum r.rect.chain x + pointSum r.rect.chain y = 4 :=
      hs ▸ ht ▸ pointSum_chain r
    rw [hψ g hg, hp] at h4
    obtain rfl : μ = 1 := by omega
    exact ⟨hμ, (hP ψ g hμ hg).2 (by rw [hψ g hg]; exact hc)⟩
  have hmem : ∀ φ, Q φ → (M φ).Nonempty →
      ∃ r ∈ R, ∀ g, IsDomain a b φ g → cellValue n g = r.rect.chain := by
    rintro φ ⟨h1, hp⟩ ⟨_, u, hu, rfl⟩
    obtain ⟨f, hf⟩ := exists_isDomain φ
    have h4 := hform h1 hf
    obtain ⟨r, ⟨hs, ht, hD⟩, -⟩ := existsUnique_emptyRectB_chain_eq (cornerDiff_cellValue_eq hf)
      (hnn φ h1 hp ⟨u, hu⟩ f hf) (by linarith)
    refine ⟨r, Finset.mem_filter.2 ⟨Finset.mem_univ _, hs, ht, ?_⟩, fun g hg => ?_⟩
    · rw [hD]
      exact (hP φ f h1 hf).1 hp
    · rw [hD]
      exact funext fun p => hg.eqOn hf (squareCentre_notMem p.1 p.2)
  have hoddU : ∀ r ∈ R, Odd (U r).ncard := by
    intro r hr
    obtain ⟨hs, ht, hC⟩ := (Finset.mem_filter.1 hr).2
    subst hs ht
    obtain ⟨φ, hφ⟩ := exists_class_cellValue_eq_chain r
    obtain ⟨f, hf⟩ := exists_isDomain φ
    have hU : U r = ⋃ (ψ : GridClass n r.src r.tgt) (_ : IsDomain a b ψ f), M ψ := by
      refine Set.iUnion_congr fun ψ => Set.iUnion_congr_Prop ?_ fun _ => rfl
      constructor
      · intro hψ
        obtain ⟨g, hg⟩ := exists_isDomain ψ
        exact isDomain_of_cellValue_eq hf hg ((hφ f hf).trans (hψ g hg).symm)
          (by omega)
      · intro hψ g hg
        rw [← hφ f hf]
        exact funext fun p => hg.eqOn hψ (squareCentre_notMem p.1 p.2)
    rw [hU]
    exact hodd r rfl rfl hC φ f hf (hφ f hf) (hclass r hr φ hφ).1
  have hUfin : ∀ r ∈ R, (U r).Finite := fun r hr =>
    Set.finite_of_ncard_ne_zero fun h => by
      have := hoddU r hr
      rw [h] at this
      exact Nat.not_odd_zero this
  have hUdisj : (R : Set (EmptyRectB n)).PairwiseDisjoint U := by
    intro r hr r' hr' hne
    refine Set.disjoint_left.2 fun O hO hO' => hne ?_
    obtain ⟨ψ, hψ, hOψ⟩ := Set.mem_iUnion₂.1 hO
    obtain ⟨ψ', hψ', hOψ'⟩ := Set.mem_iUnion₂.1 hO'
    obtain rfl : ψ = ψ' := by
      by_contra h
      exact Set.disjoint_left.1 (disjoint_unparametrizedModuli h) hOψ hOψ'
    obtain ⟨g, hg⟩ := exists_isDomain ψ
    exact eq_of_src_eq_of_chain_eq
      ((Finset.mem_filter.1 hr).2.1.trans (Finset.mem_filter.1 hr').2.1.symm)
      ((hψ g hg).symm.trans (hψ' g hg))
  have hrange : range (fun p : (Σ φ : {φ // Q φ}, M φ.1) => p.2.1) =
      ⋃ r ∈ R, U r := by
    ext O
    simp only [Set.mem_range, Set.mem_iUnion]
    constructor
    · rintro ⟨⟨⟨φ, hφ⟩, O', hO'⟩, rfl⟩
      obtain ⟨r, hr, hr'⟩ := hmem φ hφ ⟨O', hO'⟩
      exact ⟨r, hr, Set.mem_iUnion₂.2 ⟨φ, hr', hO'⟩⟩
    · rintro ⟨r, hr, hO⟩
      obtain ⟨ψ, hψ, hOψ⟩ := Set.mem_iUnion₂.1 hO
      exact ⟨⟨⟨ψ, hclass r hr ψ hψ⟩, O, hOψ⟩, rfl⟩
  have hinj : Function.Injective fun p : (Σ φ : {φ // Q φ}, M φ.1) => p.2.1 := by
    rintro ⟨⟨φ, hφ⟩, O, hO⟩ ⟨⟨ψ, hψ⟩, O', hO'⟩ (rfl : O = O')
    obtain rfl : φ = ψ := by
      by_contra h
      exact Set.disjoint_left.1 (disjoint_unparametrizedModuli h) hO hO'
    rfl
  have hfinU : (⋃ r ∈ R, U r).Finite := R.finite_toSet.biUnion hUfin
  have hfin : Finite (Σ φ : {φ // Q φ}, M φ.1) := by
    rw [← hrange] at hfinU
    have := hfinU.to_subtype
    exact Finite.of_injective _ (Set.rangeFactorization_injective.2 hinj)
  refine (HatDifferential.diskCount_eq_natCard hfin).trans ?_
  refine (congrArg Nat.cast (Nat.card_range_of_injective hinj).symm).trans ?_
  have hsum : (⋃ r ∈ R, U r).ncard = ∑ᶠ r ∈ (R : Set (EmptyRectB n)), (U r).ncard :=
    R.finite_toSet.ncard_biUnion hUfin hUdisj
  rw [Nat.card_coe_set_eq, hrange, hsum, finsum_mem_coe_finset, Nat.cast_sum,
    Finset.sum_congr rfl fun r hr => by
      obtain ⟨k, hk⟩ := hoddU r hr
      rw [hk, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
        show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_mul, zero_add],
    Finset.sum_const, nsmul_one]

end FloerAnalysis.Grid
