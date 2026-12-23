/-
Every triple of a two-handle cobordism has a top generator.
-/
import Canon.HeegaardFloer.AbsoluteGrading
import Canon.Lemmas.AdditionalLemmas.AbsoluteGrading.CornerBalance
import Canon.Lemmas.FloerTheory.AbsoluteGrading.TwoHandles.Proofs.TopBands
import Canon.Lemmas.FloerAnalysis.LINK.FreeClasses

/-!
# Top generators of the triples of two-handles

In a triple subordinate to a framed link each meridian meets its partner once, and each other
circle meets its translate in two points.  The isotopy to the translate sweeps an integer function
with unit jumps across both circles, and a level of this function is the domain of a class of discs
from the one point to the other.  So all generators of the two families are joined by classes, their
degrees differ by integers, and the highest one is a top generator.

## Main results

* `AdditionalLemmas.AbsoluteGrading.exists_isTopIntersectionPoint`: the top generator.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FloerTheory.AbsoluteGrading
open FloerAnalysis.Isotopy (isDiagramFamily_lower isDiagramFamily_upper)

noncomputable section

namespace AdditionalLemmas.AbsoluteGrading

variable {B : PointedDiagram}

/-- In subordinate position a circle that is no meridian and its partner have a function with unit
jumps across both that is locally constant elsewhere. -/
theorem exists_swept_function (hk : B.k = 1) (m : Fin B.k) {n : ℕ}
    (hs : HasSubordinatePosition B.lower B.upper (B.w m) n) :
    ∃ σ : Equiv.Perm (Fin B.d),
      (∀ i j, j ≠ σ i → Disjoint (range (B.lower i)) (range (B.upper j))) ∧
      (∀ i, (range (B.lower i) ∩ range (B.upper (σ i))).Nonempty) ∧
      ∀ i, (range (B.lower i) ∩ range (B.upper (σ i))).ncard = 1 ∨
        (range (B.lower i) ∩ range (B.upper (σ i))).ncard = 2 ∧
          ∃ (P : B.Surface → ℤ) (ε k : ℤ), ε.natAbs = 1 ∧ k.natAbs = 1 ∧
            (∀ x ∉ range (B.lower i) ∪ range (B.upper (σ i)), ∀ᶠ y in 𝓝 x, P y = P x) ∧
            (∀ θ, B.lower i (Circle.exp θ) ∉ range (B.upper (σ i)) → HasJump P (B.lower i) θ ε) ∧
            HasCircleJump P (range (B.lower i)) (B.upper (σ i)) k := by
  have : CompactSpace B.Surface := B.isOfType.compactSpace
  have : ConnectedSpace B.Surface := B.isOfType.connectedSpace
  have hb := isAttachingFamily_of_isDiagramFamily hk (isDiagramFamily_lower B) m
  have hc := isAttachingFamily_of_isDiagramFamily hk (isDiagramFamily_upper B) m
  obtain ⟨σ, M, -, hne, hone, htwo⟩ := exists_ambientIsotopy_translate hb hc hs
  refine ⟨σ, hne, fun i => ?_, fun i => ?_⟩
  · by_cases hi : i ∈ M
    · exact nonempty_of_ncard_ne_zero (by rw [hone i hi]; norm_num)
    · exact nonempty_of_ncard_ne_zero (by rw [(htwo i hi).1]; norm_num)
  by_cases hi : i ∈ M
  · exact Or.inl (hone i hi)
  obtain ⟨hcard, K, hK, hzK, -, -, A, hA⟩ := htwo i hi
  refine Or.inr ⟨hcard, ?_⟩
  obtain ⟨U, P, ε, -, -, hε, -, -, hP, hjb, hjc⟩ := exists_translate_function
    (B.lower_isSmoothEmbedding i) hK isClosed_singleton (singleton_nonempty (B.w m))
    (disjoint_singleton_right.2 hzK)
    (disjoint_singleton_right.2 fun h => hb.2.2.2 (mem_iUnion.2 ⟨i, h⟩)) A
    (by rw [hA]; exact finite_of_ncard_pos (by omega))
  rw [hA] at hP hjb
  obtain ⟨k, hk1, hjc'⟩ := exists_unit_hasCircleJump
    (isSmoothEmbedding_comp_surfaceDiffeomorph (A.map 1) (B.lower_isSmoothEmbedding i))
    (B.upper_isSmoothEmbedding (σ i)) (by rw [range_comp, hA])
    (show (-ε).natAbs = 1 by rwa [Int.natAbs_neg])
    (hasCircleJump_of_forall_hasJump (others := range (B.lower i)) hjc)
  exact ⟨P, ε, k, hε, hk1, hP, hjb, hjc'⟩

/-- A class of discs gives a difference of degrees. -/
theorem exists_hasDegreeDifference_of_class (x y : B.Generator)
    (φ : WhitneyClass (torus (range ∘ B.lower)) (torus (range ∘ B.upper)) x.1 y.1) :
    ∃ m, B.HasDegreeDifference x y m := by
  obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex B.isCurveFamily_lower
    B.isCurveFamily_upper B.crosses φ
  choose n hn using fun k => CLS.exists_hasClassMultiplicity (p := B.w k)
    (fun i h => B.w_notMem k (Or.inl (mem_iUnion.2 ⟨i, h⟩)))
    (fun i h => B.w_notMem k (Or.inr (mem_iUnion.2 ⟨i, h⟩))) φ
  exact ⟨_, φ, μ, n, hμ, hn, rfl⟩

/-- **One point changed.**  Two generators that differ in the two crossings of a circle with its
partner are joined by a class: a level of the swept function is its domain. -/
theorem exists_hasDegreeDifference_update {σ : Equiv.Perm (Fin B.d)} {i : Fin B.d}
    (hne : ∀ i j, j ≠ σ i → Disjoint (range (B.lower i)) (range (B.upper j)))
    (hcard : (range (B.lower i) ∩ range (B.upper (σ i))).ncard = 2) {P : B.Surface → ℤ} {ε k : ℤ}
    (hε : ε.natAbs = 1) (hk : k.natAbs = 1)
    (hP : ∀ x ∉ range (B.lower i) ∪ range (B.upper (σ i)), ∀ᶠ y in 𝓝 x, P y = P x)
    (hjb : ∀ θ, B.lower i (Circle.exp θ) ∉ range (B.upper (σ i)) → HasJump P (B.lower i) θ ε)
    (hjc : HasCircleJump P (range (B.lower i)) (B.upper (σ i)) k) {x y : B.Generator}
    {p : Fin B.d → B.Surface} {q : B.Surface}
    (hp : ∀ l, p l ∈ range (B.lower l) ∩ range (B.upper (σ l)))
    (hq : q ∈ range (B.lower i) ∩ range (B.upper (σ i))) (hpq : p i ≠ q)
    (hx : SymmetricProductSpace.mk p = x.1)
    (hy : SymmetricProductSpace.mk (update p i q) = y.1) : ∃ m, B.HasDegreeDifference x y m := by
  classical
  have ha := B.isCurveFamily_lower
  have hb := B.isCurveFamily_upper
  have hset : range (B.lower i) ∩ range (B.upper (σ i)) = {p i, q} :=
    (eq_of_subset_of_ncard_le (insert_subset (hp i) (singleton_subset_iff.2 hq))
      (by rw [hcard, ncard_pair hpq]) (finite_of_ncard_pos (by omega))).symm
  have hcross : ∀ {l j r}, r ∈ range (B.lower l) → r ∈ range (B.upper j) → j = σ l :=
    fun {l j r} h h' => by_contra fun hj => disjoint_left.1 (hne l j hj) h h'
  -- the crossings on the two circles
  have hpart : ∀ {l j r}, r ∈ range (B.lower l) → r ∈ range (B.upper j) →
      r ∈ range (B.lower i) ∪ range (B.upper (σ i)) → r = p i ∨ r = q := by
    intro l j r hl hj h
    have hli : l = i := by
      rcases h with h | h
      · exact by_contra fun hli => disjoint_left.1 (B.lower_disjoint hli) hl h
      · exact (σ.injective (hcross hl h)).symm
    subst hli
    have : r ∈ ({p l, q} : Set B.Surface) := hset ▸ ⟨hl, hcross hl hj ▸ hj⟩
    exact this
  -- the level of the swept function
  have hsub : range (B.lower i) ∪ range (B.upper (σ i)) ⊆
      (⋃ l, range (B.lower l)) ∪ ⋃ l, range (B.upper l) :=
    union_subset_union (subset_iUnion (fun l => range (B.lower l)) i)
      (subset_iUnion (fun l => range (B.upper l)) (σ i))
  have hreg : ∀ z ∉ (⋃ l, range (B.lower l)) ∪ ⋃ l, range (B.upper l), ∀ w ∈ connectedComponentIn
      ((⋃ l, range (B.lower l)) ∪ ⋃ l, range (B.upper l))ᶜ z, P w = P z := fun z hz w hw =>
    _root_.FloerTheory.AbsoluteGrading.eq_of_isPreconnected isPreconnected_connectedComponentIn
      (fun r hr => hP r (notMem_subset hsub (connectedComponentIn_subset _ _ hr))) hw
      (mem_connectedComponentIn hz)
  obtain ⟨m, κ, hK⟩ := exists_isCornerSum_level ha hb B.crosses hreg (hp i).1 (hp i).2 hε hk
    (fun θ h => hjb θ (h (σ i))) fun s hs => hjc s fun h => hs (mem_iUnion.2 ⟨i, h⟩)
  set f : B.Surface → ℤ := fun y => if m ≤ P y then κ else 0
  have hf : ∀ r ∉ range (B.lower i) ∪ range (B.upper (σ i)), ∀ᶠ y in 𝓝 r, f y = f r :=
    fun r hr => (hP r hr).mono fun y hy => by simp only [f, hy]
  -- its corner at the other crossing
  obtain ⟨u, hu⟩ := (hp i).1
  obtain ⟨α, rfl⟩ := Circle.exp_surjective u
  obtain ⟨v, hv⟩ := hq.1
  obtain ⟨β, rfl⟩ := Circle.exp_surjective v
  obtain ⟨L, hL⟩ : ∃ L, IsCornerSum (⋃ l, range (B.lower l)) (⋃ l, range (B.upper l)) f q L := by
    obtain ⟨w, hw⟩ := hq.2
    obtain ⟨φ, rfl⟩ := Circle.exp_surjective w
    obtain ⟨-, -, Ψ, -, -, -, -, hΨ, -, -, -, hax⟩ := exists_straightening_crossing (n := 1)
      one_ne_zero ha hb B.crosses ha.contMDiff hb.contMDiff (hv.trans hw.symm) (U := univ) univ_mem
    exact ⟨_, Ψ, hv ▸ hΨ, hax, rfl⟩
  obtain rfl : L = -1 := by
    have h := IsCornerSum.add_eq_zero ha hb B.crosses (f := f)
      (fun z hz w hw => by simp only [f, hreg z hz w hw]) (i := i) (α := α) (β := β)
      (fun h => hpq (by rw [← hu, ← hv, h])) (fun θ => ⟨fun h => ?_, fun h => ?_⟩) (hu ▸ hK)
      (hv ▸ hL)
    · omega
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact (hpart ⟨_, rfl⟩ hj (Or.inl ⟨_, rfl⟩)).imp
        (fun h => (B.lower_isSmoothEmbedding i).isEmbedding.injective (hu.trans h.symm))
        fun h => (B.lower_isSmoothEmbedding i).isEmbedding.injective (hv.trans h.symm)
    · rcases h with h | h
      · exact mem_iUnion.2 ⟨σ i, by rw [← h, hu]; exact (hp i).2⟩
      · exact mem_iUnion.2 ⟨σ i, by rw [← h, hv]; exact hq.2⟩
  -- the class
  have hpi : ∀ {l l'}, p l = p l' → l = l' := fun {l l'} h => by_contra fun hl =>
    disjoint_left.1 (B.lower_disjoint hl) (hp l).1 (h ▸ (hp l').1)
  have hqi : ∀ {l}, l ≠ i → p l ≠ q := fun {l} hl h =>
    disjoint_left.1 (B.lower_disjoint hl) (hp l).1 (h ▸ hq.1)
  obtain ⟨φ, -⟩ := Link.exists_class_of_hasCorners x y (g := f)
    (fun r hr => hf r (notMem_subset hsub hr)) fun r hr => by
    obtain ⟨⟨l, hl⟩, j, hj⟩ := hr.imp mem_iUnion.1 mem_iUnion.1
    rw [← hx, ← hy, DomainBoundary.count_points_mk, DomainBoundary.count_points_mk]
    change IsCornerSum (⋃ l, range (B.lower l)) (⋃ l, range (B.upper l)) f r _
    rcases eq_or_ne r (p i) with rfl | hri
    · rw [show (Finset.univ.filter fun l => p l = p i) = {i} by
          ext l; simpa using ⟨hpi, fun h => h ▸ rfl⟩,
        show (Finset.univ.filter fun l => update p i q l = p i) = ∅ by
          ext l
          rcases eq_or_ne l i with rfl | hli
          · simpa using hpq.symm
          · simpa [hli] using fun h => hli (hpi h)]
      simpa using hK
    rcases eq_or_ne r q with rfl | hrq
    · rw [show (Finset.univ.filter fun l => p l = r) = ∅ by
          ext l
          rcases eq_or_ne l i with rfl | hli
          · simpa using hpq
          · simpa using hqi hli,
        show (Finset.univ.filter fun l => update p i r l = r) = {i} by
          ext l
          rcases eq_or_ne l i with rfl | hli
          · simp
          · simpa [hli] using hqi hli]
      simpa using hL
    · rw [show (Finset.univ.filter fun l => update p i q l = r) =
          Finset.univ.filter fun l => p l = r by
        ext l
        rcases eq_or_ne l i with rfl | hli
        · simp [hri.symm, hrq.symm]
        · simp [hli], sub_self]
      exact isCornerSum_zero ha hb B.crosses hl hj (hf r fun h =>
        (hpart hl hj h).elim hri hrq)
  exact exists_hasDegreeDifference_of_class x y φ

/-- **All generators of a subordinate pair are joined** by classes of discs. -/
theorem exists_hasDegreeDifference (hk : B.k = 1) (m : Fin B.k) {n : ℕ}
    (hs : HasSubordinatePosition B.lower B.upper (B.w m) n) :
    Nonempty B.Generator ∧ ∀ x y : B.Generator, ∃ m, B.HasDegreeDifference x y m := by
  classical
  obtain ⟨σ, hne, hmeet, hmove⟩ := exists_swept_function hk m hs
  -- the generators are the choices of crossings
  have hmem : ∀ {p : Fin B.d → B.Surface},
      (∀ l, p l ∈ range (B.lower l) ∩ range (B.upper (σ l))) →
      SymmetricProductSpace.mk p ∈ torus (range ∘ B.lower) ∩ torus (range ∘ B.upper) :=
    fun {p} hp => ⟨⟨p, fun l => (hp l).1, rfl⟩, ⟨p ∘ σ.symm, fun l => by
      simpa using (hp (σ.symm l)).2, (SymmetricProductSpace.mk_eq_mk_iff _ _).2
        ⟨σ, funext fun l => by simp⟩⟩⟩
  have hchoice : ∀ x : B.Generator, ∃ p : Fin B.d → B.Surface,
      (∀ l, p l ∈ range (B.lower l) ∩ range (B.upper (σ l))) ∧
        SymmetricProductSpace.mk p = x.1 := fun x => by
    obtain ⟨p, hp, hpx⟩ := x.2.1
    obtain ⟨q, hq, hqx⟩ := x.2.2
    obtain ⟨τ, hτ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 (hqx.trans hpx.symm)
    refine ⟨p, fun l => ⟨hp l, ?_⟩, hpx⟩
    have h : p l ∈ range (B.upper (τ l)) := (congrFun hτ l) ▸ hq (τ l)
    exact (by_contra fun hl => disjoint_left.1 (hne l _ hl) (hp l) h : τ l = σ l) ▸ h
  choose p₀ hp₀ using hmeet
  refine ⟨⟨⟨_, hmem hp₀⟩⟩, fun x y => ?_⟩
  obtain ⟨p, hp, hpx⟩ := hchoice x
  obtain ⟨q, hq, hqy⟩ := hchoice y
  -- one point after another
  let c : Finset (Fin B.d) → Fin B.d → B.Surface := fun s l => if l ∈ s then q l else p l
  have hc : ∀ s l, c s l ∈ range (B.lower l) ∩ range (B.upper (σ l)) := fun s l => by
    simp only [c]
    split_ifs
    exacts [hq l, hp l]
  have hchain : ∀ s, ∃ m, B.HasDegreeDifference x ⟨_, hmem (hc s)⟩ m := fun s => by
    induction s using Finset.induction with
    | empty =>
      refine ⟨0, ?_⟩
      rw [show (⟨_, hmem (hc ∅)⟩ : B.Generator) = x from Subtype.ext (by simpa [c] using hpx)]
      exact PointedDiagram.hasDegreeDifference_self x
    | insert i s hi ih =>
      obtain ⟨m, hm⟩ := ih
      have hins : c (insert i s) = update (c s) i (q i) := funext fun l => by
        rcases eq_or_ne l i with rfl | hl
        · simp [c]
        · simp [c, hl]
      have hci : c s i = p i := by simp [c, hi]
      by_cases hpq : c s i = q i
      · refine ⟨m, ?_⟩
        rwa [show (⟨_, hmem (hc (insert i s))⟩ : B.Generator) = ⟨_, hmem (hc s)⟩ from
          Subtype.ext (by simp only [hins, ← hpq, update_eq_self])]
      rcases hmove i with h1 | ⟨h2, P, ε, k, hε, hk', hP, hjb, hjc⟩
      · obtain ⟨r, hr⟩ := ncard_eq_one.1 h1
        have e₁ : c s i ∈ ({r} : Set B.Surface) := hr ▸ hc s i
        have e₂ : q i ∈ ({r} : Set B.Surface) := hr ▸ hq i
        exact absurd (e₁.trans e₂.symm) hpq
      · obtain ⟨m', hm'⟩ := exists_hasDegreeDifference_update hne h2 hε hk' hP hjb hjc
          (x := ⟨_, hmem (hc s)⟩) (y := ⟨_, hmem (hc (insert i s))⟩) (hc s) (hq i) hpq rfl
          (congrArg SymmetricProductSpace.mk hins.symm)
        exact ⟨_, hm.trans hm'⟩
  obtain ⟨m, hm⟩ := hchain Finset.univ
  exact ⟨m, by
    rwa [show (⟨_, hmem (hc Finset.univ)⟩ : B.Generator) = y from
      Subtype.ext (by simpa [c] using hqy)] at hm⟩

/-- **Every triple of a two-handle cobordism has a top generator.** -/
theorem exists_isTopIntersectionPoint {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d n : ℕ} {a b c : Fin d → Circle → S} {z : S} (hd : 0 < d)
    (h : IsTwoHandleTriple a b c z n) :
    ∃ θ, IsTopIntersectionPoint (range ∘ b) (range ∘ c) z θ := by
  obtain ⟨⟨hS, -, hb, hc, -, -, hbc, -⟩, hs⟩ := h
  let B : PointedDiagram :=
    { genus := d
      k := 1
      d := d
      d_add_one := rfl
      d_pos := hd
      Surface := S
      isOfType := hS
      lower := b
      upper := c
      w := fun _ => z
      lower_isSmoothEmbedding := hb.1
      upper_isSmoothEmbedding := hc.1
      lower_disjoint := hb.2.1
      upper_disjoint := hc.2.1
      transverse := hbc.crosses
      w_injective := injective_of_subsingleton _
      w_notMem := fun _ h => h.elim hb.2.2.2 hc.2.2.2
      lower_component := fun _ hq => ⟨0, hb.2.2.1.subset_connectedComponentIn hq subset_rfl
        hb.2.2.2, fun _ _ => Subsingleton.elim _ _⟩
      upper_component := fun _ hq => ⟨0, hc.2.2.1.subset_connectedComponentIn hq subset_rfl
        hc.2.2.2, fun _ _ => Subsingleton.elim _ _⟩ }
  obtain ⟨⟨x⟩, hjoin⟩ := exists_hasDegreeDifference (B := B) rfl 0 hs
  choose m hm using hjoin x
  -- the generator of the least difference
  have := B.finite_generator
  have : Nonempty B.Generator := ⟨x⟩
  obtain ⟨θ, hθ⟩ := Finite.exists_min m
  refine ⟨θ.1, θ.2, fun y hy => ?_⟩
  obtain ⟨φ, μ, k, hμ, hk, he⟩ := (hm θ).symm.trans (hm ⟨y, hy⟩)
  refine ⟨φ, μ, k default, hμ, hk default, ?_⟩
  have h := hθ ⟨y, hy⟩
  simp only [maslovDifference, Finset.univ_unique, Finset.sum_singleton] at he
  rw [degreeDrop]
  omega

end AdditionalLemmas.AbsoluteGrading
