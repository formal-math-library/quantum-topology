/-
Invariance of the type D structure from that of the type A module.
-/
import Canon.Lemmas.BorderedFloer.CurveOccupancy
import Canon.Lemmas.BorderedFloer.EmbeddedCurve.Link
import Canon.Lemmas.BorderedFloer.GenericStructure
import Canon.Lemmas.BorderedFloer.Twist.TypeDOfA

/-!
# Invariance of the type D structure

At the puncture of a single chord the arc of its initial point is replaced by that of its final
point, which the curve does not meet at that height.  So the single chords of a curve of a
structure split near the puncture are strongly boundary monotone from the occupied arcs of the
first generator.  Hence `CFD` is the twist of `CFA`, and its invariance follows from that of `CFA`.

## Main results

* `BorderedFloer.countsMonotone`: counted sequences of single chords are strongly monotone.
* `BorderedFloer.exists_typeD_of_generic`, `BorderedFloer.typeD_invariance_of_generic`: the type D
  clauses of invariance follow from the type A clauses.
-/

open scoped Manifold ContDiff Topology
open Set Filter

namespace BorderedFloer

open CurveArcs AnalyticBorderedDiagram

variable {k : ℕ} {Z : PointedMatchedCircle k}

/-- A sequence of chords each of which moves an occupied pair to one that is free afterwards is a
monotone path. -/
theorem isMonotonePath_of_steps :
    ∀ {s : Finset (Fin (2 * k))} {cs : List (Fin (4 * k) × Fin (4 * k))},
      (∀ m (h : m < cs.length), cs[m].1 < cs[m].2 ∧
        Z.matching cs[m].1 ∈ occupiedAfter Z s ((cs.map fun c => {c}).take m) ∧
        Z.matching cs[m].2 ∉ (occupiedAfter Z s ((cs.map fun c => {c}).take m)).erase
          (Z.matching cs[m].1)) →
        IsMonotonePath Z s cs
  | _, [], _ => trivial
  | s, c :: cs, h => by
    have he : occupiedAfter Z s [{c}] = afterChord Z s c := by
      ext i
      simp [occupiedAfter, afterChord]
      tauto
    refine ⟨(h 0 (Nat.zero_lt_succ _)).1, (h 0 (Nat.zero_lt_succ _)).2.1,
      (h 0 (Nat.zero_lt_succ _)).2.2, isMonotonePath_of_steps fun m hm => ?_⟩
    rw [← he]
    simpa [occupiedAfter] using h (m + 1) (Nat.succ_lt_succ hm)

variable {H : AnalyticBorderedDiagram Z} {J : H.StructureFamily} {V : Set H.Surface}

/-- **Monotonicity.** For a structure split near the puncture the counted sequences of single
chords are strongly boundary monotone. -/
theorem countsMonotone (hV : V ∈ 𝓝 H.puncture)
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ∈ V, ∀ w : ℂ, (J s a w : ℂ) = Complex.I * w) :
    CountsMonotone H J := by
  classical
  intro x y cs hne
  obtain ⟨-, -, -, -, ⟨X, _, _, Pm, Pp, E, u, v, hc, -, -⟩, -⟩ := Set.nonempty_of_ncard_ne_zero
    (fun h => (imageCount_ne_zero_of_curveCount_ne_zero hne).2
      (by rw [imageCount, h, Nat.cast_zero]))
  obtain ⟨_, _⟩ := hc.source
  obtain ⟨τ, hτ, hstep, key⟩ := CurveOccupancy.exists_heights hc hV hJ
  refine isMonotonePath_of_steps fun m hm => ?_
  have hlen : m < (cs.map fun c => ({c} : Finset (Fin (4 * k) × Fin (4 * k)))).length := by
    simpa using hm
  set L : Fin (cs.map fun c => ({c} : Finset (Fin (4 * k) × Fin (4 * k)))).length := ⟨m, hlen⟩
  obtain ⟨g, hg, hch⟩ := hstep L
  simp only [show (cs.map fun c => ({c} : Finset (Fin (4 * k) × Fin (4 * k))))[(L : ℕ)] = {cs[m]}
    by simp [L], Finset.mem_singleton, forall_eq] at hg hch
  have hside := fun M hM => CurveOccupancy.eventually_exists_near_sides hc hV hJ
    (hg.mapsTo (Finset.mem_singleton_self _)).1 hch (hg.mapsTo (Finset.mem_singleton_self _)).2
    (M := M) hM
  obtain ⟨-, hd₂⟩ := CurveOccupancy.eventually_arcsAt_eq hc hg (f := fun c => Z.matching c.2)
    (l := 𝓝[>] τ L) (nhdsWithin_mono _ fun t (ht : τ L < t) => ne_of_gt ht)
    fun c h M hM => by obtain rfl := Finset.mem_singleton.1 h; exact (hside M hM).1
  obtain ⟨h₁, hd₁⟩ := CurveOccupancy.eventually_arcsAt_eq hc hg (f := fun c => Z.matching c.1)
    (l := 𝓝[<] τ L) (nhdsWithin_mono _ fun t (ht : t < τ L) => ne_of_lt ht)
    fun c h M hM => by obtain rfl := Finset.mem_singleton.1 h; exact (hside M hM).2
  have hbelow : ∀ᶠ t in 𝓝[<] τ L, ∀ l, l < L → τ l < t :=
    eventually_all.2 fun l => eventually_imp_distrib_left.2 fun hl =>
      mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (hτ hl))
  obtain ⟨a, ha, hal, haT⟩ := (h₁.and (hbelow.and self_mem_nhdsWithin)).exists
  have hkey := key m hlen.le a (fun l hl => hal l hl) fun l hl =>
    lt_of_lt_of_le (haT : a < τ L) (hτ.monotone (show L ≤ l from hl))
  rw [ha] at hkey
  simp only [Finset.coe_singleton, image_singleton, disjoint_singleton_right] at hkey hd₁ hd₂
  refine ⟨hch.1, ?_, ?_⟩
  · rw [← Finset.mem_coe, ← hkey]
    exact .inr rfl
  · rw [← Finset.mem_coe, Finset.coe_erase, ← hkey]
    simp [hd₁, hd₂]

/-- For generic structures the counted sequences of single chords are strongly monotone. -/
theorem holdsForGenericStructure_countsMonotone :
    H.HoldsForGenericStructure fun J => CountsMonotone H J := fun _ hV hp _ =>
  ⟨univ, IsGδ.univ, dense_univ, fun J _ =>
    countsMonotone (hV.mem_nhds hp) fun s hs a ha w => (J.2.2 s hs).2 a ha w⟩

/-- The type D structures exist for generic structures if the type A modules do. -/
theorem exists_typeD_of_generic
    (hA : H.HoldsForGenericStructure fun J => ∃ M, H.IsTypeAModule J M) :
    H.HoldsForGenericStructure fun J => ∃ N, H.IsTypeDStructure J N := fun V h₁ h₂ h₃ =>
  let ⟨G, hG, hGd, hP⟩ :=
    holdsForGenericStructure_and H hA holdsForGenericStructure_countsMonotone V h₁ h₂ h₃
  ⟨G, hG, hGd, fun J hJ =>
    let ⟨⟨_, hM⟩, hm⟩ := hP J hJ
    have := hM.fintype
    ⟨_, isTypeDStructure_module hm hM⟩⟩

/-- The type D structures of two diagrams are equivalent for generic structures if the type A
modules exist and are. -/
theorem typeD_invariance_of_generic {H' : AnalyticBorderedDiagram Z}
    (hA : H.HoldsForGenericStructure fun J => ∃ M, H.IsTypeAModule J M)
    (hA' : H'.HoldsForGenericStructure fun J' => ∃ M', H'.IsTypeAModule J' M')
    (hinv : H.HoldsForGenericStructure fun J => H'.HoldsForGenericStructure fun J' =>
      ∀ M M', H.IsTypeAModule J M → H'.IsTypeAModule J' M' → M.IsHomotopyEquivalent M') :
    H.HoldsForGenericStructure fun J => H'.HoldsForGenericStructure fun J' =>
      ∀ N N', H.IsTypeDStructure J N → H'.IsTypeDStructure J' N' →
        N.IsHomotopyEquivalent N' := fun V h₁ h₂ h₃ =>
  let ⟨G, hG, hGd, hP⟩ := holdsForGenericStructure_and H hinv
    (holdsForGenericStructure_and H hA holdsForGenericStructure_countsMonotone) V h₁ h₂ h₃
  ⟨G, hG, hGd, fun J hJ => fun V' h₁' h₂' h₃' =>
    let ⟨hi, ⟨M, hM⟩, hm⟩ := hP J hJ
    let ⟨G', hG', hGd', hP'⟩ := holdsForGenericStructure_and H' hi
      (holdsForGenericStructure_and H' hA' holdsForGenericStructure_countsMonotone) V' h₁' h₂' h₃'
    ⟨G', hG', hGd', fun J' hJ' _ _ hN hN' =>
      let ⟨hi', ⟨M', hM'⟩, hm'⟩ := hP' J' hJ'
      isHomotopyEquivalent_typeD_of_typeA hm hm' hM hM' (hi' M M' hM hM') hN hN'⟩⟩

end BorderedFloer
