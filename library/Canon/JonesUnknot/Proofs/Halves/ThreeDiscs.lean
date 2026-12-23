/-
Three discs make up a knot diagram.
-/
import Canon.JonesUnknot.Proofs.Halves.Glue
import Canon.Lemmas.Diagram.Ring
import Canon.Lemmas.Diagram.TwoParts

/-!
# Diagrams made up of three discs

Let the crossings of a knot diagram be those of three discs.  The codes of two of them make up the
code of the rest of the diagram outside the third one.

## Main results

* `RefinedNotions.JonesUnknot.Disc.IsPartOf.exists_glue`: the code of two discs side by side.
* `RefinedNotions.JonesUnknot.exists_draws_glue`: three discs make up a diagram.
-/

open Diagram
open scoped Manifold

namespace RefinedNotions.JonesUnknot

namespace Disc

variable {A B : Disc} {P : PD} {φ ψ : ℕ → P.Dart}

/-- **The code of two discs side by side.**  If the rest of the diagram is connected, then the code
of two discs that are joined by an arc is put together from their codes. -/
theorem IsPartOf.exists_glue (hA : A.IsPartOf P φ) (hB : B.IsPartOf P ψ)
    (hX : P.IsDiscPart (A.crossings φ)) (hY : P.IsDiscPart (B.crossings ψ))
    (hXY : Disjoint (A.crossings φ) (B.crossings ψ))
    (hZ : ((SimpleGraph.fromRel P.Adj).induce (A.crossings φ ∪ B.crossings ψ)ᶜ).Preconnected)
    {d : P.Dart} (hd : d.1 ∈ A.crossings φ) (hd' : (P.edge d).1 ∈ B.crossings ψ) :
    ∃ p q j χ, 0 < j ∧ j ≤ A.rim.length ∧ j ≤ B.rim.length ∧
      ((A.rotate p).glue (B.rotate q) j).IsPartOf P χ ∧
      ((A.rotate p).glue (B.rotate q) j).crossings χ = A.crossings φ ∪ B.crossings ψ := by
  set X := A.crossings φ
  set Y := B.crossings ψ
  obtain ⟨u, v, ⟨p, hp⟩, hu, hv⟩ := hA.isRim.exists_isRotated_two hX hY.inside hZ hXY
    (disjoint_compl_right.mono_left Set.subset_union_left)
    (disjoint_compl_right.mono_left Set.subset_union_right) fun c hc => or_iff_not_imp_left.2
      fun h => not_or.2 ⟨hc, h⟩
  have hAp := hA.rotate p
  have hAr : (A.rotate p).rim.map φ = u ++ v := by
    rw [← hp]
    exact List.map_rotate φ A.rim p
  have hv' : ∀ d ∈ v, (P.edge d).1 ∉ Y := fun d hd h => hv d hd (Or.inr h)
  have hne : u ≠ [] := by
    rintro rfl
    have h1 : d ∈ A.rim.map φ := (hA.isRim.mem_iff d).2 ⟨hd, fun h => Set.disjoint_left.1 hXY h hd'⟩
    rw [← List.mem_rotate (n := p), hp] at h1
    exact hv' d h1 hd'
  have hrim : P.IsRim X (u ++ v) := hAr ▸ hAp.isRim
  obtain ⟨w, ⟨q, hq⟩, hw⟩ := hrim.union hY hXY hB.isRim hu hv' hne
  have hBr : (B.rotate q).rim.map ψ = (u.map P.edge).reverse ++ w := by
    rw [← hq]
    exact List.map_rotate ψ B.rim q
  set χ : ℕ → P.Dart := fun n => if n < 4 * A.size then φ n else ψ (n - 4 * A.size) with hχ
  have hl : ∀ n < 4 * A.size, χ n = φ n := fun n hn => if_pos hn
  have hr : ∀ n, χ (4 * A.size + n) = ψ n := fun n => by simp [hχ]
  have hlA := congrArg List.length hAr
  have hlB := congrArg List.length hBr
  rw [List.length_map, length_rim_rotate, List.length_append] at hlA
  rw [List.length_map, length_rim_rotate, List.length_append, List.length_reverse,
    List.length_map] at hlB
  have hcr : ((A.rotate p).glue (B.rotate q) u.length).crossings χ = X ∪ Y := by
    ext x
    constructor
    · rintro ⟨c, hc, rfl⟩
      change c < A.size + B.size at hc
      rcases lt_or_ge c A.size with h | h
      · exact Or.inl ⟨c, h, by rw [hl _ (by omega)]⟩
      · exact Or.inr ⟨c - A.size, by omega, by rw [← hr]; congr 3; omega⟩
    · rintro (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩)
      · exact ⟨c, Nat.lt_add_right _ hc, by rw [hl _ (by omega)]⟩
      · exact ⟨A.size + c, Nat.add_lt_add_left hc _, by rw [mul_add, hr]⟩
  have htake : ((A.rotate p).rim.take u.length).map φ = u ∧
      ((A.rotate p).rim.drop u.length).map φ = v := by
    rw [List.map_take, List.map_drop, hAr]
    exact ⟨List.take_left' rfl, List.drop_left' rfl⟩
  have htake' : ((B.rotate q).rim.take u.length).map ψ = (u.map P.edge).reverse ∧
      ((B.rotate q).rim.drop u.length).map ψ = w := by
    rw [List.map_take, List.map_drop, hBr]
    exact ⟨List.take_left' (by simp), List.drop_left' (by simp)⟩
  have hmap : ∀ l : List ℕ, (∀ d ∈ l, d ∈ (A.rotate p).rim) → l.map χ = l.map φ := fun l hl' =>
    List.map_congr_left fun d hd => hl d (hAp.rim_lt d (hl' d hd))
  refine ⟨p, q, u.length, χ, List.length_pos_iff.2 hne, by omega, by omega, ⟨(isPlaced_glue_iff
    hAp.toIsWellFormed (hB.rotate q).toIsWellFormed (by rw [length_rim_rotate]; omega)
    (by rw [length_rim_rotate]; omega)).2 ⟨hAp.toIsPlaced.congr hl,
      (hB.rotate q).toIsPlaced.congr fun n _ => hr n, fun c hc c' hc' e => ?_, ?_⟩, ?_⟩, hcr⟩
  · refine Set.disjoint_left.1 hXY ⟨c, hc, rfl⟩ ⟨c', hc', ?_⟩
    change (χ (4 * c)).1 = (χ (4 * A.size + 4 * c')).1 at e
    rw [hl _ (by change c < A.size at hc; omega), hr] at e
    exact e.symm
  · rw [hmap _ fun d hd => List.mem_of_mem_take hd, htake.1, ← htake'.1]
    exact List.map_congr_left fun d _ => hr d
  · change P.IsRim (crossings _ _) _
    rw [hcr]
    change P.IsRim _ ((((B.rotate q).rim.drop _).map (4 * A.size + ·) ++ _).map χ)
    rw [List.map_append, List.map_map, hmap _ fun d hd => List.mem_of_mem_drop hd, htake.2]
    convert hw using 2
    rw [← htake'.2]
    exact List.map_congr_left fun d _ => hr d

end Disc

/-- **Three discs make up a diagram.**  Let the crossings of a knot diagram with the least number of
crossings be those of three discs with at most six arcs on their rims.  Then the knot is drawn by
one of them and the other two side by side. -/
theorem exists_draws_glue {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {P : PD} {o : P.Orientation} (hK : P.IsDiagramOfSphere o K)
    (hmin : ∀ (Q : PD) (q : Q.Orientation), Q.IsDiagramOfSphere q K →
      P.numCrossings ≤ Q.numCrossings ∧ (Q.numCrossings = P.numCrossings → Q.IsPrime))
    {A B C : Disc} {φ ψ θ : ℕ → P.Dart} (hA : A.IsPartOf P φ) (hB : B.IsPartOf P ψ)
    (hC : C.IsPartOf P θ) (hA0 : 0 < A.size) (hB0 : 0 < B.size) (hC0 : 0 < C.size)
    (hA6 : A.rim.length ≤ 6) (hB6 : B.rim.length ≤ 6) (hC6 : C.rim.length ≤ 6)
    (hBC : Disjoint (B.crossings ψ) (C.crossings θ))
    (h : A.crossings φ = (B.crossings ψ ∪ C.crossings θ)ᶜ) :
    ∃ p q r j, 0 < j ∧ j ≤ B.rim.length ∧ j ≤ C.rim.length ∧
      Draws K A (((B.rotate p).glue (C.rotate q) j).rotate r) := by
  have hP := (hmin P o hK).2 rfl
  have hout : ∀ {D : Disc} {χ : ℕ → P.Dart}, D.IsPartOf P χ →
      P.numOut (D.crossings χ) = D.rim.length := fun hD =>
    hD.isRim.length_eq.symm.trans (List.length_map _)
  have hne : ∀ {D : Disc} {χ : ℕ → P.Dart}, 0 < D.size → (D.crossings χ).Nonempty :=
    fun hD => ⟨_, 0, hD, rfl⟩
  have hdisc : ∀ {S : Set P.Crossing}, S.Nonempty → P.numOut S ≤ 6 → P.IsDiscPart S :=
    fun hS h6 => hP.isDiscPart_of_numOut_lt hS (by omega)
  have hcompl : (A.crossings φ)ᶜ = B.crossings ψ ∪ C.crossings θ := by rw [h, compl_compl]
  have hX := hdisc (hne hA0) ((hout hA).trans_le hA6)
  have hY := hdisc (hne hB0) ((hout hB).trans_le hB6)
  obtain ⟨d, hd, hd'⟩ : ∃ d : P.Dart, d.1 ∈ B.crossings ψ ∧ (P.edge d).1 ∈ C.crossings θ := by
    by_contra! hcon
    have h1 := PD.numOut_union hcon hBC
    have h2 := hP.four_le_numOut (hne hB0) ((hne hC0).mono hBC.subset_compl_left)
    have h3 := hP.four_le_numOut (hne hC0) ((hne hB0).mono hBC.subset_compl_right)
    rw [← hcompl, PD.numOut_compl, hout hA] at h1
    omega
  obtain ⟨p, q, j, χ, h0, h1, h2, h3, h4⟩ := hB.exists_glue hC hY
    (hdisc (hne hC0) ((hout hC).trans_le hC6)) hBC (h ▸ hX.inside) hd hd'
  obtain ⟨r, hr⟩ := hA.exists_areHalves h3 (by
    rw [h4, ← hcompl]
    exact hX.compl (hcompl ▸ (hne hB0).mono Set.subset_union_left)) (h4.trans hcompl.symm)
  exact ⟨p, q, r, j, h0, h1, h2, P, o, φ, χ, hK, hr, hmin⟩

end RefinedNotions.JonesUnknot
