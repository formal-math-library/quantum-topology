/-
A connected sum with a one-crossing code is a diagram of the link of the first summand.
-/
import Canon.Bridge.Proofs.Diagram.ConnectSumLink
import Canon.Lemmas.Diagram.ConnectSumCounts
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Diagram.PresentsIso
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.KinkedCode

/-!
# Removing a curl that is split off as a connected summand

The connected sum of a code `A` with an alternating code with one crossing has a kink at that
crossing, and erasing it gives `A` back.  So by the first Reidemeister move both codes are
diagrams of the same links, as soon as they have the same number of components.

## Main results

* `Diagram.PD.exists_isDiagramOf_of_iso_connectSum_curl`: the curl can be removed.
-/

open scoped Manifold

namespace Diagram

namespace PD

variable {A B P : PD} {a : A.Dart} {b : B.Dart}

/-- A curl split off as a connected summand can be removed: if a connected sum of `A` with an
alternating code with one crossing is, up to a relabelling, a diagram of a link with as many
components as `A`, then `A` is a diagram of that link. -/
theorem exists_isDiagramOf_of_iso_connectSum_curl {n : ℕ} {o : P.Orientation}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hBa : B.IsAlternating)
    (hB1 : B.numCrossings = 1) (hn : A.numComponentsB = n)
    (hi : (A.connectSum a B b).Iso P) (hP : P.IsDiagramOf o L) :
    ∃ oA : A.Orientation, A.IsDiagramOf oA L := by
  obtain ⟨D, hD, hDL⟩ := hP
  obtain ⟨o', ho'⟩ := hD.of_iso hi.symm
  obtain ⟨oA, oB, h, rfl⟩ := exists_orientation_connectSum_eq o'
  refine ⟨oA, ?_⟩
  set S := A.connectSum a B b with hS
  have hX : (S.toLinkDiagram (oA.connectSum oB h)).Represents L.toPeriodOne :=
    isDiagramOf_iff_represents.1 ⟨D, ho', hDL⟩
  set X := S.toLinkDiagram (oA.connectSum oB h)
  set E := A.toLinkDiagram oA
  -- the two slots of the curl
  have : Subsingleton B.Crossing := ⟨fun c c' => Fin.ext (by have := c.2; have := c'.2; omega)⟩
  let c₀ : B.Crossing := ⟨0, by omega⟩
  obtain ⟨d, hd, hdb, hdb'⟩ : ∃ d : B.Dart,
      B.edge d = B.rot d ∧ d ≠ b ∧ d ≠ B.edge b := by
    have hadj : ∀ d : B.Dart, B.edge d = B.rot d ∨ B.edge (B.edge d) = B.rot (B.edge d) := by
      intro d
      have he := hBa d
      obtain ⟨c, i⟩ := d
      rcases hp : B.edge (c, i) with ⟨c', j⟩
      obtain rfl : c' = c := Subsingleton.elim _ _
      rw [hp, B.isOver_eq, B.isOver_eq] at he
      have hinv : B.edge (c', j) = (c', i) := by rw [← hp, B.edge_edge]
      rw [hinv]
      simp only [rot, Prod.mk.injEq, true_and]
      clear hinv hp
      revert he
      generalize B.oddOver c' = o
      revert o i j
      decide
    obtain ⟨d, hd⟩ : ∃ d : B.Dart, d ∉ ({b, B.edge b} : Finset B.Dart) := by
      by_contra hcon
      push Not at hcon
      have := Finset.card_le_card (s := Finset.univ) fun d _ => hcon d
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ZMod.card] at this
      have h2 := this.trans (Finset.card_le_two (a := b) (b := B.edge b))
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
    rcases hadj d with h | h
    · exact ⟨d, h, hd.1, hd.2⟩
    · refine ⟨B.edge d, h, fun e => hd.2 ?_, fun e => hd.1 ?_⟩
      · rw [← e, B.edge_edge]
      · rw [← B.edge_edge d, e, B.edge_edge]
  let c : Fin X.numCrossings := Fin.natAdd A.numCrossings c₀
  set φ := S.slotDart (oA.connectSum oB h) with hφ
  have hedge : ∀ x, φ (X.edge x) = S.edge (φ x) := slotDart_toLinkDiagram_edge _ _
  have hk : X.IsKink c (φ.symm (sumInr a b d)).2 := by
    obtain ⟨cd, i⟩ := d
    obtain rfl : cd = c₀ := Subsingleton.elim _ _
    apply φ.injective
    have hs : φ (c, (φ.symm (sumInr a b (c₀, i))).2) = sumInr a b (c₀, i) :=
      (congrArg φ (Prod.ext rfl rfl : (c, (φ.symm (sumInr a b (c₀, i))).2) =
        φ.symm (sumInr a b (c₀, i)))).trans (φ.apply_symm_apply _)
    refine ((hedge _).trans (congrArg S.edge hs)).trans ?_
    refine (connectSum_edge_sumInr_of_ne hdb hdb').trans ?_
    rw [hd]
    refine Prod.ext rfl ?_
    show i + 1 = _
    simp [φ, slotDart, sumInr_mk, c]
    ring
  have hmem : ∀ y : Fin X.numCrossings × Fin 4, y.1 = c →
      X.throughSetoid {c} (c, (φ.symm (sumInr a b d)).2) y := by
    rintro ⟨c', r⟩ rfl
    exact hk.rel_slot r
  have hnat : ∀ y : B.Dart, (φ.symm (sumInr a b y)).1 = c := fun y =>
    congrArg (Fin.natAdd A.numCrossings) (Subsingleton.elim y.1 c₀)
  -- the numbers of components
  have hp : E.IsPlanar := toLinkDiagram_isPlanar A oA
  obtain ⟨M, hM⟩ := Canon.LinkDiagram.IsPlanar.exists_represents hp
  have hnum : E.numComponents = X.numComponents := by
    have hA : A.IsDiagramOf oA (Knot.Link.ofPeriodOne M (Equiv.refl _)) :=
      isDiagramOf_iff_represents.2 (by rwa [Knot.Link.toPeriodOne_ofPeriodOne])
    rw [hM.numComponents_eq, hX.numComponents_eq, ← hA.numComponents_eq]
    exact hn
  have hone : X.IsReidemeisterOne E := by
    refine ⟨c, _, Fin.castAdd B.numCrossings, hk, ⟨Fin.castAdd_injective _ _, fun i => ?_,
      fun x => ?_, hnum⟩, fun x => (isPositiveAt_connectSum_castAdd h x).symm⟩
    · rcases exists_castAdd_or_natAdd (a := a) (b := b) i with ⟨i', rfl⟩ | ⟨i', rfl⟩
      · refine ⟨fun _ hmem => ?_, fun _ => ⟨i', rfl⟩⟩
        have h1 : (i' : ℕ) = A.numCrossings + c₀ :=
          congrArg Fin.val (Finset.mem_singleton.1 hmem)
        have h2 := i'.isLt
        omega
      · obtain rfl : i' = c₀ := Subsingleton.elim _ _
        refine ⟨fun ⟨x, hx⟩ => ?_, fun hne => absurd (Finset.mem_singleton.2 rfl) hne⟩
        have h1 : (x : ℕ) = A.numCrossings + c₀ := congrArg Fin.val hx
        have h2 : (x : ℕ) < A.numCrossings := x.isLt
        omega
    · rw [Canon.UnorientedDiagram.mem_closureUnder_passThrough_iff]
      obtain ⟨cx, t⟩ := x
      have hx : φ (Fin.castAdd B.numCrossings cx, t) = sumInl a b (A.slotDart oA (cx, t)) :=
        slotDart_connectSum_castAdd h (cx, t)
      have hy : φ (Prod.map (Fin.castAdd B.numCrossings) id (E.edge (cx, t))) =
          sumInl a b (A.edge (A.slotDart oA (cx, t))) := by
        rw [← slotDart_toLinkDiagram_edge (P := A) (o := oA) (cx, t)]
        exact slotDart_connectSum_castAdd h (E.edge (cx, t))
      have step : ∀ (u : Fin X.numCrossings × Fin 4) (v : Fin X.numCrossings × Fin 4),
          S.edge (φ u) = φ v → X.throughSetoid {c} u v := fun u v huv =>
        .rel _ _ (Or.inl (φ.injective ((hedge u).trans huv)))
      have hself : ∀ y y' : B.Dart,
          X.throughSetoid {c} (φ.symm (sumInr a b y)) (φ.symm (sumInr a b y')) := fun y y' =>
        .trans _ _ _ (.symm _ _ (hmem _ (hnat y))) (hmem _ (hnat y'))
      show X.throughSetoid {c} (Fin.castAdd B.numCrossings cx, t)
        (Prod.map (Fin.castAdd B.numCrossings) id (E.edge (cx, t)))
      set z := A.slotDart oA (cx, t)
      by_cases h1 : z = a
      · refine .trans _ _ _ (step _ (φ.symm (sumInr a b (B.edge b))) ?_)
          (.trans _ _ _ (hself _ b) (step _ _ ?_))
        · exact ((congrArg S.edge (hx.trans (congrArg _ h1))).trans
            connectSum_edge_sumInl_self).trans (φ.apply_symm_apply _).symm
        · exact ((congrArg S.edge (φ.apply_symm_apply _)).trans
            connectSum_edge_sumInr_self).trans (hy.trans (by rw [h1])).symm
      by_cases h2 : z = A.edge a
      · refine .trans _ _ _ (step _ (φ.symm (sumInr a b b)) ?_)
          (.trans _ _ _ (hself _ (B.edge b)) (step _ _ ?_))
        · exact ((congrArg S.edge (hx.trans (congrArg _ h2))).trans
            connectSum_edge_sumInl_edge).trans (φ.apply_symm_apply _).symm
        · exact ((congrArg S.edge (φ.apply_symm_apply _)).trans
            connectSum_edge_sumInr_edge).trans (hy.trans (by rw [h2, A.edge_edge])).symm
      exact step _ _ (((congrArg S.edge hx).trans
        (connectSum_edge_sumInl_of_ne h1 h2)).trans hy.symm)
  have hpX : X.IsPlanar := toLinkDiagram_isPlanar S _
  have hiso := Canon.LinkDiagram.ReidemeisterEquiv.isIsotopic_of_represents
    (.rel _ _ (Or.inr ⟨X, E, ⟨rfl, Equiv.refl _, fun _ => rfl, fun _ => rfl⟩,
      ⟨rfl, Equiv.refl _, fun _ => rfl, fun _ => rfl⟩, hpX, hp, Or.inl (Or.inl hone)⟩)) hX hM
  exact isDiagramOf_iff_represents.2 (hM.of_isIsotopic hiso.symm)

end PD

end Diagram
