import Canon.FiniteTypeFoundations.LMOFunctor.Normalization
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.GroupLike
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.BCHLowDegree
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.BCHGaussian
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.CanonicalLift
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.SmallLinks
import Canon.Lemmas.Jacobi.Forest.SplitSumStack
import Canon.Lemmas.Jacobi.GaussianParts.Vacuum
import Canon.Lemmas.Jacobi.SplitMap

/-!
# The open series of the invariant are group-like

On open diagrams the coproduct of coloured diagrams is the sum over the splittings, and
symmetrisation commutes with splitting. So `χ⁻¹` of a series of chord diagrams whose coproduct is
its square is group-like, as is the series `λ(x, y; r)`.

## Main results

* `FiniteTypeFoundations.coproduct_ofOpenSpace`: the coproduct by splittings.
* `FiniteTypeFoundations.isGroupLike_openSeries`, `isGroupLike_bchOpen`.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi
open StrandChord (ChordAlgebra CompletedChordAlgebra)

variable {X : Type}

/-- The product of the two copies of the parts of a splitting of an open diagram. -/
def copiesProduct (X : Type) :
    TangleSpace ℚ (fun _ : X => SiteKind.asterisk) →ₗ[ℚ]
      TangleSpace ℚ (fun _ : X => SiteKind.asterisk) →ₗ[ℚ] DiagramSpace ℚ (X ⊕ X) :=
  (DiagramSpace.mulHom ℚ (X ⊕ X)).compl₁₂
    ((DiagramSpace.recolour ℚ Sum.inl).toLinearMap.comp (ofOpenSpace X))
    ((DiagramSpace.recolour ℚ Sum.inr).toLinearMap.comp (ofOpenSpace X))

/-- The disjoint union of the two parts of a splitting of an open diagram is the diagram. -/
theorem of_parts_mul_of_parts (D : TangleDiagram X) (c : D.V ⊕ D.L → Fin 2)
    (hc : D.IsNodeColoring c) {C : Type} (col : D.L → C) :
    DiagramSpace.mulHom ℚ C (DiagramSpace.of ℚ (D.part c hc 0).graph fun l => col l.1)
        (DiagramSpace.of ℚ (D.part c hc 1).graph fun l => col l.1) =
      DiagramSpace.of ℚ D.graph col := by
  classical
  set f : (D.part c hc 0).V ⊕ (D.part c hc 1).V ≃ D.V :=
    GaussianParts.colourEquiv fun v => c (Sum.inl v)
  set g : (D.part c hc 0).L ⊕ (D.part c hc 1).L ≃ D.L :=
    GaussianParts.colourEquiv fun l => c (Sum.inr l)
  set G := (D.part c hc 0).graph.sum (D.part c hc 1).graph
  set e := Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g
  have hpair : ∀ z, D.graph.pair (e z) = e (G.pair z) := fun z => by
    obtain ⟨a | b, rfl⟩ := (Diagram.sumEquiv _ _ _ _).surjective z
    · have he : ∀ u, e (Diagram.sumEquiv _ _ _ _ (Sum.inl u)) =
          D.partIncl (fun x => c x = 0) u := by
        rintro (⟨v, i⟩ | l) <;> rfl
      rw [Diagram.sum_pair_inl, he, he]
      exact (D.partIncl_restrictGraph_pair _ (hc.isPart 0) a).symm
    · have he : ∀ u, e (Diagram.sumEquiv _ _ _ _ (Sum.inr u)) =
          D.partIncl (fun x => c x = 1) u := by
        rintro (⟨v, i⟩ | l) <;> rfl
      rw [Diagram.sum_pair_inr, he, he]
      exact (D.partIncl_restrictGraph_pair _ (hc.isPart 1) b).symm
  have hgraph : D.graph = G.map e := Diagram.ext fun y => by
    obtain ⟨z, rfl⟩ := e.surjective y
    rw [hpair, Diagram.map_pair_apply]
  rw [DiagramSpace.mulHom_of_of, hgraph]
  refine (DiagramSpace.of_map G f g _ col fun l => ?_).symm
  rcases l with l | l <;> rfl

/-- **The coproduct of an open diagram is the sum over its splittings.** -/
theorem coproduct_ofOpenSpace (x : TangleSpace ℚ (fun _ : X => SiteKind.asterisk)) :
    DiagramSpace.coproduct ℚ X (ofOpenSpace X x) =
      TangleSpace.splitMap (κ := fun _ : X => SiteKind.asterisk) (fun _ h => nomatch h)
        (copiesProduct X) x := by
  classical
  refine LinearMap.congr_fun (f := (DiagramSpace.coproduct ℚ X).toLinearMap.comp (ofOpenSpace X))
    (g := TangleSpace.splitMap _ (copiesProduct X)) (TangleSpace.hom_ext fun D => ?_) x
  rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, ofOpenSpace_of, DiagramSpace.coproduct_of,
    TangleSpace.splitMap_of, DiagramSpace.sideSum, TangleDiagram.splitSum]
  let e : (D.V ⊕ D.L → Fin 2) ≃ (D.V ⊕ D.L → Bool) :=
    (Equiv.refl (D.V ⊕ D.L)).arrowCongr finTwoEquiv
  refine Eq.trans (Eq.trans (Finset.sum_congr (s₂ := Finset.univ) (by congr!) fun _ _ => rfl)
    (Equiv.sum_comp e _).symm) ?_
  refine Finset.sum_congr (by congr!) fun c _ => ?_
  have hiff : D.graph.IsSideChoice (fun a => finTwoEquiv (c a)) ↔ D.IsNodeColoring c :=
    forall_congr' fun x => finTwoEquiv.injective.eq_iff
  change (if D.graph.IsSideChoice (fun a => finTwoEquiv (c a)) then
    DiagramSpace.of ℚ D.graph (DiagramSpace.sideColour D.site fun a => finTwoEquiv (c a))
    else 0) = _
  by_cases hc : D.IsNodeColoring c
  · rw [if_pos (hiff.mpr hc), dif_pos hc, copiesProduct, LinearMap.compl₁₂_apply,
      LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      AlgHom.toLinearMap_apply, ofOpenSpace_of, ofOpenSpace_of, DiagramSpace.recolour_of,
      DiagramSpace.recolour_of, ← of_parts_mul_of_parts D c hc
        (DiagramSpace.sideColour D.site fun a => finTwoEquiv (c a))]
    have hsite : ∀ i (l : (D.part c hc i).L), (D.part c hc i).site l = D.site l.1 := fun i l =>
      (D.part c hc i).site_eq_of_mem
        (List.mem_filterMap.mpr ⟨l.1, D.mem_legs_site l.1, dif_pos l.2⟩)
    refine congrArg₂ (fun u v => DiagramSpace.mulHom ℚ _ (DiagramSpace.of ℚ _ u)
      (DiagramSpace.of ℚ _ v)) (funext fun l => ?_) (funext fun l => ?_) <;>
    · simp only [DiagramSpace.sideColour, Function.comp_apply, hsite,
        show c (Sum.inr l.1) = _ from l.2]
      rfl
  · rw [if_neg (mt hiff.mp hc), dif_neg hc]

/-- The coproduct after the inverse of a symmetrisation onto intervals. -/
theorem coproduct_ofOpenSpace_symm [DecidableEq X] {κ : X → SiteKind}
    (E : TangleSpace ℚ (fun _ : X => SiteKind.asterisk) ≃ₗ[ℚ] TangleSpace ℚ κ)
    (hκ : ∀ t, κ t ≠ SiteKind.circledAsterisk) {l : List X} {hl : l.Nodup}
    {h : ∀ s ∈ l, (fun _ : X => SiteKind.asterisk) s = SiteKind.asterisk ∧
      κ s = SiteKind.interval}
    {h' : ∀ t, t ∉ l → κ t = (fun _ : X => SiteKind.asterisk) t}
    (hE : E.toLinearMap = TangleSpace.symmetrizationAlong ℚ l _ κ hl h h')
    (y : TangleSpace ℚ κ) :
    DiagramSpace.coproduct ℚ X (ofOpenSpace X (E.symm y)) =
      TangleSpace.splitMap hκ
        ((copiesProduct X).compl₁₂ E.symm.toLinearMap E.symm.toLinearMap) y := by
  have hb : ((copiesProduct X).compl₁₂ E.symm.toLinearMap E.symm.toLinearMap).compl₁₂
      E.toLinearMap E.toLinearMap = copiesProduct X :=
    LinearMap.ext₂ fun a b => by simp
  rw [coproduct_ofOpenSpace]
  conv_rhs => rw [← E.apply_symm_apply y, ← LinearEquiv.coe_toLinearMap, hE,
    TangleSpace.splitMap_symmetrizationAlong l hl h h' (fun _ h => nomatch h) hκ, ← hE, hb]

/-- A series of open diagrams split in every degree into two copies of itself is group-like. -/
theorem isGroupLike_ofOpenSeries
    (G : GradedCompletion.space (TangleSpace.degreePart ℚ (fun _ : X => SiteKind.asterisk)))
    (h0 : GradedCompletion.component _ 0 (ofOpenSeries X G) = 1)
    (h : ∀ d, DiagramSpace.coproduct ℚ X (ofOpenSpace X (G.1 d)) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d, copiesProduct X (G.1 p.1) (G.1 p.2)) :
    JacobiSeries.IsGroupLike (ofOpenSeries X G) := by
  refine ⟨h0, GradedCompletion.ext fun d => ?_⟩
  rw [JacobiSeries.coproduct, GradedCompletion.component_map, component_ofOpenSeries, h,
    GradedCompletion.component_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [JacobiSeries.recolour, GradedCompletion.component_map, component_ofOpenSeries]
  rfl

/-- **`χ⁻¹` of a series of chord diagrams whose coproduct is its square is group-like.** -/
theorem isGroupLike_openSeries [Fintype X] [DecidableEq X] {Z : CompletedChordAlgebra ℚ X}
    (h0 : GradedCompletion.component (ChordAlgebra.degreePart ℚ X) 0 Z = 1)
    (hZ : CompletedChordAlgebra.IsComulSquare ℚ Z) :
    JacobiSeries.IsGroupLike (openSeries (completedChordsToJacobi ℚ (fun _ : X => false) Z)) := by
  classical
  have hne := skeletonKinds_ne (fun _ : X => false)
  refine isGroupLike_ofOpenSeries _ (LMOExamples.component_zero_openSeries _
    (by rw [completedChordsToJacobi_apply, h0])) fun d => ?_
  have hsplit : ∀ {M : Type 1} [AddCommGroup M] [Module ℚ M]
      (β : TangleSpace ℚ (skeletonKinds fun _ : X => false) →ₗ[ℚ]
        TangleSpace ℚ (skeletonKinds fun _ : X => false) →ₗ[ℚ] M) (x : ChordAlgebra ℚ X),
      TangleSpace.splitMap hne β (chordsToJacobi ℚ (fun _ : X => false) x) =
        TensorProduct.lift (β.compl₁₂ (chordsToJacobi ℚ _) (chordsToJacobi ℚ _))
          (ChordAlgebra.comul ℚ X x) := by
    intro M _ _ β x
    refine LinearMap.congr_fun
      (f := (TangleSpace.splitMap hne β).comp (chordsToJacobi ℚ fun _ : X => false))
      (g := (TensorProduct.lift _).comp (ChordAlgebra.comul ℚ X))
      (LinearMap.ext_on_range (ChordAlgebra.span_range_of ℚ) fun D => ?_) x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, chordsToJacobi_of, TangleSpace.splitMap_of,
      splitSum_chordTangle, ChordAlgebra.comul_of, map_sum]
    exact Finset.sum_congr rfl fun C _ => by
      rw [TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, chordsToJacobi_of, chordsToJacobi_of]
  have hd : ∀ n, (completedChordsToJacobi ℚ (fun _ : X => false) Z).1 n =
      chordsToJacobi ℚ (fun _ : X => false)
        (GradedCompletion.component (ChordAlgebra.degreePart ℚ X) n Z) :=
    fun n => completedChordsToJacobi_apply _ _ _ n
  have hl : (intervalEquiv (X := X)).toLinearMap =
      TangleSpace.symmetrizationAlong ℚ (Finset.univ : Finset X).toList
        (fun _ : X => SiteKind.asterisk) (skeletonKinds fun _ : X => false)
        (Finset.nodup_toList _) (fun _ _ => ⟨rfl, rfl⟩)
        (fun t ht => absurd (Finset.mem_toList.2 (Finset.mem_univ t)) ht) :=
    symmetrization_eq_symmetrizationAlong _ _ _
  refine (coproduct_ofOpenSpace_symm intervalEquiv hne hl _).trans ?_
  rw [hd, hsplit, hZ d, map_sum]
  refine Finset.sum_congr rfl fun p _ => (TensorProduct.lift.tmul _ _).trans ?_
  rw [LinearMap.compl₁₂_apply, LinearMap.compl₁₂_apply, ← hd, ← hd]
  rfl

/-- The split map of a stack on a connected diagram: it goes to one of the two parts. -/
theorem splitMap_stack_of_connected {S : Type} {M : Type*} [AddCommGroup M] [Module ℚ M]
    {κ : S → SiteKind}
    (hκ : ∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)
    (hne : ∀ s, κ s ≠ SiteKind.circledAsterisk)
    (β : TangleSpace ℚ κ →ₗ[ℚ] TangleSpace ℚ κ →ₗ[ℚ] M) {D : TangleDiagram S}
    (hD : D.graph.Connected) (y : TangleSpace ℚ κ) :
    TangleSpace.splitMap hne β (TangleSpace.stack ℚ κ hκ (TangleSpace.of ℚ κ D) y) =
      TangleSpace.splitMap hne
          (β.compl₁₂ (TangleSpace.stack ℚ κ hκ (TangleSpace.of ℚ κ D)) LinearMap.id) y +
        TangleSpace.splitMap hne
          (β.compl₁₂ LinearMap.id (TangleSpace.stack ℚ κ hκ (TangleSpace.of ℚ κ D))) y := by
  classical
  refine LinearMap.congr_fun
    (f := (TangleSpace.splitMap hne β).comp (TangleSpace.stack ℚ κ hκ (TangleSpace.of ℚ κ D)))
    (g := _ + _) (TangleSpace.hom_ext fun E => ?_) y
  obtain ⟨⟨a₀⟩, hlink⟩ := hD
  rw [LinearMap.comp_apply, TangleSpace.stack_of_of, TangleSpace.splitMap_of,
    TangleDiagram.splitSum_stack, LinearMap.add_apply, TangleSpace.splitMap_of,
    TangleSpace.splitMap_of, TangleDiagram.splitSum, TangleDiagram.splitSum,
    Finset.sum_eq_add (fun _ : D.V ⊕ D.L => (0 : Fin 2)) (fun _ => 1)
      (fun e => absurd (congrFun e a₀) (by decide))]
  · congr 1 <;> refine Finset.sum_congr rfl fun e _ => ?_
    all_goals
      by_cases he : E.IsNodeColoring e
      swap
      · rw [dif_neg he, dif_neg fun h => he h.2]
      rw [dif_pos he, dif_pos ⟨fun _ => rfl, he⟩, LinearMap.compl₁₂_apply, LinearMap.id_apply,
        ← TangleSpace.stack_of_of (k := ℚ) (hκ := hκ),
        ← TangleSpace.stack_of_of (k := ℚ) (hκ := hκ),
        TangleDiagram.of_part_of_forall_eq D _ _ _ fun _ => rfl,
        TangleDiagram.of_part_of_forall_ne D _ _ _ fun _ => by decide,
        TangleSpace.stack_empty_left]
  · intro c _ hc
    refine Finset.sum_eq_zero fun e _ => dif_neg fun h => ?_
    have h1 : ∀ a, c a = c a₀ := fun a => h.1.eq_of_linked (hlink a a₀)
    rcases Fin.exists_fin_two.mp ⟨c a₀, rfl⟩ with h2 | h2
    · exact hc.1 (funext fun a => (h1 a).trans h2)
    · exact hc.2 (funext fun a => (h1 a).trans h2)
  · exact fun h => absurd (Finset.mem_univ _) h
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The divided power of the chord from a colour to `r`. -/
def chordDividedPower (c : Colour 3) (n : ℕ) : TangleSpace ℚ lineKinds :=
  (n.factorial : ℚ)⁻¹ • chordPower c n

/-- One more chord. -/
theorem stack_chordDividedPower (c : Colour 3) (n : ℕ) :
    TangleSpace.stack ℚ lineKinds lineKinds_free
        (TangleSpace.of ℚ lineKinds (SmallDiagram.strandChord c 2)) (chordDividedPower c n) =
      ((n + 1 : ℕ) : ℚ) • chordDividedPower c (n + 1) := by
  rw [chordDividedPower, map_smul, chordDividedPower, smul_smul, chordPower, chordPower,
    Function.iterate_succ_apply', Nat.factorial_succ, Nat.cast_mul, mul_inv, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr n.succ_ne_zero), one_mul]

/-- Splitting divided powers of chords stacked on a series: the powers share out. -/
theorem splitMap_stack_chordDividedPower {M : Type*} [AddCommGroup M] [Module ℚ M] (c : Colour 3) :
    ∀ (n : ℕ) (β : TangleSpace ℚ lineKinds →ₗ[ℚ] TangleSpace ℚ lineKinds →ₗ[ℚ] M)
      (y : TangleSpace ℚ lineKinds),
    TangleSpace.splitMap lineKinds_ne β
        (TangleSpace.stack ℚ lineKinds lineKinds_free (chordDividedPower c n) y) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, TangleSpace.splitMap lineKinds_ne
        (β.compl₁₂ (TangleSpace.stack ℚ lineKinds lineKinds_free (chordDividedPower c p.1))
          (TangleSpace.stack ℚ lineKinds lineKinds_free (chordDividedPower c p.2))) y
  | 0, β, y => by
    have h1 : chordDividedPower c 0 = TangleSpace.of ℚ lineKinds (TangleDiagram.empty _) := by
      simp [chordDividedPower, chordPower]
    have hid : TangleSpace.stack ℚ lineKinds lineKinds_free (chordDividedPower c 0) =
        LinearMap.id := LinearMap.ext fun z => by rw [h1, TangleSpace.stack_empty_left]; rfl
    simp [hid]
  | n + 1, β, y => by
    set D := TangleSpace.of ℚ lineKinds (SmallDiagram.strandChord c 2)
    set st := TangleSpace.stack ℚ lineKinds lineKinds_free
    set T : ℕ → ℕ → M := fun i j => TangleSpace.splitMap lineKinds_ne
      (β.compl₁₂ (st (chordDividedPower c i)) (st (chordDividedPower c j))) y
    have hst : ∀ i, (st D).comp (st (chordDividedPower c i)) =
        ((i + 1 : ℕ) : ℚ) • st (chordDividedPower c (i + 1)) := fun i => LinearMap.ext fun z => by
      rw [LinearMap.comp_apply, LinearMap.smul_apply, ← TangleSpace.stack_assoc,
        stack_chordDividedPower, map_smul, LinearMap.smul_apply]
    have hsm : ∀ (r : ℚ) (γ : TangleSpace ℚ lineKinds →ₗ[ℚ] TangleSpace ℚ lineKinds →ₗ[ℚ] M),
        TangleSpace.splitMap lineKinds_ne (r • γ) y =
          r • TangleSpace.splitMap lineKinds_ne γ y := fun r γ => by
      have h := TangleSpace.map_splitMap lineKinds_ne γ (r • LinearMap.id) y
      rw [LinearMap.smul_apply, LinearMap.id_apply] at h
      rw [h]
      exact congrArg (fun b => TangleSpace.splitMap lineKinds_ne b y)
        (LinearMap.ext₂ fun a b => rfl)
    have hne : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr n.succ_ne_zero
    refine (smul_right_injective M hne) ?_
    have h1 : ((n + 1 : ℕ) : ℚ) • TangleSpace.splitMap lineKinds_ne β
        (st (chordDividedPower c (n + 1)) y) =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, (((p.1 + 1 : ℕ) : ℚ) • T (p.1 + 1) p.2 +
          ((p.2 + 1 : ℕ) : ℚ) • T p.1 (p.2 + 1)) := by
      rw [← map_smul, ← LinearMap.smul_apply, ← map_smul, ← stack_chordDividedPower,
        TangleSpace.stack_assoc, splitMap_stack_of_connected lineKinds_free lineKinds_ne β
          (TangleSpace.connected_strandChord c 2), splitMap_stack_chordDividedPower c n,
        splitMap_stack_chordDividedPower c n, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← hsm, ← hsm]
      refine congrArg₂ (· + ·) ?_ ?_ <;>
        refine congrArg (fun b => TangleSpace.splitMap lineKinds_ne b y)
          (LinearMap.ext₂ fun a b => ?_)
      · simp only [LinearMap.compl₁₂_apply, LinearMap.id_apply, LinearMap.smul_apply]
        rw [← LinearMap.comp_apply (f := st D), hst, LinearMap.smul_apply, map_smul,
          LinearMap.smul_apply]
      · simp only [LinearMap.compl₁₂_apply, LinearMap.id_apply, LinearMap.smul_apply]
        rw [← LinearMap.comp_apply (f := st D), hst, LinearMap.smul_apply, map_smul]
    refine h1.trans ?_
    change _ = ((n + 1 : ℕ) : ℚ) • _
    have h2 : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal (n + 1), ((n + 1 : ℕ) : ℚ) • T p.1 p.2 =
        (p.1 : ℚ) • T p.1 p.2 + (p.2 : ℚ) • T p.1 p.2 := fun p hp => by
      rw [← add_smul, ← Nat.cast_add, Finset.HasAntidiagonal.mem_antidiagonal.mp hp]
    rw [Finset.smul_sum, Finset.sum_congr rfl h2, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ' (n := n)]
    simp [T]

/-- The product of the two exponentials in divided powers. -/
theorem lineExponential_eq_sum (n : ℕ) :
    lineExponential n = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
    TangleSpace.stack ℚ lineKinds lineKinds_free (chordDividedPower 0 p.1)
      (chordDividedPower 1 p.2) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun i j =>
    TangleSpace.stack ℚ lineKinds lineKinds_free (chordDividedPower 0 i) (chordDividedPower 1 j),
    lineExponential]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [chordDividedPower, map_smul, LinearMap.smul_apply, smul_smul, Nat.cast_mul, mul_inv]
  rw [mul_comm]

/-- **The series `λ(x, y; r)` is group-like.** -/
theorem isGroupLike_bchOpen : JacobiSeries.IsGroupLike bchOpen := by
  classical
  have h0 : GradedCompletion.component _ 0 bchOpen = 1 := by
    rw [bchOpen, component_ofOpenSeries]
    change ofOpenSpace _
      (GradedCompletion.component (TangleSpace.degreePart ℚ (colourKinds 3)) 0 bchSeries) = 1
    rw [BCHLowDegree.component_zero, show (1 : TangleSpace ℚ (colourKinds 3)) =
      TangleSpace.of ℚ _ (TangleDiagram.empty _) from rfl]
    erw [ofOpenSpace_of]
    have : IsEmpty (TangleDiagram.empty (Colour 3)).V := inferInstanceAs (IsEmpty Empty)
    have : IsEmpty (TangleDiagram.empty (Colour 3)).L := inferInstanceAs (IsEmpty Empty)
    exact SmallPairings.of_eq_one _ _
  refine isGroupLike_ofOpenSeries _ h0 fun d => ?_
  have hcomp : ∀ n, GradedCompletion.component (TangleSpace.degreePart ℚ (colourKinds 3)) n
      bchSeries = lineEquiv.symm (lineExponential n) := fun n => by
    rw [bchSeries, GradedCompletion.component_mk]
  have hl : lineEquiv.toLinearMap = TangleSpace.symmetrizationAlong ℚ [2] (colourKinds 3)
      lineKinds (List.nodup_singleton _)
      (fun s hs => by
        obtain rfl := List.mem_singleton.1 hs
        exact ⟨rfl, Function.update_self _ _ _⟩)
      (fun t ht => Function.update_of_ne (fun e => ht (by simp [e])) _ _) :=
    symmetrization_eq_symmetrizationAlong _ _ _
  refine Eq.trans ?_ (Eq.trans (coproduct_ofOpenSpace_symm lineEquiv lineKinds_ne hl
    (lineExponential d)) ?_)
  · exact congrArg (fun u => DiagramSpace.coproduct ℚ _ (ofOpenSpace _ u)) (hcomp d)
  have hpow : ∀ (c : Colour 3) n {γ : TangleSpace ℚ lineKinds →ₗ[ℚ]
      TangleSpace ℚ lineKinds →ₗ[ℚ] DiagramSpace ℚ (Colour 3 ⊕ Colour 3)},
      TangleSpace.splitMap lineKinds_ne γ (chordDividedPower c n) =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
          γ (chordDividedPower c p.1) (chordDividedPower c p.2) := by
    intro c n γ
    conv_lhs => rw [← TangleSpace.stack_empty_right ℚ lineKinds lineKinds_free
      (chordDividedPower c n),
      splitMap_stack_chordDividedPower]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [TangleSpace.splitMap_of, TangleDiagram.splitSum_empty, LinearMap.compl₁₂_apply,
      TangleSpace.stack_empty_right, TangleSpace.stack_empty_right]
  rw [lineExponential_eq_sum, map_sum]
  refine Eq.trans ?_ (Finset.sum_congr rfl fun p _ => congrArg₂
    (fun u v => copiesProduct (Colour 3) u v) (hcomp p.1).symm (hcomp p.2).symm)
  simp only [splitMap_stack_chordDividedPower, hpow, LinearMap.compl₁₂_apply,
    LinearEquiv.coe_coe, lineExponential_eq_sum, map_sum]
  refine Eq.trans ?_ (Finset.sum_congr rfl fun p _ => ((LinearMap.map_sum₂ _ _ _ _).trans
    (Finset.sum_congr rfl fun i _ => map_sum _ _ _)).symm)
  simp only [Finset.sum_sigma']
  refine Finset.sum_nbij' (fun q => ⟨(q.2.1.1 + q.2.2.1, q.2.1.2 + q.2.2.2),
      ⟨(q.2.1.1, q.2.2.1), (q.2.1.2, q.2.2.2)⟩⟩)
    (fun q => ⟨(q.2.1.1 + q.2.2.1, q.2.1.2 + q.2.2.2),
      ⟨(q.2.1.1, q.2.2.1), (q.2.1.2, q.2.2.2)⟩⟩) ?_ ?_ ?_ ?_ fun q _ => rfl
  all_goals
    rintro ⟨⟨a, b⟩, ⟨i, j⟩, ⟨i', j'⟩⟩ hq
    simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at hq ⊢
    obtain ⟨h, rfl, rfl⟩ := hq
    first | exact ⟨by omega, trivial, trivial⟩ | rfl

end FiniteTypeFoundations

end
