/-
The values of slot caps.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Value.FirstDifference
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Value.SlotDiagram
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.CircleFreeValue
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.ValueGroupLike

/-!
# The values of slot caps

The value of the slot cap of a pure braid in the term `k` of the lower central series differs
from the one of the trivial cap first in internal degree `k`.  There the difference has degree
`k + 1` and is the class of the braid at the chords, read without the orders of the legs, times
`(-1) ^ k`.

## Main results

* `FiniteTypeFoundations.component_slotBraid`: the lowest term of the braid of a slot cap.
* `FiniteTypeFoundations.IsSurgeryValue.iDegreePart_sub`: the first difference of two values.
* `FiniteTypeFoundations.IsSlotCap.surgeryValue_sub`: the surgery values.
* `FiniteTypeFoundations.IsSlotCap.value_sub`: the normalised values.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi StrandChord Braid
open StrandChord.CompletedChordAlgebra (glue)

/-- A series without struts is its part without struts. -/
theorem JacobiSeries.yPart_eq_self {C : Type} {x : JacobiSeries ℚ C}
    (hx : x ∈ JacobiSeries.substantial ℚ Set.univ) : JacobiSeries.yPart ℚ C x = x := by
  refine GradedCompletion.ext fun d => ?_
  rw [JacobiSeries.yPart, GradedCompletion.component_mapL]
  have h := JacobiSeries.mem_substantial.mp hx d
  generalize GradedCompletion.component _ d x = u at h
  induction h using Submodule.span_induction with
  | zero => rw [map_zero]
  | add a b _ _ ha hb => rw [map_add, ha, hb]
  | smul r a _ ha => rw [map_smul, ha]
  | mem a ha =>
    obtain ⟨p, q, G, col, hG, rfl⟩ := ha
    classical
    rw [DiagramSpace.keep_of, if_pos hG]

/-- The part with `n` vertices of a term of a series is that of the term of its open series. -/
theorem keep_ofOpenSpace_canonicalLift {X : Type} [Fintype X] [DecidableEq X] (n d : ℕ)
    (a : CompletedChordAlgebra ℚ X) :
    DiagramSpace.keep ℚ (DiagramSpace.vertexCount_stable n)
        (ofOpenSpace X ((canonicalLift a).1 d)) =
      openVertexPart X n (GradedCompletion.component (ChordAlgebra.degreePart ℚ X) d a) := by
  rw [openVertexPart, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply]
  exact congrArg (fun w => DiagramSpace.keep ℚ _ (ofOpenSpace X (intervalEquiv.symm w)))
    (completedChordsToJacobi_apply ℚ (fun _ => false) a d)

variable {m k : ℕ} {Φ : CompletedChordAlgebra ℚ (Fin 3)}

/-- The braid of a slot cap. -/
abbrev slotBraid (c : ↥(PureBraidGroup m)) : ↥(PureBraidGroup (2 * m)) :=
  pureConj (slabBraid (2 * m) (gatherLegs m))⁻¹ (PureBraidGroup.inclLE (by omega) c)

/-- **The lowest term of the braid of a slot cap** is that of the braid on the left legs. -/
theorem component_slotBraid (hΦ : IsAssociator ℚ Φ) {c : ↥(PureBraidGroup m)}
    (hc : c ∈ pureLCS m k) :
    ((strandsValue hΦ (2 * m) (slotBraid c) : CompletedChordAlgebra ℚ (Fin (2 * m))) - 1 ∈
        GradedCompletion.degreeGE (ChordAlgebra.degreePart ℚ (Fin (2 * m))) (k + 1)) ∧
      GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin (2 * m))) (k + 1)
          ((strandsValue hΦ (2 * m) (slotBraid c) : CompletedChordAlgebra ℚ (Fin (2 * m))) - 1) ∈
        chordVertexSpan (Fin (2 * m)) k ∧
      openVertexPart (Fin (2 * m)) k
          (GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin (2 * m))) (k + 1)
            ((strandsValue hΦ (2 * m) (slotBraid c) :
              CompletedChordAlgebra ℚ (Fin (2 * m))) - 1)) =
        DiagramSpace.recolour ℚ (fun a : Fin m => (⟨2 * a, by omega⟩ : Fin (2 * m)))
          (openVertexPart (Fin m) k (chordMap m (infinitesimalClass ℚ k c))) := by
  have hincl : PureBraidGroup.inclLE (show m ≤ 2 * m by omega) c ∈ pureLCS (2 * m) k :=
    Subgroup.lowerCentralSeries_mono k le_top
      (Subgroup.map_lowerCentralSeries (S := (⊤ : Subgroup ↥(PureBraidGroup m)))
        (PureBraidGroup.inclLE (show m ≤ 2 * m by omega)) k ▸ Subgroup.mem_map_of_mem _ hc)
  obtain ⟨hge, hcomp⟩ := component_strandsValue_conj hΦ (slabBraid (2 * m) (gatherLegs m))⁻¹ hincl
  set σ := Braid.BraidGroup.toPerm (2 * m) (slabBraid (2 * m) (gatherLegs m))⁻¹ with hσ
  set y := GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin m)) (k + 1)
    ((strandsValue hΦ m c : CompletedChordAlgebra ℚ (Fin m)) - 1) with hy
  have hmem : y ∈ chordVertexSpan (Fin m) k :=
    mem_chordVertexFilter.mp (sub_one_mem_chordVertexFilter (strandsValue hΦ m) k hc) (k + 1)
  have hpull : GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin (2 * m))) (k + 1)
      ((strandsValue hΦ (2 * m) (PureBraidGroup.inclLE (show m ≤ 2 * m by omega) c) :
        CompletedChordAlgebra ℚ (Fin (2 * m))) - 1) =
      ChordAlgebra.pull ℚ (firstStrands (2 * m) m) y := by
    rw [strandsValue_inclLE hΦ (show m ≤ 2 * m by omega)]
    show GradedCompletion.component _ (k + 1)
      (CompletedChordAlgebra.pull ℚ (firstStrands (2 * m) m) _ - 1) = _
    rw [← map_one (CompletedChordAlgebra.pull ℚ (firstStrands (2 * m) m)), ← map_sub,
      CompletedChordAlgebra.component_pull]
  obtain ⟨h1, h2⟩ := openVertexPart_pull (Fin.castLE_injective (show m ≤ 2 * m by omega))
    (f := firstStrands (2 * m) m) (fun x a => by
      unfold firstStrands
      split_ifs with h
      · simp [Fin.ext_iff, eq_comm]
      · simp only [false_iff, Fin.ext_iff, Fin.val_castLE]
        have := a.2
        omega) hmem
  obtain ⟨h3, h4⟩ := openVertexPart_pull (e := σ) σ.injective
    (f := fun x => some (σ.symm x)) (fun x a => by
      rw [Option.some_inj, Equiv.symm_apply_eq, eq_comm]) h1
  rw [hpull] at hcomp
  refine ⟨hge, ?_, ?_⟩
  · exact hcomp ▸ h3
  · rw [hcomp, h4, h2, DiagramSpace.recolour_recolour_apply, hy,
      component_strandsValue_eq_chordMap hΦ k c hc]
    exact congrArg (fun e => DiagramSpace.recolour ℚ e _)
      (funext fun a => toPerm_slabBraid_gatherLegs a)

/-- The lowest term of a deep series between two units with constant term `1`. -/
theorem component_glue_conj {X : Type} [DecidableEq X] (r : X → Bool)
    (C : (CompletedChordAlgebra ℚ X)ˣ)
    (hC : GradedCompletion.component (ChordAlgebra.degreePart ℚ X) 0
      (C : CompletedChordAlgebra ℚ X) = 1) {n : ℕ} {P : CompletedChordAlgebra ℚ X}
    (hP : P ∈ GradedCompletion.degreeGE (ChordAlgebra.degreePart ℚ X) n) :
    glue ℚ (fun a : X => (a, 0)) r ((C : CompletedChordAlgebra ℚ X) * P *
        (C⁻¹ : (CompletedChordAlgebra ℚ X)ˣ)) ∈
      GradedCompletion.degreeGE (ChordAlgebra.degreePart ℚ X) n ∧
    GradedCompletion.component (ChordAlgebra.degreePart ℚ X) n
        (glue ℚ (fun a : X => (a, 0)) r ((C : CompletedChordAlgebra ℚ X) * P *
          (C⁻¹ : (CompletedChordAlgebra ℚ X)ˣ))) =
      ChordAlgebra.glue ℚ (fun a : X => (a, 0)) r
        (GradedCompletion.component (ChordAlgebra.degreePart ℚ X) n P) := by
  refine ⟨GradedCompletion.mem_degreeGE.mpr fun d hd => ?_, ?_⟩
  · rw [CompletedChordAlgebra.component_glue, GradedCompletion.component_mul,
      Finset.sum_eq_zero, map_zero]
    intro q hq
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
    rw [GradedCompletion.component_mul, Finset.sum_eq_zero, zero_mul]
    intro s hs
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hs
    rw [GradedCompletion.mem_degreeGE.mp hP s.2 (by omega), mul_zero]
  · rw [CompletedChordAlgebra.component_glue,
      GradedCompletion.component_mul_mul_of_component_zero hC
        (GradedCompletion.component_zero_of_mul_eq_one C.mul_inv hC) hP]

/-- The upper parts of the diagrams of a slot cap and of the trivial one. -/
theorem slotBraid_upper_sub (hΦ : IsAssociator ℚ Φ) {c : ↥(PureBraidGroup m)}
    (hc : c ∈ pureLCS m k) (C : (CompletedChordAlgebra ℚ (Fin (2 * m)))ˣ)
    (hC : GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin (2 * m))) 0
      (C : CompletedChordAlgebra ℚ (Fin (2 * m))) = 1)
    {a a₁ : CompletedChordAlgebra ℚ (Fin (2 * m))}
    (ha : a = glue ℚ (fun x : Fin (2 * m) => (x, 0))
      (fun x : Fin (2 * m) => (pairSigns m).getD (x : ℕ) true)
      ((C * strandsValue hΦ (2 * m) (slotBraid c) * C⁻¹ :
        (CompletedChordAlgebra ℚ (Fin (2 * m)))ˣ) : CompletedChordAlgebra ℚ (Fin (2 * m))))
    (ha₁ : a₁ = glue ℚ (fun x : Fin (2 * m) => (x, 0))
      (fun x : Fin (2 * m) => (pairSigns m).getD (x : ℕ) true)
      ((C * strandsValue hΦ (2 * m) (slotBraid 1) * C⁻¹ :
        (CompletedChordAlgebra ℚ (Fin (2 * m)))ˣ) : CompletedChordAlgebra ℚ (Fin (2 * m)))) :
    a - a₁ ∈ GradedCompletion.degreeGE (ChordAlgebra.degreePart ℚ (Fin (2 * m))) (k + 1) ∧
      GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin (2 * m))) (k + 1) (a - a₁) ∈
        chordVertexSpan (Fin (2 * m)) k ∧
      openVertexPart (Fin (2 * m)) k
          (GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin (2 * m))) (k + 1)
            (a - a₁)) =
        (-1 : ℚ) ^ k • DiagramSpace.recolour ℚ
          (fun x : Fin m => (⟨2 * x, by omega⟩ : Fin (2 * m)))
          (openVertexPart (Fin m) k (chordMap m (infinitesimalClass ℚ k c))) := by
  obtain ⟨hge, hspan, hpart⟩ := component_slotBraid hΦ hc
  have hone : slotBraid (1 : ↥(PureBraidGroup m)) = 1 := Subtype.ext (by simp [pureConj])
  have hsub : a - a₁ = glue ℚ (fun x : Fin (2 * m) => (x, 0))
      (fun x : Fin (2 * m) => (pairSigns m).getD (x : ℕ) true)
      ((C : CompletedChordAlgebra ℚ (Fin (2 * m))) *
        ((strandsValue hΦ (2 * m) (slotBraid c) : CompletedChordAlgebra ℚ (Fin (2 * m))) - 1) *
        (C⁻¹ : (CompletedChordAlgebra ℚ (Fin (2 * m)))ˣ)) := by
    rw [ha, ha₁, ← map_sub, hone, map_one, mul_sub, sub_mul, mul_one, mul_one]
    simp only [Units.val_mul, Units.mul_inv]
  obtain ⟨h1, h2⟩ := component_glue_conj
    (fun x : Fin (2 * m) => (pairSigns m).getD (x : ℕ) true) C hC hge
  rw [← hsub] at h1 h2
  refine ⟨h1, h2 ▸ turn_mem_chordVertexSpan _ hspan, ?_⟩
  rw [h2, openVertexPart_turn _ hspan, hpart, ← component_strandsValue_eq_chordMap hΦ k c hc,
    ← keep_ofOpenSpace_canonicalLift]
  exact mix_turnColours_recolour _ (fun x => getD_pairSigns x)
    (component_ofOpenSeries
      (canonicalLift ((strandsValue hΦ m c : CompletedChordAlgebra ℚ (Fin m)) - 1)) (k + 1) ▸
      GradedCompletion.component_mem (k + 1) _)

/-- **The first difference of two surgery values without circles**, from that of the diagrams. -/
theorem IsSurgeryValue.iDegreePart_sub (hA : IsAssociator ℚ Φ) (hΦ : IsGroupLike Φ) (hk : 1 ≤ k)
    {D D₁ : QTangleDecomposition (ArcIndex m 0 ⊕ Fin 0)} (hc : D.closed = Sum.isRight)
    (hc₁ : D₁.closed = Sum.isRight) {u u₁ : TsA ℚ m 0} {Lk Lk₁ : Matrix (Fin 0) (Fin 0) ℤ}
    (hu : IsSurgeryValue Φ D Lk u.1) (hu₁ : IsSurgeryValue Φ D₁ Lk₁ u₁.1)
    {Q : DiagramSpace ℚ (ArcIndex m 0 ⊕ Fin 0)}
    (hlow : ∀ d ≤ k,
      (canonicalLift (D.withNu Φ fun x => D.numMinima x + if Sum.isRight x then 1 else 0)).1 d =
        (canonicalLift
          (D₁.withNu Φ fun x => D₁.numMinima x + if Sum.isRight x then 1 else 0)).1 d)
    (hpart : ∀ j ≤ k, openVertexPart (ArcIndex m 0 ⊕ Fin 0) j
        (GradedCompletion.component _ (k + 1)
            (D.withNu Φ fun x => D.numMinima x + if Sum.isRight x then 1 else 0) -
          GradedCompletion.component _ (k + 1)
            (D₁.withNu Φ fun x => D₁.numMinima x + if Sum.isRight x then 1 else 0)) =
      if j = k then Q else 0) :
    u.1 - u₁.1 ∈ JacobiSeries.iFilter ℚ _ k ∧
      ∀ n, GradedCompletion.component _ n (JacobiSeries.iDegreePart ℚ _ k (u.1 - u₁.1)) =
        if n = k + 1 then DiagramSpace.recolour ℚ (Sum.elim id Fin.elim0) Q else 0 := by
  have huniv : ∀ v : TsA ℚ m 0, v.1 ∈ JacobiSeries.substantial ℚ Set.univ := fun v => by
    have hT : (Set.range Sum.inl : Set (Fin m ⊕ Fin 0)) = Set.univ :=
      Set.eq_univ_of_forall fun x => by
        rcases x with x | x
        exacts [⟨x, rfl⟩, x.elim0]
    exact hT ▸ v.2
  obtain ⟨y, hy, hy1, hexp⟩ := (isGroupLike_of_isSurgeryValue hA hΦ hc hu).exists_connected
  obtain ⟨y₁, hy₁, hy₁1, hexp₁⟩ :=
    (isGroupLike_of_isSurgeryValue hA hΦ hc₁ hu₁).exists_connected
  rw [JacobiSeries.yPart_eq_self (huniv u)] at hexp
  rw [JacobiSeries.yPart_eq_self (huniv u₁)] at hexp₁
  have hkeep : ∀ j ≤ k, DiagramSpace.keep ℚ (DiagramSpace.vertexCount_stable j)
      (GradedCompletion.component _ (k + 1) (u.1 - u₁.1)) =
        DiagramSpace.recolour ℚ (Sum.elim id Fin.elim0) (if j = k then Q else 0) := by
    intro j hj
    rw [← hpart j hj, IsSurgeryValue.eq_openSeries hc hu, IsSurgeryValue.eq_openSeries hc₁ hu₁]
    simp only [JacobiSeries.recolour, GradedCompletion.component_map, component_ofOpenSeries,
      map_sub, keep_vertexCount_recolour, keep_ofOpenSpace_canonicalLift]
  obtain ⟨hfil, hparts⟩ := JacobiSeries.iDegreePart_exp_sub_exp hk hy hy₁ hy1 hy₁1
    (fun d hd => by
      rw [← hexp, ← hexp₁, IsSurgeryValue.eq_openSeries hc hu,
        IsSurgeryValue.eq_openSeries hc₁ hu₁]
      simp only [JacobiSeries.recolour, GradedCompletion.component_map, component_ofOpenSeries]
      rw [hlow d hd])
    (fun j hj => by rw [← hexp, ← hexp₁, hkeep j hj.le, if_neg hj.ne, map_zero])
  rw [← hexp, ← hexp₁] at hfil hparts
  refine ⟨hfil, fun n => (hparts n).trans (if_congr Iff.rfl ?_ rfl)⟩
  rw [hkeep k le_rfl, if_pos rfl]

variable {w : NonAssocWord Unit}

/-- **The surgery values of slot caps**: the first difference from the trivial cap. -/
theorem IsSlotCap.surgeryValue_sub [NeZero (2 * m)] (hA : IsAssociator ℚ Φ) (hΦ : IsGroupLike Φ)
    (hk : 1 ≤ k) (hw : w.length = m) {c : ↥(PureBraidGroup m)} (hc : c ∈ pureLCS m k)
    {X X₁ : LagrangianClass m 0} (hX : IsSlotCap (c : BraidGroup m) X) (hX₁ : IsSlotCap 1 X₁) :
    ∃ (D D₁ : QTangleDecomposition (ArcIndex m 0 ⊕ Fin 0)) (S S₁ : FramedTangleB (m + 0) 0),
      (D.Presents (presentationComponents m 0 0) S ∧ IsPresentedClass S X.1 ∧
        D.top = bulletWord w ∧ D.bottom = 1) ∧
      (D₁.Presents (presentationComponents m 0 0) S₁ ∧ IsPresentedClass S₁ X₁.1 ∧
        D₁.top = bulletWord w ∧ D₁.bottom = 1) ∧
      ∀ (u u₁ : TsA ℚ m 0) (Lk Lk₁ : Matrix (Fin 0) (Fin 0) ℤ),
        IsSurgeryValue Φ D Lk u.1 → IsSurgeryValue Φ D₁ Lk₁ u₁.1 →
        u.1 - u₁.1 ∈ JacobiSeries.iFilter ℚ _ k ∧
          ∀ n, GradedCompletion.component _ n
              (JacobiSeries.iDegreePart ℚ _ k (u.1 - u₁.1)) =
            if n = k + 1 then (-1 : ℚ) ^ k • DiagramSpace.recolour ℚ Sum.inl
              (openVertexPart (Fin m) k (chordMap m (infinitesimalClass ℚ k c))) else 0 := by
  classical
  obtain ⟨nB, B, hB, hBt, hBb⟩ := exists_slabWord_eq (t := bulletWord w) (b := 1)
    (W := cupSlabs m) (by rw [boundarySigns_bulletWord_eq hw]; exact isPath_cupSlabs m)
  obtain ⟨A, D, cD, S, hst, hD, hcl, hDt, hDb, hcD, hplD, hAp, hAv⟩ :=
    hX.exists_diagram hw hA B hB hBt hBb
  obtain ⟨A₁, D₁, cD₁, S₁, hst₁, hD₁, hcl₁, hD₁t, hD₁b, hcD₁, hplD₁, hA₁p, hA₁v⟩ :=
    IsSlotCap.exists_diagram hw hA (c := 1) (by simpa using hX₁) B hB hBt hBb
  refine ⟨D, D₁, S, S₁, ⟨hD, hcl, hDt, hDb⟩, ⟨hD₁, hcl₁, hD₁t, hD₁b⟩, ?_⟩
  intro u u₁ Lk Lk₁ hu hu₁
  have hmatch : A.IsMatching A₁ (Equiv.refl _) :=
    ⟨fun y => (hAp y).1.trans (hA₁p y).1.symm, fun y _ => (hAp y).2.1.trans (hA₁p y).2.1.symm,
      fun y _ => (hAp y).2.2.trans (hA₁p y).2.2.symm⟩
  have he : ∀ x, D₁.entryPlace x = D.entryPlace x := by
    rintro (a | a)
    · exact (hplD₁ a).1.trans (hplD a).1.symm
    · exact a.elim0
  have hn : ∀ x, (D.numMinima x + if Sum.isRight x then 1 else 0) =
      ((cD x).map (Sum.elim A.numMinima B.numMinima)).sum := by
    rintro (a | a)
    · simpa using hst.toIsStack.numMinima_eq (Sum.inl a)
    · exact a.elim0
  have hn₁ : ∀ x, (D₁.numMinima x + if Sum.isRight x then 1 else 0) =
      ((cD₁ x).map (Sum.elim A₁.numMinima B.numMinima)).sum := by
    rintro (a | a)
    · simpa using hst₁.toIsStack.numMinima_eq (Sum.inl a)
    · exact a.elim0
  obtain ⟨hdeep, hspan, hup⟩ := slotBraid_upper_sub hA hc (wordComb hA (2 * m) (bulletWord w))
    (component_zero_wordComb hA _) hAv hA₁v
  let o : Fin (2 * m) → ArcIndex m 0 ⊕ Fin 0 := fun y =>
    (hst.joining.toIsCutting.cover (Sum.inl y)).choose
  have ho : ∀ x y, Sum.inl y ∈ cD x → o y = x := fun x y hy => by
    by_contra hne
    exact hst.joining.toIsCutting.disjoint _ _ hne
      (hst.joining.toIsCutting.cover (Sum.inl y)).choose_spec hy
  have hoe : ∀ a : Fin m, o ⟨2 * a, by omega⟩ = Sum.inl (Sum.inl a) := fun a => by
    refine ho _ _ ?_
    obtain ⟨hs, -⟩ := hst.linkage.arc _ (hcD (Sum.inl (Sum.inl a)))
    have hh := (hst.entry _ (hcD (Sum.inl (Sum.inl a)))).symm.trans (hplD (Sum.inl a)).1
    have hmem := List.head_mem (hst.linkage.ne_nil (Sum.inl (Sum.inl a)))
    generalize (cD (Sum.inl (Sum.inl a))).head _ = t at hs hh hmem
    rw [show endPlace (g := m) (f := 0) (Sum.inl a) false = (true, 2 * (a : ℕ)) by
      simp [endPlace, pairRank_eq]] at hh
    rcases t with y | z
    · have hy : y = ⟨2 * a, by omega⟩ := by
        refine A.eq_of_entryPlace_eq hs.1 (hAp _).1 ?_
        rw [(hAp ⟨2 * a, by omega⟩).2.1]
        exact (show A.entryPlace y = _ from hh).trans (Prod.ext (getD_pairSigns a).symm rfl)
      exact hy ▸ hmem
    · exact absurd (hs.2.symm.trans (congrArg Prod.fst hh)) (by simp)
  have hB0 := LMOExamples.component_zero_withNu B Φ hΦ.component_zero B.numMinima
  obtain ⟨hfil, hparts⟩ := IsSurgeryValue.iDegreePart_sub hA hΦ hk (closed_of_presents hD)
    (closed_of_presents hD₁) hu hu₁
    (fun d hd => hst.lift_eq hst₁ hmatch hcD hcD₁ he hn hn₁ hdeep hd)
    (fun j hj => hst.openVertexPart_sub hst₁ hmatch hcD hcD₁ he hn hn₁ hdeep hB0 hspan o ho hj)
  refine ⟨hfil, fun n => (hparts n).trans (if_congr Iff.rfl ?_ rfl)⟩
  rw [hup, map_smul, map_smul, DiagramSpace.recolour_recolour_apply,
    DiagramSpace.recolour_recolour_apply]
  refine congrArg (fun e => (-1 : ℚ) ^ k • DiagramSpace.recolour ℚ e _) (funext fun a => ?_)
  simp [hoe]

/-- **The values of slot caps**: the first difference from the value of the trivial cap. -/
theorem IsSlotCap.value_sub [NeZero (2 * m)] (hA : IsAssociator ℚ Φ) (hΦ : IsGroupLike Φ)
    (hlink : ReadsLinking Φ)
    (huniq : ∀ {g f : ℕ} {w v : NonAssocWord Unit}, w.length = g → v.length = f →
      ∀ (c : LagrangianClass g f) (z z' : TsA ℚ g f),
        IsLMOValue Φ w v c.1 z → IsLMOValue Φ w v c.1 z' → z = z')
    (hk : 1 ≤ k) (hw : w.length = m) {c : ↥(PureBraidGroup m)} (hc : c ∈ pureLCS m k)
    {X X₁ : LagrangianClass m 0} (hX : IsSlotCap (c : BraidGroup m) X) (hX₁ : IsSlotCap 1 X₁)
    {z z₁ : TsA ℚ m 0} (hz : IsLMOValue Φ w 1 X.1 z) (hz₁ : IsLMOValue Φ w 1 X₁.1 z₁) :
    z.1 - z₁.1 ∈ JacobiSeries.iFilter ℚ _ k ∧
      ∀ n, GradedCompletion.component _ n (JacobiSeries.iDegreePart ℚ _ k (z.1 - z₁.1)) =
        if n = k + 1 then (-1 : ℚ) ^ k • DiagramSpace.recolour ℚ Sum.inl
          (openVertexPart (Fin m) k (chordMap m (infinitesimalClass ℚ k c))) else 0 := by
  obtain ⟨D, D₁, S, S₁, hD, hD₁, hdiff⟩ := IsSlotCap.surgeryValue_sub hA hΦ hk hw hc hX hX₁
  let t : TsA ℚ m m := ⟨_, TKernel.tGenus_mem_topSubstantial
    (TKernel.isGaussianAlong_claspSeries hA hΦ) m⟩
  have hval : ∀ (a : LagrangianClass m 0) (E : QTangleDecomposition (ArcIndex m 0 ⊕ Fin 0))
      (R : FramedTangleB (m + 0) 0), (E.Presents (presentationComponents m 0 0) R ∧
        IsPresentedClass R a.1 ∧ E.top = bulletWord w ∧ E.bottom = 1) →
      ∃ u : TsA ℚ m 0, IsSurgeryValue Φ E 0 u.1 ∧ IsLMOValue Φ w 1 a.1 (TsA.comp u t) := by
    rintro a E R ⟨hR, ⟨T, M, hRT, hTM, hMa⟩, htop, hbot⟩
    obtain ⟨M', hM'a, hM'⟩ := a.2
    have hTM' := hTM.of_equivalent (Cobordism.equivalent_of_mk_eq (hMa.trans hM'a.symm))
    have hcube := hTM'.isHomologyCube hM'
    have hLk : IsCircleLinkingMatrix R 0 := ⟨1, one_pos, fun _ _ i => i.elim0⟩
    obtain ⟨u, hu⟩ := exists_value_presentation hΦ hlink hM' hcube hTM' hRT hLk
      Matrix.isSymm_zero hR (by rw [Matrix.det_isEmpty]; exact one_ne_zero)
    exact ⟨u, hu, ⟨hA, hΦ, hw, rfl, a.2⟩, M', u, t, hM'a,
      ⟨T, hTM', hcube, 0, R, 0, E, ⟨hcube, hRT⟩, hLk, hR, htop, hbot, hu⟩, rfl, rfl⟩
  obtain ⟨u, hu, hzu⟩ := hval X D S hD
  obtain ⟨u₁, hu₁, hzu₁⟩ := hval X₁ D₁ S₁ hD₁
  obtain rfl := huniq (w := w) (v := 1) hw rfl X z _ hz hzu
  obtain rfl := huniq (w := w) (v := 1) hw rfl X₁ z₁ _ hz₁ hzu₁
  obtain ⟨hfil, hparts⟩ := hdiff u u₁ 0 0 hu hu₁
  have hts : t.1 - (TsA.id ℚ m).1 ∈ JacobiSeries.iFilter ℚ _ 1 := by
    refine sub_mem_iFilter_one ?_
    rw [sPart_tGenus hA hΦ, ← expStruts_swapMatrix, sPart_expStruts]
  obtain ⟨q, hq⟩ : ∃ q, t = TsA.id ℚ m + q := ⟨t - TsA.id ℚ m, by abel⟩
  have hq' : q.1 ∈ JacobiSeries.iFilter ℚ _ 1 := by simpa [hq] using hts
  have hdq : (TsA.comp (u - u₁) q).1 ∈ JacobiSeries.iFilter ℚ (ArcIndex m 0) (k + 1) :=
    TsA.iFilter_comp (a := k) (b := 1) hfil hq'
  have hadd : TsA.comp (u - u₁) t + TsA.comp u₁ t = TsA.comp u t := by
    rw [← TsA.add_comp]
    exact congrArg (TsA.comp · t) (Subtype.ext (sub_add_cancel u.1 u₁.1))
  rw [sub_eq_of_eq_add ((congrArg Subtype.val hadd).symm.trans (Submodule.coe_add _ _)),
    hq, TsA.comp_add, TsA.comp_id, Submodule.coe_add, Submodule.coe_sub]
  refine ⟨add_mem hfil ?_, fun n => ?_⟩
  · simp only [JacobiSeries.iFilter, Submodule.mem_iInf, LinearMap.mem_ker, Finset.mem_range]
    exact fun j hj => JacobiSeries.iDegreePart_eq_zero (by omega) hdq
  · rw [map_add, JacobiSeries.iDegreePart_eq_zero (Nat.lt_succ_self k) hdq, add_zero, hparts]

end FiniteTypeFoundations

end
