/-
Curls on one strand among straight strands.
-/
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.BesideSame
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Curl

/-!
# Curls among straight strands

A diagram without levels consists of straight strands. Curls put on one of them, for any
bracketing of the points, give the value of the straight strands with the series of the curls
summed on that strand.

## Main results

* `FiniteTypeFoundations.QTangleDecomposition.exists_curlBlock`.
-/

noncomputable section

namespace FiniteTypeFoundations

open StrandChord Kontsevich
open StrandChord.CompletedChordAlgebra (pull glue)
open Relations (strand frame)
open Autonomous.WordCat (Slab)

/-- Curls with one more passive strand on the left. -/
theorem twistSlabs_addLeft (n : ℤ) (s : Bool) (L' L R : List Bool) :
    (TangleB.twistSlabs n s L R).map (Slab.addLeft L') = TangleB.twistSlabs n s (L' ++ L) R := by
  simp [TangleB.twistSlabs, List.map_flatten, TangleB.curlSlabs, Slab.addLeft]

/-- Curls with more passive strands on the right. -/
theorem twistSlabs_addRight (n : ℤ) (s : Bool) (L R R' : List Bool) :
    (TangleB.twistSlabs n s L R).map (Slab.addRight R') = TangleB.twistSlabs n s L (R ++ R') := by
  simp [TangleB.twistSlabs, List.map_flatten, TangleB.curlSlabs, Slab.addRight]

namespace QTangleDecomposition

variable {X Y : Type}

/-- A component of a diagram without levels is a straight strand. -/
theorem eq_singleton_of_levels_eq_nil (P : QTangleDecomposition X) (h : P.levels = []) (z : X) :
    P.closed z = false ∧ P.walk z = [(0, (P.entryPlace z).2)] := by
  have hp : ∀ s ∈ P.walk z, s.1 = 0 := fun s hs => by
    have := (mem_points_iff.mp ((P.walk_nodup z).2 s hs)).1
    rw [h] at this
    simpa using this
  have hn : ∀ s ∈ P.walk z, QTangle.next? P.top P.levels s = none := fun s hs => by
    simp [QTangle.next?, h, hp s hs]
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (P.walk_ne_nil z)
  obtain ⟨hc, -⟩ := P.eq_last_of_next?_none ha (hn a ha)
  have hm := (P.walk_arc z hc).2
  rw [List.map_congr_left hn] at hm
  have he : (P.entryPlace z).2 = ((P.walk z).headD (0, 0)).2 := rfl
  rw [he]
  refine ⟨hc, ?_⟩
  rcases hw : P.walk z with _ | ⟨⟨j, i⟩, l⟩
  · exact absurd hw (P.walk_ne_nil z)
  obtain rfl : j = 0 := hp (j, i) (by simp [hw])
  rw [hw] at hm
  rcases l with _ | ⟨b, l⟩
  · simp
  · simp at hm

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

section

variable {R : Type*} [CommRing R] [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}

/-- Straight strands have the value `1`. -/
theorem withNu_of_levels_eq_nil (P : QTangleDecomposition X) (h : P.levels = []) :
    P.withNu Φ P.numMinima = 1 := by
  have h0 : P.numMinima = fun _ => 0 := funext fun z => by
    simp [numMinima_eq_countP, h, cupPoints]
  have hc : P.compositeValue Φ = 1 := by
    have hl : List.ofFn (P.levelValue Φ) = [] :=
      List.eq_nil_of_length_eq_zero (by simp [h])
    show glue R P.piece (fun s => !P.isUp s.1) (List.ofFn (P.levelValue Φ)).prod = 1
    rw [hl, List.prod_nil, CompletedChordAlgebra.glue_one (piece_injective _)]
  rw [withNu, hc, h0, mul_one]
  simp [onComponent]

/-- Straight strands on one word have one value. -/
theorem sameValue_of_levels_eq_nil (P : QTangleDecomposition X) (P' : QTangleDecomposition Y)
    (h : P.levels = []) (h' : P'.levels = []) (ht : P.top = P'.top) : SameValue Φ P P' := by
  have hb : P.bottom = P'.bottom := by
    have e := P.joins
    have e' := P'.joins
    rw [h] at e
    rw [h'] at e'
    simp at e e'
    rw [e, e', ht]
  obtain ⟨π, hπ, -⟩ := exists_equiv_of_levels_eq P P' (h.trans h'.symm) ht
  refine ⟨ht, hb, π, hπ, fun d => ?_⟩
  simp only [integral]
  rw [withNu_of_levels_eq_nil P h, withNu_of_levels_eq_nil P' h',
    ← hπ.completedChordsToJacobi_glue, CompletedChordAlgebra.glue_one
      (fun x x' hx => π.symm.injective (Prod.mk.inj hx).1)]

end

variable {R : Type*} [Field R] [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}

/-- The series of `n` positive curls on the strand at the place `i` of straight strands. -/
def blockTwist (P : QTangleDecomposition X) (i n : ℕ) (z : X) :
    CompletedChordAlgebra R (Fin 1) :=
  if (P.entryPlace z).2 = i then frame true ^ n else 1

/-- **Curls among straight strands.** -/
theorem exists_curlBlock (hΦ : IsAssociator R Φ) (hG : IsGroupLike Φ) (w : NonAssocWord Bool) {i : ℕ} (hi : i < (Level.signList w).length)
    (n : ℕ) (P : QTangleDecomposition X) (h : P.levels = []) (ht : P.top = w) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y) (M : QTangleDecomposition Y),
      M.slabWord = TangleB.twistSlabs n ((boundarySigns w).getD i false)
        ((boundarySigns w).take i) ((boundarySigns w).drop (i + 1)) ∧
      TwistValue Φ (blockTwist P i n) P M := by
  have key : ∀ u : FreeMagma Bool, ∀ {Z : Type} [Fintype Z] [DecidableEq Z] (P : QTangleDecomposition Z),
      P.levels = [] → P.top = (u : NonAssocWord Bool) →
      ∀ i < (Level.signList (u : NonAssocWord Bool)).length,
        ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y) (M : QTangleDecomposition Y),
          M.slabWord = TangleB.twistSlabs n ((boundarySigns (u : NonAssocWord Bool)).getD i false)
            ((boundarySigns (u : NonAssocWord Bool)).take i)
            ((boundarySigns (u : NonAssocWord Bool)).drop (i + 1)) ∧
          TwistValue Φ (blockTwist P i n) P M := by
    intro u
    induction u using FreeMagma.recOnMul with
    | ih1 x =>
      intro Z _ _ P h ht i hi
      have hs : Level.signList ((FreeMagma.of x : FreeMagma Bool) : NonAssocWord Bool) = [x] := rfl
      rw [hs] at hi
      obtain rfl : i = 0 := by simpa using hi
      obtain ⟨m, K, hK, hv⟩ := exists_curls hΦ hG x n
      refine ⟨Fin m, inferInstance, inferInstance, K, by rw [hK]; rfl, ?_⟩
      obtain ⟨π, hπ, hv'⟩ := (sameValue_of_levels_eq_nil P (strand x) h rfl ht).trans_twistValue hv
      convert hv' using 1
      funext z
      have he := hπ.symm.entry z (eq_singleton_of_levels_eq_nil P h z).1
      rw [entryPlace_strand] at he
      simp [blockTwist, ← he]
    | ih2 u v ihu ihv =>
      intro Z _ _ P h ht i hi
      rw [WithOne.coe_mul] at ht hi ⊢
      rw [Level.signList_mul, List.length_append] at hi
      obtain ⟨a, A, hAl, hAt, hAb⟩ :=
        exists_of_levels (u : NonAssocWord Bool) u [] rfl
      obtain ⟨b, B, hBl, hBt, hBb⟩ :=
        exists_of_levels (v : NonAssocWord Bool) v [] rfl
      obtain ⟨N, hN⟩ := exists_isBeside A B
      have hNl : N.levels = [] := by simp [hN.levels, besideLevels, hAl, hBl]
      have hPN : SameValue Φ P N :=
        sameValue_of_levels_eq_nil P N h hNl (by rw [ht, hN.top, hAt, hBt])
      have hsig : (boundarySigns (u : NonAssocWord Bool)).length =
          (Level.signList (u : NonAssocWord Bool)).length := List.length_map ..
      have hS : boundarySigns ((u : NonAssocWord Bool) * (v : NonAssocWord Bool)) =
          boundarySigns (u : NonAssocWord Bool) ++ boundarySigns (v : NonAssocWord Bool) := by
        rw [boundarySigns, Level.signList_mul, List.map_append]
        rfl
      have hNw : ∀ z, N.closed z = false := fun z => (eq_singleton_of_levels_eq_nil N hNl z).1
      have hA0 : ∀ z, A.closed z = false := fun z => (eq_singleton_of_levels_eq_nil A hAl z).1
      have hB0 : ∀ z, B.closed z = false := fun z => (eq_singleton_of_levels_eq_nil B hBl z).1
      have hlt : ∀ z, (A.entryPlace z).2 < (Level.signList (u : NonAssocWord Bool)).length :=
        fun z => by
          have hm : (0, (A.entryPlace z).2) ∈ A.walk z := by
            simp [(eq_singleton_of_levels_eq_nil A hAl z).2]
          have := (mem_points_iff.mp ((A.walk_nodup z).2 _ hm)).2
          simpa [QTangle.dirs, hAl, hAt] using this
      rcases Nat.lt_or_ge i (Level.signList (u : NonAssocWord Bool)).length with hiu | hiu
      · obtain ⟨T, _, _, M, hM, hv⟩ := ihu A hAl hAt i hiu
        obtain ⟨N', hN'⟩ := exists_isBeside M B
        have hNN : TwistValue Φ (Sum.elim (blockTwist A i n) 1) N N' :=
          hv.beside hN hN' (SameValue.refl B).twistValue
        obtain ⟨π, hπ, hv'⟩ := hPN.trans_twistValue hNN
        refine ⟨_, inferInstance, inferInstance, N', ?_, ?_⟩
        · rw [hN'.slabWord_eq, hM, twistSlabs_addRight, hBt, hS,
            show B.slabWord = [] by simp [slabWord, hBl], List.map_nil, List.nil_append,
            List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega),
            List.getD_append _ _ _ _ (by omega)]
        · convert hv' using 1
          funext z
          have he := congrArg Prod.snd (hπ.symm.entry z (eq_singleton_of_levels_eq_nil P h z).1)
          simp only [Function.comp_apply]
          generalize π.symm z = t at he ⊢
          rcases t with x | y
          · rw [hN.entryPlace_left (hA0 x)] at he
            simp [blockTwist, ← he]
          · rw [hN.entryPlace_right (hB0 y)] at he
            simp only [shiftPlace, hAt, hAb, ite_self] at he
            simp only [blockTwist, Sum.elim_inr, Pi.one_apply]
            rw [if_neg (by omega)]
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hiu
        obtain ⟨T, _, _, M, hM, hv⟩ := ihv B hBl hBt j (by omega)
        obtain ⟨N', hN'⟩ := exists_isBeside A M
        have hNN : TwistValue Φ (Sum.elim 1 (blockTwist B j n)) N N' :=
          (SameValue.refl A).twistValue.beside hN hN' hv
        obtain ⟨π, hπ, hv'⟩ := hPN.trans_twistValue hNN
        refine ⟨_, inferInstance, inferInstance, N', ?_, ?_⟩
        · rw [hN'.slabWord_eq, hM, twistSlabs_addLeft, hAb, hS,
            show A.slabWord = [] by simp [slabWord, hAl], List.map_nil, List.append_nil,
            ← hsig, List.take_length_add_append, List.getD_append_right _ _ _ _ (by omega),
            Nat.add_sub_cancel_left, Nat.add_assoc, List.drop_length_add_append]
        · convert hv' using 1
          funext z
          have he := congrArg Prod.snd (hπ.symm.entry z (eq_singleton_of_levels_eq_nil P h z).1)
          simp only [Function.comp_apply]
          generalize π.symm z = t at he ⊢
          rcases t with x | y
          · rw [hN.entryPlace_left (hA0 x)] at he
            have := hlt x
            simp only [blockTwist, Sum.elim_inl, Pi.one_apply]
            rw [if_neg (by omega)]
          · rw [hN.entryPlace_right (hB0 y)] at he
            simp only [shiftPlace, hAt, hAb, ite_self] at he
            simp [blockTwist, ← he]
  revert hi ht
  refine WithOne.cases_on w (fun hi => absurd hi ?_) (fun u hi ht => key u P h ht i hi)
  simp [Level.signList]

end QTangleDecomposition

end FiniteTypeFoundations

end
