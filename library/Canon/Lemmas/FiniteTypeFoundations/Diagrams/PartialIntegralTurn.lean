import Canon.Lemmas.FiniteTypeFoundations.Diagrams.CanonicalLiftTurn
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.WickSubstantial

/-!
# Turning a kept strand commutes with integrating

Turning strands changes the signs of their colours in the lift. If the integrated colours keep
their signs, the change of signs passes the Gaussian factor and the gluing.

## Main definitions and results

* `FiniteTypeFoundations.wick_mix_turnColours`: signs of kept colours pass the gluing.
* `FiniteTypeFoundations.IntegratesTo.turn`: turning kept strands keeps integrals.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi Matrix
open StrandChord (CompletedChordAlgebra)
open StrandChord.CompletedChordAlgebra (glue)

variable {C S : Type} [Fintype C] [DecidableEq C] [Fintype S] [DecidableEq S] (r : C → Bool)

omit [Fintype C] [Fintype S] in
/-- The signs of colours split into kept and unchanged ones, on an unchanged colour. -/
theorem turnColours_comp_inr :
    turnColours (Sum.elim r fun _ : S => false) ∘ Sum.inr =
      fun s => Pi.single (Sum.inr s : C ⊕ S) (1 : ℚ) := rfl

/-- The weight of glued colours is blind to signs of kept colours. -/
theorem mixWeight_turnColours (w : Sym2 S → ℚ) :
    DiagramSpace.mixWeight (turnColours (Sum.elim r fun _ : S => false))
      (DiagramSpace.rightWeight w) = DiagramSpace.rightWeight w := by
  funext z
  induction z using Sym2.ind with
  | _ a b =>
    rw [DiagramSpace.mixWeight_mk]
    simp only [Fintype.sum_prod_type, Fintype.sum_sum_type]
    rcases a with a | a <;> rcases b with b | b <;> simp [turnColours, Pi.single_apply]

/-- Forgetting the unchanged colours commutes with the signs. -/
theorem keepLeft_mix_turnColours (x : DiagramSpace ℚ (C ⊕ S)) :
    DiagramSpace.keepLeft ℚ (DiagramSpace.mix (turnColours (Sum.elim r fun _ : S => false)) x) =
      DiagramSpace.mix (turnColours r) (DiagramSpace.keepLeft ℚ x) := by
  classical
  refine LinearMap.congr_fun
    (f := (DiagramSpace.keepLeft ℚ).toLinearMap.comp
      (DiagramSpace.mix (turnColours (Sum.elim r fun _ : S => false))).toLinearMap)
    (g := (DiagramSpace.mix (turnColours r)).toLinearMap.comp
      (DiagramSpace.keepLeft ℚ).toLinearMap) (DiagramSpace.hom_ext fun n L _ _ G col => ?_) x
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  rw [show DiagramSpace.mix (turnColours (Sum.elim r fun _ : S => false)) (DiagramSpace.of ℚ G col) =
      DiagramSpace.mixHom (turnColours (Sum.elim r fun _ : S => false)) (DiagramSpace.of ℚ G col)
      from rfl, DiagramSpace.mixHom_of, map_sum]
  rcases DiagramSpace.colours_left_or_right col with ⟨c, rfl⟩ | ⟨l, s, hl⟩
  · have hin : ∀ d : L → C,
        DiagramSpace.keepLeft ℚ (DiagramSpace.of ℚ G fun l => (Sum.inl (d l) : C ⊕ S)) =
          DiagramSpace.of ℚ G d := fun d => by
      rw [show (fun l => (Sum.inl (d l) : C ⊕ S)) = Sum.inl ∘ d from rfl,
        ← DiagramSpace.recolour_of, DiagramSpace.keepLeft_recolour_inl]
    rw [hin, show DiagramSpace.mix (turnColours r) (DiagramSpace.of ℚ G c) =
        DiagramSpace.mixHom (turnColours r) (DiagramSpace.of ℚ G c) from rfl,
      DiagramSpace.mixHom_of, Finset.sum_eq_single (a := fun l => (Sum.inl (c l) : C ⊕ S)),
      Finset.sum_eq_single (a := c)]
    · rw [map_smul, hin]
      simp [turnColours]
      rfl
    · intro f _ hf
      obtain ⟨l, hl⟩ := Function.ne_iff.mp hf
      rw [Finset.prod_eq_zero (Finset.mem_univ l) (by simp [turnColours, hl]), zero_smul]
    · simp
    · intro f _ hf
      obtain ⟨l, hl⟩ := Function.ne_iff.mp hf
      rw [Finset.prod_eq_zero (Finset.mem_univ l) (by simp [turnColours, hl]), zero_smul, map_zero]
    · simp
  · rw [DiagramSpace.keepLeft_of_inr G col hl, map_zero]
    refine Finset.sum_eq_zero fun f _ => ?_
    rcases hf : f l with c | t
    · rw [Finset.prod_eq_zero (Finset.mem_univ l) (by simp [hl, hf, turnColours]), zero_smul,
        map_zero]
    · rw [map_smul, DiagramSpace.keepLeft_of_inr G f hf, smul_zero]

omit [DecidableEq C] [Fintype S] [DecidableEq S] in
/-- A change of colours commutes with the terms of each degree. -/
theorem degreeProj_mix (M : C → C → ℚ) (n : ℕ) (x : DiagramSpace ℚ C) :
    DiagramSpace.degreeProj n (DiagramSpace.mix M x) =
      DiagramSpace.mix M (DiagramSpace.degreeProj n x) := by
  classical
  refine LinearMap.congr_fun
    (f := (DiagramSpace.degreeProj n).comp (DiagramSpace.mix M).toLinearMap)
    (g := (DiagramSpace.mix M).toLinearMap.comp (DiagramSpace.degreeProj n))
    (DiagramSpace.hom_ext fun m L _ _ G col => ?_) x
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  rw [show DiagramSpace.mix M (DiagramSpace.of ℚ G col) =
      DiagramSpace.mixHom M (DiagramSpace.of ℚ G col) from rfl, DiagramSpace.degreeProj_of,
    DiagramSpace.mixHom_of, map_sum]
  simp only [map_smul, DiagramSpace.degreeProj_of]
  split_ifs
  · exact (DiagramSpace.mixHom_of M G col).symm
  · simp

/-- Signs of kept colours keep substantial series. -/
theorem mix_turnColours_mem_substantial {P : JacobiSeries ℚ (C ⊕ S)}
    (hP : P ∈ JacobiSeries.substantial ℚ (Set.range Sum.inr)) :
    JacobiSeries.mix (turnColours (Sum.elim r fun _ : S => false)) P ∈
      JacobiSeries.substantial ℚ (Set.range Sum.inr) := by
  refine JacobiSeries.mix_mem_substantial _ (fun c hc d hd => ?_) hP
  exact Pi.single_eq_of_ne (fun h : d = c => hc (h ▸ hd)) _

/-- Signs of kept colours pass the gluing. -/
theorem wick_mix_turnColours (w : Sym2 S → ℚ) {P : JacobiSeries ℚ (C ⊕ S)}
    (hP : P ∈ JacobiSeries.substantial ℚ (Set.range Sum.inr)) :
    JacobiSeries.wick w (JacobiSeries.mix (turnColours (Sum.elim r fun _ : S => false)) P) =
      JacobiSeries.mix (turnColours r) (JacobiSeries.wick w P) := by
  refine GradedCompletion.ext fun n => ?_
  rw [JacobiSeries.component_wick w (mix_turnColours_mem_substantial r hP)
      (Nat.lt_succ_self (4 * n)), JacobiSeries.truncation_mix, DiagramSpace.wick_apply,
    DiagramSpace.glueExp_mix, mixWeight_turnColours, keepLeft_mix_turnColours,
    degreeProj_mix,
    ← DiagramSpace.wick_apply, ← JacobiSeries.component_wick w hP (Nat.lt_succ_self (4 * n))]
  exact (GradedCompletion.component_map _ _ _ _).symm

omit r

variable {L : Matrix S S ℚ} {Y : CompletedChordAlgebra ℚ (C ⊕ S)}
  {u : JacobiSeries ℚ Empty} {y : CompletedChordAlgebra ℚ C}

/-- **Turning kept strands keeps integrals.** -/
theorem IntegratesTo.turn (h : IntegratesTo L Y u y) (r : C → Bool) :
    IntegratesTo L (glue ℚ (fun z : C ⊕ S => (z, 0)) (Sum.elim r fun _ => false) Y) u
      (glue ℚ (fun c : C => (c, 0)) r y) := by
  set M := turnColours (Sum.elim r fun _ : S => false) with hM
  set G := ofOpenSeries (C ⊕ S) (canonicalLift Y)
  have hR : gaussianRemainder L (JacobiSeries.mix M G) =
      JacobiSeries.mix M (gaussianRemainder L G) := by
    rw [gaussianRemainder, gaussianRemainder, map_mul, JacobiSeries.mix_recolour, hM,
      turnColours_comp_inr,
      show JacobiSeries.mix (fun s => Pi.single (Sum.inr s : C ⊕ S) (1 : ℚ))
          (JacobiSeries.expStruts ℚ ((-1 / 2 : ℚ) • L)) =
        JacobiSeries.recolour ℚ Sum.inr (JacobiSeries.expStruts ℚ ((-1 / 2 : ℚ) • L)) by
        convert JacobiSeries.mix_single (Sum.inr : S → C ⊕ S) _]
  have hg : IsGaussianAlong L (JacobiSeries.mix M G) :=
    ⟨h.gaussian.1, hR ▸ mix_turnColours_mem_substantial r h.gaussian.2⟩
  refine ⟨by rw [ofOpenSeries_canonicalLift_turn]; exact hg, ?_⟩
  have he : JacobiSeries.mix (turnColours r) (JacobiSeries.recolour ℚ Empty.elim u) =
      JacobiSeries.recolour ℚ Empty.elim u := by
    rw [JacobiSeries.mix_recolour,
      show turnColours r ∘ Empty.elim = fun x : Empty => Pi.single (Empty.elim x : C) (1 : ℚ) from
        funext fun x => x.elim]
    convert JacobiSeries.mix_single (Empty.elim : Empty → C) u
  rw [ofOpenSeries_canonicalLift_turn, ofOpenSeries_canonicalLift_turn,
    gaussianIntegralAlong_eq_wick h.gaussian.1, hR, wick_mix_turnColours r _ h.gaussian.2,
    ← gaussianIntegralAlong_eq_wick h.gaussian.1, h.integral, map_mul, he]

end FiniteTypeFoundations

end
