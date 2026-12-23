/-
The fibres of a fibration over the unit interval.
-/
import Canon.Lemmas.ComplementaryLemmas.TotTower.PointedTower
import Canon.Topology.Category.DeltaGenerated.Quillen.Fibre

/-!
# Fibrations over the unit interval

The fibres of a Serre fibration over the unit interval have the homotopy groups of the total space.

## Main definitions

* `ComplementaryLemmas.levelFibre`: a fibre of a function to the unit interval, as a based space.
* `ComplementaryLemmas.levelInclusion`: the inclusion of the fibre.

## Main results

* `ComplementaryLemmas.levelInclusion_bijective`: it is bijective on homotopy groups, for a fibration.
-/

universe u

open CategoryTheory DeltaGeneratedQuillen
open scoped unitInterval Topology Topology.Homotopy

noncomputable section

namespace ComplementaryLemmas

variable {X : PointedTop.{u}} {q : C(X, I)}

variable (q) in
/-- The fibre through the base point of a function to the unit interval. -/
abbrev levelFibre : PointedTop.{u} := ⟨{x : X // q x = q X.base}, ⟨X.base, rfl⟩⟩

variable (q) in
/-- The inclusion of the fibre through the base point. -/
def levelInclusion : levelFibre q ⟶ X := ⟨⟨Subtype.val, continuous_subtype_val⟩, rfl⟩

/-- The point at time `t` of the segment from `s` to `s'` in the unit interval. -/
def segmentPoint (s s' t : I) : I :=
  ⟨(1 - t) * s + t * s', convex_Icc (0 : ℝ) 1 s.2 s'.2 (sub_nonneg.2 t.2.2) t.2.1 (by ring)⟩

/-- The point of the segment from a moving point depends continuously on that point and the time. -/
theorem continuous_segmentPoint (s' : I) : Continuous fun p : I × I => segmentPoint p.1 s' p.2 :=
  Continuous.subtype_mk (by fun_prop) _

/-- The segment starts at its first end. -/
theorem segmentPoint_zero (s s' : I) : segmentPoint s s' 0 = s :=
  Subtype.ext (by simp [segmentPoint])

/-- The segment stops at its second end. -/
theorem segmentPoint_one (s s' : I) : segmentPoint s s' 1 = s' :=
  Subtype.ext (by simp [segmentPoint])

/-- The segment between equal ends is constant. -/
theorem segmentPoint_self (s t : I) : segmentPoint s s t = s :=
  Subtype.ext (show (1 - (t : ℝ)) * s + t * s = s by ring)

/-- A cube whose boundary lies in the fibre moves into the fibre, and its boundary rests. -/
theorem exists_move_levelFibre (hq : IsSerreFibration q) {n : ℕ} (Λ : C(I^(Fin n), X))
    (hΛ : ∀ b ∈ Cube.boundary (Fin n), q (Λ b) = q X.base) :
    ∃ G : C((I^(Fin n)) × I, X), (∀ c, G (c, 0) = Λ c) ∧
      (∀ b ∈ Cube.boundary (Fin n), ∀ t, G (b, t) = Λ b) ∧ ∀ c, q (G (c, 1)) = q X.base := by
  obtain ⟨G, hG0, hGb, hqG⟩ := exists_lift_rel hq n Λ
    ⟨fun x => Λ x.1, by fun_prop⟩
    ⟨fun x => segmentPoint (q (Λ x.1)) (q X.base) x.2, (continuous_segmentPoint _).comp
      (((q.comp Λ).continuous.comp continuous_fst).prodMk continuous_snd)⟩
    (fun _ => rfl) (fun c => segmentPoint_zero _ _)
    (fun b t => (congrArg (fun s => segmentPoint s (q X.base) t) (hΛ b b.2)).trans
      ((segmentPoint_self _ t).trans (hΛ b b.2).symm))
  exact ⟨G, hG0, fun b hb => hGb ⟨b, hb⟩, fun c => (DFunLike.congr_fun hqG (c, 1)).trans
    (segmentPoint_one _ _)⟩

/-- The fibre of a fibration over the unit interval has the homotopy groups of the total space. -/
theorem levelInclusion_bijective (hq : IsSerreFibration q) (n : ℕ) :
    Function.Bijective (basedHomotopyMap (levelInclusion q) n) := by
  constructor
  · intro x y h
    induction x, y using Quotient.inductionOn₂ with
    | _ δ δ' =>
      obtain ⟨L⟩ := Quotient.exact h
      have hb (x : I^(Fin (n + 1))) (hx : x ∈ Cube.boundary (Fin (n + 1))) :
          ∃ e : levelFibre q, L (x 0, cubeTail x) = e.1 := by
        rcases (mem_boundary_succ_iff x).1 hx with (h | h) | h
        · exact ⟨δ (cubeTail x), (congrArg (fun t => L (t, cubeTail x)) h).trans (L.apply_zero _)⟩
        · exact ⟨δ' (cubeTail x), (congrArg (fun t => L (t, cubeTail x)) h).trans (L.apply_one _)⟩
        · exact ⟨δ (cubeTail x), L.eq_fst _ h⟩
      obtain ⟨G, -, hGb, hG⟩ := exists_move_levelFibre hq
        ⟨fun x => L (x 0, cubeTail x),
          L.continuous.comp ((continuous_apply 0).prodMk (continuous_cubeTail n))⟩
        (fun b hx => (hb b hx).elim fun e he => (congrArg q he).trans e.2)
      refine Quotient.sound ⟨{
        toFun x := ⟨G (cubeCons x.1 x.2, 1), hG _⟩
        continuous_toFun := Continuous.subtype_mk (G.continuous.comp
          ((continuous_cubeCons n).prodMk continuous_const)) _
        map_zero_left c := Subtype.ext ((hGb _ ((mem_boundary_succ_iff _).2
          (Or.inl (Or.inl rfl))) 1).trans (L.apply_zero c))
        map_one_left c := Subtype.ext ((hGb _ ((mem_boundary_succ_iff _).2
          (Or.inl (Or.inr rfl))) 1).trans (L.apply_one c))
        prop' t c hc := Subtype.ext ((hGb _ ((mem_boundary_succ_iff _).2
          (Or.inr hc)) 1).trans (L.eq_fst t hc)) }⟩
  · intro x
    induction x using Quotient.inductionOn with
    | _ γ =>
      obtain ⟨G, hG0, hGb, hG⟩ := exists_move_levelFibre hq γ.1 (fun b hb => congrArg q (γ.2 b hb))
      refine ⟨Quotient.mk' ⟨⟨fun c => ⟨G (c, 1), hG c⟩, by fun_prop⟩,
        fun c hc => Subtype.ext ((hGb c hc 1).trans (γ.2 c hc))⟩,
        Quotient.sound (GenLoop.Homotopic.symm ⟨{
          toFun x := G (x.2, x.1)
          continuous_toFun := by fun_prop
          map_zero_left := hG0
          map_one_left _ := rfl
          prop' t c hc := hGb c hc t }⟩)⟩

end ComplementaryLemmas
