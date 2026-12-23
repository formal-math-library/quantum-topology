/-
The circle of the outer arcs of two glued folded circles.
-/
import Canon.Lemmas.ConformalNet.Dual.CrossingIsometry
import Canon.Lemmas.ConformalNet.FusionActions
import Canon.Lemmas.FurtherNotions.ConformalNets.FusionJunction
import Canon.Lemmas.FurtherNotions.ConformalNets.OppositeWindows
import Canon.Lemmas.VonNeumann.ConnesFusion.SecondFactorRep

/-!
# The outer circle of two glued folded circles

The vacuum sectors of the coevaluation and of the evaluation glued along the gluing interval
carry a representation of the net on a circle made of their two outer arcs `[5/3, 7/3]`, the
first on `[-1, 1]` and the second on `[1, 3]`. At either junction the isometry of the first sector
into the standard space carries the fusion into the second sector, where the two pieces are one
arc of the circle.

## Main results

* `FurtherNotions.ConformalNets.exists_isometry_junction_one` and `exists_isometry_junction_three`: the
  isometries at the two junctions.
* `ConformalNet.Net.IsEvaluation.exists_gluedCircle`: this representation.
-/

open Set VonNeumannAlgebra

noncomputable section

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

namespace FurtherNotions.ConformalNets

open ConformalNet ConformalNet.Net

/-- The outer arc of the circle of either vacuum sector. -/
def outerArc : Interval := ⟨5 / 3, 7 / 3, by norm_num⟩

/-- The outer arc is shorter than the circle. -/
theorem outerArc_length : outerArc.hi - outerArc.lo < 4 := by norm_num [outerArc]

/-- The window around `0` on the outer arc of the first sector. -/
def outerFirst : Interval.Emb (window 0) outerArc := Interval.affine _ _

/-- The window around `2` on the outer arc of the second sector. -/
def outerSecond : Interval.Emb (window 2) outerArc := Interval.affine _ _

/-- The coordinate on the outer arc of the first sector. -/
theorem coe_outerFirst (u : (window 0).carrier) : (outerFirst u : ℝ) = u / 3 + 2 := by
  rw [outerFirst, Interval.coe_affine_apply]
  norm_num [window, outerArc]
  ring

/-- The coordinate on the outer arc of the second sector. -/
theorem coe_outerSecond (u : (window 2).carrier) : (outerSecond u : ℝ) = (u + 4) / 3 := by
  rw [outerSecond, Interval.coe_affine_apply]
  norm_num [window, outerArc]
  ring

/-- The arc of the second sector that becomes the window around `1`. -/
def arcOne : Interval := ⟨4 / 3, 2, by norm_num⟩

/-- It is shorter than the circle. -/
theorem arcOne_length : arcOne.hi - arcOne.lo < 4 := by norm_num [arcOne]

/-- The arc of the second sector that becomes the window around `3`. -/
def arcThree : Interval := ⟨2, 8 / 3, by norm_num⟩

/-- It is shorter than the circle. -/
theorem arcThree_length : arcThree.hi - arcThree.lo < 4 := by norm_num [arcThree]

/-- The window around `1` on the second sector. -/
def acrossOne : Interval.Emb (window 1) arcOne := Interval.affine _ _

/-- The window around `3` on the second sector. -/
def acrossThree : Interval.Emb (window 3) arcThree := Interval.affine _ _

/-- The coordinate on the second sector near the junction at `1`. -/
theorem coe_acrossOne (u : (window 1).carrier) : (acrossOne u : ℝ) = (u + 4) / 3 := by
  rw [acrossOne, Interval.coe_affine_apply]
  norm_num [window, arcOne]
  ring

/-- The coordinate on the second sector near the junction at `3`. -/
theorem coe_acrossThree (u : (window 3).carrier) : (acrossThree u : ℝ) = (u + 4) / 3 := by
  rw [acrossThree, Interval.coe_affine_apply]
  norm_num [window, arcThree]
  ring

variable {A T : Net} {τ : TensorProduct A A.reverse T} {r : BicolouredNet T trivial}
    {s : BicolouredNet trivial T}

/-- The outer arc of the first sector commutes with the right action of the gluing algebra. -/
theorem act_outerArc_comp_right (hs : IsCoevaluation τ.swap s) (hA : A.IsConformal)
    (C : CircleRep A) (x : (A.alg outerArc).Elements) (y : (T.alg gluingInterval).Elements) :
    C.act outerArc outerArc_length x ∘L ((hs.vacuumSector hA C).firstBimodule.right y).unop =
      ((hs.vacuumSector hA C).firstBimodule.right y).unop ∘L C.act outerArc outerArc_length x :=
  (C.commute_act_pairRep hA isBlack_gluingBlack.separated _ _ outerArc_length
    (.inr ⟨show -gluingBlack.lo ≤ outerArc.lo by norm_num [outerArc, gluingBlack],
      show outerArc.hi ≤ -gluingBlack.hi + 4 by norm_num [outerArc, gluingBlack]⟩)
    (.inr ⟨show gluingBlack.hi ≤ outerArc.lo by norm_num [outerArc, gluingBlack],
      show outerArc.hi ≤ gluingBlack.lo + 4 by norm_num [outerArc, gluingBlack]⟩) _ _).eq

/-- The outer arc of the second sector commutes with the left action of the gluing algebra. -/
theorem act_outerArc_comp_left (hr : IsEvaluation τ r) (hA : A.IsConformal) (C : CircleRep A)
    (x : (A.alg outerArc).Elements) (n : (T.alg gluingInterval).Elements) :
    C.act outerArc outerArc_length x ∘L (hr.vacuumSector hA C).secondBimodule.left n =
      (hr.vacuumSector hA C).secondBimodule.left n ∘L C.act outerArc outerArc_length x :=
  (C.commute_act_pairRep hA isWhite_gluingWhite.separated _ _ outerArc_length
    (.inr ⟨show gluingWhite.hi ≤ outerArc.lo by norm_num [outerArc, gluingWhite],
      show outerArc.hi ≤ gluingWhite.lo + 4 by norm_num [outerArc, gluingWhite]⟩)
    (.inr ⟨show -gluingWhite.lo ≤ outerArc.lo by norm_num [outerArc, gluingWhite],
      show outerArc.hi ≤ -gluingWhite.hi + 4 by norm_num [outerArc, gluingWhite]⟩) _ _).eq

/-- **The junction at `1`.** An isometry of the first sector into the standard space turns the half
of the window around `1` that lies on the first sector into elements of the gluing algebra, which
act on the second sector as this half does there. -/
theorem exists_isometry_junction_one (hr : IsEvaluation τ r) (hs : IsCoevaluation τ.swap s)
    (hA : A.IsConformal) (hf : A.IsFinite) {C : CircleRep A} (hC : C.IsVacuum)
    (S : StandardForm (T.alg gluingInterval).alg) :
    ∃ v : C.space →L[ℂ] S.space, ContinuousLinearMap.adjoint v ∘L v = 1 ∧
      (∀ y, v ∘L ((hs.vacuumSector hA C).firstBimodule.right y).unop = (S.right y).unop ∘L v) ∧
      ∀ a : (A.alg (quarter 0)).Elements, ∃ n,
        v ∘L C.act outerArc outerArc_length (A.map outerFirst (A.map (quarterLeft 0) a)) =
            S.rep n ∘L v ∧
          (hr.vacuumSector hA C).secondBimodule.left n =
            C.act arcOne arcOne_length (A.map acrossOne (A.map (quarterRight 0) a)) := by
  obtain ⟨v, hv, hvr, -, hvq⟩ := hs.exists_crossingIsometry hC hA hf S
    (P := ⟨1 / 3, 5 / 3, by norm_num⟩) (Q := ⟨2, 11 / 3, by norm_num⟩)
    ⟨by norm_num, by norm_num⟩ le_rfl le_rfl (by norm_num) le_rfl
  refine ⟨v, hv, hvr, fun a => ?_⟩
  let K : Interval := ⟨1 / 3, 2 / 3, by norm_num⟩
  let J : Interval := ⟨2, 7 / 3, by norm_num⟩
  have hJ : J.hi - J.lo < 4 := by norm_num [J]
  let g : Interval.Emb K gluingInterval.reverse := Interval.Emb.incl
    (by norm_num [K, gluingInterval, Interval.reverse])
    (by norm_num [K, gluingInterval, Interval.reverse])
  let f : Interval.Emb K J := Interval.Emb.shift (5 / 3) (by norm_num [K, J]) (by norm_num [K, J])
  let d : Interval.Emb (quarter 0) K := Interval.affine _ _
  have hd : ∀ u, (d u : ℝ) = (u + 1) / 3 := fun u => by
    rw [Interval.coe_affine_apply]
    norm_num [quarter, K]
    ring
  refine ⟨τ.second gluingInterval (A.map g (A.map d a)), ?_, ?_⟩
  · have e : C.act outerArc outerArc_length (A.map outerFirst (A.map (quarterLeft 0) a)) =
        C.act J hJ (A.map f (A.map d a)) := by
      rw [← A.map_comp, ← A.map_comp]
      refine C.act_map_eq hJ outerArc_length _ _ (fun u => ?_) a
      show (outerFirst (quarterLeft 0 u) : ℝ) = (d u : ℝ) + 5 / 3
      rw [coe_outerFirst, hd]
      show (u : ℝ) / 3 + 2 = _
      ring
    rw [e]
    exact hvq hJ g f le_rfl (fun _ => rfl) (fun _ => rfl) le_rfl (by norm_num [J]) _
  · show IsEvaluation.whiteAct τ hA C gluingWhite isWhite_gluingWhite
      (T.map toGluingWhite (τ.second gluingInterval (A.map g (A.map d a)))) = _
    refine (congrArg (IsEvaluation.whiteAct τ hA C gluingWhite isWhite_gluingWhite)
      (τ.map_second toGluingWhite _)).trans ((C.tensorAct_second hA τ _ _ _ _).trans ?_)
    show C.act gluingWhite.reverse _ (A.map toGluingWhite.reverse (A.map g (A.map d a))) = _
    rw [← A.map_comp, ← A.map_comp, ← A.map_comp]
    refine C.act_map_eq arcOne_length isWhite_gluingWhite.separated.right_length _ _
      (fun u => ?_) a
    show -(-(d u : ℝ) + -1) = acrossOne (quarterRight 0 u)
    rw [hd, coe_acrossOne, coe_quarterRight (by decide)]
    ring

/-- **The junction at `3`.** An isometry of the first sector into the standard space turns the half
of the window around `3` that lies on the first sector into elements of the gluing algebra, which
act on the second sector as this half does there. -/
theorem exists_isometry_junction_three (hr : IsEvaluation τ r) (hs : IsCoevaluation τ.swap s)
    (hA : A.IsConformal) (hf : A.IsFinite) {C : CircleRep A} (hC : C.IsVacuum)
    (S : StandardForm (T.alg gluingInterval).alg) :
    ∃ v : C.space →L[ℂ] S.space, ContinuousLinearMap.adjoint v ∘L v = 1 ∧
      (∀ y, v ∘L ((hs.vacuumSector hA C).firstBimodule.right y).unop = (S.right y).unop ∘L v) ∧
      ∀ a : (A.alg (quarter 3)).Elements, ∃ n,
        v ∘L C.act outerArc outerArc_length (A.map outerFirst (A.map (quarterRight 3) a)) =
            S.rep n ∘L v ∧
          (hr.vacuumSector hA C).secondBimodule.left n =
            C.act arcThree arcThree_length (A.map acrossThree (A.map (quarterLeft 3) a)) := by
  obtain ⟨v, hv, hvr, hvp, -⟩ := hs.exists_crossingIsometry hC hA hf S
    (P := ⟨1 / 3, 2, by norm_num⟩) (Q := ⟨7 / 3, 11 / 3, by norm_num⟩)
    ⟨by norm_num, by norm_num⟩ le_rfl (by norm_num) le_rfl le_rfl
  refine ⟨v, hv, hvr, fun a => ?_⟩
  let K : Interval := ⟨-2 / 3, -1 / 3, by norm_num⟩
  let J : Interval := ⟨5 / 3, 2, by norm_num⟩
  have hJ : J.hi - J.lo < 4 := by norm_num [J]
  let g : Interval.Emb K gluingInterval := Interval.Emb.incl
    (by norm_num [K, gluingInterval]) (by norm_num [K, gluingInterval])
  let f : Interval.Emb K J := Interval.Emb.shift (7 / 3) (by norm_num [K, J]) (by norm_num [K, J])
  let d : Interval.Emb (quarter 3) K := Interval.affine _ _
  have hd : ∀ u, (d u : ℝ) = (u - 5) / 3 := fun u => by
    rw [Interval.coe_affine_apply]
    norm_num [quarter, K]
    ring
  refine ⟨τ.first gluingInterval (A.map g (A.map d a)), ?_, ?_⟩
  · have e : C.act outerArc outerArc_length (A.map outerFirst (A.map (quarterRight 3) a)) =
        C.act J hJ (A.map f (A.map d a)) := by
      rw [← A.map_comp, ← A.map_comp]
      refine C.act_map_eq hJ outerArc_length _ _ (fun u => ?_) a
      show (outerFirst (quarterRight 3 u) : ℝ) = (d u : ℝ) + 7 / 3
      rw [coe_outerFirst, hd, coe_quarterRight_last]
      ring
    rw [e]
    exact hvp hJ g f le_rfl (fun _ => rfl) (fun _ => rfl) (by norm_num [J]) le_rfl _
  · show IsEvaluation.whiteAct τ hA C gluingWhite isWhite_gluingWhite
      (T.map toGluingWhite (τ.first gluingInterval (A.map g (A.map d a)))) = _
    rw [τ.map_first]
    refine (C.tensorAct_first hA τ _ _ _ _).trans ?_
    show C.act gluingWhite _ (A.map toGluingWhite (A.map g (A.map d a))) = _
    rw [← A.map_comp, ← A.map_comp, ← A.map_comp]
    refine (C.act_map_eq_add_four isWhite_gluingWhite.separated.left_length arcThree_length _ _
      (fun u => ?_) a).symm
    show (acrossThree (quarterLeft 3 u) : ℝ) = (d u : ℝ) + -1 + 4
    rw [hd, coe_acrossThree]
    show ((u : ℝ) + 4) / 3 = _
    ring

end FurtherNotions.ConformalNets

namespace ConformalNet.Net.IsEvaluation

open FurtherNotions.ConformalNets

variable {A T : Net} {τ : TensorProduct A A.reverse T} {r : BicolouredNet T trivial}
    {s : BicolouredNet trivial T}

/-- **The circle of the outer arcs of the glued vacuum sectors.** The outer arc `[5/3, 7/3]` of
the first is read on `[-1, 1]` and that of the second on `[1, 3]`, both affinely. -/
theorem exists_gluedCircle (hr : IsEvaluation τ r) (hs : IsCoevaluation τ.swap s)
    (hA : A.IsConformal) (hf : A.IsFinite) {C : CircleRep A} (hC : C.IsVacuum)
    (G : Sector.Gluing (hs.vacuumSector hA C) (hr.vacuumSector hA C)) :
    ∃ (D : CircleRep A) (U : D.space ≃ₗᵢ[ℂ] G.space),
      (∀ {J K : Interval} (hJ : J.hi - J.lo < 4) (hK : K.hi - K.lo < 4) (f : Interval.Emb J K),
        (∀ u, (f u : ℝ) = u / 3 + 2) → -1 ≤ J.lo → J.hi ≤ 1 → ∀ x,
          G.ActsOnFirst (C.act K hK (A.map f x)) (U.conjStarAlgEquiv (D.act J hJ x))) ∧
      ∀ {J K : Interval} (hJ : J.hi - J.lo < 4) (hK : K.hi - K.lo < 4) (f : Interval.Emb J K),
        (∀ u, (f u : ℝ) = (u + 4) / 3) → 1 ≤ J.lo → J.hi ≤ 3 → ∀ x,
          G.ActsOnSecond (C.act K hK (A.map f x)) (U.conjStarAlgEquiv (D.act J hJ x)) := by
  -- the outer arcs act on the two factors
  let π {i : Fin 4} {L : Interval} (hL : L.hi - L.lo < 4) (e : Interval.Emb (window i) L)
      (he : e.IsPreserving) := (C.act L hL).comp (A.mapHom e he)
  have hπ : ∀ {i : Fin 4} {L : Interval} (hL : L.hi - L.lo < 4) (e : Interval.Emb (window i) L)
      (he : e.IsPreserving), IsNormalMap fun x => π hL e he x := fun hL e he =>
    (C.act_normal _ hL).comp (A.normalMapHom e he)
  have hc₀ := act_outerArc_comp_right hs hA C
  have hc₂ := act_outerArc_comp_left hr hA C
  obtain ⟨ρ₀, hρ₀n, hρ₀⟩ := G.product.exists_rep_first
    (π outerArc_length outerFirst (Interval.isPreserving_affine _ _)) (hπ _ _ _) fun _ => hc₀ _
  obtain ⟨ρ₂, hρ₂n, hρ₂⟩ := G.product.exists_rep_second
    (π outerArc_length outerSecond (Interval.isPreserving_affine _ _)) (hπ _ _ _) fun _ => hc₂ _
  -- an arc of the second sector that is part of the outer arc acts on the second factor
  have second : ∀ {i : Fin 4} {L O : Interval} (hL : L.hi - L.lo < 4)
      (e : Interval.Emb (window i) L) (f : Interval.Emb O (window i))
      (g : Interval.Emb O (window 2)), (∀ u, (e (f u) : ℝ) = outerSecond (g u)) → ∀ a,
        (∀ n, C.act L hL (A.map e (A.map f a)) ∘L (hr.vacuumSector hA C).secondBimodule.left n =
          (hr.vacuumSector hA C).secondBimodule.left n ∘L C.act L hL (A.map e (A.map f a))) ∧
        ∀ ξ η, ρ₂ (A.map g a) (G.product.tmul ξ η) =
          G.product.tmul ξ (C.act L hL (A.map e (A.map f a)) η) := by
    intro i L O hL e f g h a
    have e' : C.act L hL (A.map e (A.map f a)) =
        C.act outerArc outerArc_length (A.map outerSecond (A.map g a)) := by
      rw [← A.map_comp, ← A.map_comp]
      exact C.act_map_eq outerArc_length hL _ _ h a
    rw [e']
    exact ⟨hc₂ _, hρ₂ _⟩
  obtain ⟨v₁, hv₁, hvr₁, h₁⟩ := exists_isometry_junction_one hr hs hA hf hC G.std
  obtain ⟨v₃, hv₃, hvr₃, h₃⟩ := exists_isometry_junction_three hr hs hA hf hC G.std
  obtain ⟨ρ₁, hρ₁n, hρ₁₀, hρ₁₂⟩ := exists_rep_of_junction (quarterRight 0) (quarterLeft 1) hA
    (range_union_range 0) G.product v₁ hv₁ hvr₁
    (π arcOne_length acrossOne (Interval.isPreserving_affine _ _)) (hπ _ _ _)
    (fun a => ρ₀ (A.map (quarterLeft 0) a)) (fun a => ρ₂ (A.map (quarterRight 1) a))
    (fun a => (h₁ a).elim fun n h => ⟨_, n, hc₀ _, h.1, h.2, hρ₀ _⟩)
    (second arcOne_length acrossOne _ _ fun u => by
      rw [coe_acrossOne, coe_outerSecond, coe_quarterRight (by decide)]
      rfl)
  obtain ⟨ρ₃, hρ₃n, hρ₃₀, hρ₃₂⟩ := exists_rep_of_junction (quarterLeft 3) (quarterRight 2) hA
    ((union_comm _ _).trans (range_union_range 2)) G.product v₃ hv₃ hvr₃
    (π arcThree_length acrossThree (Interval.isPreserving_affine _ _)) (hπ _ _ _)
    (fun a => ρ₀ (A.map (quarterRight 3) a)) (fun a => ρ₂ (A.map (quarterLeft 2) a))
    (fun a => (h₃ a).elim fun n h => ⟨_, n, hc₀ _, h.1, h.2, hρ₀ _⟩)
    (second arcThree_length acrossThree _ _ fun u => by
      rw [coe_acrossThree, coe_outerSecond, coe_quarterRight (by decide)]
      rfl)
  -- the four windows
  obtain ⟨D, U, hD⟩ := exists_circleRep_of_opposite hA
    (fun i => match i with
      | 0 => ρ₀
      | 1 => ρ₁
      | 2 => ρ₂
      | 3 => ρ₃)
    (fun i => match i with
      | 0 => hρ₀n
      | 1 => hρ₁n
      | 2 => hρ₂n
      | 3 => hρ₃n)
    (fun i x => match i with
      | 0 => (hρ₁₀ x).symm
      | 1 => hρ₁₂ x
      | 2 => (hρ₃₂ x).symm
      | 3 => hρ₃₀ x)
    fun x y => G.commute_actsOn
      (fun ξ => (G.std.boundedVectorsComp (X := (hs.vacuumSector hA C).firstBimodule)
        (X' := (hs.vacuumSector hA C).firstBimodule) _ (hc₀ _) ξ).2) (hρ₀ x) (hρ₂ y)
  refine ⟨D, U, fun {J K} hJ hK f hf h₁ h₂ x => ?_, fun {J K} hJ hK f hf h₁ h₂ x => ?_⟩
  · let i : Interval.Emb J (window 0) := Interval.Emb.incl
      (by norm_num [window]; linarith) (by norm_num [window]; linarith)
    rw [← D.act_incl hJ (window_length 0) i (fun _ => rfl) x, hD]
    refine Eq.subst (motive := fun a => G.ActsOnFirst a (ρ₀ (A.map i x))) ?_ (hρ₀ (A.map i x))
    show C.act outerArc outerArc_length (A.map outerFirst (A.map i x)) = _
    rw [← A.map_comp]
    exact C.act_map_eq hK outerArc_length _ _
      (fun u => (coe_outerFirst (i u)).trans (hf u).symm) x
  · let i : Interval.Emb J (window 2) := Interval.Emb.incl
      (by norm_num [window]; linarith) (by norm_num [window]; linarith)
    rw [← D.act_incl hJ (window_length 2) i (fun _ => rfl) x, hD]
    refine Eq.subst (motive := fun a => G.ActsOnSecond a (ρ₂ (A.map i x))) ?_ (hρ₂ (A.map i x))
    show C.act outerArc outerArc_length (A.map outerSecond (A.map i x)) = _
    rw [← A.map_comp]
    exact C.act_map_eq hK outerArc_length _ _
      (fun u => (coe_outerSecond (i u)).trans (hf u).symm) x

end ConformalNet.Net.IsEvaluation
