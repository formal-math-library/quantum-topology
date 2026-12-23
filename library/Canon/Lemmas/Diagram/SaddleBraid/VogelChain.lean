/-
Vogel moves keep a crossing with its numbered smoothing.
-/
import Canon.Lemmas.Diagram.SaddleBraid.Subdivided

/-!
# A crossing carried through Vogel moves

An oriented code with a crossing gives two numbered links: its own and that of the smoothing of
the crossing along the directions.  A Vogel move keeps both links and, for each dart away from
the crossing, the pair of its two numbers, as both pushed codes are subdivisions.

## Main definitions

* `Diagram.PD.IsNumberedCrossing`: a crossing with the numbers of both links.

## Main results

* `Diagram.PD.IsNumberedCrossing.exists_of_vogel_chain`: the crossing after a chain of moves.
-/

open scoped Manifold

namespace Diagram

namespace PD

variable {n₁ n₀ : ℕ}

/-- The smoothing of a crossing along the directions has directions. -/
theorem exists_orientation_resolve_seifert {D : PD} (o : D.Orientation) {p : D.Crossing}
    (hnd : ∀ j, (D.edge (p, j)).1 ≠ p) {b : Bool} (hb : D.orientedState o p = b) :
    ∃ o₀ : (D.resolve p b).Orientation, ∀ u, o₀.out u = o.out (D.resolveDart p b u) := by
  refine ⟨⟨fun u => o.out (D.resolveDart p b u), fun u => ?_,
    fun u => o.out_opp (D.resolveDart p b u), fun _ => false⟩, fun _ => rfl⟩
  rw [D.resolveDart_edge]
  set a := D.resolveDart p b u
  have ha : a.1 ≠ p := skip_ne p u.1
  by_cases hp : (D.edge a).1 = p
  · have hs : D.smooth (fun _ => b) (D.edge a) = D.smooth (D.seifertResolution o) (D.edge a) := by
      unfold smooth
      rw [hp, ← orientedState_eq_seifertResolution_apply, hb]
    have hne : (D.edge (D.smooth (fun _ => b) (D.edge a))).1 ≠ p := by
      have h1 : (D.smooth (fun _ => b) (D.edge a)).1 = p := (D.smooth_fst _ _).trans hp
      have := hnd (D.smooth (fun _ => b) (D.edge a)).2
      rwa [← h1, Prod.mk.eta, h1] at this
    rw [D.resolveEdge_of_edge p b a ha hp hne, o.out_edge, hs, out_smooth_seifert, o.out_edge,
      Bool.not_not]
  · rw [D.resolveEdge_of_ne p b a ha hp, o.out_edge]

variable {P Y : PD} {o : P.Orientation} {o' : Y.Orientation} {f : P.Crossing → Y.Crossing}
  {d : Bool → P.Dart} {z : Bool → Bool → Y.Dart} {ov : Bool}

/-- The new darts on a subdivided arc have the number of the arc. -/
theorem IsSubdivision.comp_new (h : IsSubdivision o o' f d z ov) {k : ℕ} {D : PlaneDiagram k}
    {comp : Y.Dart → Fin k} {par : Y.Dart → ℝ} (hm : Y.IsMarking o' D comp par) (b i : Bool) :
    comp (z b i) = comp (f (d b).1, (d b).2) := by
  obtain ⟨-, h1, h2, -⟩ := h.chain b
  cases i
  · rw [← h1, hm.comp_edge]
  · rw [← h2, hm.comp_edge, hm.comp_opp, ← h1, hm.comp_edge]

/-- A crossing that is the end of no arc at both sides stays one in a subdivided code. -/
theorem IsSubdivision.edge_fst_ne (h : IsSubdivision o o' f d z ov) {p : P.Crossing}
    (hnd : ∀ j, (P.edge (p, j)).1 ≠ p) (j : ZMod 4) : (Y.edge (f p, j)).1 ≠ f p := by
  cases ho : o.out (p, j)
  · have ha : o.out (P.edge (p, j)) = true := by rw [o.out_edge, ho]; rfl
    by_cases hd : ∃ b, d b = P.edge (p, j)
    · obtain ⟨b, hb⟩ := hd
      have h3 := (h.chain b).2.2.2
      rw [hb, P.edge_edge] at h3
      rw [← h3, Y.edge_edge]
      exact h.new b true p
    · push Not at hd
      have e := h.edge_old _ ha hd
      rw [P.edge_edge] at e
      rw [← e, Y.edge_edge]
      exact fun w => hnd j (h.inj w)
  · by_cases hd : ∃ b, d b = (p, j)
    · obtain ⟨b, hb⟩ := hd
      have h1 := (h.chain b).2.1
      rw [hb] at h1
      rw [h1]
      exact h.new b false p
    · push Not at hd
      rw [h.edge_old (p, j) ho hd]
      exact fun w => hnd j (h.inj w)

/-- The crossing `p` of the oriented code `X` is the end of no arc at both sides, `X` is a code
of `L₁` and its smoothing of `p` along the directions one of `L₀`, and the pairs of numbers of
the darts away from `p` are the pairs related by `R`. -/
def IsNumberedCrossing (X : Σ D : PD, D.Orientation) (p : X.1.Crossing)
    (L₁ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁)
    (L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀)
    (R : Fin n₁ → Fin n₀ → Prop) : Prop :=
  (∀ j, (X.1.edge (p, j)).1 ≠ p) ∧
  ∃ (b : Bool) (o₀ : (X.1.resolve p b).Orientation) (D₁ : PlaneDiagram n₁)
    (C₁ : X.1.Dart → Fin n₁) (q₁ : X.1.Dart → ℝ) (D₀ : PlaneDiagram n₀)
    (C₀ : (X.1.resolve p b).Dart → Fin n₀) (q₀ : (X.1.resolve p b).Dart → ℝ),
    X.1.orientedState X.2 p = b ∧ (∀ u, o₀.out u = X.2.out (X.1.resolveDart p b u)) ∧
      D₁.IsDiagramOf L₁ ∧ X.1.IsMarking X.2 D₁ C₁ q₁ ∧
      D₀.IsDiagramOf L₀ ∧ (X.1.resolve p b).IsMarking o₀ D₀ C₀ q₀ ∧
      ∀ i j, R i j ↔ ∃ u, C₁ (X.1.resolveDart p b u) = i ∧ C₀ u = j

/-- **A Vogel move keeps a numbered crossing.** -/
theorem IsNumberedCrossing.exists_of_isVogelStep {X Z : Σ D : PD, D.Orientation}
    (hXZ : IsVogelStep X Z) {p : X.1.Crossing}
    {L₁ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
    {L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
    {R : Fin n₁ → Fin n₀ → Prop} (h : IsNumberedCrossing X p L₁ L₀ R) :
    ∃ q, IsNumberedCrossing Z q L₁ L₀ R := by
  obtain ⟨x, e, ov, hd, rfl⟩ := hXZ
  obtain ⟨P, o⟩ := X
  obtain ⟨hnd, b, o₀, D₁, C₁, q₁, D₀, C₀, q₀, hb, ho₀, hL₁, hm₁, hL₀, hm₀, hR⟩ := h
  obtain ⟨d, z, hdx, hde, hsub⟩ := hd.exists_isSubdivision ov
  have hsep := hd.not_sameCycle_of_strands hdx hde fun i => (hsub.chain i).1
  obtain ⟨D₁', C₁', q₁', hL₁', hm₁', hC₁⟩ := hsub.exists_marking hm₁ hL₁ (fun i => by
    refine (joined_of_not_sameCycle (o := o) ?_ (hsep i)).mono
      fun c c' ⟨a, h1, h2, k1, k2, k3, k4⟩ => ⟨a, h1, h2, fun j => ?_⟩
    · rw [(hsub.chain i).1, (hsub.chain _).1]
    · rcases Bool.eq_or_eq_not j i with rfl | rfl
      exacts [⟨k1, k2⟩, ⟨k3, k4⟩]) rfl
  have hnd' := hsub.edge_fst_ne hnd
  have hb' : (hd.push ov).orientedState (hd.pushOrientation ov) p.castSucc.castSucc = b :=
    (hsub.orientedState_old p).trans hb
  obtain ⟨o₀', ho₀'⟩ := exists_orientation_resolve_seifert (hd.pushOrientation ov) hnd' hb'
  obtain ⟨f₀, d₀, z₀, hsub₀, hf₀, hz₀, hcases, hjoin⟩ :=
    hsub.exists_resolve hnd hb hsep ho₀ ho₀'
  obtain ⟨D₀', C₀', q₀', hL₀', hm₀', hC₀⟩ := hsub₀.exists_marking hm₀ hL₀ hjoin (by
    show (hd.push ov).loops + (hd.push ov).resolveLoops _ b = P.loops + P.resolveLoops p b
    rw [resolveLoops_eq_zero hnd, resolveLoops_eq_zero hnd']
    rfl)
  refine ⟨p.castSucc.castSucc, hnd', b, o₀', D₁', C₁', q₁', D₀', C₀', q₀', hb', ho₀', hL₁',
    hm₁', hL₀', hm₀', fun i j => ⟨fun hij => ?_, fun hij => ?_⟩⟩
  · obtain ⟨u, rfl, rfl⟩ := (hR i j).1 hij
    refine ⟨(f₀ u.1, u.2), ?_, hC₀ u⟩
    exact (congrArg C₁' (hf₀ u)).trans (hC₁ _)
  · obtain ⟨w, rfl, rfl⟩ := hij
    rw [hR]
    by_cases hw : ∃ a, w.1 = f₀ a
    · obtain ⟨a, ha⟩ := hw
      obtain ⟨w₁, w₂⟩ := w
      obtain rfl : w₁ = f₀ a := ha
      exact ⟨(a, w₂), ((congrArg C₁' (hf₀ (a, w₂))).trans (hC₁ _)).symm, (hC₀ (a, w₂)).symm⟩
    · push Not at hw
      obtain ⟨i, k, hik⟩ := hsub₀.cover w hw
      have e₁ : C₁' ((hd.push ov).resolveDart _ b w) = C₁ (d i) := by
        refine Eq.trans ?_ ((hsub.comp_new hm₁' i k).trans (hC₁ (d i)))
        rcases hik with rfl | rfl
        · exact congrArg C₁' (hz₀ i k)
        · exact (hm₁'.comp_opp ((hd.push ov).resolveDart _ b (z₀ i k))).trans
            (congrArg C₁' (hz₀ i k))
      have e₀ : C₀' w = C₀ (d₀ i) := by
        refine Eq.trans ?_ ((hsub₀.comp_new hm₀' i k).trans (hC₀ (d₀ i)))
        rcases hik with rfl | rfl
        exacts [rfl, hm₀'.comp_opp _]
      show ∃ u, C₁ (P.resolveDart p b u) = C₁' ((hd.push ov).resolveDart _ b w) ∧ C₀ u = C₀' w
      rw [e₁, e₀]
      rcases hcases i with ⟨-, hi⟩ | ⟨-, hi⟩
      · exact ⟨d₀ i, congrArg C₁ hi, rfl⟩
      · exact ⟨(P.resolve p b).edge (d₀ i), (congrArg C₁ hi).trans (hm₁.comp_edge (d i)),
          hm₀.comp_edge (d₀ i)⟩

/-- **A chain of Vogel moves keeps a numbered crossing.** -/
theorem IsNumberedCrossing.exists_of_vogel_chain {X Z : Σ D : PD, D.Orientation}
    (hXZ : Relation.ReflTransGen IsVogelStep X Z) {p : X.1.Crossing}
    {L₁ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
    {L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
    {R : Fin n₁ → Fin n₀ → Prop} (h : IsNumberedCrossing X p L₁ L₀ R) :
    ∃ q, IsNumberedCrossing Z q L₁ L₀ R := by
  induction hXZ with
  | refl => exact ⟨p, h⟩
  | tail _ hstep ih =>
    obtain ⟨q, hq⟩ := ih
    exact hq.exists_of_isVogelStep hstep

end PD

end Diagram
