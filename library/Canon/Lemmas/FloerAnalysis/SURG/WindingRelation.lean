/-
The order of the selected triangles of a winding frame.
-/
import Canon.Lemmas.FloerAnalysis.SURG.WindingPositive
import Canon.Lemmas.FloerAnalysis.SURG.WindingSelection

/-!
# The order of the generators over the knot's diagram

The generator of the class of `t` over a generator `p` of the knot's diagram has
`a + t - A p` full turns.  A non-negative triangle from it to `q` that avoids `w` has no missed
turns, so `A p ≤ t`, and one that avoids `z` has none in excess, so `t ≤ A p`.  Counting the
first for `A q ≤ t` and the second for `t < A q`, a cycle of different generators uses one kind
only, and there is none.  So the selected maps are triangular on the class.

## Main definitions

* `FloerAnalysis.Surgery.WindingFrame.JoinsBelow`, `JoinsAbove`: the two kinds of steps.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.not_transGen_self_of_steps`: there is no cycle.
* `FloerAnalysis.Surgery.WindingFrame.steps_of_natCard_ne_zero`: the selected counts are steps.
-/

open Set Function HeegaardFloer Manifold3
open scoped Manifold Real

noncomputable section

namespace FloerAnalysis.Surgery

/-- A cycle of steps of two kinds of which the first end in `P` and start in it or on its edge and
the second end outside uses one kind only, when no step of the first kind starts outside `P`. -/
theorem transGen_self_cases {G : Type*} {r s : G → G → Prop} {P : G → Prop}
    (hr : ∀ x y, r x y → P x ∧ P y) (hs : ∀ x y, s x y → ¬ P y) {x : G}
    (h : Relation.TransGen (fun x y => r x y ∨ s x y) x x) :
    Relation.TransGen r x x ∨ Relation.TransGen s x x := by
  have key : ∀ {y}, Relation.TransGen (fun x y => r x y ∨ s x y) x y →
      (P y → Relation.TransGen r x y) ∧ (¬ P x → ¬ P y ∧ Relation.TransGen s x y) := by
    intro y hy
    induction hy with
    | single h =>
      rcases h with h | h
      · exact ⟨fun _ => .single h, fun hx => absurd (hr _ _ h).1 hx⟩
      · exact ⟨fun hP => absurd hP (hs _ _ h), fun _ => ⟨hs _ _ h, .single h⟩⟩
    | tail _ h ih =>
      rcases h with h | h
      · exact ⟨fun _ => (ih.1 (hr _ _ h).1).tail h, fun hx => absurd (hr _ _ h).1 (ih.2 hx).1⟩
      · exact ⟨fun hP => absurd hP (hs _ _ h), fun hx => ⟨hs _ _ h, (ih.2 hx).2.tail h⟩⟩
  by_cases hx : P x
  · exact Or.inl ((key h).1 hx)
  · exact Or.inr ((key h).2 hx).2

namespace WindingFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} (F : WindingFrame S d) (Hb : Fin d → ℝ → ℝ) (a b : ℕ) (t : ℤ)

/-- The turns of the generator of the class of `t` over `p`. -/
def classTurns (p : (F.tripleW a b).Generator 0 2) : ℕ :=
  (a + t - F.coreGrading Hb p.1).toNat

/-- A non-negative domain joins the generator over `p` to `q` and vanishes at `u`. -/
def Joins (u : S) (p q : (F.tripleW a b).Generator 0 2) : Prop :=
  p ≠ q ∧ (F.classTurns Hb a b t p : ℤ) = a + t - F.coreGrading Hb p.1 ∧
    F.classTurns Hb a b t p ≤ a + b ∧
    ∃ f, F.IsPositiveDomain a b (torusParam F.core p.1) (F.classTurns Hb a b t p) q.1 f ∧ f u = 0

/-- The steps of the column. -/
def JoinsBelow (p q : (F.tripleW a b).Generator 0 2) : Prop :=
  F.coreGrading Hb q.1 ≤ t ∧ F.Joins Hb a b t F.wPoint p q

/-- The steps of the row. -/
def JoinsAbove (p q : (F.tripleW a b).Generator 0 2) : Prop :=
  t < F.coreGrading Hb q.1 ∧ F.Joins Hb a b t F.zPoint p q

/-- A class of triangles has a non-negative domain that gives all its multiplicities. -/
def HasPositiveDomain {x y v : SymmetricProductSpace S d}
    (ψ : TriangleClass (torus (range ∘ F.lower)) (torus (range ∘ F.winding a b))
      (torus (range ∘ F.core)) x y v) : Prop :=
  ∃ f : S → ℤ, HS.IsTriangleDomain F.lower (F.winding a b) F.core x y v f ∧
    (∀ u ∈ (univ \ (circleSet F.lower ∪ circleSet (F.winding a b))) \ circleSet F.core,
      0 ≤ f u) ∧
    HS.IsTriangleMultiplicities F.lower (F.winding a b) F.core ψ f

variable {F Hb a b t} {H : Fin d → ℝ → ℝ}

variable (F a b) in
/-- The distinguished generator of the winding family and the cores. -/
def thetaGenerator : (F.tripleW a b).Generator 1 2 :=
  ⟨F.theta a b, F.theta_mem a b⟩

/-- A generator of the knot's diagram is a crossing tuple of its parameters. -/
theorem isCrossingTuple_torusParam (p : (F.tripleW a b).Generator 0 2) :
    IsCrossingTuple (range ∘ F.lower) F.core (torusParam F.core p.1) :=
  mk_mem_torus_iff.1 (Set.mem_of_eq_of_mem (mk_torusParam (c := F.core) p.2.2) p.2.1)

/-- A step of the column starts at a level at most `t`. -/
theorem JoinsBelow.source_le {p q : (F.tripleW a b).Generator 0 2}
    (h : F.JoinsBelow Hb a b t p q) : F.coreGrading Hb p.1 ≤ t := by
  obtain ⟨-, -, he, hk, f, hf, hf0⟩ := h
  have := hf.le_wPoint (isCrossingTuple_torusParam p) hk
  rw [hf0] at this
  have hge : a ≤ F.classTurns Hb a b t p := by omega
  omega

/-- **No cycle.**  In a diagram of the knot that is admissible at both far points beside the
basepoints the steps form no cycle. -/
theorem not_transGen_self_of_steps {Q K : Set S} {circ : S → Fin d} {lo hi : S → ℝ}
    {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S}
    (hfar : HS.IsFarData F.lower F.core Q K circ lo hi ch q) (hHK : Disjoint F.halfBands K)
    (hw : F.band F.μ (F.s₀, -(3 / 4)) ∈ Q) (hz : F.band F.μ (F.s₀, 3 / 4) ∈ Q)
    (hadmw : IsAdmissibleDiagram univ F.lower F.core {F.band F.μ (F.s₀, -(3 / 4))})
    (hadmz : IsAdmissibleDiagram univ F.lower F.core {F.band F.μ (F.s₀, 3 / 4)})
    (p : (F.tripleW a b).Generator 0 2) :
    ¬ Relation.TransGen (fun p q => F.JoinsBelow Hb a b t p q ∨ F.JoinsAbove Hb a b t p q) p p := by
  intro h
  have he : Injective fun p : (F.tripleW a b).Generator 0 2 => torusParam F.core p.1 :=
    fun p q (e : torusParam F.core p.1 = torusParam F.core q.1) => Subtype.ext
      ((mk_torusParam (c := F.core) p.2.2).symm.trans
        (by rw [e]; exact mk_torusParam (c := F.core) q.2.2))
  rcases transGen_self_cases (P := fun p => F.coreGrading Hb p.1 ≤ t)
    (fun p q h => ⟨h.source_le, h.1⟩) (fun p q h => not_le.2 h.1) h with h' | h'
  · refine F.not_transGen_self_of_domains (a := a) (b := b) hfar hHK (t := -(1 / 4)) (Or.inl rfl)
      (by norm_num; exact hw) (by norm_num; exact hadmw) he isCrossingTuple_torusParam
      (fun p q hpq => ?_) p h'
    obtain ⟨-, hne, -, hk, f, hf, hf0⟩ := hpq
    refine ⟨hne, F.classTurns Hb a b t p, f, hk, ?_, hf0⟩
    exact (congrArg (fun v => F.IsPositiveDomain a b _ _ v f)
      (mk_torusParam (c := F.core) q.2.2)).mpr hf
  · refine F.not_transGen_self_of_domains (a := a) (b := b) hfar hHK (t := 1 / 4) (Or.inr rfl)
      (by norm_num; exact hz) (by norm_num; exact hadmz) he isCrossingTuple_torusParam
      (fun p q hpq => ?_) p h'
    obtain ⟨-, hne, -, hk, f, hf, hf0⟩ := hpq
    refine ⟨hne, F.classTurns Hb a b t p, f, hk, ?_, hf0⟩
    exact (congrArg (fun v => F.IsPositiveDomain a b _ _ v f)
      (mk_torusParam (c := F.core) q.2.2)).mpr hf

/-- **The selected counts are steps.**  Between different generators of the knot's diagram an odd
count of the column or of the row, with non-negative domains, is a step of that kind. -/
theorem steps_of_natCard_ne_zero (hW : IsWindingData (F.band F.μ) F.lower F.core F.longFamily
    (F.level F.μ) F.μ F.s₀ (fun _ => id) F.map Hb H)
    {M : ∀ x y v, (F.tripleW a b).TriClass (i := 0) (j := 1) (l := 2) x y v → Type}
    (hpos : ∀ (x : (F.tripleW a b).Generator 0 1) (v : (F.tripleW a b).Generator 0 2)
      (ψ : (F.tripleW a b).TriClass x (F.thetaGenerator a b) v),
      Nonempty (M x _ v ψ) → F.HasPositiveDomain a b ψ)
    {p q : (F.tripleW a b).Generator 0 2} (hpq : p ≠ q)
    (hlo : F.coreGrading Hb p.1 - t ≤ a) (hhi : t - F.coreGrading Hb p.1 ≤ b)
    {x : (F.tripleW a b).Generator 0 1}
    (hx : torusParam (F.winding a b) x.1 =
      windingTuple (fun _ => id) F.μ (1 / 2) (1 / 4) a b F.s₀ (torusParam F.core p.1)
        (F.classTurns Hb a b t p))
    (hne : ((if F.coreGrading Hb q.1 ≤ t then
        Nat.card ((F.tripleW a b).TrianglePoints (F.columnSelection a b
          (fun v => F.coreGrading Hb v.1) t) 0 M x (F.thetaGenerator a b) q)
      else Nat.card ((F.tripleZ a b).TrianglePoints (F.rowSelection a b
          (fun v => F.coreGrading Hb v.1) t) 0 M x (F.thetaGenerator a b) q)) :
        ZMod 2) ≠ 0) :
    F.JoinsBelow Hb a b t p q ∨ F.JoinsAbove Hb a b t p q := by
  have he : (F.classTurns Hb a b t p : ℤ) = a + t - F.coreGrading Hb p.1 :=
    Int.toNat_of_nonneg (by omega)
  have hk : F.classTurns Hb a b t p ≤ a + b ∧
      t = (F.classTurns Hb a b t p : ℤ) - a - baseTurns F.s₀ F.μ Hb (torusParam F.core p.1) := by
    obtain ⟨B, hB⟩ : ∃ B, baseTurns F.s₀ F.μ Hb (torusParam F.core p.1) = B := ⟨_, rfl⟩
    have hA : F.coreGrading Hb p.1 = -B := hB ▸ rfl
    simp only [classTurns, hA, hB] at hlo hhi ⊢
    omega
  have hxmk : x.1 = SymmetricProductSpace.mk fun j => F.winding a b j
      (windingTuple (fun _ => id) F.μ (1 / 2) (1 / 4) a b F.s₀ (torusParam F.core p.1)
        (F.classTurns Hb a b t p) j) := by
    rw [← hx]
    exact (mk_torusParam (c := F.winding a b) x.2.2).symm
  obtain ⟨φ, hφ, hoff⟩ := exists_cutAngle (F := F) a b
  have hoff' : F.winding a b F.μ (Circle.exp φ) ∉ circleSet F.lower ∪ circleSet F.core :=
    not_or.2 ⟨hoff, winding_notMem_core (Ioo_subset_Icc_self hφ)⟩
  split_ifs at hne with hq
  · left
    obtain ⟨⟨ψ, hψ⟩, u⟩ : Nonempty ((F.tripleW a b).TrianglePoints (F.columnSelection a b
        (fun v => F.coreGrading Hb v.1) t) 0 M x (F.thetaGenerator a b) q) :=
      not_isEmpty_iff.1 fun _ => hne (by simp)
    obtain ⟨f, hf, hnn, hmult⟩ := hpos x q ψ ⟨u⟩
    obtain ⟨hfw, -, hjump⟩ := columnSelection_spec hW (isCrossingTuple_torusParam p) hk.1 hk.2
      hxmk hψ.1 hψ.2.2 hmult
    refine ⟨hq, hpq, he, hk.1, f, ⟨by rw [← hxmk]; exact hf, hnn, φ, hφ, hoff',
      hjump φ (Ioo_subset_Icc_self hφ) hoff⟩, hfw⟩
  · right
    obtain ⟨⟨ψ, hψ⟩, u⟩ : Nonempty ((F.tripleZ a b).TrianglePoints (F.rowSelection a b
        (fun v => F.coreGrading Hb v.1) t) 0 M x (F.thetaGenerator a b) q) :=
      not_isEmpty_iff.1 fun _ => hne (by simp)
    obtain ⟨f, hf, hnn, hmult⟩ := hpos x q ψ ⟨u⟩
    obtain ⟨-, hfz, hjump⟩ := rowSelection_spec hW (isCrossingTuple_torusParam p) hk.1 hk.2
      hxmk hψ.1 hψ.2.2 hmult
    refine ⟨not_le.1 hq, hpq, he, hk.1, f, ⟨by rw [← hxmk]; exact hf, hnn, φ, hφ, hoff',
      hjump φ (Ioo_subset_Icc_self hφ) hoff⟩, hfz⟩

end WindingFrame

end FloerAnalysis.Surgery
