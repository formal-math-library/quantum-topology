/-
Chord types of a disc system and the greatest set of them that continues to both sides.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.DiscSystem
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Set.Card
import Mathlib.Logic.Relation

/-!
# Chord types of a disc system

A chord type is an ordered pair of two edges of a disc.  On either side of the disc it has two
faces; another side of a disc that touches both of them carries a partner chord.  The set `chords`
is the greatest one in which every chord has a partner on each side: it holds every chord in
which a normal band crosses a disc.  A periodic sequence of sides with the edges that follow it
round gives the polygons of the solid tori.

## Main definitions

* `SkeinStructure.Guts.DiscSystem.edgeFace`: the face beside an edge.
* `SkeinStructure.Guts.DiscSystem.Chord`, `SkeinStructure.Guts.DiscSystem.Partner`.
* `SkeinStructure.Guts.DiscSystem.chords`: the greatest set closed under partners on both sides.
* `SkeinStructure.Guts.DiscSystem.Joined`: chords joined by partners in that set.
* `SkeinStructure.Guts.DiscSystem.IsFacial`, `SkeinStructure.Guts.DiscSystem.Crosses`,
  `SkeinStructure.Guts.DiscSystem.partners`.
* `SkeinStructure.Guts.DiscSystem.IsCylinder`, `SkeinStructure.Guts.DiscSystem.polygon`.
-/

open Set Metric

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ} (D : DiscSystem P m)

/-- The middle point of the edge `j` of the disc `i`, the edges being counted anticlockwise from
the one that starts at `1`. -/
def edgePoint (i : Fin m) (j : Fin (D.sides i)) : closedBall (0 : ℂ) 1 :=
  ⟨Circle.exp (Real.pi * (2 * (j : ℕ) + 1 / 2) / D.sides i),
    mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩

/-- The middle point of an edge lies on an edge. -/
theorem edgePoint_mem_edges (i : Fin m) (j : Fin (D.sides i)) : D.edgePoint i j ∈ D.edges i := by
  refine ⟨Circle.norm_coe _, ?_⟩
  have hk : (D.sides i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.pos_iff_ne_zero.1 j.pos)
  have e : (D.edgePoint i j : ℂ) ^ D.sides i = Circle.exp (Real.pi / 2) := by
    simp only [edgePoint]
    rw [← Circle.coe_pow, ← Circle.exp_nsmul, nsmul_eq_mul,
      Circle.exp_eq_exp.2 ⟨(j : ℕ), ?_⟩]
    field_simp
    push_cast
    ring
  rw [e, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_two]
  exact zero_le_one

/-- The face beside the side `b` of the disc `i` at the edge `j`. -/
def edgeFace (i : Fin m) (b : Bool) (j : Fin (D.sides i)) : Set X :=
  D.face (D.side i b (D.edgePoint i j))

/-- A chord type: an ordered pair of two edges of a disc. -/
@[ext]
structure Chord (D : DiscSystem P m) where
  /-- The disc. -/
  disc : Fin m
  /-- The first edge. -/
  fst : Fin (D.sides disc)
  /-- The second edge. -/
  snd : Fin (D.sides disc)
  ne : fst ≠ snd

variable {D}

/-- The chord with its ends exchanged. -/
def Chord.swap (c : D.Chord) : D.Chord :=
  ⟨c.disc, c.snd, c.fst, c.ne.symm⟩

/-- Exchanging the ends twice gives the chord back. -/
@[simp]
theorem Chord.swap_swap (c : D.Chord) : c.swap.swap = c :=
  rfl

instance : Finite D.Chord :=
  Finite.of_injective
    (fun c : D.Chord => (⟨c.disc, (c.fst, c.snd)⟩ : Σ i, Fin (D.sides i) × Fin (D.sides i)))
    fun c d h => by
      cases c
      cases d
      obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_heq h)
      rfl

/-- The chord `c` on the side `b` and the chord `d` on the side `b'` are partners: two different
sides lying on one ordered pair of faces. -/
def Partner (c : D.Chord) (b : Bool) (d : D.Chord) (b' : Bool) : Prop :=
  (c.disc, b) ≠ (d.disc, b') ∧ D.edgeFace c.disc b c.fst = D.edgeFace d.disc b' d.fst ∧
    D.edgeFace c.disc b c.snd = D.edgeFace d.disc b' d.snd

/-- Being partners is symmetric. -/
theorem Partner.symm {c d : D.Chord} {b b' : Bool} (h : Partner c b d b') :
    Partner d b' c b :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

/-- Exchanging the ends respects partners and joins. -/
theorem Partner.swap {c d : D.Chord} {b b' : Bool} (h : Partner c b d b') :
    Partner c.swap b d.swap b' :=
  ⟨h.1, h.2.2, h.2.1⟩

variable (D) in
/-- A set of chords is closed under partners when each has one in the set on both sides. -/
def IsPartnerClosed (S : Set D.Chord) : Prop :=
  ∀ c ∈ S, ∀ b, ∃ d ∈ S, ∃ b', Partner c b d b'

variable (D) in
/-- The greatest set of chords closed under partners. -/
def chords : Set D.Chord :=
  ⋃₀ {S | D.IsPartnerClosed S}

/-- A set closed under partners lies in the greatest one. -/
theorem IsPartnerClosed.subset_chords {S : Set D.Chord} (hS : D.IsPartnerClosed S) :
    S ⊆ D.chords :=
  subset_sUnion_of_mem hS

/-- The greatest set is closed under partners. -/
theorem isPartnerClosed_chords : D.IsPartnerClosed D.chords := by
  rintro c ⟨S, hS, hc⟩ b
  obtain ⟨d, hd, b', h⟩ := hS c hc b
  exact ⟨d, hS.subset_chords hd, b', h⟩

/-- The greatest set holds a chord with its ends exchanged. -/
theorem swap_mem_chords {c : D.Chord} (hc : c ∈ D.chords) : c.swap ∈ D.chords := by
  refine IsPartnerClosed.subset_chords ?_ (mem_image_of_mem Chord.swap hc)
  rintro _ ⟨e, he, rfl⟩ b
  obtain ⟨d, hd, b', h⟩ := isPartnerClosed_chords e he b
  exact ⟨d.swap, mem_image_of_mem _ hd, b', h.swap⟩

/-- The sides that carry in the greatest set a partner of `c` on the side `b`.  With the side
itself these are the sides round the pair of faces; two or more partners make a prism. -/
def partners (c : D.Chord) (b : Bool) : Set (Fin m × Bool) :=
  {w | ∃ d ∈ D.chords, Partner c b d w.2 ∧ d.disc = w.1}

/-- A chord of the greatest set has a partner on each side. -/
theorem partners_nonempty {c : D.Chord} (hc : c ∈ D.chords) (b : Bool) :
    (partners c b).Nonempty := by
  obtain ⟨d, hd, b', h⟩ := isPartnerClosed_chords c hc b
  exact ⟨(d.disc, b'), d, hd, h, rfl⟩

variable (D) in
/-- One step between chords of the greatest set: a partner, or the same chord reversed. -/
def Step (c d : D.Chord) : Prop :=
  c ∈ D.chords ∧ d ∈ D.chords ∧ (d = c.swap ∨ ∃ b b', Partner c b d b')

variable (D) in
/-- Chords joined by steps in the greatest set, the pairs of ends taken without order. -/
def Joined : D.Chord → D.Chord → Prop :=
  Relation.EqvGen D.Step

/-- Exchanging the ends respects partners and joins. -/
theorem Joined.swap {c : D.Chord} (hc : c ∈ D.chords) : D.Joined c c.swap :=
  Relation.EqvGen.rel _ _ ⟨hc, swap_mem_chords hc, Or.inl rfl⟩

/-- A chord between neighbouring edges, across one gap. -/
def IsFacial (c : D.Chord) : Prop :=
  (c.snd : ℕ) = ((c.fst : ℕ) + 1) % D.sides c.disc ∨
    (c.fst : ℕ) = ((c.snd : ℕ) + 1) % D.sides c.disc

/-- Two chords of one disc cross: their four ends differ and alternate round the rim. -/
def Crosses (c d : D.Chord) : Prop :=
  c.disc = d.disc ∧ (c.fst : ℕ) ≠ d.fst ∧ (c.fst : ℕ) ≠ d.snd ∧ (c.snd : ℕ) ≠ d.fst ∧
    (c.snd : ℕ) ≠ d.snd ∧
    ((min (c.fst : ℕ) c.snd < d.fst ∧ (d.fst : ℕ) < max (c.fst : ℕ) c.snd) ↔
      ¬(min (c.fst : ℕ) c.snd < d.snd ∧ (d.snd : ℕ) < max (c.fst : ℕ) c.snd))

/-- A sequence of sides, each the one by which a disc is left, is a loop: it is periodic and
never returns at once through the side by which it came. -/
def IsLoop (γ : ℤ → Fin m × Bool) : Prop :=
  (∃ p : ℕ, 0 < p ∧ Function.Periodic γ (p : ℤ)) ∧
    ∀ n, ((γ (n + 1)).1, !(γ (n + 1)).2) ≠ γ n

variable (D) in
/-- Edges following a sequence of sides: consecutive ones lie on one face of the ball between
the two discs. -/
def IsLift (γ : ℤ → Fin m × Bool) (e : ∀ n, Fin (D.sides (γ n).1)) : Prop :=
  ∀ n, D.edgeFace (γ n).1 (γ n).2 (e n) =
    D.edgeFace (γ (n + 1)).1 (!(γ (n + 1)).2) (e (n + 1))

variable (D) in
/-- The edges of the `n`th disc of a sequence that follow all of it. -/
def polygon (γ : ℤ → Fin m × Bool) (n : ℤ) : Set (Fin (D.sides (γ n).1)) :=
  {j | ∃ e, D.IsLift γ e ∧ e n = j}

variable (D) in
/-- A loop of sides with three edges or more following it: the core of a solid torus. -/
def IsCylinder (γ : ℤ → Fin m × Bool) : Prop :=
  IsLoop γ ∧ 3 ≤ (D.polygon γ 0).ncard

end SkeinStructure.Guts.DiscSystem

end
