/-
The maps that make up a broken configuration and the separation of different configurations.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.EndsReduction
import Canon.Lemmas.FloerAnalysis.ISO.DualDisk
import Canon.Lemmas.FloerAnalysis.TRI.RestrictedCounts
import Canon.Lemmas.FloerAnalysis.TRI.VertexParity

/-!
# Broken configurations of a triangle and a disc

A broken configuration consists of a counted disc up to translation and a counted point at one
vertex.  It is read as a vertex, a triangle and one disc of the orbit in the coordinates that put
the vertex on top, so half-turned at the two incoming vertices.  These data determine the
configuration (Ozsváth and Szabó, proof of Theorem 8.12).

## Main definitions

* `FloerAnalysis.MultiDiagram.breakingVertex`, `FloerAnalysis.MultiDiagram.breakingPoint`,
  `FloerAnalysis.MultiDiagram.breakingDisc`: the data.

## Main results

* `FloerAnalysis.MultiDiagram.breakingDisc_spec`: the ends of the data.
* `FloerAnalysis.MultiDiagram.eq_of_breaking_data`: they determine the configuration.
-/

open Set Metric HeegaardFloer
open scoped Manifold

noncomputable section

namespace FloerAnalysis

section Maps

variable {X : Type*}

/-- The values of a Whitney triangle at the vertices. -/
theorem IsWhitneyTriangle.apply_vertexPoint [TopologicalSpace X] {Tα Tβ Tγ : Set X} {x y v : X}
    {u : C(closedBall (0 : ℂ) 1, X)} (hu : IsWhitneyTriangle Tα Tβ Tγ x y v u) (k : Fin 3) :
    u (vertexPoint k) = ![v, y, x] k := by
  fin_cases k
  exacts [hu.2.2.1 _ rfl, hu.2.1 _ rfl, hu.1 _ rfl]

end Maps

namespace MultiDiagram

variable {n : ℕ} (D : MultiDiagram n) {i j l : Fin n}
  {Jij Jjl Jil : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  {S : ∀ x y v, D.TriClass (i := i) (j := j) (l := l) x y v → Prop} {μ : ℤ}
  {M : ∀ x y v, D.TriClass (i := i) (j := j) (l := l) x y v → Type}
  {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}

/-- One disc of a counted orbit. -/
def discRep {a b : Fin n} {P : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    {p q : D.Generator a b} (O : D.DiscPoints P p q) :
    C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) :=
  O.2.2.choose

/-- It is a holomorphic disc of the class and its orbit is the given one. -/
theorem discRep_spec {a b : Fin n} {P : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    {p q : D.Generator a b} (O : D.DiscPoints P p q) :
    D.discRep O ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) P (torus (range ∘ D.curve a))
        (torus (range ∘ D.curve b)) p.1 q.1 O.1.1 ∧
      (O.2 : Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)) =
        {w | IsTranslate (D.discRep O) w} :=
  O.2.2.choose_spec

/-- It is not constant. -/
theorem exists_discRep_ne {a b : Fin n} (hab : a ≠ b)
    {P : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    {p q : D.Generator a b} (O : D.DiscPoints P p q) :
    ∃ c c', D.discRep O c ≠ D.discRep O c' := by
  obtain ⟨⟨-, h, hk, -⟩, -⟩ := D.discRep_spec O
  exact GLUA.exists_ne_of_isMaslovIndex (D.isCurveFamily_curve a) (D.isCurveFamily_curve b)
    (D.transverse a b hab) p.2 O.1.2.2 one_ne_zero h hk

/-- Counted orbits with translated discs are equal. -/
theorem eq_of_isTranslate_discRep {a b : Fin n} {P : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    {p q : D.Generator a b} {O O' : D.DiscPoints P p q}
    (h : IsTranslate (D.discRep O') (D.discRep O)) : O = O' := by
  obtain ⟨hO, eO⟩ := D.discRep_spec O
  obtain ⟨hO', eO'⟩ := D.discRep_spec O'
  obtain ⟨τ, hτ⟩ := GLUB.exists_translate_eq h
  have hw := translate_mem_moduliSpace hO' τ
  rw [hτ] at hw
  obtain ⟨-, h₁, hk₁, -⟩ := hO
  obtain ⟨-, h₂, hk₂, -⟩ := hw
  obtain ⟨⟨φ, hφ⟩, ⟨A, hA⟩⟩ := O
  obtain ⟨⟨φ', hφ'⟩, ⟨A', hA'⟩⟩ := O'
  obtain rfl : φ = φ' := hk₁.symm.trans hk₂
  obtain rfl : A = A' := eO.trans ((IsTranslate.setOf_eq h).trans eO'.symm)
  rfl

/-- The vertex of a configuration. -/
def breakingVertex : D.TriangleBreakings Jij Jjl Jil S μ M x y v → Fin 3
  | .inl (.inl _) => 2
  | .inl (.inr _) => 1
  | .inr _ => 0

/-- A function of the points, at the point of a configuration. -/
def breakingPoint {α : Type*} (f : ∀ p q m c, M p q m c → α) :
    D.TriangleBreakings Jij Jjl Jil S μ M x y v → α
  | .inl (.inl t) => f _ _ _ _ t.2.2.2
  | .inl (.inr t) => f _ _ _ _ t.2.2.2
  | .inr t => f _ _ _ _ t.2.1.2

/-- One disc of a configuration, read with the vertex below. -/
def breakingDisc : D.TriangleBreakings Jij Jjl Jil S μ M x y v →
    C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)
  | .inl (.inl t) => Duality.halfTurn (D.discRep t.2.1)
  | .inl (.inr t) => Duality.halfTurn (D.discRep t.2.1)
  | .inr t => D.discRep t.2.2

variable (ev : ∀ p q m c, M p q m c → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
  (hev : ∀ p q m c a, ∃ h : IsWhitneyTriangle (torus (range ∘ D.curve i))
    (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) p.1 q.1 m.1 (ev p q m c a), Quot.mk _ ⟨ev p q m c a, h⟩ = c)

include hev in
/-- **The ends of the data.**  At the vertex before that of the configuration the triangle has
the value of the class, the disc leads from its value at the vertex to that of the class and is
not constant, and the triangle has different values at the two vertices. -/
theorem breakingDisc_spec (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (t : D.TriangleBreakings Jij Jjl Jil S μ M x y v) :
    let P := D.breakingVertex t
    let U := D.breakingPoint ev t
    U (vertexPoint (P - 1)) = ![v.1, y.1, x.1] (P - 1) ∧
      U (vertexPoint (P - 1)) ≠ U (vertexPoint P) ∧
      D.breakingDisc t (vertexPoint 2) = U (vertexPoint P) ∧
      D.breakingDisc t (vertexPoint 0) = ![v.1, y.1, x.1] P ∧
      ∃ c c', D.breakingDisc t c ≠ D.breakingDisc t c' := by
  intro P U
  have hT := fun p => D.notMem_torus_of_mem (p := p) hij hjl hil
  rcases t with ((⟨p, O, ⟨ψ, a⟩⟩ | ⟨q, O, ⟨ψ, a⟩⟩) | ⟨m, ⟨ψ, a⟩, O⟩) <;>
    obtain ⟨h, -⟩ := hev _ _ _ _ a <;>
    obtain ⟨⟨-, hD, -, -⟩, -⟩ := D.discRep_spec O
  · refine ⟨h.apply_vertexPoint _, h.apply_vertexPoint_ne hT _, ?_, ?_, ?_⟩
    · exact (Duality.isWhitneyDisk_halfTurn hD).1 _ rfl |>.trans (h.apply_vertexPoint 2).symm
    · exact (Duality.isWhitneyDisk_halfTurn hD).2.1 _ rfl
    · obtain ⟨c, c', hc⟩ := D.exists_discRep_ne hij O
      exact ⟨Duality.negDisk c, Duality.negDisk c', fun e => hc ((congrArg (D.discRep O)
        (Subtype.ext (neg_neg (c : ℂ)).symm)).trans (e.trans (congrArg (D.discRep O)
          (Subtype.ext (neg_neg (c' : ℂ))))))⟩
  · refine ⟨h.apply_vertexPoint _, h.apply_vertexPoint_ne hT _, ?_, ?_, ?_⟩
    · exact (Duality.isWhitneyDisk_halfTurn hD).1 _ rfl |>.trans (h.apply_vertexPoint 1).symm
    · exact (Duality.isWhitneyDisk_halfTurn hD).2.1 _ rfl
    · obtain ⟨c, c', hc⟩ := D.exists_discRep_ne hjl O
      exact ⟨Duality.negDisk c, Duality.negDisk c', fun e => hc ((congrArg (D.discRep O)
        (Subtype.ext (neg_neg (c : ℂ)).symm)).trans (e.trans (congrArg (D.discRep O)
          (Subtype.ext (neg_neg (c' : ℂ))))))⟩
  · exact ⟨h.apply_vertexPoint _, h.apply_vertexPoint_ne hT _,
      (hD.1 _ rfl).trans (h.apply_vertexPoint 0).symm, hD.2.1 _ rfl, D.exists_discRep_ne hil O⟩

include hev in
/-- **The data determine the configuration**, given injective data of the points. -/
theorem eq_of_breaking_data {par : ∀ p q m c, M p q m c → ℝ}
    (hinj : ∀ p q m c (a a' : M p q m c), ev p q m c a = ev p q m c a' →
      par p q m c a = par p q m c a' → a = a')
    {t t' : D.TriangleBreakings Jij Jjl Jil S μ M x y v}
    (hP : D.breakingVertex t = D.breakingVertex t')
    (hU : D.breakingPoint ev t = D.breakingPoint ev t')
    (hτ : D.breakingPoint par t = D.breakingPoint par t')
    (hF : IsTranslate (D.breakingDisc t') (D.breakingDisc t)) : t = t' := by
  have hpt : ∀ {p q m} (A A' : D.TrianglePoints S μ M p q m),
      ev _ _ _ _ A.2 = ev _ _ _ _ A'.2 → par _ _ _ _ A.2 = par _ _ _ _ A'.2 → A = A' := by
    rintro p q m ⟨⟨c, hc⟩, a⟩ ⟨⟨c', hc'⟩, a'⟩ he hp
    obtain ⟨h, hk⟩ := hev _ _ _ _ a
    obtain ⟨h', hk'⟩ := hev _ _ _ _ a'
    obtain rfl : c = c' := (hk.symm.trans (congrArg (Quot.mk _) (Subtype.ext he))).trans hk'
    obtain rfl := hinj _ _ _ _ a a' he hp
    rfl
  rcases t with ((⟨p, O, A⟩ | ⟨p, O, A⟩) | ⟨p, A, O⟩) <;>
    rcases t' with ((⟨p', O', A'⟩ | ⟨p', O', A'⟩) | ⟨p', A', O'⟩) <;>
    simp only [breakingVertex, Fin.reduceEq] at hP <;>
    simp only [breakingPoint, breakingDisc] at hU hτ hF <;>
    obtain ⟨h, -⟩ := hev _ _ _ _ A.2 <;> obtain ⟨h', -⟩ := hev _ _ _ _ A'.2
  · obtain rfl : p = p' := Subtype.ext
      (((h.apply_vertexPoint 2).symm.trans (DFunLike.congr_fun hU _)).trans
        (h'.apply_vertexPoint 2))
    have hF' := Duality.isTranslate_halfTurn hF
    rw [Duality.halfTurn_halfTurn, Duality.halfTurn_halfTurn] at hF'
    rw [D.eq_of_isTranslate_discRep hF', hpt A A' hU hτ]
  · obtain rfl : p = p' := Subtype.ext
      (((h.apply_vertexPoint 1).symm.trans (DFunLike.congr_fun hU _)).trans
        (h'.apply_vertexPoint 1))
    have hF' := Duality.isTranslate_halfTurn hF
    rw [Duality.halfTurn_halfTurn, Duality.halfTurn_halfTurn] at hF'
    rw [D.eq_of_isTranslate_discRep hF', hpt A A' hU hτ]
  · obtain rfl : p = p' := Subtype.ext
      (((h.apply_vertexPoint 0).symm.trans (DFunLike.congr_fun hU _)).trans
        (h'.apply_vertexPoint 0))
    rw [D.eq_of_isTranslate_discRep hF, hpt A A' hU hτ]

end MultiDiagram

end FloerAnalysis
