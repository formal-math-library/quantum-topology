import Canon.CobordismSingularities.Collar.Proofs.Slice

/-!
# The product of a link with the standard end

The standard end is the framed bordism given by the origin of `ℝ^∞` at the times `1/2` before the
direction `c`, a cylinder in the later directions framed by these directions in the order of
`slots`: the radial one last.  Its product with a link is the link with its coordinates moved,
as a link is a cylinder in the same directions.

## Main definitions

* `CobordismSingularities.Collar.standardEnd B c m`: the graph of the standard end.

## Main results

* `CobordismSingularities.Collar.linkProduct_standardEnd`: its product with a cylindrical graph.
-/

open Bundle HigherBord

noncomputable section

namespace CobordismSingularities.Collar

variable {m c d : ℕ} {X F : Type} {E : X → Type}

/-- The graph of the standard end over the times `B`: the origin at the times that are `1/2` before
`c`, with the vectors that have times from `c` on, framed by these times. -/
def standardEnd (B : Set ((Fin d → ℝ) × ExtSimplex 0)) (c m : ℕ) :
    Set (GraphInf (EuclideanSpace ℝ (Fin (m + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (m + 1)))) d 0) :=
  {z | z.1.1.1 = 0 ∧ (∀ i : Fin d, (i : ℕ) < c → z.1.1.2.1 i = 1 / 2) ∧ z.1.1.2 ∈ B ∧
    z.1.2.1 = 0 ∧ z.1.2.2 = slots c z.2.snd}

/-- Placing the zero sequence in selected coordinates gives zero. -/
theorem push_zero_seq (ι : ℕ → ℕ) : push ι 0 = 0 := by
  funext p
  simp only [push, Function.extend]
  split_ifs <;> rfl

/-- A parameter of the extended simplex of dimension `0` is the only one. -/
theorem extSimplex_zero_eq (s s' : ExtSimplex 0) : s = s' := by
  refine Subtype.ext (funext fun i => ?_)
  have h : ∑ j, s.1 j = 1 := s.2
  have h' : ∑ j, s'.1 j = 1 := s'.2
  rw [Fin.sum_univ_one] at h h'
  rw [Fin.fin_one_eq_zero i, h, h']

/-- The product of the standard end and a cylindrical graph is the graph with its coordinates
moved. -/
theorem linkProduct_standardEnd (ι L : ℕ → ℕ) (hdm : c + (m + 1) = d)
    {B : Set ((Fin d → ℝ) × ExtSimplex 0)} {GE : Set (GraphInf F E d 0)}
    (hB : ∀ z ∈ GE, z.1.1.2 ∈ B)
    (hearly : ∀ z ∈ GE, ∀ i : Fin d, (i : ℕ) < c → z.1.1.2.1 i = 1 / 2 ∧ z.1.2.2 i = 0)
    (hinv : ∀ z ∈ GE, ∀ t : Fin d → ℝ, (∀ i : Fin d, (i : ℕ) < c → t i = 1 / 2) →
      (t, z.1.1.2.2) ∈ B → (((z.1.1.1, t, z.1.1.2.2), z.1.2), z.2) ∈ GE) :
    linkProduct ι L c (standardEnd B c m) GE =
      (fun z => (((push L z.1.1.1, z.1.1.2), (push L z.1.2.1, z.1.2.2)), z.2)) '' GE := by
  ext z
  constructor
  · rintro ⟨zW, ⟨hx, ht, hbox, hvx, hvt⟩, zE, hE, h1, h2, h3, h4⟩
    rw [hx, push_zero_seq, zero_add] at h1
    rw [hvx, push_zero_seq, zero_add] at h2
    refine ⟨(((zE.1.1.1, zW.1.1.2.1, zE.1.1.2.2), zE.1.2), zE.2),
      hinv zE hE _ ht (extSimplex_zero_eq zW.1.1.2.2 zE.1.1.2.2 ▸ hbox), ?_⟩
    refine Prod.ext (Prod.ext ?_ ?_) h4.symm
    · rw [h1]
      exact Prod.ext rfl (Prod.ext rfl (extSimplex_zero_eq _ _))
    · rw [h2]
      exact Prod.ext rfl (h3.trans hvt.symm)
  · rintro ⟨zE, hE, rfl⟩
    have ht := fun i hi => (hearly zE hE i hi).1
    have hw := slots_unslots hdm zE.1.2.2 fun i hi => (hearly zE hE i hi).2
    let u : EuclideanSpace ℝ (Fin (m + 1)) := unslots hdm zE.1.2.2
    refine ⟨((((0 : ℕ → ℝ), zE.1.1.2), ((0 : ℕ → ℝ), zE.1.2.2)), ⟨PUnit.unit, u⟩),
      ⟨rfl, ht, hB zE hE, rfl, hw.symm⟩, zE, hE, ?_, ?_, hw.symm, rfl⟩
    · simp [push_zero_seq]
    · simp [push_zero_seq]

end CobordismSingularities.Collar
