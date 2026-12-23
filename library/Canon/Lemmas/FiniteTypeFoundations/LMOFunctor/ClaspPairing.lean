import Canon.Lemmas.FiniteTypeFoundations.Diagrams.GaussianFamily
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.PairingProduct
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.CompositeKernel
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.TGenusKernel

/-!
# The series `λ` of the new circles glued to a row of clasps

The series `λ` of the `2g` new circles, paired along the arcs of the clasps with the product of
`g` series of clasps, are `g` copies of the glued series of the kernel of `T(x₊, x₋)`.

## Main definitions and results

* `JacobiSeries.pairing_prod`: the pairing of products along separate copies.
* `TKernel.genusGlued`: the product of the copies, `TKernel.genusKernel_eq`.
* `CompositeKernel.pairing_middleKernel_clasps`: the theorem.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi StrandChord

namespace JacobiSeries

variable {C C' C₁ C'₁ S : Type}

/-- **The pairing of products along separate copies** is the product of the pairings. -/
theorem pairing_prod : ∀ {n : ℕ} (u : Fin n → C₁ → C) (v : Fin n → C'₁ → C')
    (x : Fin n → JacobiSeries ℚ (C₁ ⊕ S)) (y : Fin n → JacobiSeries ℚ (C'₁ ⊕ S)),
    (∀ i, x i ∈ substantial ℚ (Set.range Sum.inr)) →
      pairing ℚ C C' (S × Fin n) (∏ i, recolour ℚ (Sum.map (u i) fun s => (s, i)) (x i))
          (∏ i, recolour ℚ (Sum.map (v i) fun s => (s, i)) (y i)) =
        ∏ i, recolour ℚ (Sum.map (u i) (v i)) (pairing ℚ C₁ C'₁ S (x i) (y i))
  | 0, u, v, x, y, _ => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty, pairing_one_one]
  | n + 1, u, v, x, y, hx => by
    have hP : ∏ i : Fin n, recolour ℚ (Sum.map (u i.succ) fun s => (s, i)) (x i.succ) ∈
        substantial ℚ (Set.range Sum.inr) :=
      Finset.prod_induction _ (· ∈ substantial ℚ (Set.range Sum.inr))
        (fun _ _ ha hb => mul_mem_substantial ha hb) (one_mem_substantial _) fun i _ =>
          recolour_mem_substantial _ (by rintro (a | a) ⟨b, hb⟩ <;> simp at hb ⊢) (hx i.succ)
    rw [prod_recolour_succ, prod_recolour_succ, pairing_recolour_injective (Equiv.injective _),
      pairing_mul (u 0) id (v 0) id Sum.inl_injective Sum.inr_injective (by simp) (hx 0) hP,
      pairing_prod _ _ _ _ fun i => hx i.succ, Fin.prod_univ_succ, Sum.map_id_id,
      recolour_id_apply]

end JacobiSeries

namespace TKernel

variable (Φ : CompletedChordAlgebra ℚ (Fin 3))

/-- The glued series of `g` copies. -/
def genusGlued (g : ℕ) : JacobiSeries ℚ (Empty ⊕ (((Fin 2 × Fin g) ⊕ Fin g) ⊕ Fin g)) :=
  JacobiSeries.recolour ℚ (Sum.map id (sortColours g))
    (∏ i : Fin g, JacobiSeries.recolour ℚ (Sum.map id fun s => (s, i)) (glued Φ))

/-- The kernel of `g` copies is the normalising unknots times the glued series. -/
theorem genusKernel_eq (g : ℕ) :
    genusKernel Φ g = JacobiSeries.recolour ℚ Sum.inl
      ((Ring.inverse (unknotFactor Φ 1) * Ring.inverse (unknotFactor Φ (-1))) ^ g) *
        genusGlued Φ g := by
  set c := Ring.inverse (unknotFactor Φ 1) * Ring.inverse (unknotFactor Φ (-1)) with hc
  simp only [genusKernel, genusGlued, kernel, ← hc, map_prod, map_mul,
    JacobiSeries.recolour_recolour_apply]
  rw [Finset.prod_mul_distrib]
  refine congrArg (· * _) ((Finset.prod_congr rfl fun i _ => ?_).trans
    ((Finset.prod_const _).trans (by rw [Finset.card_univ, Fintype.card_fin, map_pow])))
  exact congrArg (fun u => JacobiSeries.recolour ℚ u c) (funext fun x => x.elim)

end TKernel

namespace CompositeKernel

variable {g : ℕ}

/-- An arc of the clasps as one of the arcs of its clasp. -/
def claspArc (g : ℕ) : Fin 2 × Fin g ≃ ArcIndex g g where
  toFun p := if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2
  invFun := Sum.elim (fun i => (0, i)) fun i => (1, i)
  left_inv := by rintro ⟨a, i⟩; fin_cases a <;> rfl
  right_inv := by rintro (i | i) <;> rfl

/-- The product of the series of a row of `g` clasps, on the colours of their arcs. -/
def claspRow (Φ : CompletedChordAlgebra ℚ (Fin 3)) (g : ℕ) :
    JacobiSeries ℚ (Empty ⊕ ArcIndex g g) :=
  JacobiSeries.recolour ℚ (Sum.map id (claspArc g))
    (∏ i : Fin g, JacobiSeries.recolour ℚ (Sum.map id fun s => (s, i)) (claspSeries Φ))

/-- The colours of one copy of the glued series among the new circles and the outer arcs. -/
def copyColours (i : Fin g) :
    Empty ⊕ ((Fin 2 ⊕ Fin 1) ⊕ Fin 1) → (Fin 2 × Fin g) ⊕ (Fin g ⊕ Fin g) :=
  Sum.elim Empty.elim (Sum.elim (Sum.elim (fun r => Sum.inl (r, i))
    fun _ => Sum.inr (Sum.inl i)) fun _ => Sum.inr (Sum.inr i))

/-- The series `λ` of the two circles of a clasp. -/
def copySeries : JacobiSeries ℚ ((Empty ⊕ ((Fin 2 ⊕ Fin 1) ⊕ Fin 1)) ⊕ Fin 2) :=
  JacobiSeries.recolour ℚ (Equiv.sumAssoc Empty ((Fin 2 ⊕ Fin 1) ⊕ Fin 1) (Fin 2)).symm
    TKernel.bchKernel

/-- In it no strut joins two arcs of the clasp. -/
theorem copySeries_mem_substantial :
    copySeries ∈ JacobiSeries.substantial ℚ (Set.range Sum.inr) := by
  simp only [copySeries, TKernel.bchKernel, map_mul, JacobiSeries.recolour_recolour_apply]
  refine JacobiSeries.mul_mem_substantial
    (JacobiSeries.recolour_mem_substantial _ ?_ bchOpen_mem_substantial)
    (JacobiSeries.recolour_mem_substantial _ ?_ bchOpen_mem_substantial) <;>
  · rintro i ⟨m, hm⟩
    fin_cases i <;> simp [TKernel.bchColours] at hm ⊢

/-- The series `λ` of all new circles are those of the copies. -/
theorem middleKernel_eq (g : ℕ) :
    JacobiSeries.recolour ℚ (Equiv.sumAssoc (Fin 2 × Fin g) (Fin g ⊕ Fin g) (ArcIndex g g)).symm
        (middleKernel g) =
      JacobiSeries.recolour ℚ (Sum.map id (claspArc g))
        (∏ i : Fin g, JacobiSeries.recolour ℚ (Sum.map (copyColours i) fun s => (s, i))
          copySeries) := by
  simp only [middleKernel, copySeries, TKernel.bchKernel, map_prod, map_mul,
    JacobiSeries.recolour_recolour_apply, Fintype.prod_prod_type, Fin.prod_univ_two,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 1 <;>
    exact congrArg (fun u => JacobiSeries.recolour ℚ u bchOpen)
      (funext fun j => by fin_cases j <;> rfl)

/-- The colours of the glued series among the new circles and the outer arcs. -/
def gluedTarget :
    Empty ⊕ (((Fin 2 × Fin g) ⊕ Fin g) ⊕ Fin g) → ((Fin 2 × Fin g) ⊕ (Fin g ⊕ Fin g)) ⊕ Empty :=
  Sum.elim Sum.inr (Sum.inl ∘ Equiv.sumAssoc (Fin 2 × Fin g) (Fin g) (Fin g))

/-- **The series `λ` glued to the clasps** are the glued series of the kernel. -/
theorem pairing_middleKernel_clasps (Φ : CompletedChordAlgebra ℚ (Fin 3)) (g : ℕ) :
    JacobiSeries.pairing ℚ ((Fin 2 × Fin g) ⊕ (Fin g ⊕ Fin g)) Empty (ArcIndex g g)
        (JacobiSeries.recolour ℚ
          (Equiv.sumAssoc (Fin 2 × Fin g) (Fin g ⊕ Fin g) (ArcIndex g g)).symm (middleKernel g))
        (claspRow Φ g) =
      JacobiSeries.recolour ℚ gluedTarget (TKernel.genusGlued Φ g) := by
  rw [middleKernel_eq, claspRow, JacobiSeries.pairing_recolour_injective (Equiv.injective _),
    JacobiSeries.pairing_prod _ _ _ _ fun _ => copySeries_mem_substantial]
  simp only [TKernel.genusGlued, TKernel.glued, copySeries, map_prod,
    JacobiSeries.recolour_recolour_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  refine congrArg (fun u => JacobiSeries.recolour ℚ u _) (funext fun x => ?_)
  rcases x with (x | (x | x) | x) | x
  all_goals first | exact x.elim | rfl

end CompositeKernel

end FiniteTypeFoundations

end
