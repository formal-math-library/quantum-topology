import Canon.FiniteTypeFoundations.JacobiCategory.Parts
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.PairingWick

/-!
# Degrees in a pairing

When the first diagram has no strut with both ends in the glued colours, each glued leg of it
sits at a vertex or at a strut whose other end is kept, so the degree of both diagrams is bounded
by four times the degree of the result.

## Main definitions and results

* `DiagramSpace.degreeTrunc N`: the terms of degree less than `N`.
* `DiagramSpace.degreeProj_pairing_left`, `degreeProj_pairing_right`: only bounded degrees count.
* `DiagramSpace.degreeProj_recolour`.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi

namespace DiagramSpace

universe u

variable {k : Type u} [CommRing k] {C C' D S : Type}

section count

variable {V L M : Type} {c : L → C ⊕ S} {d : M → C' ⊕ S}

/-- The legs of the first family that stay. -/
abbrev KeptLeg (c : L → C ⊕ S) : Type := {l : L // ¬ (c l).isRight}

/-- The legs left by a way of gluing are the kept legs of the two families. -/
def ColourBijection.fixedEquiv (φ : ColourBijection c d) :
    {z : L ⊕ M // φ.matching z = z} ≃ KeptLeg c ⊕ KeptLeg d where
  toFun
    | ⟨Sum.inl a, h⟩ => Sum.inl ⟨a, φ.not_isRight_of_inl h⟩
    | ⟨Sum.inr b, h⟩ => Sum.inr ⟨b, φ.not_isRight_of_inr h⟩
  invFun := Sum.elim (fun a => ⟨Sum.inl a.1, by simp [ColourBijection.matching, a.2]⟩)
    fun b => ⟨Sum.inr b.1, by simp [ColourBijection.matching, b.2]⟩
  left_inv := by rintro ⟨a | b, h⟩ <;> rfl
  right_inv := by rintro (a | b) <;> rfl

/-- In a substantial diagram a glued leg sits at a vertex or across from a kept leg, so there are
at most as many glued legs as slots at vertices and kept legs. -/
theorem card_glueLeg_le [Fintype V] [Fintype L] (G : Diagram V L)
    (hG : IsSubstantial (Set.range Sum.inr) G c) :
    Fintype.card (GlueLeg c) ≤ 3 * Fintype.card V + Fintype.card (KeptLeg c) := by
  classical
  have h : ∀ a : GlueLeg c, ∃ z : (V × Fin 3) ⊕ KeptLeg c,
      G.pair (Sum.inr a.1) = Sum.map id Subtype.val z := by
    intro a
    rcases hp : G.pair (Sum.inr a.1) with q | l
    · exact ⟨Sum.inl q, rfl⟩
    · refine ⟨Sum.inr ⟨l, fun hl => ?_⟩, rfl⟩
      obtain ⟨s, hs⟩ := Sum.isRight_iff.mp a.2
      obtain ⟨t, ht⟩ := Sum.isRight_iff.mp hl
      exact hG a.1 l hp ⟨⟨s, hs.symm⟩, ⟨t, ht.symm⟩⟩
  choose f hf using h
  have hinj : Function.Injective f := fun a b e => Subtype.ext <| Sum.inr_injective <|
    G.pair.injective ((hf a).trans ((congrArg _ e).trans (hf b).symm))
  have := Fintype.card_le_of_injective f hinj
  rwa [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, mul_comm] at this

open Classical in
/-- The legs of a family are the glued and the kept ones. -/
theorem card_glueLeg_add [Fintype L] (c : L → C ⊕ S) :
    Fintype.card (GlueLeg c) + Fintype.card (KeptLeg c) = Fintype.card L := by
  rw [← Fintype.card_sum]
  exact Fintype.card_congr (Equiv.sumCompl _)

end count

/-- **Only bounded degrees contribute** to a pairing, on two diagrams. -/
theorem degreeProj_pairing_of {V W L M : Type} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] [Fintype L] [DecidableEq L] [Fintype M] [DecidableEq M] {c : L → C ⊕ S}
    {d : M → C' ⊕ S} (G : Diagram V L) (H : Diagram W M)
    (hG : IsSubstantial (Set.range Sum.inr) G c) {n : ℕ}
    (hdeg : 8 * n < Fintype.card V + Fintype.card L ∨
      8 * n < Fintype.card W + Fintype.card M) :
    degreeProj n (pairing k C C' S (of k G c) (of k H d)) = 0 := by
  classical
  rw [pairing_of_of, map_sum]
  refine Finset.sum_eq_zero fun φ _ => ?_
  rw [map_smul, degreeProj_of, if_neg, smul_zero]
  have h1 := card_glueLeg_le G hG
  have h2 := card_glueLeg_add c
  have h3 := card_glueLeg_add d
  have h4 := Fintype.card_congr φ.1
  rw [Fintype.card_sum, Fintype.card_congr φ.fixedEquiv, Fintype.card_sum]
  omega

variable (k C) in
/-- The terms of degree less than `N`. -/
def degreeTrunc (N : ℕ) : DiagramSpace k C →ₗ[k] DiagramSpace k C :=
  ∑ i ∈ Finset.range N, degreeProj i

/-- The truncation of a diagram. -/
theorem degreeTrunc_of {V L : Type} [Fintype V] [Fintype L] (N : ℕ) (G : Diagram V L)
    (col : L → C) :
    degreeTrunc k C N (of k G col) =
      if Fintype.card V + Fintype.card L < 2 * N then of k G col else 0 := by
  obtain ⟨r, hr⟩ := even_card_vertices G
  simp only [degreeTrunc, LinearMap.sum_apply, degreeProj_of]
  rw [Finset.sum_congr rfl fun i _ => if_congr
    (show Fintype.card V + Fintype.card L = 2 * i ↔ r = i by omega) rfl rfl,
    Finset.sum_ite_eq]
  exact if_congr (Finset.mem_range.trans (by omega)) rfl rfl

/-- **Only bounded degrees of the first factor contribute.** -/
theorem degreeProj_pairing_left {N n : ℕ} (hN : 4 * n < N) {x : DiagramSpace k (C ⊕ S)}
    (hx : x ∈ substantialPart k (Set.range Sum.inr)) (y : DiagramSpace k (C' ⊕ S)) :
    degreeProj n (pairing k C C' S (degreeTrunc k _ N x) y) =
      degreeProj n (pairing k C C' S x y) := by
  classical
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, l, G, c, hG, rfl⟩ := hx
    rw [degreeTrunc_of]
    split_ifs with h
    · rfl
    · rw [map_zero, LinearMap.zero_apply, map_zero]
      refine (LinearMap.congr_fun (f := (degreeProj n).comp (pairing k C C' S (of k G c)))
        (g := 0) (hom_ext fun m M _ _ H d => ?_) y).symm
      exact degreeProj_pairing_of G H hG (Or.inl (by omega))
  | zero => simp
  | add a b _ _ ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | smul r a _ ha => simp only [map_smul, LinearMap.smul_apply, ha]

/-- **Only bounded degrees of the second factor contribute.** -/
theorem degreeProj_pairing_right {N n : ℕ} (hN : 4 * n < N) {x : DiagramSpace k (C ⊕ S)}
    (hx : x ∈ substantialPart k (Set.range Sum.inr)) (y : DiagramSpace k (C' ⊕ S)) :
    degreeProj n (pairing k C C' S x (degreeTrunc k _ N y)) =
      degreeProj n (pairing k C C' S x y) := by
  classical
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, l, G, c, hG, rfl⟩ := hx
    refine LinearMap.congr_fun
      (f := ((degreeProj n).comp (pairing k C C' S (of k G c))).comp (degreeTrunc k _ N))
      (g := (degreeProj n).comp (pairing k C C' S (of k G c)))
      (hom_ext fun m M _ _ H d => ?_) y
    rw [LinearMap.comp_apply, degreeTrunc_of]
    split_ifs with h
    · rfl
    · rw [map_zero]
      exact (degreeProj_pairing_of G H hG (Or.inr (by omega))).symm
  | zero => simp
  | add a b _ _ ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | smul r a _ ha => simp only [map_smul, LinearMap.smul_apply, ha]

/-- A change of colours keeps the degree. -/
theorem degreeProj_recolour (u : C → D) (n : ℕ) (x : DiagramSpace k C) :
    degreeProj n (recolour k u x) = recolour k u (degreeProj n x) := by
  refine LinearMap.congr_fun (f := (degreeProj n).comp (recolour k u).toLinearMap)
    (g := (recolour k u).toLinearMap.comp (degreeProj n)) (hom_ext fun m L _ _ G col => ?_) x
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, recolour_of, degreeProj_of]
  split_ifs <;> simp

end DiagramSpace

end FiniteTypeFoundations

end
