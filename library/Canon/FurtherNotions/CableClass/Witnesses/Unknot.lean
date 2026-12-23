/-
The colimit of the cables of the unknot.
-/
import Canon.Lasagna.CablingDirectedSystem.Witnesses.Halves
import Canon.Lemmas.Lasagna.CabledHomology.Multiplicity
import Canon.Lemmas.FurtherNotions.Models.CabledUnknot.SignedBasis
import Canon.Lemmas.StatementNotions.PairInsertion.Basic
import Canon.Models.FurtherNotions.FoamAlgebra.UnlinkValues
import Canon.Models.StatementNotions.ParallelBasis
import Canon.FurtherNotions.CableClass.Witnesses.Exchange

/-!
# The colimit of the cables of the unknot

The cables of the unknot with framing `0` bound parallel discs.  Their `gl₂` homology has a basis of
such discs, each with a dot or without one.  In the colimit of the cables only the number of discs
without a dot counts.

## Main results

* `Supplements.CableClass.exists_basis_unknot`: the basis of the colimit.
-/

open scoped Manifold DirectSum
open Lasagna StatementNotions FurtherNotions
open Knot.SphereTube (tube)

noncomputable section

namespace Supplements.CableClass

attribute [local instance] optionOrder

variable {F : Type} [Field F] [CharZero F]

/-- **The colimit of the cables of the unknot.**  The homology of the cable `k` has a basis `w k` of
sets of parallels, those whose discs have no dot.  In the colimit the basis elements become those of
a basis `e`, numbered by the elements of the set. -/
theorem exists_basis_unknot (K : {A : Theory.{0} F 2 // FoamCat.IsFoamKhRAlgebra A})
    (α : Fin 1 → ℤ) :
    ∃ (w : ∀ k : (Fin 1 → ℕ) × (Fin 1 → ℕ),
        Module.Basis (Finset (Strand k)) F (⨁ d, K.1.space (cable (tube 0) k) d))
      (e : Module.Basis ℕ F (cableColimit.Sum K.1 (tube 0) ∅ α ⧸
        Submodule.span F (cableColimit.relators K.1 (tube 0) ∅ α))),
      (∀ k s, ∃ v, w k s = DirectSum.of (fun d => K.1.space (cable (tube 0) k) d)
        (0, (Fintype.card (Strand k) : ℤ) - 2 * s.card) v) ∧
      ∀ k (hk : cableColimit.HasClass ∅ α k) s,
        Submodule.Quotient.mk (inclusion K.1 (tube 0) hk (w k s)) = e s.card := by
  have hA := K.2.hasUnlinkValues
  obtain ⟨w₀, hd₀, hb₀, he₀, ha₀⟩ := exists_discBasis hA
  obtain ⟨w, hd, hP, hQ⟩ := StatementNotions.exists_dotBasis (fun k => w₀ k)
    (fun k => (w₀ k).linearIndependent) (fun k => (w₀ k).span_eq.ge) hd₀ hb₀ (fun k => he₀ k)
    fun k => by
      obtain ⟨μ, hμ, h⟩ := ha₀ k 0
      exact ⟨Units.mk0 μ hμ, fun E x hE s d v hv =>
        ((congrArg (K.1.dotMap E x) hv).trans (Theory.dotMap_of ..)).symm.trans (h E x hE s)⟩
  generalize K.1 = A at *
  let S := Submodule.span F (cableColimit.relators A (tube 0) ∅ α)
  have hdot : ∀ {k i} {E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ =>
      cable (tube 0) k) (cable (tube 0) (addPair k i))}
      {x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1)}, A.IsDot x → E.IsDottedAnnulus (tube 0) i →
      ∀ s, A.dotMap E x (w k s) =
        w (addPair k i) (s.map ⟨Strand.old i, Strand.old_injective⟩) := by
    intro k i E x hx hE s
    obtain rfl := Fin.fin_one_eq_zero i
    obtain ⟨φ, hφ, h⟩ := IsPairInsertion.exists_inTheory ⟨hx, hE⟩
    obtain ⟨v, hv⟩ := hd k s
    rw [← hQ k φ hφ s _ v hv, hv, A.dotMap_of]
    exact h _ v
  -- the number of elements is a map of the colimit
  let G (k : (Fin 1 → ℕ) × (Fin 1 → ℕ)) : (⨁ d, A.space (cable (tube 0) k) d) →ₗ[F] ℕ →₀ F :=
    Finsupp.lmapDomain F F Finset.card ∘ₗ (w k).repr.toLinearMap
  have hG : ∀ k s, G k (w k s) = Finsupp.single s.card 1 := fun k s => by simp [G]
  obtain ⟨Q, hQ'⟩ := exists_map_of_permutations (A := A) (T := tube 0) (J := ∅) (α := α) hA
    (fun k _ => G k) (fun k _ σ f hf x => LinearMap.congr_fun (f := G k ∘ₗ DirectSum.lmap f)
      ((w k).ext fun s => by
        rw [LinearMap.comp_apply, hP k σ f hf, hG, hG, Finset.card_map]) x)
    fun k _ i _ E x hx hE y => LinearMap.congr_fun (f := G (addPair k i) ∘ₗ A.dotMap E x)
      ((w k).ext fun s => by
        rw [LinearMap.comp_apply, hdot hx hE, hG, hG, Finset.card_map]) y
  -- the class of a basis element depends on this number only
  have hk : ∀ c : Multiplicity α, cableColimit.HasClass ∅ α c.1 := fun c =>
    ⟨fun i hi => absurd hi (Finset.notMem_empty i), fun i _ => c.2 i⟩
  let y (c : Multiplicity α) (s : Finset (Strand c.1)) : _ ⧸ S :=
    S.mkQ (inclusion A (tube 0) (hk c) (w c.1 s))
  have h1 : ∀ (c : Multiplicity α) (s t : Finset (Strand c.1)), s.card = t.card → y c s = y c t := by
    intro c s t h
    obtain ⟨σ, -, rfl⟩ := (exists_mem_top_iff s t).1 h
    obtain ⟨f, hf, hS⟩ := exists_permutation_sub_mem (A := A) (T := tube 0) (hk c) σ
    obtain ⟨x, hx⟩ := hd c.1 s
    simp only [y]
    rw [← hP c.1 σ f hf, hx, inclusion_of, ← DirectSum.lof_eq_of F, DirectSum.lmap_lof,
      DirectSum.lof_eq_of, inclusion_of]
    exact (Submodule.Quotient.eq S).2 (hS _ x)
  obtain ⟨x₀, hx₀⟩ := hA.exists_isDot
  have h2 : ∀ (c : Multiplicity α) i (s : Finset (Strand c.1)),
      y (c.addPair i) (s.map ⟨Strand.old i, Strand.old_injective⟩) = y c s := fun c i s => by
    obtain ⟨E, hE⟩ := Diagram.exists_isDottedAnnulus (tube 0) c.1 i
    obtain ⟨v, hv⟩ := hd c.1 s
    have h := (Submodule.Quotient.eq S).2 (Submodule.subset_span
      (.inr ⟨⟨c.1, hk c⟩, i, Finset.notMem_empty i, E, _, v, hE, .inl ⟨x₀, hx₀, rfl⟩⟩))
    rw [annulus_eq_inclusion (hk c) _ (hk (c.addPair i)), ← inclusion_of (hk c), ← hv,
      hdot hx₀ hE] at h
    exact h.symm
  have hcard : ∀ k : (Fin 1 → ℕ) × (Fin 1 → ℕ), Fintype.card (Strand k) = k.1 0 + k.2 0 :=
    fun k => by simp [Fintype.card_sigma]
  have h3 : ∀ {c c' : Multiplicity α}, c ≤ c' → ∀ (s : Finset (Strand c.1))
      (t : Finset (Strand c'.1)), s.card = t.card → y c s = y c' t := by
    intro c c' h
    induction h using Multiplicity.induction_addPair with
    | refl => exact h1 c
    | step b i h ih =>
      intro s t hst
      obtain ⟨u, -, hu⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Strand b.1)))
        (n := s.card) (by
          refine (Finset.card_le_univ s).trans ?_
          rw [Finset.card_univ, hcard, hcard]
          exact Nat.add_le_add (h.1 0) (h.2 0))
      exact (ih s u hu.symm).trans ((h2 b i u).symm.trans
        (h1 _ _ _ ((Finset.card_map _).trans (hu.trans hst))))
  have h4 : ∀ (c c' : Multiplicity α) (s : Finset (Strand c.1)) (t : Finset (Strand c'.1)),
      s.card = t.card → y c s = y c' t := by
    intro c c' s t h
    have hle : ∀ {c c' : Multiplicity α}, c.1.1 0 ≤ c'.1.1 0 → c ≤ c' := fun {c c'} h => by
      have h' : c.1.2 0 ≤ c'.1.2 0 := by
        have := c.2 0
        have := c'.2 0
        omega
      exact ⟨fun i => Fin.fin_one_eq_zero i ▸ h, fun i => Fin.fin_one_eq_zero i ▸ h'⟩
    rcases le_total (c.1.1 0) (c'.1.1 0) with h' | h'
    · exact h3 (hle h') s t h
    · exact (h3 (hle h') t s h.symm).symm
  -- every number occurs, so the map is an isomorphism
  have hex : ∀ j : ℕ, ∃ (c : Multiplicity α) (s : Finset (Strand c.1)), s.card = j := fun j => by
    let c : Multiplicity α :=
      ⟨(fun i => j + (α i).toNat, fun i => j + (-α i).toNat), fun i => by push_cast; omega⟩
    obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Strand c.1)))
      (n := j) (by rw [Finset.card_univ, hcard]; simp only [c]; omega)
    exact ⟨c, s, hs⟩
  choose c s hs using hex
  let P : (ℕ →₀ F) →ₗ[F] _ ⧸ S := Finsupp.linearCombination F fun j => y (c j) (s j)
  have hP' : ∀ j, P (Finsupp.single j 1) = y (c j) (s j) := fun j => by simp [P]
  have hQP : Q ∘ₗ P = LinearMap.id := Finsupp.lhom_ext' fun j => LinearMap.ext_ring (by
    refine (congrArg Q (hP' j)).trans ((hQ' _ (hk (c j)) _).trans ((hG _ _).trans ?_))
    rw [hs]
    rfl)
  have hPQ : P ∘ₗ Q = LinearMap.id := by
    refine Submodule.linearMap_qext _ (DirectSum.linearMap_ext F fun ⟨⟨k, hk'⟩, d⟩ =>
      LinearMap.ext fun v => ?_)
    have h : P ∘ₗ G k = S.mkQ ∘ₗ inclusion A (tube 0) hk' := (w k).ext fun t => by
      rw [LinearMap.comp_apply, hG, hP']
      exact h4 _ ⟨k, fun i => hk'.2 i (Finset.notMem_empty i)⟩ _ _ (hs _)
    have hi := congrArg S.mkQ (inclusion_of (A := A) (T := tube 0) hk' d v)
    exact (congrArg P ((congrArg Q hi).symm.trans (hQ' k hk' _))).trans
      ((LinearMap.congr_fun h _).trans hi)
  exact ⟨w, .ofRepr (.ofLinearMap Q P hQP hPQ), hd, fun k hk' t =>
    (h4 ⟨k, fun i => hk'.2 i (Finset.notMem_empty i)⟩ _ _ _ (hs _).symm).trans (hP' _).symm⟩

end Supplements.CableClass

end
