/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.TrivialRT.Gauge.Exponents
import Canon.Lemmas.DefectTQFT.TrivialRT.Gauge.SurfaceVertices
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.Facets

/-!
# The triangle at which the insertion of a vertex sits

The insertions at the vertices inside surfaces are placed at triangles at them; the state sum does
not depend on which.

## Main results

* `DefectTQFT.GraphChoices.sum_surfaceFactorWith_joined`: moving a power around a vertex;
* `DefectTQFT.GraphChoices.stateSum_anchor_eq`: the state sum does not see the anchors.
-/

universe u

open Finset

noncomputable section

namespace DefectTQFT

open StratifiedComplex GraphChoices

variable {k : Type u} [Field k]

namespace GraphChoices

variable {K : StratifiedComplex (trivialRTLabel k) 0}
  {M N : StratifiedComplex (trivialRTLabel k) 1} {fi fo : ℕ → ℕ}

/-- The factor at the lines sees the indices of the flags on edges of lines alone. -/
theorem edgeFactor_congr (c : GraphChoices K) (cin : ObjectColouring M) (cout : ObjectColouring N)
    {a a' : ∀ f : Flag K, Fin f.1.label.rank}
    (h : ∀ (f : Flag K) (e : LineCell K), f.2.1 = e.cell → a f = a' f)
    (x : ∀ i : Incidence K, Fin i.1.label.rank) :
    c.edgeFactor fi fo cin cout a x = c.edgeFactor fi fo cin cout a' x := by
  have hflag : ∀ (e : LineCell K) (t : SurfaceCell K),
      flagIndex a t e.cell = flagIndex a' t e.cell := fun e t => by
    unfold flagIndex
    split_ifs with h'
    · rw [h ⟨t, e.cell, h'⟩ e rfl]
    · rfl
  simp only [edgeFactor, lineWeight, sheetVec, hflag]


open Classical in
/-- A power of the insertion may be moved around a vertex of a surface. -/
theorem sum_surfaceFactorWith_joined
    (hfac : K.HasFacets ((·.image fi) '' M.faces ∪ (·.image fo) '' N.faces))
    [Fintype (∀ f : Flag K, Fin f.1.label.rank)] {v : ℕ} {T T' : SurfaceCell K}
    (hT : SurfaceJoined K {v} T T')
    (F : (∀ f : Flag K, Fin f.1.label.rank) → k)
    (hF : ∀ a a', (∀ (f : Flag K) (e : LineCell K), f.2.1 = e.cell → a f = a' f) →
      F a = F a')
    (n : SurfaceCell K → ℤ) (m : ℤ) (cin : ObjectColouring M)
    (cout : ObjectColouring N) :
    ∑ a, F a * surfaceFactorWith M N fi fo
        (Function.update n T (n T + m)) cin cout a =
      ∑ a, F a * surfaceFactorWith M N fi fo
        (Function.update n T' (n T' + m)) cin cout a := by
  induction hT with
  | refl => rfl
  | @tail b c _ hstep ih =>
    rcases eq_or_ne b c with rfl | hbc
    · exact ih
    obtain ⟨f, σ, -, hfb, hfc, hcard, hσ⟩ := hstep
    have hlab : ∀ s : SurfaceCell K, f ⊆ s.cell → s.label = σ := fun s hs => by
      rcases hfac.frontier s.label_eq hs hσ with h | h
      · exact (eq_of_heq (Sigma.ext_iff.1 h).2).symm
      · exact absurd h (lt_irrefl _)
    have hcoface : ∀ s : SurfaceCell K, f ⊆ s.cell →
        ∃ d, s.cell = insert d f ∧ K.IsCoface f d := fun s hs => by
      obtain ⟨d, hd⟩ : ∃ d, s.cell \ f = {d} := card_eq_one.1 (by
        have := s.card_eq
        rw [card_sdiff_of_subset hs]
        omega)
      have hins : s.cell = insert d f := by
        rw [insert_eq, ← hd, sdiff_union_of_subset hs]
      refine ⟨d, hins, (mem_sdiff.1 (hd ▸ mem_singleton_self d)).2, ?_⟩
      rw [← hins, s.label_eq, hσ, hlab s hs]
    obtain ⟨db, hb, hcb⟩ := hcoface b hfb
    obtain ⟨dc, hc, hcc⟩ := hcoface c hfc
    have hne : db ≠ dc := fun h => hbc (SurfaceCell.ext_cell (by rw [hb, hc, h]))
    have hend : f ∉ (·.image fi) '' M.faces ∪ (·.image fo) '' N.faces := fun h => by
      obtain ⟨a₀, ha₀⟩ := hfac.exists_one f h _ hσ (by simp only [Fin.isValue, Fin.val_two]; omega)
      exact hne (((ha₀ db).1 hcb).trans ((ha₀ dc).1 hcc).symm)
    obtain ⟨a₁, a₂, -, hco, -⟩ := hfac.exists_two f hend _ hσ
      (by simp only [Fin.isValue, Fin.val_two]; omega)
    have honly : ∀ s : SurfaceCell K, f ⊆ s.cell → s = b ∨ s = c := fun s hs => by
      obtain ⟨ds, hs', hcs⟩ := hcoface s hs
      have : ds = db ∨ ds = dc := by
        rcases (hco db).1 hcb with h₁ | h₁ <;> rcases (hco dc).1 hcc with h₂ | h₂ <;>
          rcases (hco ds).1 hcs with h₃ | h₃ <;> omega
      exact this.imp (fun h => SurfaceCell.ext_cell (by rw [hs', hb, h]))
        fun h => SurfaceCell.ext_cell (by rw [hs', hc, h])
    refine ih.trans (sum_surfaceFactorWith_moved M N fi fo hbc
      (by omega) hfb hfc hσ (by rw [hlab b hfb, hlab c hfc]) honly
      (fun s hs h => hend (.inl ⟨s, hs, h⟩)) (fun s hs h => hend (.inr ⟨s, hs, h⟩)) F
      (fun a a' h => hF a a' fun g e hge => h g fun hgf => ?_) n m cin cout)
    have h' := e.label_eq
    rw [← hge, hgf, hσ] at h'
    exact absurd (Sigma.ext_iff.1 (Option.some.inj h')).1 (by simp)

/-- Choices of triangles at the vertices inside surfaces give one state sum. -/
theorem stateSum_anchor_eq
    (hfac : K.HasFacets ((·.image fi) '' M.faces ∪ (·.image fo) '' N.faces))
    (hjoin : ∀ v σ (T T' : SurfaceCell K), K.label {v} = some ⟨2, σ⟩ → v ∈ T.cell → v ∈ T'.cell →
      T.label = σ → T'.label = σ → SurfaceJoined K {v} T T')
    (c : GraphChoices K) (an : SurfaceVertex K → SurfaceCell K)
    (hc : ∀ z, z.1.1 ∈ (c.anchor z).cell ∧ (c.anchor z).label = z.1.2)
    (han : ∀ z, z.1.1 ∈ (an z).cell ∧ (an z).label = z.1.2)
    (cin : ObjectColouring M) (cout : ObjectColouring N) :
    stateSum (c.1, c.2.1, an, c.2.2.2) fi fo cin cout =
      c.stateSum fi fo cin cout := by
  classical
  have := Fintype.ofFinite (Flag K)
  have := Fintype.ofFinite (Incidence K)
  have : Finite {s // (K.label s).isSome} := K.finite_faces.to_subtype
  have : Finite (SurfaceVertex K) :=
    Finite.of_injective (fun z : SurfaceVertex K => (⟨{z.1.1}, by simp [z.2]⟩ :
      {s // (K.label s).isSome})) fun ⟨⟨v, x⟩, hz⟩ ⟨⟨v', x'⟩, hz'⟩ h => by
        obtain rfl : v = v' := singleton_injective (congrArg Subtype.val h)
        cases hz.symm.trans hz'
        rfl
  have := Fintype.ofFinite (SurfaceVertex K)
  let mix : Finset (SurfaceVertex K) → GraphChoices K := fun S =>
    (c.1, c.2.1, fun z => if z ∈ S then an z else c.anchor z, c.2.2.2)
  suffices key : ∀ S : Finset (SurfaceVertex K),
      (mix S).stateSum fi fo cin cout = c.stateSum fi fo cin cout by
    refine Eq.trans ?_ (key univ)
    simp [mix]
  intro S
  induction S using Finset.induction with
  | empty => simp only [mix, notMem_empty, if_false]; rfl
  | @insert z₀ S hz₀ ih =>
    rw [← ih]
    set F : (∀ f : Flag K, Fin f.1.label.rank) → k := fun a =>
      ∑ x, c.edgeFactor fi fo cin cout a x
    have hsum : ∀ S', (mix S').stateSum fi fo cin cout =
        c.regionWeight M N fi fo *
          ∑ a, F a * surfaceFactorWith M N fi fo
            ((mix S').triangleExponent M N fi fo) cin cout a := by
      intro S'
      rw [stateSum_eq_sum]
      refine congrArg (_ * ·) (sum_congr rfl fun a _ => ?_)
      simp only [summand_eq_mul, surfaceFactor_eq, ← mul_sum]
      exact mul_comm _ _
    set w : SurfaceVertex K → ℤ := fun z =>
      simplexWeight M N fi fo {z.1.1}
    let n₀ : SurfaceCell K → ℤ := fun t =>
      2 + ∑ z ∈ univ.erase z₀, if (mix S).anchor z = t then w z else 0
    have hexp : ∀ (S' : Finset (SurfaceVertex K)),
        (∀ z ≠ z₀, (mix S').anchor z = (mix S).anchor z) →
        (mix S').triangleExponent M N fi fo =
          Function.update n₀ ((mix S').anchor z₀) (n₀ ((mix S').anchor z₀) + w z₀) := by
      intro S' hS'
      funext t
      rw [triangleExponent, finsum_eq_sum_of_fintype, ← add_sum_erase _ _ (mem_univ z₀),
        sum_congr rfl fun z hz => by rw [hS' z (ne_of_mem_erase hz)]]
      by_cases ht : (mix S').anchor z₀ = t
      · subst ht
        rw [Function.update_self, if_pos rfl]
        simp only [n₀, w]
        ring
      · rw [Function.update_of_ne (Ne.symm ht), if_neg ht]
        simp only [n₀, w, zero_add]
    rw [hsum, hsum, hexp S fun z _ => rfl, hexp (insert z₀ S) fun z hz => by
      simp [mix, GraphChoices.anchor, hz]]
    congr 1
    refine sum_surfaceFactorWith_joined (v := z₀.1.1) hfac ?_ F
      (fun a a' h => sum_congr rfl fun x _ =>
        GraphChoices.edgeFactor_congr c cin cout h x) _ _ cin cout
    refine hjoin _ _ _ _ z₀.2 ?_ ?_ ?_ ?_ <;>
      simp only [mix, GraphChoices.anchor, hz₀, mem_insert_self, if_true, if_false]
    · exact (han z₀).1
    · exact (hc z₀).1
    · exact (han z₀).2
    · exact (hc z₀).2

end GraphChoices

namespace Prebordism.IsDecorated

variable {M N : DefectObj (trivialRTData k)} {W : Prebordism M N}

end Prebordism.IsDecorated

end DefectTQFT
