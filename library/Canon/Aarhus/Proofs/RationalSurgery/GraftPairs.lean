/-
Grafts of chord diagrams on circles as stacks of chord diagrams on strands.
-/
import Canon.Aarhus.Proofs.FramingLiftPairs
import Canon.Lemmas.ChordDiagram.Graft
import Canon.Lemmas.Jacobi.Wheeling.SiteEmb

/-!
# Grafts on closures are stackings

A diagram on two strands and a diagram on `k` strands give a diagram on `k + 1` strands: the
first is placed on the `i`-th and on a new last strand, on top of the second placed on the first
`k`.  If the two diagrams close to chord diagrams on circles, then their stack closes to the
graft of the first closure into the `i`-th circle of the second.

## Main definitions and results

* `Aarhus.placeStrands`: diagrams on some of the strands.
* `Aarhus.graft_mem_closurePairs`: a stack and the graft of the closures.
-/

noncomputable section

open Jacobi Jacobi.TangleDiagram

namespace Aarhus

variable {j k : ℕ}

/-! ### Diagrams on some of the strands -/

/-- Diagrams on some of the strands, as diagrams on all of them, along an injection of the
strands. -/
def placeStrands (e : Fin j → Fin k) (he : Function.Injective e) :
    TangleSpace ℂ (fun _ : Fin j => SiteKind.interval) →ₗ[ℂ]
      TangleSpace ℂ (fun _ : Fin k => SiteKind.interval) :=
  TangleSpace.embedSites ℂ _ _ he.isPartialInv fun _ => rfl

/-- Off the range of an injection its partial inverse has no value. -/
theorem partialInv_eq_none {α β : Type*} {f : α → β} {b : β} (h : ∀ a, f a ≠ b) :
    Function.partialInv f b = none := by
  simp [Function.partialInv, h]

/-- The placement of a diagram is the diagram with its legs at the new strands. -/
theorem placeStrands_of (e : Fin j → Fin k) (he : Function.Injective e)
    (D : TangleDiagram (Fin j)) :
    placeStrands e he (TangleSpace.of ℂ _ D)
      = TangleSpace.of ℂ _ (D.embedSites he.isPartialInv) :=
  TangleSpace.embedSites_of ℂ _ _ he.isPartialInv (fun _ => rfl) D

/-- Placing along the identity changes nothing. -/
theorem placeStrands_of_eq_id (e : Fin j → Fin j) (he : Function.Injective e) (h : e = id)
    (x : TangleSpace ℂ (fun _ : Fin j => SiteKind.interval)) : placeStrands e he x = x := by
  subst h
  induction x using TangleSpace.induction_on with
  | h0 => simp
  | hof D =>
    rw [placeStrands_of]
    exact TangleSpace.of_iso (Iso.of_same (V := D.V) (L := D.L) rfl
      (fun s => embedSites_legs_apply D he.isPartialInv s) ..)
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hsmul a x hx => simp only [map_smul, hx]

/-! ### The graft -/

/-- The two strands of a graft into the `i`-th strand are different. -/
theorem injective_castSucc_last (i : Fin k) :
    Function.Injective ![i.castSucc, Fin.last k] := by
  intro a b h
  fin_cases a <;> fin_cases b <;>
    simp_all [(Fin.castSucc_lt_last i).ne, (Fin.castSucc_lt_last i).ne']

/-- **Grafts on closures are stackings.**  The stack of a diagram on two strands, placed on the
`i`-th and the new last strand, and a diagram on the first strands closes to the graft of the
closures. -/
theorem graft_mem_closurePairs (i : Fin k)
    {t : TangleSpace ℂ (fun _ : Fin 2 => SiteKind.interval)} {T : ChordDiagram.Space ℂ 2}
    {u : TangleSpace ℂ (fun _ : Fin k => SiteKind.interval)} {U : ChordDiagram.Space ℂ k}
    (ht : (t, T) ∈ closurePairs 2) (hu : (u, U) ∈ closurePairs k) :
    (placeStrands ![i.castSucc, Fin.last k] (injective_castSucc_last i) t
        * placeStrands Fin.castSucc (Fin.castSucc_injective k) u,
      ChordDiagram.Space.graft i T U) ∈ closurePairs (k + 1) := by
  refine closurePairs_induction (P := fun t T =>
    (placeStrands ![i.castSucc, Fin.last k] (injective_castSucc_last i) t
        * placeStrands Fin.castSucc (Fin.castSucc_injective k) u,
      ChordDiagram.Space.graft i T U) ∈ closurePairs (k + 1)) ?_ ?_ ?_ ?_ ht
  · simp only [map_zero, zero_mul, LinearMap.zero_apply]
    exact (closurePairs _).zero_mem
  · intro x X y Y hx hy
    simp only [map_add, add_mul, LinearMap.add_apply, ← Prod.mk_add_mk]
    exact add_mem hx hy
  · intro a x X hx
    simp only [map_smul, smul_mul_assoc, LinearMap.smul_apply, ← Prod.smul_mk]
    exact Submodule.smul_mem _ a hx
  intro D hV c hc
  refine closurePairs_induction (P := fun u U =>
    (placeStrands ![i.castSucc, Fin.last k] (injective_castSucc_last i) (TangleSpace.of ℂ _ D)
        * placeStrands Fin.castSucc (Fin.castSucc_injective k) u,
      ChordDiagram.Space.graft i (ChordDiagram.Space.ofWords ℂ fun c' => (D.legs c').map c) U)
        ∈ closurePairs (k + 1)) ?_ ?_ ?_ ?_ hu
  · simp only [map_zero, mul_zero]
    exact (closurePairs _).zero_mem
  · intro x X y Y hx hy
    simp only [map_add, mul_add, ← Prod.mk_add_mk]
    exact add_mem hx hy
  · intro a x X hx
    simp only [map_smul, mul_smul_comm, ← Prod.smul_mk]
    exact Submodule.smul_mem _ a hx
  intro E hW d hd
  set hp := (injective_castSucc_last i).isPartialInv
  set hq := (Fin.castSucc_injective k).isPartialInv
  rw [placeStrands_of, placeStrands_of, TangleSpace.of_mul_of_eq_of_stack,
    ChordDiagram.Space.ofWords_of_isCode ℂ (isCode_map_legs D hc),
    ChordDiagram.Space.ofWords_of_isCode ℂ (isCode_map_legs E hd),
    ChordDiagram.Space.graft_of_mk i (isCode_map_legs D hc) (isCode_map_legs E hd)]
  have : IsEmpty ((D.embedSites hp).stack (E.embedSites hq)).V :=
    inferInstanceAs (IsEmpty (D.V ⊕ E.V))
  convert of_mem_closurePairs ((D.embedSites hp).stack (E.embedSites hq))
    (Sum.elim (fun x => 2 * c x + 1) fun x => 2 * d x)
    (fun x y h => naming_sum D.graph E.graph hc hd x y h) using 3
  funext s
  change ChordDiagram.graftWords _ _ i _ _ s
    = (((D.embedSites hp).legs s).map (@Sum.inl D.L E.L)
        ++ ((E.embedSites hq).legs s).map (@Sum.inr D.L E.L)).map _
  erw [List.map_append, List.map_map, List.map_map]
  refine Fin.lastCases ?_ (fun b => ?_) s
  · have h1 : (D.embedSites hp).legs (Fin.last k) = D.legs 1 := embedSites_legs_apply D hp 1
    have h2 : (E.embedSites hq).legs (Fin.last k) = [] :=
      embedSites_legs_of_eq_none E hq (partialInv_eq_none fun a => (Fin.castSucc_lt_last a).ne)
    erw [ChordDiagram.graftWords_last, h1, h2, List.map_nil, List.append_nil, List.map_map]
    rfl
  · have h2 : (E.embedSites hq).legs b.castSucc = E.legs b := embedSites_legs_apply E hq b
    by_cases hb : b = i
    · subst hb
      have h1 : (D.embedSites hp).legs b.castSucc = D.legs 0 := embedSites_legs_apply D hp 0
      erw [ChordDiagram.graftWords_self, h1, h2, List.map_map, List.map_map]
      rfl
    · have h1 : (D.embedSites hp).legs b.castSucc = [] :=
        embedSites_legs_of_eq_none D hp (partialInv_eq_none fun a => by
          fin_cases a
          · exact fun h => hb (Fin.castSucc_injective k h).symm
          · exact (Fin.castSucc_lt_last b).ne')
      erw [ChordDiagram.graftWords_castSucc _ _ hb, h1, h2, List.map_nil, List.nil_append,
        List.map_map]
      rfl

end Aarhus

end
