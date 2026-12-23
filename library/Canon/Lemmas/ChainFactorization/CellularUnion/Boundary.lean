import Canon.Lemmas.ChainFactorization.Cellular.OpenLeibniz
import Canon.Lemmas.ChainFactorization.CellularUnion.Classes

/-!
# The boundary of a disjoint union

The ways of splitting an item of a union are those of splitting one in the first summand, and
those of splitting one in the second with the sign of the degree of the first.

## Main statements

* `ChainFactorization.chainClass_map_mapSlots`: renaming slots does not change the chain.
* `ChainFactorization.CellList.boundarySum_disjointUnion`: the Leibniz rule for unions.
-/

universe w u

namespace ChainFactorization

open CellItem

variable {L : Type u} {d : ℤ} {α β α' β' : OpenClosedBoundary L}

section Rename

variable {K : Type w} [CommRing K]

/-- A renaming of the slots does not change the chain of a list. -/
theorem chainClass_map_mapSlots (σ : Equiv.Perm ℕ) (l : CellList α β) :
    chainClass K d (l.map (CellItem.mapSlots σ)) = chainClass K d l := by
  have hd : ∀ (τ : Equiv.Perm ℕ) (x : CellList α β),
      CellList.degree (x.map (CellItem.mapSlots τ)) d = x.degree d := fun τ x => by
    rw [CellList.degree, CellList.degree, List.map_map,
      List.map_congr_left fun y _ => CellList.degree_rename d τ y]
  have key : ∀ (τ : Equiv.Perm ℕ) (x : CellList α β), x.IsNodal →
      chainClass K d x = chainClass K d (x.map (CellItem.mapSlots τ)) := fun τ x hx => by
    refine (chainClass_eq_smul (K := K) hx (hd τ x) (.rename x τ)).trans ?_
    rw [Int.cast_one]
    exact one_smul K (chainClass K d (x.map (CellItem.mapSlots τ) : CellList α β))
  by_cases hl : l.IsNodal
  · exact (key σ l hl).symm
  · by_cases hl' : CellList.IsNodal (l.map (CellItem.mapSlots σ) : CellList α β)
    · rw [key σ.symm _ hl', List.map_map]
      refine congrArg _ ((List.map_congr_left fun y _ => ?_).trans (List.map_id l))
      cases y <;> simp [CellItem.mapSlots, Function.comp_def, Prod.map]
    · rw [chainClass_eq_zero hl, chainClass_eq_zero hl']

end Rename

namespace CellList

/-- Splitting commutes with an injective renaming of slots and indices that keeps the new
slots. -/
theorem splitList_map_transport {W CI OI OO W' CI' OI' OO' : Type} (d : ℤ) {g : ℕ → ℕ}
    (h0 : g 0 = 0) (h1 : g 1 = 1) (fW : W → W') (fCI : CI → CI') (fOI : OI → OI')
    (fOO : OO → OO') (l : List (CellItem L W CI OI OO)) :
    splitList d (l.map (transport g fW fCI fOI fOO)) =
      (splitList d l).map (Prod.map id (List.map (transport g fW fCI fOI fOO))) := by
  have h := splitList_filterMap d (fun x => some (transport g fW fCI fOI fOO x)) l fun x _ => by
    refine ⟨fun y hy => ?_, fun hn => nomatch hn⟩
    cases Option.some.inj hy
    refine ⟨degree_transport _ _ _ _ _ _ d, ?_⟩
    have nat := splitTerms_natural (L := L) d h0 h1 (fun x => some (transport g fW fCI fOI fOO x))
      (fun w => rfl) (fun a b => rfl)
    cases x with
    | disc w => exact (nat w).1
    | annulus c w => exact (nat w).2 c (fW c) fun v => rfl
    | _ => rfl
  simpa [List.filterMap_eq_map'] using h

/-- The slots of a union after moving up by two, as renamings of those of either summand. -/
theorem exists_perm_shift : ∃ f g : Equiv.Perm ℕ,
    f 0 = 0 ∧ f 2 = 1 ∧ (∀ a, f (2 * (a + 2)) = 2 * a + 2) ∧ (∀ b, f (2 * b + 1) = 2 * b + 1 + 2) ∧
    g 1 = 0 ∧ g 3 = 1 ∧ (∀ b, g (2 * (b + 2) + 1) = 2 * b + 1 + 2) ∧ ∀ a, g (2 * a) = 2 * a + 2 :=
  ⟨{ toFun := fun n => if n % 2 = 1 then n + 2 else if n = 0 then 0 else if n = 2 then 1 else n - 2
     invFun := fun n => if n = 0 then 0 else if n = 1 then 2 else if n % 2 = 0 then n + 2 else n - 2
     left_inv := fun n => by dsimp only; split_ifs <;> first | contradiction | omega
     right_inv := fun n => by dsimp only; split_ifs <;> first | contradiction | omega },
   { toFun := fun n => if n % 2 = 0 then n + 2 else if n = 1 then 0 else if n = 3 then 1 else n - 2
     invFun := fun n => if n = 0 then 1 else if n = 1 then 3 else if n % 2 = 0 then n - 2 else n + 2
     left_inv := fun n => by dsimp only; split_ifs <;> first | contradiction | omega
     right_inv := fun n => by dsimp only; split_ifs <;> first | contradiction | omega },
   rfl, rfl, fun a => by simp only [Equiv.coe_fn_mk]; split_ifs <;> omega,
   fun b => by simp only [Equiv.coe_fn_mk]; split_ifs <;> omega, rfl, rfl,
   fun b => by simp only [Equiv.coe_fn_mk]; split_ifs <;> omega,
   fun a => by simp only [Equiv.coe_fn_mk]; split_ifs <;> omega⟩

/-- The boundary of a union: split the first summand, or the second with the sign of the degree
of the first. -/
theorem exists_boundaryTerms_disjointUnion (d : ℤ) (l : CellList α β) (r : CellList α' β') :
    ∃ f g : Equiv.Perm ℕ, boundaryTerms d (l.disjointUnion r) =
      (boundaryTerms d l).map (fun t => (t.1, (t.2.disjointUnion r).map (mapSlots f))) ++
      (boundaryTerms d r).map
        (fun t => (l.degree d + t.1, (l.disjointUnion t.2).map (mapSlots g))) := by
  obtain ⟨f, g, f0, f2, fl, fr, g1, g3, gr, gl⟩ := exists_perm_shift
  refine ⟨f, g, ?_⟩
  have eA : (l.map (leftItem α β α' β')).map (mapSlots (· + 2)) =
      (l.map (mapSlots (· + 2))).map (transport (fun a => f (2 * a)) (Fin.castAdd _) (Fin.castAdd _)
        (Fin.castAdd _) (Fin.castAdd _)) := by
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun x _ => ?_
    cases x <;> simp [leftItem, transport, mapSlots, Prod.map_map, Function.comp_def, fl] <;> rfl
  have eB : (r.map (rightItem α β α' β')).map (mapSlots (· + 2)) =
      (r.map (mapSlots (· + 2))).map (transport (fun a => g (2 * a + 1)) (Fin.natAdd _)
        (Fin.natAdd _) (Fin.natAdd _) (Fin.natAdd _)) := by
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun x _ => ?_
    cases x <;> simp [rightItem, transport, mapSlots, Prod.map_map, Function.comp_def, gr] <;> rfl
  have deg : (((l.map (leftItem α β α' β')).map (mapSlots (· + 2))).map (CellItem.degree d)).sum =
      l.degree d := by
    rw [degree, List.map_map, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun x _ =>
      (degree_rename d (· + 2) (leftItem α β α' β' x)).trans (degree_leftItem d x))
  rw [boundaryTerms, disjointUnion_eq, List.map_append, splitList_append, deg, eA, eB]
  erw [splitList_map_transport d (g := fun a => f (2 * a)) f0 f2,
    splitList_map_transport d (g := fun a => g (2 * a + 1)) g1 g3, List.map_map]
  refine congrArg₂ (· ++ ·) (List.map_congr_left fun t _ => ?_)
    ((List.map_map).trans (List.map_congr_left fun t _ => ?_))
  · simp only [Function.comp_apply, Prod.map, id_eq, disjointUnion_eq, List.map_append,
      List.map_map]
    refine congrArg₂ Prod.mk rfl (congrArg₂ (· ++ ·) (List.map_congr_left fun x _ => ?_)
      (List.map_congr_left fun x _ => ?_))
    · cases x <;> simp [leftItem, transport, mapSlots, Prod.map_map, Function.comp_def]
    · cases x <;> simp [rightItem, transport, mapSlots, Prod.map_map, Function.comp_def,
        gr, fr] <;> rfl
  · simp only [Function.comp_apply, Prod.map, id_eq, disjointUnion_eq, List.map_append,
      List.map_map]
    refine congrArg₂ Prod.mk rfl (congrArg₂ (· ++ ·) (List.map_congr_left fun x _ => ?_)
      (List.map_congr_left fun x _ => ?_))
    · cases x <;> simp [leftItem, transport, mapSlots, Prod.map_map, Function.comp_def,
        fl, gl] <;> rfl
    · cases x <;> simp [rightItem, transport, mapSlots, Prod.map_map, Function.comp_def]

/-- The Leibniz rule for the boundary of a union, on chains. -/
theorem boundarySum_disjointUnion {K : Type w} [CommRing K] (l : CellList α β)
    (r : CellList α' β') :
    boundarySum K d (l.disjointUnion r) =
      signedSum K (fun l' => chainClass K d (l'.disjointUnion r)) (boundaryTerms d l) +
      (((l.degree d).negOnePow : ℤ) : K) •
        signedSum K (fun r' => chainClass K d (l.disjointUnion r')) (boundaryTerms d r) := by
  obtain ⟨f, g, h⟩ := exists_boundaryTerms_disjointUnion d l r
  rw [boundarySum, h, signedSum_append, signedSum_map_add (chainClass K d) (l.degree d)
    (fun r' => (l.disjointUnion r').map (mapSlots g))]
  simp [signedSum, chainClass_map_mapSlots, Function.comp_def]

end CellList

end ChainFactorization
