import Canon.ChainFactorization.CellularUnion
import Canon.Lemmas.ChainFactorization.CellularUnion.Reindex

/-!
# Coherence of the disjoint union of cells

Exchanging two blocks of items multiplies a chain by the Koszul sign.  Hence a union in the other
order is the relabelled union up to that sign, and unions associate up to relabelling.

## Main statements

* `ChainFactorization.chainClass_append_comm`: the Koszul sign of exchanging two blocks.
* `ChainFactorization.CellList.chainClass_reindex_swap`: the union in the other order.
* `ChainFactorization.CellList.chainClass_reindex_assoc`: rebracketed unions.
-/

universe w u

namespace ChainFactorization

variable {K : Type w} [CommRing K] {L : Type u} {d : ℤ} {α β α' β' α'' β'' : OpenClosedBoundary L}

/-- Scalars act on chains associatively. -/
theorem chains_smul_smul (a b : K) (x : SurfaceChains K d α β) : a • b • x = (a * b) • x :=
  smul_smul a b x

/-- Every scalar kills the zero chain. -/
theorem chains_smul_zero (a : K) : a • (0 : SurfaceChains K d α β) = 0 :=
  (LinearMap.lsmul K (SurfaceChains K d α β) a).map_zero

/-- The unit scalar fixes every chain. -/
theorem chains_one_smul (x : SurfaceChains K d α β) : (1 : K) • x = x := one_smul K x

/-- Two neighbouring items exchange with the Koszul sign, in the chain of any list. -/
theorem chainClass_exchange (pre post : CellList α β)
    (x y : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen)) :
    chainClass K d (pre ++ x :: y :: post) =
      (((x.degree d * y.degree d).negOnePow : ℤ) : K) • chainClass K d (pre ++ y :: x :: post) := by
  have hd : ∀ x y, CellList.degree (pre ++ x :: y :: post : CellList α β) d =
      CellList.degree (pre ++ y :: x :: post : CellList α β) d := fun x y => by
    simp [CellList.degree]; ring
  by_cases h : CellList.IsNodal (pre ++ x :: y :: post : CellList α β)
  · exact chainClass_eq_smul h (hd y x) (.exchange pre post x y)
  · rw [chainClass_eq_zero h]
    by_cases h' : CellList.IsNodal (pre ++ y :: x :: post : CellList α β)
    · rw [chainClass_eq_zero_of_relation h' (fun e => h e.1) (.exchange pre post y x),
        chains_smul_zero]
    · rw [chainClass_eq_zero h', chains_smul_zero]

/-- Moving an item over a block. -/
theorem chainClass_move_item
    (x : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen)) :
    ∀ (pre B post : CellList α β), chainClass K d (pre ++ x :: (B ++ post)) =
      (((x.degree d * B.degree d).negOnePow : ℤ) : K) •
        chainClass K d (pre ++ (B ++ x :: post))
  | pre, [], post => by simp [CellList.degree, chains_one_smul]
  | pre, y :: B, post => by
    have h := chainClass_move_item x (pre ++ [y]) B post
    simp only [List.append_assoc, List.cons_append, List.nil_append] at h
    simp only [List.cons_append]
    rw [chainClass_exchange, h, chains_smul_smul]
    congr 1
    simp only [CellList.degree, List.map_cons, List.sum_cons, mul_add, Int.negOnePow_add,
      Units.val_mul, Int.cast_mul]

/-- Exchanging two blocks of items multiplies by the Koszul sign. -/
theorem chainClass_append_comm :
    ∀ (pre A B : CellList α β), chainClass K d (pre ++ (A ++ B)) =
      (((A.degree d * B.degree d).negOnePow : ℤ) : K) • chainClass K d (pre ++ (B ++ A))
  | pre, [], B => by simp [CellList.degree, chains_one_smul]
  | pre, x :: A, B => by
    have h := chainClass_append_comm (pre ++ [x]) A B
    simp only [List.append_assoc, List.cons_append, List.nil_append] at h
    simp only [List.cons_append]
    rw [h, chainClass_move_item x pre B A, chains_smul_smul]
    congr 1
    simp only [CellList.degree, List.map_cons, List.sum_cons, add_mul, Int.negOnePow_add,
      Units.val_mul, Int.cast_mul]
    rw [mul_comm]

namespace CellItem

variable {W CI OI OO W' CI' OI' OO' W'' CI'' OI'' OO'' : Type}

/-- Two transports in a row are one. -/
theorem transport_transport (f : ℕ → ℕ) (fW : W → W') (fCI : CI → CI') (fOI : OI → OI')
    (fOO : OO → OO') (g : ℕ → ℕ) (gW : W' → W'') (gCI : CI' → CI'') (gOI : OI' → OI'')
    (gOO : OO' → OO'') (x : CellItem L W CI OI OO) :
    (x.transport f fW fCI fOI fOO).transport g gW gCI gOI gOO =
      x.transport (g ∘ f) (gW ∘ fW) (gCI ∘ fCI) (gOI ∘ fOI) (gOO ∘ fOO) := by
  cases x <;> simp [transport, Function.comp_def, Prod.map]

/-- Renaming the slots after a transport is a transport. -/
theorem mapSlots_transport (f : ℕ → ℕ) (fW : W → W') (fCI : CI → CI') (fOI : OI → OI')
    (fOO : OO → OO') (g : ℕ → ℕ) (x : CellItem L W CI OI OO) :
    (x.transport f fW fCI fOI fOO).mapSlots g = x.transport (g ∘ f) fW fCI fOI fOO := by
  cases x <;> simp [transport, mapSlots, Function.comp_def, Prod.map]

/-- Transports along pointwise equal maps agree. -/
theorem transport_congr {f g : ℕ → ℕ} {fW gW : W → W'} {fCI gCI : CI → CI'}
    {fOI gOI : OI → OI'} {fOO gOO : OO → OO'} (h : ∀ a, f a = g a) (hW : ∀ a, fW a = gW a)
    (hCI : ∀ a, fCI a = gCI a) (hOI : ∀ a, fOI a = gOI a) (hOO : ∀ a, fOO a = gOO a)
    (x : CellItem L W CI OI OO) :
    x.transport f fW fCI fOI fOO = x.transport g gW gCI gOI gOO := by
  rw [funext h, funext hW, funext hCI, funext hOI, funext hOO]

end CellItem

namespace CellList

/-- The permutation of slots exchanging even and odd ones. -/
theorem exists_perm_swapParity : ∃ σ : Equiv.Perm ℕ,
    (∀ a, σ (2 * a) = 2 * a + 1) ∧ ∀ a, σ (2 * a + 1) = 2 * a :=
  ⟨{ toFun := fun n => if n % 2 = 0 then n + 1 else n - 1
     invFun := fun n => if n % 2 = 0 then n + 1 else n - 1
     left_inv := fun n => by dsimp only; split_ifs <;> omega
     right_inv := fun n => by dsimp only; split_ifs <;> omega },
   fun a => by simp only [Equiv.coe_fn_mk]; split_ifs <;> omega,
   fun a => by simp only [Equiv.coe_fn_mk]; split_ifs <;> omega⟩

/-- The permutation of slots behind the rebracketing of unions. -/
theorem exists_perm_rebracket : ∃ σ : Equiv.Perm ℕ, (∀ a, σ (2 * (2 * a)) = 2 * a) ∧
    (∀ b, σ (2 * (2 * b + 1)) = 2 * (2 * b) + 1) ∧
      ∀ c, σ (2 * c + 1) = 2 * (2 * c + 1) + 1 :=
  ⟨{ toFun := fun n => if n % 2 = 1 then 2 * n + 1 else if n % 4 = 0 then n / 2 else n - 1
     invFun := fun n => if n % 2 = 0 then 2 * n else if n % 4 = 1 then n + 1 else n / 2
     left_inv := fun n => by dsimp only; split_ifs <;> omega
     right_inv := fun n => by dsimp only; split_ifs <;> omega },
   fun a => by simp only [Equiv.coe_fn_mk]; split_ifs <;> omega,
   fun b => by simp only [Equiv.coe_fn_mk]; split_ifs <;> omega,
   fun c => by simp only [Equiv.coe_fn_mk]; split_ifs <;> omega⟩

/-- The union in the other order, relabelled, with the Koszul sign. -/
theorem chainClass_reindex_swap (l : CellList α β) (r : CellList α' β') :
    chainClass K d ((l.disjointUnion r).reindex (BoundaryIso.swap α α') (BoundaryIso.swap β β')) =
      (((l.degree d * r.degree d).negOnePow : ℤ) : K) • chainClass K d (r.disjointUnion l) := by
  obtain ⟨σ, σe, σo⟩ := exists_perm_swapParity
  have hl : CellList.reindex (BoundaryIso.swap α α') (BoundaryIso.swap β β')
      (l.map (leftItem α β α' β')) =
        (l.map (rightItem α' β' α β)).map (CellItem.mapSlots σ) := by
    rw [reindex, List.map_map, List.map_map]
    refine List.map_congr_left fun x _ => (CellItem.transport_transport _ _ _ _ _ _ _ _ _ _ x).trans
      ((CellItem.transport_congr (fun a => (σo a).symm) ?_ ?_ ?_ ?_ x).trans
        (CellItem.mapSlots_transport _ _ _ _ _ _ x).symm) <;>
      exact fun a => finAddFlip_apply_castAdd a _
  have hr : CellList.reindex (BoundaryIso.swap α α') (BoundaryIso.swap β β')
      (r.map (rightItem α β α' β')) =
        (r.map (leftItem α' β' α β)).map (CellItem.mapSlots σ) := by
    rw [reindex, List.map_map, List.map_map]
    refine List.map_congr_left fun x _ => (CellItem.transport_transport _ _ _ _ _ _ _ _ _ _ x).trans
      ((CellItem.transport_congr (fun a => (σe a).symm) ?_ ?_ ?_ ?_ x).trans
        (CellItem.mapSlots_transport _ _ _ _ _ _ x).symm) <;>
      exact fun a => finAddFlip_apply_natAdd a _
  have e : (l.disjointUnion r).reindex (BoundaryIso.swap α α') (BoundaryIso.swap β β') =
      ((l.map (rightItem α' β' α β) ++ r.map (leftItem α' β' α β)).map
        (CellItem.mapSlots σ) : CellList (α'.union α) (β'.union β)) := by
    rw [List.map_append, ← hl, ← hr, disjointUnion_eq, reindex, List.map_append]
    rfl
  have key := chainClass_append_comm (K := K) (d := d) ([] : CellList (α'.union α) (β'.union β))
    (l.map (rightItem α' β' α β)) (r.map (leftItem α' β' α β))
  simp only [List.nil_append] at key
  rw [e, chainClass_map_mapSlots, key, disjointUnion_eq]
  congr 1
  simp [degree, Function.comp_def, degree_leftItem, degree_rightItem]

/-- Rebracketed unions agree after relabelling. -/
theorem chainClass_reindex_assoc (l : CellList α β) (r : CellList α' β') (s : CellList α'' β'') :
    chainClass K d (((l.disjointUnion r).disjointUnion s).reindex (BoundaryIso.assoc α α' α'')
      (BoundaryIso.assoc β β' β'')) = chainClass K d (l.disjointUnion (r.disjointUnion s)) := by
  obtain ⟨σ, σl, σr, σs⟩ := exists_perm_rebracket
  rw [← chainClass_map_mapSlots σ
    (((l.disjointUnion r).disjointUnion s).reindex (BoundaryIso.assoc α α' α'')
      (BoundaryIso.assoc β β' β''))]
  refine congrArg _ ?_
  simp only [disjointUnion_eq, reindex, List.map_append, List.map_map, List.append_assoc]
  refine congrArg₂ (· ++ ·) (List.map_congr_left fun x _ => ?_)
    (congrArg₂ (· ++ ·) (List.map_congr_left fun x _ => ?_)
      (List.map_congr_left fun x _ => ?_)) <;>
  · simp only [Function.comp_apply, leftItem, rightItem]
    erw [CellItem.transport_transport, CellItem.transport_transport]
    try erw [CellItem.transport_transport]
    erw [CellItem.mapSlots_transport]
    refine CellItem.transport_congr (fun a => ?_) (fun a => ?_) (fun a => ?_) (fun a => ?_)
      (fun a => ?_) x <;>
      first
      | exact σl a
      | exact σr a
      | exact σs a
      | exact Fin.ext (by
          dsimp [BoundaryIso.assoc, OpenClosedBoundary.union, finCongr, Fin.castAdd, Fin.natAdd,
            Fin.castLE, Fin.cast, DFunLike.coe, EquivLike.coe]
          try omega)

end CellList

end ChainFactorization
