/-
The pairing of an open theory is symmetric.
-/
import Canon.Lemmas.ChainFactorization.TheoryCalabiYau.JoinCell

/-!
# The symmetry of the pairing of an open theory

A disc with two slots turns without a sign, so exchanging the two intervals turns the disc of the
pairing of `(a, b)` with `(b, a)` into that of `(b, a)` with `(a, b)`.

* `pairing_symm`: the law of the extended category.
-/

universe u

noncomputable section

namespace ChainFactorization.TheoryCalabiYau

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory CellList

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {L : Type u}

/-- The pairing after exchanging its intervals. -/
theorem swap_discCell_pairing (a b : L) :
    (permHom (IntervalPerm.swap [(a, b)] [(b, a)]) ≫ discCell (.pairing b a) :
      (openObject [(a, b), (b, a)] : Open K d L) ⟶ openObject []) = discCell (.pairing a b) := by
  refine InducedCategory.hom_ext ?_
  let σ : BoundaryIso (openBoundary [(a, b), (b, a)]) (openBoundary [(b, a), (a, b)]) :=
    (IntervalPerm.swap [(a, b)] [(b, a)]).boundaryIso
  have hs : (Disc.pairing b a).cell.IsNodal := Disc.isNodal_cell _
  show glueChain K d (openBoundary [(a, b), (b, a)]) (openBoundary [(b, a), (a, b)])
      (openBoundary []) (surfaceRelabel K d σ)
      (chainClass K d ((Disc.pairing b a).cell :
        CellList (openBoundary [(b, a), (a, b)]) (openBoundary []))) =
    chainClass K d ((Disc.pairing a b).cell :
        CellList (openBoundary [(a, b), (b, a)]) (openBoundary []))
  rw [surfaceRelabel]
  refine (glueChain_chainClass (isNodal_relabelling_iso σ) hs).trans ?_
  refine (glueSum_relabelling_iso_left σ hs).trans ?_
  have h0 : σ.symm.intervals ⟨0, Nat.two_pos⟩ = ⟨1, Nat.one_lt_two⟩ := rfl
  have h1 : σ.symm.intervals ⟨1, Nat.one_lt_two⟩ = ⟨0, Nat.two_pos⟩ := rfl
  let I : CellList (openBoundary [(a, b), (b, a)]) (openBoundary []) :=
    [.openIn ⟨1, Nat.one_lt_two⟩ 0, .openIn ⟨0, Nat.two_pos⟩ 1]
  have hl : CellList.reindex σ.symm (BoundaryIso.refl (openBoundary []))
      ((Disc.pairing b a).cell :
        CellList (openBoundary [(b, a), (a, b)]) (openBoundary [])) =
      [CellItem.disc [(0, some a), (1, some b)]] ++ I :=
    rfl
  refine (congrArg (chainClass K d) hl).trans ?_
  refine (chainClass_map_mapSlots (Equiv.swap 0 1) _).symm.trans ?_
  refine Eq.trans ?_ ((chainClass_rotate_small (K := K) (d := d) []
    ([.openIn ⟨1, Nat.one_lt_two⟩ 1, .openIn ⟨0, Nat.two_pos⟩ 0] :
      CellList (openBoundary [(a, b), (b, a)]) (openBoundary []))
    (u := [(1, some a)]) (v := [(0, some b)]) (by simp)).trans ?_)
  · simp [I, CellItem.mapSlots, Prod.map]
  · exact chainClass_perm_openIn
      ([.disc [(0, some b), (1, some a)]] :
        CellList (openBoundary [(a, b), (b, a)]) (openBoundary [])) Fin.val
      (List.Perm.swap (⟨0, Nat.two_pos⟩ : Fin 2) ⟨1, Nat.one_lt_two⟩ [])

variable (M : LeftModule.{u, u, u, u} K (Open K d L))

/-- The pairing of `(a, b)` with `(b, a)` is that of the opposite pair after exchanging them. -/
theorem pairing_symm (a b : L) (α : List (L × L))
    (x : M.obj (openObject (α ++ [(a, b), (b, a)]))) :
    discMap M (.pairing a b) α x =
      discMap M (.pairing b a) α
        (permMap M ((IntervalPerm.refl α).append (IntervalPerm.swap [(a, b)] [(b, a)])) x) := by
  have h : (discHom (Disc.pairing a b) α :
      (openObject (α ++ [(a, b), (b, a)]) : Open K d L) ⟶ openObject (α ++ [])) =
      permHom ((IntervalPerm.refl α).append (IntervalPerm.swap [(a, b)] [(b, a)])) ≫
        discHom (Disc.pairing b a) α := by
    refine eq_of_appendHom ?_
    refine (appendHom_discHom (Disc.pairing a b) α).trans ?_
    have e := tensorHom_permHom_appendHom (K := K) (d := d) (IntervalPerm.refl α)
      (IntervalPerm.swap [(a, b)] [(b, a)])
    rw [permHom_refl] at e
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine Eq.trans ?_ (congrArg (· ≫ (discHom (Disc.pairing b a) α :
      (openObject (α ++ [(b, a), (a, b)]) : Open K d L) ⟶ openObject (α ++ []))) e)
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (tensorHom (𝟙 (openObject α : Open K d L))
      (permHom (IntervalPerm.swap [(a, b)] [(b, a)])) ≫ ·)
        (appendHom_discHom (Disc.pairing b a) α)).symm
    refine Eq.trans (congrArg (fun φ => tensorHom (𝟙 (openObject α : Open K d L)) φ ≫
      appendHom α []) (swap_discCell_pairing a b).symm) ?_
    refine Eq.trans (congrArg (· ≫ appendHom α [])
      (tensorHom_id_comp (X := openObject α) (permHom (IntervalPerm.swap [(a, b)] [(b, a)]))
        (discCell (.pairing b a))).symm) ?_
    exact Category.assoc _ _ _
  show ((Disc.pairing a b).weight : K) • M.act (discHom (Disc.pairing a b) α) x =
    ((Disc.pairing b a).weight : K) • M.act (discHom (Disc.pairing b a) α)
      (M.act (permHom ((IntervalPerm.refl α).append (IntervalPerm.swap [(a, b)] [(b, a)]))) x)
  exact congrArg (((1 : ℤ) : K) • ·)
    ((congrArg (fun φ => M.act φ x) h).trans (M.act_comp _ _ x))

end ChainFactorization.TheoryCalabiYau
