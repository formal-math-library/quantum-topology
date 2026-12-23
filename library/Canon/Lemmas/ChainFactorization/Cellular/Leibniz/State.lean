/-
Gluing closed boundaries one at a time.
-/
import Canon.Lemmas.ChainFactorization.Cellular.BoundarySquare.Plain
import Canon.Lemmas.ChainFactorization.Cellular.ClosedGlueSurface
import Canon.Lemmas.ChainFactorization.Cellular.Quotient

/-!
# Gluing closed boundaries one at a time

The boundary of a composite is compared with the composites of the boundaries one glued boundary
after the other.  Here a closed boundary is glued in a list of items that reads its circle in
itself, and the values of a function of lists are summed over the results of a series of gluings.
A function is *glue invariant* when it does not see the names of the slots and sees the order of
items, the first slot of a disc and the direction of an edge only through the signs of the
relations.

* `ChainFactorization.CellItem.IsGlueInvariant`: the functions.
* `ChainFactorization.CellList.selfGlue`: gluing in a list that reads its own circle.
* `ChainFactorization.CellList.glueValue`: sums over a series of gluings.
* `ChainFactorization.CellList.signedSum_foldl_glueClosed`: composites as such sums.
-/

universe u v w

namespace ChainFactorization

variable {L : Type u} {K : Type v} [CommRing K] {M : Type w} [AddCommGroup M] [Module K M]

namespace CellItem

variable {W CI OI OO : Type}

/-- A function of lists of items with the symmetries of chains of cells, whatever the names of
the slots. -/
structure IsGlueInvariant (d : ℤ) (G : List (CellItem L W CI OI OO) → M) : Prop
    extends IsLocalInvariant (K := K) d G where
  renameAll : ∀ (f : Equiv.Perm ℕ) (l), G (l.map (mapSlots f)) = G l

end CellItem

namespace CellList

open CellItem

variable {α β γ : OpenClosedBoundary L}

/-- A list in which the closed boundary `c` may be glued: each slot has one end, indices occur
once, and the circle of `c` does not touch its annulus. -/
structure IsGlueReady (c : Fin β.numClosed) (g : List (PairItem α β γ)) : Prop where
  nodup_slots : (itemSlots g).Nodup
  ends_perm : (g.flatMap CellItem.ends).Perm (itemSlots g)
  nodup_annulus : (g.filterMap CellItem.annulusIndex).Nodup
  nodup_closedIn : ((g.filterMap CellItem.closedInIndex).map Prod.fst).Nodup
  disjoint : ∀ s w, (g.filterMap CellItem.closedInIndex).lookup (.inr c) = some s →
    CellItem.annulus (.inr c) w ∈ g → ∀ x ∈ circleCorners g s, x ∉ w.map Prod.fst

open Classical in
/-- The ways of gluing `c` in a list that reads the circle in itself. -/
noncomputable def selfGlue (d : ℤ) (c : Fin β.numClosed) (g : List (PairItem α β γ)) :
    List (ℤ × List (PairItem α β γ)) :=
  if IsGlueReady c g then glueClosed d g c (0, g) else []

variable (K) in
/-- The sum of `F` over gluing the boundaries `cs` one after the other. -/
noncomputable def glueValue (d : ℤ) (F : List (PairItem α β γ) → M) :
    List (Fin β.numClosed) → List (PairItem α β γ) → M
  | [], g => F g
  | c :: cs, g => signedSum K (glueValue d F cs) (selfGlue d c g)

theorem glueValue_cons (d : ℤ) (F : List (PairItem α β γ) → M) (c : Fin β.numClosed)
    (cs : List (Fin β.numClosed)) (g : List (PairItem α β γ)) :
    glueValue K d F (c :: cs) g = signedSum K (glueValue K d F cs) (selfGlue d c g) := rfl

/-- The exponent of a state passes through a closed gluing. -/
theorem glueClosed_shift (d : ℤ) (g₀ : List (PairItem α β γ)) (c : Fin β.numClosed) (e : ℤ)
    (g : List (PairItem α β γ)) :
    glueClosed d g₀ c (e, g) = (glueClosed d g₀ c (0, g)).map fun t => (e + t.1, t.2) := by
  unfold glueClosed
  simp only
  cases (g₀.filterMap CellItem.closedInIndex).lookup (.inr c) with
  | none => rfl
  | some s =>
    cases g.drop (g.takeWhile fun x => x.annulusIndex != some (.inr c)).length with
    | nil => rfl
    | cons y post =>
      cases y with
      | annulus i w =>
        cases w with
        | nil => rfl
        | cons first rest => simp [List.map_map, Function.comp_def]
      | _ => rfl

/-- A sum over a series of gluings of states, each read in the state itself, is the sum of the
values. -/
theorem signedSum_foldl_glueClosed (d : ℤ) (g₀ : List (PairItem α β γ))
    (F : List (PairItem α β γ) → M) (P : List (Fin β.numClosed) → List (PairItem α β γ) → Prop)
    (hstep : ∀ c cs g, P (c :: cs) g → glueClosed d g₀ c (0, g) = selfGlue d c g ∧
      ∀ t ∈ selfGlue d c g, P cs t.2) :
    ∀ (cs : List (Fin β.numClosed)) (ts : List (ℤ × List (PairItem α β γ))),
      (∀ t ∈ ts, P cs t.2) →
      signedSum K F (cs.foldl (fun ts c => ts.flatMap (glueClosed d g₀ c)) ts) =
        signedSum K (glueValue K d F cs) ts
  | [], _, _ => rfl
  | c :: cs, ts, hts => by
    rw [List.foldl_cons, signedSum_foldl_glueClosed d g₀ F P hstep cs]
    · induction ts with
      | nil => simp
      | cons t ts ih =>
        rw [List.flatMap_cons, signedSum_append, signedSum_cons,
          ih fun u hu => hts u (List.mem_cons_of_mem _ hu), glueClosed_shift,
          (hstep c cs t.2 (hts t List.mem_cons_self)).1, glueValue_cons]
        exact congrArg (· + _) (signedSum_map_add _ t.1 id _)
    · intro u hu
      obtain ⟨t, ht, hu⟩ := List.mem_flatMap.1 hu
      obtain ⟨e, g⟩ := t
      rw [glueClosed_shift, (hstep c cs g (hts _ ht)).1, List.mem_map] at hu
      obtain ⟨v, hv, rfl⟩ := hu
      exact (hstep c cs g (hts _ ht)).2 v hv

end CellList

end ChainFactorization
