import Canon.FockGoncharov.CanonicalX.Proofs.Duality.IXFlip.GoodPositive
import Canon.Lemmas.Checks.FockGoncharov.LeafTransport

/-!
# The canonical function at a twisted decorated local system

Fock and Goncharov define the value of their canonical function at a twisted decorated local system,
up to its sign, by the traces of the powers of the monodromies along the closed curves of a
lamination and by the areas of the decorations at the two ends of the other curves. Of the two
functions with these values the canonical one is the positive Laurent polynomial. Here the function
`FockGoncharov.canonicalX` is shown to be this one.

## Main definitions

* `Checks.LocalSystems.DecoratedSystem.curveSq`: the square of the product of the traces and areas.

## Main results

* `Checks.LocalSystems.DecoratedSystem.curveValue_coordinate_sq`: the function of the curves.
* `Checks.LocalSystems.exists_and_forall_eq_canonicalX_iff`: the canonical function.
-/

open FockGoncharov TrivalentRibbonGraph XTropicalPoint ConjectureProofs.FGDuality
  ConjectureProofs.FGDuality.IXFlip

namespace Checks.LocalSystems

variable {E K : Type*} [Field K] [Fintype E] [DecidableEq E] {Γ : TrivalentRibbonGraph E}

/-- The square of a product over the names of the elements of a finite set, when the factors with
the same name agree up to the sign. -/
theorem prod_image_sq {α β : Type*} [DecidableEq (β × K)] {A : Finset α} {κ : α → β} {F G : α → K}
    (hF : ∀ s ∈ A, ∀ t ∈ A, κ s = κ t → F s = F t) (hG : ∀ s ∈ A, F s ^ 2 = G s) :
    (∏ p ∈ A.image fun s => (κ s, F s), p.2) ^ 2 = ∏ p ∈ A.image fun s => (κ s, G s), p.2 := by
  rw [← Finset.prod_pow]
  refine Finset.prod_nbij (fun p => (p.1, p.2 ^ 2)) (fun p hp => ?_) (fun p hp q hq h => ?_)
    (fun p hp => ?_) fun _ _ => rfl
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hp
    exact Finset.mem_image.2 ⟨s, hs, by rw [hG s hs]⟩
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hq
    have h1 : κ s = κ t := congrArg Prod.fst h
    rw [h1, hF s hs t ht h1]
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hp
    exact ⟨(κ s, F s), Finset.mem_image_of_mem _ hs, by rw [← hG s hs]⟩

/-- A unit of the integers does not change a square. -/
theorem units_smul_sq (ε : ℤˣ) (x : K) : ((ε : ℤ) • x) ^ 2 = x ^ 2 := by
  obtain rfl | rfl := Int.units_eq_one_or ε <;> simp

namespace DecoratedSystem

variable (L : DecoratedSystem Γ K)

open Classical in
/-- The square of the function `I'` of Fock and Goncharov at a twisted decorated local system. The
first product is over the classes of parallel closed curves of the lamination: the trace of the
`k`-th power of the monodromy along the curve, `k` being the number of curves in the class. The
second is over the curves that join two holes: the area of the decorations of the two holes, carried
to one place along the curve. These numbers are given up to the sign, so their squares are taken. -/
noncomputable def curveSq (l : XTropicalPoint Γ) : K :=
  (∏ p ∈ l.closed.image fun s => (routeClass (l.route s),
      Matrix.trace ((L.leafTransport l (Function.minimalPeriod l.next s) s :
        Matrix (Fin 2) (Fin 2) K) ^ l.mult s) ^ 2), p.2) *
    ∏ p ∈ l.initial.image fun s => (s(s, l.rev (l.lastSwitch s)),
      area (L.sideVec (decide (s.2 < l.coord s.1.1)) s.1)
        (L.leafTransport l (l.lastTime s) s •
          L.sideVec (decide ((l.lastSwitch s).2 < 0)) (l.lastSwitch s).1) ^ 2), p.2

/-- **The function of the curves at a twisted decorated local system** is, up to the sign, the
product of the traces and areas of the curves. -/
theorem curveValue_coordinate_sq (h0 : ∀ e, L.coordinate e ≠ 0) (l : XTropicalPoint Γ) :
    l.curveValue L.coordinate ^ 2 = L.curveSq l := by
  classical
  unfold curveValue curveSq
  rw [mul_pow]
  congr 1
  · convert prod_image_sq (A := l.closed) (κ := fun s => routeClass (l.route s)) (F := fun s =>
      Matrix.trace (l.transport L.coordinate s (Function.minimalPeriod l.next s) ^ l.mult s))
      (fun s hs t ht h => ?_) (fun s hs => ?_)
    · obtain ⟨h1, h2⟩ := mult_trace_eq_of_routeClass_eq l L.coordinate h0 hs ht h
      rw [h1, h2]
    · obtain ⟨ε, hε⟩ := trace_transport_pow h0 l
        (Function.iterate_minimalPeriod (f := l.next) (x := s)) (l.mult s)
      rw [hε, units_smul_sq]
  · convert prod_image_sq (A := l.initial) (κ := fun s => s(s, l.rev (l.lastSwitch s)))
      (F := fun s => (l.transport L.coordinate s (l.lastTime s) *
        aCross L.coordinate (l.lastSwitch s).1.1) 0 1)
      (fun s _ t ht h => arc_eq_of_name_eq l L.coordinate ht h) (fun s hs => ?_)
    obtain ⟨ε, hε⟩ := transport_apply_zero_one h0 l (l.lastTime s) s (lastTime_spec l hs).1
    exact (congrArg (· ^ 2) hε).trans (units_smul_sq ε _)

end DecoratedSystem

/-- A good positive Laurent polynomial that is not zero is a positive rational function. -/
theorem isPositiveIn_of_mem_goodPositive {f : FractionRing (MvPolynomial E ℤ)}
    (hf : f ∈ goodPositive (extendedAAtlas Γ)) (h0 : f ≠ 0) : IsPositiveIn coord f := by
  rw [goodPositive_eq (isPositiveAtlas_extendedAAtlas Γ), Subsemiring.mem_iInf] at hf
  have h (e : E) : IsPositiveIn coord (extendedAAtlas Γ (∅, []) e) := by
    change IsPositiveIn coord (decorationInvolution Γ ∅ (coord e))
    rw [decorationInvolution_apply_coord]
    exact isPositiveIn_twist Γ (fun e => .coord e) ∅ e
  refine (Subsemiring.closure_induction (p := fun x _ => x = 0 ∨ IsPositiveIn coord x) ?_
    (.inl rfl) (.inr .one) ?_ ?_ (hf (∅, []))).resolve_left h0
  · rintro _ (⟨e, rfl⟩ | ⟨e, rfl⟩)
    · exact .inr (h e)
    · exact .inr (h e).inv
  · rintro x y - - (rfl | hx) (rfl | hy)
    · exact .inl (add_zero 0)
    · exact .inr (by rwa [zero_add])
    · exact .inr (by rwa [add_zero])
    · exact .inr (hx.add hy)
  · rintro x y - - (rfl | hx) (rfl | hy)
    · exact .inl (zero_mul 0)
    · exact .inl (zero_mul y)
    · exact .inl (mul_zero x)
    · exact .inr (hx.mul hy)

/-- **The canonical function of a lamination.** There is a twisted decorated local system over the
field of rational functions whose coordinates are the variables. At every such system `L` the
following holds for every lamination `l`. Let the decorations of the holes whose orientation in `l`
is opposite to that of the surface be changed by the involutions of these holes. Then the canonical
function of `l` is the good positive Laurent polynomial that is, up to the sign, the product of the
traces and areas of the curves of `l`. -/
theorem exists_and_forall_eq_canonicalX_iff (Γ : TrivalentRibbonGraph E) :
    (∃ L : DecoratedSystem Γ (FractionRing (MvPolynomial E ℤ)), L.coordinate = coord) ∧
      ∀ L : DecoratedSystem Γ (FractionRing (MvPolynomial E ℤ)), L.coordinate = coord →
        ∀ (l : XTropicalPoint Γ) (f : FractionRing (MvPolynomial E ℤ)),
          f = canonicalX Γ l ↔ f ∈ goodPositive (extendedAAtlas Γ) ∧ f ^ 2 =
            (L.rescale fun p => if p ∈ l.reversedHoles then horocycleLength Γ L.coordinate p
              else 1).curveSq l := by
  refine ⟨exists_coordinate_eq Γ coord fun e => (IsPositiveIn.coord e).ne_zero_of_coord,
    fun L hL l f => ?_⟩
  have h1 : canonicalX Γ l ^ 2 =
      (L.rescale fun p => if p ∈ l.reversedHoles then horocycleLength Γ L.coordinate p
        else 1).curveSq l := by
    have h2 := L.coordinate_rescale_horocycleLength l.reversedHoles
    rw [← DecoratedSystem.curveValue_coordinate_sq, h2, hL]
    · rfl
    · intro e
      rw [h2, hL]
      exact (isPositiveIn_twist Γ (fun e => .coord e) _ e).ne_zero_of_coord
  have h3 := canonicalX_mem_goodPositive_extended Γ l
  rw [← h1, sq_eq_sq_iff_eq_or_eq_neg]
  refine ⟨fun h => ⟨h ▸ h3, .inl h⟩, fun ⟨h4, h5⟩ => h5.elim id fun h5 => ?_⟩
  by_cases h6 : canonicalX Γ l = 0
  · rw [h5, h6, neg_zero]
  · refine absurd ?_ ((isPositiveIn_of_mem_goodPositive h4 ?_).add
      (isPositiveIn_of_mem_goodPositive h3 h6)).ne_zero_of_coord
    · rw [h5, neg_add_cancel]
    · rwa [h5, neg_ne_zero]

end Checks.LocalSystems
