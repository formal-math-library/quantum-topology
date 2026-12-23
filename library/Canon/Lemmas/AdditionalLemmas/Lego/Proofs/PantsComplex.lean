/-
The complex of moves of the pair of pants is simply connected.
-/
import Canon.Lemmas.AdditionalLemmas.Lego.LatticeLabels
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.Edges
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.FlatLabels
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.PantsMoves

/-!
# The complex of moves of the pair of pants

The classes of standard markings of the pair of pants are triples of integers.  A braiding move
takes one from one of them and a twist move adds one to two of them, and two braiding moves followed
by a twist move close up.  So flat labels agree along the two ways around every square of the
lattice.

## Main results

* `AdditionalLemmas.Lego.isSimplyConnectedWith_pants`: the complex is simply connected.
-/

open scoped Manifold
open Surface Surface.PantsModel BordismPresentation BordismPresentation.SeamOrientation
  BordismPresentation.Markings

noncomputable section

namespace AdditionalLemmas.Lego

/-- **The pair of pants**: its complex of moves is simply connected. -/
theorem isSimplyConnectedWith_pants :
    (Surface.legoGraph eSurface).IsSimplyConnectedWith (relatorCells eSurface) := by
  refine isSimplyConnectedWith_of_potentials isOfType_pantsSurface (by norm_num) fun Γ _ θ hθ => ?_
  -- the classes are the triples of integers
  choose M hM hv using exists_isStandard_hasTurns
  let c (v : Fin 3 → ℤ) : StandardMarkingClass eSurface := cls ⟨M v, hM v⟩
  have hc : ∀ {N : Marking eSurface} {a : StandardMarkingClass eSurface} {v}, N.toClass = a.1 →
      HasTurns N.seams v → a = c v := fun {N a v} h hN =>
    Subtype.ext (h ▸ toClass_eq_of_hasTurns (isStandard_of_toClass_eq h) (hM v) hN (hv v))
  have hsurj : ∀ a, ∃ v, a = c v := fun a => by
    obtain ⟨N, hN, hs⟩ := a.2
    obtain ⟨v, hv⟩ := exists_hasTurns_seams hs
    exact ⟨v, hc hN hv⟩
  have hinj : ∀ {v u}, c v = c u → v = u := fun {v u} h =>
    hasTurns_seams_unique (hM u) (hasTurns_of_toClass_eq (congrArg Subtype.val h) (hv v)) (hv u)
  -- the moves
  have hbraid : ∀ v k, (Letter.fwd .braiding).Leads (c v) (c (v - Pi.single k 1)) := fun v k => by
    obtain ⟨N, hN, h, hu⟩ := exists_isBraidingMove (hM v) (hv v) k
    exact ⟨M v, N, rfl, congrArg Subtype.val (hc (a := cls ⟨N, hN⟩) rfl hu), h⟩
  have htwist : ∀ v k, (Letter.fwd .twist).Leads (c v) (c (v + (1 - Pi.single k 1))) :=
    fun v k => by
    obtain ⟨N, hN, h, hu⟩ := exists_isTwistMove (hM v) (hv v) k
    exact ⟨M v, N, rfl, congrArg Subtype.val (hc (a := cls ⟨N, hN⟩) rfl hu), h⟩
  -- two braiding moves and a twist move
  have htri : ∀ v (i j k : Fin 3), (Pi.single i 1 + Pi.single j 1 : Fin 3 → ℤ) = 1 - Pi.single k 1 →
      θ (c v) (c (v + (1 - Pi.single k 1))) = θ (c v) (c (v + Pi.single i 1)) *
        θ (c (v + Pi.single i 1)) (c (v + Pi.single i 1 + Pi.single j 1)) := fun v i j k h => by
    have h1 := hbraid (v + Pi.single i 1 + Pi.single j 1) j
    have h2 := hbraid (v + Pi.single i 1) i
    have h3 := htwist v k
    rw [add_sub_cancel_right] at h1 h2
    rw [← h, ← add_assoc] at h3 ⊢
    have := hθ.relator (M := ⟨M (v + Pi.single i 1 + Pi.single j 1), hM _⟩)
      (L := [⟨M (v + Pi.single i 1), hM _⟩, ⟨M v, hM _⟩,
        ⟨M (v + Pi.single i 1 + Pi.single j 1), hM _⟩])
      isOfType_interior_pants .pants
      (fun _ _ _ _ => agreeOutside_interior isConnected_interior_pants _ _) ⟨h1, h2, h3, trivial⟩
      rfl
    simp only [List.map_cons, List.map_nil, List.zipWith_cons_cons, List.zipWith_nil_right,
      List.prod_cons, List.prod_nil, mul_one, ← mul_assoc] at this
    refine (eq_inv_of_mul_eq_one_right this).trans ?_
    rw [mul_inv_rev, hθ.inv_eq, hθ.inv_eq]
  have hthird : ∀ k : Fin 3, ∃ i j,
      (Pi.single i 1 + Pi.single j 1 : Fin 3 → ℤ) = 1 - Pi.single k 1 := by
    decide
  have hthird' : ∀ i j : Fin 3, i ≠ j →
      ∃ k, (Pi.single i 1 + Pi.single j 1 : Fin 3 → ℤ) = 1 - Pi.single k 1 := by
    decide
  -- so the labels are differences
  obtain ⟨f, hf⟩ := exists_latticePotential (fun i v => θ (c v) (c (v + Pi.single i 1)))
    fun i j v => by
    obtain rfl | hij := eq_or_ne i j
    · rfl
    obtain ⟨k, h⟩ := hthird' i j hij
    exact (htri v i j _ h).symm.trans (htri v j i _ ((add_comm _ _).trans h))
  choose t ht using hsurj
  have hft : ∀ v, f (t (c v)) = f v := fun v => congrArg f (hinj (ht (c v)).symm)
  refine ⟨f ∘ t, fun a b hab => ?_⟩
  have key : ∀ {a b : StandardMarkingClass eSurface} {k}, (Letter.fwd k).Leads a b →
      θ a b = (f (t a))⁻¹ * f (t b) := by
    rintro a b k ⟨A, B, hA, hB, h⟩
    obtain ⟨v, hv⟩ := exists_hasTurns_seams (isStandard_of_toClass_eq hA)
    cases k with
    | twist =>
      obtain ⟨k, hu⟩ := hasTurns_of_isTwistMove h hv
      obtain ⟨i, j, hk⟩ := hthird k
      rw [hc hA hv, hc hB hu, hft, hft, htri v i j k hk, ← hk, ← add_assoc, hf, hf, ← mul_assoc,
        ← mul_assoc, inv_mul_cancel, one_mul]
    | braiding =>
      obtain ⟨k, hu⟩ := hasTurns_of_isBraidingMove h hv
      have := hf k (v - Pi.single k 1)
      rw [sub_add_cancel] at this
      rw [hc hA hv, hc hB hu, hft, hft, this, mul_inv_rev, inv_mul_cancel_right, hθ.inv_eq]
    | fusion =>
      obtain ⟨d, hd, -⟩ := h
      exact absurd hd (by simp [curves_eq_empty])
    | sMove =>
      obtain ⟨d, hd, -⟩ := h
      exact absurd hd (by simp [curves_eq_empty])
  obtain ⟨l, hl⟩ := exists_leads_of_adj hab
  cases l with
  | fwd k => exact key hl
  | bwd k =>
    have h : (Letter.fwd k).Leads b a := by
      obtain ⟨A, B, hA, hB, h⟩ := hl
      exact ⟨B, A, hB, hA, h⟩
    rw [← hθ.inv_eq b a, key h, mul_inv_rev, inv_inv]
    rfl

end AdditionalLemmas.Lego
