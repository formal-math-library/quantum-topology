/-
The bidegrees of the maps of generators.
-/
import Canon.FoamCategories.Kirby.ColouredHomology
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Relations.GenMaps
import Canon.Lemmas.Bordism.EulerCharExamples

/-!
# Bidegrees

The maps of births and deaths keep the bidegree.  A dotted surface has Euler characteristic one
less, so a dot with the label of bidegree `(0, 1)` raises the quantum degree by `2`.  With the
shifts of the tuples all these maps keep the bidegree over which the homologies lie.

## Main results

* `FoamCat.KirbyColour.exists_genMap_of`: the maps of generators keep the bidegree of tuples.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Function

noncomputable section

namespace FoamCat.KirbyColour

attribute [local instance] Lasagna.optionOrder

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (T : Knot.Tube L)
  {m m' : Fin n → ℕ} {i : Fin n} {a b : ℕ}

/-- A birth keeps the parities. -/
theorem parity_addPair (m : Fin n → ℕ) (i : Fin n) :
    (fun j => (addPair m i j : ZMod 2)) = fun j => (m j : ZMod 2) := by
  funext j
  by_cases h : j = i
  · subst h
    simp only [addPair, Pi.add_apply, Pi.single_eq_same, Nat.cast_add]
    rw [show ((2 : ℕ) : ZMod 2) = 0 from ZMod.natCast_self 2, add_zero]
  · simp [addPair, h]

/-- A birth keeps the bidegree of a tuple. -/
theorem cableDegree_addPair (t : Fin n → ℤ) (m : Fin n → ℕ) (i : Fin n) (p : ℤ × ℤ)
    (d : (Fin n → ZMod 2) → ℤ × ℤ) :
    cableDegree t (addPair m i) p d = cableDegree t m p d := by
  simp only [cableDegree, parity_addPair]

/-- The shift of a dot raises the bidegree of a tuple by `(0, 2)`. -/
theorem cableDegree_sub_single (t : Fin n → ℤ) (m : Fin n → ℕ) (i : Fin n) (p : ℤ × ℤ)
    (d : (Fin n → ZMod 2) → ℤ × ℤ) :
    cableDegree (t - Pi.single i 2) m p d = cableDegree t m p d + (0, 2) := by
  have e : ∑ j, Pi.single (M := fun _ : Fin n => ℤ) i 2 j = 2 := by simp
  simp only [cableDegree, Pi.sub_apply, Finset.sum_sub_distrib, e, Prod.mk_add_mk, add_zero]
  exact Prod.ext rfl (by simp only; ring)

variable {R : Type} [CommRing R]

/-- **A dot on a parallel raises the bidegree** by that of its label and by `(0, 1)` for `gl₂`. -/
theorem exists_parallelDot_of (A : Lasagna.Theory.{0} R 2) (c : Parallel m)
    (x : A.space Lasagna.roundUnknot (0, ((2 : ℕ) : ℤ) - 1)) (q : ℤ × ℤ)
    (v : A.space (framedCable T m) q) :
    ∃ w : A.space (framedCable T m) (q + (0, 2)), parallelDot T A c x
        (DirectSum.of (fun r => A.space (framedCable T m) r) q v) =
      DirectSum.of (fun r => A.space (framedCable T m) r) (q + (0, 2)) w := by
  obtain ⟨F₀, hF₀, e₀⟩ := exists_sheetDotting A T c
  obtain ⟨I, hb, hD, -, hc⟩ := hF₀
  have h := isPlanar_straight (m := m) (one_pos (α := ℝ))
  obtain ⟨hp, hpb⟩ := h.sheet_subset hb hD c hc
  obtain ⟨F, hF, -, hFc, hn⟩ := I.exists_isDottedOn hp hpb isOpen_univ (mem_univ _)
  have hdot : parallelDot T A c x = A.dotMap F x :=
    (dotMap_eq_parallelDot A hb hD hF (by rw [hFc]; exact hc) x).symm
  obtain ⟨U, hUc, hUf, hUn⟩ := Lasagna.exists_flatDiscDiagram
  have hχ : AlgebraicTopology.eulerCharacteristic F.surface.carrier = -1 := by
    rw [Lasagna.DotSlide.eulerCharacteristic_dotted hF hn hUc hUf hUn,
      hD.carrier_eq.trans (h.exists_diagram T one_pos).choose_spec.2.carrier_eq.symm,
      h.eulerCharacteristic_eq T one_pos]
    norm_num
  have hdeg : (F.surface.degree 2 fun b : Option Unit =>
      b.elim ((0 : ℤ), ((2 : ℕ) : ℤ) - 1) fun _ => q) = q + (0, 2) := by
    simp only [Lasagna.Surface.degree, hχ, Fintype.sum_option]
    ext <;> simp
    ring
  rw [hdot, Lasagna.Theory.dotMap_of]
  refine (fun {r : ℤ × ℤ} (w : A.space (framedCable T m) r) (e : r = q + (0, 2)) => ?_ :
    ∀ {r : ℤ × ℤ} (w : A.space (framedCable T m) r), r = q + (0, 2) →
      ∃ w' : A.space (framedCable T m) (q + (0, 2)),
        DirectSum.of (fun r => A.space (framedCable T m) r) r w =
          DirectSum.of (fun r => A.space (framedCable T m) r) (q + (0, 2)) w') _ hdeg
  subst e
  exact ⟨w, rfl⟩

variable (A : Lasagna.Theory.{0} R 2) (x : A.space Lasagna.roundUnknot (0, ((2 : ℕ) : ℤ) - 1))

/-- **The maps of generators keep the bidegree of tuples.** -/
theorem exists_genMap_of (d : (Fin n → ZMod 2) → ℤ × ℤ) (i : Fin n) (g : DottedTLGen) (a b : ℕ)
    {t t' : Fin n → ℤ} (hn : a + g.dom + b = m i) (hm : a + g.cod + b = m' i)
    (hd : g.degree = t i - t' i) (ho : ∀ j, j ≠ i → t j = t' j ∧ m j = m' j) (p : ℤ × ℤ)
    (v : A.space (framedCable T m) (cableDegree t m p d)) :
    ∃ w, genMap T A x i g a b hn hm (fun j h => (ho j h).2)
        (DirectSum.of (fun r => A.space (framedCable T m) r) _ v) =
      DirectSum.of (fun r => A.space (framedCable T m') r) (cableDegree t' m' p d) w := by
  rcases g with ⟨⟨⟩⟩ | _ | _
  · obtain rfl := eq_of_place hn hm fun j h => (ho j h).2
    have ht : t' = t - Pi.single i 2 := by
      funext j
      by_cases h : j = i
      · subst h
        simp only [DottedTLGen.degree] at hd
        simp only [Pi.sub_apply, Pi.single_eq_same]
        omega
      · simp [h, (ho j h).1]
    subst ht
    obtain ⟨w, hw⟩ := exists_parallelDot_of T A ⟨i, ⟨a, by
      have h0 := hn
      simp only [DottedTLGen.dom] at h0
      omega⟩⟩ x _ v
    rw [cableDegree_sub_single]
    exact ⟨w, hw⟩
  all_goals
    have ht : t' = t := by
      funext j
      by_cases h : j = i
      · subst h
        simp only [DottedTLGen.degree] at hd
        omega
      · exact (ho j h).1.symm
    subst ht
  · have e : cableDegree t' m' p d = cableDegree t' m p d := by
      rw [← addPair_eq_of_place hn hm fun j h => (ho j h).2, cableDegree_addPair]
    rw [e]
    have hj : a ≤ m i := by
      have h0 := hn
      simp only [DottedTLGen.dom] at h0
      omega
    obtain ⟨g, hg⟩ := ((exists_isLayer hj).choose_spec.choose_spec.choose_spec.isPlanar_to
      (addPair_eq_of_place hn hm fun j h => (ho j h).2)).exists_map_of A T one_pos
        (cableDegree t' m p d)
    exact ⟨g v, hg v⟩
  · have e : cableDegree t' m' p d = cableDegree t' m p d := by
      rw [← addPair_eq_of_place hm hn fun j h => (ho j h).2.symm, cableDegree_addPair]
    rw [e]
    have hj : a ≤ m' i := by
      have h0 := hm
      simp only [DottedTLGen.cod] at h0
      omega
    obtain ⟨g, hg⟩ := ((exists_isLayer hj).choose_spec.choose_spec.choose_spec.isPlanar_to
      (addPair_eq_of_place hm hn fun j h => (ho j h).2.symm)).flip.exists_map_of A T one_pos
        (cableDegree t' m p d)
    exact ⟨g v, hg v⟩

end FoamCat.KirbyColour

end
