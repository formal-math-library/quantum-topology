/-
The sheaf of the component of a crossing over the correspondence of a cap is not zero.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.FixedPoints
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.CrossingExtensions

/-!
# The sheaf of the component over the correspondence of a cap is not zero

The fixed point of an alternating word lies, paired with itself, on the component of every crossing
over the correspondence of the cap, and there the generator of `Q` does not vanish.

## Main results

* `CautisKamnitzer.exists_chain_mem_capCrossRel`
* `CautisKamnitzer.not_isZero_capComponentSheaf`, `not_isZero_single_capComponentSheaf`
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry GradedRingDiagram Submodule

namespace CautisKamnitzer

open Chain

variable {N n : ℕ} (hn : n + 2 ≤ N) (d : ℤ) (w : Fin 2 → ℤ)

/-- A fixed chain in the correspondence of every cap, framed by a word. -/
theorem exists_chain_mem_capCrossRel :
    ∃ (v : Fin (n + 2) → Fin 2) (L : Chain ℂ N (n + 2)), L.IsFramedBy (wordFrame hn v) ∧
      ∀ i : Fin (n + 1), capCrossRel N (n + 2) i ℂ L L := by
  let v : Fin (n + 2) → Fin 2 := fun k => if Even (k : ℕ) then 0 else 1
  obtain ⟨L, hL, hspace⟩ := exists_word_point hn v
  refine ⟨v, L, hL, fun i => ⟨CrossRel.refl _ L, ?_⟩⟩
  set u : ℕ → Fin 2 := fun k => if h : k < n + 2 then v ⟨k, h⟩ else 0
  have hu : u (i : ℕ) ≠ u (i + 1) := by
    have h₀ : (i : ℕ) < n + 2 := by omega
    have h₁ : (i : ℕ) + 1 < n + 2 := by omega
    simp only [u, v, dif_pos h₀, dif_pos h₁, Nat.even_add_one]
    split_ifs <;> simp
  rw [L.member_eq_space (k := i + 2) (by omega), L.member_eq_space (k := i) (by omega), hspace,
    hspace, map_le_iff_le_comap, comap_shift_span_single]
  refine span_mono (Set.image_mono ?_)
  rintro _ ⟨r, rfl⟩ hpos
  have hpos : 0 < height u r (u r) := hpos
  obtain ⟨l, hl, hul, hh⟩ := exists_height_eq u (j := height u r (u r) - 1)
    (show _ < height u r (u r) by omega)
  have hr : (r : ℕ) < i + 2 := r.2
  have hli : l < i := by
    rcases Nat.lt_or_ge l i with h | h
    · exact h
    · exfalso
      obtain rfl : l = i := by omega
      exact hu (hul.trans (congrArg u (by omega)))
  exact ⟨⟨l, hli⟩, Prod.ext hul (Fin.ext (by show height u l (u l) = _; rw [hul, hh]; rfl))⟩

variable (i : Fin (n + 1))

/-- **`Q` is not zero.** -/
theorem not_isZero_capComponentSheaf : ¬ IsZero (capComponentSheaf hn d w i) := by
  obtain ⟨v, L, hL, hrel⟩ := exists_chain_mem_capCrossRel (n := n) hn
  have hframe : ∀ s ∈ chartFrames hn (⟨{v}, Finset.singleton_nonempty _⟩ : ChartSet (n + 2)),
      L.IsFramedBy s := fun s hs => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hs
    rw [Finset.mem_singleton.1 hx]
    exact hL
  obtain ⟨φ, hφ₁, hφ₂⟩ := exists_hasChains_of_isFramedBy
    ((⟨{v}, Finset.singleton_nonempty _⟩ : ChartSet (n + 2)),
      (⟨{v}, Finset.singleton_nonempty _⟩ : ChartSet (n + 2))) hframe hframe
  obtain ⟨c, e, c', e', η, η', h⟩ := exists_isCrossingBasis hn d w i
    ((⟨{v}, Finset.singleton_nonempty _⟩ : ChartSet (n + 2)),
      (⟨{v}, Finset.singleton_nonempty _⟩ : ChartSet (n + 2)))
  intro h0
  have hr : (capComponentSheaf hn d w i).obj.map (𝟙 _) h.genSection = 0 := by
    have hid := congrArg (fun f : capComponentSheaf hn d w i ⟶ capComponentSheaf hn d w i =>
      f.hom.app _ h.genSection) ((IsZero.iff_id_eq_zero _).1 h0)
    simpa using hid
  have h1 := h.mem_capComponentIdeal_of_map_genSection (𝟙 _) le_rfl hr ℂ φ (by
    show capCrossRel N (n + 2) i ℂ _ _
    rw [hφ₁, hφ₂]
    exact hrel i)
  exact one_ne_zero ((map_one φ).symm.trans h1)

/-- `Q` is not zero in the derived category. -/
theorem not_isZero_single_capComponentSheaf :
    ¬ IsZero ((DerivedCategory.singleFunctor _ 0).obj (capComponentSheaf hn d w i)) := by
  intro h
  refine not_isZero_capComponentSheaf hn d w i ((IsZero.iff_id_eq_zero _).2 ?_)
  exact (DerivedCategory.singleFunctor _ 0).map_injective (h.eq_of_src _ _)

end CautisKamnitzer

end
