/-
The simple objects that occur in the tensor powers of a member of a family of Temperley–Lieb
type.
-/
import Canon.Lemmas.BraidRep.Cable
import Canon.Lemmas.BraidRep.SmallRank.PathBasisDense
import Canon.Lemmas.BraidRep.SmallRank.TLParity

/-!
# Simple objects in the tensor powers of a member of a family of Temperley–Lieb type

Let `V` be of Temperley–Lieb type at `r` with the family `W 1, …, W (r - 1)`. The member
`W (m + 1)` is a direct summand of `V^{⊗m}`, so its `n`-th tensor power is a direct summand of
`V^{⊗(m n)}`, and a simple object with a nonzero morphism to `W (m + 1)^{⊗n}` is a member `W l`
of the family whose index has the parity of `m n + 1`. Hence density of the braid group in the
spaces `Hom(W l, W (m + 1)^{⊗n})` of this parity makes `W (m + 1)` braiding universal.

* `IsTLType.exists_retract_tensorPow`: `W (m + 1)` is a retract of `V^{⊗m}`.
* `IsTLType.exists_iso_of_hom_tensorPow_member_ne_zero`: a simple object with a nonzero morphism
  to `W (m + 1)^{⊗n}` is a member `W l` of the family with `l + m n` odd.
* `IsTLType.isBraidingUniversal_member`: `W (m + 1)` is braiding universal when from some `n₀`
  on the closed image of the braid group contains the special unitary group of every space
  `Hom(W l, W (m + 1)^{⊗n})` with `l + m n` odd.
-/

namespace BraidRep.SmallRank

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]

namespace IsTLType

variable {r : ℕ} {V : C} {W : ℕ → C}

/-- The member `W (m + 1)` of the family is a retract of the tensor power `V^{⊗m}`. -/
theorem exists_retract_tensorPow (h : IsTLType r V W) :
    ∀ m : ℕ, m + 1 < r → ∃ (i : W (m + 1) ⟶ tensorPow V m) (p : tensorPow V m ⟶ W (m + 1)),
      i ≫ p = 𝟙 _
  | 0, _ => by
    obtain ⟨u⟩ := h.unit
    exact ⟨u.hom, u.inv, u.hom_inv_id⟩
  | m + 1, hm => by
    obtain ⟨i, p, hip⟩ := h.exists_retract_tensorPow m (by omega)
    obtain ⟨-, -, incU, prjU, -, hU, -, -, -⟩ := h.fusion (m + 1) (by omega) (by omega)
    refine ⟨incU ≫ V ◁ i, V ◁ p ≫ prjU, ?_⟩
    change (incU ≫ V ◁ i) ≫ V ◁ p ≫ prjU = 𝟙 (W (m + 1 + 1))
    rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hip,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, hU hm]

/-- A simple object with a nonzero morphism to the tensor power `W (m + 1)^{⊗n}` of a member of
the family is isomorphic to a member `W l` with `l + m n` odd: the object `W (m + 1)^{⊗n}` is a
retract of `V^{⊗(m n)}`. -/
theorem exists_iso_of_hom_tensorPow_member_ne_zero [MonoidalPreadditive C] [HasKernels C]
    (h : IsTLType r V W) (hr : 2 ≤ r) {m : ℕ} (hm : m + 1 < r) {Y : C} [Simple Y] {n : ℕ}
    {f : Y ⟶ tensorPow (W (m + 1)) n} (hf : f ≠ 0) :
    ∃ l, 0 < l ∧ l < r ∧ (l + m * n) % 2 = 1 ∧ Nonempty (Y ≅ W l) := by
  obtain ⟨i, p, hip⟩ := h.exists_retract_tensorPow m hm
  refine h.exists_iso_of_hom_ne_zero hr
    (f := f ≫ tensorPowMap i n ≫ (cableIso V m n).hom) fun h0 => hf ?_
  have h1 : f = (f ≫ tensorPowMap i n ≫ (cableIso V m n).hom) ≫ (cableIso V m n).inv ≫
      tensorPowMap p n := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← tensorPowMap_comp, hip, tensorPowMap_id, Category.comp_id]
  rw [h1, h0, zero_comp]

/-- A member `W (m + 1)` of the family is braiding universal as soon as, from `n₀` strands on,
the closed image of the braid group contains the special unitary group of every space
`Hom(W l, W (m + 1)^{⊗n})` with `l + m n` odd, and one of these spaces has dimension at least
two: the other simple objects have no nonzero morphisms to the tensor powers of `W (m + 1)`. -/
theorem isBraidingUniversal_member [Linear ℂ C] [MonoidalPreadditive C] [HasKernels C]
    [BraidedCategory C] (h : IsTLType r V W) (hr : 2 ≤ r) {m : ℕ} (hm : m + 1 < r) (n₀ : ℕ)
    (hd : ∀ n l : ℕ, n₀ ≤ n → 0 < l → l < r → (l + m * n) % 2 = 1 →
      JonesRep.ClosureContainsSU (homRep ℂ (W l) (W (m + 1)) n))
    (h2 : ∃ n l : ℕ, n₀ ≤ n ∧ 0 < l ∧ l < r ∧
      2 ≤ Module.finrank ℂ (W l ⟶ tensorPow (W (m + 1)) n)) :
    IsBraidingUniversal (W (m + 1)) := by
  obtain ⟨n, l, hn, hl0, hlr, hfin⟩ := h2
  refine isBraidingUniversal_of_subsingleton_or_closureContainsSU n₀ (fun n hn Y hY => ?_)
    ⟨n, hn, W l, h.simple l hl0 hlr, hfin⟩
  by_cases hex : ∃ f : Y ⟶ tensorPow (W (m + 1)) n, f ≠ 0
  · obtain ⟨f, hf⟩ := hex
    obtain ⟨l, hl0, hlr, hpar, ⟨e⟩⟩ := h.exists_iso_of_hom_tensorPow_member_ne_zero hr hm hf
    exact Or.inr (JonesRep.ClosureContainsSU.of_equiv
      (homRepEquivOfIsoLeft e (W (m + 1)) n).symm (hd n l hn hl0 hlr hpar))
  · refine Or.inl ⟨fun f g => ?_⟩
    have h0 : ∀ f : Y ⟶ tensorPow (W (m + 1)) n, f = 0 := fun f => by
      by_contra hf
      exact hex ⟨f, hf⟩
    rw [h0 f, h0 g]

end IsTLType

end BraidRep.SmallRank
