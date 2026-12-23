/-
The Grothendieck group of a p-DG algebra is a module over the cyclotomic integers: proof.
-/
import Canon.Algebra.PDG.GrothendieckGroup.Statements
import Canon.Lemmas.PDG.Derived.Fractions
import Canon.Lemmas.PDG.Derived.ShiftModule

/-!
# The module structure of the Grothendieck group of a p-DG algebra: proof

The shift gives an automorphism of `K₀`; filtering the truncations of `H ⊗ M` by the powers of
the differential shows that the classes of the shifts `M{iδ}`, `i < p`, add up to zero.
-/

open CategoryTheory Limits Polynomial

namespace PDG

universe u

/-- **The Grothendieck group of a p-DG algebra is a module over `O_p`** (Khovanov–Qi).

Route: the book (p. 20) lets the Grothendieck group of stable finite-dimensional `H`-modules, which
is `O_p`, act by the exact tensor product with compact objects. Departure: this bifunctor is not
used; what it gives is shown directly. `q` is the automorphism induced by the shift
(`PDG.GrothendieckGroup.exists_shift_equiv`), and the relation, which says that the contractible
`H ⊗ M` has class zero, comes from a filtration by the powers of `∂`
(`PDG.Mod.isExactTriple_trunc`): not of `H ⊗ M` but of its quotient `k[∂]/(∂^(p-1)) ⊗ M`, which is
the cone of `M → 0` (`PDG.Mod.nonempty_cone_iso_trunc`). Further departures: compactness of the
terms is got from the inclusion into a cone being a weak cokernel
(`PDG.exists_coneIncl_comp_eq_derived`, `PDG.IsCompact.of_cone`), not from long exact sequences;
the coproducts of the derived category are the direct sums, by a left calculus of fractions of the
quasi-isomorphisms (`PDG.hasCoproducts_derivedCategory`, `PDG.exists_isQuasiIso_pushout`). -/
theorem grothendieckGroup_module_cyclotomic_proved (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] (δ : ℤ) (hδ : 0 < δ) (A : Alg k p δ) :
    HasCoproducts.{u} (DerivedCategory A) ∧
    (∃ q : GrothendieckGroup A ≃+ GrothendieckGroup A,
      (∀ (M : Mod A) (hM : IsCompact.{u} (toDerived M)),
        ∃ hM' : IsCompact.{u} (toDerived (M.shift (-δ))),
          q (GrothendieckGroup.of (toDerived M) hM) =
            GrothendieckGroup.of (toDerived (M.shift (-δ))) hM') ∧
      (∀ x, ∑ i ∈ Finset.range p, q^[i] x = 0) ∧
      ∃ _ : _root_.Module (AdjoinRoot (∑ i ∈ Finset.range p, (X : ℤ[X]) ^ i))
          (GrothendieckGroup A),
        ∀ x, AdjoinRoot.root (∑ i ∈ Finset.range p, (X : ℤ[X]) ^ i) • x = q x) ∧
    ∃ _ : _root_.Module (AdjoinRoot (∑ i ∈ Finset.range p, (X : ℤ[X]) ^ (δ.toNat * i)))
        (GrothendieckGroup A),
      ∀ (M : Mod A) (hM : IsCompact.{u} (toDerived M)),
        ∃ hM' : IsCompact.{u} (toDerived (M.shift 1)),
          AdjoinRoot.root (∑ i ∈ Finset.range p, (X : ℤ[X]) ^ (δ.toNat * i)) •
              GrothendieckGroup.of (toDerived M) hM =
            GrothendieckGroup.of (toDerived (M.shift 1)) hM' := by
  have hcop := hasCoproducts_derivedCategory (A := A)
  obtain ⟨q, hq⟩ := GrothendieckGroup.exists_shift_equiv (A := A) (-δ)
  have hqi : ∀ (M : Mod A) (hM : IsCompact.{u} (toDerived M)) (i : ℕ),
      q^[i] (GrothendieckGroup.of (toDerived M) hM) =
        GrothendieckGroup.of (toDerived (M.shift (i * (-δ)))) (hM.shift _) := by
    intro M hM i
    induction i with
    | zero =>
      refine GrothendieckGroup.of_eq_of_iso _ _ (toDerivedIso ?_)
      rw [Nat.cast_zero, zero_mul]
      exact (Mod.shiftZeroIso M).symm
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih, hq]
      exact GrothendieckGroup.of_eq_of_iso _ _
        (toDerivedIso (Mod.shiftShiftIso M _ _ _ (by push_cast; ring)))
  have hsum : ∀ x, ∑ i ∈ Finset.range p, q^[i] x = 0 := fun x => by
    induction x using GrothendieckGroup.induction_on with
    | zero => simp [iterate_map_zero]
    | of Z hZ =>
      have := Localization.essSurj (derivedQ A) (quasiIso A)
      obtain ⟨M, ⟨e⟩⟩ : ∃ M : Mod A, Nonempty (Z ≅ toDerived M) :=
        ⟨((derivedQ A).objPreimage Z).as, ⟨((derivedQ A).objObjPreimageIso Z).symm⟩⟩
      rw [GrothendieckGroup.of_eq_of_iso hZ (hZ.of_iso e) e,
        Finset.sum_congr rfl fun i _ => hqi M (hZ.of_iso e) i]
      rw [← GrothendieckGroup.sum_of_shift_eq_zero
          ((hZ.of_iso e).shift (((p - 1 : ℕ) : ℤ) * (-δ))), ← Finset.sum_range_reflect _ p]
      refine Finset.sum_congr rfl fun i hi => GrothendieckGroup.of_eq_of_iso _ _
        (toDerivedIso (Mod.shiftShiftIso M _ _ _ ?_).symm)
      have hip : i ≤ p - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.1 hi)
      rw [Nat.cast_sub hip]
      ring
    | neg Z hZ h => simp [iterate_map_neg, h]
    | add x y hx hy => simp [iterate_map_add, Finset.sum_add_distrib, hx, hy]
  obtain ⟨v, hv, inst, hroot⟩ := GrothendieckGroup.exists_module_shift_one (A := A) δ.toNat
    (Int.toNat_of_nonneg hδ.le)
  exact ⟨hcop, ⟨q, fun M hM => ⟨hM.shift (-δ), hq M hM⟩, hsum,
    exists_module_of_sum_iterate_eq_zero q p hsum⟩, inst, fun M hM =>
    ⟨hM.shift 1, (hroot _).trans (hv M hM)⟩⟩

end PDG
