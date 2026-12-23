/-
Representations of the polynomial core from compatibility along single moves.
-/
import Canon.Lemmas.QuantumTeichmuller.Shadow.CoreFamily
import Canon.QuantumTeichmuller.CoreRepresentation

/-!
# Compatibility along single moves

A representation of the polynomial core is a family of representations of the Chekhov–Fock
algebras compatible in pairs.  It is enough to know the compatibility for two triangulations that
differ by one re-indexing or by one diagonal exchange (Bonahon–Liu, Lemma 25), here for
irreducible representations at a root of unity of odd order.

## Main results

* `Checks.exists_coreRepresentation_hom_eq_iff`: compatibility along single moves is enough.
-/

open CentralFractionEval FareySet FareySet.IdealTriangulation Skein.QuantumTorus

namespace Checks

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι] [DecidableEq ι] {k : Type*} [Field k]
  [IsAlgClosed k] {κ : kˣ} {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [Nontrivial V] {N : ℕ}

/-- **Compatibility along single moves.** A family of irreducible representations is a
representation of the polynomial core exactly when the members at any two triangulations that
differ by one re-indexing or one diagonal exchange are compatible. -/
theorem exists_coreRepresentation_hom_eq_iff (hκN : (κ : k) ^ N = 1) (hN : Odd N)
    {Θ : ∀ T T' : IdealTriangulation G p cusp ι,
      T'.InnerFractionAlgebra k κ ≃ₐ[k] T.InnerFractionAlgebra k κ}
    (hΘ : IsCoordinateChange κ Θ)
    (hom : ∀ T : IdealTriangulation G p cusp ι, T.InnerChekhovFock k κ →ₐ[k] Module.End k V)
    (hirr : ∀ (T : IdealTriangulation G p cusp ι) (W : Submodule k V),
      (∀ a, ∀ v ∈ W, hom T a v ∈ W) → W = ⊥ ∨ W = ⊤) :
    (∃ ρ : CoreRepresentation G p cusp ι κ V, ρ.hom = hom) ↔
      ∀ T T' : IdealTriangulation G p cusp ι,
        ((∃ α : Equiv.Perm ι, T' = T.reindex α) ∨ ∃ i, T.IsFlip T' i) →
        ∀ (i : ι) (hi : T'.IsInnerEdge i), ∃ P Q : T.InnerChekhovFock k κ,
          Q ≠ 0 ∧ IsUnit (hom T Q) ∧
          Θ T T' (T'.innerFractionGen κ i hi) =
            toFractionField κ T.edgeFormInner P * (toFractionField κ T.edgeFormInner Q)⁻¹ ∧
          hom T' (InnerChekhovFock.gen κ T' i hi) = hom T P * Ring.inverse (hom T Q) := by
  constructor
  · rintro ⟨ρ, rfl⟩ T T' - i hi
    obtain ⟨Θ', hΘ', h⟩ := ρ.compatible
    obtain rfl := hΘ'.unique hΘ
    exact h T T' i hi
  intro hstep
  have hcd := fun T => hasCentralDenominators_of_irreducible hκN hN (hom T) (hirr T)
  let Q : IdealTriangulation G p cusp ι → IdealTriangulation G p cusp ι → Prop := fun T T' =>
    ∀ a, TakesValue (K := T.InnerFractionAlgebra k κ) (toFractionField κ T.edgeFormInner) (hom T)
      (Θ T T' (toFractionField κ T'.edgeFormInner a)) (hom T' a)
  have htrans : ∀ {T T' T''}, Q T T' → Q T' T'' → Q T T'' := fun h h' =>
    hΘ.takesValue_trans (hcd _) h h'
  have hmove : ∀ T T', ((∃ α : Equiv.Perm ι, T' = T.reindex α) ∨ ∃ i, T.IsFlip T' i) →
      Q T T' := by
    intro T T' hT a
    have : Fintype {i : ι // T'.IsInnerEdge i} := Fintype.ofFinite _
    refine takesValue_map_of_forall_single (j' := toFractionField κ T'.edgeFormInner)
      toFractionField_injective (hcd T) (Θ T T').toAlgHom (hom T') (fun i => ?_) a
    obtain ⟨P, Q, hQ0, hQu, hPQ, hval⟩ := hstep T T' hT i.1 i.2
    refine takesValue_of_mul_eq (hcd T) (a := P) hQu ?_ ?_
    · show Θ T T' (T'.innerFractionGen κ i.1 i.2) * _ = _
      rw [hPQ]
      exact inv_mul_cancel_right₀ (toFractionField_ne_zero hQ0) _
    · show hom T' (InnerChekhovFock.gen κ T' i.1 i.2) * _ = _
      rw [hval, mul_assoc, Ring.inverse_mul_cancel _ hQu, mul_one]
  have hall : ∀ T T', Q T T' := by
    intro T T'
    have := T.isFareyAction
    obtain ⟨α, hpath⟩ := exists_reflTransGen_isFlip T T'
    have hgen : ∀ U, Relation.ReflTransGen (fun U U' => ∃ i, U.IsFlip U' i) T U → Q T U := by
      intro U hU
      induction hU with
      | refl => exact hΘ.takesValue_refl (hom T)
      | tail _ hflip ih => exact htrans ih (hmove _ _ (.inr hflip))
    exact htrans (hgen _ hpath)
      (hmove _ _ (.inl ⟨α⁻¹, eq_reindex_inv_of_eq_reindex rfl⟩))
  refine ⟨⟨hom, Θ, hΘ, fun T T' i hi => ?_⟩, rfl⟩
  obtain ⟨a, z, -, hzu, hxa, hMa⟩ := hall T T' (InnerChekhovFock.gen κ T' i hi)
  have hz0 : z ≠ 0 := fun h0 => hzu.ne_zero (by rw [h0, map_zero])
  refine ⟨a, z, hz0, hzu, ?_, ?_⟩
  · exact (eq_mul_inv_iff_mul_eq₀ (toFractionField_ne_zero hz0)).2 hxa
  · rw [← hMa, mul_assoc, Ring.mul_inverse_cancel _ hzu, mul_one]

end Checks
