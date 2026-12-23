/-
Loci cut out by equal members and containments under `z`.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.Existence

/-!
# Loci cut out by equalities of members and containments under `z`

The incidence relations of the moves ask some members of two chains to agree and `z` to carry some
members of one chain into those of the other two places lower.  Over intersections of charts such
conditions cut out a quotient of the ring of the product.

## Main results

* `CautisKamnitzer.IsLocusRing.swap`: the transposed relation.
* `CautisKamnitzer.exists_isLocusRing_of_containments`: the ring of such a locus.
-/

noncomputable section

open scoped TensorProduct

namespace CautisKamnitzer

open Submodule Chain

variable {N n N' n' : ℕ}

/-- The transposed relation has the same ring. -/
theorem IsLocusRing.swap {Rel : ChainRelation N n N' n'} {S : Finset (Frame N n)}
    {T : Finset (Frame N' n')} {B : Type} [CommRing B] [Algebra ℂ B] {K : Chain B N n}
    {L : Chain B N' n'} (h : IsLocusRing Rel S T K L) :
    IsLocusRing (fun C _ M M' => Rel C M' M) T S L K := by
  refine ⟨h.2.1, h.1, h.2.2.1, fun A _ _ K' L' hK' hL' hr => ?_⟩
  obtain ⟨φ, hφ, hu⟩ := h.2.2.2 A L' K' hL' hK' hr
  exact ⟨φ, hφ.symm, fun ψ hψ => hu ψ hψ.symm⟩

variable {R P : Type} [CommRing R] [Algebra ℂ R] [CommRing P] [Algebra ℂ P] {m : ℕ}

/-- **Equalities of members and containments under `z` cut out a locus.** -/
theorem exists_isLocusRing_of_containments (I J : Set ℕ) {Rel : ChainRelation N n N m}
    (hRel : ∀ (A : Type) [CommRing A] (M : Chain A N n) (L : Chain A N m),
      Rel A M L ↔ (∀ k ∈ I, M.member k = L.member k) ∧
        ∀ k ∈ J, (L.member (k + 2)).map (shift A N) ≤ M.member k)
    {S : Finset (Frame N n)} {T : Finset (Frame N m)} (hS : S.Nonempty) (hT : T.Nonempty)
    {U : Chain R N n} {V : Chain P N m} (hU : U.IsUniversalFor S) (hV : V.IsUniversalFor T) :
    ∃ (a : Ideal (R ⊗[ℂ] P)) (M : Chain ((R ⊗[ℂ] P) ⧸ a) N n) (L : Chain ((R ⊗[ℂ] P) ⧸ a) N m),
      IsLocusRing Rel S T M L := by
  let K : Chain (R ⊗[ℂ] P) N n := U.map
    (Algebra.TensorProduct.includeLeft : R →ₐ[ℂ] R ⊗[ℂ] P).toRingHom
  let K' : Chain (R ⊗[ℂ] P) N m := V.map
    (Algebra.TensorProduct.includeRight : P →ₐ[ℂ] R ⊗[ℂ] P).toRingHom
  have hK (k : ℕ) := ((hU.1 _ hS.choose_spec).map
    (Algebra.TensorProduct.includeLeft : R →ₐ[ℂ] R ⊗[ℂ] P).toRingHom).exists_isFramed_member k
  have hK' (k : ℕ) := ((hV.1 _ hT.choose_spec).map
    (Algebra.TensorProduct.includeRight : P →ₐ[ℂ] R ⊗[ℂ] P).toRingHom).exists_isFramed_member k
  obtain ⟨a₁, h₁⟩ := exists_ideal_of_le (fun k : I => K.member k) (fun k => K'.member k)
    fun k => hK' k
  obtain ⟨a₂, h₂⟩ := exists_ideal_of_le (fun k : I => K'.member k) (fun k => K.member k)
    fun k => hK k
  obtain ⟨a₃, h₃⟩ := exists_ideal_of_le (fun k : J => (K'.member (k + 2)).map (shift _ N))
    (fun k => K.member k) fun k => hK k
  refine ⟨a₁ ⊔ a₂ ⊔ a₃, ?_⟩
  obtain ⟨M, L, h, -, -⟩ := exists_isLocusRing_of_ideal (Rel := Rel) hU hV (I := a₁ ⊔ a₂ ⊔ a₃)
    fun C _ _ φ => by
      have hsup : (∀ x ∈ a₁ ⊔ a₂ ⊔ a₃, φ x = 0) ↔
          (∀ x ∈ a₁, φ x = 0) ∧ (∀ x ∈ a₂, φ x = 0) ∧ ∀ x ∈ a₃, φ x = 0 := by
        show a₁ ⊔ a₂ ⊔ a₃ ≤ RingHom.ker φ ↔
          a₁ ≤ RingHom.ker φ ∧ a₂ ≤ RingHom.ker φ ∧ a₃ ≤ RingHom.ker φ
        rw [sup_le_iff, sup_le_iff, and_assoc]
      have e₁ := h₁ C φ.toRingHom
      have e₂ := h₂ C φ.toRingHom
      have e₃ := h₃ C φ.toRingHom
      simp only [coordMap_map_shift, ← member_map, K, K', map_map, Subtype.forall] at e₁ e₂ e₃
      rw [hsup, hRel]
      exact ⟨fun ⟨p, q, r⟩ => ⟨fun k hk => le_antisymm (e₁.1 p k hk) (e₂.1 q k hk), e₃.1 r⟩,
        fun ⟨p, r⟩ => ⟨e₁.2 fun k hk => (p k hk).le, e₂.2 fun k hk => (p k hk).ge, e₃.2 r⟩⟩
  exact ⟨M, L, h⟩

end CautisKamnitzer
