import Canon.Lemmas.BraidRep.CableIdempotent
import Canon.Lemmas.BraidRep.SmallRank.TLData
import Canon.Lemmas.JonesRep.TLKernel
import Canon.Lemmas.TensorCat.EndRing
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Canon.Lemmas.TensorCat.TensorFactorScalar

/-!
# The Jones–Wenzl summand of a tensor power of an object of Temperley–Lieb type

Let `V` be an object of Temperley–Lieb type at `r` with the family `W 1, …, W (r - 1)` in a
fusion category over `ℂ`, with path bases of the spaces `Hom(W ℓ, V^{⊗(n+1)})` in which the
Temperley–Lieb generators act by nonzero multiples of the matrices of the path model. Then for
`m + 1 < r` the object `W (m + 1)` is a retract of `V^{⊗m}`, its inclusion is killed by the
cap–cup on any two adjacent strands, and the complementary idempotent is a sum of morphisms
that begin with the cap–cup on two adjacent strands
(`BraidRep.SmallRank.IsTLType.exists_jonesWenzl`). These are the hypotheses of the cable
criterion (`BraidRep.cableIncl_comp_placeNat_eq_zero`,
`BraidRep.comp_cableProj_comp_cableIncl_eq_self`).
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits

universe w v u

/-- In a semisimple locally finite category over a field the endomorphism ring of every object
is a semisimple ring. -/
theorem isSemisimpleRing_end_of_isSemisimple (k : Type w) [Field k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [IsLocallyFinite k C] [IsSemisimple C]
    (X : C) : IsSemisimpleRing (End X) := by
  have := IsLocallyFinite.hasKernels k C
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := exists_bicone_simple k X
  have := isSemisimpleRing_end_of_bicone b hb hS
  let φ : End b.pt ≃+* End X :=
    { e.symm.conj with
      map_add' := fun f g => by
        change e.symm.conj (f + g) = e.symm.conj f + e.symm.conj g
        simp only [Iso.conj_apply]
        rw [Preadditive.add_comp, Preadditive.comp_add] }
  exact φ.isSemisimpleRing

end TensorCat

namespace JonesRep

/-- For `n + 1 < r` there is a walk of `n` steps from `1` to `n + 1`. -/
theorem nonempty_path_last {r : ℕ} : ∀ n : ℕ, n + 1 < r → Nonempty (Path r n (n + 1))
  | 0, h => by
    have hr : 1 < r := by omega
    have h1 : Fintype.card (Path r 0 (0 + 1)) = 1 := by
      rw [card_path_zero, if_pos ⟨rfl, hr⟩]
    exact Fintype.card_pos_iff.1 (by omega)
  | n + 1, h => by
    have hn : n + 1 < r := by omega
    obtain ⟨q⟩ := nonempty_path_last n hn
    have h0 : 0 < n + 1 + 1 := by omega
    let q' : Path r n (n + 1 + 1 - 1) := q
    exact ⟨(pathSuccEquiv r n (n + 1 + 1) h0 h).symm (Sum.inl q')⟩

end JonesRep

namespace BraidRep.SmallRank

open CategoryTheory MonoidalCategory TensorCat JonesRep

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] {r : ℕ} {V : C} {W : ℕ → C}

/-- **The Jones–Wenzl summand.** For an object `V` of Temperley–Lieb type with path bases of
the spaces `Hom(W ℓ, V^{⊗(n+1)})` in which the Temperley–Lieb generators act by `σ ≠ 0` times
the matrices of the path model, and for `0 < m`, `m + 1 < r`: the object `W (m + 1)` is a
retract of `V^{⊗m}`, its inclusion is killed by the cap–cup on any two adjacent strands, and
the complementary idempotent is a sum of morphisms that begin with the cap–cup on two adjacent
strands. -/
theorem IsTLType.exists_jonesWenzl (h : IsTLType r V W) [ExactPairing V V] {σ : ℂ}
    (hσ : σ ≠ 0)
    (hbasis : ∀ n ℓ, 0 < ℓ → ℓ < r → (n + ℓ) % 2 = 0 →
      ∃ e : (Path r (n + 1) ℓ → ℂ) ≃ₗ[ℂ] (W ℓ ⟶ tensorPow V (n + 1)),
        ∀ (i : Fin n) (k : ℕ) (hk : k + 1 + i = n) (v : Path r (n + 1) ℓ → ℂ),
          e v ≫ BraidRep.tl V n i =
            σ • e (((JonesRep.tl r (n + 1) ℓ ⟨k, by omega⟩).map Complex.ofReal).mulVec v))
    {m : ℕ} (hm : 0 < m) (hmr : m + 1 < r) :
    ∃ (i : W (m + 1) ⟶ tensorPow V m) (p : tensorPow V m ⟶ W (m + 1))
      (x : ℕ → (tensorPow V m ⟶ tensorPow V m)),
      i ≫ p = 𝟙 _ ∧ (∀ j, j + 1 < m → i ≫ placeNat V (ε_ V V ≫ η_ V V) m j = 0) ∧
      p ≫ i + ∑ j ∈ Finset.range (m - 1), placeNat V (ε_ V V ≫ η_ V V) m j ≫ x j = 𝟙 _ := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB ℂ
  have := IsLocallyFinite.hasKernels ℂ C
  have hsimple := h.simple (n + 1 + 1) (by omega) hmr
  obtain ⟨D⟩ := h.nonempty_fusionData
  obtain ⟨u⟩ := h.unit
  -- a morphism from a member of the family killed by all cap–cups corresponds to a vector
  -- killed by all Temperley–Lieb matrices
  have hkill : ∀ ℓ (e : (Path r (n + 1) ℓ → ℂ) ≃ₗ[ℂ] (W ℓ ⟶ tensorPow V (n + 1))),
      (∀ (i : Fin n) (k : ℕ) (hk : k + 1 + i = n) (v : Path r (n + 1) ℓ → ℂ),
        e v ≫ BraidRep.tl V n i =
          σ • e (((JonesRep.tl r (n + 1) ℓ ⟨k, by omega⟩).map Complex.ofReal).mulVec v)) →
      ∀ v : Path r (n + 1) ℓ → ℂ,
        (∀ j, j + 1 < n + 1 → e v ≫ placeNat V (ε_ V V ≫ η_ V V) (n + 1) j = 0) →
        ∀ k : Fin (n + 1 - 1),
          ((JonesRep.tl r (n + 1) ℓ k).map Complex.ofReal).mulVec v = 0 := by
    intro ℓ e he v hv k
    have hk : (k : ℕ) < n := by have := k.isLt; omega
    have h1 := he ⟨n - 1 - k, by omega⟩ k (by simp only; omega) v
    have h2 := hv (n - 1 - k) (by omega)
    rw [placeNat_eq_place V _ n ⟨n - 1 - k, by omega⟩] at h2
    change e v ≫ BraidRep.tl V n ⟨n - 1 - k, by omega⟩ = 0 at h2
    rw [h2] at h1
    have h3 := (smul_eq_zero.1 h1.symm).resolve_left hσ
    exact (LinearEquiv.map_eq_zero_iff e).1 h3
  -- the top sector
  obtain ⟨e₀, he₀⟩ := hbasis n (n + 1 + 1) (by omega) hmr (by omega)
  obtain ⟨q⟩ := nonempty_path_last (r := r) (n + 1) hmr
  let w : Path r (n + 1) (n + 1 + 1) → ℂ := fun _ => 1
  have hw : w ≠ 0 := fun h0 => one_ne_zero (congrFun h0 q)
  have hi0 : e₀ w ≠ 0 := fun h0 => hw ((LinearEquiv.map_eq_zero_iff e₀).1 h0)
  obtain ⟨p, hp⟩ := IsSemisimpleObject.exists_retraction
    (exists_bicone_simple ℂ (tensorPow V (n + 1))) hi0
  have hline : ∀ g : W (n + 1 + 1) ⟶ tensorPow V (n + 1), ∃ c : ℂ, g = c • e₀ w := by
    intro g
    obtain ⟨v, rfl⟩ := e₀.surjective g
    refine ⟨v q, ?_⟩
    rw [← map_smul]
    congr 1
    funext q'
    rw [Subsingleton.elim q' q]
    simp [w]
  have hJW1 : ∀ j, j + 1 < n + 1 → e₀ w ≫ placeNat V (ε_ V V ≫ η_ V V) (n + 1) j = 0 := by
    intro j hj
    rw [placeNat_eq_place V _ n ⟨j, by omega⟩]
    have h1 := he₀ ⟨j, by omega⟩ (n - 1 - j) (by simp only; omega) w
    rw [tl_last_eq_zero] at h1
    change e₀ w ≫ BraidRep.tl V n ⟨j, by omega⟩ = 0
    rw [h1, Matrix.map_zero _ Complex.ofReal_zero, Matrix.zero_mulVec, map_zero, smul_zero]
  have := isSemisimpleRing_end_of_isSemisimple ℂ (tensorPow V (n + 1))
  obtain ⟨x, hx⟩ := exists_add_sum_placeNat_comp_eq_id (ε_ V V ≫ η_ V V) (e₀ w) p
    (fun g hg => PathBasis.comp_eq_self_of_family (by omega) D u (ε_ V V ≫ η_ V V) (p ≫ e₀ w)
      (fun ℓ h0 hℓ hpar g' hg' => by
        by_cases htop : ℓ = n + 1 + 1
        · subst htop
          obtain ⟨c, rfl⟩ := hline g'
          rw [Linear.smul_comp, ← Category.assoc, hp, Category.id_comp]
        · obtain ⟨e, he⟩ := hbasis n ℓ h0 hℓ (by omega)
          obtain ⟨v, rfl⟩ := e.surjective g'
          have hv0 : v = 0 :=
            eq_zero_of_forall_tl_mulVec_eq_zero htop v (hkill ℓ e he v hg')
          rw [hv0, map_zero, Limits.zero_comp])
      g hg)
  exact ⟨e₀ w, p, x, hp, hJW1, hx⟩

end BraidRep.SmallRank
