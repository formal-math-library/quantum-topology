import Canon.Lemmas.BraidRep.SmallRank.CablingTL
import Canon.Lemmas.BraidRep.SmallRank.CableFamily
import Canon.Lemmas.JonesRep.Cable.FaceSpectrum

/-!
# Members of a family of Temperley–Lieb type and the cabled path model

Let `V` be of Temperley–Lieb type at `r ≥ 4` with the family `W 1, …, W (r - 1)` in a unitary
braided fusion category, and let `0 < m`, `m + 1 < r`. The space `Hom(W ℓ, W (m + 1)^{⊗n})` is
the cable space of the sector `ℓ` of the path model on `m n` strands
(`Canon/Lemmas/BraidRep/SmallRank/CablingTL`), and the cable space has the walks of the face
model `JonesRep.Cable.lastBlock r m` on the graph `JonesRep.Cable.Adm r m` as a basis in which the
crossings of adjacent cables are the generators of the face model
(`Canon/Lemmas/JonesRep/Cable/CoarseGen`). So the properties of the face model pass to `W (m + 1)`.

* `IsTLType.closureContainsSU_homRep_of_dense`: density of the face model on walks of `n + 1`
  steps gives density of the braid group on `Hom(W ℓ, W (m + 1)^{⊗(n+1)})`.
* `IsTLType.finrank_hom_tensorPow_member`: the dimension of `Hom(W ℓ, W (m + 1)^{⊗n})` is the
  number of walks of `n` steps to `ℓ`.
* `IsTLType.isBraidingUniversal_member_of_dense`: `W (m + 1)` is braiding universal when the
  face model is dense from `n₀` steps on and some sector from there on has two walks.
-/

namespace BraidRep.SmallRank

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat JonesRep JonesRep.Cable
  Matrix

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [BraidedCategory C] [DaggerCategory C] [IsUnitaryFusion C]

namespace IsTLType

variable {r : ℕ} {V : C} {W : ℕ → C}

/-- **Density for a member of the family, from the face model.** For `V` of Temperley–Lieb type
at `r ≥ 4`, `0 < m`, `m + 1 < r` and `ℓ + m (n + 1)` odd: if the face model of the cables of `m`
strands is dense on the walks of `n + 1` steps, the closed image of the braid group on
`Hom(W ℓ, W (m + 1)^{⊗(n+1)})` contains the special unitary group. -/
theorem closureContainsSU_homRep_of_dense (h : IsTLType r V W) (hr : 4 ≤ r) {m : ℕ}
    (hm : 0 < m) (hmr : m + 1 < r) {n ℓ : ℕ} (h0 : 0 < ℓ) (hℓ : ℓ < r)
    (hpar : (ℓ + m * (n + 1)) % 2 = 1)
    (hd : Face.Dense r (Adm r m) (lastBlock r m) (n + 1)) :
    ClosureContainsSU (homRep ℂ (W ℓ) (W (m + 1)) (n + 1)) := by
  have hb : Face.IsBraided r (Adm r m) (lastBlock r m) (n + 1) ℓ := isBraided r m (n + 1) ℓ
  refine h.closureContainsSU_homRep_cable hr hm hmr h0 hℓ hpar hb.rep (coarse r m (n + 1) ℓ)
    (coarse_injective r m (n + 1) ℓ) (range_coarse r m (n + 1) ℓ) (fun k u => ?_)
    (hb.closureContainsSU_rep hd)
  rw [Face.IsBraided.rep_σ, Matrix.toLin'_apply]
  exact (cableBraid_mulVec_coarse (by have := k.2; omega) u).symm

/-- **The dimension of the morphisms to a tensor power of a member of the family.** For `V` of
Temperley–Lieb type at `r ≥ 4`, `0 < m`, `m + 1 < r`, `0 < n` and `ℓ + m n` odd, the dimension of
`Hom(W ℓ, W (m + 1)^{⊗n})` is the number of walks of `n` steps from `1` to `ℓ` on the graph
`JonesRep.Cable.Adm r m`. -/
theorem finrank_hom_tensorPow_member (h : IsTLType r V W) (hr : 4 ≤ r) {m : ℕ} (hm : 0 < m)
    (hmr : m + 1 < r) {n ℓ : ℕ} (hn : 0 < n) (h0 : 0 < ℓ) (hℓ : ℓ < r)
    (hpar : (ℓ + m * n) % 2 = 1) :
    Module.finrank ℂ (W ℓ ⟶ tensorPow (W (m + 1)) n) = Fintype.card (CPath r m n ℓ) := by
  obtain ⟨e⟩ := h.nonempty_linearEquiv_cableSpace hr hm hmr hn h0 hℓ hpar
  rw [← e.finrank_eq, ← range_coarse, LinearMap.finrank_range_of_inj (coarse_injective r m n ℓ),
    Module.finrank_fintype_fun_eq_card]

/-- **Braiding universality of a member of the family, from the face model.** For `V` of
Temperley–Lieb type at `r ≥ 4`, `0 < m` and `m + 1 < r`: if the face model of the cables of `m`
strands is dense on the walks of `n` steps for all `n ≥ n₀ > 0`, and some sector `ℓ` with
`ℓ + m n` odd has at least two walks of `n ≥ n₀` steps, then `W (m + 1)` is braiding
universal. -/
theorem isBraidingUniversal_member_of_dense (h : IsTLType r V W) (hr : 4 ≤ r) {m : ℕ}
    (hm : 0 < m) (hmr : m + 1 < r) (n₀ : ℕ) (hn₀ : 0 < n₀)
    (hd : ∀ n, n₀ ≤ n → Face.Dense r (Adm r m) (lastBlock r m) n)
    (h2 : ∃ n ℓ : ℕ, n₀ ≤ n ∧ 0 < ℓ ∧ ℓ < r ∧ (ℓ + m * n) % 2 = 1 ∧
      2 ≤ Fintype.card (CPath r m n ℓ)) :
    IsBraidingUniversal (W (m + 1)) := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have hker : HasKernels C := by
    obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := ℂ) (C := C)
    infer_instance
  refine h.isBraidingUniversal_member (by omega) hmr n₀ (fun n ℓ hn h0 hℓ hpar => ?_) ?_
  · obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    exact h.closureContainsSU_homRep_of_dense hr hm hmr h0 hℓ hpar (hd _ hn)
  · obtain ⟨n, ℓ, hn, h0, hℓ, hpar, hcard⟩ := h2
    refine ⟨n, ℓ, hn, h0, hℓ, ?_⟩
    rw [h.finrank_hom_tensorPow_member hr hm hmr (by omega) h0 hℓ hpar]
    exact hcard

end IsTLType

end BraidRep.SmallRank
