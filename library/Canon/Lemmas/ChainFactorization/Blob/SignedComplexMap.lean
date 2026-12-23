/-
Maps of complexes of signed tuples.
-/
import Canon.BlobComplex.SignedComplex

/-!
# Maps of complexes of signed tuples

A map of entries and a linear map of the label modules that carries labels to labels give a chain
map of the complexes of signed tuples.

## Main results

* `BlobComplex.SignedComplex.chainsMap`, `BlobComplex.SignedComplex.chainsMap_gen`: the map on
  chains of one degree.
* `BlobComplex.SignedComplex.complexMap`: the chain map.
-/

open Function DirectSum CategoryTheory

universe u u' v w

noncomputable section

namespace BlobComplex.SignedComplex

open Classical

variable {k : Type w} [CommRing k] {β : Type u} {β' : Type u'}
  {L : Type v} [AddCommGroup L] [Module k L] {L' : Type v} [AddCommGroup L'] [Module k L']

local instance (V : ∀ m, (Fin m → β) → Submodule k L) (m : ℕ) : AddCommGroup (Diagrams V m) :=
  @DirectSum.instAddCommGroup (Fin m → β) (fun B => ↥(V m B)) fun B => (V m B).addCommGroup

variable {V : ∀ m, (Fin m → β) → Submodule k L}
  (hperm : ∀ {m} (B : Fin m → β) (σ : Equiv.Perm (Fin m)), V m (B ∘ σ) = V m B)
  {V' : ∀ m, (Fin m → β') → Submodule k L'}
  (hperm' : ∀ {m} (B : Fin m → β') (σ : Equiv.Perm (Fin m)), V' m (B ∘ σ) = V' m B)
  (φ : β → β') (f : L →ₗ[k] L') (hf : ∀ m B, ∀ x ∈ V m B, f x ∈ V' m (φ ∘ B))

include hf in
/-- The map on diagrams. -/
def diagramsMap (m : ℕ) : Diagrams V m →ₗ[k] Chains V' hperm' m :=
  DirectSum.toModule k _ _ fun B => (orderRelations V' hperm' m).mkQ ∘ₗ
    DirectSum.lof k _ (fun B => ↥(V' m B)) (φ ∘ B) ∘ₗ f.restrict (hf m B)

theorem diagramsMap_single {m : ℕ} (B : Fin m → β) (x : ↥(V m B)) :
    diagramsMap hperm' φ f hf m (single V B x) = gen V' hperm' (φ ∘ B) (f x.1) := by
  rw [diagramsMap, single, DirectSum.toModule_lof]
  exact (gen_eq V' hperm' (φ ∘ B) ⟨f x.1, hf m B x.1 x.2⟩).symm

include hf in
/-- The map on chains. -/
def chainsMap (m : ℕ) : Chains V hperm m →ₗ[k] Chains V' hperm' m :=
  (orderRelations V hperm m).liftQ (diagramsMap hperm' φ f hf m) (Submodule.span_le.2 (by
    rintro _ ⟨⟨B, σ, x⟩, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_zsmul, diagramsMap_single,
      diagramsMap_single, sub_eq_zero, ← gen_comp_perm V' hperm' (φ ∘ B) σ]
    rfl))

/-- The map on a generator. -/
theorem chainsMap_gen {m : ℕ} (B : Fin m → β) {x : L} (hx : x ∈ V m B) :
    chainsMap hperm hperm' φ f hf m (gen V hperm B x) = gen V' hperm' (φ ∘ B) (f x) := by
  rw [gen_eq V hperm B ⟨x, hx⟩]
  exact diagramsMap_single hperm' φ f hf B ⟨x, hx⟩

variable (hdel : ∀ {m} (B : Fin (m + 1) → β) (i : Fin (m + 1)),
    V (m + 1) B ≤ V m (B ∘ i.succAbove))
  (hdel' : ∀ {m} (B : Fin (m + 1) → β') (i : Fin (m + 1)),
    V' (m + 1) B ≤ V' m (B ∘ i.succAbove))

/-- The map commutes with the boundary. -/
theorem boundary_comp_chainsMap (m : ℕ) :
    boundary V' hperm' hdel' m ∘ₗ chainsMap hperm hperm' φ f hf (m + 1) =
      chainsMap hperm hperm' φ f hf m ∘ₗ boundary V hperm hdel m := by
  refine Submodule.linearMap_qext _ (DirectSum.linearMap_ext k fun B => LinearMap.ext fun x => ?_)
  show boundary V' hperm' hdel' m
      (chainsMap hperm hperm' φ f hf (m + 1) (Submodule.Quotient.mk (single V B x))) =
    chainsMap hperm hperm' φ f hf m (boundary V hperm hdel m (Submodule.Quotient.mk (single V B x)))
  rw [← gen_eq, chainsMap_gen hperm hperm' φ f hf B x.2,
    boundary_gen V' hperm' hdel' (hf _ B x.1 x.2), boundary_gen V hperm hdel x.2, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, chainsMap_gen hperm hperm' φ f hf _ (hdel B i x.2)]
  rfl

end BlobComplex.SignedComplex

namespace BlobComplex.SignedComplex

universe z

variable {k : Type w} [CommRing k] {β β' : Type z} {L L' : Type w} [AddCommGroup L] [Module k L]
  [AddCommGroup L'] [Module k L'] {V : ∀ m, (Fin m → β) → Submodule k L}
  {V' : ∀ m, (Fin m → β') → Submodule k L'}

/-- The chain map of complexes of signed tuples. -/
def complexMap (hperm : ∀ {m} (B : Fin m → β) (σ : Equiv.Perm (Fin m)), V m (B ∘ σ) = V m B)
    (hperm' : ∀ {m} (B : Fin m → β') (σ : Equiv.Perm (Fin m)), V' m (B ∘ σ) = V' m B)
    (hdel : ∀ {m} (B : Fin (m + 1) → β) (i : Fin (m + 1)), V (m + 1) B ≤ V m (B ∘ i.succAbove))
    (hdel' : ∀ {m} (B : Fin (m + 1) → β') (i : Fin (m + 1)),
      V' (m + 1) B ≤ V' m (B ∘ i.succAbove))
    (φ : β → β') (f : L →ₗ[k] L') (hf : ∀ m B, ∀ x ∈ V m B, f x ∈ V' m (φ ∘ B)) :
    complex V hperm hdel ⟶ complex V' hperm' hdel' :=
  ChainComplex.ofHom (fun m => ModuleCat.ofHom (chainsMap hperm hperm' φ f hf m)) fun m => by
    simp only [complex, ChainComplex.of_d]
    exact ModuleCat.hom_ext (boundary_comp_chainsMap hperm hperm' φ f hf hdel hdel' m)

end BlobComplex.SignedComplex

end
