/-
Decorated duals of numbered triangulations.
-/
import Canon.DefectTQFT.Proofs.PL.NormalNumbering
import Canon.Lemmas.DefectTQFT.Orbifold.DualRelabel

/-!
# Decorated duals in normal numberings

The decorated dual of a triangulation is the decorated dual of its image in `ℕ`, with any signs
that give the values of the chain of its signs there. A renaming of this image that increases on
each face renames the dual, and takes the barycentres of an end numbered by `ι` to those numbered
through the renaming.

Everything here serves the proof that the orbifold of a defect theory is a closed theory.

* `DefectTQFT.OrbifoldLabels.dualComplex_extendSign_eq_natDual`: triangulations.
* `DefectTQFT.OrbifoldLabels.natDual_numbering`: renamed numberings.
-/

open Finset Function Pachner
open Canon.Stellar (baseFaces push)

noncomputable section

namespace DefectTQFT

universe u

variable {M : Type*} [TopologicalSpace M] {T : TriangulationB M} {d : ℕ}

namespace OrbifoldLabels

variable {n : ℕ} {D : DefectData.{u} n} (A : OrbifoldLabels D) {c : ℕ}

/-- **The dual of a triangulation** is that of its image in `ℕ` with signs of the values there. -/
theorem dualComplex_extendSign_eq_natDual (hd : d + c = n) (ε : T.Simplex d → ℤˣ)
    (hK : IsFiniteComplex (rename Fin.valEmbedding (baseFaces T.complex))) {σ : Finset ℕ → ℤˣ}
    (hσ : ∀ g, Injective g → univ.image g ∈ rename Fin.valEmbedding (baseFaces T.complex) →
      ((natSign σ (List.ofFn g) : ℤˣ) : ℤ) = push Fin.valEmbedding (signedTuples T ε) g) :
    A.dualComplex c T.complex.toPreAbstractSimplicialComplex (extendSign ε) =
      A.natDual c (rename Fin.valEmbedding (baseFaces T.complex)) hK (natSign σ) := by
  classical
  set σ₀ : Finset ℕ → ℤˣ := fun F => extendSign ε (univ.filter fun i : Fin T.numVertices =>
    (i : ℕ) ∈ F)
  have hσ₀ : ∀ u : Finset (Fin T.numVertices), σ₀ (u.image Fin.val) = extendSign ε u := fun u => by
    simp only [σ₀]
    congr 1
    ext i
    simp [Fin.val_inj]
  refine (A.dualComplex_eq_natDual _ _ hK (natSign σ₀) fun l => ?_).trans
    (A.natDual_congr hK fun l hnd hl hlen => ?_)
  · have e : (l.map Fin.val).toFinset = l.toFinset.image Fin.val := by
      ext
      simp
    rw [natSign, e, hσ₀, inversions_map_val, listingSign]
  obtain ⟨u, hu, e⟩ := hl
  replace e : u.image Fin.val = l.toFinset := e
  have hlc : l.toFinset.card = d + 1 := by
    rw [List.card_toFinset, List.dedup_eq_self.2 hnd]
    omega
  have huc : u.card = d + 1 := by
    rw [← card_image_of_injective u Fin.val_injective, e, hlc]
  have humem : u ∈ T.complex.faces := hu.resolve_left fun h => by simp [h] at huc
  let s : T.Simplex d := ⟨u, humem, huc⟩
  have him : univ.image (Fin.valEmbedding ∘ s.vertex) = l.toFinset := by
    rw [← image_image, TriangulationB.Simplex.vertex, image_orderEmbOfFin_univ]
    exact e
  have hg : Injective (Fin.valEmbedding ∘ s.vertex) :=
    Fin.valEmbedding.injective.comp s.vertex.injective
  have h := hσ _ hg (him.symm ▸ ⟨u, hu, e⟩)
  have hv : push Fin.valEmbedding (signedTuples T ε) (Fin.valEmbedding ∘ s.vertex) = (ε s : ℤ) :=
    (push_signedTuples_vertex_comp s 1).trans (by simp)
  rw [hv, Units.val_inj] at h
  have hmono : (List.ofFn (Fin.valEmbedding ∘ s.vertex)).Pairwise (· ≤ ·) :=
    List.pairwise_ofFn.2 fun i j hij => le_of_lt ((s.vertex.strictMono hij) :)
  rw [natSign, toFinset_ofFn, inversions_eq_zero hmono, pow_zero, mul_one] at h
  replace h : σ (univ.image (Fin.valEmbedding ∘ s.vertex)) = ε s := h
  rw [natSign, natSign, ← e, hσ₀]
  congr 1
  rw [him, ← e] at h
  rw [h, extendSign, dif_pos ⟨humem, huc⟩]

/-- A renaming that increases on each face carries the dual of one numbering of a triangulation
to that of the other. -/
theorem natDual_numbering (hd : d + c = n) {ε : T.Simplex d → ℤˣ}
    (ψ φ : Fin T.numVertices ↪ ℕ) {f : ℕ → ℕ} (hfψ : f ∘ ψ = φ)
    (hinj : Set.InjOn f (vertexSet (rename ψ (baseFaces T.complex))))
    (hmono : ∀ s ∈ rename ψ (baseFaces T.complex), StrictMonoOn f (s : Set ℕ))
    (hK : IsFiniteComplex (rename ψ (baseFaces T.complex)))
    (hK' : IsFiniteComplex (rename φ (baseFaces T.complex))) {σ σ' : Finset ℕ → ℤˣ}
    (hσ : ∀ g, Injective g → univ.image g ∈ rename ψ (baseFaces T.complex) →
      ((natSign σ (List.ofFn g) : ℤˣ) : ℤ) = push ψ (signedTuples T ε) g)
    (hσ' : ∀ g, Injective g → univ.image g ∈ rename φ (baseFaces T.complex) →
      ((natSign σ' (List.ofFn g) : ℤˣ) : ℤ) = push φ (signedTuples T ε) g) :
    Set.InjOn (barycentreMap f)
        (A.natDual c (rename ψ (baseFaces T.complex)) hK (natSign σ)).vertices ∧
      A.natDual c (rename φ (baseFaces T.complex)) hK' (natSign σ') =
        (A.natDual c (rename ψ (baseFaces T.complex)) hK (natSign σ)).map (barycentreMap f) := by
  classical
  have e : rename f (rename ψ (baseFaces T.complex)) = rename φ (baseFaces T.complex) := by
    rw [rename_rename, hfψ]
  have hval : ∀ g : Fin (d + 1) → ℕ, Injective g →
      univ.image g ∈ rename ψ (baseFaces T.complex) →
        push φ (signedTuples T ε) (f ∘ g) = push ψ (signedTuples T ε) g := fun g hg hgm => by
    obtain ⟨s, π, rfl⟩ := exists_eq_comp_vertex_comp hg hgm
    rw [← comp_assoc, hfψ, push_signedTuples_vertex_comp, push_signedTuples_vertex_comp]
  obtain ⟨h₁, h₂⟩ := A.natDual_rename_natSign hK hinj hmono (σ := σ) (σ' := σ') (c := c)
    fun t ht hcard => natSign_image_eq hσ hσ' hval ht
      (e ▸ ⟨t, ht, rfl⟩ : t.image f ∈ rename φ (baseFaces T.complex)) (hmono t ht) (by omega)
  refine ⟨h₁, .trans ?_ h₂⟩
  congr 1
  exact e.symm

variable {m : ℕ} {X : BordismB.ClosedOrientedManifold m} {τ : OrderedTriangulation X} {N : ℕ}

end OrbifoldLabels

end DefectTQFT

end
