/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Labels.FillingsFull
import Canon.Lemmas.HQFT.StateSum.Renumber

/-!
# Fillings with a prescribed order of the outgoing vertices

An X-cobordism with a filling has one in which the vertices of the outgoing mark come in any
order that agrees with the mark on its edges, and in which vertices of that mark make a simplex
only if they make one of the mark.

## Main results

* `HQFT.StateSum.Filling.exists_filling_order₁`.
-/

open scoped Manifold ContDiff
open Finset Function AbstractSimplicialComplex
open DefectTQFT.SurgeryHQFT (cobordismBordism)

noncomputable section

namespace HQFT.StateSum

/-- An injective key orders a finite set by a permutation. -/
theorem exists_perm_key {n : ℕ} {α : Type*} [LinearOrder α] (key : Fin n → α)
    (hkey : Injective key) : ∃ σ : Equiv.Perm (Fin n), ∀ u v, σ u < σ v ↔ key u < key v := by
  classical
  let iso : Fin n ≃o Finset.univ.image key :=
    (Finset.univ.image key).orderIsoOfFin
      ((Finset.card_image_of_injective _ hkey).trans (Finset.card_fin _))
  let k : Fin n → Fin n := fun v =>
    iso.symm ⟨key v, Finset.mem_image_of_mem key (Finset.mem_univ v)⟩
  exact ⟨Equiv.ofBijective k (Finite.injective_iff_bijective.1 fun u v h =>
    hkey (congrArg Subtype.val (iso.symm.injective h))), fun u v => iso.symm.lt_iff_lt⟩

namespace Filling

variable {X : Type*} [TopologicalSpace X] {x : X} {W : XCobordism.{0} X x 2}
  {m₀ : Mark x W.xBase₀} {m₁ : Mark x W.xBase₁}

/-- A filling renumbered by any permutation that keeps the order on the edges of the bases. -/
theorem exists_reorder (F : Filling W m₀ m₁) (σ : Equiv.Perm (Fin F.T.numVertices))
    (hσ₀ : ∀ u v, u < v → {u, v} ∈ m₀.T.faces → σ (F.ι₀ u) < σ (F.ι₀ v))
    (hσ₁ : ∀ u v, u < v → {u, v} ∈ m₁.T.faces → σ (F.ι₁ u) < σ (F.ι₁ v)) :
    ∃ F' : Filling W m₀ m₁, (∀ u v, F'.ι₁ u < F'.ι₁ v ↔ σ (F.ι₁ u) < σ (F.ι₁ v)) ∧
      ∀ s : Finset (Fin m₁.T.numVertices),
        s.image F'.ι₁ ∈ F'.T.faces → s.image F.ι₁ ∈ F.T.faces := by
  have hT := F.isOfClass.reindex σ
  obtain ⟨ε, hε⟩ := hT.exists_signedChain_isFundamentalCycle W.orientation.toOrientation
    finrank_euclideanSpace_fin
  let F' : Filling W m₀ m₁ :=
    { T := F.T.reindex σ
      isOfClass := hT
      sign := ε
      isFundamentalCycle := hε
      ι₀ := F.T.reindexVertex σ ∘ F.ι₀
      ι₁ := F.T.reindexVertex σ ∘ F.ι₁
      injective₀ := (F.T.reindexVertex σ).injective.comp F.injective₀
      injective₁ := (F.T.reindexVertex σ).injective.comp F.injective₁
      lt₀ := hσ₀
      lt₁ := hσ₁
      mem₀ := fun s hs => by
        rw [← Finset.image_image]
        exact (TriangulationB.image_mem_reindex_faces_iff _).2 (F.mem₀ s hs)
      mem₁ := fun s hs => by
        rw [← Finset.image_image]
        exact (TriangulationB.image_mem_reindex_faces_iff _).2 (F.mem₁ s hs)
      apply₀ := fun y y' h =>
        F.apply₀ y (TriangulationB.reindexHomeomorph F.T.faces σ y') fun v => h v
      apply₁ := fun y y' h =>
        F.apply₁ y (TriangulationB.reindexHomeomorph F.T.faces σ y') fun v => h v
      path := fun v => (F.path ((F.T.reindexVertex σ).symm v)).cast (congrArg W.charMap (by
        conv_lhs => rw [← (F.T.reindexVertex σ).apply_symm_apply v]
        exact vertex_eq_apply (f := ContinuousMap.id W.W) TriangulationB.reindex_apply
          (F.T.reindexVertex σ).injective _)) rfl
      path₀ := fun v => by
        obtain ⟨h, hp⟩ := F.path₀ v
        exact ⟨h.trans (congrArg W.charMap (vertex_eq_apply (f := ContinuousMap.id W.W)
          TriangulationB.reindex_apply (F.T.reindexVertex σ).injective _).symm),
          homotopic_cast_cast F.path ((F.T.reindexVertex σ).symm_apply_apply (F.ι₀ v)) hp⟩
      path₁ := fun v => by
        obtain ⟨h, hp⟩ := F.path₁ v
        exact ⟨h.trans (congrArg W.charMap (vertex_eq_apply (f := ContinuousMap.id W.W)
          TriangulationB.reindex_apply (F.T.reindexVertex σ).injective _).symm),
          homotopic_cast_cast F.path ((F.T.reindexVertex σ).symm_apply_apply (F.ι₁ v)) hp⟩ }
  refine ⟨F', fun u v => Iff.rfl, fun s hs => ?_⟩
  have h : (s.image F.ι₁).image (F.T.reindexVertex σ) ∈ (F.T.reindex σ).faces :=
    Finset.image_image (f := F.ι₁) (g := F.T.reindexVertex σ) ▸ hs
  exact (TriangulationB.image_mem_reindex_faces_iff _).1 h

/-- **A filling with the outgoing vertices in a given order**, whose only simplices on them are
those of the outgoing mark. -/
theorem exists_filling_order₁ (F : Filling W m₀ m₁) (κ : Fin m₁.T.numVertices → ℕ)
    (hκ : Injective κ) (hlt : ∀ u v, u < v → {u, v} ∈ m₁.T.faces → κ u < κ v) :
    ∃ F' : Filling W m₀ m₁, (∀ u v, F'.ι₁ u < F'.ι₁ v ↔ κ u < κ v) ∧
      ∀ s : Finset (Fin m₁.T.numVertices), s.image F'.ι₁ ∈ F'.T.faces → s ∈ m₁.T.faces := by
  classical
  obtain ⟨H, hfull, -⟩ := F.exists_isFull (MulEquiv.refl (FundamentalGroup.Concat X x))
    (v := fun _ _ _ => ()) (by refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> rfl)
  let key : Fin H.T.numVertices → ℕ ×ₗ ℕ := fun v =>
    if h : ∃ a, H.ι₁ a = v then toLex (0, κ h.choose) else toLex (1, (v : ℕ))
  have hk₁ : ∀ a, key (H.ι₁ a) = toLex (0, κ a) := fun a => by
    have h : ∃ b, H.ι₁ b = H.ι₁ a := ⟨a, rfl⟩
    simp only [key, dif_pos h, H.injective₁ h.choose_spec]
  have hkv : ∀ v, v ∉ Set.range H.ι₁ → key v = toLex (1, (v : ℕ)) := fun v hv => dif_neg hv
  have hkey : Injective key := fun u v h => by
    by_cases hu : u ∈ Set.range H.ι₁ <;> by_cases hv : v ∈ Set.range H.ι₁
    · obtain ⟨a, rfl⟩ := hu
      obtain ⟨b, rfl⟩ := hv
      rw [hk₁, hk₁] at h
      exact congrArg H.ι₁ (hκ (congrArg Prod.snd (toLex.injective h)))
    · obtain ⟨a, rfl⟩ := hu
      rw [hk₁, hkv v hv] at h
      exact absurd (congrArg Prod.fst (toLex.injective h)) Nat.zero_ne_one
    · obtain ⟨b, rfl⟩ := hv
      rw [hk₁, hkv u hu] at h
      exact absurd (congrArg Prod.fst (toLex.injective h)) Nat.one_ne_zero
    · rw [hkv u hu, hkv v hv] at h
      exact Fin.ext (congrArg Prod.snd (toLex.injective h))
  obtain ⟨σ, hσ⟩ := exists_perm_key key hkey
  have h₀ : ∀ u, H.ι₀ u ∉ Set.range H.ι₁ := fun u ⟨a, ha⟩ => H.ι₀_ne_ι₁ u a ha.symm
  obtain ⟨F', hord, hmem⟩ := H.exists_reorder σ (fun u v huv h => (hσ _ _).2 (by
      rw [hkv _ (h₀ u), hkv _ (h₀ v), Prod.Lex.toLex_lt_toLex]
      exact Or.inr ⟨rfl, H.lt₀ u v huv h⟩))
    (fun u v huv h => (hσ _ _).2 (by
      rw [hk₁, hk₁, Prod.Lex.toLex_lt_toLex]
      exact Or.inr ⟨rfl, hlt u v huv h⟩))
  refine ⟨F', fun u v => (hord u v).trans ((hσ _ _).trans ?_), fun s hs => ?_⟩
  · rw [hk₁, hk₁, Prod.Lex.toLex_lt_toLex]
    simp
  · let s' : Finset (Fin (m₀.T.numVertices + m₁.T.numVertices)) :=
      s.image (Fin.natAdd m₀.T.numVertices)
    have hs' : s'.image H.baseVertex = s.image H.ι₁ :=
      (Finset.image_image (s := s)).trans (Finset.image_congr fun a _ => H.baseVertex_natAdd a)
    have h := hfull s' (hs'.symm ▸ hmem s hs)
    rcases (m₀.T.mem_sum_faces m₁.T).1 h with ⟨r, hr, e⟩ | ⟨r, hr, e⟩
    · obtain ⟨a, ha⟩ := m₀.T.nonempty_of_mem r hr
      obtain ⟨b, -, hb⟩ := Finset.mem_image.1 (e ▸ Finset.mem_image_of_mem _ ha)
      exact absurd (congrArg Fin.val hb) (by simp; omega)
    · exact Finset.image_injective (Fin.natAdd_injective _ _) e ▸ hr

end Filling

end HQFT.StateSum

end
