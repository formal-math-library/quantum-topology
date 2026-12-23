/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.StateSum.Existence.GlueValue
import Canon.Lemmas.HQFT.StateSum.Renumber
import Canon.Lemmas.Triangulation.Amalgam

/-!
# Fillings adapted at their ends

An end of a filling is full when the simplices on its vertices are those of the mark, and low
when it lies below its neighbours.  A filling with both ends full and low can be renumbered,
keeping its value, so that each end has a prescribed order, compatible with the edges of the mark.
An amalgam keeps the outer ends full.

## Main results

* `HQFT.StateSum.Filling.exists_renumber_ends`: the renumbering.
* `TriangulationB.IsAmalgam.exists_image_eq₀`, `TriangulationB.IsAmalgam.exists_image_eq₁`:
  the outer ends of an amalgam.
-/

open CategoryTheory MonoidalCategory TensorCat
open scoped Manifold
open Set

universe u w w' v₁ u₁ v'

noncomputable section

namespace TriangulationB.IsAmalgam

variable {X₀ X₁ Y : Type*} [TopologicalSpace X₀] [TopologicalSpace X₁] [TopologicalSpace Y]
  {T₀ : TriangulationB X₀} {T₁ : TriangulationB X₁} {T : TriangulationB Y}
  {j₀ : X₀ → Y} {j₁ : X₁ → Y} {N n : ℕ} {i : Fin N → Fin T₀.numVertices}
  {l : Fin N → Fin T₁.numVertices} {g₀ : Fin T₀.numVertices → Fin T.numVertices}
  {g₁ : Fin T₁.numVertices → Fin T.numVertices} {F : Finset (Fin n) → Prop}

/-- A full set of vertices of the first part that misses the middle stays full. -/
theorem exists_image_eq₀ (hA : IsAmalgam T j₀ j₁ i l g₀ g₁)
    {ι : Fin n → Fin T₀.numVertices} (hι : ∀ a u, ι a ≠ i u)
    (hfull : ∀ s ∈ T₀.faces, (∀ v ∈ s, v ∈ range ι) → ∃ t, F t ∧ t.image ι = s)
    {s : Finset (Fin T.numVertices)} (hs : s ∈ T.faces) (h : ∀ v ∈ s, v ∈ range (g₀ ∘ ι)) :
    ∃ t, F t ∧ t.image (g₀ ∘ ι) = s := by
  classical
  rcases hA.exists_mem s hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
  · obtain ⟨t', ht', rfl⟩ := hfull t ht fun v hv => by
      obtain ⟨a, ha⟩ := h _ (Finset.mem_image_of_mem g₀ hv)
      exact ⟨a, hA.strictMono₀.injective ha⟩
    exact ⟨t', ht', Finset.image_image.symm⟩
  · obtain ⟨v, hv⟩ := T₁.nonempty_of_mem _ ht
    obtain ⟨a, ha⟩ := h _ (Finset.mem_image_of_mem g₁ hv)
    obtain ⟨u, hu, -⟩ := hA.inter (ι a) v ha
    exact absurd hu.symm (hι a u)

/-- A full set of vertices of the second part that misses the middle stays full. -/
theorem exists_image_eq₁ (hA : IsAmalgam T j₀ j₁ i l g₀ g₁)
    {ι : Fin n → Fin T₁.numVertices} (hι : ∀ a u, ι a ≠ l u)
    (hfull : ∀ s ∈ T₁.faces, (∀ v ∈ s, v ∈ range ι) → ∃ t, F t ∧ t.image ι = s)
    {s : Finset (Fin T.numVertices)} (hs : s ∈ T.faces) (h : ∀ v ∈ s, v ∈ range (g₁ ∘ ι)) :
    ∃ t, F t ∧ t.image (g₁ ∘ ι) = s := by
  classical
  rcases hA.exists_mem s hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
  · obtain ⟨v, hv⟩ := T₀.nonempty_of_mem _ ht
    obtain ⟨a, ha⟩ := h _ (Finset.mem_image_of_mem g₀ hv)
    obtain ⟨u, -, hu⟩ := hA.inter v (ι a) ha.symm
    exact absurd hu.symm (hι a u)
  · obtain ⟨t', ht', rfl⟩ := hfull t ht fun v hv => by
      obtain ⟨a, ha⟩ := h _ (Finset.mem_image_of_mem g₁ hv)
      exact ⟨a, hA.strictMono₁.injective ha⟩
    exact ⟨t', ht', Finset.image_image.symm⟩

end TriangulationB.IsAmalgam

namespace HQFT.StateSum.Filling

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {X : Type v'} [TopologicalSpace X] {x : X}
  (φ : FundamentalGroup.Concat X x ≃* G) (R : Reps k γ)
  {W : XCobordism.{u} X x 2} {a : Mark x W.xBase₀} {b : Mark x W.xBase₁}

open Classical in
/-- **Renumbering both ends.**  If both ends are full and low, some renumbering keeps the value
and orders each end as the given key does. -/
theorem exists_renumber_ends (F : Filling W a b)
    (hfull₀ : ∀ s ∈ F.T.faces, (∀ v ∈ s, v ∈ range F.ι₀) → ∃ t ∈ a.T.faces, t.image F.ι₀ = s)
    (hfull₁ : ∀ s ∈ F.T.faces, (∀ v ∈ s, v ∈ range F.ι₁) → ∃ t ∈ b.T.faces, t.image F.ι₁ = s)
    (hlow₀ : ∀ u v, v ∉ range F.ι₀ → {F.ι₀ u, v} ∈ F.T.faces → F.ι₀ u < v)
    (hlow₁ : ∀ u v, v ∉ range F.ι₁ → {F.ι₁ u, v} ∈ F.T.faces → F.ι₁ u < v)
    (κ₀ : Fin a.T.numVertices → ℕ) (hκ₀ : Function.Injective κ₀)
    (hlt₀ : ∀ u v, u < v → {u, v} ∈ a.T.faces → κ₀ u < κ₀ v)
    (κ₁ : Fin b.T.numVertices → ℕ) (hκ₁ : Function.Injective κ₁)
    (hlt₁ : ∀ u v, u < v → {u, v} ∈ b.T.faces → κ₁ u < κ₁ v) :
    ∃ (A : Filling W a b) (e : Fin F.T.numVertices ≃ Fin A.T.numVertices),
      A.value φ R = F.value φ R ∧
      (∀ (y : F.T.complex.stdRealization) (y' : A.T.complex.stdRealization),
        (∀ v, (y' : Fin A.T.numVertices → ℝ) (e v) = (y : Fin F.T.numVertices → ℝ) v) →
          A.T.toHomeomorph y' = F.T.toHomeomorph y) ∧
      (∀ s, s.image e ∈ A.T.faces ↔ s ∈ F.T.faces) ∧
      (∀ v, A.ι₀ v = e (F.ι₀ v)) ∧ (∀ v, A.ι₁ v = e (F.ι₁ v)) ∧
      (∀ u v, A.ι₀ u < A.ι₀ v ↔ κ₀ u < κ₀ v) ∧ (∀ u v, A.ι₁ u < A.ι₁ v ↔ κ₁ u < κ₁ v) ∧
      (∀ s ∈ A.T.faces, (∀ v ∈ s, v ∈ range A.ι₀) → ∃ t ∈ a.T.faces, t.image A.ι₀ = s) ∧
      ∀ s ∈ A.T.faces, (∀ v ∈ s, v ∈ range A.ι₁) → ∃ t ∈ b.T.faces, t.image A.ι₁ = s := by
  have key : ∀ {N : ℕ} {m : Finset (Fin N) → Prop} {ι : Fin N → Fin F.T.numVertices}
      (κ : Fin N → ℕ), Function.Injective ι →
      (∀ s ∈ F.T.faces, (∀ v ∈ s, v ∈ range ι) → ∃ t, m t ∧ t.image ι = s) →
      (∀ u v, u < v → m {u, v} → κ u < κ v) → (∀ u v, u < v → m {u, v} → ι u < ι v) →
      ∀ u v, ι u < ι v → {ι u, ι v} ∈ F.T.faces → κ u < κ v := by
    intro N m ι κ hι hf hκ hlt u v huv h
    obtain ⟨t, ht, hts⟩ := hf _ h fun y hy => by
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact ⟨u, rfl⟩
      · exact ⟨v, (Finset.mem_singleton.1 hy).symm⟩
    have ht' : t = {u, v} := Finset.image_injective hι (hts.trans (by simp))
    subst ht'
    rcases lt_trichotomy u v with hlt' | heq | hgt
    · exact hκ u v hlt' ht
    · exact absurd (heq ▸ huv) (lt_irrefl _)
    · exact absurd (hlt v u hgt (Finset.pair_comm u v ▸ ht)) huv.le.not_gt
  obtain ⟨σ, hσ, hord₀, -, -⟩ := F.exists_perm_first F.ι₀ F.injective₀ κ₀ hκ₀
    (key κ₀ F.injective₀ hfull₀ hlt₀ F.lt₀) hlow₀
  let F₁ := F.renumber σ hσ
  let e₁ : Fin F.T.numVertices ≃ Fin F₁.T.numVertices := F.T.reindexVertex σ
  have he₁ : ∀ s, s.image e₁ ∈ F₁.T.faces ↔ s ∈ F.T.faces :=
    TriangulationB.image_mem_reindex_faces_iff
  have hmono : ∀ u v, e₁ u < e₁ v → {e₁ u, e₁ v} ∈ F₁.T.faces → u < v := fun u v huv h => by
    have h' : ({u, v} : Finset _) ∈ F.T.faces := (he₁ _).1 (by simpa using h)
    rcases lt_trichotomy u v with hlt' | heq | hgt
    · exact hlt'
    · exact absurd (heq ▸ huv) (lt_irrefl _)
    · exact absurd (hσ v u hgt (Finset.pair_comm u v ▸ h')) huv.le.not_gt
  obtain ⟨σ', hσ', hord₁, -, hout⟩ := F₁.exists_perm_first F₁.ι₁ F₁.injective₁ κ₁ hκ₁
    (fun u v huv h => key κ₁ F.injective₁ hfull₁ hlt₁ F.lt₁ u v (hmono _ _ huv h)
      ((he₁ _).1 (by rw [Finset.image_insert, Finset.image_singleton]; exact h)))
    (fun u v hv h => by
      obtain ⟨v, rfl⟩ := e₁.surjective v
      have h' : ({F.ι₁ u, v} : Finset _) ∈ F.T.faces :=
        (he₁ _).1 (by rw [Finset.image_insert, Finset.image_singleton]; exact h)
      exact hσ _ _ (hlow₁ u v (fun ⟨w, hw⟩ => hv ⟨w, congrArg e₁ hw⟩) h') h')
  have hA : ∀ s, s.image (e₁.trans (F₁.T.reindexVertex σ')) ∈ (F₁.renumber σ' hσ').T.faces ↔
      s ∈ F.T.faces := fun s => by
    rw [← he₁, ← TriangulationB.image_mem_reindex_faces_iff (σ := σ'), Finset.image_image]
    rfl
  have hfull : ∀ {N : ℕ} {m : Finset (Fin N) → Prop} {ι : Fin N → Fin F.T.numVertices},
      (∀ s ∈ F.T.faces, (∀ v ∈ s, v ∈ range ι) → ∃ t, m t ∧ t.image ι = s) →
      ∀ s ∈ (F₁.renumber σ' hσ').T.faces,
        (∀ v ∈ s, v ∈ range fun w => (e₁.trans (F₁.T.reindexVertex σ')) (ι w)) →
        ∃ t, m t ∧ t.image (fun w => (e₁.trans (F₁.T.reindexVertex σ')) (ι w)) = s := by
    intro N m ι hf s hs hsub
    obtain ⟨s', rfl⟩ : ∃ s', s'.image (e₁.trans (F₁.T.reindexVertex σ')) = s :=
      ⟨s.image (e₁.trans (F₁.T.reindexVertex σ')).symm, Finset.ext fun v => by
        refine ⟨fun h => ?_, fun h => Finset.mem_image.2
          ⟨_, Finset.mem_image_of_mem _ h, Equiv.apply_symm_apply _ v⟩⟩
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 h
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hw
        exact ((Equiv.apply_symm_apply _ z).symm ▸ hz)⟩
    obtain ⟨t, ht, rfl⟩ := hf s' ((hA s').1 hs) fun v hv => by
      obtain ⟨w, hw⟩ := hsub _ (Finset.mem_image_of_mem _ hv)
      exact ⟨w, (e₁.trans (F₁.T.reindexVertex σ')).injective hw⟩
    exact ⟨t, ht, Finset.image_image.symm⟩
  refine ⟨F₁.renumber σ' hσ', e₁.trans (F₁.T.reindexVertex σ'), ?_, fun y y' h => ?_, hA,
    fun v => rfl, fun v => rfl, fun u v => ?_, hord₁, hfull hfull₀, hfull hfull₁⟩
  · rw [value_renumber, value_renumber]
  · let y₁ : F₁.T.complex.stdRealization :=
      TriangulationB.reindexHomeomorph F₁.T.faces σ' y'
    exact (TriangulationB.reindex_apply (T := F₁.T) y₁ y' fun v => rfl).trans
      (TriangulationB.reindex_apply (T := F.T) y y₁ fun v => h v)
  · refine (hout (e₁ (F.ι₀ u)) (e₁ (F.ι₀ v)) ?_ ?_).trans (hord₀ u v)
    · rintro ⟨w, hw⟩
      exact F.ι₀_ne_ι₁ u w (e₁.injective hw).symm
    · rintro ⟨w, hw⟩
      exact F.ι₀_ne_ι₁ v w (e₁.injective hw).symm

end HQFT.StateSum.Filling

end
