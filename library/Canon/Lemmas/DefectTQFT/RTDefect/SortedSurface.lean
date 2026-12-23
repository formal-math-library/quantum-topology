/-
Renumbering the vertices of a triangulation realising a complex.
-/
import Canon.DefectTQFT.Bord.Bordism
import Canon.DefectTQFT.RTDefect.SimplexSign
import Canon.EulerStructure.Canonical
import Canon.Lemmas.DefectTQFT.Orbifold.Reindex
import Canon.Lemmas.Triangulation.Amalgam

/-!
# Renumbering a triangulation

Renumbering the vertices of a triangulation changes nothing in what it means that a complex
triangulates an oriented manifold, once the names follow their vertices.  In particular the
triangulation of a defect surface may be numbered in the order of the names.

## Main results

* `DefectTQFT.RTDefect.triangulates_reindex`: renumbering keeps triangulations by a complex.
* `DefectTQFT.RTDefect.exists_sorted_triangulation`: the triangulation in the order of the names.
-/

open scoped Manifold ContDiff
open Finset AbstractSimplicialComplex

noncomputable section

universe u

namespace DefectTQFT.RTDefect

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I 1 X]

/-- Renumbering keeps the sign of a listing. -/
theorem hasSimplexSign_reindex {T : TriangulationB X} {o : Manifold.Orientation I X} {d : ℕ}
    {a : Fin (d + 1) → Fin T.numVertices} {ε : ℤˣ} (σ : Fin T.numVertices ≃ Fin T.numVertices)
    (h : HasSimplexSign T o a ε) : HasSimplexSign (DefectTQFT.reindex T σ) o (σ ∘ a) ε := by
  obtain ⟨ha, hs, F, hF, hFp⟩ := h
  refine ⟨σ.injective.comp ha, ?_, F, fun t => (hF t).trans ?_, hFp⟩
  · exact Eq.subst (motive := fun u => u ∈ (DefectTQFT.reindex T σ).faces) Finset.image_image
      ((DefectTQFT.mem_reindex_faces T σ).2 hs)
  · refine (DefectTQFT.reindex_apply T σ _ _ fun v => ?_).symm
    show (stdSimplex.map (σ ∘ a) (TriangulationB.barycentric t) : Fin T.numVertices → ℝ) (σ v) = _
    simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    exact Finset.sum_congr (Finset.filter_congr fun b _ => σ.injective.eq_iff) fun _ _ => rfl

/-- **Renumbering is harmless.**  A renumbered triangulation, its names moved along, triangulates
the oriented manifold by the same complex. -/
theorem triangulates_reindex {n c : ℕ} {L : Fin (n + 1) → Type u} {P : StratifiedComplex L c}
    {T : TriangulationB X} {v : Fin T.numVertices → ℕ} {o : Manifold.Orientation I X} {d : ℕ}
    (σ : Fin T.numVertices ≃ Fin T.numVertices) (hcl : TriangulationB.IsOfClass I 1 T)
    (hv : Function.Injective v) (hfaces : ∀ s, s ∈ T.faces ↔ s.image v ∈ P.faces)
    (hrange : ∀ t ∈ P.faces, (t : Set ℕ) ⊆ Set.range v)
    (hsign : ∀ a : Fin (d + 1) → Fin T.numVertices, StrictMono (v ∘ a) →
      Finset.univ.image a ∈ T.faces →
        HasSimplexSign T o a (P.orient (Finset.univ.image (v ∘ a)))) :
    TriangulationB.IsOfClass I 1 (DefectTQFT.reindex T σ) ∧
      Function.Injective (fun x => v (σ.symm x)) ∧
      (∀ s : Finset (Fin (DefectTQFT.reindex T σ).numVertices),
        s ∈ (DefectTQFT.reindex T σ).faces ↔ s.image (fun x => v (σ.symm x)) ∈ P.faces) ∧
      (∀ t ∈ P.faces, (t : Set ℕ) ⊆ Set.range (fun x => v (σ.symm x))) ∧
      ∀ a : Fin (d + 1) → Fin (DefectTQFT.reindex T σ).numVertices,
        StrictMono ((fun x => v (σ.symm x)) ∘ a) →
        Finset.univ.image a ∈ (DefectTQFT.reindex T σ).faces →
          HasSimplexSign (DefectTQFT.reindex T σ) o a
            (P.orient (Finset.univ.image ((fun x => v (σ.symm x)) ∘ a))) := by
  have himage : ∀ t : Finset (Fin T.numVertices),
      (t.image σ).image (fun x => v (σ.symm x)) = t.image v := fun t => by
    rw [Finset.image_image]
    exact Finset.image_congr fun x _ => congrArg v (σ.symm_apply_apply x)
  refine ⟨⟨le_rfl, fun s hs => ?_⟩, hv.comp σ.symm.injective, fun s => ?_, fun t ht x hx => ?_,
    fun a ha hs => ?_⟩
  · obtain ⟨t, ht, rfl⟩ := DefectTQFT.exists_of_mem_reindex_faces T σ hs
    exact TriangulationB.exists_classFun_of_piece (T := DefectTQFT.reindex T σ) (g := σ)
      (I₀ := I) σ.injective contMDiff_id (fun p => by rw [mfderiv_id]; exact Function.injective_id)
      (fun y y' hy => DefectTQFT.reindex_apply T σ y y' hy) hcl ht
  · constructor
    · intro hs
      obtain ⟨t, ht, rfl⟩ := DefectTQFT.exists_of_mem_reindex_faces T σ hs
      exact (congrArg (· ∈ P.faces) (himage t)).mpr ((hfaces t).1 ht)
    · intro hs
      have e : ∀ u : Finset (Fin T.numVertices), (u.image σ.symm).image σ = u := fun u => by
        rw [Finset.image_image, σ.self_comp_symm, Finset.image_id]
      refine Eq.subst (motive := fun u => u ∈ (DefectTQFT.reindex T σ).faces) (e s)
        ((DefectTQFT.mem_reindex_faces T σ).2 ((hfaces _).2 ?_))
      exact Eq.subst (motive := fun u => u ∈ P.faces) (Finset.image_image (g := v)).symm hs
  · obtain ⟨y, rfl⟩ := hrange t ht hx
    exact ⟨σ y, congrArg v (σ.symm_apply_apply y)⟩
  · have hs' : Finset.univ.image (fun i => σ.symm (a i)) ∈ T.faces := by
      refine (DefectTQFT.mem_reindex_faces T σ).1 ?_
      refine Eq.subst (motive := fun u => u ∈ (DefectTQFT.reindex T σ).faces) ?_ hs
      refine Eq.trans ?_ Finset.image_image.symm
      exact Finset.image_congr fun i _ => (σ.apply_symm_apply (a i)).symm
    have := hasSimplexSign_reindex σ (hsign (fun i => σ.symm (a i)) ha hs')
    exact Eq.subst (motive := fun f => HasSimplexSign (DefectTQFT.reindex T σ) o f _)
      (funext fun i => σ.apply_symm_apply (a i)) this

/-- The triangulation may be numbered in the order of the names, without changing the point of
any name. -/
theorem exists_sorted_triangulation {n c : ℕ} {L : Fin (n + 1) → Type u} {P : StratifiedComplex L c}
    {T : TriangulationB X} {v : Fin T.numVertices → ℕ} {o : Manifold.Orientation I X} {d : ℕ}
    (hcl : TriangulationB.IsOfClass I 1 T) (hv : Function.Injective v)
    (hfaces : ∀ s, s ∈ T.faces ↔ s.image v ∈ P.faces)
    (hrange : ∀ t ∈ P.faces, (t : Set ℕ) ⊆ Set.range v)
    (hsign : ∀ a : Fin (d + 1) → Fin T.numVertices, StrictMono (v ∘ a) →
      Finset.univ.image a ∈ T.faces →
        HasSimplexSign T o a (P.orient (Finset.univ.image (v ∘ a)))) :
    ∃ (T' : TriangulationB X) (v' : Fin T'.numVertices → ℕ), StrictMono v' ∧
      (TriangulationB.IsOfClass I 1 T' ∧ Function.Injective v' ∧
        (∀ s, s ∈ T'.faces ↔ s.image v' ∈ P.faces) ∧
        (∀ t ∈ P.faces, (t : Set ℕ) ⊆ Set.range v') ∧
        ∀ a : Fin (d + 1) → Fin T'.numVertices, StrictMono (v' ∘ a) →
          Finset.univ.image a ∈ T'.faces →
            HasSimplexSign T' o a (P.orient (Finset.univ.image (v' ∘ a)))) ∧
      ∀ y : T.complex.stdRealization, ∃ y' : T'.complex.stdRealization,
        (∀ a, ∃ i, v' a = v i ∧
          (y' : Fin T'.numVertices → ℝ) a = (y : Fin T.numVertices → ℝ) i) ∧
        T'.toHomeomorph y' = T.toHomeomorph y := by
  obtain ⟨σ, hσ⟩ := DefectTQFT.exists_perm_strictMono v hv
  refine ⟨DefectTQFT.reindex T σ, fun x => v (σ.symm x), fun a b hab => ?_,
    triangulates_reindex σ hcl hv hfaces hrange hsign, fun y =>
      ⟨⟨_, DefectTQFT.comp_symm_mem _ σ y⟩,
        fun a => ⟨σ.symm a, rfl, rfl⟩, DefectTQFT.reindex_apply _ σ _ _ fun v => ?_⟩⟩
  · rcases lt_trichotomy (v (σ.symm a)) (v (σ.symm b)) with h | h | h
    · exact h
    · exact absurd (σ.symm.injective (hv h)) hab.ne
    · have : b < a :=
        lt_of_eq_of_lt (σ.apply_symm_apply b).symm
          (lt_of_lt_of_eq (hσ _ _ h) (σ.apply_symm_apply a))
      exact absurd this hab.not_gt
  · exact congrArg (y : Fin T.numVertices → ℝ) (σ.symm_apply_apply v)

end DefectTQFT.RTDefect

end
