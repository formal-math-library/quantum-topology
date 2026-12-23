/-
The decorated duals of triangulations are objects and bordisms.
-/
import Canon.DefectTQFT.Orbifold.Proofs.Invariance.NumberedDual
import Canon.DefectTQFT.Orbifold.Theory
import Canon.Lemmas.DefectTQFT.Orbifold.DualBordism
import Canon.Lemmas.Triangulation.HomologyVanishing

/-!
# The decoration of triangulations by an orbifold datum

The decorated dual of a triangulation is that of an oriented complex on `ℕ` with spheres as
links, and that of a triangulated bordism of an oriented filling of its ends with the boundary
values of their signs, reversed at the source. So an orbifold datum decorates all triangulations.

Everything here serves the proof that the orbifold of a defect theory is a closed theory.

## Main results

* `DefectTQFT.OrbifoldDatum.exists_defectObj_dual`: the objects.
* `DefectTQFT.OrbifoldDatum.exists_defectBordism_dual`: the bordisms.
* `DefectTQFT.OrbifoldDatum.nonempty_decoration`: the decoration.
-/

open Finset Pachner CategoryTheory
open Canon.Stellar (baseFaces push)
open scoped Manifold

noncomputable section

namespace DefectTQFT

universe u w

/-- The placed complex of a triangulation is finite. -/
theorem isFiniteComplex_rename_baseFaces {M : Type*} [TopologicalSpace M] (T : TriangulationB M)
    (φ : Fin T.numVertices ↪ ℕ) : IsFiniteComplex (rename φ (baseFaces T.complex)) :=
  IsFiniteComplex.rename ⟨Canon.Stellar.empty_mem_baseFaces _,
    fun hs hts => (PreAbstractSimplicialComplex.isComplex_baseFaces _).mono hs hts,
    ⟨univ, fun _ _ => subset_univ _⟩⟩ _

namespace OrbifoldDatum

variable {m : ℕ} {D : DefectData.{u} (m + 1)} {k : Type w} [Field k]
  {Z : DefectObj D ⥤ ModuleCat.{w} k} [Z.Braided] (A : OrbifoldDatum Z)

/-- The decorated dual of an ordered triangulation is an object. -/
theorem exists_defectObj_dual {X : BordismB.ClosedOrientedManifold m}
    (τ : OrderedTriangulation X) :
    ∃ M : DefectObj D, M.complex = A.toOrbifoldLabels.dualObjectComplex τ := by
  classical
  set T := τ.toTriangulation
  have hfin := isFiniteComplex_rename_baseFaces T Fin.valEmbedding
  obtain ⟨σ, hσ⟩ := exists_natSign_push Fin.valEmbedding τ.sign
  have hlink : ∀ s ∈ rename Fin.valEmbedding (baseFaces T.complex), s.Nonempty → s.card ≤ m + 1 →
      IsSphere (m + 1 - s.card)
        (Pachner.link (rename Fin.valEmbedding (baseFaces T.complex)) s) := by
    intro s hs hne hcard'
    cases m with
    | zero =>
      obtain ⟨u, hu, rfl⟩ := hs
      have hum : u ∈ T.faces := hu.resolve_left fun h => by simp [h] at hne
      have hle : ∀ v ∈ T.faces, v.card ≤ 1 := fun v hv => T.card_le_of_chartedSpace (n := 0) hv
      have hcard : (u.image Fin.valEmbedding).card = 1 := by
        refine le_antisymm ((card_image_le).trans (hle u hum)) hne.card_pos
      have e : Pachner.link (rename Fin.valEmbedding (baseFaces T.complex))
          (u.image Fin.valEmbedding) = boundary (range 1) := by
        ext t
        constructor
        · rintro ⟨hd, v, hv, hvt⟩
          have hc : (u.image Fin.valEmbedding ∪ t).card ≤ 1 := by
            rw [← show v.image Fin.valEmbedding = _ from hvt]
            rcases hv with rfl | hv
            · simp
            · exact card_image_le.trans (hle v hv)
          rw [card_union_of_disjoint hd] at hc
          rw [card_eq_zero.1 (by omega : t.card = 0)]
          exact (nonempty_range_iff.2 one_ne_zero).empty_ssubset
        · intro ht
          obtain rfl : t = ∅ := by
            refine card_eq_zero.1 ?_
            have := card_lt_card (show t ⊂ range 1 from ht)
            rw [card_range] at this
            omega
          exact ⟨disjoint_empty_right _, by rw [union_empty]; exact ⟨u, hu, rfl⟩⟩
      rw [hcard, e]
      exact isSphere_boundary (by simp)
    | succ j =>
      have h := isFilling_of_boundaryless (I := 𝓡 (j + 1)) τ.isOfClass (V := ℕ) Fin.valEmbedding
      rw [finrank_euclideanSpace_fin] at h
      exact h.isSphere_link s hs fun he => hne.ne_empty (Set.mem_singleton_iff.1 he)
  have hcyc : ∀ s ∈ rename Fin.valEmbedding (baseFaces T.complex), s.Nonempty →
      IsCycleAround m (rename Fin.valEmbedding (baseFaces T.complex)) s σ
        ⇑(push Fin.valEmbedding (signedTuples T τ.sign)) := by
    intro s hs hne
    cases m with
    | zero =>
      refine ⟨fun g hg => ?_, Finsupp.hasFiniteSupport _, push_signedTuples_comp,
        fun h hsub => ?_, hσ⟩
      · obtain ⟨r, π, rfl⟩ := exists_of_push_signedTuples_ne_zero hg
        refine ⟨Fin.valEmbedding.injective.comp (r.vertex.injective.comp π.injective),
          r.1, Or.inr r.2.1, ?_⟩
        rw [← image_image, ← image_image, image_univ_equiv, TriangulationB.Simplex.vertex,
          image_orderEmbOfFin_univ]
      · obtain ⟨x, hx⟩ := hne
        obtain ⟨i, -⟩ := mem_image.1 (hsub hx)
        exact i.elim0
    | succ j =>
      exact IsCycleAround.of_isOrientation
        (isOrientation_of_boundaryless τ.isFundamentalCycle Fin.valEmbedding) hσ
        (fun {t u} ht hu => Set.mem_singleton_iff.2 (subset_empty.1
          (hu.trans (Set.mem_singleton_iff.1 ht).subset)))
        fun he => hne.ne_empty (Set.mem_singleton_iff.1 he)
  obtain ⟨M, hM⟩ := A.exists_defectObj_natDual rfl hfin hlink hcyc
  exact ⟨M, hM.trans (A.toOrbifoldLabels.dualComplex_extendSign_eq_natDual
    (c := 1) rfl τ.sign hfin hσ).symm⟩

/-- The decorated dual of a triangulated bordism is a bordism between those of its ends. -/
theorem exists_defectBordism_dual {X Y : BordismB.ClosedOrientedManifold m} {W : BordismB X Y}
    {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y}
    (t : BordismTriangulation W τ₁ τ₂) {M N : DefectObj D}
    (hM : M.complex = A.toOrbifoldLabels.dualObjectComplex τ₁)
    (hN : N.complex = A.toOrbifoldLabels.dualObjectComplex τ₂) :
    ∃ B : DefectBordism M N, B.complex = A.toOrbifoldLabels.dualBordismComplex t ∧
      B.inMap = OrbifoldLabels.endBarycentre t.inVertex ∧
      B.outMap = OrbifoldLabels.endBarycentre t.outVertex := by
  obtain ⟨σ, hσ⟩ := exists_natSign_push Fin.valEmbedding t.sign
  obtain ⟨B, hBi, hBo, hBc⟩ := A.exists_bordism_of_filling hM hN t Fin.valEmbedding
    (Fin.val_strictMono.comp t.strictMono_inVertex)
    (Fin.val_strictMono.comp t.strictMono_outVertex) (t.isFilling _) (t.isOrientation _)
    (fun _ => rfl) hσ
  exact ⟨B, hBc.trans (A.toOrbifoldLabels.dualComplex_extendSign_eq_natDual
    (c := 0) rfl t.sign (t.isFilling _).isFiniteComplex hσ).symm,
    hBi.trans (endBarycentre_eq _).symm, hBo.trans (endBarycentre_eq _).symm⟩

/-- An orbifold datum decorates all triangulations. -/
theorem nonempty_decoration : Nonempty A.toOrbifoldLabels.Decoration := by
  choose obj hobj using fun (X : BordismB.ClosedOrientedManifold m) (τ : OrderedTriangulation X) =>
    A.exists_defectObj_dual τ
  exact ⟨{
    obj := fun {X} τ => obj X τ
    obj_complex := fun {X} τ => hobj X τ
    bordism := fun {X Y W τ₁ τ₂} t =>
      (A.exists_defectBordism_dual t (hobj X τ₁) (hobj Y τ₂)).choose
    bordism_complex := fun {X Y W τ₁ τ₂} t =>
      (A.exists_defectBordism_dual t (hobj X τ₁) (hobj Y τ₂)).choose_spec.1
    bordism_inMap := fun {X Y W τ₁ τ₂} t =>
      (A.exists_defectBordism_dual t (hobj X τ₁) (hobj Y τ₂)).choose_spec.2.1
    bordism_outMap := fun {X Y W τ₁ τ₂} t =>
      (A.exists_defectBordism_dual t (hobj X τ₁) (hobj Y τ₂)).choose_spec.2.2 }⟩

end OrbifoldDatum

end DefectTQFT

end
