/-
The disks over a finitary manifold are sifted.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Finality.DiskSifted
import Canon.HomologyTheories.Proofs.Monoidal.DiscPoset
import Canon.HomologyTheories.Proofs.Sifted.DiscCover
import Canon.HomologyTheories.Proofs.Sifted.EmbeddingUnion
import Canon.HomologyTheories.Proofs.Sifted.ManifoldCover
import Canon.HomologyTheories.Proofs.Sifted.Transfer

/-!
# The disks over a finitary manifold are sifted

In the coherent nerve of finitary manifolds the disks over a disjoint union of copies of `ℝ^n`
have the diagonal property, since every embedding into it factors through its identity.  The open
subsets of a manifold `M` that are such disjoint unions model the spaces of embeddings of
disjoint unions of copies of `ℝ^n` in `M` and their products, so the disks over `M` have the
diagonal property as well, and as there is an embedding of the empty manifold they are sifted.

## Main results

* `HomologyTheories.MfldCat.isDiagonalEquivalence_diskProj`
* `HomologyTheories.MfldCat.isSifted_fullSlice`
* `HomologyTheories.isSifted_memberSlice`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Set TopologicalSpace Topology FactorizationHomology
open SSet.coneSlice (point)

noncomputable section

namespace HomologyTheories.MfldCat

variable {n : ℕ}

/-- The disks over a disjoint union of copies of `ℝ^n` have the diagonal property. -/
theorem isDiagonalEquivalence_diskProj_of_isDiskUnion {D : MfldCat.{u} n} (hD : IsDiskUnion D) :
    SSet.IsDiagonalEquivalence (diskProj D) := by
  refine SSet.coneSlice.isDiagonalEquivalence_toPart_fullSlice_of_factor (embeddingArrow (𝟙 D))
    (fun z hz => (congrArg (IsDiskUnion (n := n)) hz).mpr hD) fun A L f => ?_
  refine (congrFun (rangePart_eq_factorPart (𝟙 D) range_id) A).le L ?_
  exact fun t => subset_univ _

/-- The inclusion of an open disk in the topological category of finitary manifolds. -/
abbrev discEmbedding {M : MfldCat.{u} n} (V : DiscOpens (M : Mfld.{u} n)) :
    (ofMfld n).obj (discMfld V) ⟶ M :=
  (ofMfld n).map (discHom V)

/-- The disks over every finitary manifold have the diagonal property. -/
theorem isDiagonalEquivalence_diskProj (M : MfldCat.{u} n) :
    SSet.IsDiagonalEquivalence (diskProj M) := by
  let S := DiscOpens (M : Mfld.{u} n)
  let W : S → Opens M := fun a => a.down.1
  have hord : ∀ a b, W a ≤ W b ↔ a ≤ b := fun a b => Iff.rfl
  let R : S → Set M := fun a => range (discEmbedding a).1
  have hchart := fun x : M => exists_chart_of_isFinitaryManifold M.2 x
  have hr : ∀ a : S, R a = (W a : Set M) := fun a => range_discHom a
  refine isDiagonalEquivalence_diskProj_of_embeddings (T := CategoryTheory.nerve S)
    (fun t => (ofMfld n).obj (discMfld (t.obj 0)))
    (fun t => discEmbedding (t.obj 0)) (fun e => ?_)
    (fun t => isDiagonalEquivalence_diskProj_of_isDiskUnion
      (exists_homeomorph_discMfld (t.obj 0))) ?_ ?_
  · refine (hr _).trans_subset (subset_of_subset_of_eq ?_ (hr _).symm)
    exact (hord _ _).2 (leOfHom (e.map' 0 1))
  · rintro D ⟨m, ⟨e⟩⟩
    have key := isWeakEquivalence_snd_rangeUp_diskUnions (D := D) hord hchart e {⊤}
      (fun a => a.down.2) (fun a => ⟨⊤, rfl, le_top⟩) (fun V hV _ => ⟨⟨V, hV⟩, rfl⟩)
      fun P _ => ⟨⊤, rfl, subset_univ P⟩
    have he : (fun t : (CategoryTheory.nerve S) _⦋0⦌ =>
        TopCat.singPart (embTop D M) (rangeUp D (R (t.obj 0)))) =
        fun t => TopCat.singPart (embTop D M) (rangeUp D (W (t.obj 0) : Set M)) :=
      funext fun t => congrArg (fun U => TopCat.singPart (embTop D M) (rangeUp D U)) (hr _)
    exact he ▸ key
  · rintro D D' ⟨m, ⟨e⟩⟩ ⟨m', ⟨e'⟩⟩
    obtain ⟨C, hCf, hC⟩ := exists_shrinking e
    obtain ⟨C', hCf', hC'⟩ := exists_shrinking e'
    have key : Canon.IsWeakEquivalence
        ((SSet.mappingSimplex fun t : (CategoryTheory.nerve S) _⦋0⦌ =>
          pairEmbeddings D D' (W (t.obj 0))).ι ≫ CartesianMonoidalCategory.snd _
            (TopCat.toSSet.obj (embTop D M) ⊗ TopCat.toSSet.obj (embTop D' M))) := by
      refine (isWeakEquivalence_snd_diskUnions (S := S) (W := W)
        (K := TopCat.toSSet.obj (embTop D M) ⊗ TopCat.toSSet.obj (embTop D' M))
        (A := fun V => pairEmbeddings D D' V) (hAmono := fun {V V'} h => pairEmbeddings_mono h)
        ?_ hord pairEmbeddings_top hchart {⊤}
        (fun a => a.down.2) (fun a => ⟨⊤, rfl, le_top⟩) (fun V hV _ => ⟨⟨V, hV⟩, rfl⟩)
        (fun P _ => ⟨⊤, rfl, subset_univ P⟩) :)
      intro T V h U hU hfin hP
      exact isWeakEquivalence_toUnion_pairEmbeddings (T := T) V h U hU hfin hP hCf hC hCf' hC'
    have he : (fun t : (CategoryTheory.nerve S) _⦋0⦌ => pairEmbeddings D D' (W (t.obj 0))) =
        SSet.pairFamily
          (fun t : (CategoryTheory.nerve S) _⦋0⦌ =>
            TopCat.singPart (embTop D M) (rangeUp D (R (t.obj 0))))
          fun t : (CategoryTheory.nerve S) _⦋0⦌ =>
            TopCat.singPart (embTop D' M) (rangeUp D' (R (t.obj 0))) :=
      funext fun t => congrArg (fun U : Set M =>
        (TopCat.singPart (embTop D M) (rangeUp D U)).preimage
            (CartesianMonoidalCategory.fst _ _) ⊓
          (TopCat.singPart (embTop D' M) (rangeUp D' U)).preimage
            (CartesianMonoidalCategory.snd _ _)) (hr (t.obj 0)).symm
    exact he ▸ key

/-- The disks over every finitary manifold, in the slice over it of the coherent nerve of finitary
manifolds, are sifted. -/
theorem isSifted_fullSlice (M : MfldCat.{u} n) :
    SSet.IsSifted_o
      (SSet.overVertex.fullSlice (nerveVertex M) IsNerveDiskVertex : SSet.{u + 1}) := by
  have := SSet.quasicategory_fullSubcomplex (X := SimplicialNerve (Objs.{u} n)) IsNerveDiskVertex
  refine (isDiagonalEquivalence_diskProj M).isSifted_of_rightFibration
    SSet.coneSlice.isRightFibration_toPart_fullSlice ?_
  have h0 : ∃ k : ℕ, Nonempty ((⊥ : Opens M) ≃ₜ Fin k × EuclideanSpace ℝ (Fin n)) := by
    have : IsEmpty (⊥ : Opens M) := ⟨fun x => x.2.elim⟩
    exact ⟨0, ⟨{ Equiv.equivOfIsEmpty _ _ with
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }⟩⟩
  have hG : ∀ z, point z = (embeddingArrow (discEmbedding ⟨⟨⊥, h0⟩⟩)).obj →
      IsNerveDiskVertex z :=
    fun z hz => (congrArg (IsDiskUnion (n := n)) hz).mpr h0
  exact SSet.coneSlice.nonempty_fullSlice_of_arrow _ hG

end HomologyTheories.MfldCat

namespace HomologyTheories

/-- The disks over every finitary manifold, in the slice over it of the underlying ∞-category of
`MfldOp n`, are sifted. -/
theorem isSifted_memberSlice {n : ℕ} (M : Mfld.{u} n) :
    SSet.IsSifted_o (memberSlice M : SSet.{u + 1}) :=
  isSifted_memberSlice_of_nerve M (MfldCat.isSifted_fullSlice M)

end HomologyTheories
