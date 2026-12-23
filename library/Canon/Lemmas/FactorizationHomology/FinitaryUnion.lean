/-
The finitary surfaces are closed under disjoint unions.
-/
import Canon.FactorizationHomology.SurfaceFinitary
import Canon.Lemmas.FactorizationHomology.DiskPieces
import Canon.Lemmas.FactorizationHomology.SurfaceSum
import Canon.Lemmas.FactorizationHomology.SurfaceUnion
import Canon.Lemmas.InfinityCat.OperadicNerveMonoidal

/-!
# Disjoint unions of finitary surfaces

The good covers of two surfaces by disks make a good cover of their disjoint union.  So the
finitary surfaces form a symmetric monoidal infinity-category under disjoint union.

## Main results

* `FactorizationHomology.Surface.IsFinitary.union`: disjoint unions of finitary surfaces.
* `FactorizationHomology.Mfld2Op.isSymmetricMonoidal_finitary`: the symmetric monoidal structure.
-/

universe u

open CategoryTheory InfinityCat Set TopologicalSpace
open scoped Manifold ContDiff

namespace FactorizationHomology

variable {s : Bool}

namespace Surface

/-- Intersections of images of disks that meet in disks meet in a disk. -/
private theorem exists_diffeomorph_disk {A M : Surface.{u} s} {f : A → M}
    (hf : IsLocalDiffeomorph A.corners M.corners ∞ f) (hi : Function.Injective f) {ι κ : Type*}
    {U : ι → Opens A} (hU : ∀ t : Finset ι, t.Nonempty → ((t.inf U : Opens A) : Set A).Nonempty →
      ∃ σ : Finset (Fin 2), Nonempty ((t.inf U : Opens A) ≃ₘ^∞⟮A.corners,
        (Surface.disk.{u} s σ).corners⟯ Surface.disk.{u} s σ))
    {W : κ → Opens M} {t : Finset κ} (ht : t.Nonempty)
    (hne : ((t.inf W : Opens M) : Set M).Nonempty) (h : ∀ k ∈ t, ∃ i, (W k : Set M) = f '' U i) :
    ∃ σ : Finset (Fin 2), Nonempty ((t.inf W : Opens M) ≃ₘ^∞⟮M.corners,
      (Surface.disk.{u} s σ).corners⟯ Surface.disk.{u} s σ) := by
  classical
  obtain ⟨k₀, hk₀⟩ := ht
  have : Nonempty ι := ⟨(h k₀ hk₀).choose⟩
  choose! i hi' using h
  obtain ⟨V, hV, ⟨Ψ⟩⟩ := exists_diffeomorph_image hf hi ((t.image i).inf U)
  have hW : t.inf W = V := SetLike.coe_injective <| by
    rw [hV, Finset.inf_image, Opens.coe_finset_inf, Opens.coe_finset_inf, Finset.inf_set_eq_iInter,
      Finset.inf_set_eq_iInter, hi.injOn.image_biInter_eq ⟨k₀, hk₀⟩]
    exact iInter₂_congr hi'
  rw [hW, hV, image_nonempty] at hne
  obtain ⟨σ, ⟨Φ⟩⟩ := hU _ (Finset.Nonempty.image ⟨k₀, hk₀⟩ i) hne
  exact ⟨σ, hW ▸ ⟨Ψ.symm.trans Φ⟩⟩

/-- **A disjoint union of two finitary surfaces is finitary.** -/
theorem IsFinitary.union {A B M : Surface.{u} s} (hA : A.IsFinitary) (hB : B.IsFinitary)
    {f : C(A, M)} {g : C(B, M)} (hf : IsEmbedding A M f) (hg : IsEmbedding B M g)
    (hd : Disjoint (range f) (range g)) (hc : range f ∪ range g = univ) : M.IsFinitary := by
  obtain ⟨m, U, hU, hU'⟩ := hA
  obtain ⟨n, V, hV, hV'⟩ := hB
  let W : Fin (m + n) → Opens M := Fin.append
    (fun i ↦ ⟨f '' U i, hf.2.isOpenMap _ (U i).isOpen⟩)
    fun j ↦ ⟨g '' V j, hg.2.isOpenMap _ (V j).isOpen⟩
  have hl (i : Fin m) : (W (.castAdd n i) : Set M) = f '' U i :=
    congrArg ((↑) : Opens M → Set M) (Fin.append_left _ _ i)
  have hr (j : Fin n) : (W (.natAdd m j) : Set M) = g '' V j :=
    congrArg ((↑) : Opens M → Set M) (Fin.append_right _ _ j)
  refine ⟨m + n, W, top_unique fun x _ ↦ Opens.mem_iSup.2 ?_, fun t ht hne ↦ ?_⟩
  · obtain ⟨a, rfl⟩ | ⟨b, rfl⟩ := hc ▸ mem_univ x
    · obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hU ▸ Opens.mem_top a : a ∈ ⨆ i, U i)
      exact ⟨.castAdd n i, (hl i).ge (mem_image_of_mem _ hi)⟩
    · obtain ⟨j, hj⟩ := Opens.mem_iSup.1 (hV ▸ Opens.mem_top b : b ∈ ⨆ j, V j)
      exact ⟨.natAdd m j, (hr j).ge (mem_image_of_mem _ hj)⟩
  · obtain ⟨x, hx⟩ := id hne
    have hx' (k) (hk : k ∈ t) : x ∈ (W k : Set M) := Finset.inf_le (f := W) hk hx
    obtain hxf | hxg := hc ▸ mem_univ x
    · refine exists_diffeomorph_disk hf.2 hf.1 hU' ht hne fun k hk ↦ ?_
      have := hx' k hk
      induction k using Fin.addCases with
      | left i => exact ⟨i, hl i⟩
      | right j => exact (disjoint_left.1 hd hxf (image_subset_range _ _ (hr j ▸ this))).elim
    · refine exists_diffeomorph_disk hg.2 hg.1 hV' ht hne fun k hk ↦ ?_
      have := hx' k hk
      induction k using Fin.addCases with
      | left i => exact (disjoint_left.1 hd (image_subset_range _ _ (hl i ▸ this)) hxg).elim
      | right j => exact ⟨j, hr j⟩

end Surface

/-- **The finitary surfaces form a symmetric monoidal infinity-category** under disjoint union. -/
theorem Mfld2Op.isSymmetricMonoidal_finitary (s : Bool) :
    IsSymmetricMonoidal ((Mfld2Op.finitary.{u} s).ι ≫ (Mfld2Op.{u} s).2) :=
  OperadicNerve.isSymmetricMonoidal_memberSubcomplex _ _ Surface.IsFinitary
    ⟨(Surface.plane.{u} s).restrict ⊥, ⟨0, Fin.elim0, top_unique fun x _ ↦ x.2.elim,
      fun _ ht ↦ ht.choose.elim0⟩, ⟨fun x ↦ x.2.elim⟩, fun Z ↦
        have : IsEmpty ((Surface.plane.{u} s).restrict ⊥) := ⟨fun x ↦ x.2.elim⟩
        Surface.nonempty_unique_hom_of_isEmpty _ Z⟩
    fun A B hA hB ↦
      let ⟨S, inl, inr, _, _, h⟩ := Surface.exists_isBinaryDisjointUnion A B
      ⟨S, inl, inr, hA.union hB (Surface.Hom.isEmbedding inl) (Surface.Hom.isEmbedding inr) h.2.1
        h.2.2.1, h⟩

end FactorizationHomology
