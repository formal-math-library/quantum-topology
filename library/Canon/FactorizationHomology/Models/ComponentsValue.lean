import Canon.FactorizationHomology.Models.ComponentsKan
import Canon.Lemmas.InfinityCat.NerveColimitUnique

/-!
# The factorization homology of connected components

With values in sets under disjoint union, the colimits of the diagram of the disks over a
finitary manifold `M`, for the restriction to disks of the map of connected components, are the
one-member families whose member is in bijection with the set of connected components of `M`.

## Main results

* `FactorizationHomology.isDiskColimit_components_iff`: the vertices that are a colimit of the
  sets of connected components of the disks over `M`.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat

namespace FactorizationHomology

open IsFactorizationHomology LeftKanExtendedFromDisks in
/-- Factorization homology with coefficients in connected components, with values in sets under
disjoint union: a vertex is a colimit of the diagram of the disks over a manifold `M`, for the
restriction to disks of the map of connected components, exactly when it is a one-member family
whose member is in bijection with the set of connected components of `M`.  The set of connected
components of `M` is such a colimit, by the tautological cocone, and colimits in the nerve of
the category of types are unique up to bijection. -/
theorem isDiskColimit_components_iff (n : ℕ) (M : Mfld.{0} n) (x : (nerve TypeFam) _⦋0⦌) :
    IsDiskColimit n TypeFam.proj ((DiskOp.{0} n).ι ≫ MfldOp.components n) M x ↔
      ∃ T : Type, x = nerveEquiv.symm (TypeFam.single.obj T) ∧
        Nonempty (T ≃ ConnectedComponents M) := by
  obtain ⟨h', x'', he', hx'', hcol'⟩ := (leftKanExtendedFromDisks_components n).2 M
  have h0 : ι₀ ≫ diskCocone n M = (diskOver n M).ι ≫ altSliceOver.forget _ := by
    change ι₀ ≫ ((diskOver n M).ι ▷ Δ[1]) ≫ altSliceOver.cocone _ = _
    rw [ι₀_comp_assoc, altSliceOver.ι₀_cocone]
  have hd' : ι₀ ≫ h' ≫ (underlying TypeFam.proj).ι =
      (DiskOp n).fromPreimage _ ≫ (DiskOp.{0} n).ι ≫ MfldOp.components n := by
    rw [he', ← Category.assoc, h0]
    rfl
  -- the reference colimit cocone in the nerve of the category of types
  have hw : TypeFam.underlyingIso.inv.app (op ⦋0⦌) x'' =
      nerveEquiv.symm (ConnectedComponents M) :=
    TypeFam.underlyingIso_inv_app_eq _ _ (hx''.trans (MfldOp.components_app_pt n M))
  have hcol₀ : IsColimitCocone (h' ≫ TypeFam.underlyingIso.inv)
      (nerveEquiv.symm (ConnectedComponents M)) := by
    rw [← hw]
    exact hcol'.comp_iso TypeFam.underlyingIso.symm
  constructor
  · rintro ⟨h, x', hd, rfl, hcol⟩
    obtain ⟨T, hT⟩ := nerveEquiv.symm.surjective (TypeFam.underlyingIso.inv.app (op ⦋0⦌) x')
    have hcol₁ : IsColimitCocone (h ≫ TypeFam.underlyingIso.inv) (nerveEquiv.symm T) := by
      rw [hT]
      exact hcol.comp_iso TypeFam.underlyingIso.symm
    have hp : ι₀ ≫ h ≫ TypeFam.underlyingIso.inv = ι₀ ≫ h' ≫ TypeFam.underlyingIso.inv := by
      have : ι₀ ≫ h = ι₀ ≫ h' := by
        rw [← cancel_mono (underlying TypeFam.proj).ι, Category.assoc, Category.assoc, hd, hd']
      rw [← Category.assoc, this, Category.assoc]
    obtain ⟨e⟩ := hcol₀.nonempty_iso_of_nerve hcol₁ hp
    refine ⟨T, ?_, ⟨e.symm.toEquiv⟩⟩
    have h1 : x' = TypeFam.underlyingIso.hom.app (op ⦋0⦌) (nerveEquiv.symm T) := by
      rw [hT]
      exact (congrArg (fun φ : (underlying TypeFam.proj : SSet.{1}) ⟶ _ => φ.app (op ⦋0⦌) x')
        TypeFam.underlyingIso.inv_hom_id).symm
    rw [h1]
    rfl
  · rintro ⟨T, rfl, ⟨e⟩⟩
    obtain ⟨h₁, hp₁, hcol₁⟩ := hcol₀.exists_of_iso_nerve e.symm.toIso
    refine ⟨h₁ ≫ TypeFam.underlyingIso.hom,
      TypeFam.underlyingIso.hom.app (op ⦋0⦌) (nerveEquiv.symm T), ?_, rfl,
      hcol₁.comp_iso TypeFam.underlyingIso⟩
    rw [← hd', ← Category.assoc, ← Category.assoc, hp₁]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]

end FactorizationHomology
