/-
The symmetries of the category of open surfaces.
-/
import Canon.ChainFactorization.OpenCategory
import Canon.Lemmas.ChainFactorization.CellularUnion.FiniteIso
import Canon.Lemmas.ChainFactorization.DerivedExtension.SymmetryGroupoid

/-!
# The symmetries of `O^d_Λ` are finite in number at each object

A symmetry of `O^d_Λ` is the surface of strips of an identification of boundaries, and finitely many
identifications leave each boundary object.

* `Symm.exists_surfaceRelabel`: symmetries are relabellings.
* `HasFiniteSymm K (Open K d L)`.
-/

universe u

noncomputable section

namespace ChainFactorization.DerivedExtension

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory
open CellList (glueChain)

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {L : Type u}

/-- A symmetry is the surface of strips of an identification. -/
theorem Symm.exists_surfaceRelabel {a a' : Open K d L} {φ : a ⟶ a'} (h : Symm φ) :
    ∃ e : BoundaryIso a.obj.boundary a'.obj.boundary, φ.hom = surfaceRelabel K d e := by
  induction h with
  | id a => exact ⟨BoundaryIso.refl _, rfl⟩
  | @comp a a' a'' φ ψ _ _ ih ih' =>
    obtain ⟨e, he⟩ := ih
    obtain ⟨e', he'⟩ := ih'
    refine ⟨e.trans e', ?_⟩
    show glueChain K d _ _ _ φ.hom ψ.hom = _
    rw [he, he', glueChain_surfaceRelabel]
  | assoc a a' a'' =>
    exact ⟨BoundaryIso.assoc a.obj.boundary a'.obj.boundary a''.obj.boundary, rfl⟩
  | assoc_inv a a' a'' =>
    exact ⟨(BoundaryIso.assoc a.obj.boundary a'.obj.boundary a''.obj.boundary).symm, rfl⟩
  | braid a a' => exact ⟨BoundaryIso.swap a.obj.boundary a'.obj.boundary, rfl⟩
  | @whiskerRight a a' c φ _ ih =>
    obtain ⟨e, he⟩ := ih
    refine ⟨e.union (BoundaryIso.refl _), ?_⟩
    show CellList.unionChains K d _ _ _ _ φ.hom (surfaceRelabel K d (BoundaryIso.refl _)) = _
    rw [he]
    exact unionChains_surfaceRelabel _ _
  | @whiskerLeft a a' c φ _ ih =>
    obtain ⟨e, he⟩ := ih
    refine ⟨(BoundaryIso.refl _).union e, ?_⟩
    show CellList.unionChains K d _ _ _ _ (surfaceRelabel K d (BoundaryIso.refl _)) φ.hom = _
    rw [he]
    exact unionChains_surfaceRelabel _ _

instance : HasFiniteSymm K (Open K d L) where
  finite a := by
    refine Finite.of_injective
      (fun p : Σ b, {φ : a ⟶ b // Symm φ} =>
        (⟨p.1.obj.boundary, p.2.2.exists_surfaceRelabel.choose⟩ :
          Σ β, BoundaryIso a.obj.boundary β)) ?_
    rintro ⟨b, φ, hφ⟩ ⟨b', φ', hφ'⟩ h
    obtain ⟨h₁, h₂⟩ := Sigma.mk.inj h
    obtain rfl : b = b' := ObjectProperty.FullSubcategory.ext
      (by cases b; cases b'; exact congrArg OpenClosed.mk h₁)
    refine congrArg (Sigma.mk b) (Subtype.ext (InducedCategory.hom_ext ?_))
    rw [hφ.exists_surfaceRelabel.choose_spec, hφ'.exists_surfaceRelabel.choose_spec, eq_of_heq h₂]

end ChainFactorization.DerivedExtension
