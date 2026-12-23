import Canon.Lemmas.CategoryTheory.Bicategory.AdjunctionExtension

/-!
# Mates along the universal map of an extended adjunction

Let `f ⊣ g` extend `F ⊣ G` along `j` and `j'`, and let `Φ` extend `K` along `j'`.  If `K` carries
`F ⊣ G` to an adjunction `L ⊣ R` with invertible mate, then so does `Φ` carry `f ⊣ g`: after
whiskering with `j'` the mate along `Φ` is the mate along `K` between invertible cells.  This is
how the comparison of a tensor product with a category of functors is seen to commute with the
adjunctions of a compact generator.

See more: Gaitsgory–Rozenblyum, Chapter 1, Proposition 7.3.2.

## Main results

* `CategoryTheory.Bicategory.exists_iso_whiskerLeft_eq`: isomorphisms extend.
* `CategoryTheory.Bicategory.Adjunction.isIso_whiskerLeft_mateEquiv_extension`: the mate along
  an extension.
-/

universe w v u

namespace CategoryTheory.Bicategory

/-- Where whiskering with `P` is surjective on 2-morphisms and injective on endomorphisms, an
isomorphism of restrictions comes from an isomorphism. -/
theorem exists_iso_whiskerLeft_eq {B : Type u} [Bicategory.{w, v} B] {a b c : B} (P : a ⟶ b)
    {g h : b ⟶ c} (hgh : Function.Surjective fun φ : g ⟶ h => P ◁ φ)
    (hhg : Function.Surjective fun φ : h ⟶ g => P ◁ φ)
    (hg : Function.Injective fun φ : g ⟶ g => P ◁ φ)
    (hh : Function.Injective fun φ : h ⟶ h => P ◁ φ) (i : P ≫ g ≅ P ≫ h) :
    ∃ θ : g ≅ h, P ◁ θ.hom = i.hom := by
  obtain ⟨φ, hφ⟩ := hgh i.hom
  obtain ⟨ψ, hψ⟩ := hhg i.inv
  simp only at hφ hψ
  exact ⟨⟨φ, ψ, hg (by simp [hφ, hψ]), hh (by simp [hφ, hψ])⟩, hφ⟩

namespace Adjunction

open Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a a' t t' x : B} {F : a ⟶ a'} {G : a' ⟶ a}
  {j : a ⟶ t} {j' : a' ⟶ t'} {f : t ⟶ t'} {g : t' ⟶ t} {K : a' ⟶ x} {L : t ⟶ x} {R : x ⟶ t}
  {Φ : t' ⟶ x}

/-- The mate of a square changed by invertible cells on its sides. -/
theorem mateEquiv_side_isos (adj : F ⊣ G) (adjX : L ⊣ R) (ρ : j' ≫ Φ ≅ K)
    (γ : j ≫ L ⟶ F ≫ K) :
    mateEquiv adj adjX ((ρ_ j).hom ▷ L ≫ γ ≫ F ◁ ρ.inv) =
      G ◁ (ρ_ j).hom ≫ mateEquiv adj adjX γ ≫ ρ.inv ▷ R :=
  calc
    _ = 𝟙 _ ⊗≫ G ◁ j ◁ adjX.unit ⊗≫ G ◁ γ ▷ R ⊗≫
          ((G ≫ F) ◁ ρ.inv ▷ R ≫ adj.counit ▷ ((j' ≫ Φ) ≫ R)) ⊗≫ 𝟙 _ := by
      rw [mateEquiv_apply']
      bicategory
    _ = _ := by
      rw [whisker_exchange, mateEquiv_apply']
      bicategory

/-- **The mate along an extension.**  If `σ : L ≅ f ≫ Φ` restricts to the square `γ` and the mate
of `γ` is invertible, so is the mate of `σ` after whiskering with `j'`. -/
theorem isIso_whiskerLeft_mateEquiv_extension (adj : F ⊣ G) (α : j ≫ f ≅ F ≫ j')
    (β : j' ≫ g ≅ G ≫ j) (adj' : f ⊣ g) (hη : j ◁ adj'.unit = extensionUnit adj α β)
    (adjX : L ⊣ R) (ρ : j' ≫ Φ ≅ K) (γ : j ≫ L ⟶ F ≫ K) [IsIso (mateEquiv adj adjX γ)]
    (σ : L ⟶ f ≫ Φ)
    (hσ : j ◁ σ = γ ≫ F ◁ ρ.inv ≫ (α_ _ _ _).inv ≫ α.inv ▷ Φ ≫ (α_ _ _ _).hom) :
    IsIso (j' ◁ mateEquiv adj' adjX ((λ_ L).hom ≫ σ)) := by
  have e : leftAdjointSquare.vcomp α.hom ((λ_ L).hom ≫ σ) =
      (ρ_ j).hom ▷ L ≫ γ ≫ F ◁ ρ.inv :=
    calc
      _ = (ρ_ j).hom ▷ L ≫ (j ◁ σ ≫ (α_ _ _ _).inv) ≫ α.hom ▷ Φ ≫ (α_ _ _ _).hom := by
        simp only [leftAdjointSquare.vcomp]
        bicategory
      _ = (ρ_ j).hom ▷ L ≫ γ ≫ F ◁ ρ.inv ≫ (α_ _ _ _).inv ≫ (α.inv ≫ α.hom) ▷ Φ ≫
            (α_ _ _ _).hom := by
        rw [hσ]
        bicategory
      _ = _ := by
        rw [α.inv_hom_id]
        bicategory
  have h := (mateEquiv_vcomp adj adj' adjX α.hom ((λ_ L).hom ≫ σ)).symm.trans
    ((congrArg _ e).trans (mateEquiv_side_isos adj adjX ρ γ))
  rw [mateEquiv_extension adj α β adj' hη, rightAdjointSquare.vcomp] at h
  have : IsIso ((α_ G j (𝟙 t)).inv ≫ β.inv ▷ 𝟙 t ≫ (α_ j' g (𝟙 t)).hom ≫
      j' ◁ mateEquiv adj' adjX ((λ_ L).hom ≫ σ) ≫ (α_ j' Φ R).inv) := by
    rw [h]
    infer_instance
  simpa only [isIso_comp_left_iff, isIso_comp_right_iff] using this

end Adjunction

end CategoryTheory.Bicategory
