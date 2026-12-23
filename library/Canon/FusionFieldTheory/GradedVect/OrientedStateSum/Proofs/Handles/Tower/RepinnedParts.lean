/-
Cut surfaces in a row with other pins at the two middle vertices.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.SlabComparison
import Canon.Lemmas.Bicategory.WhiskerEquivalence
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Cut surfaces at other middle pins

Let one family of simplices hold two chains of four elements with the same first and last one, the
middle elements of the second after those of the first.  Then the composite of the second chain
is that of the first, changed along the edges between the middle elements.  When these edges are
invertible, a pasting of three parts along the first chain is one along the second, with the
circles at the middle elements read through them.

## Main results

* `FusionFieldTheory.CosliceTwo.SimplexFamily.exists_cutIso_repin`: **the composites.**
* `FusionFieldTheory.CosliceTwo.SimplexFamily.exists_repinnedParts`: **the pastings.**
-/

open CategoryTheory CategoryTheory.Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open scoped CategoryTheory.Bicategory

universe w v u

noncomputable section

namespace FusionFieldTheory

/-- A pasting of three parts along a composite, moved along invertible middle 1-morphisms. -/
theorem exists_repinned_pasting {B : Type u} [Bicategory.{w, v} B] {a b b' c c' d o : B}
    {t : a ⟶ d} {f : a ⟶ b} {g : b ⟶ c} {k : c ⟶ d} {f' : a ⟶ b'} {g' : b' ⟶ c'} {k' : c' ⟶ d}
    {E₁ : b ⟶ b'} {E₂ : c ⟶ c'} (hE₁ : IsInvertible E₁) (hE₂ : IsInvertible E₂)
    (μ : f ≫ E₁ ≅ f') (ν : g ≫ E₂ ≅ E₁ ≫ g') (ω : k ≅ E₂ ≫ k') (Y : t ⟶ f ≫ g ≫ k)
    (Y' : t ⟶ f' ≫ g' ≫ k')
    (hY : Y' = Y ≫ f ◁ g ◁ ω.hom ≫ f ◁ (α_ g E₂ k').inv ≫ f ◁ ν.hom ▷ k' ≫
      f ◁ (α_ E₁ g' k').hom ≫ (α_ f E₁ (g' ≫ k')).inv ≫ μ.hom ▷ (g' ≫ k'))
    (c₃ : d ⟶ o) {x : a ⟶ o} {y₁ : b ⟶ o} {y₂ : c ⟶ o} {y₁' : b' ⟶ o} {y₂' : c' ⟶ o}
    (e₁ : y₁ ≅ E₁ ≫ y₁') (e₂ : y₂ ≅ E₂ ≫ y₂') (v : x ⟶ t ≫ c₃) (gp : x ⟶ f ≫ y₁)
    (γ : y₁ ⟶ g ≫ y₂) (g₃ : y₂ ⟶ k ≫ c₃)
    (h : v ≫ Y ▷ c₃ ≫ (α_ f (g ≫ k) c₃).hom ≫ f ◁ (α_ g k c₃).hom =
      gp ≫ f ◁ (γ ≫ g ◁ g₃)) :
    ∃ (γ' : y₁' ⟶ g' ≫ y₂') (g₃' : y₂' ⟶ k' ≫ c₃),
      v ≫ Y' ▷ c₃ ≫ (α_ f' (g' ≫ k') c₃).hom ≫ f' ◁ (α_ g' k' c₃).hom =
        (gp ≫ f ◁ e₁.hom ≫ (α_ f E₁ y₁').inv ≫ μ.hom ▷ y₁') ≫ f' ◁ (γ' ≫ g' ◁ g₃') := by
  obtain ⟨F₁, ⟨η₁⟩, ⟨ε₁⟩⟩ := hE₁
  obtain ⟨F₂, ⟨η₂⟩, ⟨ε₂⟩⟩ := hE₂
  have := (precompEquivalenceOfIso η₁ ε₁ o).isEquivalence_functor
  have := (precompEquivalenceOfIso η₂ ε₂ o).isEquivalence_functor
  obtain ⟨γ', hγ⟩ := (precompEquivalenceOfIso η₁ ε₁ o).functor.map_surjective
    (X := y₁') (Y := g' ≫ y₂')
    (e₁.inv ≫ γ ≫ g ◁ e₂.hom ≫ (α_ g E₂ y₂').inv ≫ ν.hom ▷ y₂' ≫ (α_ E₁ g' y₂').hom)
  obtain ⟨g₃', hg₃⟩ := (precompEquivalenceOfIso η₂ ε₂ o).functor.map_surjective
    (X := y₂') (Y := k' ≫ c₃) (e₂.inv ≫ g₃ ≫ ω.hom ▷ c₃ ≫ (α_ E₂ k' c₃).hom)
  replace hγ : E₁ ◁ γ' =
      e₁.inv ≫ γ ≫ g ◁ e₂.hom ≫ (α_ g E₂ y₂').inv ≫ ν.hom ▷ y₂' ≫ (α_ E₁ g' y₂').hom := hγ
  replace hg₃ : E₂ ◁ g₃' = e₂.inv ≫ g₃ ≫ ω.hom ▷ c₃ ≫ (α_ E₂ k' c₃).hom := hg₃
  refine ⟨γ', g₃', ?_⟩
  have h' : v ≫ Y ▷ c₃ =
      gp ≫ f ◁ (γ ≫ g ◁ g₃) ≫ f ◁ (α_ g k c₃).inv ≫ (α_ f (g ≫ k) c₃).inv := by
    rw [← reassoc_of% h, whiskerLeft_hom_inv_assoc, Iso.hom_inv_id, Category.comp_id]
  have hg : g₃ ≫ ω.hom ▷ c₃ = e₂.hom ≫ E₂ ◁ g₃' ≫ (α_ E₂ k' c₃).inv := by
    simp [hg₃]
  have hm : γ ≫ g ◁ e₂.hom ≫ (α_ g E₂ y₂').inv ≫ ν.hom ▷ y₂' =
      e₁.hom ≫ E₁ ◁ γ' ≫ (α_ E₁ g' y₂').inv := by
    simp [hγ]
  rw [hY]
  simp only [comp_whiskerRight, Category.assoc, whiskerLeft_comp]
  rw [reassoc_of% h']
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc, whisker_assoc,
    whiskerRight_comp, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc]
  calc
    _ = gp ⊗≫ f ◁ (γ ⊗≫ g ◁ (g₃ ≫ ω.hom ▷ c₃) ⊗≫ ν.hom ▷ (k' ≫ c₃)) ⊗≫
          μ.hom ▷ (g' ≫ k' ≫ c₃) := by bicategory
    _ = gp ⊗≫ f ◁ ((γ ≫ g ◁ e₂.hom) ⊗≫ ((g ≫ E₂) ◁ g₃' ≫ ν.hom ▷ (k' ≫ c₃))) ⊗≫
          μ.hom ▷ (g' ≫ k' ≫ c₃) := by rw [hg]; bicategory
    _ = gp ⊗≫ f ◁ ((γ ≫ g ◁ e₂.hom ≫ (α_ g E₂ y₂').inv ≫ ν.hom ▷ y₂') ⊗≫
          E₁ ◁ g' ◁ g₃') ⊗≫ μ.hom ▷ (g' ≫ k' ≫ c₃) := by rw [whisker_exchange]; bicategory
    _ = gp ⊗≫ f ◁ e₁.hom ⊗≫ ((f ≫ E₁) ◁ (γ' ≫ g' ◁ g₃') ≫ μ.hom ▷ (g' ≫ k' ≫ c₃)) := by
      rw [hm]; bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

namespace CosliceTwo.SimplexFamily

variable {W : SimplicialObject (SimplicialObject SSet.{0})} {S : Type}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {P : Type} [Preorder P]
  (G : SimplexFamily W P) {a b b' c c' d : MarkedBicat h} {p q q' r r' s : P}
  {t : a ⟶ d} {f : a ⟶ b} {g : b ⟶ c} {k : c ⟶ d} {f' : a ⟶ b'} {g' : b' ⟶ c'} {k' : c' ⟶ d}
  {E₁ : b ⟶ b'} {E₂ : c ⟶ c'}

/-- **The composite of a chain with other middle elements.** -/
theorem exists_cutIso_repin (hpq : p ≤ q) (hqq : q ≤ q') (hqr : q ≤ r) (hqr' : q' ≤ r')
    (hrr : r ≤ r') (hrs : r' ≤ s)
    (θ : (⟨G.edge (hpq.trans (hqr.trans (hrr.trans hrs)))⟩ : HoPoint (h.isPinned.segal 1)) ≅
      t.point)
    (α : (⟨G.edge hpq⟩ : HoPoint _) ≅ f.point) (β : (⟨G.edge hqr⟩ : HoPoint _) ≅ g.point)
    (γ : (⟨G.edge (hrr.trans hrs)⟩ : HoPoint _) ≅ k.point)
    (α' : (⟨G.edge (hpq.trans hqq)⟩ : HoPoint _) ≅ f'.point)
    (β' : (⟨G.edge hqr'⟩ : HoPoint _) ≅ g'.point) (γ' : (⟨G.edge hrs⟩ : HoPoint _) ≅ k'.point)
    (ε₁ : (⟨G.edge hqq⟩ : HoPoint _) ≅ E₁.point) (ε₂ : (⟨G.edge hrr⟩ : HoPoint _) ≅ E₂.point) :
    ∃ (μ : f ≫ E₁ ≅ f') (ν : g ≫ E₂ ≅ E₁ ≫ g') (ω : k ≅ E₂ ≫ k'),
      (G.cutIso (hpq.trans hqq) hqr' hrs θ α' β' γ').hom =
        (G.cutIso hpq hqr (hrr.trans hrs) θ α β γ).hom ≫ f ◁ g ◁ ω.hom ≫
          f ◁ (α_ g E₂ k').inv ≫ f ◁ ν.hom ▷ k' ≫ f ◁ (α_ E₁ g' k').hom ≫
            (α_ f E₁ (g' ≫ k')).inv ≫ μ.hom ▷ (g' ≫ k') := by
  refine ⟨isoOfCell (f := f ≫ E₁) ((G.chainIso hpq hqq α ε₁).symm ≪≫ α'),
    isoOfCell (f := g ≫ E₂) (g := E₁ ≫ g')
      ((G.chainIso hqr hrr β ε₂).symm ≪≫ G.chainIso hqq hqr' ε₁ β'),
    isoOfCell (g := E₂ ≫ k') (γ.symm ≪≫ G.chainIso hrr hrs ε₂ γ'), ?_⟩
  have hassoc : ∀ {w x y z : MarkedBicat h} {p q r s : P} {f : MarkedArr h w x}
      {g : MarkedArr h x y} {k : MarkedArr h y z} (hpq : p ≤ q) (hqr : q ≤ r) (hrs : r ≤ s)
      (α : h.isPinned.Cell (G.edge hpq) f.edge) (β : h.isPinned.Cell (G.edge hqr) g.edge)
      (γ : h.isPinned.Cell (G.edge hrs) k.edge),
      G.chainBracket hpq (hqr.trans hrs) α (G.chainBracket hqr hrs β γ) ≫
          (assocIso f g k).inv =
        G.chainBracket (hpq.trans hqr) hrs (G.chainBracket hpq hqr α β) γ :=
    fun hpq hqr hrs α β γ => (Iso.comp_inv_eq _).2 (G.chainBracket_assoc hpq hqr hrs α β γ).symm
  change θ.inv ≫ G.chainBracket (hpq.trans hqq) (hqr'.trans hrs) α'.hom
      (G.chainBracket hqr' hrs β'.hom γ'.hom) =
    (θ.inv ≫ G.chainBracket hpq (hqr.trans (hrr.trans hrs)) α.hom
        (G.chainBracket hqr (hrr.trans hrs) β.hom γ.hom)) ≫
      horCell (𝟙 f.point) (horCell (𝟙 g.point) (γ.inv ≫ G.chainBracket hrr hrs ε₂.hom γ'.hom)) ≫
      horCell (𝟙 f.point) (assocIso g E₂ k').inv ≫
      horCell (𝟙 f.point) (horCell ((G.chainIso hqr hrr β ε₂).inv ≫
        G.chainBracket hqq hqr' ε₁.hom β'.hom) (𝟙 k'.point)) ≫
      horCell (𝟙 f.point) (assocIso E₁ g' k').hom ≫ (assocIso f E₁ (compArr g' k')).inv ≫
      horCell ((G.chainIso hpq hqq α ε₁).inv ≫ α'.hom) (𝟙 (compArr g' k').point)
  rw [Category.assoc]
  refine congrArg (θ.inv ≫ ·) ?_
  have hβ : G.chainBracket hqr hrr β.hom ε₂.hom ≫ (G.chainIso hqr hrr β ε₂).inv = 𝟙 _ :=
    (G.chainIso hqr hrr β ε₂).hom_inv_id
  have hα : G.chainBracket hpq hqq α.hom ε₁.hom ≫ (G.chainIso hpq hqq α ε₁).inv = 𝟙 _ :=
    (G.chainIso hpq hqq α ε₁).hom_inv_id
  simp only [chainBracket_horCell, reassoc_of% chainBracket_horCell, Category.assoc,
    Category.comp_id, Iso.hom_inv_id_assoc]
  rw [reassoc_of% hassoc hqr hrr hrs]
  simp only [reassoc_of% chainBracket_horCell, Category.comp_id, reassoc_of% hβ,
    chainBracket_assoc]
  rw [reassoc_of% hassoc hpq hqq (hqr'.trans hrs), chainBracket_horCell, reassoc_of% hα,
    Category.comp_id]

/-- **A cut surface at other middle pins.** -/
theorem exists_repinnedParts (hpq : p ≤ q) (hqq : q ≤ q') (hqr : q ≤ r) (hqr' : q' ≤ r')
    (hrr : r ≤ r') (hrs : r' ≤ s)
    (θ : (⟨G.edge (hpq.trans (hqr.trans (hrr.trans hrs)))⟩ : HoPoint (h.isPinned.segal 1)) ≅
      t.point)
    (α : (⟨G.edge hpq⟩ : HoPoint _) ≅ f.point) (β : (⟨G.edge hqr⟩ : HoPoint _) ≅ g.point)
    (γ : (⟨G.edge (hrr.trans hrs)⟩ : HoPoint _) ≅ k.point)
    (α' : (⟨G.edge (hpq.trans hqq)⟩ : HoPoint _) ≅ f'.point)
    (β' : (⟨G.edge hqr'⟩ : HoPoint _) ≅ g'.point) (γ' : (⟨G.edge hrs⟩ : HoPoint _) ≅ k'.point)
    (ε₁ : (⟨G.edge hqq⟩ : HoPoint _) ≅ E₁.point) (ε₂ : (⟨G.edge hrr⟩ : HoPoint _) ≅ E₂.point)
    (hE₁ : IsInvertible E₁) (hE₂ : IsInvertible E₂) {o : MarkedBicat h} (c₃ : d ⟶ o)
    {x : a ⟶ o} {y₁ : b ⟶ o} {y₂ : c ⟶ o} {y₁' : b' ⟶ o} {y₂' : c' ⟶ o}
    (e₁ : y₁ ≅ E₁ ≫ y₁') (e₂ : y₂ ≅ E₂ ≫ y₂') (v : x ⟶ t ≫ c₃) (gp : x ⟶ f ≫ y₁)
    (γc : y₁ ⟶ g ≫ y₂) (g₃ : y₂ ⟶ k ≫ c₃)
    (hv : v ≫ (G.cutEndIso c₃ hpq hqr (hrr.trans hrs) θ α β γ).hom =
      gp ≫ f ◁ (γc ≫ g ◁ g₃)) :
    ∃ (gp' : x ⟶ f' ≫ y₁') (γc' : y₁' ⟶ g' ≫ y₂') (g₃' : y₂' ⟶ k' ≫ c₃),
      v ≫ (G.cutEndIso c₃ (hpq.trans hqq) hqr' hrs θ α' β' γ').hom =
        gp' ≫ f' ◁ (γc' ≫ g' ◁ g₃') := by
  obtain ⟨μ, ν, ω, hY⟩ := G.exists_cutIso_repin hpq hqq hqr hqr' hrr hrs θ α β γ α' β' γ' ε₁ ε₂
  obtain ⟨γc', g₃', hv'⟩ :=
    exists_repinned_pasting hE₁ hE₂ μ ν ω _ _ hY c₃ e₁ e₂ v gp γc g₃ hv
  exact ⟨_, γc', g₃', hv'⟩

end CosliceTwo.SimplexFamily

end FusionFieldTheory
