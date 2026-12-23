/-
Triangles over an object of a bicategory, and the 2-cells that respect them.
-/
import Canon.Lemmas.Bicategory.SquareCalculus

/-!
# Triangles over an object

A triangle over an object `t` is an invertible 2-cell `f ≫ q ≅ p`, where `p` and `q` are 1-cells
to `t`.  A 2-cell `σ : f ⟶ g` respects two triangles `f ≫ q ≅ p` and `g ≫ q ≅ p` if it carries one
to the other (`Respects`).  So every 1-cell of a pasting diagram may have its triangle, once a
1-cell to `t` is chosen at each vertex, and a pasting respects the composite triangles if its faces
do.

* `triComp`, `triPost`: the composite of two triangles, and a triangle followed by a 1-cell.
* `Carries`, `Slides`: a triangle is replaced by another one along invertible 2-cells of its sides.
* `mapTri`, `respects_mapPent_iff`: triangles under a pseudofunctor.
* `respects_naturality`: the naturality cells of a transformation respect the images of triangles.
-/

universe w v u w₁ v₁ u₁

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace Checks.MonoidalBicategory

section Plain

variable {B : Type u} [Bicategory.{w, v} B] {a b c d s t : B}

/-- The composite of two triangles. -/
def triComp {f : a ⟶ b} {g : b ⟶ c} {p : a ⟶ t} {q : b ⟶ t} {r : c ⟶ t} (φ : f ≫ q ≅ p)
    (ψ : g ≫ r ≅ q) : (f ≫ g) ≫ r ≅ p :=
  α_ f g r ≪≫ whiskerLeftIso f ψ ≪≫ φ

/-- A triangle followed by a 1-cell. -/
def triPost {f : a ⟶ b} {p : a ⟶ t} {q : b ⟶ t} (φ : f ≫ q ≅ p) (k : t ⟶ s) :
    f ≫ q ≫ k ≅ p ≫ k :=
  (α_ f q k).symm ≪≫ whiskerRightIso φ k

/-- The 2-cell `σ : f ⟶ g` *respects* the triangles `f ≫ q ≅ p` and `g ≫ q ≅ p`. -/
def Respects {f g : a ⟶ b} {p : a ⟶ t} {q : b ⟶ t} (φ : f ≫ q ≅ p) (ψ : g ≫ q ≅ p)
    (σ : f ⟶ g) : Prop :=
  σ ▷ q ≫ ψ.hom = φ.hom

namespace Respects

variable {f g h : a ⟶ b} {p : a ⟶ t} {q : b ⟶ t} {φ : f ≫ q ≅ p} {ψ : g ≫ q ≅ p} {χ : h ≫ q ≅ p}

/-- An identity 2-cell respects every triangle. -/
theorem refl (φ : f ≫ q ≅ p) : Respects φ φ (𝟙 f) := by
  simp [Respects]

/-- 2-cells that respect triangles compose. -/
theorem comp {σ : f ⟶ g} {τ : g ⟶ h} (hσ : Respects φ ψ σ) (hτ : Respects ψ χ τ) :
    Respects φ χ (σ ≫ τ) := by
  unfold Respects at *
  rw [comp_whiskerRight, Category.assoc, hτ, hσ]

/-- If an invertible 2-cell and its composite with another respect triangles, so does the other. -/
theorem of_comp_left {σ : f ⟶ g} {τ : g ⟶ h} [IsIso σ] (hσ : Respects φ ψ σ)
    (h : Respects φ χ (σ ≫ τ)) : Respects ψ χ τ := by
  unfold Respects at *
  rw [← cancel_epi (σ ▷ q), hσ, ← h, comp_whiskerRight, Category.assoc]

/-- If a composite and its second factor respect triangles, so does the first factor. -/
theorem of_comp_right {σ : f ⟶ g} {τ : g ⟶ h} (hτ : Respects ψ χ τ)
    (h : Respects φ χ (σ ≫ τ)) : Respects φ ψ σ := by
  unfold Respects at *
  rw [← h, comp_whiskerRight, Category.assoc, hτ]

/-- A 2-cell whiskered on the left respects the composite triangles. -/
theorem whiskerLeft {e : s ⟶ a} {r : s ⟶ t} (κ : e ≫ p ≅ r) {σ : f ⟶ g} (h : Respects φ ψ σ) :
    Respects (triComp κ φ) (triComp κ ψ) (e ◁ σ) := by
  unfold Respects at *
  simp only [triComp, Iso.trans_hom, whiskerLeftIso_hom, ← h, Bicategory.whiskerLeft_comp,
    Category.assoc, associator_naturality_middle_assoc]

/-- A 2-cell whiskered on the right respects the composite triangles. -/
theorem whiskerRight {e : b ⟶ s} {r : s ⟶ t} {σ : f ⟶ g} (h : Respects φ ψ σ) (κ : e ≫ r ≅ q) :
    Respects (triComp φ κ) (triComp ψ κ) (σ ▷ e) := by
  unfold Respects at *
  simp only [triComp, Iso.trans_hom, whiskerLeftIso_hom, ← h, associator_naturality_left_assoc,
    whisker_exchange_assoc]

/-- A left factor with injective whiskering can be cancelled. -/
theorem whiskerLeft_cancel {e : s ⟶ a} {r : s ⟶ t} (κ : e ≫ p ≅ r) {σ : f ⟶ g}
    (he : ∀ {x y : a ⟶ t} (θ θ' : x ⟶ y), e ◁ θ = e ◁ θ' → θ = θ')
    (h : Respects (triComp κ φ) (triComp κ ψ) (e ◁ σ)) : Respects φ ψ σ := by
  unfold Respects at *
  refine he _ _ ?_
  simp only [triComp, Iso.trans_hom, whiskerLeftIso_hom, ← Category.assoc, cancel_mono] at h
  simpa only [Category.assoc, associator_naturality_middle_assoc, cancel_epi,
    Bicategory.whiskerLeft_comp] using h

/-- A right factor can be cancelled. -/
theorem whiskerRight_cancel {e : b ⟶ s} {r : s ⟶ t} {σ : f ⟶ g} (κ : e ≫ r ≅ q)
    (h : Respects (triComp φ κ) (triComp ψ κ) (σ ▷ e)) : Respects φ ψ σ := by
  unfold Respects at *
  simpa only [triComp, Iso.trans_hom, whiskerLeftIso_hom, associator_naturality_left_assoc,
    ← whisker_exchange_assoc, cancel_epi] using h

/-- Composites through a coherence cell, as in `⊗≫`. -/
theorem seq {f' : a ⟶ b} {φ' : f' ≫ q ≅ p} [BicategoricalCoherence g h] {σ : f ⟶ g} {τ : h ⟶ f'}
    (hσ : Respects φ ψ σ) (hτ : Respects χ φ' τ)
    (hc : Respects ψ χ (bicategoricalIso g h).hom) : Respects φ φ' (σ ⊗≫ τ) :=
  hσ.comp (hc.comp hτ)

/-- The second factor of a composite through a coherence cell. -/
theorem of_seq_left {f' : a ⟶ b} {φ' : f' ≫ q ≅ p} [BicategoricalCoherence g h] {σ : f ⟶ g}
    {τ : h ⟶ f'} [IsIso σ] (hσ : Respects φ ψ σ) (hc : Respects ψ χ (bicategoricalIso g h).hom)
    (H : Respects φ φ' (σ ⊗≫ τ)) : Respects χ φ' τ :=
  of_comp_left hc (of_comp_left hσ H)

/-- The first factor of a composite through a coherence cell. -/
theorem of_seq_right {f' : a ⟶ b} {φ' : f' ≫ q ≅ p} [BicategoricalCoherence g h] {σ : f ⟶ g}
    {τ : h ⟶ f'} (hτ : Respects χ φ' τ) (hc : Respects ψ χ (bicategoricalIso g h).hom)
    (H : Respects φ φ' (σ ⊗≫ τ)) : Respects φ ψ σ :=
  of_comp_right (hc.comp hτ) H

end Respects

/-- Invertible 2-cells of the sides `q` and `p` carry a triangle `f ≫ q ≅ p` to another one. -/
def Carries {f : a ⟶ b} {p p' : a ⟶ t} {q q' : b ⟶ t} (φ : f ≫ q ≅ p) (φ' : f ≫ q' ≅ p')
    (i : q ≅ q') (j : p ≅ p') : Prop :=
  f ◁ i.hom ≫ φ'.hom = φ.hom ≫ j.hom

/-- Identities carry a triangle to itself. -/
theorem Carries.refl {f : a ⟶ b} {p : a ⟶ t} {q : b ⟶ t} (φ : f ≫ q ≅ p) :
    Carries φ φ (Iso.refl q) (Iso.refl p) := by
  simp [Carries]

/-- A 2-cell after a triangle carries it to the composite. -/
theorem Carries.trans {f : a ⟶ b} {p p' : a ⟶ t} {q : b ⟶ t} (φ : f ≫ q ≅ p) (j : p ≅ p') :
    Carries φ (φ ≪≫ j) (Iso.refl q) j := by
  simp [Carries]

/-- Triangles of a composite are replaced one by one. -/
theorem Carries.comp {f : a ⟶ b} {g : b ⟶ c} {p p' : a ⟶ t} {q q' : b ⟶ t} {r r' : c ⟶ t}
    {φ : f ≫ q ≅ p} {φ' : f ≫ q' ≅ p'} {ψ : g ≫ r ≅ q} {ψ' : g ≫ r' ≅ q'} {i : q ≅ q'}
    {j : p ≅ p'} {k : r ≅ r'} (h : Carries φ φ' i j) (h' : Carries ψ ψ' k i) :
    Carries (triComp φ ψ) (triComp φ' ψ') k j := by
  unfold Carries at *
  simp only [triComp, Iso.trans_hom, whiskerLeftIso_hom, Category.assoc, ← h,
    ← Bicategory.whiskerLeft_comp_assoc, ← h', associator_naturality_right_assoc]

/-- A 2-cell that respects two triangles respects the triangles to which these are carried. -/
theorem Respects.of_carries {f g : a ⟶ b} {p p' : a ⟶ t} {q q' : b ⟶ t}
    {φ : f ≫ q ≅ p} {φ' : f ≫ q' ≅ p'} {ψ : g ≫ q ≅ p} {ψ' : g ≫ q' ≅ p'} {i : q ≅ q'}
    {j : p ≅ p'} {σ : f ⟶ g} (h : Respects φ ψ σ) (hφ : Carries φ φ' i j) (hψ : Carries ψ ψ' i j) :
    Respects φ' ψ' σ := by
  unfold Respects Carries at *
  rw [← cancel_epi (f ◁ i.hom), hφ, ← h, Category.assoc, ← hψ, whisker_exchange_assoc]

/-- A 2-cell that respects two triangles respects those which are carried to them. -/
theorem Respects.of_carries_back {f g : a ⟶ b}
    {p p' : a ⟶ t} {q q' : b ⟶ t} {φ : f ≫ q ≅ p} {φ' : f ≫ q' ≅ p'} {ψ : g ≫ q ≅ p}
    {ψ' : g ≫ q' ≅ p'} {i : q ≅ q'} {j : p ≅ p'} {σ : f ⟶ g} (h : Respects φ' ψ' σ)
    (hφ : Carries φ φ' i j) (hψ : Carries ψ ψ' i j) : Respects φ ψ σ := by
  unfold Respects Carries at *
  rw [← cancel_mono j.hom, Category.assoc, ← hψ, ← whisker_exchange_assoc, h, hφ]

/-- The inverse of a 2-cell that respects two triangles respects them in the other order. -/
theorem Respects.inverse {f g : a ⟶ b} {p : a ⟶ t} {q : b ⟶ t} {φ : f ≫ q ≅ p} {ψ : g ≫ q ≅ p}
    {σ : f ≅ g} (h : Respects φ ψ σ.hom) : Respects ψ φ σ.symm.hom := by
  unfold Respects at *
  rw [← h, Iso.symm_hom, inv_hom_whiskerRight_assoc]

/-- A 2-cell respects two triangles followed by a 1-cell if it respects the triangles. -/
theorem Respects.post {f g : a ⟶ b} {p : a ⟶ t} {q : b ⟶ t} {φ : f ≫ q ≅ p} {ψ : g ≫ q ≅ p}
    {σ : f ⟶ g} (h : Respects φ ψ σ) (k : t ⟶ s) :
    Respects (triPost φ k) (triPost ψ k) σ := by
  unfold Respects at *
  simp only [triPost, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, ← h,
    comp_whiskerRight, associator_inv_naturality_left_assoc]

/-- The composite of two triangles, followed by a 1-cell. -/
theorem triPost_triComp {f : a ⟶ b} {g : b ⟶ c} {p : a ⟶ t} {q : b ⟶ t} {r : c ⟶ t}
    (φ : f ≫ q ≅ p) (ψ : g ≫ r ≅ q) (k : t ⟶ s) :
    triPost (triComp φ ψ) k = triComp (triPost φ k) (triPost ψ k) := by
  ext
  simp only [triPost, triComp, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom]
  bicategory

end Plain

section Slides

variable {B : Type u} [Bicategory.{w, v} B]

/-- Invertible 2-cells of all three sides carry a triangle to another one. -/
def Slides {a b t : B} {f f' : a ⟶ b} {p p' : a ⟶ t} {q q' : b ⟶ t} (φ : f ≫ q ≅ p)
    (φ' : f' ≫ q' ≅ p') (e : f ≅ f') (i : q ≅ q') (j : p ≅ p') : Prop :=
  e.hom ▷ q ≫ f' ◁ i.hom ≫ φ'.hom = φ.hom ≫ j.hom

variable {a b t a' b' t' : B} {x : a ⟶ a'} {y : b ⟶ b'} {z : t ⟶ t'}

/-- Naturality cells with the target homomorphism replaced along invertible 2-cells. -/
theorem Respects.slide_right {f : a ⟶ b} {p : a ⟶ t}
    {q : b ⟶ t} {g g' : a' ⟶ b'} {r r' : a' ⟶ t'} {s s' : b' ⟶ t'} {nf : f ≫ y ≅ x ≫ g}
    {np : p ≫ z ≅ x ≫ r} {nq : q ≫ z ≅ y ≫ s} {θ : f ≫ q ≅ p} {θ' : g ≫ s ≅ r} {θ'' : g' ≫ s' ≅ r'}
    {e : g ≅ g'} {i : s ≅ s'} {j : r ≅ r'} (hθ : Slides θ' θ'' e i j)
    (h : Respects (triComp (triPost θ z) nq.symm) (triComp np.symm θ') nf.hom) :
    Respects (triComp (triPost θ z) (nq ≪≫ whiskerLeftIso y i).symm)
      (triComp (np ≪≫ whiskerLeftIso x j).symm θ'') (nf ≪≫ whiskerLeftIso x e).hom := by
  unfold Respects Slides at *
  rw [← cancel_epi ((f ≫ y) ◁ i.hom)]
  simp only [triComp, triPost, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, Iso.trans_inv,
    whiskerLeftIso_inv, whiskerRightIso_hom, Bicategory.whiskerLeft_comp, Category.assoc] at h ⊢
  rw [whisker_exchange_assoc]
  calc
    _ = nf.hom ▷ s ⊗≫ x ◁ (e.hom ▷ s ≫ g' ◁ i.hom ≫ θ''.hom) ≫ x ◁ j.inv ≫ np.inv := by
      bicategory
    _ = nf.hom ▷ s ≫ (α_ x g s).hom ≫ x ◁ θ'.hom ≫ np.inv := by
      rw [hθ, Bicategory.whiskerLeft_comp_assoc, whiskerLeft_hom_inv_assoc]
      bicategory
    _ = _ := by
      rw [h, associator_naturality_right_assoc, ← Bicategory.whiskerLeft_comp_assoc,
        ← Bicategory.whiskerLeft_comp_assoc]
      simp

/-- Naturality cells with the source homomorphism replaced along invertible 2-cells. -/
theorem Respects.slide_left {f f' : a ⟶ b} {p p' : a ⟶ t}
    {q q' : b ⟶ t} {g : a' ⟶ b'} {r : a' ⟶ t'} {s : b' ⟶ t'} {nf : f ≫ y ≅ x ≫ g}
    {np : p ≫ z ≅ x ≫ r} {nq : q ≫ z ≅ y ≫ s} {θ : f ≫ q ≅ p} {θ' : g ≫ s ≅ r} {θ'' : f' ≫ q' ≅ p'}
    {e : f' ≅ f} {i : q' ≅ q} {j : p' ≅ p} (hθ : Slides θ'' θ e i j)
    (h : Respects (triComp (triPost θ z) nq.symm) (triComp np.symm θ') nf.hom) :
    Respects (triComp (triPost θ'' z) (whiskerRightIso i z ≪≫ nq).symm)
      (triComp (whiskerRightIso j z ≪≫ np).symm θ') (whiskerRightIso e y ≪≫ nf).hom := by
  unfold Respects Slides at *
  simp only [triComp, triPost, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, Iso.trans_inv,
    whiskerRightIso_inv, whiskerRightIso_hom, Bicategory.whiskerLeft_comp, Category.assoc,
    comp_whiskerRight] at h ⊢
  have h' : θ''.hom = e.hom ▷ q' ≫ f ◁ i.hom ≫ θ.hom ≫ j.inv := by
    rw [← cancel_mono j.hom, ← hθ]
    simp
  rw [reassoc_of% h, h']
  calc
    _ = (α_ f' y s).hom ≫ (f' ◁ nq.inv ≫ e.hom ▷ (q ≫ z)) ≫ (α_ f q z).inv ≫ θ.hom ▷ z ≫
        j.inv ▷ z := by
      rw [whisker_exchange]; bicategory
    _ = (α_ f' y s).hom ≫ f' ◁ nq.inv ≫ (α_ f' q z).inv ≫ (e.hom ▷ q ≫ f ◁ (i.inv ≫ i.hom)) ▷ z ≫
        θ.hom ▷ z ≫ j.inv ▷ z := by
      rw [Iso.inv_hom_id]; bicategory
    _ = (α_ f' y s).hom ≫ f' ◁ nq.inv ≫ (α_ f' q z).inv ≫
        ((e.hom ▷ q ≫ f ◁ i.inv) ≫ f ◁ i.hom) ▷ z ≫ θ.hom ▷ z ≫ j.inv ▷ z := by
      bicategory
    _ = _ := by
      rw [← whisker_exchange]; bicategory

end Slides

section Prod

variable {B : Type u} [Bicategory.{w, v} B] {C : Type u₁} [Bicategory.{w₁, v₁} C]

/-- The composite of triangles in a product is formed in each factor. -/
theorem triComp_prod {a b c t : B} {a' b' c' t' : C} {f : a ⟶ b} {g : b ⟶ c} {p : a ⟶ t}
    {q : b ⟶ t} {r : c ⟶ t} {f' : a' ⟶ b'} {g' : b' ⟶ c'} {p' : a' ⟶ t'} {q' : b' ⟶ t'}
    {r' : c' ⟶ t'}
    (φ : f ≫ q ≅ p) (ψ : g ≫ r ≅ q) (φ' : f' ≫ q' ≅ p') (ψ' : g' ≫ r' ≅ q') :
    triComp (f := f ×ₘ f') (g := g ×ₘ g') (p := p ×ₘ p') (q := q ×ₘ q') (r := r ×ₘ r')
      (Iso.prod φ φ') (Iso.prod ψ ψ') = Iso.prod (triComp φ ψ) (triComp φ' ψ') := rfl

/-- A triangle of a product followed by a 1-cell, in each factor. -/
theorem triPost_prod {a b s t : B} {a' b' s' t' : C} {f : a ⟶ b} {p : a ⟶ t} {q : b ⟶ t}
    {f' : a' ⟶ b'} {p' : a' ⟶ t'} {q' : b' ⟶ t'} (φ : f ≫ q ≅ p) (φ' : f' ≫ q' ≅ p') (k : t ⟶ s)
    (k' : t' ⟶ s') :
    triPost (f := f ×ₘ f') (p := p ×ₘ p') (q := q ×ₘ q') (Iso.prod φ φ') (k ×ₘ k') =
      Iso.prod (triPost φ k) (triPost φ' k') := rfl

/-- A pair of 2-cells respects pairs of triangles if each 2-cell respects its triangles. -/
theorem respects_prod {a b t : B} {a' b' t' : C} {f g : a ⟶ b} {p : a ⟶ t} {q : b ⟶ t}
    {f' g' : a' ⟶ b'} {p' : a' ⟶ t'} {q' : b' ⟶ t'} {φ : f ≫ q ≅ p} {ψ : g ≫ q ≅ p}
    {φ' : f' ≫ q' ≅ p'} {ψ' : g' ≫ q' ≅ p'} {σ : f ⟶ g} {σ' : f' ⟶ g'}
    (h : Respects φ ψ σ) (h' : Respects φ' ψ' σ') :
    Respects (f := f ×ₘ f') (g := g ×ₘ g') (p := p ×ₘ p') (q := q ×ₘ q')
      (Iso.prod φ φ') (Iso.prod ψ ψ') (σ ×ₘ σ') := Prod.ext h h'

end Prod

section Image

variable {B : Type u} [Bicategory.{w, v} B] {C : Type u₁} [Bicategory.{w₁, v₁} C] (F : B ⥤ᵖ C)
  {a b c d e t s : B}

/-- The image of a triangle. -/
def mapTri {f : a ⟶ b} {p : a ⟶ t} {q : b ⟶ t} (φ : f ≫ q ≅ p) : F.map f ≫ F.map q ≅ F.map p :=
  (F.mapComp f q).symm ≪≫ F.map₂Iso φ

/-- The image of a triangle followed by a 1-cell. -/
theorem carries_mapTri_triPost {f : a ⟶ b} {p : a ⟶ t} {q : b ⟶ t} (φ : f ≫ q ≅ p) (k : t ⟶ s) :
    Carries (mapTri F (triPost φ k)) (triPost (mapTri F φ) (F.map k)) (F.mapComp q k)
      (F.mapComp p k) := by
  simp only [Carries, mapTri, triPost, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp, Category.assoc, comp_whiskerRight,
    Pseudofunctor.map₂_whisker_right, Iso.inv_hom_id, Category.comp_id]
  rw [← cancel_epi (F.mapComp f (q ≫ k)).hom, F.mapComp_assoc_right_hom_assoc,
    Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc]

/-- The image of a square read as a triangle. -/
theorem carries_mapTri_symm {f : a ⟶ b} {p : a ⟶ t} {q : b ⟶ s} {r : t ⟶ s} (n : p ≫ r ≅ f ≫ q) :
    Carries (mapTri F n.symm) (F.mapSquare n).symm (Iso.refl _) (F.mapComp p r) := by
  simp only [Carries, mapTri, Pseudofunctor.mapSquare, Iso.refl_hom, Iso.trans_hom, Iso.symm_hom,
    Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv,
    Bicategory.whiskerLeft_id, Category.id_comp, Category.assoc]

/-- The image of a 2-cell with the shape of a pentagonator. -/
def mapPent {x₁ : a ⟶ b} {x₂ : b ⟶ c} {x₃ : c ⟶ d} {y₁ : a ⟶ e} {y₂ : e ⟶ d}
    (σ : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂) : F.map x₁ ≫ F.map x₂ ≫ F.map x₃ ≅ F.map y₁ ≫ F.map y₂ :=
  whiskerLeftIso (F.map x₁) (F.mapComp x₂ x₃).symm ≪≫ (F.mapComp x₁ (x₂ ≫ x₃)).symm ≪≫
    F.map₂Iso σ ≪≫ F.mapComp y₁ y₂

/-- The image of the composite of two triangles. -/
theorem mapTri_triComp {f : a ⟶ b} {g : b ⟶ c} {p : a ⟶ t} {q : b ⟶ t} {r : c ⟶ t}
    (φ : f ≫ q ≅ p) (ψ : g ≫ r ≅ q) :
    Respects (mapTri F (triComp φ ψ)) (triComp (mapTri F φ) (mapTri F ψ)) (F.mapComp f g).hom := by
  simp only [Respects, mapTri, triComp, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp, Category.assoc, Bicategory.whiskerLeft_comp,
    Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_associator, Iso.inv_hom_id_assoc]

/-- Inverse 2-cells carry the second triangle back to the first. -/
theorem Slides.symm {a b t : B} {f f' : a ⟶ b} {p p' : a ⟶ t} {q q' : b ⟶ t} {φ : f ≫ q ≅ p}
    {φ' : f' ≫ q' ≅ p'} {e : f ≅ f'} {i : q ≅ q'} {j : p ≅ p'} (h : Slides φ φ' e i j) :
    Slides φ' φ e.symm i.symm j.symm := by
  unfold Slides at *
  rw [← cancel_mono j.hom]
  simp only [Iso.symm_hom, Category.assoc, ← h, Iso.inv_hom_id, Category.comp_id]
  rw [← whisker_exchange_assoc, inv_hom_whiskerRight_assoc, whiskerLeft_inv_hom_assoc]

/-- Identities carry a triangle to itself. -/
theorem Slides.refl {a b t : B} {f : a ⟶ b} {p : a ⟶ t} {q : b ⟶ t} (φ : f ≫ q ≅ p) :
    Slides φ φ (Iso.refl f) (Iso.refl q) (Iso.refl p) := by
  simp [Slides]

/-- A homomorphism preserves replaced triangles. -/
theorem Slides.map {a b t : B} {f f' : a ⟶ b} {p p' : a ⟶ t} {q q' : b ⟶ t} {φ : f ≫ q ≅ p}
    {φ' : f' ≫ q' ≅ p'} {e : f ≅ f'} {i : q ≅ q'} {j : p ≅ p'} (h : Slides φ φ' e i j) :
    Slides (mapTri F φ) (mapTri F φ') (F.map₂Iso e) (F.map₂Iso i) (F.map₂Iso j) := by
  unfold Slides at *
  simp only [mapTri, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Category.assoc,
    ← F.map₂_comp, ← h]
  simp [Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_whisker_right]

/-- The unit constraint carries the image of the unit triangle to the unit triangle. -/
theorem slides_mapId (a : B) :
    Slides (mapTri F (λ_ (𝟙 a))) (λ_ (𝟙 (F.obj a))) (F.mapId a) (F.mapId a) (F.mapId a) := by
  simp only [Slides, mapTri, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom,
    Pseudofunctor.map₂_left_unitor]
  simp

variable {F}

/-- A homomorphism preserves 2-cells that respect triangles. -/
theorem Respects.map {f g : a ⟶ b} {p : a ⟶ t} {q : b ⟶ t} {φ : f ≫ q ≅ p} {ψ : g ≫ q ≅ p}
    {σ : f ⟶ g} (h : Respects φ ψ σ) : Respects (mapTri F φ) (mapTri F ψ) (F.map₂ σ) := by
  unfold Respects at *
  simp [mapTri, ← h, Pseudofunctor.map₂_whisker_right]

/-- What remains of `Respects` under a homomorphism. -/
theorem Respects.map₂_eq {f g : a ⟶ b} {p : a ⟶ t} {q : b ⟶ t} {φ : f ≫ q ≅ p} {ψ : g ≫ q ≅ p}
    {σ : f ⟶ g} (h : Respects (mapTri F φ) (mapTri F ψ) (F.map₂ σ)) :
    F.map₂ (σ ▷ q ≫ ψ.hom) = F.map₂ φ.hom := by
  unfold Respects at h
  rw [← cancel_epi (F.mapComp f q).inv]
  simpa [mapTri, Pseudofunctor.map₂_whisker_right] using h

/-- The image of a pentagon respects the images of triangles if and only if the image of the
2-cell respects the images of their composites. -/
theorem respects_mapPent_iff {x₁ : a ⟶ b} {x₂ : b ⟶ c} {x₃ : c ⟶ d} {y₁ : a ⟶ e} {y₂ : e ⟶ d}
    {σ : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂} {p₁ : a ⟶ t} {p₂ : b ⟶ t} {p₃ : c ⟶ t} {p₄ : d ⟶ t} {p₅ : e ⟶ t}
    {φ₁ : x₁ ≫ p₂ ≅ p₁} {φ₂ : x₂ ≫ p₃ ≅ p₂} {φ₃ : x₃ ≫ p₄ ≅ p₃} {ψ₁ : y₁ ≫ p₅ ≅ p₁}
    {ψ₂ : y₂ ≫ p₄ ≅ p₅} :
    Respects (triComp (mapTri F φ₁) (triComp (mapTri F φ₂) (mapTri F φ₃)))
        (triComp (mapTri F ψ₁) (mapTri F ψ₂)) (mapPent F σ).hom ↔
      Respects (mapTri F (triComp φ₁ (triComp φ₂ φ₃))) (mapTri F (triComp ψ₁ ψ₂))
        (F.map₂ σ.hom) := by
  have h₁ := (mapTri_triComp F φ₁ (triComp φ₂ φ₃)).comp
    ((mapTri_triComp F φ₂ φ₃).whiskerLeft (mapTri F φ₁))
  have h₂ := mapTri_triComp F ψ₁ ψ₂
  have e : (F.mapComp x₁ (x₂ ≫ x₃)).hom ≫ F.map x₁ ◁ (F.mapComp x₂ x₃).hom ≫ (mapPent F σ).hom =
      F.map₂ σ.hom ≫ (F.mapComp y₁ y₂).hom := by
    simp [mapPent]
  constructor
  · intro h
    refine Respects.of_comp_right h₂ ?_
    rw [← e, ← Category.assoc]
    exact h₁.comp h
  · intro h
    refine Respects.of_comp_left h₁ ?_
    rw [Category.assoc, e]
    exact h.comp h₂

end Image

section Naturality

variable {B : Type u} [Bicategory.{w, v} B] {C : Type u₁} [Bicategory.{w₁, v₁} C] {F G : B ⥤ᵖ C}
  {a b c : B}

open scoped Pseudofunctor.StrongTrans in
/-- The naturality cells of a transformation respect the images of a triangle. -/
theorem respects_naturality (η : F ⟶ G) {f : a ⟶ b} {p : a ⟶ c} {q : b ⟶ c} (θ : f ≫ q ≅ p) :
    Respects (triComp (triPost (mapTri F θ) (η.app c)) (η.naturality q).symm)
      (triComp (η.naturality p).symm (mapTri G θ)) (η.naturality f).hom := by
  have h₁ := η.naturality_naturality θ.hom
  have h₂ := η.naturality_comp f q
  simp only [Respects, triComp, triPost, mapTri, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Bicategory.whiskerLeft_comp,
    comp_whiskerRight, Category.assoc]
  have e : η.app a ◁ G.map₂ θ.hom ≫ (η.naturality p).inv =
      (η.naturality (f ≫ q)).inv ≫ F.map₂ θ.hom ▷ η.app c := by
    rw [Iso.eq_inv_comp, ← reassoc_of% h₁, Iso.hom_inv_id, Category.comp_id]
  rw [e, ← cancel_epi ((F.mapComp f q).hom ▷ η.app c ≫ (α_ _ _ _).hom ≫
    F.map f ◁ (η.naturality q).hom ≫ (α_ _ _ _).inv)]
  simp only [Category.assoc, ← reassoc_of% h₂, Iso.inv_hom_id_assoc, whiskerLeft_hom_inv_assoc,
    Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc]

end Naturality

end Checks.MonoidalBicategory
