import Canon.HigherFusion.FusionTwo.SyllepticCentre.Unit
import Canon.Lemmas.Bicategory.InverseSquare

/-!
# Triangles over an object as 1-cells of a slice

The 1-cells to an object `t` of a bicategory are the objects of a slice bicategory, in which a
triangle `f ≫ q ≅ p` is a 1-cell from `p` to `q`, and a 2-cell that respects two triangles a 2-cell.
So a pasting of 2-cells that respect triangles respects them too, whatever its shape: it is the
image of the same pasting in the slice.

## Main definitions

* `Slice`: the slice bicategory.
* `sliceEquiv`: an equivalence and a triangle give an equivalence of the slice.
* `overEdge`: a square over an edge, read as a triangle.
-/

universe w v u

open CategoryTheory Bicategory Checks.MonoidalBicategory

namespace Supplements.UnitCentre

variable {B : Type u} [Bicategory.{w, v} B] {a b c d e s s' t : B}

section Coherence

variable {f : a ⟶ b} {g : b ⟶ c} {h : c ⟶ d} {p : a ⟶ t} {q : b ⟶ t} {r : c ⟶ t} {z : d ⟶ t}

/-- The associator respects composite triangles. -/
theorem respects_associator (φ : f ≫ q ≅ p) (ψ : g ≫ r ≅ q) (χ : h ≫ z ≅ r) :
    Respects (triComp (triComp φ ψ) χ) (triComp φ (triComp ψ χ)) (α_ f g h).hom := by
  simp only [Respects, triComp, Iso.trans_hom, whiskerLeftIso_hom]
  bicategory

/-- The left unitor respects triangles. -/
theorem respects_leftUnitor (φ : f ≫ q ≅ p) : Respects (triComp (λ_ p) φ) φ (λ_ f).hom := by
  simp [Respects, triComp]

/-- The right unitor respects triangles. -/
theorem respects_rightUnitor (φ : f ≫ q ≅ p) : Respects (triComp φ (λ_ q)) φ (ρ_ f).hom := by
  simp [Respects, triComp]

/-- The left unitor followed by a 1-cell is the left unitor. -/
theorem triPost_leftUnitor (q : a ⟶ t) (h : t ⟶ s) : triPost (λ_ q) h = λ_ (q ≫ h) := by
  ext
  simp [triPost]

end Coherence

/-- An object of the slice over `t`: a 1-cell to `t`. -/
structure Slice (t : B) where
  /-- The source of the 1-cell. -/
  dom : B
  /-- The 1-cell. -/
  hom : dom ⟶ t

namespace Slice

/-- A 1-cell of the slice: an invertible triangle over `t`. -/
structure Hom (X Y : Slice t) where
  /-- The edge opposite to `t`. -/
  map : X.dom ⟶ Y.dom
  /-- The triangle. -/
  tri : map ≫ Y.hom ≅ X.hom

/-- A 2-cell of the slice: a 2-cell that respects the triangles. -/
@[ext]
structure Hom₂ {X Y : Slice t} (F G : Hom X Y) where
  /-- The 2-cell. -/
  cell : F.map ⟶ G.map
  /-- It respects the triangles. -/
  respects : Respects F.tri G.tri cell

instance : CategoryStruct (Slice t) where
  Hom := Hom
  id X := ⟨𝟙 X.dom, λ_ X.hom⟩
  comp F G := ⟨F.map ≫ G.map, triComp F.tri G.tri⟩

instance (X Y : Slice t) : Category (X ⟶ Y) where
  Hom := Hom₂
  id F := ⟨𝟙 F.map, Respects.refl F.tri⟩
  comp η θ := ⟨η.cell ≫ θ.cell, η.respects.comp θ.respects⟩
  id_comp η := Hom₂.ext (Category.id_comp η.cell)
  comp_id η := Hom₂.ext (Category.comp_id η.cell)
  assoc η θ ι := Hom₂.ext (Category.assoc η.cell θ.cell ι.cell)

/-- An invertible 2-cell that respects triangles is an invertible 2-cell of the slice. -/
def isoMk {X Y : Slice t} {F G : X ⟶ Y} (σ : Hom.map F ≅ Hom.map G)
    (h : Respects (Hom.tri F) (Hom.tri G) σ.hom) : F ≅ G where
  hom := Hom₂.mk σ.hom h
  inv := Hom₂.mk σ.inv h.inverse
  hom_inv_id := Hom₂.ext σ.hom_inv_id
  inv_hom_id := Hom₂.ext σ.inv_hom_id

instance : Bicategory (Slice t) where
  whiskerLeft F G H η := Hom₂.mk (F := F ≫ G) (G := F ≫ H) (Hom.map F ◁ Hom₂.cell η)
    ((Hom₂.respects η).whiskerLeft (Hom.tri F))
  whiskerRight {_ _ _} F G η H := Hom₂.mk (F := F ≫ H) (G := G ≫ H) (Hom₂.cell η ▷ Hom.map H)
    ((Hom₂.respects η).whiskerRight (Hom.tri H))
  associator F G H := isoMk (F := (F ≫ G) ≫ H) (G := F ≫ G ≫ H) (α_ _ _ _)
    (respects_associator (Hom.tri F) (Hom.tri G) (Hom.tri H))
  leftUnitor F := isoMk (F := 𝟙 _ ≫ F) (λ_ _) (respects_leftUnitor (Hom.tri F))
  rightUnitor F := isoMk (F := F ≫ 𝟙 _) (ρ_ _) (respects_rightUnitor (Hom.tri F))
  whiskerLeft_id F G := Hom₂.ext (whiskerLeft_id (Hom.map F) (Hom.map G))
  whiskerLeft_comp F _ _ _ η θ :=
    Hom₂.ext (whiskerLeft_comp (Hom.map F) (Hom₂.cell η) (Hom₂.cell θ))
  id_whiskerLeft η := Hom₂.ext (id_whiskerLeft (Hom₂.cell η))
  comp_whiskerLeft F G _ _ η := Hom₂.ext (comp_whiskerLeft (Hom.map F) (Hom.map G) (Hom₂.cell η))
  id_whiskerRight F G := Hom₂.ext (id_whiskerRight (Hom.map F) (Hom.map G))
  comp_whiskerRight η θ H := Hom₂.ext (comp_whiskerRight (Hom₂.cell η) (Hom₂.cell θ) (Hom.map H))
  whiskerRight_id η := Hom₂.ext (whiskerRight_id (Hom₂.cell η))
  whiskerRight_comp η G H := Hom₂.ext (whiskerRight_comp (Hom₂.cell η) (Hom.map G) (Hom.map H))
  whisker_assoc F _ _ η H := Hom₂.ext (whisker_assoc (Hom.map F) (Hom₂.cell η) (Hom.map H))
  whisker_exchange η θ := Hom₂.ext (whisker_exchange (Hom₂.cell η) (Hom₂.cell θ))
  pentagon F G H K := Hom₂.ext (pentagon (Hom.map F) (Hom.map G) (Hom.map H) (Hom.map K))
  triangle F G := Hom₂.ext (triangle (Hom.map F) (Hom.map G))

end Slice

section Cells

/-- A triangle as a 1-cell of the slice. -/
def edge {p : a ⟶ t} {q : b ⟶ t} {f : a ⟶ b} (φ : f ≫ q ≅ p) : Slice.mk a p ⟶ Slice.mk b q :=
  Slice.Hom.mk f φ

variable {b' c' : B} {p : a ⟶ t} {q : b ⟶ t} {r : c ⟶ t} {z : d ⟶ t} {q' : b' ⟶ t} {r' : c' ⟶ t}
  {f : a ⟶ b} {g : b ⟶ c} {h : c ⟶ d} {f' : a ⟶ b'} {g' : b' ⟶ c'} {h' : c' ⟶ d}
  {φ₁ : f ≫ q ≅ p} {φ₂ : g ≫ r ≅ q} {φ₃ : h ≫ z ≅ r} {ψ₁ : f' ≫ q' ≅ p} {ψ₂ : g' ≫ r' ≅ q'}
  {ψ₃ : h' ≫ z ≅ r'}

/-- An invertible 2-cell between composites of two 1-cells, in the slice. -/
def iso₂₂ {k : b' ⟶ c} {ψ : k ≫ r ≅ q'} {σ : f ≫ g ≅ f' ≫ k}
    (H : Respects (triComp φ₁ φ₂) (triComp ψ₁ ψ) σ.hom) :
    edge φ₁ ≫ edge φ₂ ≅ edge ψ₁ ≫ edge ψ :=
  Slice.isoMk σ H

/-- An invertible 2-cell from a composite of three 1-cells to one of two, in the slice. -/
def iso₃₂ {k : b' ⟶ d} {ψ : k ≫ z ≅ q'} {σ : f ≫ g ≫ h ≅ f' ≫ k}
    (H : Respects (triComp φ₁ (triComp φ₂ φ₃)) (triComp ψ₁ ψ) σ.hom) :
    edge φ₁ ≫ edge φ₂ ≫ edge φ₃ ≅ edge ψ₁ ≫ edge ψ :=
  Slice.isoMk σ H

/-- A 2-cell between composites of two 1-cells, in the slice. -/
def cell₂₂ {k : b' ⟶ c} {ψ : k ≫ r ≅ q'} {σ : f ≫ g ⟶ f' ≫ k}
    (H : Respects (triComp φ₁ φ₂) (triComp ψ₁ ψ) σ) :
    edge φ₁ ≫ edge φ₂ ⟶ edge ψ₁ ≫ edge ψ :=
  Slice.Hom₂.mk σ H

/-- A 2-cell from a composite of two 1-cells to one of three, in the slice. -/
def cell₂₃ {k : b ⟶ d} {φ : k ≫ z ≅ q} {σ : f ≫ k ⟶ f' ≫ g' ≫ h'}
    (H : Respects (triComp φ₁ φ) (triComp ψ₁ (triComp ψ₂ ψ₃)) σ) :
    edge φ₁ ≫ edge φ ⟶ edge ψ₁ ≫ edge ψ₂ ≫ edge ψ₃ :=
  Slice.Hom₂.mk σ H

/-- The same with the three bracketed to the left. -/
def cell₂₃' {k : b ⟶ d} {φ : k ≫ z ≅ q} {σ : f ≫ k ⟶ (f' ≫ g') ≫ h'}
    (H : Respects (triComp φ₁ φ) (triComp (triComp ψ₁ ψ₂) ψ₃) σ) :
    edge φ₁ ≫ edge φ ⟶ (edge ψ₁ ≫ edge ψ₂) ≫ edge ψ₃ :=
  Slice.Hom₂.mk σ H

/-- A 2-cell from a composite of three 1-cells to one of two, in the slice. -/
def cell₃₂ {k : b' ⟶ d} {ψ : k ≫ z ≅ q'} {σ : f ≫ g ≫ h ⟶ f' ≫ k}
    (H : Respects (triComp φ₁ (triComp φ₂ φ₃)) (triComp ψ₁ ψ) σ) :
    edge φ₁ ≫ edge φ₂ ≫ edge φ₃ ⟶ edge ψ₁ ≫ edge ψ :=
  Slice.Hom₂.mk σ H

/-- A 2-cell between composites of three 1-cells, in the slice. -/
def cell₃₃ {σ : f ≫ g ≫ h ⟶ f' ≫ g' ≫ h'}
    (H : Respects (triComp φ₁ (triComp φ₂ φ₃)) (triComp ψ₁ (triComp ψ₂ ψ₃)) σ) :
    edge φ₁ ≫ edge φ₂ ≫ edge φ₃ ⟶ edge ψ₁ ≫ edge ψ₂ ≫ edge ψ₃ :=
  Slice.Hom₂.mk σ H

/-- A 2-cell from an identity to a composite, in the slice. -/
def cell₀₂ {k : b ⟶ a} {ψ : k ≫ p ≅ q} {σ : 𝟙 a ⟶ f ≫ k}
    (H : Respects (λ_ p) (triComp φ₁ ψ) σ) : 𝟙 (Slice.mk a p) ⟶ edge φ₁ ≫ edge ψ :=
  Slice.Hom₂.mk σ H

/-- A 2-cell from a composite to an identity, in the slice. -/
def cell₂₀ {k : b ⟶ a} {ψ : k ≫ p ≅ q} {σ : f ≫ k ⟶ 𝟙 a}
    (H : Respects (triComp φ₁ ψ) (λ_ p) σ) : edge φ₁ ≫ edge ψ ⟶ 𝟙 (Slice.mk a p) :=
  Slice.Hom₂.mk σ H

end Cells

section Inverse

variable (E : a ≌ b) {p : a ⟶ t} {q : b ⟶ t} (φ : E.hom ≫ q ≅ p)

/-- The counit respects the two triangles. -/
theorem respects_counit : Respects (triComp (invTri E φ) φ) (λ_ q) E.counit.hom := by
  simp [Respects, triComp, invTri]

/-- The unit respects the two triangles. -/
theorem respects_unit : Respects (λ_ p) (triComp φ (invTri E φ)) E.unit.hom := by
  have h := E.left_triangle_hom
  unfold Respects
  simp only [triComp, invTri, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom,
    whiskerRightIso_hom, Bicategory.whiskerLeft_comp, Category.assoc]
  calc
    _ = 𝟙 _ ⊗≫ (E.unit.hom ▷ p ≫ (E.hom ≫ E.inv) ◁ φ.inv) ⊗≫ E.hom ◁ E.counit.hom ▷ q ⊗≫
        φ.hom := by bicategory
    _ = 𝟙 _ ⊗≫ φ.inv ⊗≫ (E.unit.hom ▷ E.hom ⊗≫ E.hom ◁ E.counit.hom) ▷ q ⊗≫ φ.hom := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (φ.inv ≫ φ.hom) := by
      rw [show E.unit.hom ▷ E.hom ⊗≫ E.hom ◁ E.counit.hom = _ from h]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- An equivalence of the slice. -/
def sliceEquiv : Slice.mk a p ≌ Slice.mk b q where
  hom := edge φ
  inv := edge (invTri E φ)
  unit := Slice.isoMk (F := 𝟙 _) (G := edge φ ≫ edge (invTri E φ)) E.unit (respects_unit E φ)
  counit := Slice.isoMk (F := edge (invTri E φ) ≫ edge φ) (G := 𝟙 _) E.counit
    (respects_counit E φ)
  left_triangle := Iso.ext (Slice.Hom₂.ext (congrArg Iso.hom E.left_triangle))

variable {E φ}

/-- The triangle at the inverse is the one that the counit respects. -/
theorem eq_invTri {ψ : E.inv ≫ p ≅ q} (h : Respects (triComp ψ φ) (λ_ q) E.counit.hom) :
    ψ = invTri E φ := by
  have h' := h.symm.trans (respects_counit E φ)
  ext
  rw [← cancel_epi (E.inv ◁ φ.hom), ← cancel_epi (α_ E.inv E.hom q).hom]
  simpa only [triComp, Iso.trans_hom, whiskerLeftIso_hom] using h'

/-- Whiskering with an equivalence on the left is injective. -/
theorem whiskerLeft_injective (E : a ≌ b) {x y : b ⟶ c} {θ θ' : x ⟶ y}
    (h : E.hom ◁ θ = E.hom ◁ θ') : θ = θ' :=
  SymBicatGeneral.whiskerLeft_injective_of_isEquivalence ⟨E.inv, ⟨E.unit⟩, ⟨E.counit⟩⟩ _ _ h

/-- The triangle at the inverse is the one that the unit respects. -/
theorem eq_invTri_of_unit {ψ : E.inv ≫ p ≅ q} (h : Respects (λ_ p) (triComp φ ψ) E.unit.hom) :
    ψ = invTri E φ := by
  have h' := h.trans (respects_unit E φ).symm
  ext
  refine whiskerLeft_injective E ?_
  rw [← cancel_mono φ.hom, ← cancel_epi (α_ E.hom E.inv p).hom, ← cancel_epi (E.unit.hom ▷ p)]
  simpa only [triComp, Iso.trans_hom, whiskerLeftIso_hom, Category.assoc] using h'

/-- The triangle at the inverse, followed by a 1-cell. -/
theorem invTri_triPost (E : a ≌ b) (φ : E.hom ≫ q ≅ p) (h : t ⟶ s) :
    triPost (invTri E φ) h = invTri E (triPost φ h) := by
  refine eq_invTri ?_
  have h₀ := (respects_counit E φ).post h
  rw [triPost_triComp] at h₀
  unfold Respects at *
  rw [← h₀]
  simp [triPost]

/-- The triangle at the inverse, with its sides replaced. -/
theorem carries_invTri {p' : a ⟶ t} {q' : b ⟶ t} {φ' : E.hom ≫ q' ≅ p'} {i : q ≅ q'} {j : p ≅ p'}
    (h : Carries φ φ' i j) : Carries (invTri E φ) (invTri E φ') j i := by
  unfold Carries at *
  have h' : j.hom ≫ φ'.inv = φ.inv ≫ E.hom ◁ i.hom := by
    rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]
  simp only [invTri, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, whiskerRightIso_hom,
    Category.assoc, ← Bicategory.whiskerLeft_comp_assoc, h']
  simp only [Bicategory.whiskerLeft_comp, Category.assoc, ← leftUnitor_naturality]
  rw [← whisker_exchange_assoc]
  simp

/-- A square with inverted ends respects the triangles at the inverses. -/
theorem respects_inverseSquare {p q : B} {E : a ≌ b} {E' : p ≌ q} {u : a ⟶ p} {v : b ⟶ q}
    {n : u ≫ E'.hom ≅ E.hom ≫ v} {Z : v ≫ E'.inv ≅ E.inv ≫ u}
    (hZ : IsInverseSquare E.unit E'.unit n Z) {ha : a ⟶ t} {hb : b ⟶ t} {hp : p ⟶ t} {hq : q ⟶ t}
    {φu : u ≫ hp ≅ ha} {φ' : E'.hom ≫ hq ≅ hp} {φ : E.hom ≫ hb ≅ ha} {φv : v ≫ hq ≅ hb}
    (hn : Respects (triComp φu φ') (triComp φ φv) n.hom) :
    Respects (triComp φv (invTri E' φ')) (triComp (invTri E φ) φu) Z.hom := by
  refine Respects.whiskerLeft_cancel φ (fun θ θ' h => whiskerLeft_injective E h) ?_
  rw [hZ.whiskerLeft_hom]
  exact Slice.Hom₂.respects (F := edge φ ≫ edge φv ≫ edge (invTri E' φ'))
    (G := edge φ ≫ edge (invTri E φ) ≫ edge φu)
    ((α_ _ _ _).inv ≫ (iso₂₂ hn).inv ▷ edge (invTri E' φ') ≫ (α_ _ _ _).hom ≫
      edge φu ◁ (sliceEquiv E' φ').unit.inv ≫ (idNat (edge φu)).hom ≫
      (sliceEquiv E φ).unit.hom ▷ edge φu ≫ (α_ _ _ _).hom)

end Inverse

section OverEdge

/-- A square over the edge `e`, with a triangle at `e`, read as a triangle. -/
def overEdge {f : a ⟶ b} {p : a ⟶ s} {q : b ⟶ s'} {e : s ⟶ s'} {h : s ⟶ t} {h' : s' ⟶ t}
    (n : f ≫ q ≅ p ≫ e) (k : e ≫ h' ≅ h) : f ≫ q ≫ h' ≅ p ≫ h :=
  triPost n h' ≪≫ α_ p e h' ≪≫ whiskerLeftIso p k

variable {f f' : a ⟶ b} {g : b ⟶ c} {e : s ⟶ s'} {h : s ⟶ t} {h' : s' ⟶ t} (k : e ≫ h' ≅ h)

/-- A 2-cell that respects squares over an edge respects the triangles. -/
theorem respects_overEdge {p : a ⟶ s} {q : b ⟶ s'} {n : f ≫ q ≅ p ≫ e} {n' : f' ≫ q ≅ p ≫ e}
    {σ : f ⟶ f'} (H : Respects n n' σ) : Respects (overEdge n k) (overEdge n' k) σ := by
  have h₀ := H.post h'
  unfold Respects at *
  simp only [overEdge, Iso.trans_hom, ← h₀, Category.assoc]

/-- A triangle over the source of the edge, before a square over the edge. -/
theorem overEdge_triPost {p : a ⟶ s} {q : b ⟶ s} {r : c ⟶ s'} (φ : f ≫ q ≅ p)
    (n : g ≫ r ≅ q ≫ e) :
    overEdge (triComp (triPost φ e) n) k = triComp (triPost φ h) (overEdge n k) := by
  ext
  simp only [overEdge, triComp, triPost, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ f ◁ n.hom ▷ h' ⊗≫ (φ.hom ▷ (e ≫ h') ≫ p ◁ k.hom) := by bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- A triangle over the target of the edge, after a square over the edge. -/
theorem overEdge_triComp {p : a ⟶ s} {q : b ⟶ s'} {r : c ⟶ s'} (n : f ≫ q ≅ p ≫ e)
    (φ : g ≫ r ≅ q) :
    overEdge (triComp n φ) k = triComp (overEdge n k) (triPost φ h') := by
  ext
  simp only [overEdge, triComp, triPost, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  bicategory

variable {a' b' c' : B}

/-- Two squares side by side over two edges. -/
theorem overEdge_pasteNat {x : a ⟶ b} {x' : a' ⟶ b'} {y : b ⟶ c} {y' : b' ⟶ c'} {u : a ⟶ a'}
    {v : b ⟶ b'} {w : c ⟶ c'} (n : u ≫ x' ≅ x ≫ v) (m : v ≫ y' ≅ y ≫ w) {p : a' ⟶ t} {q : b' ⟶ t}
    {r : c' ⟶ t} (k : x' ≫ q ≅ p) (l : y' ≫ r ≅ q) :
    overEdge (pasteNat n m).symm (triComp k l) =
      triComp (overEdge n.symm k) (overEdge m.symm l) := by
  ext
  simp only [overEdge, triComp, triPost, pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, whiskerLeftIso_inv]
  symm
  calc
    _ = 𝟙 _ ⊗≫ x ◁ m.inv ▷ r ⊗≫ ((x ≫ v) ◁ l.hom ≫ n.inv ▷ q) ⊗≫ u ◁ k.hom := by bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- A 2-cell over another one respects the triangles that squares over edges become. -/
theorem respects_of_squareComm {x y : a ⟶ b} {x' y' : a' ⟶ b'} {u : a ⟶ a'} {v : b ⟶ b'}
    {n : u ≫ x' ≅ x ≫ v} {m : u ≫ y' ≅ y ≫ v} {σ : x ⟶ y} {τ : x' ⟶ y'}
    (h : SquareComm n m σ τ) {p : a' ⟶ t} {q : b' ⟶ t} {k : x' ≫ q ≅ p} {l : y' ≫ q ≅ p}
    (H : Respects k l τ) : Respects (overEdge n.symm k) (overEdge m.symm l) σ := by
  unfold Respects SquareComm at *
  have h' : σ ▷ v ≫ m.inv = n.inv ≫ u ◁ τ := by
    rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]
  simp only [overEdge, triPost, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, ← H]
  calc
    _ = 𝟙 _ ⊗≫ (σ ▷ v ≫ m.inv) ▷ q ⊗≫ u ◁ l.hom := by bicategory
    _ = _ := by rw [h']; bicategory

/-- The triangle of a square with inverted ends. -/
theorem overEdge_inverse {p q : B} {E : a ≌ b} {E' : p ≌ q} {u : a ⟶ p} {v : b ⟶ q}
    {n : u ≫ E'.hom ≅ E.hom ≫ v} {Z : v ≫ E'.inv ≅ E.inv ≫ u}
    (hZ : IsInverseSquare E.unit E'.unit n Z) {h : p ⟶ t} {h' : q ⟶ t} (k : E'.hom ≫ h' ≅ h) :
    overEdge Z.symm (invTri E' k) = invTri E (overEdge n.symm k) := by
  refine eq_invTri_of_unit ?_
  have h₀ := respects_of_squareComm hZ (respects_unit E' k)
  rw [overEdge_pasteNat] at h₀
  unfold Respects at *
  rw [h₀]
  simp only [overEdge, triPost, idNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.trans_inv, Iso.symm_inv]
  bicategory

end OverEdge

end Supplements.UnitCentre
