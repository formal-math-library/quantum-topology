/-
Composites of 2-cells in a bicategory, for diagrams on a product.
-/
import Mathlib.CategoryTheory.EqToHom
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Composites of 2-cells for diagrams on a product

Equations between composites of 2-cells in a bicategory: those that make a diagram on a product of
simplicial sets a diagram of diagrams, and back.

* `ComparisonTheorems.TCPresentation.paste`: the composite 2-cell of a square between two triangles.
* `ComparisonTheorems.TCPresentation.conj`: a 2-cell for other representatives of the 1-cells.
-/

universe v w w'

open CategoryTheory Bicategory

namespace ComparisonTheorems.TCPresentation

variable {B : Type v} [Bicategory.{w, w'} B]

/-- The 2-cell on a triangle that is degenerate at its first edge, from the one at the vertex. -/
theorem eq_leftUnitor_of_assoc {a b : B} {i : a ⟶ a} (hi : i = 𝟙 a) {f : a ⟶ b} {ω : i ≫ i ≅ i}
    {α : i ≫ f ≅ f} (hω : ω.hom = eqToHom (by rw [hi]) ≫ (λ_ i).hom)
    (h : ω.hom ▷ f ≫ α.hom = (α_ i i f).hom ≫ i ◁ α.hom ≫ α.hom) :
    α.hom = eqToHom (by rw [hi]) ≫ (λ_ f).hom := by
  subst hi
  simp only [eqToHom_refl, Category.id_comp] at hω ⊢
  rw [← Category.assoc, cancel_mono, hω, ← Iso.inv_comp_eq] at h
  have h' : 𝟙 a ◁ α.hom = 𝟙 a ◁ (λ_ f).hom := by
    rw [← h]
    bicategory
  rwa [id_whiskerLeft, id_whiskerLeft, cancel_epi, cancel_mono] at h'

/-- The 2-cell on a triangle that is degenerate at its second edge, from the one at the vertex. -/
theorem eq_rightUnitor_of_assoc {a b : B} {i : b ⟶ b} (hi : i = 𝟙 b) {f : a ⟶ b} {ω : i ≫ i ≅ i}
    {α : f ≫ i ≅ f} (hω : ω.hom = eqToHom (by rw [hi]) ≫ (λ_ i).hom)
    (h : α.hom ▷ i ≫ α.hom = (α_ f i i).hom ≫ f ◁ ω.hom ≫ α.hom) :
    α.hom = eqToHom (by rw [hi]) ≫ (ρ_ f).hom := by
  subst hi
  simp only [eqToHom_refl, Category.id_comp] at hω ⊢
  rw [← Category.assoc, cancel_mono, hω] at h
  have h' : α.hom ▷ 𝟙 b = (ρ_ f).hom ▷ 𝟙 b := by
    rw [h]
    bicategory
  rwa [whiskerRight_id, whiskerRight_id, cancel_epi, cancel_mono] at h'

/-- The 2-cell of a transformation on a degenerate edge is made of unitors. -/
theorem eq_unitors_of_naturality {a b : B} {i : a ⟶ a} {j : b ⟶ b} (hi : i = 𝟙 a) (hj : j = 𝟙 b)
    {s : a ⟶ b}
    {ν : i ≫ s ≅ s ≫ j} {κ : i ≫ i ≅ i} (hκ : κ.hom = eqToHom (by rw [hi]) ≫ (λ_ i).hom)
    {κ' : j ≫ j ≅ j} (hκ' : κ'.hom = eqToHom (by rw [hj]) ≫ (λ_ j).hom)
    (h : κ.hom ▷ s ≫ ν.hom = (α_ _ _ _).hom ≫ i ◁ ν.hom ≫ (α_ _ _ _).inv ≫ ν.hom ▷ j ≫
      (α_ _ _ _).hom ≫ s ◁ κ'.hom) :
    ν.hom = eqToHom (by rw [hi]) ≫ (λ_ s).hom ≫ (ρ_ s).inv ≫ eqToHom (by rw [hj]) := by
  subst hi hj
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hκ hκ' ⊢
  rw [hκ, hκ'] at h
  have h' : ν.hom ≫ (ρ_ s).hom ≫ (λ_ s).inv ≫ ν.hom = ν.hom := by
    calc
      _ = 𝟙 _ ⊗≫ 𝟙 a ◁ ν.hom ⊗≫ ν.hom ▷ 𝟙 b ⊗≫ 𝟙 _ := by bicategory
      _ = (λ_ (𝟙 a ≫ s)).inv ≫ (α_ _ _ _).inv ≫ ((α_ _ _ _).hom ≫ 𝟙 a ◁ ν.hom ≫ (α_ _ _ _).inv ≫
            ν.hom ▷ 𝟙 b ≫ (α_ _ _ _).hom ≫ s ◁ (λ_ (𝟙 b)).hom) := by bicategory
      _ = _ := by
        rw [← h]
        bicategory
  have h'' : (ρ_ s).hom ≫ (λ_ s).inv ≫ ν.hom = 𝟙 _ := by
    rw [← cancel_epi ν.hom, h', Category.comp_id]
  rw [← Iso.inv_comp_eq, ← cancel_epi (ρ_ s).hom, h'', Iso.hom_inv_id]

/-- The two unitors of an identity agree. -/
theorem unitors_eq_eqToHom {a : B} {i p q : a ⟶ a} (hi : i = 𝟙 a) (hp : p = i ≫ 𝟙 a)
    (hq : 𝟙 a ≫ i = q) : eqToHom hp ≫ (ρ_ i).hom ≫ (λ_ i).inv ≫ eqToHom hq =
      eqToHom (by rw [hp, ← hq, hi]) := by
  subst hi hp hq
  simp

/-- The left unitor of an identity, for another name of it. -/
theorem eqToHom_leftUnitor_eqToHom {a : B} {i i' : a ⟶ a} (h : i' = i) {p : a ⟶ a} (hi : i = 𝟙 a)
    (hp : p = i ≫ i) :
    eqToHom hp ≫ (eqToHom (by rw [hi]) ≫ (λ_ i).hom) ≫ eqToHom h.symm =
      eqToHom (by rw [hp, h, hi]) ≫ (λ_ i').hom := by
  subst h hp hi
  simp

/-- The 2-cell on the square of an edge and a degenerate edge is the one of the identity. -/
theorem whisker_eqToHom_eq {a b : B} {i : a ⟶ a} {j : b ⟶ b} (hi : i = 𝟙 a) (hj : j = 𝟙 b)
    {f : a ⟶ b} {α : f ≫ j ≅ f} {β : i ≫ f ≅ f} (hα : α.hom = eqToHom (by rw [hj]) ≫ (ρ_ f).hom)
    (hβ : β.hom = eqToHom (by rw [hi]) ≫ (λ_ f).hom) :
    f ◁ eqToHom hj ≫ (ρ_ f).hom ≫ (λ_ f).inv = (α ≪≫ β.symm).hom ≫ eqToHom hi ▷ f := by
  subst hi hj
  obtain rfl : α = ρ_ f := Iso.ext (by simpa using hα)
  obtain rfl : β = λ_ f := Iso.ext (by simpa using hβ)
  simp

/-- Invertible 2-cells that agree up to equalities of 1-cells. -/
theorem iso_heq_of_hom_eq {a b : B} {f f' g g' : a ⟶ b} (hf : f = f') (hg : g = g') {α : f ≅ g}
    {α' : f' ≅ g'} (H : α.hom = eqToHom hf ≫ α'.hom ≫ eqToHom hg.symm) : α ≍ α' := by
  subst hf hg
  exact heq_of_eq (Iso.ext (by simpa using H))

/-- The 2-cells on the squares that are made of two triangles are compatible with the composition of
edges. -/
theorem naturality_comp_of_faces {xl yl zl xm ym zm : B} {e : xl ⟶ yl} {f : yl ⟶ zl} {g : xl ⟶ zl}
    {e' : xm ⟶ ym} {f' : ym ⟶ zm} {g' : xm ⟶ zm} {ax : xl ⟶ xm} {ay : yl ⟶ ym} {az : zl ⟶ zm}
    {de : xl ⟶ ym} {df : yl ⟶ zm} {dg : xl ⟶ zm} {t : e ≫ f ≅ g} {t' : e' ≫ f' ≅ g'}
    {Ae : e ≫ ay ≅ de} {Be : ax ≫ e' ≅ de} {Af : f ≫ az ≅ df} {Bf : ay ≫ f' ≅ df}
    {Ag : g ≫ az ≅ dg} {Bg : ax ≫ g' ≅ dg} {P : e ≫ df ≅ dg} {Q : de ≫ f' ≅ dg}
    (h₁ : t.hom ▷ az ≫ Ag.hom = (α_ _ _ _).hom ≫ e ◁ Af.hom ≫ P.hom)
    (h₂ : Ae.hom ▷ f' ≫ Q.hom = (α_ _ _ _).hom ≫ e ◁ Bf.hom ≫ P.hom)
    (h₃ : Be.hom ▷ f' ≫ Q.hom = (α_ _ _ _).hom ≫ ax ◁ t'.hom ≫ Bg.hom) :
    t.hom ▷ az ≫ (Ag ≪≫ Bg.symm).hom = (α_ _ _ _).hom ≫ e ◁ (Af ≪≫ Bf.symm).hom ≫
      (α_ _ _ _).inv ≫ (Ae ≪≫ Be.symm).hom ▷ f' ≫ (α_ _ _ _).hom ≫ ax ◁ t'.hom := by
  rw [← cancel_mono Bg.hom]
  simp only [Iso.trans_hom, Iso.symm_hom, comp_whiskerRight, whiskerLeft_comp, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, h₁, ← h₃, inv_hom_whiskerRight_assoc, h₂,
    Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc]

/-- The 2-cells on the squares that are made of two triangles are compatible with the 2-cells of the
second direction. -/
theorem modification_naturality_of_faces {xl yl xm ym xn yn : B} {e : xl ⟶ yl} {e' : xm ⟶ ym}
    {e'' : xn ⟶ yn} {ax : xl ⟶ xm} {bx : xm ⟶ xn} {cx : xl ⟶ xn} {ay : yl ⟶ ym} {by' : ym ⟶ yn}
    {cy : yl ⟶ yn} {da : xl ⟶ ym} {db : xm ⟶ yn} {dc : xl ⟶ yn} {Cx : ax ≫ bx ≅ cx}
    {Cy : ay ≫ by' ≅ cy} {Aa : e ≫ ay ≅ da} {Ba : ax ≫ e' ≅ da} {Ab : e' ≫ by' ≅ db}
    {Bb : bx ≫ e'' ≅ db} {Ac : e ≫ cy ≅ dc} {Bc : cx ≫ e'' ≅ dc} {R : da ≫ by' ≅ dc}
    {S : ax ≫ db ≅ dc}
    (h₁ : Aa.hom ▷ by' ≫ R.hom = (α_ _ _ _).hom ≫ e ◁ Cy.hom ≫ Ac.hom)
    (h₂ : Ba.hom ▷ by' ≫ R.hom = (α_ _ _ _).hom ≫ ax ◁ Ab.hom ≫ S.hom)
    (h₃ : Cx.hom ▷ e'' ≫ Bc.hom = (α_ _ _ _).hom ≫ ax ◁ Bb.hom ≫ S.hom) :
    e ◁ Cy.hom ≫ (Ac ≪≫ Bc.symm).hom = ((α_ _ _ _).inv ≫ (Aa ≪≫ Ba.symm).hom ▷ by' ≫
      (α_ _ _ _).hom ≫ ax ◁ (Ab ≪≫ Bb.symm).hom ≫ (α_ _ _ _).inv) ≫ Cx.hom ▷ e'' := by
  rw [← cancel_mono Bc.hom, ← cancel_epi (α_ _ _ _).hom]
  simp only [Iso.trans_hom, Iso.symm_hom, comp_whiskerRight, whiskerLeft_comp, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, h₃, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc,
    Iso.hom_inv_id_assoc, ← h₁]
  rw [← h₂]
  simp

/-- The composite 2-cell of a square between two triangles. -/
@[simps!]
def paste {a b c c' d e : B} (p : a ⟶ b) {q : b ⟶ c} {r : c ⟶ d} {r' : b ⟶ c'} {q' : c' ⟶ d}
    (σ : q ≫ r ≅ r' ≫ q') {u : a ⟶ c'} (τ : p ≫ r' ≅ u) {s : d ⟶ e} {v : c' ⟶ e} (κ : q' ≫ s ≅ v) :
    (p ≫ q) ≫ r ≫ s ≅ u ≫ v :=
  α_ p q (r ≫ s) ≪≫ whiskerLeftIso p ((α_ q r s).symm ≪≫ whiskerRightIso σ s ≪≫ α_ r' q' s) ≪≫
    (α_ p r' (q' ≫ s)).symm ≪≫ whiskerRightIso τ (q' ≫ s) ≪≫ whiskerLeftIso u κ

/-- The composite 2-cells of the squares of two tetrahedra are compatible. -/
theorem paste_assoc {ax bx cx dx yb yc yd zc zd wd : B} {ab : ax ⟶ bx} {bc : bx ⟶ cx}
    {cd : cx ⟶ dx} {ac : ax ⟶ cx} {bd : bx ⟶ dx} {ad : ax ⟶ dx} {bc' : yb ⟶ yc} {cd' : yc ⟶ yd}
    {bd' : yb ⟶ yd} {cd'' : zc ⟶ zd} {xy : bx ⟶ yb} {xy' : cx ⟶ yc} {yz' : yc ⟶ zc}
    {xz' : cx ⟶ zc} {xy'' : dx ⟶ yd} {yz'' : yd ⟶ zd} {zw'' : zd ⟶ wd} {xz'' : dx ⟶ zd}
    {yw'' : yd ⟶ wd} {xw'' : dx ⟶ wd}
    (σ₁ : xy ≫ bc' ≅ bc ≫ xy') (σ₂ : xy' ≫ cd' ≅ cd ≫ xy'') (σ₃ : yz' ≫ cd'' ≅ cd' ≫ yz'')
    (σ₄ : xz' ≫ cd'' ≅ cd ≫ xz'') (σ₅ : xy ≫ bd' ≅ bd ≫ xy'')
    (T₃ : ab ≫ bc ≅ ac) (T₁ : ac ≫ cd ≅ ad) (T₀ : bc ≫ cd ≅ bd) (T₂ : ab ≫ bd ≅ ad)
    (T₀' : bc' ≫ cd' ≅ bd') (t₃' : xy' ≫ yz' ≅ xz') (t₃ : xy'' ≫ yz'' ≅ xz'')
    (t₁ : xz'' ≫ zw'' ≅ xw'') (t₀ : yz'' ≫ zw'' ≅ yw'') (t₂ : xy'' ≫ yw'' ≅ xw'')
    (hK : t₃.hom ▷ zw'' ≫ t₁.hom = (α_ _ _ _).hom ≫ xy'' ◁ t₀.hom ≫ t₂.hom)
    (hL : T₃.hom ▷ cd ≫ T₁.hom = (α_ _ _ _).hom ≫ ab ◁ T₀.hom ≫ T₂.hom)
    (hn : t₃'.hom ▷ cd'' ≫ σ₄.hom = (α_ _ _ _).hom ≫ xy' ◁ σ₃.hom ≫ (α_ _ _ _).inv ≫
      σ₂.hom ▷ yz'' ≫ (α_ _ _ _).hom ≫ cd ◁ t₃.hom)
    (hm : xy ◁ T₀'.hom ≫ σ₅.hom = ((α_ _ _ _).inv ≫ σ₁.hom ▷ cd' ≫ (α_ _ _ _).hom ≫
      bc ◁ σ₂.hom ≫ (α_ _ _ _).inv) ≫ T₀.hom ▷ xy'') :
    (paste ab σ₁ T₃ t₃').hom ▷ (cd'' ≫ zw'') ≫ (paste ac σ₄ T₁ t₁).hom =
      (α_ _ _ _).hom ≫ (ab ≫ xy) ◁ (paste bc' σ₃ T₀' t₀).hom ≫ (paste ab σ₅ T₂ t₂).hom := by
  simp only [paste_hom]
  calc
    _ = 𝟙 _ ⊗≫ ab ◁ σ₁.hom ▷ (yz' ≫ cd'' ≫ zw'') ⊗≫ T₃.hom ▷ (xy' ≫ yz' ≫ cd'' ≫ zw'') ⊗≫
          ac ◁ (t₃'.hom ▷ cd'' ≫ σ₄.hom) ▷ zw'' ⊗≫ T₁.hom ▷ (xz'' ≫ zw'') ⊗≫
            ad ◁ t₁.hom ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ ab ◁ σ₁.hom ▷ (yz' ≫ cd'' ≫ zw'') ⊗≫ T₃.hom ▷ (xy' ≫ yz' ≫ cd'' ≫ zw'') ⊗≫
          ac ◁ xy' ◁ σ₃.hom ▷ zw'' ⊗≫ ac ◁ σ₂.hom ▷ (yz'' ≫ zw'') ⊗≫
            ((ac ≫ cd) ◁ (t₃.hom ▷ zw'') ≫ T₁.hom ▷ (xz'' ≫ zw'')) ⊗≫
              ad ◁ t₁.hom ⊗≫ 𝟙 _ := by
      rw [hn]
      bicategory
    _ = 𝟙 _ ⊗≫ ab ◁ σ₁.hom ▷ (yz' ≫ cd'' ≫ zw'') ⊗≫
          (T₃.hom ▷ (xy' ≫ yz' ≫ cd'') ≫ ac ◁ (xy' ◁ σ₃.hom)) ▷ zw'' ⊗≫
            ac ◁ σ₂.hom ▷ (yz'' ≫ zw'') ⊗≫ T₁.hom ▷ (xy'' ≫ yz'' ≫ zw'') ⊗≫
              ad ◁ (t₃.hom ▷ zw'' ≫ t₁.hom) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      bicategory
    _ = 𝟙 _ ⊗≫ ab ◁ σ₁.hom ▷ (yz' ≫ cd'' ≫ zw'') ⊗≫
          (ab ≫ bc) ◁ (xy' ◁ σ₃.hom) ▷ zw'' ⊗≫
            (T₃.hom ▷ (xy' ≫ cd') ≫ ac ◁ σ₂.hom) ▷ (yz'' ≫ zw'') ⊗≫
              T₁.hom ▷ (xy'' ≫ yz'' ≫ zw'') ⊗≫ ad ◁ (xy'' ◁ t₀.hom ≫ t₂.hom) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, hK]
      bicategory
    _ = 𝟙 _ ⊗≫ ab ◁ σ₁.hom ▷ (yz' ≫ cd'' ≫ zw'') ⊗≫
          (ab ≫ bc) ◁ (xy' ◁ σ₃.hom) ▷ zw'' ⊗≫ (ab ≫ bc) ◁ σ₂.hom ▷ (yz'' ≫ zw'') ⊗≫
            (T₃.hom ▷ cd ≫ T₁.hom) ▷ (xy'' ≫ yz'' ≫ zw'') ⊗≫
              ad ◁ (xy'' ◁ t₀.hom ≫ t₂.hom) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      bicategory
    _ = 𝟙 _ ⊗≫ ab ◁ (σ₁.hom ▷ (yz' ≫ cd'') ≫ (bc ≫ xy') ◁ σ₃.hom) ▷ zw'' ⊗≫
          ab ◁ bc ◁ σ₂.hom ▷ (yz'' ≫ zw'') ⊗≫ ab ◁ T₀.hom ▷ (xy'' ≫ yz'' ≫ zw'') ⊗≫
            (T₂.hom ▷ (xy'' ≫ yz'' ≫ zw'') ≫ ad ◁ (xy'' ◁ t₀.hom)) ⊗≫ ad ◁ t₂.hom ⊗≫ 𝟙 _ := by
      rw [hL]
      bicategory
    _ = 𝟙 _ ⊗≫ ab ◁ xy ◁ bc' ◁ σ₃.hom ▷ zw'' ⊗≫
          ab ◁ ((α_ _ _ _).inv ≫ σ₁.hom ▷ cd' ≫ (α_ _ _ _).hom ≫ bc ◁ σ₂.hom ≫ (α_ _ _ _).inv ≫
            T₀.hom ▷ xy'') ▷ (yz'' ≫ zw'') ⊗≫
              (ab ≫ bd) ◁ (xy'' ◁ t₀.hom) ⊗≫ T₂.hom ▷ (xy'' ≫ yw'') ⊗≫ ad ◁ t₂.hom ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, ← whisker_exchange]
      bicategory
    _ = 𝟙 _ ⊗≫ ab ◁ xy ◁ bc' ◁ σ₃.hom ▷ zw'' ⊗≫ ab ◁ xy ◁ T₀'.hom ▷ (yz'' ≫ zw'') ⊗≫
          ab ◁ (σ₅.hom ▷ (yz'' ≫ zw'') ≫ (bd ≫ xy'') ◁ t₀.hom) ⊗≫ T₂.hom ▷ (xy'' ≫ yw'') ⊗≫
            ad ◁ t₂.hom ⊗≫ 𝟙 _ := by
      have hm' : (α_ _ _ _).inv ≫ σ₁.hom ▷ cd' ≫ (α_ _ _ _).hom ≫ bc ◁ σ₂.hom ≫ (α_ _ _ _).inv ≫
          T₀.hom ▷ xy'' = xy ◁ T₀'.hom ≫ σ₅.hom := by
        rw [hm]
        simp only [Category.assoc]
      rw [hm']
      bicategory
    _ = _ := by
      rw [← whisker_exchange]
      bicategory

/-- A 2-cell from a composite, for other representatives of the 1-cells. -/
@[simps!]
def conj {a b c : B} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : a ⟶ c} (γ₁ : f ≅ f') (γ₂ : g ≅ g')
    (γ₃ : h ≅ h') (α : f ≫ g ≅ h) : f' ≫ g' ≅ h' :=
  whiskerRightIso γ₁.symm g' ≪≫ whiskerLeftIso f γ₂.symm ≪≫ α ≪≫ γ₃

/-- The equation of a tetrahedron holds for other representatives of the 1-cells. -/
theorem conj_assoc {a b c d : B} {ab ab' : a ⟶ b} {bc bc' : b ⟶ c} {cd cd' : c ⟶ d} {ac ac' : a ⟶ c}
    {bd bd' : b ⟶ d} {ad ad' : a ⟶ d} (γab : ab ≅ ab') (γbc : bc ≅ bc') (γcd : cd ≅ cd')
    (γac : ac ≅ ac') (γbd : bd ≅ bd') (γad : ad ≅ ad') {t₀ : bc ≫ cd ≅ bd} {t₁ : ac ≫ cd ≅ ad}
    {t₂ : ab ≫ bd ≅ ad} {t₃ : ab ≫ bc ≅ ac}
    (h : t₃.hom ▷ cd ≫ t₁.hom = (α_ _ _ _).hom ≫ ab ◁ t₀.hom ≫ t₂.hom) :
    (conj γab γbc γac t₃).hom ▷ cd' ≫ (conj γac γcd γad t₁).hom =
      (α_ _ _ _).hom ≫ ab' ◁ (conj γbc γcd γbd t₀).hom ≫ (conj γab γbd γad t₂).hom := by
  simp only [conj_hom, comp_whiskerRight, whiskerLeft_comp, Category.assoc,
    hom_inv_whiskerRight_assoc]
  rw [← whisker_exchange_assoc t₃.hom, reassoc_of% h]
  simp only [whisker_exchange_assoc, whiskerLeft_hom_inv_assoc]
  bicategory

/-- The composite of a triangle of the first factor and a degenerate one. -/
theorem conj_paste_right {a b c : B} {ua : a ⟶ a} {ub : b ⟶ b} (ha : ua = 𝟙 a) (hb : ub = 𝟙 b)
    {e e' : a ⟶ b} {f f' : b ⟶ c} {g g' : a ⟶ c} (he : e' = e) (hf : f' = f) (hg : g' = g)
    (κ : e ≫ f ≅ g) {σ : e ≫ ub ≅ ua ≫ e}
    (hσ : σ.hom = eqToHom (by rw [hb]) ≫ (ρ_ e).hom ≫ (λ_ e).inv ≫ eqToHom (by rw [ha]))
    {τ : ua ≫ ua ≅ ua} (hτ : τ.hom = eqToHom (by rw [ha]) ≫ (λ_ ua).hom) {γe : ua ≫ e ≅ e'}
    (hγe : γe.hom = eqToHom (by rw [ha]) ≫ (λ_ e).hom ≫ eqToHom he.symm) {γf : ub ≫ f ≅ f'}
    (hγf : γf.hom = eqToHom (by rw [hb]) ≫ (λ_ f).hom ≫ eqToHom hf.symm) {γg : ua ≫ g ≅ g'}
    (hγg : γg.hom = eqToHom (by rw [ha]) ≫ (λ_ g).hom ≫ eqToHom hg.symm) :
    (conj γe γf γg (paste ua σ τ κ)).hom = eqToHom (by rw [he, hf]) ≫ κ.hom ≫ eqToHom hg.symm := by
  subst ha hb he hf hg
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hσ hτ hγe hγf hγg ⊢
  obtain rfl : γe = λ_ _ := Iso.ext hγe
  obtain rfl : γf = λ_ _ := Iso.ext hγf
  obtain rfl : γg = λ_ _ := Iso.ext hγg
  rw [conj_hom, paste_hom, hσ, hτ]
  bicategory

/-- The composite of a degenerate triangle and a triangle of the second factor. -/
theorem conj_paste_left {a b c : B} {ib : b ⟶ b} {ic : c ⟶ c} (hb : ib = 𝟙 b) (hc : ic = 𝟙 c)
    {e e' : a ⟶ b} {f f' : b ⟶ c} {g g' : a ⟶ c} (he : e' = e) (hf : f' = f) (hg : g' = g)
    (τ : e ≫ f ≅ g) {σ : ib ≫ f ≅ f ≫ ic}
    (hσ : σ.hom = eqToHom (by rw [hb]) ≫ (λ_ f).hom ≫ (ρ_ f).inv ≫ eqToHom (by rw [hc]))
    {κ : ic ≫ ic ≅ ic} (hκ : κ.hom = eqToHom (by rw [hc]) ≫ (λ_ ic).hom) {γe : e ≫ ib ≅ e'}
    (hγe : γe.hom = eqToHom (by rw [hb]) ≫ (ρ_ e).hom ≫ eqToHom he.symm) {γf : f ≫ ic ≅ f'}
    (hγf : γf.hom = eqToHom (by rw [hc]) ≫ (ρ_ f).hom ≫ eqToHom hf.symm) {γg : g ≫ ic ≅ g'}
    (hγg : γg.hom = eqToHom (by rw [hc]) ≫ (ρ_ g).hom ≫ eqToHom hg.symm) :
    (conj γe γf γg (paste e σ τ κ)).hom = eqToHom (by rw [he, hf]) ≫ τ.hom ≫ eqToHom hg.symm := by
  subst hb hc he hf hg
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hσ hκ hγe hγf hγg ⊢
  obtain rfl : γe = ρ_ _ := Iso.ext hγe
  obtain rfl : γf = ρ_ _ := Iso.ext hγf
  obtain rfl : γg = ρ_ _ := Iso.ext hγg
  rw [conj_hom, paste_hom, hσ, hκ]
  bicategory

/-- The composite on the triangle that goes along the first factor first. -/
theorem conj_paste_compId {a b c d : B} {ua : a ⟶ a} {id : d ⟶ d} (ha : ua = 𝟙 a) (hd : id = 𝟙 d)
    {e e₁ : a ⟶ b} {r r₁ : b ⟶ d} {r' : a ⟶ c} {e' : c ⟶ d} {g : a ⟶ d} (he : e₁ = e)
    (hr : r₁ = r) (σ : e ≫ r ≅ r' ≫ e') {τ : ua ≫ r' ≅ r'}
    (hτ : τ.hom = eqToHom (by rw [ha]) ≫ (λ_ r').hom) {κ : e' ≫ id ≅ e'}
    (hκ : κ.hom = eqToHom (by rw [hd]) ≫ (ρ_ e').hom) {γe : ua ≫ e ≅ e₁}
    (hγe : γe.hom = eqToHom (by rw [ha]) ≫ (λ_ e).hom ≫ eqToHom he.symm) {γr : r ≫ id ≅ r₁}
    (hγr : γr.hom = eqToHom (by rw [hd]) ≫ (ρ_ r).hom ≫ eqToHom hr.symm) {γ : r' ≫ e' ≅ g} :
    (conj γe γr γ (paste ua σ τ κ)).hom = eqToHom (by rw [he, hr]) ≫ σ.hom ≫ γ.hom := by
  subst ha hd he hr
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hτ hκ hγe hγr ⊢
  obtain rfl : γe = λ_ _ := Iso.ext hγe
  obtain rfl : γr = ρ_ _ := Iso.ext hγr
  rw [conj_hom, paste_hom, hτ, hκ]
  bicategory

/-- The composite on the triangle that goes along the second factor first. -/
theorem conj_paste_idComp {a b c : B} {i u u' i' : b ⟶ b} (hi : i = 𝟙 b) (hu : u = 𝟙 b)
    (hu' : u' = 𝟙 b) (hi' : i' = 𝟙 b) {p p₁ : a ⟶ b} {s s₁ : b ⟶ c} {g : a ⟶ c} (hp : p₁ = p)
    (hs : s₁ = s) {σ : i ≫ u ≅ u' ≫ i'} (hσ : σ.hom = eqToHom (by rw [hi, hu, hu', hi']))
    {τ : p ≫ u' ≅ p} (hτ : τ.hom = eqToHom (by rw [hu']) ≫ (ρ_ p).hom) {κ : i' ≫ s ≅ s}
    (hκ : κ.hom = eqToHom (by rw [hi']) ≫ (λ_ s).hom) {γp : p ≫ i ≅ p₁}
    (hγp : γp.hom = eqToHom (by rw [hi]) ≫ (ρ_ p).hom ≫ eqToHom hp.symm) {γs : u ≫ s ≅ s₁}
    (hγs : γs.hom = eqToHom (by rw [hu]) ≫ (λ_ s).hom ≫ eqToHom hs.symm) {γ : p ≫ s ≅ g} :
    (conj γp γs γ (paste p σ τ κ)).hom = eqToHom (by rw [hp, hs]) ≫ γ.hom := by
  subst hi hu hu' hi' hp hs
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hσ hτ hκ hγp hγs ⊢
  obtain rfl : γp = ρ_ _ := Iso.ext hγp
  obtain rfl : γs = λ_ _ := Iso.ext hγs
  rw [conj_hom, paste_hom, hσ, hτ, hκ]
  bicategory

/-- A 2-cell is the composite of the 2-cells of a decomposition of its triangle. -/
theorem conj_paste_of_faces {xl xm xn ym yn zn : B}
    {lx : xl ⟶ xm} {mx : xm ⟶ xn} {nx : xl ⟶ xn} {em : xm ⟶ ym} {my : ym ⟶ yn} {en : xn ⟶ yn}
    {fn : yn ⟶ zn} {hn : xn ⟶ zn} {el' : xl ⟶ ym} {em' : xm ⟶ yn} {fm' : ym ⟶ zn} {hm' : xm ⟶ zn}
    {hn' : xl ⟶ zn} {Bel : lx ≫ em ≅ el'} {Aem : em ≫ my ≅ em'} {Bem : mx ≫ en ≅ em'}
    {Bfm : my ≫ fn ≅ fm'} {Bhm : mx ≫ hn ≅ hm'} {Bhn : nx ≫ hn ≅ hn'} {Cx : lx ≫ mx ≅ nx}
    {tn : en ≫ fn ≅ hn} {P : em ≫ fm' ≅ hm'} {Q : em' ≫ fn ≅ hm'} {S : lx ≫ hm' ≅ hn'}
    {t : el' ≫ fm' ≅ hn'}
    (h₁ : Bel.hom ▷ fm' ≫ t.hom = (α_ _ _ _).hom ≫ lx ◁ P.hom ≫ S.hom)
    (h₂ : Aem.hom ▷ fn ≫ Q.hom = (α_ _ _ _).hom ≫ em ◁ Bfm.hom ≫ P.hom)
    (h₃ : Bem.hom ▷ fn ≫ Q.hom = (α_ _ _ _).hom ≫ mx ◁ tn.hom ≫ Bhm.hom)
    (h₄ : Cx.hom ▷ hn ≫ Bhn.hom = (α_ _ _ _).hom ≫ lx ◁ Bhm.hom ≫ S.hom) :
    conj Bel Bfm Bhn (paste lx (Aem ≪≫ Bem.symm) Cx tn) = t := by
  ext
  have h₃' : Bem.inv ▷ fn ≫ (α_ _ _ _).hom ≫ mx ◁ tn.hom ≫ Bhm.hom = Q.hom := by
    rw [← h₃, inv_hom_whiskerRight_assoc]
  have h₂' : (α_ _ _ _).inv ≫ Aem.hom ▷ fn ≫ Q.hom = em ◁ Bfm.hom ≫ P.hom := by
    rw [h₂, Iso.inv_hom_id_assoc]
  have h : (paste lx (Aem ≪≫ Bem.symm) Cx tn).hom ≫ Bhn.hom =
      (lx ≫ em) ◁ Bfm.hom ≫ Bel.hom ▷ fm' ≫ t.hom := by
    calc
      _ = 𝟙 _ ⊗≫ lx ◁ Aem.hom ▷ fn ⊗≫ lx ◁ Bem.inv ▷ fn ⊗≫
            (Cx.hom ▷ (en ≫ fn) ≫ nx ◁ tn.hom) ≫ Bhn.hom := by
        rw [paste_hom]
        simp only [Iso.trans_hom, Iso.symm_hom]
        bicategory
      _ = 𝟙 _ ⊗≫ lx ◁ Aem.hom ▷ fn ⊗≫ lx ◁ Bem.inv ▷ fn ⊗≫
            (lx ≫ mx) ◁ tn.hom ≫ Cx.hom ▷ hn ≫ Bhn.hom := by
        rw [← whisker_exchange, Category.assoc]
      _ = 𝟙 _ ⊗≫ lx ◁ ((α_ _ _ _).inv ≫ Aem.hom ▷ fn ≫ (Bem.inv ▷ fn ≫ (α_ _ _ _).hom ≫
            mx ◁ tn.hom ≫ Bhm.hom)) ⊗≫ S.hom := by
        rw [h₄]
        bicategory
      _ = (lx ≫ em) ◁ Bfm.hom ≫ (α_ _ _ _).hom ≫ lx ◁ P.hom ≫ S.hom := by
        rw [h₃', h₂']
        bicategory
      _ = _ := by
        rw [h₁]
  simp only [conj_hom, h, whiskerLeft_inv_hom_assoc, inv_hom_whiskerRight_assoc]

/-- The two prescribed choices at a vertex agree. -/
theorem unitors_mk_eq {a : B} {u i : a ⟶ a} (hu : u = 𝟙 a) (hi : i = 𝟙 a) :
    (⟨u, eqToIso (by rw [hi]) ≪≫ ρ_ u⟩ : (g : a ⟶ a) ×' (u ≫ i ≅ g)) =
      ⟨i, eqToIso (by rw [hu]) ≪≫ λ_ i⟩ := by
  subst hu hi
  exact congrArg _ (Iso.ext (by simp [unitors_equal]))

/-- Equality of choices. -/
theorem mk_eq_mk {a b : B} {f g g' : a ⟶ b} (h : g' = g) {γ : f ≅ g} {γ' : f ≅ g'}
    (H : γ'.hom = γ.hom ≫ eqToHom h.symm) : (⟨g, γ⟩ : (g : a ⟶ b) ×' (f ≅ g)) = ⟨g', γ'⟩ := by
  subst h
  exact congrArg _ (Iso.ext (by simpa using H.symm))

/-- The comparisons of equal choices agree. -/
theorem hom_eq_of_mk_eq {a b : B} {f : a ⟶ b} {c c' : (g : a ⟶ b) ×' (f ≅ g)} (h : c = c') :
    c'.2.hom = c.2.hom ≫ eqToHom (by rw [h]) := by
  subst h
  simp

end ComparisonTheorems.TCPresentation
