/-
The values on the rows of a birth as pastings of one pair of values on its middle edges.
-/
import Canon.Lemmas.FusionFieldTheory.Extension.BirthValues
import Canon.FusionFieldTheory.Proofs.Extension.RowComposite
import Canon.FusionFieldTheory.Proofs.Extension.UnitSlabs

/-!
# Values on the rows of a birth

At a birth the middle simplex has three short edges, the two outer ones joined through the regular
boxes and the long box. If the values on the rows are natural at these three boxes, are pastings
on composites and are the unitors on idle rows, then the values on the two composite rows are
pastings of one value on the middle edge and one on the outer edges.

## Main results

* `FusionFieldTheory.Extension.exists_pastings_of_boxes`: the statement in a bicategory.
* `FusionFieldTheory.Extension.bracket_eq_rowComp`: brackets on a triangle through the comparison.
* `FusionFieldTheory.Extension.exists_pastedValues_of_rows`: **one pair of values at a birth**.
-/

universe w v t u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

section Algebra

variable {B : Type t} [Bicategory.{w, v} B] {e a b : B} {F : e ⟶ a} {G : e ⟶ b}
  {f₀ f₁ : a ⟶ a} {g₀ g₁ : b ⟶ b} {f r : a ⟶ b} {g l l' p p' q q' : b ⟶ a}

/-- A pasting absorbs cells on both short edges. -/
theorem whiskerLeft_comp_pasting {d x y z : B} {G : d ⟶ x} {F : d ⟶ y} {H : d ⟶ z} {u u' : x ⟶ y}
    {v v' : y ⟶ z} (φ : u ⟶ u') (χ : v ⟶ v') (V : G ≫ u' ⟶ F) (V' : F ≫ v' ⟶ H) :
    G ◁ (φ ▷ v ≫ u' ◁ χ) ≫ (α_ G u' v').inv ≫ V ▷ v' ≫ V' =
      (α_ G u v).inv ≫ (G ◁ φ ≫ V) ▷ v ≫ F ◁ χ ≫ V' := by
  rw [Bicategory.whiskerLeft_comp_assoc, Bicategory.associator_inv_naturality_right_assoc,
    Bicategory.whisker_exchange_assoc]
  simp

/-- **One pair of values.** If the values are natural at the two outer boxes and at the long one,
the pastings on the composite rows are those of one pair. -/
theorem exists_pastings_of_boxes (i₀ : f₀ ≅ 𝟙 a) (j₁ : g₁ ≅ 𝟙 b) (i : l ≅ g) (i' : l' ≅ g)
    (j : r ≅ f) (A : p ⟶ l) [IsIso A] (Q : l' ⟶ q) [IsIso Q] (R : p' ⟶ q')
    (cP : p' ≅ p ≫ f₀) (cQ : q' ≅ g₁ ≫ q) (c₁ : f₁ ⟶ r ≫ l') (c₀ : g₀ ⟶ l ≫ r)
    (key : cP.hom ≫ (A ≫ i.hom) ▷ f₀ ≫ g ◁ i₀.hom ≫ (ρ_ g).hom ≫ (λ_ g).inv =
      R ≫ cQ.hom ≫ j₁.hom ▷ q ≫ (𝟙 b) ◁ (inv Q ≫ i'.hom))
    (vl : G ≫ l ⟶ F) (vr : F ≫ r ⟶ G) (vl' : G ≫ l' ⟶ F) (vp : G ≫ p ⟶ F) (vq : G ≫ q ⟶ F)
    {vp' : G ≫ p' ⟶ F} {vq' : G ≫ q' ⟶ F} {vU : F ≫ f₁ ⟶ F} {vK : G ≫ g₀ ⟶ G}
    (hU : vU = F ◁ c₁ ≫ (α_ F r l').inv ≫ vr ▷ l' ≫ vl')
    (hK : vK = G ◁ c₀ ≫ (α_ G l r).inv ≫ vl ▷ r ≫ vr)
    (hP : vp' = G ◁ cP.hom ≫ (α_ G p f₀).inv ≫ vp ▷ f₀ ≫ F ◁ i₀.hom ≫ (ρ_ F).hom)
    (hQ : vq' = G ◁ cQ.hom ≫ (α_ G g₁ q).inv ≫ (G ◁ j₁.hom ≫ (ρ_ G).hom) ▷ q ≫ vq)
    (hA : vp = G ◁ A ≫ vl) (hB : vl' = G ◁ Q ≫ vq) (hR : vp' = G ◁ R ≫ vq') :
    ∃ (φv : F ≫ f ⟶ G) (ψv : G ≫ g ⟶ F),
      vU = F ◁ (c₁ ≫ j.hom ▷ l' ≫ f ◁ i'.hom) ≫ (α_ F f g).inv ≫ φv ▷ g ≫ ψv ∧
      vK = G ◁ (c₀ ≫ i.hom ▷ r ≫ g ◁ j.hom) ≫ (α_ G g f).inv ≫ ψv ▷ f ≫ φv := by
  have h₁ : G ◁ inv Q ≫ vl' = vq := by
    rw [hB, ← Bicategory.whiskerLeft_comp_assoc, IsIso.inv_hom_id, Bicategory.whiskerLeft_id,
      Category.id_comp]
  have hψ : G ◁ i.inv ≫ vl = G ◁ i'.inv ≫ vl' := by
    refine shortValue_eq (G ◁ i.inv ≫ vl) (G ◁ i'.inv ≫ vl') R
      (cP ≪≫ Bicategory.whiskerRightIso (asIso A ≪≫ i) f₀ ≪≫ Bicategory.whiskerLeftIso g i₀)
      (cQ ≪≫ Bicategory.whiskerRightIso j₁ q ≪≫
        Bicategory.whiskerLeftIso (𝟙 b) ((asIso Q).symm ≪≫ i'))
      (by simpa using key) ?_ ?_ hR
    · simp only [Iso.trans_hom, Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom,
        asIso_hom]
      rw [Bicategory.whiskerLeft_comp G cP.hom, Category.assoc, whiskerLeft_comp_pasting, hP, hA]
      simp
    · simp only [Iso.trans_hom, Iso.symm_hom, asIso_inv, Bicategory.whiskerRightIso_hom,
        Bicategory.whiskerLeftIso_hom]
      rw [Bicategory.whiskerLeft_comp G cQ.hom, Category.assoc, whiskerLeft_comp_pasting, hQ]
      simp [h₁]
  refine ⟨F ◁ j.inv ≫ vr, G ◁ i.inv ≫ vl, ?_, ?_⟩
  · rw [Bicategory.whiskerLeft_comp F c₁, Category.assoc, whiskerLeft_comp_pasting, hψ, hU]
    simp
  · rw [Bicategory.whiskerLeft_comp G c₀, Category.assoc, whiskerLeft_comp_pasting, hK]
    simp

end Algebra

section Marked

variable {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {a b c : MarkedBicat h}
  {f f' : a ⟶ b} {g g' : b ⟶ c} {l : a ⟶ c} {P : levelPoint W 2}

/-- The bracket of cells out of the short sides is the comparison followed by their horizontal
composite. -/
theorem bracket_eq_rowComp (hf : edgeOf W P 0 1 = f.edge) (hg : edgeOf W P 1 2 = g.edge)
    (hl : edgeOf W P 0 2 = l.edge) (φ : f ⟶ f') (χ : g ⟶ g') :
    bracket (i := 0) (j := 1) (k := 2) (f := f') (g := g') (by decide) (by decide)
        (eqToHom (congrArg HoPoint.mk hf) ≫ φ) (eqToHom (congrArg HoPoint.mk hg) ≫ χ) =
      eqToHom (congrArg HoPoint.mk hl) ≫
        ((isoOfCell (rowComp hf hg hl)).hom ≫ φ ▷ g ≫ f' ◁ χ : l ⟶ f' ≫ g') := by
  have e : φ ▷ g ≫ f' ◁ χ = horCell φ χ :=
    (horCell_comp φ (𝟙 f'.point) (𝟙 g.point) χ).trans
      (congrArg₂ horCell (Category.comp_id _) (Category.id_comp _))
  refine Eq.trans ?_ (congrArg (fun k ↦ eqToHom (congrArg HoPoint.mk hl) ≫
    (rowComp hf hg hl).hom ≫ k) e.symm)
  rw [rowComp, Iso.trans_hom, eqToIso.hom, asIso_hom, Category.assoc, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp]
  exact (bracket_horCell _ _ φ χ).symm

end Marked

section Rows

variable {W : SimplicialObject (SimplicialObject SSet.{0})} {S : Type}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {e a b : MarkedBicat h} {F : e ⟶ a} {G : e ⟶ b}
  {L : levelPoint W 3} {P Q : levelPoint W 2} {f₀ f₁ : a ⟶ a} {g₀ g₁ : b ⟶ b}
  {f r : a ⟶ b} {g l l' p p' q q' : b ⟶ a}

/-- The bracket on three vertices of a simplex through the comparison of their triangle. -/
theorem bracket_eq_rowComp_triangleOf {a b c : MarkedBicat h} {f f' : a ⟶ b} {g g' : b ⟶ c}
    {l : a ⟶ c} {i j k : Fin 4} (hij : i ≤ j) (hjk : j ≤ k)
    (e₀₁ : edgeOf W (triangleOf W L i j k) 0 1 = edgeOf W L i j)
    (e₁₂ : edgeOf W (triangleOf W L i j k) 1 2 = edgeOf W L j k)
    (e₀₂ : edgeOf W (triangleOf W L i j k) 0 2 = edgeOf W L i k)
    (hf : edgeOf W L i j = f.edge) (hg : edgeOf W L j k = g.edge) (hl : l.edge = edgeOf W L i k)
    (φ : f ⟶ f') (χ : g ⟶ g') :
    ((isoOfCell (rowComp (e₀₁.trans hf) (e₁₂.trans hg) (e₀₂.trans hl.symm))).hom ≫ φ ▷ g ≫
        f' ◁ χ : l ⟶ f' ≫ g') =
      eqToHom (congrArg HoPoint.mk hl) ≫ bracket (f := f') (g := g') hij hjk
        (eqToHom (congrArg HoPoint.mk hf) ≫ φ) (eqToHom (congrArg HoPoint.mk hg) ≫ χ) := by
  obtain ⟨le, start_eq, end_eq⟩ := l
  obtain rfl : le = edgeOf W L i k := hl
  rw [eqToHom_refl, Category.id_comp]
  refine (cancel_epi (eqToHom (congrArg HoPoint.mk e₀₂))).1 ?_
  rw [← bracket_triangleOf L hij hjk e₀₁ e₁₂ e₀₂]
  have h₀ := bracket_eq_rowComp (P := triangleOf W L i j k) (f' := f') (g' := g')
    (l := ⟨_, start_eq, end_eq⟩) (e₀₁.trans hf) (e₁₂.trans hg) e₀₂ φ χ
  rw [eqToHom_trans_assoc, eqToHom_trans_assoc]
  exact h₀.symm

set_option maxHeartbeats 400000 in
/-- **One pair of values at a birth.** Let the rows of a middle simplex and of the outer
triangles have values which are natural at the two outer cells and at the long one, are pastings
at the four composite rows and unitors at the idle ones, and let the long cell be read by the
unitors. Then the values on the two composite rows of the middle simplex are pastings of one pair
of values on its edges. -/
theorem exists_pastedValues_of_rows (i₀ : f₀ ≅ 𝟙 a) (j₁ : g₁ ≅ 𝟙 b)
    (i₀₁ : (⟨edgeOf W L 0 1⟩ : HoPoint (h.isPinned.segal 1)) ≅ g.point)
    (i₁₂ : (⟨edgeOf W L 1 2⟩ : HoPoint (h.isPinned.segal 1)) ≅ f.point)
    (i₂₃ : (⟨edgeOf W L 2 3⟩ : HoPoint (h.isPinned.segal 1)) ≅ g.point)
    (e₀₂ : g₀.edge = edgeOf W L 0 2) (e₁₃ : f₁.edge = edgeOf W L 1 3)
    (A : h.isPinned.Cell (edgeOf W P 0 1) (edgeOf W L 0 1)) [IsIso A]
    (B : h.isPinned.Cell (edgeOf W L 2 3) (edgeOf W Q 1 2)) [IsIso B]
    (R : h.isPinned.Cell (edgeOf W P 0 2) (edgeOf W Q 0 2))
    (eP : edgeOf W P 1 2 = f₀.edge) (eQ : edgeOf W Q 0 1 = g₁.edge)
    (key : bracket (i := 0) (j := 1) (k := 2) (f := g) (g := idArr a) (by decide) (by decide)
          (A ≫ i₀₁.hom) (eqToHom (congrArg HoPoint.mk eP) ≫ i₀.hom) ≫
        (Bicategory.rightUnitor g).hom ≫ (Bicategory.leftUnitor g).inv =
      R ≫ bracket (i := 0) (j := 1) (k := 2) (f := idArr b) (g := g) (by decide) (by decide)
        (eqToHom (congrArg HoPoint.mk eQ) ≫ j₁.hom) (inv B ≫ i₂₃.hom))
    (hl : edgeOf W L 0 1 = l.edge) (hr : edgeOf W L 1 2 = r.edge)
    (hl' : edgeOf W L 2 3 = l'.edge) (hp : edgeOf W P 0 1 = p.edge)
    (hp' : edgeOf W P 0 2 = p'.edge) (hq : edgeOf W Q 1 2 = q.edge)
    (hq' : edgeOf W Q 0 2 = q'.edge)
    (A' : p ⟶ l) (hA' : A' = eqToHom (congrArg HoPoint.mk hp.symm) ≫ A ≫
      eqToHom (congrArg HoPoint.mk hl))
    (B' : l' ⟶ q) (hB' : B' = eqToHom (congrArg HoPoint.mk hl'.symm) ≫ B ≫
      eqToHom (congrArg HoPoint.mk hq))
    (R' : p' ⟶ q') (hR' : R' = eqToHom (congrArg HoPoint.mk hp'.symm) ≫ R ≫
      eqToHom (congrArg HoPoint.mk hq'))
    (vl : G ≫ l ⟶ F) (vr : F ≫ r ⟶ G) (vl' : G ≫ l' ⟶ F) (vp : G ≫ p ⟶ F) (vq : G ≫ q ⟶ F)
    {vp' : G ≫ p' ⟶ F} {vq' : G ≫ q' ⟶ F} {vU : F ≫ f₁ ⟶ F} {vK : G ≫ g₀ ⟶ G}
    (hU : vU = F ◁ (isoOfCell (rowComp (P := triangleOf W L 1 2 3)
        ((IsPinned.levelMap_levelMap (by decide) L).trans hr)
        ((IsPinned.levelMap_levelMap (by decide) L).trans hl')
        ((IsPinned.levelMap_levelMap (by decide) L).trans e₁₃.symm))).hom ≫
      (α_ F r l').inv ≫ vr ▷ l' ≫ vl')
    (hK : vK = G ◁ (isoOfCell (rowComp (P := triangleOf W L 0 1 2)
        ((IsPinned.levelMap_levelMap (by decide) L).trans hl)
        ((IsPinned.levelMap_levelMap (by decide) L).trans hr)
        ((IsPinned.levelMap_levelMap (by decide) L).trans e₀₂.symm))).hom ≫
      (α_ G l r).inv ≫ vl ▷ r ≫ vr)
    (hP : vp' = G ◁ (isoOfCell (rowComp hp eP hp')).hom ≫ (α_ G p f₀).inv ≫ vp ▷ f₀ ≫
      F ◁ i₀.hom ≫ (ρ_ F).hom)
    (hQ : vq' = G ◁ (isoOfCell (rowComp eQ hq hq')).hom ≫ (α_ G g₁ q).inv ≫
      (G ◁ j₁.hom ≫ (ρ_ G).hom) ▷ q ≫ vq)
    (hA : vp = G ◁ A' ≫ vl) (hB : vl' = G ◁ B' ≫ vq) (hR : vp' = G ◁ R' ≫ vq') :
    ∃ (φv : F ≫ f ⟶ G) (ψv : G ≫ g ⟶ F),
      vU = F ◁ ((eqToHom (congrArg HoPoint.mk e₁₃) ≫ bracket (i := 1) (j := 2) (k := 3)
            (f := f) (g := g) (by decide) (by decide) i₁₂.hom i₂₃.hom : f₁.point ⟶ _) :
            f₁ ⟶ f ≫ g) ≫ (α_ F f g).inv ≫ φv ▷ g ≫ ψv ∧
      vK = G ◁ ((eqToHom (congrArg HoPoint.mk e₀₂) ≫ bracket (i := 0) (j := 1) (k := 2)
            (f := g) (g := f) (by decide) (by decide) i₀₁.hom i₁₂.hom : g₀.point ⟶ _) :
            g₀ ⟶ g ≫ f) ≫ (α_ G g f).inv ≫ ψv ▷ f ≫ φv := by
  obtain ⟨le, hl₀, hl₁⟩ := l
  obtain ⟨re, hr₀, hr₁⟩ := r
  obtain ⟨le', hl₀', hl₁'⟩ := l'
  obtain ⟨pe, hp₀, hp₁⟩ := p
  obtain ⟨pe', hp₀', hp₁'⟩ := p'
  obtain ⟨qe, hq₀, hq₁⟩ := q
  obtain ⟨qe', hq₀', hq₁'⟩ := q'
  obtain rfl : le = edgeOf W L 0 1 := hl.symm
  obtain rfl : re = edgeOf W L 1 2 := hr.symm
  obtain rfl : le' = edgeOf W L 2 3 := hl'.symm
  obtain rfl : pe = edgeOf W P 0 1 := hp.symm
  obtain rfl : pe' = edgeOf W P 0 2 := hp'.symm
  obtain rfl : qe = edgeOf W Q 1 2 := hq.symm
  obtain rfl : qe' = edgeOf W Q 0 2 := hq'.symm
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hA' hB' hR'
  subst hA' hB' hR'
  have : IsIso A' := (isoOfCell (f := ⟨_, hp₀, hp₁⟩) (g := ⟨_, hl₀, hl₁⟩)
    (@asIso (HoPoint (h.isPinned.segal 1)) _ _ _ A' (by assumption))).isIso_hom
  have : IsIso B' := (isoOfCell (f := ⟨_, hl₀', hl₁'⟩) (g := ⟨_, hq₀, hq₁⟩)
    (@asIso (HoPoint (h.isPinned.segal 1)) _ _ _ B' (by assumption))).isIso_hom
  have hk₀ := bracket_eq_rowComp (f := ⟨_, hp₀, hp₁⟩) (f' := g) (g := f₀) (g' := 𝟙 a)
    (l := ⟨_, hp₀', hp₁'⟩) (P := P) rfl eP rfl (A' ≫ i₀₁.hom) i₀.hom
  have hk₁ := bracket_eq_rowComp (f := g₁) (f' := 𝟙 b) (g := ⟨_, hq₀, hq₁⟩) (g' := g)
    (l := ⟨_, hq₀', hq₁'⟩) (P := Q) eQ rfl rfl j₁.hom (inv B' ≫ i₂₃.hom)
  rw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.id_comp] at hk₀ hk₁
  refine Exists.elim (exists_pastings_of_boxes (f := f) (g := g) i₀ j₁
    (isoOfCell (f := ⟨_, hl₀, hl₁⟩) i₀₁) (isoOfCell (f := ⟨_, hl₀', hl₁'⟩) i₂₃)
    (isoOfCell (f := ⟨_, hr₀, hr₁⟩) i₁₂) A' B' R' (isoOfCell (rowComp rfl eP rfl))
    (isoOfCell (rowComp eQ rfl rfl)) _ _ ?_ vl vr vl' vp vq hU hK hP hQ hA hB hR)
    fun φv hv ↦ Exists.elim hv fun ψv hv ↦ ⟨φv, ψv, hv.1.trans ?_, hv.2.trans ?_⟩
  · have e := ((congrArg (fun k : (⟨_, hp₀', hp₁'⟩ : b ⟶ a) ⟶ g ≫ 𝟙 a ↦
      k ≫ (ρ_ g).hom ≫ (λ_ g).inv) hk₀).symm.trans key).trans (congrArg (R' ≫ ·) hk₁)
    simp only [Category.assoc] at e
    exact e
  · refine congrArg (fun k ↦ F ◁ k ≫ (α_ F f g).inv ≫ φv ▷ g ≫ ψv)
      ((bracket_eq_rowComp_triangleOf (L := L) (by decide : (1 : Fin 4) ≤ 2)
        (by decide : (2 : Fin 4) ≤ 3) (IsPinned.levelMap_levelMap (by decide) L)
        (IsPinned.levelMap_levelMap (by decide) L) (IsPinned.levelMap_levelMap (by decide) L)
        (f := ⟨_, hr₀, hr₁⟩) (g := ⟨_, hl₀', hl₁'⟩) rfl rfl e₁₃ i₁₂.hom i₂₃.hom).trans ?_)
    rw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.id_comp]
  · refine congrArg (fun k ↦ G ◁ k ≫ (α_ G g f).inv ≫ ψv ▷ f ≫ φv)
      ((bracket_eq_rowComp_triangleOf (L := L) (by decide : (0 : Fin 4) ≤ 1)
        (by decide : (1 : Fin 4) ≤ 2) (IsPinned.levelMap_levelMap (by decide) L)
        (IsPinned.levelMap_levelMap (by decide) L) (IsPinned.levelMap_levelMap (by decide) L)
        (f := ⟨_, hl₀, hl₁⟩) (g := ⟨_, hr₀, hr₁⟩) rfl rfl e₀₂ i₀₁.hom i₁₂.hom).trans ?_)
    rw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.id_comp]

end Rows

end FusionFieldTheory.Extension
