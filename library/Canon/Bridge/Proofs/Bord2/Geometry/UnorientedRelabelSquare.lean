/-
The squares of relabellings in the unoriented bordism bicategory.
-/
import Canon.Bridge.Proofs.Bord2.Geometry.RelabelSquare
import Canon.Bridge.Proofs.Bord2.Geometry.UnorientedCanonical

/-!
# The squares of relabellings as unoriented companion cells

Without orientations, for signs of any kind, the image of the square of a relabelling between
sides of arcs is the cell of the map of slabs of the relabelling: the pasting is the one of
`Bridge.Bord2.paste_relabellingSquare`.

## Main definitions

* `Bridge.Bord2.Unsigned.slabMap₂ η`: the class of a 2-cell, as a 2-morphism of slabs.
* `Bridge.Bord2.Unsigned.arcsSlabIso e`: the slab of the arcs over a bijection is its companion.

## Main results

* `Bridge.Bord2.Unsigned.slabMap₂_relabellingSquare`: the image of the square of a relabelling.
-/

open Set CategoryTheory Bicategory

noncomputable section

namespace Bridge.Bord2.Unsigned

open Canon SignedSubmanifold MooreBordism BordismPoints Unoriented Unoriented.BordismB
  Unoriented.BordismB.TwoBordism Unoriented.CobBicat

variable {ε : Type} [InvolutiveNeg ε] {X X' Y Y' Z : BordismPoints ε}

/-- The class of a 2-cell, as a 2-morphism of slabs. -/
abbrev slabMap₂ {K K' : X ⟶ Y} (η : K ⟶ K') : unorientedSlabHom K ⟶ unorientedSlabHom K' :=
  squareClass η

/-- The class of an invertible 2-cell. -/
abbrev slabIso₂ {K K' : X ⟶ Y} (η : K ≅ K') : unorientedSlabHom K ≅ unorientedSlabHom K' :=
  unorientedSlabFunctor.map₂Iso η

/-- The comparison of the slab of an identity with the identity. -/
abbrev slabIdIso (X : BordismPoints ε) :
    unorientedSlabHom (𝟙 X) ≅ 𝟙 (unorientedPoints X) :=
  mapCyl (unorientedIdDiffeo X)

/-- The class of an inverse left unitor. -/
theorem slabMap₂_leftUnitor_inv (f : X ⟶ Y) :
    slabMap₂ (λ_ f).inv =
      (λ_ (unorientedSlabHom f)).inv ≫ Bicategory.whiskerRight (slabIdIso X).inv
        (unorientedSlabHom f) ≫
        (unorientedSlabCompIso (𝟙 X) f).inv := by
  have h : slabIso₂ (λ_ f) = unorientedSlabCompIso (𝟙 X) f ≪≫
      whiskerRightIso (slabIdIso X) (unorientedSlabHom f) ≪≫ λ_ (unorientedSlabHom f) :=
    Iso.ext (unorientedSlabFunctor.map₂_left_unitor f)
  exact (congrArg Iso.inv h).trans (Category.assoc _ _ _)

/-- The class of a right unitor. -/
theorem slabMap₂_rightUnitor (f : X ⟶ Y) :
    slabMap₂ (ρ_ f).hom = (unorientedSlabCompIso f (𝟙 Y)).hom ≫
      Bicategory.whiskerLeft (unorientedSlabHom f) (slabIdIso Y).hom ≫ (ρ_
        (unorientedSlabHom f)).hom :=
  unorientedSlabFunctor.map₂_right_unitor f

/-- The class of a whiskering on the left. -/
theorem slabMap₂_whiskerLeft (M : X ⟶ Y) {N N' : Y ⟶ Z} (η : N ⟶ N') :
    slabMap₂ (M ◁ η) = (unorientedSlabCompIso M N).hom ≫
      Bicategory.whiskerLeft (unorientedSlabHom M) (slabMap₂ η) ≫
        (unorientedSlabCompIso M N').inv :=
  squareClass_whiskerLeft M η

/-- The class of a whiskering on the right. -/
theorem slabMap₂_whiskerRight {M M' : X ⟶ Y} (η : M ⟶ M') (N : Y ⟶ Z) :
    slabMap₂ (η ▷ N) = (unorientedSlabCompIso M N).hom ≫
      Bicategory.whiskerRight (slabMap₂ η) (unorientedSlabHom N) ≫
        (unorientedSlabCompIso M' N).inv :=
  squareClass_whiskerRight η N

/-- The class of a composite. -/
theorem slabMap₂_comp {M N P : X ⟶ Y} (η : M ⟶ N) (θ : N ⟶ P) :
    slabMap₂ (η ≫ θ) = slabMap₂ η ≫ slabMap₂ θ :=
  squareClass_comp η θ

/-- The slab of the arcs over a bijection is its companion. -/
abbrev arcsSlabIso (e : X.DiffeoRep X') :
    unorientedSlabHom (arcsHom e) ≅ companion (unorientedRepTight e) :=
  (markedSlab (arcsHom e)).iso

/-- The slab of a cylinder of length one is the identity. -/
def cylinderSlabIso (X : BordismPoints ε) :
    unorientedSlabHom (cylinderHom X 1 zero_le_one) ≅ 𝟙 (unorientedPoints X) :=
  slabIso₂ (trivialiseId X 1 zero_le_one) ≪≫ slabIdIso X

/-- That comparison is a mapping cylinder. -/
theorem isDiffeoCell_cylinderSlabIso (X : BordismPoints ε) :
    IsDiffeoCell (cylinderSlabIso X).hom ∧ IsDiffeoCell (cylinderSlabIso X).inv := by
  have h₁ : IsDiffeoCell (slabMap₂ (trivialiseId X 1 zero_le_one).hom) := by
    obtain ⟨q, -, hq⟩ := exists_squareClass_ofShapeEq
      (M := cylinderHom X 1 zero_le_one) (N := 𝟙 X) rfl
    exact ⟨q, hq⟩
  have h₂ : IsDiffeoCell (slabMap₂ (trivialiseId X 1 zero_le_one).inv) := by
    obtain ⟨q, -, hq⟩ := exists_squareClass_ofShapeEq
      (M := 𝟙 X) (N := cylinderHom X 1 zero_le_one) rfl
    exact ⟨q, hq⟩
  exact ⟨isDiffeoCell_comp (hη := h₁) _ _ (hθ := isDiffeoCell_mapCyl (unorientedIdDiffeo X)),
    isDiffeoCell_comp (hη := isDiffeoCell_mapCyl_inv (unorientedIdDiffeo X)) _ _ (hθ := h₂)⟩

/-- The map of slabs of a relabelling lies over any bijections with the values of its ends. -/
theorem isCellMap_relabelSlab_of_eqOn {M : X ⟶ Y} {N : X' ⟶ Y'} (φ : Relabelling M N)
    {e : X.DiffeoRep X'} {e' : Y.DiffeoRep Y'}
    (h : EqOn φ.source.toFun e.toFun X.toSubmanifold.carrier)
    (h' : EqOn φ.target.toFun e'.toFun Y.toSubmanifold.carrier) :
    IsCellMap (f := unorientedSlabHom M) (g := unorientedSlabHom N) (unorientedRepTight e)
      (unorientedRepTight e') (relabelSlab φ) := by
  have hR := isCellMap_unorientedRelabelSlab φ
  rwa [unorientedRepTight_congr h, unorientedRepTight_congr h'] at hR

/-- The cell of an isomorphism over identities is that isomorphism between unitors. -/
theorem cell_refl_eq {a b : CobBicat 0} {f g : a ⟶ b}
    (p : CollarDiffeo (Unoriented.BordismB.relabelOut f (Tight.refl b))
      (Unoriented.BordismB.relabelIn g (Tight.refl a))) :
    (ρ_ f).inv ≫ (cell (Tight.refl a) (Tight.refl b) p).hom ≫ (λ_ g).hom =
      (mapCyl (X := a) (Y := b) (f := f) (g := g) p).hom := by
  have ho : ∀ u : a ⟶ b, (outUnit (Tight.refl b) u).hom = (ρ_ u).hom :=
    fun u => relOut_refl (ρ_ u).hom
  have hg : (inUnit (Tight.refl a) g).inv = (λ_ g).inv := by
    have h : (outUnit (Tight.refl b) g).hom ≫ (mapCyl (X := a) (Y := b) (CollarDiffeo.refl g)).hom ≫
        (inUnit (Tight.refl a) g).inv = (ρ_ g).hom ≫ (λ_ g).inv :=
      congrArg Iso.hom (cell_refl g)
    refine (cancel_epi (ρ_ g).hom).1 (Eq.trans ?_ h)
    exact congrArg₂ (fun u v => u ≫ v) (ho g).symm
      ((Category.id_comp _).symm.trans
        (congrArg (fun t => t ≫ _) (congrArg Iso.hom (mapCyl_refl g)).symm))
  have hc : (cell (Tight.refl a) (Tight.refl b) p).hom =
      (ρ_ f).hom ≫ (mapCyl (X := a) (Y := b) (f := f) (g := g) p).hom ≫ (λ_ g).inv :=
    congrArg₂ (fun u v => u ≫ v) (ho f) (congrArg (fun v => _ ≫ v) hg)
  refine (congrArg (fun t => (ρ_ f).inv ≫ t ≫ (λ_ g).hom) hc).trans ?_
  simp

/-- The class of the 2-cell of a relabelling which fixes the ends. -/
theorem slabMap₂_ofRelabelling {M N : X ⟶ Y} (R : Relabelling M N)
    (hs : EqOn R.source.toFun _root_.id X.toSubmanifold.carrier)
    (ht : EqOn R.target.toFun _root_.id Y.toSubmanifold.carrier)
    (hR : IsCellMap (f := unorientedSlabHom M) (g := unorientedSlabHom N) (Tight.refl _)
      (Tight.refl _) (relabelSlab R)) :
    slabMap₂ (TwoCell.ofRelabelling R hs ht).hom = (ρ_ (unorientedSlabHom M)).inv ≫
      (cell (Tight.refl _) (Tight.refl _) (squareDiffeo hR)).hom ≫
        (λ_ (unorientedSlabHom N)).hom := by
  obtain ⟨r, E, hE, ψ, hr, -, hψ, e⟩ := exists_squareClass_ofRelabelling R hs ht
  refine Eq.trans ?_ (cell_refl_eq (squareDiffeo hR)).symm
  refine e.trans (congrArg Class.ofDiffeo (CollarDiffeo.ext fun k => ?_))
  exact isSmoothDomain_slabVal.injective ((hψ k).trans ((slabVal_relabelSlab R k hE hr).symm.trans
    (congrArg slabVal (squareDiffeo_apply hR k).symm)))

/-- The square of a concatenation, through the comparisons of composites. -/
theorem cell_relabelSlab_hcomp_eq {Z' : BordismPoints ε} {A : X ⟶ Y} {B : Y ⟶ Z} {A' : X' ⟶ Y'}
    {B' : Y' ⟶ Z'} (φ : Relabelling A A') (ψ : Relabelling B B')
    (h : EqOn φ.target.toFun ψ.source.toFun Y.toSubmanifold.carrier)
    {σ : Tight (unorientedPoints X) (unorientedPoints X')}
    {τ : Tight (unorientedPoints Y) (unorientedPoints Y')}
    {χ : Tight (unorientedPoints Z) (unorientedPoints Z')}
    (hp : IsCellMap (f := unorientedSlabHom A) (g := unorientedSlabHom A') σ τ (relabelSlab φ))
    (hq : IsCellMap (f := unorientedSlabHom B) (g := unorientedSlabHom B') τ χ (relabelSlab ψ))
    (hpq : IsCellMap (f := unorientedSlabHom (A.comp B)) (g := unorientedSlabHom (A'.comp B')) σ χ
      (relabelSlab (φ.hcomp ψ h))) :
    (cell σ χ (squareDiffeo hpq)).hom =
      Bicategory.whiskerRight (unorientedSlabCompIso A B).hom (companion χ) ≫ (α_ _ _ _).hom ≫
        Bicategory.whiskerLeft (unorientedSlabHom A) (cell τ χ (squareDiffeo hq)).hom ≫
          (α_ _ _ _).inv ≫
            Bicategory.whiskerRight (cell σ τ (squareDiffeo hp)).hom (unorientedSlabHom B') ≫
              (α_ _ _ _).hom ≫
                Bicategory.whiskerLeft (companion σ) (unorientedSlabCompIso A' B').inv := by
  have e := cell_unorientedRelabelSlab_hcomp φ ψ h hp hq hpq
  refine ((Iso.eq_comp_inv (whiskerLeftIso (companion σ)
      (unorientedSlabCompIso A' B'))).2 e.symm).trans ?_
  refine (congrArg (fun t => ((unorientedSlabCompIso A B).hom ▷ companion χ ≫ t) ≫ _)
    (cell_glue (squareDiffeo hp) (squareDiffeo hq))).trans ?_
  simp only [whiskerLeftIso_inv, Category.assoc]

variable {f : X ⟶ X'} {g : Y ⟶ Y'}

/-- The image of the square of a relabelling is the cell of its map of slabs. -/
theorem slabMap₂_relabellingSquare (φ : Relabelling f g) (e : X.DiffeoRep Y)
    (e' : X'.DiffeoRep Y') (h : EqOn φ.source.toFun e.toFun X.toSubmanifold.carrier)
    (h' : EqOn φ.target.toFun e'.toFun X'.toSubmanifold.carrier) :
    slabMap₂ (relabellingSquare φ e e' h h').hom =
      (unorientedSlabCompIso f (arcsHom e')).hom ≫
        Bicategory.whiskerLeft (unorientedSlabHom f) (arcsSlabIso e').hom ≫
          (cell (unorientedRepTight e) (unorientedRepTight e')
            (squareDiffeo (isCellMap_relabelSlab_of_eqOn φ h h'))).hom ≫
            Bicategory.whiskerRight (arcsSlabIso e).inv (unorientedSlabHom g) ≫
              (unorientedSlabCompIso (arcsHom e) g).inv := by
  set a := Relabelling.arcs e
  set b := (Relabelling.arcs e').symm.trans (Relabelling.ofPoints e' (1 : ℝ) zero_le_one)
  have hb : EqOn φ.target.toFun b.source.toFun X'.toSubmanifold.carrier := fun _ hu => h' hu
  have hab : EqOn a.target.toFun (φ.hcomp b hb).source.toFun X.toSubmanifold.carrier :=
    fun _ hu => (h hu).symm
  have ha' : IsCellMap (f := unorientedSlabHom (cylinderHom X 1 zero_le_one))
      (g := unorientedSlabHom (arcsHom e))
      (Tight.refl _) (unorientedRepTight e) (relabelSlab a) := by
    rw [← unorientedRepTight_refl X]
    exact isCellMap_relabelSlab_of_eqOn a (fun _ _ => rfl) fun _ _ => rfl
  have hb' : IsCellMap (f := unorientedSlabHom (arcsHom e'))
      (g := unorientedSlabHom (cylinderHom Y' 1 zero_le_one))
      (unorientedRepTight e') (Tight.refl _) (relabelSlab b) := by
    rw [← unorientedRepTight_refl Y']
    exact isCellMap_relabelSlab_of_eqOn b (fun _ _ => rfl) fun _ hu => e'.right_inv hu
  have hφb : IsCellMap (f := unorientedSlabHom (f ≫ arcsHom e'))
      (g := unorientedSlabHom (g ≫ cylinderHom Y' 1 zero_le_one)) (unorientedRepTight e)
        (Tight.refl _) (relabelSlab (φ.hcomp b hb)) := by
    rw [← unorientedRepTight_refl Y']
    exact isCellMap_relabelSlab_of_eqOn _ h fun _ hu => e'.right_inv hu
  have hR : IsCellMap (f := unorientedSlabHom (cylinderHom X 1 zero_le_one ≫ f ≫ arcsHom e'))
      (g := unorientedSlabHom (arcsHom e ≫ g ≫ cylinderHom Y' 1 zero_le_one)) (Tight.refl _)
        (Tight.refl _) (relabelSlab (a.hcomp (φ.hcomp b hb) hab)) := by
    rw [← unorientedRepTight_refl Y', ← unorientedRepTight_refl X]
    exact isCellMap_relabelSlab_of_eqOn _ (fun _ _ => rfl) fun _ hu => e'.right_inv hu
  obtain ⟨hi₁, hi₁'⟩ := isDiffeoCell_cylinderSlabIso X
  obtain ⟨hi₂, hi₂'⟩ := isDiffeoCell_cylinderSlabIso Y'
  have hiA : ∀ {U V : BordismPoints ε} (u : U.DiffeoRep V),
      IsDiffeoCell (arcsSlabIso u).hom ∧ IsDiffeoCell (arcsSlabIso u).inv :=
    fun u => ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
  have ca : (cell (Tight.refl _) (unorientedRepTight e) (squareDiffeo ha')).hom =
      Bicategory.whiskerRight (cylinderSlabIso X).hom (companion (unorientedRepTight e)) ≫
        (λ_ (companion (unorientedRepTight e))).hom ≫ (arcsSlabIso e).inv ≫
          (λ_ (unorientedSlabHom (arcsHom e))).inv := by
    have hcell := isDiffeoCell_cell _ _ (squareDiffeo ha')
    have := (hiA e).1
    have := (hiA e).2
    refine (cancel_mono ((λ_ (unorientedSlabHom (arcsHom e))).hom ≫ (arcsSlabIso e).hom)).1 ?_
    exact isDiffeoCell_eq _ _ (hη := isDiffeoCell_comp (hη := hcell) _ _ (hθ := inferInstance))
      (hθ := inferInstance)
  have cb : (cell (unorientedRepTight e') (Tight.refl _) (squareDiffeo hb')).hom =
      Bicategory.whiskerRight (arcsSlabIso e').hom (𝟙 (unorientedPoints Y')) ≫
        Bicategory.whiskerLeft (companion (unorientedRepTight e')) (cylinderSlabIso Y').inv := by
    have hcell := isDiffeoCell_cell _ _ (squareDiffeo hb')
    have := (hiA e').1
    refine (cancel_mono (Bicategory.whiskerLeft (companion (unorientedRepTight e'))
      (cylinderSlabIso Y').hom ≫ (ρ_ (companion (unorientedRepTight e'))).hom)).1 ?_
    exact isDiffeoCell_eq _ _ (hη := isDiffeoCell_comp (hη := hcell) _ _ (hθ := inferInstance))
      (hθ := isDiffeoCell_comp
        (hη := isDiffeoCell_comp (hη := isDiffeoCell_whiskerRight (hη := (hiA e').1) _) _ _
          (hθ := isDiffeoCell_whiskerLeft (hη := hi₂') _)) _ _ (hθ := inferInstance))
  have eφb := cell_relabelSlab_hcomp_eq φ b hb (isCellMap_relabelSlab_of_eqOn φ h h') hb' hφb
  have eR := cell_relabelSlab_hcomp_eq a (φ.hcomp b hb) hab ha' hφb hR
  have key := slabMap₂_ofRelabelling (a.hcomp (φ.hcomp b hb) hab) (fun _ _ => rfl)
    (fun _ hu => e'.right_inv hu) hR
  rw [eR, ca, eφb, cb] at key
  simp only [relabellingSquare, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, slabMap₂_comp, slabMap₂_whiskerLeft, slabMap₂_whiskerRight,
    slabMap₂_leftUnitor_inv, slabMap₂_rightUnitor]
  exact paste_relabellingSquare (slabIso₂ (trivialiseId X 1 zero_le_one)) (slabIdIso X)
    (slabIso₂ (trivialiseId Y' 1 zero_le_one)) (slabIdIso Y') (arcsSlabIso e) (arcsSlabIso e')
    (unorientedSlabCompIso (𝟙 X) (f ≫ arcsHom e'))
    (unorientedSlabCompIso (cylinderHom X 1 zero_le_one) (f ≫ arcsHom e'))
    (unorientedSlabCompIso (arcsHom e) (g ≫ cylinderHom Y' 1 zero_le_one))
    (unorientedSlabCompIso f (arcsHom e'))
    (unorientedSlabCompIso g (cylinderHom Y' 1 zero_le_one)) (unorientedSlabCompIso (arcsHom e) g)
    (unorientedSlabCompIso g (𝟙 Y')) _ _ key

end Bridge.Bord2.Unsigned
