/-
Transposes of halves of adjoints, carried back along a section.
-/
import Canon.FusionFieldTheory.Proofs.Extension.SectionHalves
import Canon.FusionFieldTheory.Proofs.LaxCoslice.MarkMapComposition

/-!
# Transposes along sections

The comparisons of a composite of maps of marked spaces which is the identity are identities. So a
map of targets undoing a section carries the transpose of a cell under the image of an adjunction
to the transpose, under the adjunction itself, of the cell carried back.

## Main results

* `FusionFieldTheory.MarkMapComposition.idMap_idCell`: comparisons of identities.
* `FusionFieldTheory.Extension.transpose_section`: **transposes back along a section.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow
open CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory

namespace MarkMapComposition

universe u

variable {W W' W'' : SimplicialObject (SimplicialObject SSet.{u})} {S S' S'' : Type u}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {σ' : W' _⦋0⦌ ⟶ discreteSpace S'}
  {σ'' : W'' _⦋0⦌ ⟶ discreteSpace S''} {h : IsMarked σ} {h' : IsMarked σ'} {h'' : IsMarked σ''}
  (F : MarkMap h h') (G : MarkMap h' h'') {a b : MarkedBicat h}

variable (h) in
/-- The comparisons of identities of the identity are identities. -/
theorem idMap_idCell (a : MarkedBicat h) :
    ((idMap h).pseudofunctor.mapId a).hom = 𝟙 (𝟙 a) := by
  let I := (idMap h).pseudofunctor
  have h₁ : I.map₂ (λ_ (𝟙 a)).hom = (λ_ (𝟙 a)).hom := eq_of_heq (idMap_mapCell (h := h) rfl rfl _)
  have h₂ : (I.mapComp (𝟙 a) (𝟙 a)).hom = 𝟙 _ := compCell_idMap (h := h) _ _
  have h₃ := (I.map₂_left_unitor (𝟙 a)).symm.trans h₁
  rw [h₂] at h₃
  have h₄ : (I.mapId a).hom ▷ 𝟙 a = 𝟙 (𝟙 a ≫ 𝟙 a) :=
    (cancel_mono (λ_ (𝟙 a)).hom).1
      (((Category.id_comp _).symm.trans h₃).trans (Category.id_comp _).symm)
  have h₅ : ∀ η : 𝟙 a ⟶ 𝟙 a, η ▷ 𝟙 a = 𝟙 (𝟙 a ≫ 𝟙 a) → η = 𝟙 (𝟙 a) := fun η hη ↦ by
    simpa using congrArg (fun t ↦ (ρ_ (𝟙 a)).inv ≫ t ≫ (ρ_ (𝟙 a)).hom) hη
  exact h₅ _ h₄

/-- Where maps compose to the identity, a triangle to an identity carried there and back, through
the comparisons, is itself. -/
theorem heq_triangle_of_comp_eq_idMap {G : MarkMap h' h} (e : comp F G = idMap h) (f : a ⟶ b)
    (g : b ⟶ a) (ε : f ≫ g ⟶ 𝟙 a) :
    HEq ((G.pseudofunctor.mapComp (F.pseudofunctor.map f) (F.pseudofunctor.map g)).inv ≫
      G.pseudofunctor.map₂ ((F.pseudofunctor.mapComp f g).inv ≫ F.pseudofunctor.map₂ ε ≫
        (F.pseudofunctor.mapId a).hom) ≫
          (G.pseudofunctor.mapId (F.pseudofunctor.obj a)).hom) ε := by
  have hc : (G.pseudofunctor.mapComp (F.pseudofunctor.map f) (F.pseudofunctor.map g)).inv ≫
      G.pseudofunctor.map₂ ((F.pseudofunctor.mapComp f g).inv ≫ F.pseudofunctor.map₂ ε ≫
        (F.pseudofunctor.mapId a).hom) ≫ (G.pseudofunctor.mapId (F.pseudofunctor.obj a)).hom =
      ((comp F G).pseudofunctor.mapComp f g).inv ≫ (comp F G).pseudofunctor.map₂ ε ≫
        ((comp F G).pseudofunctor.mapId a).hom := by
    rw [← Category.assoc ((F.pseudofunctor.mapComp f g).inv), PrelaxFunctor.map₂_comp,
      Category.assoc, ← Category.assoc]
    refine Eq.trans ?_ (Category.assoc _ _ _)
    exact congrArg₂ (· ≫ ·) (triangle_cell_comp F G f g ε).symm (cell_idCell_comp F G a)
  refine (heq_of_eq hc).trans ?_
  have key : ∀ H : MarkMap h h, H = idMap h →
      HEq ((H.pseudofunctor.mapComp f g).inv ≫ H.pseudofunctor.map₂ ε ≫
        (H.pseudofunctor.mapId a).hom) ε := by
    rintro _ rfl
    have h₁ : (idMap h).pseudofunctor.map₂ ε = ε := eq_of_heq (idMap_mapCell (h := h) rfl rfl _)
    have h₂ : ((idMap h).pseudofunctor.mapComp f g).hom = 𝟙 _ := compCell_idMap (h := h) _ _
    have h₃ : ((idMap h).pseudofunctor.mapComp f g).inv = 𝟙 _ :=
      (cancel_epi ((idMap h).pseudofunctor.mapComp f g).hom).1
        ((Iso.hom_inv_id _).trans (by rw [h₂]; exact (Category.id_comp _).symm))
    rw [h₁, h₃, idMap_idCell h a]
    exact heq_of_eq ((Category.id_comp _).trans (Category.comp_id _))
  exact key _ e

end MarkMapComposition

namespace Extension

universe w

/-- A cell into the right adjoint read back by the counit. -/
theorem homEquiv₂_symm_comp_leftUnitor {B : Type*} [Bicategory B] {a b : B} {f : a ⟶ b}
    {g : b ⟶ a} (adj : g ⊣ f) {R : a ⟶ b} (γ : R ⟶ f) :
    adj.homEquiv₂.symm (γ ≫ (λ_ f).inv) = γ ▷ g ≫ adj.counit := by
  simp [Bicategory.Adjunction.homEquiv₂_symm_apply]

section Images

variable {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{w} 2} {hC : IsSymmetricMonoidalComplete C}
  {hC' : IsSymmetricMonoidalComplete C'} (T : C ⟶ C') {m : SegalGamma}
  {x y : LabelBicat hC m} {x' y' : LabelBicat hC' m}
  (hx : (targetMap hC hC' T m).obj x = x') (hy : (targetMap hC hC' T m).obj y = y')

/-- A cell whiskered and closed by `ε` goes to its image whiskered and closed by the image of
`ε`. -/
theorem targetHom_whiskerRight_comp {p R : x ⟶ y} {q : y ⟶ x} {f : x' ⟶ y'} {g : y' ⟶ x'}
    (hf : (targetHom T hx hy).obj p = f) (hg : (targetHom T hy hx).obj q = g) (u : R ⟶ p)
    (ε₀ : p ≫ q ⟶ 𝟙 x) (ε : f ≫ g ⟶ 𝟙 x')
    (hε : HEq (((targetMap hC hC' T m).mapComp p q).inv ≫ (targetMap hC hC' T m).map₂ ε₀ ≫
      ((targetMap hC hC' T m).mapId x).hom) ε) :
    ((targetHom T hx hy).map u ≫ eqToHom hf) ▷ g ≫ ε =
      (targetHom T hx hy).obj R ◁ eqToHom hg.symm ≫
        (targetHomCompNat T hx hy hx).inv.app (R, q) ≫
        (targetHom T hx hx).map (u ▷ q ≫ ε₀) ≫ (targetHomId T hx).hom := by
  subst hx hy hf hg
  obtain rfl := eq_of_heq hε
  set Φ := targetMap hC hC' T m
  show (Φ.map₂ u ≫ 𝟙 _) ▷ Φ.map q ≫ _ =
    Φ.map R ◁ 𝟙 _ ≫ (Φ.mapComp R q).inv ≫ Φ.map₂ (u ▷ q ≫ ε₀) ≫ (Φ.mapId x).hom
  simp
  rfl

end Images

variable {M M' : Local.Diagram 2} {c : M ⟶ M'} {ψ : M' ⟶ M} (h : c ≫ ψ = 𝟙 M) {m : ℕ}
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj M)}
  {hM' : IsSymmetricMonoidalComplete (Functor.curry.obj M')}

include h in
/-- **Transposes back along a section.** The cell carried back from a transpose under the image
of an adjunction, whiskered and closed by the counit, is the cell carried back. -/
theorem transpose_section {a b : LabelBicat hM m} {f₁ : a ⟶ b} {f₂ : b ⟶ a} (adj : f₂ ⊣ f₁) :
    let Φ := targetMap hM hM' (Functor.curry.map c) m
    ∀ {R : Φ.obj a ⟶ Φ.obj b} (c₂ : R ≫ Φ.map f₂ ⟶ 𝟙 (Φ.obj a)) (u'' : R ⟶ Φ.map f₁),
      u'' = (Φ.mapAdjunction adj).homEquiv₂ c₂ ≫ (λ_ (Φ.map f₁)).hom →
      let Ψ := targetHom (hC := hM') (hC' := hM) (Functor.curry.map ψ)
        (targetMap_section_obj h a) (targetMap_section_obj h b)
      (Ψ.map u'' ≫ eqToHom (targetHom_section_obj h f₁)) ▷ f₂ ≫ adj.counit =
        Ψ.obj R ◁ eqToHom (targetHom_section_obj h f₂).symm ≫
          (targetHomCompNat (hC := hM') (hC' := hM) (Functor.curry.map ψ)
            (targetMap_section_obj h a) (targetMap_section_obj h b)
              (targetMap_section_obj h a)).inv.app (R, _) ≫
          (targetHom (hC := hM') (hC' := hM) (Functor.curry.map ψ)
            (targetMap_section_obj h a) (targetMap_section_obj h a)).map c₂ ≫
          (targetHomId (hC := hM') (hC' := hM) (Functor.curry.map ψ)
            (targetMap_section_obj h a)).hom := by
  intro Φ R c₂ u'' hu'' Ψ
  have hc₂ : c₂ = u'' ▷ Φ.map f₂ ≫ (Φ.mapAdjunction adj).counit := by
    refine Eq.trans ?_ (homEquiv₂_symm_comp_leftUnitor (Φ.mapAdjunction adj) u'')
    rw [hu'', Category.assoc, Iso.hom_inv_id, Category.comp_id, Equiv.symm_apply_apply]
  let T := targetMarkMap hM hM' (Functor.curry.map c) m
  let U := targetMarkMap hM' hM (Functor.curry.map ψ) m
  have hspace : T.space ≫ U.space = 𝟙 _ := by
    have e : pinnedMap (targetCells c m) ≫ pinnedMap (targetCells ψ m) = 𝟙 _ := by
      rw [Bridge.pinnedMap_comp,
        show targetCells c m ≫ targetCells ψ m = targetCells (c ≫ ψ) m from rfl, h]
      exact Bridge.pinnedMap_id _
    exact e
  have hmarks : U.marks ∘ T.marks = id :=
    funext fun x ↦ congrArg MarkedBicat.mark (targetMap_section_obj h (hM := hM) (hM' := hM') ⟨x⟩)
  have hTU : MarkMapComposition.comp T U = MarkMapComposition.idMap _ := by
    have ext : ∀ {H H' : MarkMap (isMarked_label hM m) (isMarked_label hM m)},
        H.space = H'.space → H.marks = H'.marks → H = H' := by
      rintro ⟨_, _, _⟩ ⟨_, _, _⟩ rfl rfl
      rfl
    exact ext hspace hmarks
  have key := MarkMapComposition.heq_triangle_of_comp_eq_idMap T hTU f₁ f₂ adj.counit
  subst hc₂
  exact targetHom_whiskerRight_comp (hC := hM') (hC' := hM) (Functor.curry.map ψ)
    (targetMap_section_obj h a) (targetMap_section_obj h b) (targetHom_section_obj h f₁)
    (targetHom_section_obj h f₂) u'' (Φ.mapAdjunction adj).counit adj.counit key

end Extension

end FusionFieldTheory
