import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.Arrows
import Canon.TensorCat.TC.Presentation.ChainRows

/-!
# The diagram in `Rex_k` of a string of level diagrams

A string of level diagrams whose edges from each vertex to itself are identities gives a diagram in
the bicategory `Rex_k`: at a vertex of the string and a place it has the family of categories of the
level diagram at this place, and its 1-cells are those of the edges of the string.  Chains of icons
of strings give diagrams of chains of 2-cells.

## Main definitions

* `ComparisonTheorems.TCPresentation.Points.IsNormal`: normal strings.
* `ComparisonTheorems.TCPresentation.Points.stringDiagram`: the diagram of a chain of icons of normal
  strings.
-/

universe w u

noncomputable section

open CategoryTheory Bicategory Simplicial SSet Canon

namespace ComparisonTheorems.TCPresentation.Points

open Published2.DuskinNerve

variable {k : Type w} [Field k] {m a : ℕ} {R : Type} [Preorder R]
  {V : R → LevelData k m (Fin (a + 1))} {c : SimplexCategory}

/-- A string is *normal* if its edges from each vertex to itself are identities, with identity
comparisons. -/
def IsNormal (x : LevelString V) : Prop :=
  ∀ β, ∃ h : LevelHom.id (V β) = x.map (le_refl β), x.idIso β = eqToIso h

/-- The edge of a string, as a functor of the string. -/
@[simps]
def edges {β γ : R} (h : β ≤ γ) : LevelString V ⥤ LevelHom (V β) (V γ) where
  obj x := x.map h
  map η := η.app h

/-- The comparisons of composites of a string are natural for icons. -/
theorem compIso_naturality {x y : LevelString V} (η : x ⟶ y) {β γ δ : R} (h : β ≤ γ) (h' : γ ≤ δ)
    (S : Fin m → Bool) {i j : Fin (a + 1)} (e : i ≤ j) (X : ((V β).collage S).Cell i j e) :
    ((((x.map h').hom S).app i j e).map (LevelHom.Icon.cellApp (η.app h) S e X) ≫
        LevelHom.Icon.cellApp (η.app h') S e ((((y.map h).hom S).app i j e).obj X)) ≫
          LevelHom.Icon.cellApp (y.compIso h h').hom S e X =
      LevelHom.Icon.cellApp (x.compIso h h').hom S e X ≫
        LevelHom.Icon.cellApp (η.app (h.trans h')) S e X := by
  refine Eq.trans ?_ (congrArg (fun f => LevelHom.Icon.cellApp f S e X) (η.compIso_comm h h')).symm
  exact congrArg (· ≫ _) ((((η.app h').app S).app i j e).naturality
    (LevelHom.Icon.cellApp (η.app h) S e X))

/-- The family of categories of a level diagram at a place, as an object of the bicategory of
chains. -/
abbrev chainFamily (c : SimplexCategory) (L : LevelData k m (Fin (a + 1))) (p : Place.{u} m a) :
    Chains (RexOp.{w} k) c :=
  p.family L

/-- The 1-cells between the families of categories of the level diagrams in a chain of icons. -/
def chainArrow (X : Fin (c.len + 1) ⥤ LevelString V) {β γ : R} (h : β ≤ γ) {p q : Place.{u} m a}
    (f : p ⟶ q) : chainFamily c (V β) p ⟶ chainFamily c (V γ) q :=
  (X ⋙ edges h) ⋙ Place.arrows f

/-- The 2-cells of composites between the 1-cells of a chain of icons. -/
def chainComp (X : Fin (c.len + 1) ⥤ LevelString V) {β γ δ : R} (h : β ≤ γ) (h' : γ ≤ δ)
    {p q s : Place.{u} m a} {f : p ⟶ q} {g : q ⟶ s} {fg : p ⟶ s} (e : f ≫ g = fg) :
    chainArrow X h f ≫ chainArrow X h' g ≅ chainArrow X (h.trans h') fg :=
  NatIso.ofComponents (fun i => Place.arrowComp ((X.obj i).compIso h h') e) fun t =>
    Place.arrowComp_naturality _ _ _ _ _ (compIso_naturality (X.map t) h h') e

/-- Icons between normal strings are identities on the edges from a vertex to itself. -/
theorem app_le_refl_of_isNormal {x y : LevelString V} (hx : IsNormal x) (hy : IsNormal y)
    (η : x ⟶ y) (β : R) :
    ∃ h : x.map (le_refl β) = y.map (le_refl β), η.app (le_refl β) = eqToHom h := by
  obtain ⟨h, h'⟩ := hx β
  obtain ⟨e, e'⟩ := hy β
  have := η.idIso_comm β
  rw [h', e', eqToIso.hom, eqToIso.hom, eqToHom_comp_iff] at this
  exact ⟨h.symm.trans e, this.trans (eqToHom_trans _ _)⟩

section

variable (X : Fin (c.len + 1) ⥤ LevelString V) (hX : ∀ i, IsNormal (X.obj i))
include hX

/-- The 1-cell at an identity is the identity. -/
theorem chainArrow_id {β : R} {p : Place.{u} m a} {f : p ⟶ p} (hf : f = 𝟙 p) :
    chainArrow X (le_refl β) f = 𝟙 (chainFamily c (V β) p) := by
  refine CategoryTheory.Functor.ext
    (fun i => Place.arrow_of_eq_id (hX i β).choose hf) fun i j t => ?_
  obtain ⟨h, h'⟩ := app_le_refl_of_isNormal (hX i) (hX j) (X.map t) β
  refine (congrArg (Place.arrows f).map h').trans ((eqToHom_map _ _).trans ?_)
  exact ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _)).symm

/-- The 2-cell of a composite with an identity on the left is the left unitor. -/
theorem chainComp_id_left {β γ : R} (h : β ≤ γ) {p q : Place.{u} m a} {f : p ⟶ p} {g : p ⟶ q}
    (e : f ≫ g = g) (hf : f = 𝟙 p)
    (H : chainArrow X (le_refl β) f ≫ chainArrow X h g = 𝟙 _ ≫ chainArrow X h g) :
    (chainComp X (le_refl β) h e).hom = eqToHom H ≫ (λ_ (chainArrow X h g)).hom := by
  refine NatTrans.ext (funext fun i => ?_)
  obtain ⟨hβ, hβ'⟩ := hX i β
  have key := Place.arrowComp_id_left hβ ((X.obj i).compIso (le_refl β) h)
    (fun S _ _ e' Y => hβ' ▸ (X.obj i).id_comp h S e' Y) e hf (congrArg (fun F => F.obj i) H)
  exact key.trans (congrArg (· ≫ (λ_ (Place.arrow ((X.obj i).map h) g)).hom) (eqToHom_app H i).symm)

/-- The 2-cell of a composite with an identity on the right is the right unitor. -/
theorem chainComp_id_right {β γ : R} (h : β ≤ γ) {p q : Place.{u} m a} {f : p ⟶ q} {g : q ⟶ q}
    (e : f ≫ g = f) (hg : g = 𝟙 q)
    (H : chainArrow X h f ≫ chainArrow X (le_refl γ) g = chainArrow X h f ≫ 𝟙 _) :
    (chainComp X h (le_refl γ) e).hom = eqToHom H ≫ (ρ_ (chainArrow X h f)).hom := by
  refine NatTrans.ext (funext fun i => ?_)
  obtain ⟨hγ, hγ'⟩ := hX i γ
  have key := Place.arrowComp_id_right hγ ((X.obj i).compIso h (le_refl γ))
    (fun S _ _ e' Y => hγ' ▸ (X.obj i).comp_id h S e' Y) e hg (congrArg (fun F => F.obj i) H)
  exact key.trans (congrArg (· ≫ (ρ_ (Place.arrow ((X.obj i).map h) f)).hom) (eqToHom_app H i).symm)

end

/-- The diagram in `Rex_k` of a chain of icons of normal strings. -/
def stringDiagram (X : Fin (c.len + 1) ⥤ LevelString V) (hX : ∀ i, IsNormal (X.obj i)) :
    Diagram (nerve (R × Place.{u} m a)) (Chains (RexOp.{w} k) c) where
  obj s := chainFamily c (V (nerveEquiv s).1) (nerveEquiv s).2
  map e := chainArrow X (leOfHom (nerve.homEquiv e).1) (nerve.homEquiv e).2
  comp t := chainComp X _ _ (congrArg Prod.snd (nerve.homEquiv_comp t))
  map_id s := chainArrow_id X hX (congrArg Prod.snd (nerve.homEquiv_id s))
  comp_idComp {x _} _ := chainComp_id_left X hX _ _ (congrArg Prod.snd (nerve.homEquiv_id x)) _
  comp_compId {_ y} _ := chainComp_id_right X hX _ _ (congrArg Prod.snd (nerve.homEquiv_id y)) _
  comp_assoc _ _ _ _ _ _ _ _ _ := NatTrans.ext (funext fun i =>
    Place.arrowComp_assoc _ _ _ _ ((X.obj i).assoc _ _ _) _ _ _ _)

end ComparisonTheorems.TCPresentation.Points
