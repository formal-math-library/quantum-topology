/-
A stack restricts to a stack over an object.
-/
import Canon.CategoryTheory.Bicategory.CoherentPullback
import Mathlib.CategoryTheory.Sites.Descent.IsStack

/-!
# A stack restricts to a stack over an object

Coherent inverse images on a category `C` restrict to the objects over `X`.  If the pseudofunctor on
`C` is a stack for a topology `J`, then the restricted one is a stack for the topology that `J`
induces on the objects over `X`.

Descent data over `X` relative to maps `f i` are the same as descent data relative to the underlying
maps: an object of `C` over the source of one of these maps is an object over `X`.

## Main results

* `ComplementaryLemmas.CoherentPullback.over`: the restriction.
* `ComplementaryLemmas.CoherentPullback.descentOver`: the comparison of descent data, an equivalence.
* `ComplementaryLemmas.CoherentPullback.isStack_over`: the restriction of a stack is a stack.
-/

universe t v' u' v u

open CategoryTheory Opposite Pseudofunctor Pseudofunctor.LocallyDiscreteOpToCat

open Over.Hom (left)

namespace ComplementaryLemmas.CoherentPullback

variable {C : Type u} [Category.{v} C] {D : C → Type u'} [∀ X, Category.{v'} (D X)]
  {pull : ∀ {X Y : C}, (X ⟶ Y) → (D Y ⥤ D X)} {pullId : ∀ X : C, pull (𝟙 X) ≅ 𝟭 (D X)}
  {pullComp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), pull (f ≫ g) ≅ pull g ⋙ pull f}
  (c : CoherentPullback pull pullId pullComp) (X : C)

include c in
/-- Coherent inverse images restrict to the objects over `X`. -/
theorem over : CoherentPullback (C := Over X) (D := fun Y ↦ D Y.left)
    (fun {Y Z} (f : Y ⟶ Z) ↦ pull f.left) (fun Y ↦ pullId Y.left)
    (fun {Y Z W} (f : Y ⟶ Z) (g : Z ⟶ W) ↦ pullComp f.left g.left) where
  pullComp_assoc f g h := c.pullComp_assoc f.left g.left h.left
  pullComp_id_left f := c.pullComp_id_left f.left
  pullComp_id_right f := c.pullComp_id_right f.left

variable {X}

/-- The comparison of inverse images over `X` is the one of the underlying maps. -/
theorem mapComp'_over {Y Z W : Over X} (f : Y ⟶ Z) (g : Z ⟶ W) (h : Y ⟶ W) (w : f ≫ g = h) :
    (c.over X).pseudofunctor.mapComp' g.op.toLoc f.op.toLoc h.op.toLoc (by subst w; rfl) =
      c.pseudofunctor.mapComp' g.left.op.toLoc f.left.op.toLoc h.left.op.toLoc
        (by subst w; rfl) := by
  subst w
  rfl

/-- The inverse image of a map of inverse images over `X` is the one of the underlying maps. -/
theorem pullHom_over {Z₁ Z₂ Y Y' : Over X} {M₁ : D Z₁.left} {M₂ : D Z₂.left} (f₁ : Y ⟶ Z₁)
    (f₂ : Y ⟶ Z₂) (φ : (pull f₁.left).obj M₁ ⟶ (pull f₂.left).obj M₂) (g : Y' ⟶ Y)
    (gf₁ : Y' ⟶ Z₁) (gf₂ : Y' ⟶ Z₂) (h₁ : g ≫ f₁ = gf₁) (h₂ : g ≫ f₂ = gf₂) :
    pullHom (F := (c.over X).pseudofunctor) (M₁ := M₁) (M₂ := M₂) (f₁ := f₁) (f₂ := f₂) φ g gf₁
      gf₂ h₁ h₂ =
    pullHom (F := c.pseudofunctor) (M₁ := M₁) (M₂ := M₂) (f₁ := f₁.left) (f₂ := f₂.left) φ g.left
      gf₁.left gf₂.left (congrArg left h₁) (congrArg left h₂) := by
  subst h₁ h₂
  rfl

variable {ι : Type t} {Y : Over X} {Z : ι → Over X} (f : ∀ i, Z i ⟶ Y)

/-- Descent data for the underlying family of maps are descent data over `X`. -/
def descentOver :
    c.pseudofunctor.DescentData (fun i ↦ (f i).left) ⥤
      (c.over X).pseudofunctor.DescentData f where
  obj D :=
    { obj := D.obj
      hom W q i₁ i₂ f₁ f₂ h₁ h₂ :=
        D.hom q.left f₁.left f₂.left (congrArg left h₁) (congrArg left h₂)
      pullHom_hom W' W g q q' hq i₁ i₂ f₁ f₂ h₁ h₂ gf₁ gf₂ hgf₁ hgf₂ :=
        (c.pullHom_over f₁ f₂ _ g gf₁ gf₂ hgf₁ hgf₂).trans
          (D.pullHom_hom g.left q.left q'.left (congrArg left hq) f₁.left f₂.left
            (congrArg left h₁) (congrArg left h₂) gf₁.left gf₂.left (congrArg left hgf₁)
            (congrArg left hgf₂))
      hom_self W q i g h := D.hom_self q.left g.left (congrArg left h)
      hom_comp W q i₁ i₂ i₃ f₁ f₂ f₃ h₁ h₂ h₃ :=
        D.hom_comp q.left f₁.left f₂.left f₃.left (congrArg left h₁) (congrArg left h₂)
          (congrArg left h₃) }
  map φ :=
    { hom := φ.hom
      comm W q i₁ i₂ f₁ f₂ h₁ h₂ :=
        φ.comm q.left f₁.left f₂.left (congrArg left h₁) (congrArg left h₂) }

/-- Descent data over `X` are descent data for the underlying family of maps. -/
def descentOfOver (D' : (c.over X).pseudofunctor.DescentData f) :
    c.pseudofunctor.DescentData (fun i ↦ (f i).left) where
  obj := D'.obj
  hom W q i₁ i₂ f₁ f₂ h₁ h₂ :=
    D'.hom (Over.homMk q : Over.mk (q ≫ Y.hom) ⟶ Y) (Over.homMk f₁ (by simp [← h₁]))
      (Over.homMk f₂ (by simp [← h₂])) (by ext; exact h₁) (by ext; exact h₂)
  pullHom_hom W' W g q q' hq i₁ i₂ f₁ f₂ h₁ h₂ gf₁ gf₂ hgf₁ hgf₂ := by
    subst hq hgf₁ hgf₂
    have e₁ : (Over.homMk f₁ (by simp [← h₁]) : Over.mk (q ≫ Y.hom) ⟶ Z i₁) ≫ f i₁ =
      Over.homMk q := by ext; exact h₁
    have e₂ : (Over.homMk f₂ (by simp [← h₂]) : Over.mk (q ≫ Y.hom) ⟶ Z i₂) ≫ f i₂ =
      Over.homMk q := by ext; exact h₂
    have h := D'.pullHom_hom
      (Over.homMk g (by simp) : Over.mk ((g ≫ q) ≫ Y.hom) ⟶ Over.mk (q ≫ Y.hom))
      (Over.homMk q) (Over.homMk (g ≫ q)) (by ext; rfl) _ _ e₁ e₂
      (Over.homMk (g ≫ f₁) (by simp [← h₁])) (Over.homMk (g ≫ f₂) (by simp [← h₂]))
      (by ext; rfl) (by ext; rfl)
    have := (c.pullHom_over _ _ _ _ _ _ _ _).symm.trans h
    exact this
  hom_self W q i g h := D'.hom_self _ _ (by ext; exact h)
  hom_comp W q i₁ i₂ i₃ f₁ f₂ f₃ h₁ h₂ h₃ := D'.hom_comp _ _ _ _ _ _ _

/-- The values of a descent datum over `X` are those of the underlying descent datum. -/
theorem descentOfOver_hom (D' : (c.over X).pseudofunctor.DescentData f) {W : Over X} (q : W ⟶ Y)
    {i₁ i₂ : ι} (f₁ : W ⟶ Z i₁) (f₂ : W ⟶ Z i₂) (h₁ : f₁ ≫ f i₁ = q) (h₂ : f₂ ≫ f i₂ = q) :
    (c.descentOfOver f D').hom q.left f₁.left f₂.left (congrArg left h₁) (congrArg left h₂) =
      D'.hom q f₁ f₂ h₁ h₂ := by
  obtain ⟨W, w, rfl⟩ := W.mk_surjective
  obtain ⟨q, rfl, rfl⟩ : ∃ (q' : W ⟶ Y.left) (e : q' ≫ Y.hom = w), q = Over.homMk q' e :=
    ⟨q.left, Over.w q, rfl⟩
  rfl

variable {f} in
/-- Two descent data over `X` with the same objects and the same maps are equal. -/
theorem descentData_ext {D₁ D₂ : (c.over X).pseudofunctor.DescentData f} (h : D₁.obj = D₂.obj)
    (h' : ∀ ⦃W : Over X⦄ (q : W ⟶ Y) ⦃i₁ i₂ : ι⦄ (f₁ : W ⟶ Z i₁) (f₂ : W ⟶ Z i₂)
      (h₁ : f₁ ≫ f i₁ = q) (h₂ : f₂ ≫ f i₂ = q),
      HEq (D₁.hom q f₁ f₂ h₁ h₂) (D₂.hom q f₁ f₂ h₁ h₂)) : D₁ = D₂ := by
  obtain ⟨o₁, m₁, _, _, _⟩ := D₁
  obtain ⟨o₂, m₂, _, _, _⟩ := D₂
  obtain rfl : o₁ = o₂ := h
  obtain rfl : m₁ = m₂ := by
    funext W q i₁ i₂ f₁ f₂ h₁ h₂
    exact eq_of_heq (h' q f₁ f₂ h₁ h₂)
  rfl

variable {f} in
/-- The identification of equal descent data is the one of their objects. -/
theorem eqToHom_hom {D₁ D₂ : (c.over X).pseudofunctor.DescentData f} (h : D₁ = D₂) (i : ι) :
    (eqToHom h).hom i = eqToHom (by rw [h]) := by
  subst h
  rfl

/-- Descent data over `X` are the same as descent data for the underlying family of maps. -/
instance isEquivalence_descentOver : (c.descentOver f).IsEquivalence where
  faithful := ⟨fun h ↦ DescentData.hom_ext fun i ↦ congrArg (fun φ ↦ φ.hom i) h⟩
  full := ⟨fun ψ ↦ ⟨{
    hom := ψ.hom
    comm := fun W q i₁ i₂ f₁ f₂ h₁ h₂ ↦
      ψ.comm (Over.homMk q : Over.mk (q ≫ Y.hom) ⟶ Y) (Over.homMk f₁ (by simp [← h₁]))
        (Over.homMk f₂ (by simp [← h₂])) (by ext; exact h₁) (by ext; exact h₂) }, rfl⟩⟩
  essSurj := ⟨fun D' ↦ ⟨c.descentOfOver f D', ⟨eqToIso (c.descentData_ext rfl
    fun _ q _ _ f₁ f₂ h₁ h₂ ↦ heq_of_eq (c.descentOfOver_hom f D' q f₁ f₂ h₁ h₂))⟩⟩⟩

/-- The descent data of an object, over `X` and for the underlying family of maps, agree. -/
theorem toDescentData_comp_descentOver :
    c.pseudofunctor.toDescentData (fun i ↦ (f i).left) ⋙ c.descentOver f =
      (c.over X).pseudofunctor.toDescentData f := by
  refine CategoryTheory.Functor.ext (fun M ↦ c.descentData_ext rfl
    fun W q i₁ i₂ f₁ f₂ h₁ h₂ ↦ heq_of_eq ?_) fun M N φ ↦ DescentData.hom_ext fun i ↦ ?_
  · subst h₁
    exact congrArg₂ (fun a b ↦ a.inv.toNatTrans.app M ≫ b.hom.toNatTrans.app M)
      (c.mapComp'_over f₁ (f i₁) _ rfl).symm (c.mapComp'_over f₂ (f i₂) _ h₂).symm
  · rw [DescentData.comp_hom, DescentData.comp_hom, c.eqToHom_hom, c.eqToHom_hom]
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The restriction of a stack to the objects over `X` is a stack. -/
theorem isStack_over {J : GrothendieckTopology C} [c.pseudofunctor.IsStack J] :
    (c.over X).pseudofunctor.IsStack (J.over X) :=
  .of_isStackFor fun Y R hR ↦ by
    let f (i : R.arrows.category) := i.obj.hom
    have : (c.pseudofunctor.toDescentData fun i ↦ (f i).left).IsEquivalence :=
      c.pseudofunctor.isEquivalence_toDescentData (J := J) _ (by
        rwa [← Sieve.overEquiv_ofArrows, Sieve.ofArrows_category, ← J.mem_over_iff])
    rw [isStackFor_iff, ← c.toDescentData_comp_descentOver]
    exact Functor.isEquivalence_trans (c.pseudofunctor.toDescentData fun i ↦ (f i).left)
      (c.descentOver f)

end ComplementaryLemmas.CoherentPullback
