import Canon.Lemmas.CategoryTheory.Monoidal.PulledValues
import Canon.Lemmas.CategoryTheory.Monoidal.StrictPullback

/-!
# Couniversal arrows from exterior products

Let symmetric monoidal categories with pullback functors be given over the objects of a category, a
functor `M` to the objects over `O`, and a family of spans with maps to `O`.  Couniversal arrows
from the exterior products of an object `c` with the values of `M` on an endofunctor, to the values
of `M`, pull back along a map of these spans, and they stay compatible with automorphisms.

## Main definitions and results

* `CategoryTheory.TensorPullback.CouniversalArrows`: the couniversal arrows.
* `CategoryTheory.TensorPullback.CouniversalArrows.pull`: their pullbacks.
* `CategoryTheory.TensorPullback.CouniversalArrows.IsNaturalAlong.pull`,
  `CategoryTheory.TensorPullback.CouniversalArrows.IsCompatible.pull`: automorphisms of the spans.
-/

universe v₁ v₂ u₁ u₂

noncomputable section

namespace CategoryTheory.TensorPullback

open MonoidalCategory

variable {S : Type u₁} [Category.{v₁} S] {𝒜 : S → Type u₂} [∀ A, Category.{v₂} (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)]

/-- The identification of an object with its pullback along the identity. -/
theorem idIso_along_comp {F : TensorPullback 𝒜} {T : Type*} [Category* T] {G : T ⥤ S} {A : T}
    {Y : S} {c : 𝒜 (G.obj A)} {c₀ : 𝒜 Y} {q : G.obj A ⟶ Y} (κ : c ⟶ (F.map q).obj c₀)
    (w : G.map (𝟙 A) ≫ q = q) : ((F.along G).idIso c).hom ≫ (F.map (G.map (𝟙 A))).map κ ≫
      (F.comp w).hom.app c₀ = κ := by
  have key {s : G.obj A ⟶ G.obj A} (hs : s = 𝟙 _) {j : c ⟶ (F.map s).obj c} {w₀ : s ≫ s = s}
      (hj : (F.map s).map j = (F.comp w₀).inv.app c) (w : s ≫ q = q) :
      j ≫ (F.map s).map κ ≫ (F.comp w).hom.app c₀ = κ := by
    subst hs
    obtain rfl := (F.map (𝟙 (G.obj A))).map_injective (hj.trans (F.map_idIso_id c).symm)
    rw [← Category.assoc, idIso_naturality, Category.assoc, idIso_comp, Category.comp_id]
  exact key (G.map_id A) ((F.along G).map_idIso_id c) w

section Along

variable {F : TensorPullback 𝒜} {T : Type*} [Category* T] {G : T ⥤ S} {V V' A A' B B' : T}
  {t : V ⟶ A} {t' : V' ⟶ A'} {s : V ⟶ V'} {r : A ⟶ A'} {t₁ : V ⟶ B} {t₁' : V' ⟶ B'} {r₁ : B ⟶ B'}
  (ht : s ≫ t' = t ≫ r) (ht₁ : s ≫ t₁' = t₁ ≫ r₁)

include ht in
theorem map_square : G.map s ≫ G.map t' = G.map t ≫ G.map r := by
  rw [← G.map_comp, ← G.map_comp, ht]

variable {a : 𝒜 (G.obj A)} {a' : 𝒜 (G.obj A')} (f : a ⟶ (F.map (G.map r)).obj a')

theorem squareArrow_along :
    squareArrow (F := F.along G) ht f = squareArrow (F := F) (map_square ht) f := by
  have key {h : G.obj V ⟶ G.obj A'} (w : G.map t ≫ G.map r = h) (w' : G.map s ≫ G.map t' = h) :
      squareArrow (F := F) (map_square ht) f =
        (F.map (G.map t)).map f ≫ (F.comp w).hom.app a' ≫ (F.comp w').inv.app a' := by
    subst w
    rfl
  exact (key _ _).symm

theorem pullExterior_along {b : 𝒜 (G.obj B)} {b' : 𝒜 (G.obj B')}
    (f₁ : b ⟶ (F.map (G.map r₁)).obj b') {z : 𝒜 (G.obj V)} {z' : 𝒜 (G.obj V')}
    (θ : (F.map (G.map t')).obj a' ⊗ (F.map (G.map t₁')).obj b' ⟶ z')
    (g : (F.map (G.map s)).obj z' ⟶ z) : pullExterior (F := F.along G) ht ht₁ f f₁ θ g =
      pullExterior (F := F) (map_square ht) (map_square ht₁) f f₁ θ g :=
  congrArg (· ≫ _) (congrArg₂ (· ⊗ₘ ·) (squareArrow_along ht f) (squareArrow_along ht₁ f₁))

end Along

section

variable (F : TensorPullback 𝒜) {κ : Type*} {O Y : S} {Z V : κ → S} (p : ∀ j, V j ⟶ Y)
  (p₁ : ∀ j, V j ⟶ Z j) (z : ∀ j, Z j ⟶ O) (v : ∀ j, V j ⟶ O) {C : Type*} [Category* C]
  (M : C ⥤ 𝒜 O) (c : 𝒜 Y) (R : C ⥤ C)

/-- Couniversal arrows to the values of a functor `M` from the exterior products of an object `c`
with the values of `M` on another functor. -/
structure CouniversalArrows where
  /-- The arrows. -/
  arrow (j : κ) (X : C) : (F.map (p j)).obj c ⊗ (F.map (p₁ j)).obj ((F.map (z j)).obj
    (M.obj (R.obj X))) ⟶ (F.map (v j)).obj (M.obj X)
  bijective (j : κ) (X : C) (a : 𝒜 (Z j)) : Function.Bijective
    fun g : a ⟶ (F.map (z j)).obj (M.obj (R.obj X)) => _ ◁ (F.map (p₁ j)).map g ≫ arrow j X
  natural (j : κ) {X X' : C} (f : X ⟶ X') : _ ◁ (F.map (p₁ j)).map ((F.map (z j)).map
    (M.map (R.map f))) ≫ arrow j X' = arrow j X ≫ (F.map (v j)).map (M.map f)

end

namespace CouniversalArrows

variable {F : TensorPullback 𝒜} {κ : Type*} {O Y : S} {Z V : κ → S} {p : ∀ j, V j ⟶ Y}
  {p₁ : ∀ j, V j ⟶ Z j} {z : ∀ j, Z j ⟶ O} {v : ∀ j, V j ⟶ O} {C : Type*} [Category* C]
  {M : C ⥤ 𝒜 O} {c c' : 𝒜 Y} {R R' : C ⥤ C} (θ : CouniversalArrows F p p₁ z v M c R)

/-- The arrows over one span do not change along an automorphism that keeps `c`. -/
def IsNaturalAlong {j : κ} {r : Z j ⟶ Z j} {s : V j ⟶ V j} (hs : s ≫ p j = p j ≫ 𝟙 Y)
    (hs₁ : s ≫ p₁ j = p₁ j ≫ r) (hr : r ≫ z j = z j) (hv : s ≫ v j = v j) : Prop :=
  ∀ X, pullExterior hs hs₁ (F.idIso c).hom ((F.comp hr).inv.app (M.obj (R.obj X))) (θ.arrow j X)
    ((F.comp hv).hom.app (M.obj X)) = θ.arrow j X

/-- Along automorphisms of the spans that change `c`, two systems of arrows are compatible with a
map of the values of the endofunctors. -/
def IsCompatible (θ' : CouniversalArrows F p p₁ z v M c' R') {r : Y ⟶ Y} (f : c ⟶ (F.map r).obj c')
    {s : ∀ j, V j ⟶ V j} (hs : ∀ j, s j ≫ p j = p j ≫ r) (hs₁ : ∀ j, s j ≫ p₁ j = p₁ j ≫ 𝟙 (Z j))
    (hv : ∀ j, s j ≫ v j = v j) {X : C} (ρ : R'.obj X ⟶ R.obj X) : Prop :=
  ∀ j, _ ◁ (F.map (p₁ j)).map ((F.map (z j)).map (M.map ρ)) ≫ θ.arrow j X =
    pullExterior (hs j) (hs₁ j) f ((F.comp (Category.id_comp (z j))).inv.app (M.obj (R'.obj X)))
      (θ'.arrow j X) ((F.comp (hv j)).hom.app (M.obj X))

section Pull

variable {T : Type*} [Category* T] {G : T ⥤ S} {U A : T} {B V' : κ → T} {t : ∀ j, V' j ⟶ A}
  {t₁ : ∀ j, V' j ⟶ B j} {b : ∀ j, B j ⟶ U} {m : ∀ j, V' j ⟶ U} {o : G.obj U ⟶ O}
  {M' : C ⥤ 𝒜 (G.obj U)} (i : M' ≅ M ⋙ F.map o) {q₀ : G.obj A ⟶ Y} {q₁ : ∀ j, G.obj (B j) ⟶ Z j}
  {q : ∀ j, G.obj (V' j) ⟶ V j} (hq : ∀ j, q j ≫ p j = G.map (t j) ≫ q₀)
  (hq₁ : ∀ j, q j ≫ p₁ j = G.map (t₁ j) ≫ q₁ j) (hz : ∀ j, G.map (b j) ≫ o = q₁ j ≫ z j)
  (hv : ∀ j, G.map (m j) ≫ o = q j ≫ v j) {c₁ : 𝒜 (G.obj A)} (κ₁ : c₁ ⟶ (F.map q₀).obj c)

/-- The pullbacks of the arrows. -/
def pullArrow (j : κ) (X : C) : ((F.along G).map (t j)).obj c₁ ⊗ ((F.along G).map (t₁ j)).obj
    (((F.along G).map (b j)).obj (M'.obj (R.obj X))) ⟶ ((F.along G).map (m j)).obj (M'.obj X) :=
  pullFrom (F := F) (hq j) (hq₁ j) (hz j) rfl rfl (hv j) κ₁ (i.hom.app (R.obj X)) (i.inv.app X)
    (θ.arrow j X)

/-- Couniversal arrows over other bases. -/
def pull (h : ∀ j X a, Function.Bijective
      fun g : a ⟶ ((F.along G).map (b j)).obj (M'.obj (R.obj X)) =>
        _ ◁ ((F.along G).map (t₁ j)).map g ≫ θ.pullArrow i hq hq₁ hz hv κ₁ j X) :
    CouniversalArrows (F.along G) t t₁ b m M' c₁ R where
  arrow := θ.pullArrow i hq hq₁ hz hv κ₁
  bijective := h
  natural j X X' f := by
    refine (whiskerLeft_comp_pullFrom (F := F) (hq j) (hq₁ j) (hz j) rfl rfl (hv j) κ₁
      (i.hom.naturality (R.map f)) _ _).trans ?_
    rw [θ.natural]
    exact (pullFrom_comp_map (F := F) (hq j) (hq₁ j) (hz j) rfl rfl (hv j) κ₁ _
      (i.inv.naturality f).symm _).symm

variable {i hq hq₁ hz hv κ₁} {h : ∀ j X a, Function.Bijective
      fun g : a ⟶ ((F.along G).map (b j)).obj (M'.obj (R.obj X)) =>
        _ ◁ ((F.along G).map (t₁ j)).map g ≫ θ.pullArrow i hq hq₁ hz hv κ₁ j X}

theorem IsNaturalAlong.pull {j : κ} {r : Z j ⟶ Z j} {s : V j ⟶ V j} {hs : s ≫ p j = p j ≫ 𝟙 Y}
    {hs₁ : s ≫ p₁ j = p₁ j ≫ r} {hr : r ≫ z j = z j} {hv' : s ≫ v j = v j}
    (H : θ.IsNaturalAlong hs hs₁ hr hv') {r' : B j ⟶ B j} {s' : V' j ⟶ V' j}
    (ht : s' ≫ t j = t j ≫ 𝟙 A) (ht₁ : s' ≫ t₁ j = t₁ j ≫ r') (hb : r' ≫ b j = b j)
    (hm : s' ≫ m j = m j) (e : q₁ j ≫ r = G.map r' ≫ q₁ j) (e' : q j ≫ s = G.map s' ≫ q j) :
    (θ.pull i hq hq₁ hz hv κ₁ h).IsNaturalAlong ht ht₁ hb hm := by
  intro X
  refine (pullExterior_along (F := F) ht ht₁ _ _ _ _).trans ?_
  exact (pullExterior_pullFrom (F := F) (hq j) (hq₁ j) (hz j) rfl rfl (hv j) κ₁ (hq j) (hq₁ j)
    (hz j) rfl rfl (hv j) κ₁ (map_square ht) (map_square ht₁)
    ((G.map_comp _ _).symm.trans (congrArg G.map hb))
    ((G.map_comp _ _).symm.trans (congrArg G.map hm))
    hs hs₁ hr hv' (Category.comp_id q₀) (by rw [G.map_id, Category.id_comp]) e e'
    ((idIso_along_comp κ₁ _).trans (by rw [map_idIso, Category.comp_id])) (i.hom.app (R.obj X))
      (i.inv.app X) (θ.arrow j X)).trans
      (congrArg (pullFrom (F := F) (hq j) (hq₁ j) (hz j) rfl rfl (hv j) κ₁ _ _) (H X))

theorem IsCompatible.pull {c' : 𝒜 Y} {R' : C ⥤ C} {θ' : CouniversalArrows F p p₁ z v M c' R'}
    {r : Y ⟶ Y} {f : c ⟶ (F.map r).obj c'}
    {s : ∀ j, V j ⟶ V j} {hs : ∀ j, s j ≫ p j = p j ≫ r} {hs₁ : ∀ j, s j ≫ p₁ j = p₁ j ≫ 𝟙 (Z j)}
    {hv' : ∀ j, s j ≫ v j = v j} {X : C} {ρ : R'.obj X ⟶ R.obj X}
    (H : θ.IsCompatible θ' f hs hs₁ hv' ρ)
    {c₁' : 𝒜 (G.obj A)} {κ₁' : c₁' ⟶ (F.map q₀).obj c'} {h' : ∀ j X a, Function.Bijective
      fun g : a ⟶ ((F.along G).map (b j)).obj (M'.obj (R'.obj X)) =>
        _ ◁ ((F.along G).map (t₁ j)).map g ≫ θ'.pullArrow i hq hq₁ hz hv κ₁' j X}
    {r' : A ⟶ A} {f' : c₁ ⟶ ((F.along G).map r').obj c₁'} {s' : ∀ j, V' j ⟶ V' j}
    (ht : ∀ j, s' j ≫ t j = t j ≫ r') (ht₁ : ∀ j, s' j ≫ t₁ j = t₁ j ≫ 𝟙 (B j))
    (hm : ∀ j, s' j ≫ m j = m j) {w : G.obj A ⟶ Y} (hw : q₀ ≫ r = w) (hw' : G.map r' ≫ q₀ = w)
    (e' : ∀ j, q j ≫ s j = G.map (s' j) ≫ q j)
    (hf : f' ≫ (F.map (G.map r')).map κ₁' ≫ (F.comp hw').hom.app c' =
      κ₁ ≫ (F.map q₀).map f ≫ (F.comp hw).hom.app c') :
    (θ.pull i hq hq₁ hz hv κ₁ h).IsCompatible (θ'.pull i hq hq₁ hz hv κ₁' h') f' ht ht₁ hm ρ := by
  intro j
  refine (whiskerLeft_comp_pullFrom (F := F) (hq j) (hq₁ j) (hz j) rfl rfl (hv j) κ₁
    (i.hom.naturality ρ) _ _).trans ((congrArg (pullFrom (F := F) (hq j) (hq₁ j) (hz j) rfl rfl
      (hv j) κ₁ _ _) (H j)).trans ?_)
  refine Eq.trans ?_ (pullExterior_along (F := F) (ht j) (ht₁ j) _ _ _ _).symm
  exact (pullExterior_pullFrom (F := F) (hq j) (hq₁ j) (hz j) rfl rfl (hv j) κ₁ (hq j) (hq₁ j)
    (hz j) rfl rfl (hv j) κ₁' (map_square (ht j)) (map_square (ht₁ j))
    ((G.map_comp _ _).symm.trans (congrArg G.map (Category.id_comp _)))
    ((G.map_comp _ _).symm.trans (congrArg G.map (hm j)))
    (hs j) (hs₁ j) (Category.id_comp _) (hv' j) hw hw'
    (by rw [G.map_id, Category.id_comp, Category.comp_id])
    (e' j) hf (i.hom.app (R'.obj X)) (i.inv.app X) (θ'.arrow j X)).symm

end Pull

end CouniversalArrows

end CategoryTheory.TensorPullback

end
