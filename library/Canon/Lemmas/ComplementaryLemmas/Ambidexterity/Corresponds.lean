import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# 2-morphisms that correspond under squares

Let `s : a ⟶ a'` and `t : b ⟶ b'` be 1-morphisms of a bicategory.  A *square* on `p : a ⟶ b` and
`p' : a' ⟶ b'` is an isomorphism `p ≫ t ≅ s ≫ p'`, and 2-morphisms `u : p ⟶ q` and `u' : p' ⟶ q'`
correspond under two squares when they commute with them.  Everything that is built from
corresponding 2-morphisms corresponds: composites, whiskerings, inverses, mates and conjugates.

## Main definitions

* `ComplementaryLemmas.Corresponds`: corresponding 2-morphisms.

## Main results

* `ComplementaryLemmas.Corresponds.mateEquiv_symm`, `ComplementaryLemmas.Corresponds.conjugateEquiv_symm`: mates
  and conjugates of corresponding 2-morphisms.
* `ComplementaryLemmas.Corresponds.counitOfDiagonal`: the counit that a unit for the diagonal gives.
* `ComplementaryLemmas.Corresponds.of_prism`: the comparisons of the ends of a prism correspond.
* `ComplementaryLemmas.Corresponds.comp_flatIso`: squares with vertical sides isomorphic to identities.
* `ComplementaryLemmas.Corresponds.exists_adjunction`: a 2-morphism that corresponds to a counit is a
  counit.
-/

universe w v u

open CategoryTheory Bicategory

namespace ComplementaryLemmas

variable {B : Type u} [Bicategory.{w, v} B] {a b c d a' b' c' d' : B}

/-- The pasting of two squares of 1-morphisms along a common side. -/
abbrev pasteIso {s : a ⟶ a'} {t : b ⟶ b'} {r : c ⟶ c'} {p : a ⟶ b} {p' : a' ⟶ b'} {q : b ⟶ c}
    {q' : b' ⟶ c'} (e : p ≫ t ≅ s ≫ p') (d : q ≫ r ≅ t ≫ q') : (p ≫ q) ≫ r ≅ s ≫ p' ≫ q' :=
  α_ p q r ≪≫ whiskerLeftIso p d ≪≫ (α_ p t q').symm ≪≫ whiskerRightIso e q' ≪≫ α_ s p' q'

/-- The square of two identities. -/
abbrev idSquare (s : a ⟶ a') : 𝟙 a ≫ s ≅ s ≫ 𝟙 a' := λ_ s ≪≫ (ρ_ s).symm

/-- The 2-morphisms `u` and `u'` *correspond* under two squares with the same vertical sides. -/
def Corresponds {s : a ⟶ a'} {t : b ⟶ b'} {p q : a ⟶ b} {p' q' : a' ⟶ b'} (e : p ≫ t ≅ s ≫ p')
    (d : q ≫ t ≅ s ≫ q') (u : p ⟶ q) (u' : p' ⟶ q') : Prop :=
  u ▷ t ≫ d.hom = e.hom ≫ s ◁ u'

namespace Corresponds

section

variable {s : a ⟶ a'} {t : b ⟶ b'} {r : c ⟶ c'} {o : d ⟶ d'} {p q m : a ⟶ b} {p' q' m' : a' ⟶ b'}
  {e : p ≫ t ≅ s ≫ p'} {d : q ≫ t ≅ s ≫ q'} {f : m ≫ t ≅ s ≫ m'}

/-- Identities correspond. -/
theorem id (e : p ≫ t ≅ s ≫ p') : Corresponds e e (𝟙 p) (𝟙 p') := by
  simp [Corresponds]

/-- Composites of corresponding 2-morphisms correspond. -/
theorem comp {u : p ⟶ q} {u' : p' ⟶ q'} {v : q ⟶ m} {v' : q' ⟶ m'} (h : Corresponds e d u u')
    (k : Corresponds d f v v') : Corresponds e f (u ≫ v) (u' ≫ v') := by
  unfold Corresponds at h k ⊢
  rw [comp_whiskerRight, Category.assoc, k, reassoc_of% h, whiskerLeft_comp]

/-- The inverses of corresponding isomorphisms correspond. -/
theorem inv {u : p ≅ q} {u' : p' ≅ q'} (h : Corresponds e d u.hom u'.hom) :
    Corresponds d e u.inv u'.inv := by
  unfold Corresponds at h ⊢
  rw [← cancel_epi (u.hom ▷ t), ← comp_whiskerRight_assoc, u.hom_inv_id, id_whiskerRight,
    Category.id_comp, reassoc_of% h, ← whiskerLeft_comp, u'.hom_inv_id, whiskerLeft_id,
    Category.comp_id]

/-- Whiskering on the left keeps the correspondence. -/
theorem whiskerLeft {x : c ⟶ a} {x' : c' ⟶ a'} (φ : x ≫ s ≅ r ≫ x') {u : p ⟶ q} {u' : p' ⟶ q'}
    (h : Corresponds e d u u') :
    Corresponds (pasteIso φ e) (pasteIso φ d) (x ◁ u) (x' ◁ u') := by
  unfold Corresponds at h ⊢
  simp only [pasteIso, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom,
    Category.assoc, whisker_assoc, Iso.inv_hom_id_assoc]
  rw [← whiskerLeft_comp_assoc, h, whiskerLeft_comp_assoc]
  simp only [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right]

/-- Whiskering on the right keeps the correspondence. -/
theorem whiskerRight {x : b ⟶ c} {x' : b' ⟶ c'} {u : p ⟶ q} {u' : p' ⟶ q'}
    (h : Corresponds e d u u') (φ : x ≫ r ≅ t ≫ x') :
    Corresponds (pasteIso e φ) (pasteIso d φ) (u ▷ x) (u' ▷ x') := by
  unfold Corresponds at h ⊢
  simp only [pasteIso, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom,
    Category.assoc, associator_naturality_left_assoc]
  rw [← whisker_exchange_assoc, associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, h,
    comp_whiskerRight_assoc, whisker_assoc_assoc, Iso.inv_hom_id, Category.comp_id]

end

section

variable {s : a ⟶ a'} {t : b ⟶ b'} {r : c ⟶ c'} {o : d ⟶ d'} {p : a ⟶ b} {p' : a' ⟶ b'}
  {q : b ⟶ c} {q' : b' ⟶ c'} {m : c ⟶ d} {m' : c' ⟶ d'}

/-- Associators correspond. -/
theorem associator (e : p ≫ t ≅ s ≫ p') (f : q ≫ r ≅ t ≫ q') (g : m ≫ o ≅ r ≫ m') :
    Corresponds (pasteIso (pasteIso e f) g) (pasteIso e (pasteIso f g)) (α_ p q m).hom
      (α_ p' q' m').hom := by
  unfold Corresponds
  simp only [pasteIso, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom,
    Category.assoc]
  bicategory

/-- Left unitors correspond. -/
theorem leftUnitor (e : p ≫ t ≅ s ≫ p') :
    Corresponds (pasteIso (idSquare s) e) e (λ_ p).hom (λ_ p').hom := by
  unfold Corresponds
  simp only [pasteIso, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom,
    Category.assoc]
  bicategory

/-- Right unitors correspond. -/
theorem rightUnitor (e : p ≫ t ≅ s ≫ p') :
    Corresponds (pasteIso e (idSquare t)) e (ρ_ p).hom (ρ_ p').hom := by
  unfold Corresponds
  simp only [pasteIso, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom,
    Category.assoc]
  bicategory

end

section

variable {s : a ⟶ a'} {t : b ⟶ b'} {l : a ⟶ b} {r : b ⟶ a} {l' : a' ⟶ b'} {r' : b' ⟶ a'}

/-- The units of two adjunctions correspond when the squares are mates. -/
theorem unit {A : Bicategory.Adjunction l r} {A' : Bicategory.Adjunction l' r'}
    {e : l ≫ t ≅ s ≫ l'} {f : r ≫ s ≅ t ≫ r'} (h : mateEquiv A A' e.inv = f.hom) :
    Corresponds (idSquare s) (pasteIso e f) A.unit A'.unit := by
  rw [mateEquiv_eq_iff, Adjunction.homEquiv₁_symm_apply, Adjunction.homEquiv₂_apply] at h
  unfold Corresponds
  have h' := (λ_ s).hom ≫= h =≫ ((α_ _ _ _).inv ≫ e.hom ▷ r' ≫ (α_ _ _ _).hom)
  simp only [Category.assoc, Iso.hom_inv_id_assoc, inv_hom_whiskerRight_assoc, Iso.inv_hom_id,
    Category.comp_id] at h'
  simp only [pasteIso, idSquare, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom, Category.assoc, h']

/-- The counits of two adjunctions correspond when the squares are mates. -/
theorem counit {A : Bicategory.Adjunction l r} {A' : Bicategory.Adjunction l' r'}
    {e : l ≫ t ≅ s ≫ l'} {f : r ≫ s ≅ t ≫ r'} (h : mateEquiv A A' e.inv = f.hom) :
    Corresponds (pasteIso f e) (idSquare t) A.counit A'.counit := by
  have h' : A'.homEquiv₂ ((α_ _ _ _).hom ≫ A.homEquiv₁ e.inv) = f.hom := by
    rw [← h, mateEquiv_apply, Adjunction.homEquiv₁_apply, Adjunction.homEquiv₁_apply,
      Adjunction.homEquiv₂_apply, Adjunction.homEquiv₂_apply]
    bicategory
  rw [← Equiv.eq_symm_apply, Adjunction.homEquiv₁_apply, Adjunction.homEquiv₂_symm_apply] at h'
  unfold Corresponds
  have h'' := ((α_ _ _ _).hom ≫ r ◁ e.hom ≫ (α_ _ _ _).inv) ≫= h' =≫ (ρ_ t).inv
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id,
    whiskerLeft_hom_inv_assoc, Iso.hom_inv_id_assoc] at h''
  simp only [pasteIso, idSquare, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom, Category.assoc, h'']

end

section

variable {sa : a ⟶ a'} {sb : b ⟶ b'} {sc : c ⟶ c'} {sd : d ⟶ d'} {l₁ : a ⟶ b} {r₁ : b ⟶ a}
  {l₁' : a' ⟶ b'} {r₁' : b' ⟶ a'} {l₂ : c ⟶ d} {r₂ : d ⟶ c} {l₂' : c' ⟶ d'} {r₂' : d' ⟶ c'}
  {g : a ⟶ c} {g' : a' ⟶ c'} {h : b ⟶ d} {h' : b' ⟶ d'}
  {A₁ : Bicategory.Adjunction l₁ r₁} {A₁' : Bicategory.Adjunction l₁' r₁'}
  {A₂ : Bicategory.Adjunction l₂ r₂} {A₂' : Bicategory.Adjunction l₂' r₂'}
  {e₁ : l₁ ≫ sb ≅ sa ≫ l₁'} {f₁ : r₁ ≫ sa ≅ sb ≫ r₁'}
  {e₂ : l₂ ≫ sd ≅ sc ≫ l₂'} {f₂ : r₂ ≫ sc ≅ sd ≫ r₂'}
  {eg : g ≫ sc ≅ sa ≫ g'} {eh : h ≫ sd ≅ sb ≫ h'}

/-- The mates of corresponding 2-morphisms correspond. -/
theorem mateEquiv_symm (h₁ : mateEquiv A₁ A₁' e₁.inv = f₁.hom)
    (h₂ : mateEquiv A₂ A₂' e₂.inv = f₂.hom) {β : r₁ ≫ g ⟶ h ≫ r₂} {β' : r₁' ≫ g' ⟶ h' ≫ r₂'}
    (hβ : Corresponds (pasteIso f₁ eg) (pasteIso eh f₂) β β') :
    Corresponds (pasteIso eg e₂) (pasteIso e₁ eh) ((mateEquiv A₁ A₂).symm β)
      ((mateEquiv A₁' A₂').symm β') := by
  rw [mateEquiv_symm_apply, mateEquiv_symm_apply, Adjunction.homEquiv₂_symm_apply,
    Adjunction.homEquiv₂_symm_apply, Adjunction.homEquiv₁_symm_apply,
    Adjunction.homEquiv₁_symm_apply]
  exact ((((leftUnitor eg).inv.comp (((unit h₁).whiskerRight eg).comp ((associator _ _ _).comp
    (hβ.whiskerLeft e₁)))).comp (associator _ _ _).inv).whiskerRight e₂).comp
    ((associator _ _ _).comp (((counit h₂).whiskerLeft _).comp (rightUnitor _)))

end

section

variable {s : a ⟶ a'} {t : b ⟶ b'} {l₁ : a ⟶ b} {r₁ : b ⟶ a} {l₁' : a' ⟶ b'} {r₁' : b' ⟶ a'}
  {A₁ : Bicategory.Adjunction l₁ r₁} {A₁' : Bicategory.Adjunction l₁' r₁'}
  {e₁ : l₁ ≫ t ≅ s ≫ l₁'} {f₁ : r₁ ≫ s ≅ t ≫ r₁'}

/-- The conjugates of corresponding 2-morphisms correspond. -/
theorem conjugateEquiv_symm {l₂ : a ⟶ b} {r₂ : b ⟶ a} {l₂' : a' ⟶ b'} {r₂' : b' ⟶ a'}
    {A₂ : Bicategory.Adjunction l₂ r₂} {A₂' : Bicategory.Adjunction l₂' r₂'}
    {e₂ : l₂ ≫ t ≅ s ≫ l₂'} {f₂ : r₂ ≫ s ≅ t ≫ r₂'} (h₁ : mateEquiv A₁ A₁' e₁.inv = f₁.hom)
    (h₂ : mateEquiv A₂ A₂' e₂.inv = f₂.hom) {β : r₁ ⟶ r₂} {β' : r₁' ⟶ r₂'}
    (hβ : Corresponds f₁ f₂ β β') :
    Corresponds e₂ e₁ ((conjugateEquiv A₁ A₂).symm β) ((conjugateEquiv A₁' A₂').symm β') := by
  rw [conjugateEquiv_symm_apply, conjugateEquiv_symm_apply]
  exact (leftUnitor e₂).inv.comp ((mateEquiv_symm h₁ h₂ (eg := idSquare s) (eh := idSquare t)
    ((rightUnitor f₁).comp (hβ.comp (leftUnitor f₂).inv))).comp (rightUnitor e₁))

/-- Squares of mates compose. -/
theorem mateEquiv_paste {r : c ⟶ c'} {l₂ : b ⟶ c} {r₂ : c ⟶ b} {l₂' : b' ⟶ c'} {r₂' : c' ⟶ b'}
    {A₂ : Bicategory.Adjunction l₂ r₂} {A₂' : Bicategory.Adjunction l₂' r₂'}
    {e₂ : l₂ ≫ r ≅ t ≫ l₂'} {f₂ : r₂ ≫ t ≅ r ≫ r₂'} (h₁ : mateEquiv A₁ A₁' e₁.inv = f₁.hom)
    (h₂ : mateEquiv A₂ A₂' e₂.inv = f₂.hom) :
    mateEquiv (A₁.comp A₂) (A₁'.comp A₂') (pasteIso e₁ e₂).inv = (pasteIso f₂ f₁).hom := by
  have h := mateEquiv_hcomp A₁ A₁' A₂ A₂' e₁.inv e₂.inv
  rw [h₁, h₂] at h
  simpa [leftAdjointSquare.hcomp, rightAdjointSquare.hcomp] using h

/-- Squares of identities are mates. -/
theorem mateEquiv_idSquare (s : a ⟶ a') :
    mateEquiv (Adjunction.id a) (Adjunction.id a') (idSquare s).inv = (idSquare s).hom := by
  rw [mateEquiv_apply']
  simp only [idSquare, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom, Adjunction.id]
  bicategory

/-- Two squares are mates when the counits correspond. -/
theorem mateEquiv_of_counit
    (h : Corresponds (pasteIso f₁ e₁) (idSquare t) A₁.counit A₁'.counit) :
    mateEquiv A₁ A₁' e₁.inv = f₁.hom := by
  have h' : A₁'.homEquiv₂ ((α_ _ _ _).hom ≫ A₁.homEquiv₁ e₁.inv) =
      mateEquiv A₁ A₁' e₁.inv := by
    rw [mateEquiv_apply, Adjunction.homEquiv₁_apply, Adjunction.homEquiv₁_apply,
      Adjunction.homEquiv₂_apply, Adjunction.homEquiv₂_apply]
    bicategory
  rw [← h', ← Equiv.eq_symm_apply, Adjunction.homEquiv₁_apply, Adjunction.homEquiv₂_symm_apply]
  unfold Corresponds at h
  simp only [pasteIso, idSquare, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom, Category.assoc] at h
  have h'' := ((α_ _ _ _).hom ≫ r₁ ◁ e₁.inv ≫ (α_ _ _ _).inv) ≫= h =≫ (ρ_ t).hom
  simpa using h''

/-- The inverses of corresponding invertible 2-morphisms correspond. -/
theorem isIso_inv {p q : a ⟶ b} {p' q' : a' ⟶ b'} {e : p ≫ t ≅ s ≫ p'} {d : q ≫ t ≅ s ≫ q'}
    {u : p ⟶ q} {u' : p' ⟶ q'} [IsIso u] [IsIso u'] (h : Corresponds e d u u') :
    Corresponds d e (CategoryTheory.inv u) (CategoryTheory.inv u') :=
  inv (u := asIso u) (u' := asIso u') h

end

section

variable {x y p x' y' p' : B} {U : x ⟶ x'} {V : y ⟶ y'} {W : p ⟶ p'} {fs : x ⟶ y} {fp : y ⟶ x}
  {fs' : x' ⟶ y'} {fp' : y' ⟶ x'} {as : p ⟶ x} {ap : x ⟶ p} {as' : p' ⟶ x'} {ap' : x' ⟶ p'}
  {bp : x ⟶ p} {bp' : x' ⟶ p'} {hp : y ⟶ p} {hp' : y' ⟶ p'} {ds : x ⟶ p} {dp : p ⟶ x}
  {ds' : x' ⟶ p'} {dp' : p' ⟶ x'} {is : x ⟶ x} {ip : x ⟶ x} {is' : x' ⟶ x'} {ip' : x' ⟶ x'}
  {F : Bicategory.Adjunction fs fp} {F' : Bicategory.Adjunction fs' fp'}
  {A : Bicategory.Adjunction as ap} {A' : Bicategory.Adjunction as' ap'}
  {D : Bicategory.Adjunction ds dp} {D' : Bicategory.Adjunction ds' dp'}
  {I : Bicategory.Adjunction is ip} {I' : Bicategory.Adjunction is' ip'}
  {sf : fs ≫ V ≅ U ≫ fs'} {tf : fp ≫ U ≅ V ≫ fp'} {sa : as ≫ U ≅ W ≫ as'}
  {ta : ap ≫ W ≅ U ≫ ap'} {tb : bp ≫ W ≅ U ≫ bp'} {th : hp ≫ W ≅ V ≫ hp'}
  {sd : ds ≫ W ≅ U ≫ ds'} {td : dp ≫ U ≅ W ≫ dp'} {si : is ≫ U ≅ U ≫ is'}
  {ti : ip ≫ U ≅ U ≫ ip'}
  {c₁ : hp ≅ fp ≫ ap} {c₁' : hp' ≅ fp' ≫ ap'} {c₂ : hp ≅ fp ≫ bp} {c₂' : hp' ≅ fp' ≫ bp'}
  {d₁ : ip ≅ ap ≫ dp} {d₁' : ip' ≅ ap' ≫ dp'} {d₂ : ip ≅ bp ≫ dp} {d₂' : ip' ≅ bp' ≫ dp'}
  {k : ip ≅ 𝟙 x} {k' : ip' ≅ 𝟙 x'}

/-- The 2-morphism `f^* f_! ⟶ π₁! π₂^* ⟶ π₁! δ_! δ^* π₂^* ≅ id` that a 2-morphism `id ⟶ δ_! δ^*` for
the diagonal `δ` of `f` gives: if the latter correspond, so do the former. -/
theorem counitOfDiagonal (hF : mateEquiv F F' sf.inv = tf.hom) (hA : mateEquiv A A' sa.inv = ta.hom)
    (hD : mateEquiv D D' sd.inv = td.hom) (hI : mateEquiv I I' si.inv = ti.hom)
    (h₁ : Corresponds th (pasteIso tf ta) c₁.hom c₁'.hom)
    (h₂ : Corresponds th (pasteIso tf tb) c₂.hom c₂'.hom)
    (k₁ : Corresponds ti (pasteIso ta td) d₁.hom d₁'.hom)
    (k₂ : Corresponds ti (pasteIso tb td) d₂.hom d₂'.hom)
    (hk : Corresponds ti (idSquare U) k.hom k'.hom)
    [IsIso ((mateEquiv F A).symm (c₂.inv ≫ c₁.hom))]
    [IsIso ((mateEquiv F' A').symm (c₂'.inv ≫ c₁'.hom))]
    {μ : 𝟙 p ⟶ dp ≫ ds} {μ' : 𝟙 p' ⟶ dp' ≫ ds'}
    (hμ : Corresponds (idSquare W) (pasteIso td sd) μ μ') :
    Corresponds (pasteIso sf tf) (idSquare U)
      (CategoryTheory.inv ((mateEquiv F A).symm (c₂.inv ≫ c₁.hom)) ≫
        bp ◁ ((λ_ _).inv ≫ μ ▷ _ ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫
        (d₂.inv ≫ k.hom) ▷ _ ≫ (λ_ _).hom ≫
        ((conjugateIsoEquiv I (D.comp A)).symm d₁).hom ≫
        ((conjugateIsoEquiv (Adjunction.id _) I).symm k.symm).hom)
      (CategoryTheory.inv ((mateEquiv F' A').symm (c₂'.inv ≫ c₁'.hom)) ≫
        bp' ◁ ((λ_ _).inv ≫ μ' ▷ _ ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫
        (d₂'.inv ≫ k'.hom) ▷ _ ≫ (λ_ _).hom ≫
        ((conjugateIsoEquiv I' (D'.comp A')).symm d₁').hom ≫
        ((conjugateIsoEquiv (Adjunction.id _) I').symm k'.symm).hom) := by
  refine (isIso_inv (mateEquiv_symm hF hA (h₂.inv.comp h₁))).comp ((((leftUnitor sa).inv.comp
    ((hμ.whiskerRight sa).comp (associator _ _ _))).whiskerLeft tb).comp
      ((associator _ _ _).inv.comp (((k₂.inv.comp hk).whiskerRight _).comp
        ((leftUnitor _).comp ?_))))
  refine comp (e := pasteIso sd sa) (d := si) ?_ ?_
  · exact conjugateEquiv_symm hI (mateEquiv_paste hD hA) k₁
  · exact conjugateEquiv_symm (mateEquiv_idSquare U) hI hk.inv

end

section

variable {x₀ x₁ x₂ x₀' x₁' x₂' : B} {w₀ : x₀ ⟶ x₀'} {w₁ : x₁ ⟶ x₁'} {w₂ : x₂ ⟶ x₂'} {a : x₁ ⟶ x₀}
  {b : x₂ ⟶ x₁} {c : x₂ ⟶ x₀} {a' : x₁' ⟶ x₀'} {b' : x₂' ⟶ x₁'} {c' : x₂' ⟶ x₀'} {da : x₁ ⟶ x₀'}
  {db : x₂ ⟶ x₁'} {dc : x₂ ⟶ x₀'}

/-- The comparisons `c ≅ b ≫ a` and `c' ≅ b' ≫ a'` of the ends of a prism correspond, if the
comparisons of the faces of its three 3-simplices agree. -/
theorem of_prism {κ : c ≅ b ≫ a} {κ' : c' ≅ b' ≫ a'} {m₀ : dc ≅ c ≫ w₀} {m₁ : dc ≅ w₂ ≫ c'}
    {n₀ : da ≅ a ≫ w₀} {n₁ : da ≅ w₁ ≫ a'} {r₀ : db ≅ b ≫ w₁} {r₁ : db ≅ w₂ ≫ b'} {s : dc ⟶ b ≫ da}
    {t : dc ⟶ db ≫ a'} (h₀ : m₀.hom ≫ κ.hom ▷ w₀ ≫ (α_ _ _ _).hom = s ≫ b ◁ n₀.hom)
    (h₁ : t ≫ r₀.hom ▷ a' ≫ (α_ _ _ _).hom = s ≫ b ◁ n₁.hom)
    (h₂ : t ≫ r₁.hom ▷ a' ≫ (α_ _ _ _).hom = m₁.hom ≫ w₂ ◁ κ'.hom) :
    Corresponds (m₀.symm ≪≫ m₁) (pasteIso (r₀.symm ≪≫ r₁) (n₀.symm ≪≫ n₁)) κ.hom κ'.hom := by
  have h₁' := h₁ =≫ ((α_ _ _ _).inv ≫ r₀.inv ▷ a' ≫ r₁.hom ▷ a' ≫ (α_ _ _ _).hom)
  simp only [Category.assoc, Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc, h₂] at h₁'
  unfold Corresponds
  rw [← cancel_epi m₀.hom]
  simp only [pasteIso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, reassoc_of% h₀,
    whiskerLeft_hom_inv_assoc, Iso.hom_inv_id_assoc, h₁']

end

section

variable {s : a ⟶ a'} {i : a ⟶ a} {i' : a' ⟶ a'}

/-- The comparisons of `i` and `i'` with the identities correspond under the square that two
comparisons with `s` give, by the unit laws. -/
theorem of_unit {φ : s ≅ i ≫ s} {φ' : s ≅ s ≫ i'} {k : i ⟶ 𝟙 a} {k' : i' ⟶ 𝟙 a'}
    (h : φ.hom ≫ k ▷ s ≫ (λ_ s).hom = 𝟙 s) (h' : φ'.hom ≫ s ◁ k' ≫ (ρ_ s).hom = 𝟙 s) :
    Corresponds (φ.symm ≪≫ φ') (idSquare s) k k' := by
  unfold Corresponds
  rw [← cancel_epi φ.hom, ← cancel_mono (ρ_ s).hom]
  simp only [idSquare, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, Iso.hom_inv_id_assoc, h, h']

end

end Corresponds

section

/-- The isomorphism `p ≅ p'` of a square whose vertical sides are isomorphic to identities. -/
abbrev flatIso {s : a ⟶ a} {t : b ⟶ b} (κ : s ≅ 𝟙 a) (ι : t ≅ 𝟙 b) {p p' : a ⟶ b}
    (e : p ≫ t ≅ s ≫ p') : p ≅ p' :=
  (ρ_ p).symm ≪≫ whiskerLeftIso p ι.symm ≪≫ e ≪≫ whiskerRightIso κ p' ≪≫ λ_ p'

variable {s : a ⟶ a} {t : b ⟶ b} {r : c ⟶ c} (κ : s ≅ 𝟙 a) (ι : t ≅ 𝟙 b) (υ : r ≅ 𝟙 c)

/-- Corresponding 2-morphisms agree under the isomorphisms of the squares. -/
theorem Corresponds.comp_flatIso {p q p' q' : a ⟶ b} {e : p ≫ t ≅ s ≫ p'} {d : q ≫ t ≅ s ≫ q'}
    {u : p ⟶ q} {u' : p' ⟶ q'} (h : Corresponds e d u u') :
    u ≫ (flatIso κ ι d).hom = (flatIso κ ι e).hom ≫ u' := by
  unfold Corresponds at h
  simp only [flatIso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc]
  rw [← leftUnitor_naturality, ← whisker_exchange_assoc, ← reassoc_of% h, whisker_exchange_assoc,
    rightUnitor_inv_naturality_assoc]

/-- The isomorphism of a square of identities. -/
theorem flatIso_idSquare : (flatIso κ κ (idSquare s)).hom = 𝟙 (𝟙 a) := by
  simp [flatIso, idSquare]

/-- The isomorphism of a square that two unit comparisons of `p` give. -/
theorem flatIso_of_unit {p : a ⟶ b} {φ : p ≅ p ≫ t} {ψ : p ≅ s ≫ p}
    (h : φ.hom ≫ p ◁ ι.hom ≫ (ρ_ p).hom = 𝟙 p) (k : ψ.hom ≫ κ.hom ▷ p ≫ (λ_ p).hom = 𝟙 p) :
    (flatIso κ ι (φ.symm ≪≫ ψ)).hom = 𝟙 p := by
  have h' := (φ ≪≫ whiskerLeftIso p ι ≪≫ ρ_ p).hom_inv_id
  rw [show (φ ≪≫ whiskerLeftIso p ι ≪≫ ρ_ p).hom = 𝟙 p from h, Category.id_comp] at h'
  simpa [flatIso, k] using h'

/-- The isomorphism of a pasting of two squares. -/
theorem flatIso_pasteIso {p p' : a ⟶ b} {q q' : b ⟶ c} (e : p ≫ t ≅ s ≫ p') (d : q ≫ r ≅ t ≫ q') :
    (flatIso κ υ (pasteIso e d)).hom = (flatIso κ ι e).hom ▷ q ≫ p' ◁ (flatIso ι υ d).hom := by
  rw [← whisker_exchange]
  simp only [flatIso, pasteIso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc]
  symm
  calc _ = 𝟙 (p ≫ q) ⊗≫ p ◁ (q ◁ υ.inv ≫ d.hom) ⊗≫ p ◁ (ι.hom ≫ ι.inv) ▷ q' ⊗≫
        (e.hom ≫ κ.hom ▷ p') ▷ q' ⊗≫ 𝟙 (p' ≫ q') := by bicategory
    _ = _ := by rw [ι.hom_inv_id]; bicategory

namespace Corresponds

/-- Corresponding 2-morphisms to a composite, and the isomorphisms of the squares. -/
theorem comp_flatIso_flatIso {p p' : a ⟶ b} {q q' : b ⟶ c} {m m' : a ⟶ c}
    {e : p ≫ t ≅ s ≫ p'} {d : q ≫ r ≅ t ≫ q'} {g : m ≫ r ≅ s ≫ m'} {u : m ⟶ p ≫ q}
    {u' : m' ⟶ p' ≫ q'} (h : Corresponds g (pasteIso e d) u u') :
    u ≫ (flatIso κ ι e).hom ▷ q ≫ p' ◁ (flatIso ι υ d).hom = (flatIso κ υ g).hom ≫ u' := by
  rw [← h.comp_flatIso κ υ, flatIso_pasteIso κ ι υ]

/-- Corresponding 2-morphisms from an identity to a composite. -/
theorem unit_comp_flatIso {p p' : a ⟶ b} {q q' : b ⟶ a} {e : p ≫ t ≅ s ≫ p'}
    {d : q ≫ s ≅ t ≫ q'} {u : 𝟙 a ⟶ p ≫ q} {u' : 𝟙 a ⟶ p' ≫ q'}
    (h : Corresponds (idSquare s) (pasteIso e d) u u') :
    u ≫ (flatIso κ ι e).hom ▷ q ≫ p' ◁ (flatIso ι κ d).hom = u' := by
  rw [h.comp_flatIso_flatIso κ ι κ, flatIso_idSquare, Category.id_comp]

/-- Corresponding 2-morphisms from a composite, and the isomorphisms of the squares. -/
theorem flatIso_comp {p p' : a ⟶ b} {q q' : b ⟶ c} {m m' : a ⟶ c} {e : p ≫ t ≅ s ≫ p'}
    {d : q ≫ r ≅ t ≫ q'} {g : m ≫ r ≅ s ≫ m'} {u : p ≫ q ⟶ m} {u' : p' ≫ q' ⟶ m'}
    (h : Corresponds (pasteIso e d) g u u') :
    (flatIso κ ι e).hom ▷ q ≫ p' ◁ (flatIso ι υ d).hom ≫ u' = u ≫ (flatIso κ υ g).hom := by
  rw [h.comp_flatIso κ υ, flatIso_pasteIso κ ι υ, Category.assoc]

/-- Corresponding 2-morphisms from a composite to an identity. -/
theorem flatIso_comp_counit {p p' : a ⟶ b} {q q' : b ⟶ a} {e : p ≫ t ≅ s ≫ p'}
    {d : q ≫ s ≅ t ≫ q'} {u : p ≫ q ⟶ 𝟙 a} {u' : p' ≫ q' ⟶ 𝟙 a}
    (h : Corresponds (pasteIso e d) (idSquare s) u u') :
    (flatIso κ ι e).hom ▷ q ≫ p' ◁ (flatIso ι κ d).hom ≫ u' = u := by
  rw [h.flatIso_comp κ ι κ, flatIso_idSquare, Category.comp_id]

/-- Corresponding 2-morphisms from a composite of two composites to an identity. -/
theorem flatIso_comp_pairing {p p' : a ⟶ b} {q q' : b ⟶ a} {e : p ≫ t ≅ s ≫ p'}
    {d : q ≫ s ≅ t ≫ q'} {u : (p ≫ q) ≫ p ≫ q ⟶ 𝟙 a} {u' : (p' ≫ q') ≫ p' ≫ q' ⟶ 𝟙 a}
    (h : Corresponds (pasteIso (pasteIso e d) (pasteIso e d)) (idSquare s) u u') :
    ((flatIso κ ι e).hom ▷ q ≫ p' ◁ (flatIso ι κ d).hom) ▷ (p ≫ q) ≫
      (p' ≫ q') ◁ ((flatIso κ ι e).hom ▷ q ≫ p' ◁ (flatIso ι κ d).hom) ≫ u' = u := by
  rw [← h.flatIso_comp_counit κ κ, flatIso_pasteIso κ ι κ]

/-- Corresponding 2-morphisms to an identity. -/
theorem flatIso_comp_unit {p p' : a ⟶ a} {e : p ≫ s ≅ s ≫ p'} {u : p ⟶ 𝟙 a} {u' : p' ⟶ 𝟙 a}
    (h : Corresponds e (idSquare s) u u') : (flatIso κ κ e).hom ≫ u' = u := by
  rw [← h.comp_flatIso κ κ, flatIso_idSquare, Category.comp_id]

include κ in
/-- Corresponding endomorphisms of an identity are equal. -/
theorem eq_of_idSquare {u u' : 𝟙 a ⟶ 𝟙 a} (h : Corresponds (idSquare s) (idSquare s) u u') :
    u = u' := by
  have h := h.comp_flatIso κ κ
  rwa [flatIso_idSquare, Category.comp_id, Category.id_comp] at h

end Corresponds

end

section

variable {l l' : a ⟶ b} {r r' : b ⟶ a} (A : Bicategory.Adjunction l r)

/-- Adjunctions are carried along isomorphisms. -/
theorem exists_adjunction_congr (φ : l ≅ l') (ψ : r ≅ r') {ε : r' ≫ l' ⟶ 𝟙 b}
    (h : ψ.hom ▷ l ≫ r' ◁ φ.hom ≫ ε = A.counit) : ∃ A' : Bicategory.Adjunction l' r',
      A'.unit = A.unit ≫ φ.hom ▷ r ≫ l' ◁ ψ.hom ∧ A'.counit = ε := by
  rw [← whisker_exchange_assoc] at h
  refine ⟨{ unit := A.unit ≫ φ.hom ▷ r ≫ l' ◁ ψ.hom, counit := ε, left_triangle := ?_,
            right_triangle := ?_ }, rfl, rfl⟩
  · rw [← cancel_epi (𝟙 a ◁ φ.hom)]
    calc 𝟙 a ◁ φ.hom ≫ leftZigzag (A.unit ≫ φ.hom ▷ r ≫ l' ◁ ψ.hom) ε =
          (𝟙 a ◁ φ.hom ≫ (A.unit ≫ φ.hom ▷ r) ▷ l') ⊗≫ l' ◁ (ψ.hom ▷ l' ≫ ε) := by
          simp only [leftZigzag]; bicategory
      _ = A.unit ▷ l ⊗≫ (φ.hom ▷ (r ≫ l) ≫ l' ◁ (r ◁ φ.hom ≫ ψ.hom ▷ l' ≫ ε)) := by
          rw [whisker_exchange]; bicategory
      _ = leftZigzag A.unit A.counit ≫ φ.hom ▷ 𝟙 b := by
          rw [h, ← whisker_exchange]; simp only [leftZigzag]; bicategory
      _ = _ := by rw [A.left_triangle]; bicategory
  · rw [← cancel_epi (ψ.hom ▷ 𝟙 a)]
    calc ψ.hom ▷ 𝟙 a ≫ rightZigzag (A.unit ≫ φ.hom ▷ r ≫ l' ◁ ψ.hom) ε =
          (ψ.hom ▷ 𝟙 a ≫ r' ◁ (A.unit ≫ φ.hom ▷ r ≫ l' ◁ ψ.hom)) ⊗≫ ε ▷ r' := by
          simp only [rightZigzag]; bicategory
      _ = r ◁ (A.unit ≫ φ.hom ▷ r) ⊗≫ ((r ≫ l') ◁ ψ.hom ≫ (ψ.hom ▷ l') ▷ r') ⊗≫ ε ▷ r' := by
          rw [← whisker_exchange]; bicategory
      _ = r ◁ (A.unit ≫ φ.hom ▷ r) ⊗≫ (ψ.hom ▷ l') ▷ r ⊗≫ ((r' ≫ l') ◁ ψ.hom ≫ ε ▷ r') := by
          rw [whisker_exchange]; bicategory
      _ = r ◁ A.unit ⊗≫ (r ◁ φ.hom ≫ ψ.hom ▷ l' ≫ ε) ▷ r ≫ 𝟙 b ◁ ψ.hom := by
          rw [whisker_exchange]; bicategory
      _ = rightZigzag A.unit A.counit ≫ 𝟙 b ◁ ψ.hom := by
          rw [h]; simp only [rightZigzag]; bicategory
      _ = _ := by rw [A.right_triangle]; bicategory

/-- A 2-morphism that corresponds to the counit of an adjunction, under squares whose vertical sides
are isomorphic to identities, is the counit of an adjunction. -/
theorem Corresponds.exists_adjunction {s : a ⟶ a} {t : b ⟶ b} (κ : s ≅ 𝟙 a) (ι : t ≅ 𝟙 b)
    {e : l ≫ t ≅ s ≫ l'} {f : r ≫ s ≅ t ≫ r'}
    {ε : r' ≫ l' ⟶ 𝟙 b} (h : Corresponds (pasteIso f e) (idSquare t) A.counit ε) :
    ∃ A' : Bicategory.Adjunction l' r', A'.counit = ε :=
  (exists_adjunction_congr A (flatIso κ ι e) (flatIso ι κ f) (h.flatIso_comp_counit ι κ)).imp
    fun _ hA => hA.2

end

end ComplementaryLemmas
