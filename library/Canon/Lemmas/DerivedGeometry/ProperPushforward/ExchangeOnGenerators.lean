import Canon.Lemmas.DerivedGeometry.ProperPushforward.ExchangeFactorisation
import Mathlib.CategoryTheory.Functor.FullyFaithful

/-!
# The exchange map for right adjoints of extended functors, on generators

Let a square of functors `P ⋙ F ≅ F' ⋙ G` between categories of small objects be extended along
embeddings to a square `IP ⋙ IF ≅ IF' ⋙ IG` in which `IF` and `IF'` have right adjoints `R` and
`R'`. If every map `F a ⟶ G c` comes, uniquely up to steps, from a factorisation, and every map
from a small `a` into `IP y` comes from a map `a ⟶ P b` and a map `b ⟶ y`, then the exchange
map `IP (R' c) ⟶ R (IG c)` is bijective on maps out of `a`.

For `IF` the extension of a proper pushforward to ind-coherent sheaves this is the base change
of `f^!` with pushforwards, tested on compact objects; the second hypothesis is compactness.

## Main results

* `ProperPushforward.bijective_comp_exchangeRight`: bijectivity on generators.
-/

namespace ProperPushforward

open CategoryTheory

variable {A B C D IA IB IC ID : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Category* IA] [Category* IB] [Category* IC] [Category* ID]
  {P : B ⥤ A} {F' : B ⥤ C} {F : A ⥤ D} {G : C ⥤ D} (α : P ⋙ F ≅ F' ⋙ G)
  {IP : IB ⥤ IA} {IF' : IB ⥤ IC} {IF : IA ⥤ ID} {IG : IC ⥤ ID}
  (β : IP ⋙ IF ≅ IF' ⋙ IG) {R : ID ⥤ IA} {R' : IC ⥤ IB} (adj : IF ⊣ R) (adj' : IF' ⊣ R')

/-- The exchange map of the square for the right adjoints. -/
def exchangeRight (y : IC) : IP.obj (R'.obj y) ⟶ R.obj (IG.obj y) :=
  adj.homEquiv _ _ (β.hom.app (R'.obj y) ≫ IG.map (adj'.counit.app y))

variable {jA : A ⥤ IA} {jB : B ⥤ IB} {jC : C ⥤ IC} {jD : D ⥤ ID}
  (eP : jB ⋙ IP ≅ P ⋙ jA) (eF' : jB ⋙ IF' ≅ F' ⋙ jC) (eF : jA ⋙ IF ≅ F ⋙ jD)
  (eG : jC ⋙ IG ≅ G ⋙ jD)

/-- The map into `IP (R' c)` that a factorisation gives. -/
def extendedMap {a : A} {c : C} (e : Factorisation (⊤ : ObjectProperty B) P F' a c) :
    jA.obj a ⟶ IP.obj (R'.obj (jC.obj c)) :=
  jA.map e.left ≫ eP.inv.app e.obj ≫
    IP.map (adj'.homEquiv _ _ (eF'.hom.app e.obj ≫ jC.map e.right))

/-- Factorisations related by a step give the same map. -/
theorem extendedMap_eq_of_step {a : A} {c : C}
    {e e' : Factorisation (⊤ : ObjectProperty B) P F' a c} (h : Factorisation.Step e e') :
    extendedMap adj' eP eF' e = extendedMap adj' eP eF' e' := by
  obtain ⟨g, hl, hr⟩ := h
  have h₁ := eP.inv.naturality g
  have h₂ := eF'.hom.naturality g
  simp only [Functor.comp_obj, Functor.comp_map] at h₁ h₂
  rw [extendedMap, extendedMap, hr, ← hl, jA.map_comp, Category.assoc, reassoc_of% h₁,
    jC.map_comp, ← reassoc_of% h₂, Adjunction.homEquiv_naturality_left, IP.map_comp]

variable (hαβ : ∀ b, IF.map (eP.hom.app b) ≫ eF.hom.app (P.obj b) ≫ jD.map (α.hom.app b) =
  β.hom.app (jB.obj b) ≫ IG.map (eF'.hom.app b) ≫ eG.hom.app (F'.obj b))

include hαβ in
/-- After the exchange map a factorisation is read as its value. -/
theorem extendedMap_comp_exchangeRight {a : A} {c : C}
    (e : Factorisation (⊤ : ObjectProperty B) P F' a c) :
    (adj.homEquiv _ _).symm (extendedMap adj' eP eF' e ≫ exchangeRight β adj adj' (jC.obj c)) ≫
      eG.hom.app c = eF.hom.app a ≫ jD.map (e.value α) := by
  obtain ⟨v, hv', hv⟩ : ∃ v, adj'.homEquiv _ _ (eF'.hom.app e.obj ≫ jC.map e.right) = v ∧
      IF'.map v ≫ adj'.counit.app (jC.obj c) = eF'.hom.app e.obj ≫ jC.map e.right :=
    ⟨_, rfl, (adj'.homEquiv_counit _ _ _).symm.trans
      (Equiv.symm_apply_apply _ _)⟩
  have h₁ := β.hom.naturality v
  have h₂ := eF.hom.naturality e.left
  have h₃ := eG.hom.naturality e.right
  simp only [Functor.comp_obj, Functor.comp_map] at h₁ h₂ h₃
  rw [Adjunction.homEquiv_naturality_left_symm, exchangeRight, Equiv.symm_apply_apply,
    Factorisation.value, jD.map_comp, jD.map_comp, ← reassoc_of% h₂, extendedMap, hv', IF.map_comp,
    IF.map_comp, Category.assoc, Category.assoc, Category.assoc]
  congr 1
  simp only [Category.assoc]
  rw [reassoc_of% h₁, ← IG.map_comp_assoc, hv, IG.map_comp, Category.assoc, h₃,
    ← reassoc_of% (hαβ e.obj), ← IF.map_comp_assoc, Iso.inv_hom_id_app]
  erw [IF.map_id,
    Category.id_comp]

include eP eF' eF eG hαβ in
/-- The exchange map is bijective on maps out of a small object. -/
theorem bijective_comp_exchangeRight [jD.Full] [jD.Faithful] [jC.Full] {a : A} {c : C}
    (hex : ∀ w : F.obj a ⟶ G.obj c,
      ∃ e : Factorisation (⊤ : ObjectProperty B) P F' a c, e.value α = w)
    (huniq : ∀ e e' : Factorisation (⊤ : ObjectProperty B) P F' a c,
      e.value α = e'.value α → Relation.EqvGen Factorisation.Step e e')
    (hcompact : ∀ w : jA.obj a ⟶ IP.obj (R'.obj (jC.obj c)),
      ∃ (b : B) (l : a ⟶ P.obj b) (v : jB.obj b ⟶ R'.obj (jC.obj c)),
        jA.map l ≫ eP.inv.app b ≫ IP.map v = w) :
    Function.Bijective fun w : jA.obj a ⟶ IP.obj (R'.obj (jC.obj c)) =>
      w ≫ exchangeRight β adj adj' (jC.obj c) := by
  have hsurj : ∀ w : jA.obj a ⟶ IP.obj (R'.obj (jC.obj c)),
      ∃ e, extendedMap adj' eP eF' e = w := fun w => by
    obtain ⟨b, l, v, rfl⟩ := hcompact w
    refine ⟨⟨b, trivial, l, jC.preimage (eF'.inv.app b ≫ (adj'.homEquiv _ _).symm v)⟩, ?_⟩
    rw [extendedMap, Functor.map_preimage, ← Category.assoc (eF'.hom.app b), Iso.hom_inv_id_app,
      Category.id_comp, Equiv.apply_symm_apply]
  have hval := extendedMap_comp_exchangeRight α β adj adj' eP eF' eF eG hαβ (a := a) (c := c)
  refine ⟨fun w w' hw => ?_, fun z => ?_⟩
  · obtain ⟨e, rfl⟩ := hsurj w
    obtain ⟨e', rfl⟩ := hsurj w'
    have h : e.value α = e'.value α := jD.map_injective <| (cancel_epi (eF.hom.app a)).1 <| by
      rw [← hval, ← hval]
      exact congrArg (fun t => (adj.homEquiv _ _).symm t ≫ eG.hom.app c) hw
    clear hw
    induction huniq e e' h with
    | rel _ _ hs => exact extendedMap_eq_of_step adj' eP eF' hs
    | refl _ => rfl
    | symm x y hxy ih => exact (ih h.symm).symm
    | trans x y z hxy hyz ih₁ ih₂ =>
      exact (ih₁ (Factorisation.value_eq_of_eqvGen α hxy)).trans
        (ih₂ (Factorisation.value_eq_of_eqvGen α hyz))
  · obtain ⟨e, he⟩ := hex
      (jD.preimage (eF.inv.app a ≫ (adj.homEquiv _ _).symm z ≫ eG.hom.app c))
    refine ⟨extendedMap adj' eP eF' e, (adj.homEquiv _ _).symm.injective ?_⟩
    rw [← cancel_mono (eG.hom.app c), hval, he, Functor.map_preimage, ← Category.assoc,
      Iso.hom_inv_id_app]
    exact Category.id_comp _

end ProperPushforward
