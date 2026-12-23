/-
Companions and squares in a bicategory, and the calculus of canonical 2-morphisms.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Symmetric
import Mathlib.Tactic.CategoryTheory.BicategoricalComp

/-!
# Companions in a bicategory

A *companion system* on a bicategory `B` is a category of tight morphisms on the objects of `B`
(for bordisms: the diffeomorphisms of manifolds), a pseudofunctorial way to make a 1-morphism of a
tight morphism, its companion, and cores of squares (for bordisms: the diffeomorphisms of
bordisms), each of which gives an invertible 2-morphism when it lies over tight morphisms of the
ends.  This is what remains of a framed double category after its horizontal bicategory is given
(Shulman, *Constructing symmetric monoidal bicategories*).

A *marking* of a 1-morphism is an isomorphism with a companion.  A 2-morphism between marked
1-morphisms is *canonical* when it is the identity in the markings.  Canonical 2-morphisms are
closed under all operations of the bicategory, and two parallel ones are equal, which is the
coherence that the axioms of a symmetric monoidal bicategory ask for.

## Main definitions

* `CategoryTheory.Bicategory.Companions B`: companion systems.
* `CategoryTheory.Bicategory.Companions.Marked`, `Companions.IsCanonical`: the calculus.
-/

universe t s w v u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory

/-- A companion system on a bicategory: tight morphisms, their companions, cores of squares and
the 2-morphisms of squares. -/
structure Companions (B : Type u) [Bicategory.{w, v} B] where
  /-- The tight morphisms. -/
  Tight : B → B → Type t
  /-- The identity tight morphism. -/
  refl (a : B) : Tight a a
  /-- The composite of two tight morphisms. -/
  trans {a b c : B} : Tight a b → Tight b c → Tight a c
  refl_trans {a b : B} (φ : Tight a b) : trans (refl a) φ = φ
  trans_refl {a b : B} (φ : Tight a b) : trans φ (refl b) = φ
  trans_assoc {a b c d : B} (φ : Tight a b) (ψ : Tight b c) (χ : Tight c d) :
    trans (trans φ ψ) χ = trans φ (trans ψ χ)
  /-- The companion 1-morphism of a tight morphism. -/
  companion {a b : B} : Tight a b → (a ⟶ b)
  /-- The companion of an identity is an identity. -/
  unitIso (a : B) : 𝟙 a ≅ companion (refl a)
  /-- The companion of a composite is the composite of the companions. -/
  compIso {a b c : B} (φ : Tight a b) (ψ : Tight b c) :
    companion φ ≫ companion ψ ≅ companion (trans φ ψ)
  compIso_assoc {a b c d : B} (φ : Tight a b) (ψ : Tight b c) (χ : Tight c d) :
    (α_ (companion φ) (companion ψ) (companion χ)).hom ≫
        companion φ ◁ (compIso ψ χ).hom ≫ (compIso φ (trans ψ χ)).hom =
      (compIso φ ψ).hom ▷ companion χ ≫ (compIso (trans φ ψ) χ).hom ≫
        eqToHom (congrArg companion (trans_assoc φ ψ χ))
  unitIso_left {a b : B} (φ : Tight a b) :
    (λ_ (companion φ)).hom = (unitIso a).hom ▷ companion φ ≫ (compIso (refl a) φ).hom ≫
      eqToHom (congrArg companion (refl_trans φ))
  unitIso_right {a b : B} (φ : Tight a b) :
    (ρ_ (companion φ)).hom = companion φ ◁ (unitIso b).hom ≫ (compIso φ (refl b)).hom ≫
      eqToHom (congrArg companion (trans_refl φ))
  /-- The cores of squares between two 1-morphisms. -/
  Core {a b a' b' : B} : (a ⟶ b) → (a' ⟶ b') → Type s
  /-- The core lies over two tight morphisms of the ends. -/
  IsOver {a b a' b' : B} {f : a ⟶ b} {g : a' ⟶ b'} :
    Tight a a' → Tight b b' → Core f g → Prop
  /-- The 2-morphism of a square. -/
  cell {a b a' b' : B} {f : a ⟶ b} {g : a' ⟶ b'} (φ : Tight a a') (ψ : Tight b b') (p : Core f g)
    (h : IsOver φ ψ p) : f ≫ companion ψ ≅ companion φ ≫ g
  /-- The identity core. -/
  idCore {a b : B} (f : a ⟶ b) : Core f f
  isOver_idCore {a b : B} (f : a ⟶ b) : IsOver (refl a) (refl b) (idCore f)
  cell_idCore {a b : B} (f : a ⟶ b) :
    f ◁ (unitIso b).hom ≫ (cell (refl a) (refl b) (idCore f) (isOver_idCore f)).hom =
      (idNat f).hom ≫ (unitIso a).hom ▷ f
  /-- Squares paste along their 1-morphisms. -/
  transCore {a b a' b' a'' b'' : B} {f : a ⟶ b} {g : a' ⟶ b'} {h : a'' ⟶ b''} :
    Core f g → Core g h → Core f h
  isOver_transCore {a b a' b' a'' b'' : B} {f : a ⟶ b} {g : a' ⟶ b'} {h : a'' ⟶ b''}
    {φ : Tight a a'} {ψ : Tight b b'} {φ' : Tight a' a''} {ψ' : Tight b' b''} {p : Core f g}
    {q : Core g h} : IsOver φ ψ p → IsOver φ' ψ' q →
      IsOver (trans φ φ') (trans ψ ψ') (transCore p q)
  cell_transCore {a b a' b' a'' b'' : B} {f : a ⟶ b} {g : a' ⟶ b'} {h : a'' ⟶ b''}
    {φ : Tight a a'} {ψ : Tight b b'} {φ' : Tight a' a''} {ψ' : Tight b' b''} {p : Core f g}
    {q : Core g h} (hp : IsOver φ ψ p) (hq : IsOver φ' ψ' q) :
    f ◁ (compIso ψ ψ').hom ≫
        (cell (trans φ φ') (trans ψ ψ') (transCore p q) (isOver_transCore hp hq)).hom =
      (pasteNat (cell φ ψ p hp) (cell φ' ψ' q hq)).hom ≫ (compIso φ φ').hom ▷ h
  /-- Squares paste along their tight morphisms. -/
  glueCore {a b c a' b' c' : B} {f : a ⟶ b} {g : b ⟶ c} {f' : a' ⟶ b'} {g' : b' ⟶ c'} :
    Core f f' → Core g g' → Core (f ≫ g) (f' ≫ g')
  isOver_glueCore {a b c a' b' c' : B} {f : a ⟶ b} {g : b ⟶ c} {f' : a' ⟶ b'} {g' : b' ⟶ c'}
    {φ : Tight a a'} {ψ : Tight b b'} {χ : Tight c c'} {p : Core f f'} {q : Core g g'} :
    IsOver φ ψ p → IsOver ψ χ q → IsOver φ χ (glueCore p q)
  cell_glueCore {a b c a' b' c' : B} {f : a ⟶ b} {g : b ⟶ c} {f' : a' ⟶ b'} {g' : b' ⟶ c'}
    {φ : Tight a a'} {ψ : Tight b b'} {χ : Tight c c'} {p : Core f f'} {q : Core g g'}
    (hp : IsOver φ ψ p) (hq : IsOver ψ χ q) :
    (cell φ χ (glueCore p q) (isOver_glueCore hp hq)).hom =
      (α_ f g (companion χ)).hom ≫ f ◁ (cell ψ χ q hq).hom ≫ (α_ f (companion ψ) g').inv ≫
        (cell φ ψ p hp).hom ▷ g' ≫ (α_ (companion φ) f' g').hom
  /-- The square between two identities over a tight morphism. -/
  unitCore (a a' : B) (φ : Tight a a') : Core (𝟙 a) (𝟙 a')
  isOver_unitCore {a a' : B} (φ : Tight a a') : IsOver φ φ (unitCore a a' φ)
  cell_unitCore {a a' : B} (φ : Tight a a') :
    (cell φ φ (unitCore a a' φ) (isOver_unitCore φ)).hom =
      (λ_ (companion φ)).hom ≫ (ρ_ (companion φ)).inv

namespace Companions

variable {B : Type u} [Bicategory.{w, v} B] (K : Companions.{t, s} B)

/-- A marking of a 1-morphism: an isomorphism with the companion of a tight morphism. -/
class Marked {a b : B} (f : a ⟶ b) where
  /-- The tight morphism. -/
  tight : K.Tight a b
  /-- The isomorphism with its companion. -/
  iso : f ≅ K.companion tight

/-- A companion is marked by itself. -/
instance markedCompanion {a b : B} (φ : K.Tight a b) : K.Marked (K.companion φ) :=
  ⟨φ, Iso.refl _⟩

/-- An identity is marked by the identity. -/
instance markedId (a : B) : K.Marked (𝟙 a) :=
  ⟨K.refl a, K.unitIso a⟩

/-- A composite of marked 1-morphisms is marked by the composite. -/
instance markedComp {a b c : B} (f : a ⟶ b) (g : b ⟶ c) [mf : K.Marked f] [mg : K.Marked g] :
    K.Marked (f ≫ g) :=
  ⟨K.trans mf.tight mg.tight,
    whiskerRightIso mf.iso g ≪≫ whiskerLeftIso _ mg.iso ≪≫ K.compIso mf.tight mg.tight⟩

/-- The marking of a companion is the identity. -/
theorem iso_companion {a b : B} (φ : K.Tight a b) :
    (Marked.iso (K := K) (f := K.companion φ)) = Iso.refl (K.companion φ) :=
  rfl

/-- The marking of an identity is the comparison with the companion of the identity. -/
theorem iso_id (a : B) : (Marked.iso (K := K) (f := 𝟙 a)) = K.unitIso a :=
  rfl

/-- The marking of a composite is the composite of the markings. -/
theorem iso_comp {a b c : B} (f : a ⟶ b) (g : b ⟶ c) [mf : K.Marked f] [mg : K.Marked g] :
    (Marked.iso (K := K) (f := f ≫ g)) =
      whiskerRightIso mf.iso g ≪≫ whiskerLeftIso _ mg.iso ≪≫ K.compIso mf.tight mg.tight :=
  rfl

/-- A 2-morphism between marked 1-morphisms is canonical when it is the identity in the
markings. -/
class IsCanonical {a b : B} {f g : a ⟶ b} [mf : K.Marked f] [mg : K.Marked g] (η : f ⟶ g) :
    Prop where
  out : ∃ h : mf.tight = mg.tight,
    η ≫ mg.iso.hom = mf.iso.hom ≫ eqToHom (congrArg K.companion h)

variable {K}

/-- Two parallel canonical 2-morphisms are equal. -/
theorem IsCanonical.eq {a b : B} {f g : a ⟶ b} [K.Marked f] [K.Marked g] (η θ : f ⟶ g)
    [hη : K.IsCanonical η] [hθ : K.IsCanonical θ] : η = θ := by
  obtain ⟨h, e⟩ := hη.out
  obtain ⟨h', e'⟩ := hθ.out
  rw [← cancel_mono (Marked.iso (K := K) (f := g)).hom, e, e']

variable (K)

/-- An identity 2-morphism is canonical. -/
instance isCanonical_id {a b : B} (f : a ⟶ b) [K.Marked f] : K.IsCanonical (𝟙 f) :=
  ⟨⟨rfl, by simp⟩⟩

/-- A composite of canonical 2-morphisms is canonical. -/
instance isCanonical_comp {a b : B} {f g h : a ⟶ b} [K.Marked f] [K.Marked g] [K.Marked h]
    (η : f ⟶ g) (θ : g ⟶ h) [hη : K.IsCanonical η] [hθ : K.IsCanonical θ] :
    K.IsCanonical (η ≫ θ) := by
  obtain ⟨e₁, hη⟩ := hη.out
  obtain ⟨e₂, hθ⟩ := hθ.out
  exact ⟨⟨e₁.trans e₂, by rw [Category.assoc, hθ, reassoc_of% hη, eqToHom_trans]⟩⟩

/-- The inverse of a canonical isomorphism is canonical. -/
instance isCanonical_inv {a b : B} {f g : a ⟶ b} [K.Marked f] [K.Marked g] (e : f ≅ g)
    [he : K.IsCanonical e.hom] : K.IsCanonical e.inv := by
  obtain ⟨h, he⟩ := he.out
  refine ⟨⟨h.symm, ?_⟩⟩
  rw [← cancel_epi e.hom, Iso.hom_inv_id_assoc, reassoc_of% he]
  simp

/-- The identity isomorphism is canonical. -/
instance isCanonical_refl {a b : B} (f : a ⟶ b) [K.Marked f] :
    K.IsCanonical (Iso.refl f).hom :=
  isCanonical_id K f

/-- The inverse isomorphism of a canonical one is canonical. -/
instance isCanonical_symm {a b : B} {f g : a ⟶ b} [K.Marked f] [K.Marked g] (e : f ≅ g)
    [K.IsCanonical e.hom] : K.IsCanonical e.symm.hom :=
  isCanonical_inv K e

/-- A composite of canonical isomorphisms is canonical. -/
instance isCanonical_trans {a b : B} {f g h : a ⟶ b} [K.Marked f] [K.Marked g] [K.Marked h]
    (e : f ≅ g) (e' : g ≅ h) [K.IsCanonical e.hom] [K.IsCanonical e'.hom] :
    K.IsCanonical (e ≪≫ e').hom :=
  isCanonical_comp K e.hom e'.hom

/-- The 2-morphism between the companions of equal tight morphisms is canonical. -/
theorem isCanonical_eqToHom {a b : B} {φ ψ : K.Tight a b} (h : φ = ψ) :
    K.IsCanonical (eqToHom (congrArg K.companion h)) :=
  ⟨⟨h, by rw [iso_companion, iso_companion, Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]⟩⟩

/-- A whiskering of a canonical 2-morphism on the left is canonical. -/
instance isCanonical_whiskerLeft {a b c : B} (f : a ⟶ b) [mf : K.Marked f] {g h : b ⟶ c}
    [mg : K.Marked g] [mh : K.Marked h] (η : g ⟶ h) [hη : K.IsCanonical η] :
    K.IsCanonical (f ◁ η) := by
  obtain ⟨e, hη⟩ := hη.out
  refine ⟨⟨congrArg (K.trans mf.tight) e, ?_⟩⟩
  simp only [iso_comp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
  rw [whisker_exchange_assoc, ← Bicategory.whiskerLeft_comp_assoc, hη,
    Bicategory.whiskerLeft_comp_assoc]
  congr 2
  obtain ⟨th, ih⟩ := mh
  dsimp only at e ⊢
  subst e
  simp

/-- A whiskering of a canonical 2-morphism on the right is canonical. -/
instance isCanonical_whiskerRight {a b c : B} {f g : a ⟶ b} [mf : K.Marked f] [mg : K.Marked g]
    (η : f ⟶ g) [hη : K.IsCanonical η] (h : b ⟶ c) [mh : K.Marked h] :
    K.IsCanonical (η ▷ h) := by
  obtain ⟨e, hη⟩ := hη.out
  refine ⟨⟨congrArg (fun φ => K.trans φ mh.tight) e, ?_⟩⟩
  simp only [iso_comp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
  rw [← comp_whiskerRight_assoc, hη, comp_whiskerRight_assoc]
  congr 1
  obtain ⟨tg, ig⟩ := mg
  dsimp only at e ⊢
  subst e
  simp

/-- A whiskering of a canonical isomorphism on the left is canonical. -/
instance isCanonical_whiskerLeftIso {a b c : B} (f : a ⟶ b) [K.Marked f] {g h : b ⟶ c}
    [K.Marked g] [K.Marked h] (e : g ≅ h) [K.IsCanonical e.hom] :
    K.IsCanonical (whiskerLeftIso f e).hom :=
  isCanonical_whiskerLeft K f e.hom

/-- A whiskering of a canonical isomorphism on the right is canonical. -/
instance isCanonical_whiskerRightIso {a b c : B} {f g : a ⟶ b} [K.Marked f] [K.Marked g]
    (e : f ≅ g) [K.IsCanonical e.hom] (h : b ⟶ c) [K.Marked h] :
    K.IsCanonical (whiskerRightIso e h).hom :=
  isCanonical_whiskerRight K e.hom h

/-- An associator of marked 1-morphisms is canonical. -/
instance isCanonical_associator {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d)
    [mf : K.Marked f] [mg : K.Marked g] [mh : K.Marked h] : K.IsCanonical (α_ f g h).hom := by
  refine ⟨⟨K.trans_assoc _ _ _, ?_⟩⟩
  simp only [iso_comp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
  rw [← associator_naturality_left_assoc, ← associator_naturality_middle_assoc,
    ← associator_naturality_right_assoc]
  change _ ≫ _ ≫ _ ≫ (α_ _ _ _).hom ≫ _ ◁ (K.compIso mg.tight mh.tight).hom ≫
      (K.compIso mf.tight (K.trans mg.tight mh.tight)).hom = _
  rw [K.compIso_assoc, whisker_exchange_assoc]
  rfl

/-- A left unitor of a marked 1-morphism is canonical. -/
instance isCanonical_leftUnitor {a b : B} (f : a ⟶ b) [mf : K.Marked f] :
    K.IsCanonical (λ_ f).hom := by
  refine ⟨⟨K.refl_trans _, ?_⟩⟩
  simp only [iso_comp, iso_id, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.assoc]
  rw [← leftUnitor_naturality, K.unitIso_left, whisker_exchange_assoc]
  rfl

/-- A right unitor of a marked 1-morphism is canonical. -/
instance isCanonical_rightUnitor {a b : B} (f : a ⟶ b) [mf : K.Marked f] :
    K.IsCanonical (ρ_ f).hom := by
  refine ⟨⟨K.trans_refl _, ?_⟩⟩
  simp only [iso_comp, iso_id, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.assoc]
  rw [← rightUnitor_naturality, K.unitIso_right]
  rfl

/-- The isomorphism of a marking is canonical. -/
instance isCanonical_markedIso {a b : B} (f : a ⟶ b) [mf : K.Marked f] :
    K.IsCanonical mf.iso.hom :=
  ⟨⟨rfl, by rw [iso_companion]; simp⟩⟩

/-- The isomorphism between two 1-morphisms marked by equal tight morphisms. -/
def comparison {a b : B} (f g : a ⟶ b) [mf : K.Marked f] [mg : K.Marked g]
    (h : mf.tight = mg.tight) : f ≅ g :=
  mf.iso ≪≫ eqToIso (congrArg K.companion h) ≪≫ mg.iso.symm

/-- The comparison of two markings is canonical. -/
instance isCanonical_comparison {a b : B} (f g : a ⟶ b) [mf : K.Marked f] [mg : K.Marked g]
    (h : mf.tight = mg.tight) : K.IsCanonical (K.comparison f g h).hom :=
  ⟨⟨h, by simp [comparison]⟩⟩

end Companions

end CategoryTheory.Bicategory
