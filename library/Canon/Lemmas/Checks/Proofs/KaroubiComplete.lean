/-
A bicategory with adjoints is Karoubi complete exactly when its separable monads split.
-/
import Canon.Lemmas.Checks.Bicategory.CondensationAdjunction
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.RetractAdjoint
import Canon.Models.KarCondensates

/-!
# Karoubi complete bicategories and separable monads

A condensation monad need not have a unit, a separable monad has one.  In a bicategory whose
idempotent 2-morphisms split and whose 1-morphisms have adjoints, the condensation monads are
nevertheless all induced by condensations as soon as the separable monads split.  For a
condensation monad is an object of the Karoubi completion, a condensate there of an object of the
bicategory; the projection has a right adjoint, and this adjunction splits a separable monad of
the bicategory.

## Main results

* `Checks.KaroubiComplete.inclusion`: the inclusion of a bicategory into its Karoubi completion.
* `Checks.KaroubiComplete.isKaroubiComplete_iff_separableMonadsSplit`: the comparison.
* `Checks.KaroubiComplete.isFiniteSemisimpleTwoCategory_iff_isKaroubiComplete`: finite semisimple
  2-categories by condensation monads.
-/

universe w' w v u

open CategoryTheory Bicategory HigherFusion KarCondensation CondBimod

namespace Checks.KaroubiComplete

section Chase

variable {B : Type u} [Bicategory.{w, v} B] {a b c d x y : B}

/-- The associativity law of the inclusion, on representatives. -/
theorem assoc_chase {f : a ⟶ b} {g : b ⟶ c} {h : c ⟶ d} {fg : a ⟶ c} {gh : b ⟶ d}
    {u₁ u₂ u₃ u₄ : a ⟶ d} {p : f ≫ g ⟶ fg} {q : g ≫ h ⟶ gh} {i : gh ⟶ g ≫ h}
    {π₁ : (f ≫ g) ≫ h ⟶ u₁} {w₁ : u₁ ⟶ u₂} {π₂ : fg ≫ h ⟶ u₂} {α : u₂ ⟶ u₃}
    {π₃ : f ≫ gh ⟶ u₃} {w₂ : u₃ ⟶ u₄} {π₄ : f ≫ g ≫ h ⟶ u₄} {ι : u₄ ⟶ f ≫ g ≫ h}
    (h₁ : π₁ ≫ w₁ = p ▷ h ≫ π₂) (h₂ : p ▷ h ≫ π₂ ≫ α = (α_ f g h).hom ≫ f ◁ q ≫ π₃)
    (h₃ : π₃ ≫ w₂ = f ◁ i ≫ π₄) (h₄ : q ≫ i = 𝟙 (g ≫ h)) (h₅ : π₄ ≫ ι = 𝟙 (f ≫ g ≫ h)) :
    (α_ f g h).hom = π₁ ≫ w₁ ≫ α ≫ w₂ ≫ ι := by
  rw [reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h₃, h₅, Category.comp_id,
    ← Bicategory.whiskerLeft_comp, h₄, Bicategory.whiskerLeft_id, Category.comp_id]

/-- The left unit law of the inclusion, on representatives. -/
theorem left_unit_chase {f u₁ u₂ : a ⟶ b} {π₁ : 𝟙 a ≫ f ⟶ u₁} {w : u₁ ⟶ u₂}
    {π₂ : 𝟙 a ≫ f ⟶ u₂} {l : u₂ ⟶ f} (h₁ : π₁ ≫ w = 𝟙 (𝟙 a) ▷ f ≫ π₂)
    (h₂ : π₂ ≫ l = (λ_ f).hom) : (λ_ f).hom = π₁ ≫ w ≫ l := by
  rw [reassoc_of% h₁, h₂, id_whiskerRight, Category.id_comp]

/-- The right unit law of the inclusion, on representatives. -/
theorem right_unit_chase {f u₁ u₂ : a ⟶ b} {π₁ : f ≫ 𝟙 b ⟶ u₁} {w : u₁ ⟶ u₂}
    {π₂ : f ≫ 𝟙 b ⟶ u₂} {l : u₂ ⟶ f} (h₁ : π₁ ≫ w = f ◁ 𝟙 (𝟙 b) ≫ π₂)
    (h₂ : π₂ ≫ l = (ρ_ f).hom) : (ρ_ f).hom = π₁ ≫ w ≫ l := by
  rw [reassoc_of% h₁, h₂, Bicategory.whiskerLeft_id, Category.id_comp]

/-- The left triangle identity of an equivalence, without coherence 2-morphisms. -/
theorem left_triangle_unfolded (E : Bicategory.Equivalence x y) :
    E.unit.hom ▷ E.hom ≫ (α_ E.hom E.inv E.hom).hom ≫ E.hom ◁ E.counit.hom =
      (λ_ E.hom).hom ≫ (ρ_ E.hom).inv := by
  rw [← E.left_triangle_hom, leftZigzag]
  bicategory

/-- The left triangle identity on representatives. -/
theorem triangle_chase {e : x ⟶ x} {f : x ⟶ y} {g : y ⟶ x} {u₁ u₂ u₃ u₄ : x ⟶ y} {fg : x ⟶ x}
    {gf : y ⟶ y} {π₁ : e ≫ f ⟶ u₁} {w₁ : u₁ ⟶ u₂} {η : e ⟶ fg} {π₂ : fg ≫ f ⟶ u₂}
    {p : f ≫ g ⟶ fg} {ι : fg ⟶ f ≫ g} {α : u₂ ⟶ u₃} {q : g ≫ f ⟶ gf} {π₃ : f ≫ gf ⟶ u₃}
    {w₂ : u₃ ⟶ u₄} {ε : gf ⟶ 𝟙 y} {π₄ : f ≫ 𝟙 y ⟶ u₄} {l : u₁ ⟶ f} {ρ : u₄ ⟶ f} {ρ' : f ⟶ u₄}
    {a : e ≫ f ⟶ f} (h₁ : π₁ ≫ w₁ = η ▷ f ≫ π₂)
    (h₂ : p ▷ f ≫ π₂ ≫ α = (α_ f g f).hom ≫ f ◁ q ≫ π₃) (h₃ : π₃ ≫ w₂ = f ◁ ε ≫ π₄)
    (hι : ι ≫ p = 𝟙 fg) (ht : w₁ ≫ α ≫ w₂ = l ≫ ρ') (hl : π₁ ≫ l = a)
    (hρ : π₄ ≫ ρ = (ρ_ f).hom) (hρ' : ρ' ≫ ρ = 𝟙 f) :
    (η ≫ ι) ▷ f ≫ (α_ f g f).hom ≫ f ◁ (q ≫ ε) ≫ (ρ_ f).hom = a := by
  calc _ = (η ≫ ι) ▷ f ≫ ((α_ f g f).hom ≫ f ◁ q ≫ π₃) ≫ w₂ ≫ ρ := by
        rw [← hρ, Bicategory.whiskerLeft_comp]
        simp only [Category.assoc]
        rw [reassoc_of% h₃]
    _ = (η ≫ ι ≫ p) ▷ f ≫ π₂ ≫ α ≫ w₂ ≫ ρ := by
        rw [← h₂]
        simp only [comp_whiskerRight, Category.assoc]
    _ = a := by
        rw [hι, Category.comp_id, ← reassoc_of% h₁, reassoc_of% ht, hρ', Category.comp_id, hl]

/-- The composite through a split monomorphism or epimorphism. -/
theorem comp_chase {C : Type*} [Category C] {a b c d : C} {p : a ⟶ b} {i : b ⟶ c} {q : c ⟶ b}
    {r : b ⟶ d} {s : a ⟶ d} (h : i ≫ q = 𝟙 b) (h' : p ≫ r = s) : (p ≫ i) ≫ q ≫ r = s := by
  rw [Category.assoc, reassoc_of% h, h']

/-- A map into a composite through a base point is linear on representatives. -/
theorem linear_chase {e : x ⟶ x} {f : x ⟶ y} {g : y ⟶ x} {h : x ⟶ x} {μ : e ≫ e ⟶ e} {η : e ⟶ h}
    {ι : h ⟶ f ≫ g} {π : f ≫ g ⟶ h} {a : e ≫ f ⟶ f}
    (H : μ ≫ η = e ◁ η ≫ e ◁ ι ≫ (α_ e f g).inv ≫ a ▷ g ≫ π) (hπ : π ≫ ι = 𝟙 (f ≫ g)) :
    μ ≫ η ≫ ι = e ◁ (η ≫ ι) ≫ (α_ e f g).inv ≫ a ▷ g := by
  rw [reassoc_of% H, hπ, Category.comp_id, Bicategory.whiskerLeft_comp_assoc]

/-- A map into a composite through a base point is colinear on representatives. -/
theorem colinear_chase_left {e : x ⟶ x} {f : x ⟶ y} {g : y ⟶ x} {h : x ⟶ x} {δ : e ⟶ e ≫ e}
    {η : e ⟶ h} {ι : h ⟶ f ≫ g} {π : f ≫ g ⟶ h} {a : f ⟶ e ≫ f}
    (H : η ≫ ι ≫ a ▷ g ≫ (α_ e f g).hom ≫ e ◁ π = δ ≫ e ◁ η) (hπ : π ≫ ι = 𝟙 (f ≫ g)) :
    δ ≫ e ◁ (η ≫ ι) = (η ≫ ι) ≫ a ▷ g ≫ (α_ e f g).hom := by
  rw [Bicategory.whiskerLeft_comp, ← reassoc_of% H, ← Bicategory.whiskerLeft_comp, hπ,
    Bicategory.whiskerLeft_id, Category.comp_id, Category.assoc]

/-- A map into a composite through a base point is colinear on representatives. -/
theorem colinear_chase_right {e : x ⟶ x} {f : x ⟶ y} {g : y ⟶ x} {h : x ⟶ x} {δ : e ⟶ e ≫ e}
    {η : e ⟶ h} {ι : h ⟶ f ≫ g} {π : f ≫ g ⟶ h} {b : g ⟶ g ≫ e}
    (H : η ≫ ι ≫ f ◁ b ≫ (α_ f g e).inv ≫ π ▷ e = δ ≫ η ▷ e) (hπ : π ≫ ι = 𝟙 (f ≫ g)) :
    δ ≫ (η ≫ ι) ▷ e = (η ≫ ι) ≫ f ◁ b ≫ (α_ f g e).inv := by
  rw [comp_whiskerRight, ← reassoc_of% H, ← comp_whiskerRight, hπ, id_whiskerRight,
    Category.comp_id, Category.assoc]

end Chase

section Modules

variable {B : Type u} [Bicategory.{w, v} B] {x y : B} {e : x ⟶ x} {f : x ⟶ y} {g : y ⟶ x}

/-- A condensation monad `e` that is isomorphic to `f ≫ g`, compatibly with the structure of a left
module on `f` and a right comodule on `g` whose relative tensor product is an identity, is
induced by a condensation. -/
theorem exists_condensation_of_modules (m : CondensationMonad e) (a : e ≫ f ⟶ f) (a' : f ⟶ e ≫ f)
    (b' : g ⟶ g ≫ e) (s : Retract (𝟙 y) (g ≫ f)) (φ : f ≫ g ≅ e)
    (hs : s.r ≫ s.i = b' ▷ f ≫ (α_ g e f).hom ≫ g ◁ a) (ha : a' ≫ a = 𝟙 f)
    (haa : a ≫ a' = m.comul ▷ f ≫ (α_ e e f).hom ≫ e ◁ a)
    (ht : φ.inv ▷ f ≫ (α_ f g f).hom ≫ f ◁ s.r ≫ (ρ_ f).hom = a)
    (hl : m.mul ≫ φ.inv = e ◁ φ.inv ≫ (α_ e f g).inv ≫ a ▷ g)
    (hl' : m.comul ≫ e ◁ φ.inv = φ.inv ≫ a' ▷ g ≫ (α_ e f g).hom)
    (hr' : m.comul ≫ φ.inv ▷ e = φ.inv ≫ f ◁ b' ≫ (α_ f g e).inv) :
    ∃ (c : Condensation x y) (ψ : c.f ≫ c.g ≅ e),
      c.mul ≫ ψ.hom = (ψ.hom ▷ (c.f ≫ c.g) ≫ e ◁ ψ.hom) ≫ m.mul ∧
        c.comul ≫ ψ.hom ▷ (c.f ≫ c.g) ≫ e ◁ ψ.hom = ψ.hom ≫ m.comul := by
  have hκ : (ρ_ f).inv ≫ f ◁ s.i ≫ (α_ f g f).inv ≫ φ.hom ▷ f = a' := by
    have h : a ≫ (ρ_ f).inv ≫ f ◁ s.i ≫ (α_ f g f).inv ≫ φ.hom ▷ f = a ≫ a' := by
      calc _ = φ.inv ▷ f ≫ (α_ f g f).hom ≫ f ◁ (s.r ≫ s.i) ≫ (α_ f g f).inv ≫ φ.hom ▷ f := by
            rw [← ht]; bicategory
        _ = (φ.inv ≫ f ◁ b' ≫ (α_ f g e).inv) ▷ f ≫ (α_ (f ≫ g) e f).hom ≫
              ((f ≫ g) ◁ a ≫ φ.hom ▷ f) := by rw [hs]; bicategory
        _ = m.comul ▷ f ⊗≫ (φ.inv ≫ φ.hom) ▷ (e ≫ f) ⊗≫ e ◁ a := by
            rw [← hr', whisker_exchange]; bicategory
        _ = a ≫ a' := by rw [φ.inv_hom_id, haa]; bicategory
    have h' := congrArg (a' ≫ ·) h
    simpa only [reassoc_of% ha] using h'
  refine ⟨⟨f, g, s⟩, φ, ?_, ?_⟩
  · calc _ = (φ.hom ≫ φ.inv) ▷ (f ≫ g) ⊗≫ f ◁ s.r ▷ g ⊗≫ φ.hom := by
          rw [φ.hom_inv_id]; simp only [Condensation.mul]; bicategory
      _ = φ.hom ▷ (f ≫ g) ≫ (α_ e f g).inv ≫ a ▷ g ≫ φ.hom := by rw [← ht]; bicategory
      _ = φ.hom ▷ (f ≫ g) ≫ e ◁ (φ.hom ≫ φ.inv) ≫ (α_ e f g).inv ≫ a ▷ g ≫ φ.hom := by
          rw [φ.hom_inv_id]; bicategory
      _ = φ.hom ▷ (f ≫ g) ≫ e ◁ φ.hom ≫ (e ◁ φ.inv ≫ (α_ e f g).inv ≫ a ▷ g) ≫ φ.hom := by
          simp only [Bicategory.whiskerLeft_comp, Category.assoc]
      _ = _ := by simp only [← hl, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · calc _ = ((ρ_ f).inv ≫ f ◁ s.i ≫ (α_ f g f).inv ≫ φ.hom ▷ f) ▷ g ≫ (α_ e f g).hom ≫
            e ◁ φ.hom := by simp only [Condensation.comul]; bicategory
      _ = φ.hom ≫ (φ.inv ≫ a' ▷ g ≫ (α_ e f g).hom) ≫ e ◁ φ.hom := by
          rw [hκ]; simp only [Category.assoc, Iso.hom_inv_id_assoc]
      _ = _ := by simp [← hl']

end Modules

section Completion

variable (B : Type u) [Bicategory.{w, v} B] [HomSplitting B]

/-- The inclusion of a bicategory into its Karoubi completion. -/
noncomputable def inclusion : B ⥤ᵖ KarObj B where
  obj := star
  map := ofHom
  map₂ := ofHomMap
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  mapId a := (regularStarIso a).symm
  mapComp f g := (compOfHomIso f g).symm
  map₂_whisker_left f _ _ η := by
    have h := compOfHomIso_naturality_right f η
    change _ = _ ≫ compWhiskerLeft _ _ ≫ _
    rw [Iso.symm_inv, h, Iso.symm_hom, Iso.inv_hom_id_assoc]
  map₂_whisker_right η h := by
    have h := compOfHomIso_naturality_left η h
    change _ = _ ≫ compWhiskerRight _ _ ≫ _
    rw [Iso.symm_inv, h, Iso.symm_hom, Iso.inv_hom_id_assoc]
  map₂_associator f g h := hom_ext <| assoc_chase
    (compπ_whiskerRight_hom (compOfHomIso f g).inv (ofHom h))
    (compπ_compAssoc_hom (ofHom f) (ofHom g) (ofHom h))
    (compπ_whiskerLeft_hom (ofHom f) (compOfHomIso g h).hom)
    (compπ_compι_star (ofHom g) (ofHom h)) (compπ_compι_star (ofHom f) (ofHom (g ≫ h)))
  map₂_left_unitor f := hom_ext <| left_unit_chase
    (compπ_whiskerRight_hom (regularStarIso _).inv (ofHom f)) (compπ_compLeftUnitor_hom (ofHom f))
  map₂_right_unitor f := hom_ext <| right_unit_chase
    (compπ_whiskerLeft_hom (ofHom f) (regularStarIso _).inv) (compπ_compRightUnitor_hom (ofHom f))

variable {B} {P : KarObj B} {y : B}

/-- A condensation monad that is equivalent to an object in the Karoubi completion is induced by a
condensation onto that object. -/
theorem exists_condensation_of_equivalence (E : Bicategory.Equivalence P (star y)) :
    ∃ (c : Condensation P.obj y) (φ : c.f ≫ c.g ≅ P.e),
      c.mul ≫ φ.hom = (φ.hom ▷ (c.f ≫ c.g) ≫ P.e ◁ φ.hom) ≫ P.m.mul ∧
        c.comul ≫ φ.hom ▷ (c.f ≫ c.g) ≫ P.e ◁ φ.hom = φ.hom ≫ P.m.comul := by
  let M : CondBimod P (star y) := E.hom
  let N : CondBimod (star y) P := E.inv
  let η : regular P ⟶ comp M N := E.unit.hom
  let ε : comp N M ⟶ regular (star y) := E.counit.hom
  have ht := congrArg Hom.hom (left_triangle_unfolded E)
  have T := triangle_chase (compπ_whiskerRight_hom η M) (compπ_compAssoc_hom M N M)
    (compπ_whiskerLeft_hom M ε) (compι_compπ M N) ht
    (compπ_compLeftUnitor_hom M) ((compπ_compRightUnitor_hom M).trans (actR_eq_of_star M))
    (congrArg Hom.hom (compRightUnitor M).inv_hom_id)
  have h₁ : Hom.hom (E.unit.inv : comp M N ⟶ regular P) ≫ Hom.hom η = 𝟙 (compX M N) :=
    congrArg Hom.hom E.unit.inv_hom_id
  have h₂ : Hom.hom η ≫ Hom.hom (E.unit.inv : comp M N ⟶ regular P) = 𝟙 P.e :=
    congrArg Hom.hom E.unit.hom_inv_id
  have h₃ : Hom.hom ε ≫ Hom.hom (E.counit.inv : regular (star y) ⟶ comp N M) = 𝟙 (compX N M) :=
    congrArg Hom.hom E.counit.hom_inv_id
  have h₄ : Hom.hom (E.counit.inv : regular (star y) ⟶ comp N M) ≫ Hom.hom ε = 𝟙 (𝟙 y) :=
    congrArg Hom.hom E.counit.inv_hom_id
  refine exists_condensation_of_modules P.m M.actL M.coactL N.coactR
    ⟨Hom.hom (E.counit.inv : regular (star y) ⟶ comp N M) ≫ compι N M, compπ N M ≫ Hom.hom ε, ?_⟩
    ⟨compπ M N ≫ Hom.hom (E.unit.inv : comp M N ⟶ regular P), Hom.hom η ≫ compι M N, ?_, ?_⟩
    ?_ M.coactL_actL M.actL_coactL_comul T ?_ ?_ ?_
  · exact comp_chase (compι_compπ N M) h₄
  · exact (comp_chase h₁ rfl).trans (compπ_compι_star M N)
  · exact comp_chase (compι_compπ M N) h₂
  · exact (comp_chase h₃ rfl).trans (compπ_compι N M)
  · exact linear_chase η.actL (compπ_compι_star M N)
  · exact colinear_chase_left η.coactL (compπ_compι_star M N)
  · exact colinear_chase_right η.coactR (compπ_compι_star M N)

end Completion

section Comparison

variable {B : Type u} [Bicategory.{w, v} B]

/-- In the Karoubi completion of a bicategory with adjoints an adjunction with split counit leads
from an object of the bicategory to each of its condensation monads. -/
theorem exists_adjunction_star [HomSplitting B] (h : ∀ {a b : B} (f : a ⟶ b), HasAdjoints f)
    (P : KarObj B) : ∃ (l : star P.obj ⟶ P) (r : P ⟶ star P.obj) (adj : l ⊣ r) (t : 𝟙 P ⟶ r ≫ l),
      t ≫ adj.counit = 𝟙 (𝟙 P) := by
  have : ∀ P Q : KarObj B, IsIdempotentComplete (P ⟶ Q) := IsKaroubiComplete.homIdempotentComplete
  let c : Condensation (star P.obj) P := ⟨fromStar P, toStar P, condensateRetract P⟩
  obtain ⟨⟨r, ⟨adj⟩⟩, -⟩ := h (comp (fromStar P) (toStar P)).X
  obtain ⟨s, ⟨adj'⟩⟩ := exists_rightAdjoint_of_retract (f := c.f ≫ c.g)
    (mapAdjunction (inclusion B) adj) (Retract.ofIso (isoOfHom _))
  exact ⟨c.f, exists_adjunction_of_condensation c adj'⟩

/-- **Condensation monads and separable monads.**  A bicategory in which idempotent 2-morphisms
split and 1-morphisms have adjoints is Karoubi complete exactly when its separable monads split. -/
theorem isKaroubiComplete_iff_separableMonadsSplit [h₀ : ∀ a b : B, IsIdempotentComplete (a ⟶ b)]
    (h : ∀ {a b : B} (f : a ⟶ b), HasAdjoints f) :
    IsKaroubiComplete B ↔ SeparableMonadsSplit B := by
  refine ⟨fun _ => separableMonadsSplit_of_isKaroubiComplete, fun hB => ⟨?_, h₀⟩⟩
  intro x e m
  let _ : HomSplitting B := ⟨fun p hp => Classical.choice <| by
    obtain ⟨Y, i, π, h₁, h₂⟩ := IsIdempotentComplete.idempotents_split _ p hp
    exact ⟨⟨Y, π, i, h₁, h₂⟩⟩⟩
  have : ∀ P Q : KarObj B, IsIdempotentComplete (P ⟶ Q) := IsKaroubiComplete.homIdempotentComplete
  have : ((inclusion B).mapFunctor x x).IsEquivalence :=
    inferInstanceAs (starHomEquiv x x).inverse.IsEquivalence
  obtain ⟨l, r, adj, t, ht⟩ := exists_adjunction_star h ⟨x, e, m⟩
  obtain ⟨y, ⟨E⟩⟩ := exists_equivalence_of_adjunction (inclusion B) hB adj t ht
  exact ⟨y, exists_condensation_of_equivalence (P := ⟨x, e, m⟩)
    (Bicategory.Equivalence.mkOfAdjointifyCounit E.counit.symm E.unit.symm)⟩

variable [∀ a b : B, Preadditive (a ⟶ b)] {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)]
  [LocallyLinear k B]

/-- **Finite semisimple 2-categories by condensation monads.**  A linear 2-category is finite
semisimple exactly when its categories of 1-morphisms are finite semisimple, its 1-morphisms have
adjoints, it has direct sums of objects, every condensation monad is induced by a condensation, and
there are finitely many simple objects up to equivalence. -/
theorem isFiniteSemisimpleTwoCategory_iff_isKaroubiComplete :
    IsFiniteSemisimpleTwoCategory B k ↔
      (∀ a b : B, Linear.IsFiniteSemisimple k (a ⟶ b)) ∧
      (∀ {a b : B} (f : a ⟶ b), HasAdjoints f) ∧ HasFiniteDirectSums B ∧ IsKaroubiComplete B ∧
      Finite (Quot fun X Y : {X : B // Simple (𝟙 X)} =>
        Nonempty (Bicategory.Equivalence X.1 Y.1)) := by
  have key (h : ∀ a b : B, Linear.IsFiniteSemisimple k (a ⟶ b))
      (h' : ∀ {a b : B} (f : a ⟶ b), HasAdjoints f) :
      IsKaroubiComplete B ↔ SeparableMonadsSplit B :=
    haveI := fun a b : B => (h a b).1.toIsIdempotentComplete
    isKaroubiComplete_iff_separableMonadsSplit h'
  exact ⟨fun h => ⟨h.1, h.2, h.3, (key h.1 h.2).2 h.4, h.5⟩,
    fun ⟨h₁, h₂, h₃, h₄, h₅⟩ => ⟨h₁, h₂, h₃, (key h₁ h₂).1 h₄, h₅⟩⟩

end Comparison

end Checks.KaroubiComplete
