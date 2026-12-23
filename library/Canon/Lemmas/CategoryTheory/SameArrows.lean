import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.HomCongr
import Mathlib.CategoryTheory.Localization.Predicate
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Shift.CommShift

/-!
# Corresponding arrows

Two functors on a category may have values whose arrows from two fixed objects correspond to each
other, naturally.  If the functors are additive this correspondence respects sums.  So it takes
finite sets that generate the arrows to the values at an object, over maps of this object, to such
sets.

## Main definitions and results

* `CategoryTheory.HaveSameArrows`
* `CategoryTheory.HasFiniteArrows`
* `CategoryTheory.HasFiniteArrows.of_haveSameArrows`
-/

universe v

namespace CategoryTheory

open Limits

variable {C D D' D'' : Type*} [Category* C] [Category* D] [Category* D'] [Category* D'']

/-- The arrows from `X` to the values of `F` correspond naturally to those from `X'` to the values
of `F'`. -/
def HaveSameArrows (F : C ⥤ D) (X : D) (F' : C ⥤ D') (X' : D') : Prop :=
  ∃ σ : ∀ M, (X ⟶ F.obj M) ≃ (X' ⟶ F'.obj M),
    ∀ ⦃M N : C⦄ (g : M ⟶ N) (φ : X ⟶ F.obj M), σ N (φ ≫ F.map g) = σ M φ ≫ F'.map g

variable {F : C ⥤ D} {X : D} {F' : C ⥤ D'} {X' : D'} {F'' : C ⥤ D''} {X'' : D''}

namespace HaveSameArrows

theorem refl (F : C ⥤ D) (X : D) : HaveSameArrows F X F X :=
  ⟨fun _ => .refl _, fun _ _ _ _ => rfl⟩

theorem symm (h : HaveSameArrows F X F' X') : HaveSameArrows F' X' F X := by
  obtain ⟨σ, hσ⟩ := h
  refine ⟨fun M => (σ M).symm, fun M N g φ => (σ N).injective ?_⟩
  rw [hσ, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem trans (h : HaveSameArrows F X F' X') (h' : HaveSameArrows F' X' F'' X'') :
    HaveSameArrows F X F'' X'' := by
  obtain ⟨σ, hσ⟩ := h
  obtain ⟨τ, hτ⟩ := h'
  exact ⟨fun M => (σ M).trans (τ M), fun M N g φ => by simp [hσ, hτ]⟩

/-- Isomorphic functors and objects. -/
theorem of_iso {F' : C ⥤ D} {X' : D} (i : F ≅ F') (j : X ≅ X') : HaveSameArrows F X F' X' :=
  ⟨fun M => j.homCongr (i.app M), fun M N g φ => by simp⟩

/-- Functors on another category. -/
theorem precomp {B : Type*} [Category* B] (G : B ⥤ C) (h : HaveSameArrows F X F' X') :
    HaveSameArrows (G ⋙ F) X (G ⋙ F') X' :=
  ⟨fun M => h.choose (G.obj M), fun _ _ g φ => h.choose_spec (G.map g) φ⟩

/-- Values of fully faithful functors. -/
theorem of_fullyFaithful (F : C ⥤ D) (X : D) (G : D ⥤ D') [G.Full] [G.Faithful] :
    HaveSameArrows F X (F ⋙ G) (G.obj X) :=
  ⟨fun _ => (Functor.FullyFaithful.ofFullyFaithful G).homEquiv, fun _ _ _ _ => G.map_comp _ _⟩

/-- Corepresented functors. -/
theorem of_coyoneda {C : Type*} [Category.{v} C] {D : Type*} [Category.{v} D] {F : C ⥤ D} {X : C}
    {X' : D} (i : coyoneda.obj (.op X) ≅ F ⋙ coyoneda.obj (.op X')) :
    HaveSameArrows (𝟭 C) X F X' :=
  ⟨fun M => (i.app M).toEquiv, fun _ _ g φ => congr($(i.hom.naturality g) φ)⟩

/-- Values of adjoint functors. -/
theorem of_adjunction {L : D' ⥤ D} {G : D ⥤ D'} (adj : L ⊣ G) (F : C ⥤ D) (X' : D') :
    HaveSameArrows F (L.obj X') (F ⋙ G) X' :=
  ⟨fun M => adj.homEquiv X' (F.obj M), fun _ _ g φ => adj.homEquiv_naturality_right φ (F.map g)⟩

/-- Functors on a localization. -/
theorem of_localization {B C D D' : Type*} [Category* B] [Category* C] [Category.{v} D]
    [Category.{v} D'] (L : B ⥤ C) (W : MorphismProperty B) [L.IsLocalization W] {F : C ⥤ D} {X : D}
    {F' : C ⥤ D'} {X' : D'} (h : HaveSameArrows (L ⋙ F) X (L ⋙ F') X') :
    HaveSameArrows F X F' X' := by
  obtain ⟨σ, hσ⟩ := h
  let G := F ⋙ coyoneda.obj (.op X)
  let G' := F' ⋙ coyoneda.obj (.op X')
  let e : L ⋙ G ≅ L ⋙ G' := NatIso.ofComponents (fun M => (σ M).toIso) fun g => by
    ext φ
    exact hσ g φ
  let e' := Localization.liftNatIso L W (L ⋙ G) (L ⋙ G') G G' e
  exact ⟨fun M => (e'.app M).toEquiv, fun _ _ g φ => congr($(e'.hom.naturality g) φ)⟩

/-- Translates of objects. -/
theorem shift {A : Type*} [AddGroup A] [HasShift D A] (F : C ⥤ D) (X : D) {a b : A}
    (h : a + b = 0) : HaveSameArrows (F ⋙ shiftFunctor D a) X F (X⟦b⟧) := by
  refine ⟨fun M => ((Functor.FullyFaithful.ofFullyFaithful (shiftFunctor D b)).homEquiv).trans
    ((Iso.refl _).homCongr ((shiftFunctorCompIsoId D a b h).app (F.obj M))), fun M N g φ => ?_⟩
  have := (shiftFunctorCompIsoId D a b h).hom.naturality (F.map g)
  dsimp at this
  simp [this]

/-- Functors that commute with translations. -/
theorem translate {A : Type*} [AddGroup A] [HasShift C A] [HasShift D A] {G : C ⥤ D}
    [G.CommShift A] {Y : C} {X : D} (h : HaveSameArrows (𝟭 C) Y G X) (a : A) :
    HaveSameArrows (shiftFunctor C a) Y G (X⟦-a⟧) :=
  ((h.precomp (shiftFunctor C a)).trans (.of_iso (G.commShiftIso a) (.refl _))).trans
    (.shift _ _ (add_neg_cancel a))

/-- The correspondence respects sums. -/
theorem map_add [Preadditive C] [HasBinaryBiproducts C] [Preadditive D] [Preadditive D']
    [F.Additive] [F'.Additive] {σ : ∀ M, (X ⟶ F.obj M) ≃ (X' ⟶ F'.obj M)}
    (hσ : ∀ ⦃M N : C⦄ (g : M ⟶ N) (φ : X ⟶ F.obj M), σ N (φ ≫ F.map g) = σ M φ ≫ F'.map g) {M : C}
    (φ ψ : X ⟶ F.obj M) : σ M (φ + ψ) = σ M φ + σ M ψ := by
  let χ : X ⟶ F.obj (M ⊞ M) := φ ≫ F.map biprod.inl + ψ ≫ F.map biprod.inr
  have h1 : χ ≫ F.map biprod.fst = φ := by
    simp [χ, ← Functor.map_comp]
  have h2 : χ ≫ F.map biprod.snd = ψ := by
    simp [χ, ← Functor.map_comp]
  have h3 : χ ≫ F.map (biprod.fst + biprod.snd) = φ + ψ := by
    rw [Functor.map_add, Preadditive.comp_add, h1, h2]
  rw [← h3, hσ, Functor.map_add, Preadditive.comp_add, ← hσ, ← hσ, h1, h2]

end HaveSameArrows

/-- Finitely many arrows generate the arrows from `X` to `Y` over the maps `ν a`. -/
def HasFiniteArrows [Preadditive D] {K : Type*} (X : D) {Y : D} (ν : K → (Y ⟶ Y)) : Prop :=
  ∃ (n : ℕ) (g : Fin n → (X ⟶ Y)), ∀ φ : X ⟶ Y, ∃ r : Fin n → K, φ = ∑ i, g i ≫ ν (r i)

/-- **Corresponding arrows are finitely generated** together. -/
theorem HasFiniteArrows.of_haveSameArrows [Preadditive C] [HasBinaryBiproducts C] [Preadditive D]
    [Preadditive D'] [F.Additive] [F'.Additive] (h : HaveSameArrows F X F' X') {M : C} {K : Type*}
    {ν : K → (M ⟶ M)} (hν : HasFiniteArrows X fun a => F.map (ν a)) :
    HasFiniteArrows X' fun a => F'.map (ν a) := by
  obtain ⟨σ, hσ⟩ := h
  obtain ⟨n, g, hg⟩ := hν
  let σ' : (X ⟶ F.obj M) ≃+ (X' ⟶ F'.obj M) := { σ M with map_add' := HaveSameArrows.map_add hσ }
  refine ⟨n, fun i => σ M (g i), fun φ => ?_⟩
  obtain ⟨r, hr⟩ := hg (σ'.symm φ)
  refine ⟨r, (σ'.apply_symm_apply φ).symm.trans ?_⟩
  rw [hr, map_sum]
  exact Finset.sum_congr rfl fun i _ => hσ _ _

/-- Arrows from translates. -/
theorem HasFiniteArrows.of_shift [Preadditive C] [HasBinaryBiproducts C] {A : Type*} [AddGroup A]
    [HasShift C A] [∀ a : A, (shiftFunctor C a).Additive] {X M : C} {K : Type*} {ν : K → (M ⟶ M)}
    {a b d : A} (h : HasFiniteArrows (X⟦d⟧) fun r => (ν r)⟦a⟧' ) (hb : b + d = a) :
    HasFiniteArrows X fun r => (ν r)⟦b⟧' :=
  .of_haveSameArrows (F := shiftFunctor C a) (F' := shiftFunctor C b)
    ((HaveSameArrows.of_iso (shiftFunctorAdd' C b d a hb) (.refl _)).trans
      (HaveSameArrows.of_fullyFaithful (shiftFunctor C b) X (shiftFunctor C d)).symm) h

end CategoryTheory
