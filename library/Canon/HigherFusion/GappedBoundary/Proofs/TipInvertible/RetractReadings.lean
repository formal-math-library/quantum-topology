/-
Readings of classes of retracts of identities.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.CellFunctors
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.SplitClasses

/-!
# Readings of classes of retracts of identities

A 2-morphism of the homotopy bicategory reads a class of a retract of an identity up to an
isomorphism of its ends. These 2-morphisms are kept by conjugation and by whiskering on either
side, are idempotent, and pass to mates.

* `HigherFusion.ReadsIdRetract`
* `HigherFusion.ReadsIdRetract.whiskerLeft`, `HigherFusion.ReadsIdRetract.whiskerRight`
* `HigherFusion.ReadsIdRetract.sandwich`, `HigherFusion.ReadsIdRetract.conjugate`
-/

universe v

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading
open scoped Bicategory

noncomputable section

namespace HigherFusion

variable {n : ℕ} {X : NUpleSimplicialSpace.{v} (n + 3)} {hX : IsCompleteNFoldSegal X}
  {u x z : X.Obj}

/-- Reading the class of a retract of an identity, up to an isomorphism of the ends. -/
def ReadsIdRetract (hX : IsCompleteNFoldSegal X) {x y : X.Obj}
    {F : markedObj (n := n + 1) hX x ⟶ markedObj (n := n + 1) hX y} (θ : F ⟶ F) : Prop :=
  ∃ (p : (X.homSpace x y).Obj) (i : F ≅ (arrowHom hX x y).obj (hoCat.mk p))
    (φ : hoCat.mk p ⟶ hoCat.mk p), IsIdRetractClass φ ∧
      θ = i.hom ≫ (arrowHom hX x y).map φ ≫ i.inv

/-- The reading of a class of a retract of an identity. -/
theorem readsIdRetract_map {p : (X.homSpace x z).Obj} {φ : hoCat.mk p ⟶ hoCat.mk p}
    (h : IsIdRetractClass φ) : ReadsIdRetract hX ((arrowHom hX x z).map φ) :=
  ⟨p, Iso.refl _, φ, h, by simp⟩

variable {F G : markedObj (n := n + 1) hX x ⟶ markedObj (n := n + 1) hX z}

/-- Conjugation keeps them. -/
theorem ReadsIdRetract.conj {θ : F ⟶ F} (h : ReadsIdRetract hX θ) (i : G ≅ F) :
    ReadsIdRetract hX (i.hom ≫ θ ≫ i.inv) := by
  obtain ⟨p, j, φ, hφ, rfl⟩ := h
  exact ⟨p, i ≪≫ j, φ, hφ, by simp⟩

/-- At a chosen arrow such a 2-morphism reads a class of a retract of its identity. -/
theorem ReadsIdRetract.exists_class {θ : F ⟶ F} (h : ReadsIdRetract hX θ)
    {q : (X.homSpace x z).Obj} (i : F ≅ (arrowHom hX x z).obj (hoCat.mk q)) :
    ∃ φ : hoCat.mk q ⟶ hoCat.mk q, IsIdRetractClass φ ∧
      θ = i.hom ≫ (arrowHom hX x z).map φ ≫ i.inv := by
  obtain ⟨p, j, φ, hφ, rfl⟩ := h
  let e := (arrowHom hX x z).preimageIso (j.symm ≪≫ i)
  exact ⟨e.inv ≫ φ ≫ e.hom, hφ.conj (isCompleteNFoldSegal_homSpace hX x z) e, by simp [e]⟩

/-- They are idempotent. -/
theorem ReadsIdRetract.comp_self {θ : F ⟶ F} (h : ReadsIdRetract hX θ) : θ ≫ θ = θ := by
  obtain ⟨p, j, φ, hφ, rfl⟩ := h
  have := congrArg (arrowHom hX x z).map
    (hφ.comp_self (isCompleteNFoldSegal_homSpace hX x z))
  rw [Functor.map_comp] at this
  simp [reassoc_of% this]

/-- A functor on classes that keeps the identity keeps classes of retracts of identities. -/
theorem isIdRetractClass_of_functor {Y Z : NUpleSimplicialSpace.{v} (n + 2)}
    (hZ : IsCompleteNFoldSegal Z) {a : Y.Obj} {b : Z.Obj}
    (Φ : hoCat (Y.homSpace a a) ⥤ hoCat (Z.homSpace b b))
    (h₁ : hoCat.homMk (Φ.obj (hoCat.mk (Y.idHom a))).as = 𝟙 _) {e : (Y.homSpace a a).Obj}
    (R : Retract (hoCat.mk e) (hoCat.mk (Y.idHom a))) :
    IsIdRetractClass (hoCat.homMk (Φ.obj (hoCat.mk e)).as) := by
  obtain ⟨i⟩ := nonempty_iso_of_homMk_eq hZ (a := (Φ.obj (hoCat.mk (Y.idHom a))).as)
    (a' := Z.idHom b) (h₁.trans (hoCat.homMk_idHom b).symm)
  exact ⟨_, rfl, ⟨(R.map Φ).trans (Retract.ofIso i)⟩⟩

/-- Whiskering before keeps them. -/
theorem ReadsIdRetract.whiskerLeft {θ : F ⟶ F} (h : ReadsIdRetract hX θ)
    (H : markedObj (n := n + 1) hX u ⟶ markedObj (n := n + 1) hX x) :
    ReadsIdRetract hX (H ◁ θ) := by
  obtain ⟨p, j, _, ⟨e, rfl, ⟨R⟩⟩, rfl⟩ := h
  obtain ⟨a, ⟨i⟩⟩ := exists_arrowHom_iso hX H
  obtain ⟨d, ⟨J⟩⟩ := exists_arrowHom_iso hX
    ((arrowHom hX u x).obj (hoCat.mk a) ≫ (arrowHom hX x z).obj (hoCat.mk p))
  obtain ⟨Φ, -, hΦ⟩ := exists_whiskerLeftFunctor hX a (b := p) (b' := p) J.inv J.hom
  have h₁ : hoCat.homMk (Φ.obj (hoCat.mk ((X.homSpace x z).idHom p))).as = 𝟙 (hoCat.mk d) := by
    refine (arrowHom hX u z).map_injective ?_
    have hid : hoCat.homMk (hoCat.mk ((X.homSpace x z).idHom p)).as = 𝟙 (hoCat.mk p) :=
      hoCat.homMk_idHom p
    rw [hΦ, hid]
    simp
  refine ⟨d, Bicategory.whiskerRightIso i _ ≪≫ Bicategory.whiskerLeftIso _ j ≪≫ J, _,
    isIdRetractClass_of_functor (isCompleteNFoldSegal_homSpace hX u z) Φ h₁ R, ?_⟩
  have key : ∀ Y : F ⟶ F, H ◁ Y = i.hom ▷ F ≫ _ ◁ Y ≫ i.inv ▷ F := fun Y => by
    simp [← Bicategory.whisker_exchange_assoc]
  rw [key]
  simp [hΦ]
  rfl

/-- Whiskering after keeps them. -/
theorem ReadsIdRetract.whiskerRight {u' : X.Obj} {θ : F ⟶ F} (h : ReadsIdRetract hX θ)
    (H : markedObj (n := n + 1) hX z ⟶ markedObj (n := n + 1) hX u') :
    ReadsIdRetract hX (θ ▷ H) := by
  obtain ⟨p, j, _, ⟨e, rfl, ⟨R⟩⟩, rfl⟩ := h
  obtain ⟨b, ⟨i⟩⟩ := exists_arrowHom_iso hX H
  obtain ⟨d, ⟨J⟩⟩ := exists_arrowHom_iso hX
    ((arrowHom hX x z).obj (hoCat.mk p) ≫ (arrowHom hX z u').obj (hoCat.mk b))
  obtain ⟨Φ, hΦ⟩ := exists_whiskerRightFunctor hX b (a := p) (a' := p) J.inv J.hom
  have h₁ : hoCat.homMk (Φ.obj (hoCat.mk ((X.homSpace x z).idHom p))).as = 𝟙 (hoCat.mk d) := by
    refine (arrowHom hX x u').map_injective ?_
    have hid : hoCat.homMk (hoCat.mk ((X.homSpace x z).idHom p)).as = 𝟙 (hoCat.mk p) :=
      hoCat.homMk_idHom p
    rw [hΦ, hid]
    simp
  refine ⟨d, Bicategory.whiskerLeftIso _ i ≪≫ Bicategory.whiskerRightIso j _ ≪≫ J, _,
    isIdRetractClass_of_functor (isCompleteNFoldSegal_homSpace hX x u') Φ h₁ R, ?_⟩
  have key : ∀ Y : F ⟶ F, Y ▷ H = F ◁ i.hom ≫ Y ▷ _ ≫ F ◁ i.inv := fun Y => by
    simp [Bicategory.whisker_exchange_assoc]
  rw [key]
  simp [hΦ]
  rfl

/-- They are kept between two 2-morphisms whose composite is one. -/
theorem ReadsIdRetract.sandwich {i : F ⟶ G} {p : G ⟶ F} (hip : ReadsIdRetract hX (i ≫ p))
    {θ : G ⟶ G} (h : ReadsIdRetract hX θ) : ReadsIdRetract hX (i ≫ θ ≫ p) := by
  obtain ⟨b, j, _, ⟨e, rfl, ⟨R⟩⟩, rfl⟩ := h
  obtain ⟨a, ⟨k⟩⟩ := exists_arrowHom_iso hX F
  obtain ⟨ψ, hψ, hk⟩ := hip.exists_class k
  have hY := isCompleteNFoldSegal_homSpace hX x z
  obtain ⟨Φ, -, hΦ⟩ := exists_conjFunctor hY ((arrowHom hX x z).preimage (k.inv ≫ i ≫ j.hom))
    ((arrowHom hX x z).preimage (j.inv ≫ p ≫ k.hom))
  have h₁ : hoCat.homMk (Φ.obj (hoCat.mk ((X.homSpace x z).idHom b))).as = ψ := by
    refine (arrowHom hX x z).map_injective ?_
    have hid : hoCat.homMk (hoCat.mk ((X.homSpace x z).idHom b)).as = 𝟙 (hoCat.mk b) :=
      hoCat.homMk_idHom b
    rw [hΦ, hid, ← cancel_epi k.hom, ← cancel_mono k.inv]
    simp only [Category.assoc, ← hk]
    simp
  obtain ⟨R'⟩ := nonempty_retract_of_isIdRetractClass hψ h₁ hY
  refine ⟨a, k, _, ⟨_, rfl, ⟨(R.map Φ).trans R'⟩⟩, ?_⟩
  rw [hΦ]
  simp
  rfl

/-- They pass to mates. -/
theorem ReadsIdRetract.conjugate {F' : markedObj (n := n + 1) hX z ⟶ markedObj (n := n + 1) hX x}
    (adj : Bicategory.Adjunction F F') {θ : F ⟶ F} (h : ReadsIdRetract hX θ) :
    ReadsIdRetract hX (Bicategory.conjugateEquiv adj adj θ) := by
  let a : F' ⟶ F' ≫ F ≫ F' := (ρ_ _).inv ≫ F' ◁ adj.unit
  let b : F' ≫ F ≫ F' ⟶ F' := (α_ _ _ _).inv ≫ adj.counit ▷ F' ≫ (λ_ _).hom
  have hab : a ≫ b = 𝟙 F' := by
    calc
      _ = 𝟙 _ ⊗≫ Bicategory.rightZigzag adj.unit adj.counit ⊗≫ 𝟙 _ := by
        simp only [a, b, Bicategory.rightZigzag]; bicategory
      _ = _ := by rw [adj.right_triangle]; bicategory
  have h₁ : ReadsIdRetract hX (a ≫ b) := by
    obtain ⟨q, ⟨j⟩⟩ := exists_arrowHom_iso hX F'
    exact ⟨q, j, 𝟙 _, isIdRetractClass_id q, by rw [hab]; simp⟩
  convert h₁.sandwich ((h.whiskerRight F').whiskerLeft F') using 1
  rw [Bicategory.conjugateEquiv_apply']
  simp only [a, b]
  bicategory

end HigherFusion

end
