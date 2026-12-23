import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.Good
import Canon.Lemmas.HigherCat.HoMonoidalBraided
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# Universal arrows and exact pairings

On a symmetric monoidal Segal space the two Segal morphisms identify objects over `⟨2⟩` with
pairs, and the fold with the tensor product.  Under this identification an arrow from a fold to
the unit is universal as soon as it is the evaluation of an exact pairing, and conversely when
its first object has a dual.  Universality itself only sees the arrow up to isomorphism.

## Main results

* `CobordismLow.DimensionOne.existsUnique_lift_of_bijective`: universality from bijectivity of
  pairings.
* `CobordismLow.DimensionOne.IsUniversalArrow.of_iso`: invariance under isomorphisms.
* `CobordismLow.DimensionOne.isUniversalArrow_of_exactPairing`: exact pairings are universal.
* `CobordismLow.DimensionOne.IsUniversalArrow.exists_exactPairing`: universal arrows on
  dualizable objects are exact.
-/

open CategoryTheory MonoidalCategory HigherCat HigherCat.NUpleSimplicialSpace

namespace CobordismLow.DimensionOne

section Algebra

universe v v' u u'

variable {D : Type u} [Category.{v} D] [MonoidalCategory D]

/-- Composition with the evaluation of an exact pairing identifies the arrows to the dual with
the pairings. -/
theorem bijective_whiskerLeft_comp_evaluation {x y : D} (p : ExactPairing y x) (z : D) :
    Function.Bijective fun b : z ⟶ y => x ◁ b ≫ p.evaluation' := by
  have e : (fun b : z ⟶ y => x ◁ b ≫ p.evaluation') =
      (tensorLeftHomEquiv z y x (𝟙_ D)).symm ∘ fun b => b ≫ (ρ_ y).inv := by
    funext b
    simp [tensorLeftHomEquiv, ExactPairing.evaluation, unitors_equal]
  rw [e]
  exact (Equiv.bijective _).comp (Iso.homToEquiv (ρ_ y).symm).bijective

/-- An exact pairing transported along isomorphisms of both objects. -/
theorem exists_exactPairing_congr {x y x' y' : D} (p : ExactPairing y x) (a : x' ≅ x)
    (b : y' ≅ y) :
    ∃ q : ExactPairing y' x', q.evaluation' = (a.hom ⊗ₘ b.hom) ≫ p.evaluation' :=
  ⟨@exactPairingCongr _ _ _ y' y x' x p b a, by
    rw [tensorHom_def', Category.assoc]
    rfl⟩

variable {E : Type u'} [Category.{v'} E] {P₀ P₁ μ : E ⥤ D} [(P₀.prod' P₁).IsEquivalence]
  (τ : P₀.prod' P₁ ⋙ tensor D ≅ μ)

/-- When pairs are objects of `E` and their tensor products are values of `μ`, an arrow out of a
value of `μ` is universal when composition with it is bijective on the arrows to its second
part. -/
theorem existsUnique_lift_of_bijective {T S : E} {U : D} (f : μ.obj T ⟶ U)
    (hb : Function.Bijective fun b : P₁.obj S ⟶ P₁.obj T =>
      P₀.obj T ◁ b ≫ τ.hom.app T ≫ f)
    (j : P₀.obj S ≅ P₀.obj T) (g : μ.obj S ⟶ U) :
    ∃! Φ : S ⟶ T, P₀.map Φ = j.hom ∧ μ.map Φ ≫ f = g := by
  obtain ⟨b, hb₁, hb₂⟩ := Function.bijective_iff_existsUnique _ |>.1 hb
    (j.inv ▷ P₁.obj S ≫ τ.hom.app S ≫ g)
  have key : ∀ Φ : S ⟶ T, P₀.map Φ = j.hom → (μ.map Φ ≫ f = g ↔
      P₀.obj T ◁ P₁.map Φ ≫ τ.hom.app T ≫ f = j.inv ▷ P₁.obj S ≫ τ.hom.app S ≫ g) := by
    intro Φ hΦ
    have n : (P₀.map Φ ⊗ₘ P₁.map Φ) ≫ τ.hom.app T = τ.hom.app S ≫ μ.map Φ := τ.hom.naturality Φ
    rw [← cancel_epi (τ.hom.app S), ← cancel_epi (j.inv ▷ P₁.obj S)]
    have e : j.inv ▷ P₁.obj S ≫ τ.hom.app S ≫ μ.map Φ ≫ f =
        P₀.obj T ◁ P₁.map Φ ≫ τ.hom.app T ≫ f := by
      rw [← Category.assoc (τ.hom.app S), ← n, hΦ, tensorHom_def]
      simp [← comp_whiskerRight_assoc]
    rw [← e]
  refine ⟨(P₀.prod' P₁).preimage (Prod.mkHom j.hom b), ?_, ?_⟩
  · have h := (P₀.prod' P₁).map_preimage (X := S) (Y := T) (Prod.mkHom j.hom b)
    have h₀ := congrArg Prod.fst h
    have h₁ := congrArg Prod.snd h
    exact ⟨h₀, (key _ h₀).2
      ((congrArg (fun t => P₀.obj T ◁ t ≫ τ.hom.app T ≫ f) h₁).trans hb₁)⟩
  · rintro Φ ⟨h₀, hΦ⟩
    refine (P₀.prod' P₁).map_injective ((Prod.ext h₀ (hb₂ _ ((key Φ h₀).1 hΦ))).trans
      ((P₀.prod' P₁).map_preimage _).symm)

/-- When pairs are objects of `E` and their tensor products are values of `μ`, the evaluation of
an exact pairing is universal among the arrows out of the values of `μ`. -/
theorem existsUnique_lift_of_exactPairing {T S : E} {U : D} (υ : U ≅ 𝟙_ D) (f : μ.obj T ⟶ U)
    (p : ExactPairing (P₁.obj T) (P₀.obj T))
    (hp : p.evaluation' = τ.hom.app T ≫ f ≫ υ.hom)
    (j : P₀.obj S ≅ P₀.obj T) (g : μ.obj S ⟶ U) :
    ∃! Φ : S ⟶ T, P₀.map Φ = j.hom ∧ μ.map Φ ≫ f = g := by
  refine existsUnique_lift_of_bijective τ f ?_ j g
  have e : (fun b : P₁.obj S ⟶ P₁.obj T => P₀.obj T ◁ b ≫ τ.hom.app T ≫ f) =
      (fun t => t ≫ υ.inv) ∘ fun b => P₀.obj T ◁ b ≫ p.evaluation' := by
    funext b
    simp [hp]
  rw [e]
  exact (Iso.homToEquiv υ.symm).bijective.comp (bijective_whiskerLeft_comp_evaluation p _)

/-- When pairs are objects of `E` and their tensor products are values of `μ`, a universal arrow
on an object with a dual is the evaluation of an exact pairing. -/
theorem exists_exactPairing_of_existsUnique_lift [BraidedCategory D] {T : E} {U : D}
    (υ : U ≅ 𝟙_ D) (f : μ.obj T ⟶ U) (hd : Nonempty (HasRightDual (P₀.obj T)))
    (huniv : ∀ (S : E) (j : P₀.obj S ≅ P₀.obj T) (g : μ.obj S ⟶ U),
      ∃! Φ : S ⟶ T, P₀.map Φ = j.hom ∧ μ.map Φ ≫ f = g) :
    ∃ p : ExactPairing (P₁.obj T) (P₀.obj T), p.evaluation' = τ.hom.app T ≫ f ≫ υ.hom := by
  obtain ⟨d⟩ := hd
  let x := P₀.obj T
  obtain ⟨S, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := P₀.prod' P₁) (x, d.rightDual)
  let j : P₀.obj S ≅ x := (CategoryTheory.Prod.fst D D).mapIso e
  obtain ⟨q, hq⟩ := exists_exactPairing_congr (BraidedCategory.exactPairing_swap x d.rightDual) j
    ((CategoryTheory.Prod.snd D D).mapIso e)
  let g : μ.obj S ⟶ U := τ.inv.app S ≫ q.evaluation' ≫ υ.inv
  have hg : q.evaluation' = τ.hom.app S ≫ g ≫ υ.hom := by simp [g]
  obtain ⟨Φ, ⟨hΦ₀, hΦ⟩, -⟩ := huniv S j g
  obtain ⟨Ψ, ⟨hΨ₀, hΨ⟩, -⟩ := existsUnique_lift_of_exactPairing τ υ g q hg j.symm f
  have h₁ : Φ ≫ Ψ = 𝟙 S := (existsUnique_lift_of_exactPairing τ υ g q hg (Iso.refl _) g).unique
    ⟨by simp [hΦ₀, hΨ₀], by simp [hΨ, hΦ]⟩ ⟨by simp, by simp⟩
  have h₂ : Ψ ≫ Φ = 𝟙 T := (huniv T (Iso.refl _) f).unique
    ⟨by simp [hΦ₀, hΨ₀], by simp [hΨ, hΦ]⟩ ⟨by simp, by simp⟩
  obtain ⟨p, hp⟩ := exists_exactPairing_congr q (P₀.mapIso ⟨Ψ, Φ, h₂, h₁⟩)
    (P₁.mapIso ⟨Ψ, Φ, h₂, h₁⟩)
  refine ⟨p, hp.trans ?_⟩
  have n : (P₀.map Ψ ⊗ₘ P₁.map Ψ) ≫ τ.hom.app S = τ.hom.app T ≫ μ.map Ψ := τ.hom.naturality Ψ
  simp only [Functor.mapIso_hom, hg]
  rw [← Category.assoc, n, Category.assoc, ← Category.assoc (μ.map Ψ), hΨ]

end Algebra

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 1)} {T : hoCat (A.obj (2 : ℕ))}
  {U : hoCat (A.obj (1 : ℕ))}
  {f : (hoCat.map (A.map (SegalGamma.ofFun (m' := 1) ![1, 1]))).obj T ⟶ U}

/-- Universality is invariant under isomorphisms of the object over `⟨2⟩` and of the target. -/
theorem IsUniversalArrow.of_iso (hf : IsUniversalArrow A f) {T' : hoCat (A.obj (2 : ℕ))}
    {U' : hoCat (A.obj (1 : ℕ))} (Φ : T' ≅ T) (u : U ≅ U')
    {f' : (hoCat.map (A.map (SegalGamma.ofFun (m' := 1) ![1, 1]))).obj T' ⟶ U'}
    (h : (hoCat.map (A.map (SegalGamma.ofFun (m' := 1) ![1, 1]))).map Φ.hom ≫ f ≫ u.hom = f') :
    IsUniversalArrow A f' := by
  intro S j g
  obtain ⟨Ψ, ⟨h₀, hΨ⟩, hu⟩ :=
    hf S (j ≪≫ (hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).mapIso Φ) (g ≫ u.inv)
  subst h
  refine ⟨Ψ ≫ Φ.inv, ⟨?_, ?_⟩, fun Ψ' ⟨h₀', hΨ'⟩ => ?_⟩
  · rw [Functor.map_comp, h₀]
    simp [← Functor.map_comp]
  · rw [← Functor.map_comp_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      reassoc_of% hΨ, Iso.inv_hom_id, Category.comp_id]
  · have e := hu (Ψ' ≫ Φ.hom) ⟨by simp [h₀'],
      by rw [← cancel_mono u.hom]; simpa using hΨ'⟩
    simp [← e]

variable [MonoidalCategory (hoCat (A.obj (1 : ℕ)))] [SymmetricCategory (hoCat (A.obj (1 : ℕ)))]
  (h : InducedComparisons A) (υ : U ≅ 𝟙_ (hoCat (A.obj (1 : ℕ))))

/-- An arrow which, read on the tensor product, is the evaluation of an exact pairing is
universal. -/
theorem isUniversalArrow_of_exactPairing (hA : IsSymmetricMonoidal A)
    (p : ExactPairing ((hoCat.map (A.map (SegalGamma.segalMorphism 2 1))).obj T)
      ((hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).obj T))
    (hp : p.evaluation' = h.tensorIso.hom.app T ≫ f ≫ υ.hom) : IsUniversalArrow A f := by
  have := HigherCat.Bridge.isEquivalence_segalPair hA
  exact fun S j g => existsUnique_lift_of_exactPairing h.tensorIso υ f p hp j g

/-- A universal arrow whose first object has a dual is, read on the tensor product, the
evaluation of an exact pairing. -/
theorem IsUniversalArrow.exists_exactPairing (hA : IsSymmetricMonoidal A)
    (hf : IsUniversalArrow A f)
    (hd : Nonempty (HasRightDual ((hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).obj T))) :
    ∃ p : ExactPairing ((hoCat.map (A.map (SegalGamma.segalMorphism 2 1))).obj T)
        ((hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).obj T),
      p.evaluation' = h.tensorIso.hom.app T ≫ f ≫ υ.hom := by
  have := HigherCat.Bridge.isEquivalence_segalPair hA
  exact exists_exactPairing_of_existsUnique_lift h.tensorIso υ f hd hf

end CobordismLow.DimensionOne
