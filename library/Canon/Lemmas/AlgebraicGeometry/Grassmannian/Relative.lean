import Canon.Lemmas.AlgebraicGeometry.Grassmannian.ClosedSubscheme
import Mathlib.AlgebraicGeometry.Pullbacks

/-!
# Closed families of subspaces over a scheme

Let `Y` be a scheme over `k`.  A condition on pairs of a point of `Y` in `A` and a point of the
Grassmannian in `A` is closed when an ideal of `A` decides it after every change of ring.  The
pairs with a closed condition are the points of a scheme that is projective over `Y`.

## Main results

* `Grassmannian.exists_projective_of_closedCondition`
* `Grassmannian.exists_projective_isIncident`
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace Grassmannian

variable {k : Type u} [CommRing k] {ι : Type u} [Fintype ι] {d : ℕ}
  {Y : Scheme.{u}} (p : Y ⟶ Spec (.of k))

/-- An `A`-point of `Y` over `k`. -/
abbrev BasePoint (A : Type u) [CommRing A] [Algebra k A] : Type u :=
  {x : Spec (.of A) ⟶ Y // x ≫ p = Spec.map (CommRingCat.ofHom (algebraMap k A))}

variable {p} in
/-- The inverse image of a point of `Y` along a map of `k`-algebras. -/
noncomputable def BasePoint.map {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    (f : A →ₐ[k] B) (x : BasePoint p A) : BasePoint p B :=
  ⟨Spec.map (CommRingCat.ofHom f.toRingHom) ≫ x.1, by
    rw [Category.assoc, x.2, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun g => Spec.map (CommRingCat.ofHom g)) f.comp_algebraMap⟩

variable (d) in
/-- **A closed condition on pairs cuts out a scheme projective over `Y`.**  The scheme comes with
its closed immersion into a product `Y ×ₖ ℙⁿ` and its points are the pairs satisfying the
condition. -/
theorem exists_projective_of_closedCondition
    (C : ∀ (A : Type u) [CommRing A] [Algebra k A], BasePoint p A → Submodule A (ι → A) → Prop)
    (hC : ∀ (A : Type u) [CommRing A] [Algebra k A] (x : BasePoint p A)
      (N : Submodule A (ι → A)), IsLocallyPresented d N → ∃ I : Ideal A,
        ∀ (B : Type u) [CommRing B] [Algebra k B] [Algebra A B] [IsScalarTower k A B],
          C B (x.map (IsScalarTower.toAlgHom k A B)) (extendSubmodule B N) ↔
            I ≤ RingHom.ker (algebraMap A B)) :
    ∃ (Z : Scheme.{u}) (i : Z ⟶ pullback p (toBase k ι d)), IsClosedImmersion i ∧
      (∃ (n : ℕ) (g : Z ⟶ pullback p (projectiveSpaceToBase n k)),
        IsClosedImmersion g ∧ g ≫ pullback.fst _ _ = i ≫ pullback.fst _ _) ∧
      ∀ (A : Type u) [CommRing A] [Algebra k A] (x : BasePoint p A)
        (φ : {φ : Spec (.of A) ⟶ scheme k ι d //
          φ ≫ toBase k ι d = Spec.map (CommRingCat.ofHom (algebraMap k A))}),
        (∃ h, h ≫ i = pullback.lift x.1 φ.1 (x.2.trans φ.2.symm)) ↔
          C A x (pointsEquiv k ι d A φ).1 := by
  let P := pullback p (toBase k ι d)
  let q : P ⟶ Spec (.of k) := pullback.fst p (toBase k ι d) ≫ p
  let C' : ∀ A : CommRingCat.{u}, (Spec A ⟶ P) → Prop := fun A g =>
    letI : Algebra k A := (Spec.preimage (g ≫ q)).hom.toAlgebra
    ∀ h₁ h₂, C A ⟨g ≫ pullback.fst _ _, h₁⟩ (pointsEquiv k ι d A ⟨g ≫ pullback.snd _ _, h₂⟩).1
  have hq : ∀ (A : CommRingCat.{u}) (g : Spec A ⟶ P) [Algebra k A],
      CommRingCat.ofHom (algebraMap k A) = Spec.preimage (g ≫ q) →
      (g ≫ pullback.fst _ _) ≫ p = Spec.map (CommRingCat.ofHom (algebraMap k A)) ∧
      (g ≫ pullback.snd _ _) ≫ toBase k ι d = Spec.map (CommRingCat.ofHom (algebraMap k A)) := by
    intro A g _ hA
    rw [hA, Spec.map_preimage, Category.assoc, Category.assoc, ← pullback.condition]
    exact ⟨rfl, rfl⟩
  have hC' : ∀ (A : CommRingCat.{u}) (g : Spec A ⟶ P), ∃ I : Ideal A,
      ∀ (B : CommRingCat.{u}) (f : A ⟶ B), C' B (Spec.map f ≫ g) ↔ I ≤ RingHom.ker f.hom := by
    intro A g
    let : Algebra k A := (Spec.preimage (g ≫ q)).hom.toAlgebra
    obtain ⟨h₁, h₂⟩ := hq A g rfl
    obtain ⟨I, hI⟩ := hC A ⟨_, h₁⟩ _ (pointsEquiv k ι d A ⟨_, h₂⟩).2
    refine ⟨I, fun B f => ?_⟩
    let aB : Algebra k B := (Spec.preimage ((Spec.map f ≫ g) ≫ q)).hom.toAlgebra
    let aAB : Algebra A B := f.hom.toAlgebra
    have hcomm : algebraMap k B = (algebraMap A B).comp (algebraMap k A) := by
      refine congrArg CommRingCat.Hom.hom (a₁ := Spec.preimage ((Spec.map f ≫ g) ≫ q))
        (a₂ := Spec.preimage (g ≫ q) ≫ f) (Spec.map_injective ?_)
      rw [Spec.map_preimage, Spec.map_comp, Spec.map_preimage, Category.assoc]
    have : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq' hcomm
    obtain ⟨h₁', h₂'⟩ := hq B (Spec.map f ≫ g) rfl
    have hmap := pointsEquiv_map (IsScalarTower.toAlgHom k A B) ⟨_, h₂⟩
      (show (Spec.map f ≫ g ≫ pullback.snd _ _) ≫ toBase k ι d = _ by
        rw [← Category.assoc (Spec.map f)]; exact h₂')
    have hx : (⟨_, h₁'⟩ : BasePoint p B) =
        BasePoint.map (IsScalarTower.toAlgHom k A B) ⟨_, h₁⟩ :=
      Subtype.ext (Category.assoc _ _ _)
    have hN : (pointsEquiv k ι d B ⟨_, h₂'⟩).1 =
        extendSubmodule B (pointsEquiv k ι d A ⟨_, h₂⟩).1 := by
      refine Eq.trans ?_ hmap
      congr 2
    refine Iff.trans ⟨fun h => ?_, fun h _ _ => ?_⟩ (hI B)
    · rw [← hx, ← hN]
      exact h h₁' h₂'
    · rw [← hx, ← hN] at h
      exact h
  obtain ⟨Z, i, hi, hZ⟩ := exists_isClosedImmersion_forall_factors_iff C' hC'
  refine ⟨Z, i, hi, ?_, fun A inst alg x φ => (hZ (.of A) _).trans ?_⟩
  · obtain ⟨n, e, he, hcomp⟩ := exists_isClosedImmersion_projectiveSpace k ι d
    let e' : P ⟶ pullback p (projectiveSpaceToBase n k) :=
      pullback.map p (toBase k ι d) p (projectiveSpaceToBase n k) (𝟙 _) e (𝟙 _) (by simp)
        (by rw [Category.comp_id, hcomp])
    have hfst : e' ≫ pullback.fst _ _ = pullback.fst _ _ :=
      (pullback.lift_fst _ _ _).trans (Category.comp_id _)
    have : IsClosedImmersion e' := by
      refine MorphismProperty.of_isPullback (P := @IsClosedImmersion)
        (f' := pullback.snd p (toBase k ι d))
        (f := pullback.snd p (projectiveSpaceToBase n k)) ?_ he
      refine IsPullback.of_bot ?_ (pullback.lift_snd _ _ _).symm
        (IsPullback.of_hasPullback p (projectiveSpaceToBase n k)).flip
      rw [hfst, hcomp]
      exact (IsPullback.of_hasPullback p (toBase k ι d)).flip
    exact ⟨n, i ≫ e', inferInstance, by rw [Category.assoc, hfst]⟩
  · have halg : (Spec.preimage (pullback.lift x.1 φ.1 (x.2.trans φ.2.symm) ≫ q)).hom.toAlgebra =
        alg := by
      refine Algebra.algebra_ext _ _ fun r => ?_
      show (Spec.preimage (pullback.lift x.1 φ.1 (x.2.trans φ.2.symm) ≫ q)).hom r =
        (CommRingCat.ofHom (algebraMap k A)).hom r
      rw [show Spec.preimage (pullback.lift x.1 φ.1 (x.2.trans φ.2.symm) ≫ q) =
        CommRingCat.ofHom (algebraMap k A) from Spec.map_injective ((Spec.map_preimage _).trans
          (by rw [pullback.lift_fst_assoc, x.2]))]
    show (letI : Algebra k A :=
        (Spec.preimage (pullback.lift x.1 φ.1 (x.2.trans φ.2.symm) ≫ q)).hom.toAlgebra
      ∀ h₁ h₂, C A ⟨_, h₁⟩ (pointsEquiv k ι d A ⟨_, h₂⟩).1) ↔ _
    rw [halg]
    simp only [pullback.lift_fst, pullback.lift_snd]
    exact ⟨fun h => h x.2 φ.2, fun h _ _ => h⟩

variable (d) in
/-- **Incidence with data varying over `Y` cuts out a scheme projective over `Y`.**  The data are
vectors and matrices over each affine point of `Y`, compatible with changes of ring as far as
incidence is concerned. -/
theorem exists_projective_isIncident
    (S : ∀ (A : Type u) [CommRing A] [Algebra k A], BasePoint p A → Set (ι → A))
    (Φ : ∀ (A : Type u) [CommRing A] [Algebra k A], BasePoint p A → Set (Matrix ι ι A))
    (hcompat : ∀ (A : Type u) [CommRing A] [Algebra k A] (x : BasePoint p A) (B : Type u)
      [CommRing B] [Algebra k B] [Algebra A B] [IsScalarTower k A B] (N : Submodule B (ι → B)),
      IsIncident (S B (x.map (IsScalarTower.toAlgHom k A B)))
          (Φ B (x.map (IsScalarTower.toAlgHom k A B))) B N ↔
        IsIncident (S A x) (Φ A x) B N) :
    ∃ (Z : Scheme.{u}) (i : Z ⟶ pullback p (toBase k ι d)), IsClosedImmersion i ∧
      (∃ (n : ℕ) (g : Z ⟶ pullback p (projectiveSpaceToBase n k)),
        IsClosedImmersion g ∧ g ≫ pullback.fst _ _ = i ≫ pullback.fst _ _) ∧
      ∀ (A : Type u) [CommRing A] [Algebra k A] (x : BasePoint p A)
        (φ : {φ : Spec (.of A) ⟶ scheme k ι d //
          φ ≫ toBase k ι d = Spec.map (CommRingCat.ofHom (algebraMap k A))}),
        (∃ h, h ≫ i = pullback.lift x.1 φ.1 (x.2.trans φ.2.symm)) ↔
          IsIncident (S A x) (Φ A x) A (pointsEquiv k ι d A φ).1 :=
  exists_projective_of_closedCondition d p (fun A _ _ x N => IsIncident (S A x) (Φ A x) A N)
    fun A _ _ x N hN => by
      have := hN.quotient_properties.2.1
      obtain ⟨I, hI⟩ := exists_ideal_isIncident (S A x) (Φ A x) N
      exact ⟨I, fun B _ _ _ _ => (hcompat A x B _).trans (hI B)⟩

end Grassmannian
