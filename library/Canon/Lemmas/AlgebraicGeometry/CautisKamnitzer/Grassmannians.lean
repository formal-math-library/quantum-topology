/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.ModelMaps
import Canon.Lemmas.AlgebraicGeometry.Grassmannian.Quotient
import Canon.Lemmas.AlgebraicGeometry.Grassmannian.Representable
import Canon.Lemmas.LanglandsStatement.LatticeAmbientSmooth

/-!
# The varieties of chains inside products of Grassmannians

The members of a chain are points of Grassmannians.  So a scheme with the chains as its points maps
to a product of Grassmannians, and this map is a closed immersion.

## Main results

* `CautisKamnitzer.PointsModel.exists_isClosedImmersion`: this closed immersion.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Limits

namespace CautisKamnitzer

variable {N n : ℕ} {Y : Scheme.{0}} {p : Y ⟶ Spec (.of ℂ)}

/-- The member `L i` of a chain over `A` is a point of the Grassmannian of submodules of `A^{2N}`
with quotient of rank `2N - i`. -/
theorem Chain.isLocallyPresented {A : Type} [CommRing A] (L : Chain A N n) (i : Fin (n + 1)) :
    Grassmannian.IsLocallyPresented (2 * N - i) (L.space i) := by
  have := L.finite_quotient i
  have := L.projective_quotient i
  exact Grassmannian.isLocallyPresented_of_quotient fun q => by
    have := L.rankAtStalk_quotient i q
    omega

namespace PointsModel

/-- A chain has no more than `2N` steps if it is a chain over some point. -/
theorem le_of_nonempty [Nonempty Y] (P : PointsModel N n p) : n ≤ 2 * N := by
  obtain ⟨y⟩ := ‹Nonempty Y›
  let K := Y.residueField y
  let t : Spec K ⟶ Spec (.of ℂ) := Y.fromSpecResidueField y ≫ p
  let : Algebra ℂ K := (Spec.preimage t).hom.toAlgebra
  have ht : Y.fromSpecResidueField y ≫ p = Spec.map (CommRingCat.ofHom (algebraMap ℂ K)) :=
    (Spec.map_preimage t).symm
  have h := (P.pointsEquiv K ⟨Y.fromSpecResidueField y, ht⟩).rankAtStalk_quotient (Fin.last n) ⊥
  rw [Fin.val_last] at h
  omega

/-- A scheme with chains as points is proper over `ℂ`. -/
theorem isProper (P : PointsModel N n p) : IsProper p := by
  cases isEmpty_or_nonempty Y with
  | inl _ => infer_instance
  | inr _ =>
    obtain ⟨m, fr, hfr⟩ := exists_surjective_frames P.le_of_nonempty
    obtain ⟨P₀⟩ := nonempty_pointsModel_chainScheme hfr
    obtain ⟨e, he, -⟩ := exists_iso_of_chainEquiv P P₀ (fun A _ _ => Equiv.refl _)
      (fun _ _ _ _ _ _ _ _ => rfl)
    have := isProper_of_isProjectiveOverComplex (isProjectiveOverComplex_chainScheme fr)
    rw [← he]
    infer_instance

/-- **The variety of chains is a closed subvariety of a product of Grassmannians**, with the members
of the chain of a point as its components. -/
theorem exists_isClosedImmersion (P : PointsModel N n p) :
    ∃ φ : ∀ i : Fin (n + 1),
        Over.mk p ⟶ Over.mk (Grassmannian.toBase ℂ (Fin 2 × Fin N) (2 * N - i)),
      IsClosedImmersion (Pi.lift φ).left ∧
        ∀ (A : Type) [CommRing A] [Algebra ℂ A] (g : complexAlgebraPoints p A) (i : Fin (n + 1)),
          Grassmannian.Classifies ℂ (g.1 ≫ (φ i).left) ((P.pointsEquiv A g).space i) := by
  let T (i : Fin (n + 1)) (A : Type) [CommRing A] [Algebra ℂ A] (g : complexAlgebraPoints p A) :
      complexAlgebraPoints (Grassmannian.toBase ℂ (Fin 2 × Fin N) (2 * N - i)) A :=
    (Grassmannian.pointsEquiv ℂ (Fin 2 × Fin N) (2 * N - i) A).symm
      ⟨(P.pointsEquiv A g).space i, (P.pointsEquiv A g).isLocallyPresented i⟩
  have hT (i : Fin (n + 1)) (A : Type) [CommRing A] [Algebra ℂ A] (g : complexAlgebraPoints p A) :
      Grassmannian.Classifies ℂ (T i A g).1 ((P.pointsEquiv A g).space i) := by
    have h := Grassmannian.classifies_pointsEquiv (T i A g)
    rwa [Equiv.apply_symm_apply] at h
  have key (i : Fin (n + 1)) := exists_hom_of_natural (p := p) (T i) fun A B _ _ _ _ f g g' h => by
    have hL := congrArg (fun L => Chain.space L i) (pointsEquiv_eq_map P f g g' h)
    let : Algebra A B := f.toRingHom.toAlgebra
    have : IsScalarTower ℂ A B := .of_algebraMap_eq fun c => (f.commutes c).symm
    refine (hT i B g').unique ((P.pointsEquiv B g').isLocallyPresented i) ?_
    have h₁ := (hT i A g).map B
    exact hL ▸ h₁
  choose π hπ hg using key
  let G (i : Fin (n + 1)) : Over (Spec (.of ℂ)) :=
    Over.mk (Grassmannian.toBase ℂ (Fin 2 × Fin N) (2 * N - i))
  let φ (i : Fin (n + 1)) : Over.mk p ⟶ G i := Over.homMk (π i) (hπ i)
  refine ⟨φ, (IsClosedImmersion.iff_isProper_and_mono _).2 ⟨?_, ⟨fun {Z} a b hab => ?_⟩⟩,
    fun A _ _ g i => ?_⟩
  · have := LanglandsStatement.isClosedUnderFiniteProducts_overObj (S := Spec (.of ℂ))
      @IsSeparated.{0}
    have : IsSeparated (∏ᶜ G).hom :=
      ObjectProperty.prop_product (P := MorphismProperty.overObj @IsSeparated) fun i =>
        (Grassmannian.isProper_toBase ℂ (Fin 2 × Fin N) (2 * N - i)).toIsSeparated
    have : IsProper ((Pi.lift φ).left ≫ (∏ᶜ G).hom) := by
      rw [Over.w]
      exact P.isProper
    exact IsProper.of_comp _ (∏ᶜ G).hom
  · have hi (i : Fin (n + 1)) : a ≫ π i = b ≫ π i := by
      have e : (Pi.lift φ).left ≫ (Pi.π G i).left = π i :=
        congrArg Over.Hom.left (Pi.lift_π φ i)
      rw [← e]
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ (Pi.π G i).left) hab).trans (Category.assoc _ _ _))
    have hp : a ≫ p = b ≫ p := by
      rw [← hπ 0, ← Category.assoc, hi, Category.assoc]
    refine eq_of_forall_spec_comp_eq fun R t => ?_
    let : Algebra ℂ R := (Spec.preimage (t ≫ a ≫ p)).hom.toAlgebra
    have ha : (t ≫ a) ≫ p = Spec.map (CommRingCat.ofHom (algebraMap ℂ R)) :=
      (Category.assoc _ _ _).trans (Spec.map_preimage _).symm
    have hb : (t ≫ b) ≫ p = Spec.map (CommRingCat.ofHom (algebraMap ℂ R)) := by
      rw [← ha, Category.assoc, Category.assoc, hp]
    have h : (⟨t ≫ a, ha⟩ : complexAlgebraPoints p R) = ⟨t ≫ b, hb⟩ := by
      refine (P.pointsEquiv R).injective (Chain.ext (funext fun i => ?_))
      refine Grassmannian.Classifies.submodule_unique (Chain.isLocallyPresented _ i)
        (Chain.isLocallyPresented _ i) (hT i R _) ?_
      have e : (T i R ⟨t ≫ a, ha⟩).1 = (T i R ⟨t ≫ b, hb⟩).1 := by
        rw [hg, hg, Category.assoc, Category.assoc, hi]
      rw [e]
      exact hT i R _
    exact congrArg Subtype.val h
  · show Grassmannian.Classifies ℂ (g.1 ≫ π i) _
    rw [← hg]
    exact hT i A g

end PointsModel

end CautisKamnitzer

end
