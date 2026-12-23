/-
Morphisms between schemes with chains as points.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.PointsMorphism
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.StackCover
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Transfer
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-!
# Morphisms between schemes with chains as points

Natural maps of chains give morphisms of such schemes; in particular any two with the same
chains are isomorphic, and each shares the properties of the constructed scheme of chains.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Scheme

attribute [local instance] MvPolynomial.gradedAlgebra

namespace CautisKamnitzer

variable {N n N' n' : ℕ} {Y Y' : Scheme.{0}} {p : Y ⟶ Spec (.of ℂ)} {p' : Y' ⟶ Spec (.of ℂ)}
variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]

theorem pointsEquiv_eq_map (P : PointsModel N n p) (f : A →ₐ[ℂ] B) (g : complexAlgebraPoints p A)
    (g' : complexAlgebraPoints p B) (h : g'.1 = Spec.map (CommRingCat.ofHom f.toRingHom) ≫ g.1) :
    P.pointsEquiv B g' = (P.pointsEquiv A g).map f.toRingHom :=
  Chain.isBaseChange_iff.1 (P.natural A B f g g' h)

/-- The point of a chain, pulled back. -/
theorem pointsEquiv_symm_map (P : PointsModel N n p) (f : A →ₐ[ℂ] B) (L : Chain A N n) :
    ((P.pointsEquiv B).symm (L.map f.toRingHom)).1 =
      Spec.map (CommRingCat.ofHom f.toRingHom) ≫ ((P.pointsEquiv A).symm L).1 := by
  let g := (P.pointsEquiv A).symm L
  have hmem : (Spec.map (CommRingCat.ofHom f.toRingHom) ≫ g.1) ≫ p =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ B)) := by
    rw [Category.assoc, g.2, ← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext f.commutes)
  have h := pointsEquiv_eq_map P f g ⟨_, hmem⟩ rfl
  rw [show P.pointsEquiv A g = L from Equiv.apply_symm_apply _ _] at h
  rw [← h, Equiv.symm_apply_apply]

/-- A natural map of chains comes from a morphism. -/
theorem exists_hom_of_chainMap (P : PointsModel N n p) (P' : PointsModel N' n' p')
    (T : ∀ (A : Type) [CommRing A] [Algebra ℂ A], Chain A N n → Chain A N' n')
    (hT : ∀ (A B : Type) [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B] (f : A →ₐ[ℂ] B)
      (L : Chain A N n), T B (L.map f.toRingHom) = (T A L).map f.toRingHom) :
    ∃ π : Y ⟶ Y', π ≫ p' = p ∧ ∀ (A : Type) [CommRing A] [Algebra ℂ A] (g : complexAlgebraPoints p A)
      (g' : complexAlgebraPoints p' A), g'.1 = g.1 ≫ π →
        P'.pointsEquiv A g' = T A (P.pointsEquiv A g) := by
  obtain ⟨π, hπ, hg⟩ := exists_hom_of_natural
    (fun A _ _ g => (P'.pointsEquiv A).symm (T A (P.pointsEquiv A g)))
    fun A B _ _ _ _ f g g' h => by
      rw [pointsEquiv_eq_map P f g g' h, hT, pointsEquiv_symm_map]
  refine ⟨π, hπ, fun A _ _ g g' h => ?_⟩
  obtain rfl : g' = (P'.pointsEquiv A).symm (T A (P.pointsEquiv A g)) :=
    Subtype.ext (h.trans (hg A g).symm)
  exact Equiv.apply_symm_apply _ _

/-- The composite of a point with a morphism over `ℂ`, as a point. -/
theorem exists_point_comp (π : Y ⟶ Y') (hπ : π ≫ p' = p) (g : complexAlgebraPoints p A) :
    ∃ g' : complexAlgebraPoints p' A, g'.1 = g.1 ≫ π :=
  ⟨⟨g.1 ≫ π, by rw [Category.assoc, hπ, g.2]⟩, rfl⟩

/-- A natural bijection of chains comes from an isomorphism. -/
theorem exists_iso_of_chainEquiv (P : PointsModel N n p) (P' : PointsModel N' n' p')
    (T : ∀ (A : Type) [CommRing A] [Algebra ℂ A], Chain A N n ≃ Chain A N' n')
    (hT : ∀ (A B : Type) [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B] (f : A →ₐ[ℂ] B)
      (L : Chain A N n), T B (L.map f.toRingHom) = (T A L).map f.toRingHom) :
    ∃ e : Y ≅ Y', e.hom ≫ p' = p ∧ ∀ (A : Type) [CommRing A] [Algebra ℂ A] (g : complexAlgebraPoints p A)
      (g' : complexAlgebraPoints p' A), g'.1 = g.1 ≫ e.hom →
        P'.pointsEquiv A g' = T A (P.pointsEquiv A g) := by
  obtain ⟨π, hπ, hg⟩ := exists_hom_of_chainMap P P' (fun A _ _ => T A) hT
  obtain ⟨ρ, hρ, hg'⟩ := exists_hom_of_chainMap P' P (fun A _ _ => (T A).symm)
    fun A B _ _ _ _ f L => (Equiv.symm_apply_eq _).2
      (((congrArg (Chain.map f.toRingHom) ((T A).apply_symm_apply L)).symm).trans
        (hT A B f _).symm)
  refine ⟨⟨π, ρ, eq_of_forall_complexAlgebraPoints (p := p) fun A _ _ g => ?_,
    eq_of_forall_complexAlgebraPoints (p := p') fun A _ _ g => ?_⟩, hπ, hg⟩
  · obtain ⟨g₁, h₁⟩ := exists_point_comp π hπ g
    obtain ⟨g₂, h₂⟩ := exists_point_comp ρ hρ g₁
    have : g₂ = g := (P.pointsEquiv A).injective (by
      rw [hg' A g₁ g₂ h₂, hg A g g₁ h₁, Equiv.symm_apply_apply])
    rw [Category.comp_id, ← Category.assoc, ← h₁, ← h₂, this]
  · obtain ⟨g₁, h₁⟩ := exists_point_comp ρ hρ g
    obtain ⟨g₂, h₂⟩ := exists_point_comp π hπ g₁
    have : g₂ = g := (P'.pointsEquiv A).injective (by
      rw [hg A g₁ g₂ h₂, hg' A g g₁ h₁, Equiv.apply_symm_apply])
    rw [Category.comp_id, ← Category.assoc, ← h₁, ← h₂, this]

/-- For `n ≤ N` every scheme with the chains as points is a smooth projective variety. -/
theorem geometry_of_pointsModel (hn : n ≤ N) (P : PointsModel N n p) :
    SmoothOfRelativeDimension n p ∧ IsIntegral Y ∧ ConnectedSpace Y ∧
      IsProjectiveOverComplex p := by
  obtain ⟨m, fr, hfr⟩ := exists_surjective_frames (n := n) (N := N) (by omega)
  obtain ⟨P₀⟩ := nonempty_pointsModel_chainScheme hfr
  obtain ⟨e, he, -⟩ := exists_iso_of_chainEquiv P P₀ (fun A _ _ => Equiv.refl _)
    (fun _ _ _ _ _ _ _ _ => rfl)
  have hsm : SmoothOfRelativeDimension n p := by
    have := smoothOfRelativeDimension_chainScheme hfr hn
    rw [← he]
    have : SmoothOfRelativeDimension (0 + n) (e.hom ≫ chainSchemeStr fr) := inferInstance
    rwa [zero_add] at this
  have := isIntegral_chainScheme hfr hn
  have : Nonempty Y := ⟨e.inv (Classical.arbitrary (chainScheme fr))⟩
  have hint : IsIntegral Y := isIntegral_of_isOpenImmersion e.hom
  refine ⟨hsm, hint, inferInstance, ?_⟩
  obtain ⟨M, i, hi, hip⟩ := isProjectiveOverComplex_chainScheme fr
  exact ⟨M, e.hom ≫ i, inferInstance, by rw [Category.assoc, hip, he]⟩

theorem isProper_complexProjectiveSpace (m : ℕ) : IsProper (complexProjectiveSpace m).hom := by
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (m + 1)) ℂ
  have : IsScalarTower ℂ (𝒜 0) (MvPolynomial (Fin (m + 1)) ℂ) :=
    IsScalarTower.of_algebraMap_eq (R := ℂ) (S := 𝒜 0) (A := MvPolynomial (Fin (m + 1)) ℂ)
      fun _ => rfl
  have : Algebra.FiniteType (𝒜 0) (MvPolynomial (Fin (m + 1)) ℂ) :=
    Algebra.FiniteType.of_restrictScalars_finiteType ℂ (𝒜 0) _
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (algebraMap ℂ (𝒜 0)))) :=
    IsClosedImmersion.spec_of_surjective _ fun x =>
      ⟨MvPolynomial.coeff 0 x.1, Subtype.ext (MvPolynomial.totalDegree_eq_zero_iff_eq_C.1
        ((MvPolynomial.totalDegree_zero_iff_isHomogeneous _).2 x.2)).symm⟩
  exact inferInstanceAs (IsProper (Proj.toSpecZero 𝒜 ≫
    Spec.map (CommRingCat.ofHom (algebraMap ℂ (𝒜 0)))))

theorem isProper_of_isProjectiveOverComplex (h : IsProjectiveOverComplex p) : IsProper p := by
  obtain ⟨M, i, hi, rfl⟩ := h
  have := isProper_complexProjectiveSpace M
  infer_instance

namespace Chain

/-- The chains in `A^{2N}` of length at most `k ≤ N` are those in `A^{2k}`. -/
def extendEquiv (A : Type) [CommRing A] {k : ℕ} (h : k ≤ N) (hn : n ≤ k) :
    Chain A k n ≃ Chain A N n :=
  Equiv.ofBijective (extend h) ⟨extend_injective h, exists_extend_eq_of_le h hn⟩

theorem extendEquiv_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {k : ℕ} (h : k ≤ N)
    (hn : n ≤ k) (L : Chain A N n) :
    (extendEquiv B h hn).symm (L.map f) = ((extendEquiv A h hn).symm L).map f := by
  refine (Equiv.symm_apply_eq _).2 ?_
  conv_lhs => rw [← (extendEquiv A h hn).apply_symm_apply L]
  exact map_extend f h _

end Chain

/-- The schemes for different `N ≥ n` agree. -/
theorem exists_iso_agreeBelow (hn : n ≤ N) (hn' : n ≤ N') {p' : Y' ⟶ Spec (.of ℂ)}
    (P : PointsModel N n p) (P' : PointsModel N' n p') :
    ∃ e : Y ≅ Y', e.hom ≫ p' = p ∧ ∀ (A : Type) [CommRing A] [Algebra ℂ A]
      (g : complexAlgebraPoints p A) (g' : complexAlgebraPoints p' A), g'.1 = g.1 ≫ e.hom →
        (P.pointsEquiv A g).AgreeBelow n (P'.pointsEquiv A g') := by
  obtain ⟨e, he, hg⟩ := exists_iso_of_chainEquiv P P'
    (fun A _ _ => (Chain.extendEquiv A hn le_rfl).symm.trans (Chain.extendEquiv A hn' le_rfl))
    fun A B _ _ _ _ f L => by
      rw [Equiv.trans_apply, Equiv.trans_apply, Chain.extendEquiv_map]
      exact (Chain.map_extend f.toRingHom hn' _).symm
  refine ⟨e, he, fun A _ _ g g' h => ?_⟩
  have h1 := hg A g g' h
  obtain ⟨L, hL⟩ := (Chain.extendEquiv A hn le_rfl).surjective (P.pointsEquiv A g)
  rw [← hL, Equiv.trans_apply, Equiv.symm_apply_apply] at h1
  rw [h1, ← hL]
  exact L.agreeBelow_extend hn hn'

/-- The projection forgetting the last member. -/
theorem exists_truncate_hom {k : ℕ} {p' : Y' ⟶ Spec (.of ℂ)} (P : PointsModel N k p)
    (P' : PointsModel N (k + 1) p') :
    ∃ π : Y' ⟶ Y, π ≫ p = p' ∧ ∀ (A : Type) [CommRing A] [Algebra ℂ A]
      (g : complexAlgebraPoints p A) (g' : complexAlgebraPoints p' A), g.1 = g'.1 ≫ π →
        P.pointsEquiv A g = (P'.pointsEquiv A g').truncate := by
  obtain ⟨π, hπ, hg⟩ := exists_hom_of_chainMap P' P (fun A _ _ => Chain.truncate)
    fun A B _ _ _ _ f L => Chain.truncate_map f.toRingHom L
  exact ⟨π, hπ, fun A _ _ g g' h => hg A g' g h⟩

theorem nonempty_chain_zero (A : Type) [CommRing A] [Algebra ℂ A] (N : ℕ) :
    Nonempty (Chain A N 0) := by
  obtain ⟨L, -, -⟩ := Chain.exists_universal_stackFrame (fun _ => 0) (Nat.zero_le N)
  exact ⟨L.map (MvPolynomial.aeval (fun i : Fin 0 => i.elim0) :
    MvPolynomial (Fin 0) ℂ →ₐ[ℂ] A).toRingHom⟩

/-- `Y_0` is a point. -/
theorem isIso_of_pointsModel_zero (P : PointsModel N 0 p) : IsIso p := by
  have hone (A : Type) [CommRing A] [Algebra ℂ A]
      (g : complexAlgebraPoints (𝟙 (Spec (.of ℂ))) A) :
      g.1 = Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) :=
    (Category.comp_id _).symm.trans g.2
  have : Subsingleton (complexAlgebraPoints p ℂ) :=
    have := Chain.subsingleton_zero (A := ℂ) (N := N)
    (P.pointsEquiv ℂ).injective.subsingleton
  obtain ⟨π, hπ, -⟩ := exists_hom_of_natural (p := 𝟙 (Spec (.of ℂ))) (p' := p)
    (fun A _ _ _ => (P.pointsEquiv A).symm (Classical.choice (nonempty_chain_zero A N)))
    fun A B _ _ _ _ f g g' _ => by
      rw [← pointsEquiv_symm_map P f]
      exact congrArg (fun L => ((P.pointsEquiv B).symm L).1)
        (Chain.subsingleton_zero.elim _ _)
  refine ⟨π, eq_of_forall_complexAlgebraPoints (p := p) fun A _ _ g => ?_, hπ⟩
  have := Chain.subsingleton_zero (A := A) (N := N)
  have : Subsingleton (complexAlgebraPoints p A) := (P.pointsEquiv A).injective.subsingleton
  have h1 : (g.1 ≫ p) ≫ π ≫ p = Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) := by
    rw [hπ, Category.comp_id, g.2]
  rw [Category.comp_id, ← Category.assoc]
  exact congrArg Subtype.val (Subsingleton.elim
    (⟨(g.1 ≫ p) ≫ π, (Category.assoc _ _ _).trans h1⟩ : complexAlgebraPoints p A) g)

end CautisKamnitzer
