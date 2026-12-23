import Canon.Lemmas.ComplementaryLemmas.Hypersurface.Plane

/-!
# Diagonal conic bundles over a base with two charts

Two conics `Σ cⱼ yⱼ² = 0` over the charts of a base with an affine overlap, glued there by a
diagonal change of coordinates, form a diagonal conic bundle.
-/

universe u

open CategoryTheory Limits MvPolynomial HomogeneousLocalization AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

namespace ComplementaryLemmas

/-- The projective plane over `R`. -/
noncomputable abbrev planeOver (R : Type u) [CommRing R] : Scheme.{u} :=
  Proj (homogeneousSubmodule (Fin (2 + 1)) R)

/-- A diagonal conic bundle over a base with two charts `U 0`, `U 1`, given by conics over the
charts, equations `Σ cⱼ yⱼ² = 0` and a diagonal change of coordinates over the overlap `V`. -/
theorem isDiagonalConicBundle_of_two {B Y : Scheme.{u}} {π : Y ⟶ B} (U : Fin 2 → B.affineOpens)
    (hU : ∀ b : B, ∃ j, b ∈ (U j).1) {V : B.Opens} (hV : V = (U 0).1 ⊓ (U 1).1)
    (h0 : V ≤ (U 0).1) (h1 : V ≤ (U 1).1)
    {A : Fin 2 → CommRingCat.{u}} (σ : ∀ j, A j ≅ Γ(B, (U j).1))
    {A' : CommRingCat.{u}} (σ' : A' ≅ Γ(B, V)) (ψ₀ : A 0 ⟶ A') (ψ₁ : A 1 ⟶ A')
    (hψ₀ : ψ₀ ≫ σ'.hom = (σ 0).hom ≫ B.presheaf.map (homOfLE h0).op)
    (hψ₁ : ψ₁ ≫ σ'.hom = (σ 1).hom ≫ B.presheaf.map (homOfLE h1).op)
    (c : ∀ j, Fin 3 → A j) (hc : ∀ j, Ideal.span (Set.range (c j)) = ⊤) (u : Fin 3 → A'ˣ)
    (hu : ∀ l, ψ₀.hom (c 0 l) = (u l : A') ^ 2 * ψ₁.hom (c 1 l))
    (i : ∀ j, (π ⁻¹ᵁ (U j).1).toScheme ⟶ planeOver (A j))
    (hi : ∀ j, (i j).IsZeroLocus 2 (∑ l, C (c j l) * X l ^ 2))
    (hi' : ∀ j, i j ≫ planeToSpec _ = π ∣_ (U j).1 ≫ (U j).1.toSpecΓ ≫ Spec.map (σ j).hom)
    (g : (π ⁻¹ᵁ V).toScheme ⟶ planeOver A')
    (hg : g ≫ planeToSpec _ = π ∣_ V ≫ V.toSpecΓ ≫ Spec.map σ'.hom)
    (hg₀ : g ≫ planeChange ψ₀.hom 1 = Y.homOfLE (π.preimage_mono h0) ≫ i 0)
    (hg₁ : g ≫ planeChange ψ₁.hom u = Y.homOfLE (π.preimage_mono h1) ≫ i 1) :
    π.IsDiagonalConicBundle := by
  subst hV
  have H : ∀ a b : ULift.{u} (Fin 2), a < b →
      ∃ t : Fin 3 → Γ(B, (U a.down).1 ⊓ (U b.down).1)ˣ,
      (∀ l, restrictOpen inf_le_left ((σ a.down).hom.hom (c a.down l)) =
        (t l : Γ(B, _)) ^ 2 * restrictOpen inf_le_right ((σ b.down).hom.hom (c b.down l))) ∧
      ∃ g : (π ⁻¹ᵁ ((U a.down).1 ⊓ (U b.down).1)).toScheme ⟶
          planeOver Γ(B, (U a.down).1 ⊓ (U b.down).1),
        g ≫ planeToSpec _ = π ∣_ _ ≫ Scheme.Opens.toSpecΓ _ ∧
        g ≫ planeChange (restrictOpen inf_le_left) 1 = Y.homOfLE (π.preimage_mono inf_le_left) ≫
          i a.down ≫ planeChange (σ a.down).inv.hom 1 ∧
        g ≫ planeChange (restrictOpen inf_le_right) t = Y.homOfLE (π.preimage_mono inf_le_right) ≫
          i b.down ≫ planeChange (σ b.down).inv.hom 1 := by
    rintro ⟨a⟩ ⟨b⟩ hab
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 1 := by
      have : a < b := hab
      omega
    have e₀ : σ'.inv.hom.comp (restrictOpen inf_le_left) = ψ₀.hom.comp (σ 0).inv.hom := by
      refine congrArg CommRingCat.Hom.hom (?_ : B.presheaf.map (homOfLE _).op ≫ σ'.inv = _ ≫ ψ₀)
      rw [Iso.comp_inv_eq, Category.assoc, hψ₀, Iso.inv_hom_id_assoc]
    have e₁ : σ'.inv.hom.comp (restrictOpen inf_le_right) = ψ₁.hom.comp (σ 1).inv.hom := by
      refine congrArg CommRingCat.Hom.hom (?_ : B.presheaf.map (homOfLE _).op ≫ σ'.inv = _ ≫ ψ₁)
      rw [Iso.comp_inv_eq, Category.assoc, hψ₁, Iso.inv_hom_id_assoc]
    have hσ (x : A') : σ'.inv.hom (σ'.hom.hom x) = x :=
      congrArg (fun f : A' ⟶ A' => f.hom x) σ'.hom_inv_id
    refine ⟨fun l => Units.map σ'.hom.hom (u l), fun l => ?_, g ≫ planeChange σ'.inv.hom 1,
      ?_, ?_, ?_⟩
    · have h₀ := congrArg (fun f => f.hom (c 0 l)) hψ₀
      have h₁ := congrArg (fun f => f.hom (c 1 l)) hψ₁
      refine h₀.symm.trans (Eq.trans ?_ (congrArg _ h₁))
      exact (congrArg σ'.hom.hom (hu l)).trans (by rw [map_mul, map_pow]; rfl)
    · rw [Category.assoc, planeChange_planeToSpec, reassoc_of% hg]
      have e : Spec.map σ'.hom ≫ Spec.map (CommRingCat.ofHom σ'.inv.hom) = 𝟙 _ :=
        (Spec.map_comp _ _).symm.trans ((congrArg Spec.map σ'.inv_hom_id).trans (Spec.map_id _))
      rw [e, Category.comp_id]
    · rw [Category.assoc, planeChange_comp, ← reassoc_of% hg₀, planeChange_comp]
      refine congrArg (g ≫ ·) (planeChange_congr e₀ (funext fun l => ?_))
      rw [Pi.one_apply, Pi.one_apply, Pi.one_apply, map_one, map_one]
    · rw [Category.assoc, planeChange_comp, ← reassoc_of% hg₁, planeChange_comp]
      refine congrArg (g ≫ ·) (planeChange_congr e₁ (funext fun l => Units.ext ?_))
      rw [Pi.one_apply, Pi.one_apply, map_one, one_mul, mul_one]
      exact hσ (u l)
  choose t ht g' hg' hg₀' hg₁' using H
  refine ⟨⟨ULift (Fin 2), fun a => U a.down, fun b => (hU b).imp' ULift.up fun _ h => h,
    fun {a b} hab => t a b hab, fun {a b c} hab hbc => ?_,
    fun a l => (σ a.down).hom.hom (c a.down l), fun {a b} hab l => ht a b hab l, fun a => ?_⟩,
    fun a => i a.down ≫ planeChange (σ a.down).inv.hom 1, fun a => ⟨?_, ?_⟩,
    fun {a b} hab => ⟨g' a b hab, hg' a b hab, hg₀' a b hab, hg₁' a b hab⟩⟩
  · have h₁ : a.down < b.down := hab
    have h₂ : b.down < c.down := hbc
    omega
  · have := (Ideal.map_span (σ a.down).hom.hom (Set.range (c a.down))).symm
    rw [hc, Ideal.map_top, ← Set.range_comp] at this
    exact this
  · have hσ (x : A a.down) : (σ a.down).inv.hom ((σ a.down).hom.hom x) = x :=
      congrArg (fun f : A a.down ⟶ A a.down => f.hom x) (σ a.down).hom_inv_id
    refine IsZeroLocus.comp_planeChange (ConcreteCategory.bijective_of_isIso (σ a.down).inv)
      (isHomogeneous_diagonal _) ?_
    rw [map_diagonal]
    simp only [hσ]
    exact hi a.down
  · rw [Category.assoc, planeChange_planeToSpec, reassoc_of% hi']
    have e : Spec.map (σ a.down).hom ≫ Spec.map (CommRingCat.ofHom (σ a.down).inv.hom) = 𝟙 _ :=
      (Spec.map_comp _ _).symm.trans
        ((congrArg Spec.map (σ a.down).inv_hom_id).trans (Spec.map_id _))
    rw [e, Category.comp_id]

end ComplementaryLemmas
