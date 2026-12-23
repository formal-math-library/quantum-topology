import Canon.Lemmas.CategoryTheory.Abelian.FiniteExtTorsion
import Canon.Lemmas.EtaleDuality.Coefficients.RestrictScalars
import Canon.Lemmas.EtaleDuality.Engine.AffineGenerators

/-!
# Extensions of étale sheaves with torsion coefficients

Let `R` be a finite commutative ring in which `ℓ` is nilpotent. If the noetherian étale sheaves of
`ZMod ℓ`-modules on `X` have finitely many extensions by each other, then so have the noetherian
étale sheaves of `R`-modules.

## Main results

* `EtaleDuality.finite_ext_of_ringHom`, `EtaleDuality.finite_ext_of_zmod`
-/

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme Abelian

noncomputable section

namespace EtaleDuality

/-- Let `κ → R / (c)` be a homomorphism of finite commutative rings, with `c` nilpotent in `R`. If
the noetherian étale sheaves of `κ`-modules have finitely many extensions, then so have those of
`R`-modules. -/
theorem finite_ext_of_ringHom {X : Scheme.{u}} [IsLocallyNoetherian X] {κ R : Type u} [CommRing κ]
    [CommRing R] [Finite κ] [Finite R] {c m : ℕ} (hc : (c : R) ^ m = 0)
    (ψ : κ →+* R ⧸ Ideal.span {(c : R)})
    (H : ∀ (V W : Sheaf X.smallEtaleTopology (ModuleCat.{u} κ)) [IsNoetherianObject V]
      [IsNoetherianObject W] (n : ℕ), Finite (Ext V W n))
    (V W : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)) [IsNoetherianObject V]
    [IsNoetherianObject W] (n : ℕ) : Finite (Ext V W n) := by
  have (U : X.AffineEtale) : CompactSpace ((AffineEtale.Spec X).obj U).left :=
    inferInstanceAs (CompactSpace (Scheme.Spec.obj U.left))
  have key (U : X.AffineEtale) (M : Sheaf X.smallEtaleTopology (ModuleCat.{u} R))
      (hM : IsNoetherianObject M) (h : c • 𝟙 M = 0) (n : ℕ) :
      Finite (Ext (freeSheaf R ((AffineEtale.Spec X).obj U)) M n) := by
    obtain ⟨N, ⟨i⟩⟩ := EtaleSheaf.essImage_restrictScalars
      ((Nat.cast_smul_eq_nsmul R c (𝟙 M)).trans h)
    have : Finite (R ⧸ Ideal.span {(c : R)}) := .of_surjective _ Ideal.Quotient.mk_surjective
    have : IsNoetherianObject N := isNoetherianObject_of_restrictScalars
      ⟨isNoetherianObject.prop_of_iso i.symm (isNoetherianObject.prop_of_is M)⟩
    have : IsNoetherianObject ((EtaleSheaf.restrictScalars X ψ).obj N) :=
      isNoetherianObject_restrictScalars N
    have := H (freeSheaf κ ((AffineEtale.Spec X).obj U)) ((EtaleSheaf.restrictScalars X ψ).obj N) n
    obtain ⟨e⟩ := nonempty_ext_restrictScalars ψ U N n
    obtain ⟨e'⟩ := nonempty_ext_restrictScalars (Ideal.Quotient.mk (Ideal.span {(c : R)})) U N n
    have := Finite.of_equiv _ (e.symm.trans e')
    exact .of_surjective (fun y ↦ y.comp (Ext.mk₀ i.hom) (add_zero n)) fun x ↦
      ⟨x.comp (Ext.mk₀ i.inv) (add_zero n), by simp⟩
  have hW : c ^ m • 𝟙 W = 0 := Sheaf.hom_ext (NatTrans.ext (funext fun E ↦ ModuleCat.hom_ext
    (LinearMap.ext fun x ↦ by
      have h := Nat.cast_smul_eq_nsmul R (c ^ m) x
      rw [Nat.cast_pow, hc, zero_smul] at h
      exact h.symm)))
  have h : ObjectProperty.IsSeparating (C := Sheaf X.smallEtaleTopology (ModuleCat.{u} R))
      (.ofObj fun U : X.AffineEtale ↦ freeSheaf R ((AffineEtale.Spec X).obj U)) :=
    isSeparating_affineFreeSheaves
  have h' : ObjectProperty.IsSeparating fun G : Sheaf X.smallEtaleTopology (ModuleCat.{u} R) ↦
      IsNoetherianObject G ∧ ∀ n : ℕ, Finite (Ext G W n) := h.of_le <| by
    rintro _ ⟨U⟩
    exact ⟨inferInstance, finite_ext_of_pow_nsmul_eq_zero (key U) m hW⟩
  exact finite_ext_of_isSeparating h' V n

/-- Let `ℓ` be nilpotent in a finite commutative ring `R`. If the noetherian étale sheaves of
`ZMod ℓ`-modules have finitely many extensions, then so have those of `R`-modules. -/
theorem finite_ext_of_zmod {X : Scheme.{0}} [IsLocallyNoetherian X] {R : Type} [CommRing R]
    [Finite R] {ℓ m : ℕ} [NeZero ℓ] (hℓ : (ℓ : R) ^ m = 0)
    (H : ∀ (V W : Sheaf X.smallEtaleTopology (ModuleCat.{0} (ZMod ℓ))) [IsNoetherianObject V]
      [IsNoetherianObject W] (n : ℕ), Finite (Ext V W n))
    (V W : Sheaf X.smallEtaleTopology (ModuleCat.{0} R)) [IsNoetherianObject V]
    [IsNoetherianObject W] (n : ℕ) : Finite (Ext V W n) :=
  finite_ext_of_ringHom hℓ (ZMod.castHom (ringChar.dvd (by
    rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {(ℓ : R)}))]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _))) _) H V W n

end EtaleDuality
