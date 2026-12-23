import Canon.Lemmas.ComplementaryLemmas.HorizontalSection.Gluing

/-!
# Values of horizontal sections under pullback and gluing

The values of a pullback along a map that is equal to an identity or to a composite, and gluing over
a disjoint union as a statement about values.
-/

universe u

open TensorProduct

namespace ComplementaryLemmas.HorizontalSection

variable {k R A : Type u} [CommRing k] [CommRing R] [Algebra k R] [CommRing A] [Algebra R A]
  {nabla : Derivation k R R → A → A} {B B' B'' : Type u} [CommRing B] [Algebra k B]
  [CommRing B'] [Algebra k B'] [CommRing B''] [Algebra k B''] {I I₁ I₂ : Ideal (R ⊗[k] B)}
  {I' : Ideal (R ⊗[k] B')} {I₁'' I₂'' : Ideal (R ⊗[k] B'')}

/-- The pullback along a map equal to the identity has the same values. -/
theorem toFun_map_of_eq_id (s : HorizontalSection nabla B I₁) {φ : B →ₐ[k] B}
    (hφ : φ = AlgHom.id k B) (h : I₁ ≤ I₂.comap (baseChange (R := R) φ))
    {J : Ideal (R ⊗[k] B)} (hJ : I₂ ≤ J.radical) (hJ' : I₁ ≤ J.radical) :
    (s.map φ h).toFun J hJ = s.toFun J hJ' := by
  subst hφ
  exact s.restrict_toFun h hJ hJ'

/-- The pullback along a map equal to a composite has the values of the pullback of the pullback. -/
theorem toFun_map_of_eq_comp (s : HorizontalSection nabla B I) {φ : B →ₐ[k] B'} {ψ : B' →ₐ[k] B''}
    {χ : B →ₐ[k] B''} (hχ : χ = ψ.comp φ) (h : I ≤ I'.comap (baseChange (R := R) φ))
    (h' : I' ≤ I₁''.comap (baseChange (R := R) ψ)) (h'' : I ≤ I₂''.comap (baseChange (R := R) χ))
    {J : Ideal (R ⊗[k] B'')} (hJ : I₂'' ≤ J.radical) (hJ' : I₁'' ≤ J.radical) :
    (s.map χ h'').toFun J hJ = ((s.map φ h).map ψ h').toFun J hJ' := by
  subst hχ
  have h₃ : I ≤ I₁''.comap (baseChange (R := R) (ψ.comp φ)) := by
    have e : baseChange (R := R) (ψ.comp φ) = (baseChange ψ).comp (baseChange φ) :=
      Algebra.TensorProduct.ext (AlgHom.ext fun _ => by simp) (AlgHom.ext fun _ => by simp)
    rw [e]
    exact h.trans (Ideal.comap_mono h')
  exact (congrFun (congrFun (congrArg toFun (map_comp s φ ψ h h' h₃)) J) hJ').symm

/-- Sections over disjoint closed subsets glue uniquely. -/
theorem existsUnique_glue (h : I₁ ⊔ I₂ = ⊤) (hI : I = I₁ ⊓ I₂) (s₁ : HorizontalSection nabla B I₁)
    (s₂ : HorizontalSection nabla B I₂) : ∃! s : HorizontalSection nabla B I,
      (∀ J hJ hJ', s.toFun J hJ = s₁.toFun J hJ') ∧ ∀ J hJ hJ', s.toFun J hJ = s₂.toFun J hJ' := by
  subst hI
  obtain ⟨s, hs, hu⟩ := (bijective_restrict h).existsUnique (s₁, s₂)
  have h₁ (t : HorizontalSection nabla B (I₁ ⊓ I₂)) (J hJ hJ') :
      (t.map (I' := I₁) (AlgHom.id k B) (by simp)).toFun J hJ = t.toFun J hJ' :=
    t.restrict_toFun _ hJ hJ'
  have h₂ (t : HorizontalSection nabla B (I₁ ⊓ I₂)) (J hJ hJ') :
      (t.map (I' := I₂) (AlgHom.id k B) (by simp)).toFun J hJ = t.toFun J hJ' :=
    t.restrict_toFun _ hJ hJ'
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hs
  refine ⟨s, ⟨fun J hJ hJ' => (h₁ s J hJ' hJ).symm, fun J hJ hJ' => (h₂ s J hJ' hJ).symm⟩,
    fun t ht => hu t (Prod.ext (HorizontalSection.ext (funext₂ fun J hJ => ?_))
      (HorizontalSection.ext (funext₂ fun J hJ => ?_)))⟩
  · exact (h₁ t J hJ (inf_le_left.trans hJ)).trans (ht.1 J _ hJ)
  · exact (h₂ t J hJ (inf_le_right.trans hJ)).trans (ht.2 J _ hJ)

end ComplementaryLemmas.HorizontalSection
