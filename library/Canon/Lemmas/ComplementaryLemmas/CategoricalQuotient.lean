import Canon.AlgebraicGeometry.GIT.Quotient

/-!
# Categorical quotients by their universal property

A categorical quotient corepresents the quotient functor. In other words it is an invariant map
through which all invariant maps factor in exactly one way.

## Main results

* `ComplementaryLemmas.isCategoricalQuotient_iff_existsUnique`: the two descriptions agree.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

namespace ComplementaryLemmas

variable {S : Scheme.{u}} {G Z Y : Over S} {σ : G ⊗ Z ⟶ Z} {φ : Z ⟶ Y}

/-- To descend `φ` and then compose with `f` is to descend `φ ≫ f`. -/
theorem quotientFunctor_desc_comp_iff (h : σ ≫ φ = snd G Z ≫ φ) {W : Over S} {ψ : Z ⟶ W}
    (hψ : σ ≫ ψ = snd G Z ≫ ψ) (f : Y ⟶ W) :
    quotientFunctor.desc σ φ h ≫ yoneda.map f = quotientFunctor.desc σ ψ hψ ↔ φ ≫ f = ψ := by
  constructor
  · intro e
    apply yoneda.map_injective
    have := coequalizer.π _ _ ≫= e
    simp only [quotientFunctor.desc, coequalizer.π_desc_assoc, coequalizer.π_desc] at this
    rw [Functor.map_comp]
    exact this
  · rintro rfl
    apply coequalizer.hom_ext
    simp [quotientFunctor.desc]

/-- Every map out of the quotient functor comes from an invariant map. -/
theorem exists_eq_quotientFunctor_desc {W : Over S} (ψ' : quotientFunctor σ ⟶ yoneda.obj W) :
    ∃ (ψ : Z ⟶ W) (hψ : σ ≫ ψ = snd G Z ≫ ψ), ψ' = quotientFunctor.desc σ ψ hψ := by
  obtain ⟨ψ, hψ'⟩ : ∃ ψ : Z ⟶ W,
      yoneda.map ψ = coequalizer.π (yoneda.map σ) (yoneda.map (snd G Z)) ≫ ψ' :=
    ⟨_, yoneda.map_preimage _⟩
  have hψ : σ ≫ ψ = snd G Z ≫ ψ := yoneda.map_injective (by
    rw [Functor.map_comp, Functor.map_comp, hψ']; exact coequalizer.condition_assoc _ _ _)
  exact ⟨ψ, hψ, coequalizer.hom_ext (by rw [← hψ']; exact (coequalizer.π_desc _ _).symm)⟩

/-- `φ` is a categorical quotient if and only if it is invariant and every invariant map to a scheme
over `S` factors through it in exactly one way. -/
theorem isCategoricalQuotient_iff_existsUnique : IsCategoricalQuotient σ φ ↔
    σ ≫ φ = snd G Z ≫ φ ∧
      ∀ {W : Over S} (ψ : Z ⟶ W), σ ≫ ψ = snd G Z ≫ ψ → ∃! f : Y ⟶ W, φ ≫ f = ψ := by
  constructor
  · rintro ⟨h, hc⟩
    refine ⟨h, fun {W} ψ hψ => ?_⟩
    obtain ⟨f, hf, hu⟩ := hc W (quotientFunctor.desc σ ψ hψ)
    exact ⟨f, (quotientFunctor_desc_comp_iff h hψ f).1 hf,
      fun f' hf' => hu f' ((quotientFunctor_desc_comp_iff h hψ f').2 hf')⟩
  · rintro ⟨h, hu⟩
    refine ⟨h, fun W ψ' => ?_⟩
    obtain ⟨ψ, hψ, rfl⟩ := exists_eq_quotientFunctor_desc ψ'
    obtain ⟨f, hf, hfu⟩ := hu ψ hψ
    exact ⟨f, (quotientFunctor_desc_comp_iff h hψ f).2 hf,
      fun f' hf' => hfu f' ((quotientFunctor_desc_comp_iff h hψ f').1 hf')⟩

/-- Where the action is trivial, the identity is a categorical quotient. -/
theorem isCategoricalQuotient_id (h : σ = snd G Z) : IsCategoricalQuotient σ (𝟙 Z) :=
  isCategoricalQuotient_iff_existsUnique.2 ⟨by rw [h], fun f _ =>
    ⟨f, Category.id_comp f, fun g hg => (Category.id_comp g).symm.trans hg⟩⟩

end ComplementaryLemmas
