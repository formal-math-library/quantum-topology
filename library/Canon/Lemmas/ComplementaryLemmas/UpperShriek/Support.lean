import Canon.AlgebraicGeometry.DModule.Crystal
import Canon.Lemmas.ComplementaryLemmas.UpperShriek.Functor

/-!
# Sections with support of exceptional inverse images

For a surjective ring map `p : B → C` the inclusion of the exceptional inverse image along
`A → B → C` into the one along `A → B` is injective, and its image consists of the elements killed
by the kernel of `p`.
-/

noncomputable section

universe u

open CategoryTheory

namespace ComplementaryLemmas.UpperShriek

variable {A B C : CommRingCat.{u}}

theorem coextendScalars_apply (p : B ⟶ C) {N : ModuleCat.{u} B}
    (φ : (ModuleCat.coextendScalars p.hom).obj N) (b : B) :
    φ (p.hom b : C) = b • φ (1 : C) := by
  let := p.hom.toAlgebra
  have := map_smul (coextendLinear p φ) b (1 : C)
  rwa [Algebra.smul_def, mul_one] at this

theorem counit_app_injective {p : B ⟶ C} (hp : Function.Surjective p.hom) (N : ModuleCat.{u} B) :
    Function.Injective ((ModuleCat.restrictCoextendScalarsAdj p.hom).counit.app N) := by
  intro φ ψ h
  refine ModuleCat.CoextendScalars.ext (LinearMap.ext fun c => ?_)
  obtain ⟨b, rfl⟩ := hp c
  exact (coextendScalars_apply p φ b).trans
    ((congrArg (b • ·) h).trans (coextendScalars_apply p ψ b).symm)

theorem mem_range_counit_app {p : B ⟶ C} (hp : Function.Surjective p.hom) (N : ModuleCat.{u} B)
    (x : N) : x ∈ Set.range ((ModuleCat.restrictCoextendScalarsAdj p.hom).counit.app N) ↔
      ∀ b ∈ RingHom.ker p.hom, b • x = 0 := by
  constructor
  · rintro ⟨φ, rfl⟩ b hb
    refine (coextendScalars_apply p φ b).symm.trans ?_
    rw [(RingHom.mem_ker).1 hb]
    exact map_zero (ModuleCat.CoextendScalars.equiv p.hom N φ)
  · intro h
    have key {b b' : B} (hb : p.hom b = p.hom b') : b • x = b' • x := by
      rw [← sub_eq_zero, ← sub_smul]
      exact h _ (by rw [RingHom.mem_ker, map_sub, hb, sub_self])
    choose σ hσ using hp
    have hadd (c c' : C) : σ (c + c') • x = σ c • x + σ c' • x := by
      rw [← add_smul]
      exact key (by rw [hσ, map_add, hσ, hσ])
    have hsmul (b : B) (c : C) : σ (p.hom b * c) • x = b • σ c • x := by
      rw [← mul_smul]
      exact key (by rw [hσ, map_mul, hσ])
    exact ⟨(ModuleCat.CoextendScalars.equiv p.hom N).symm
      { toFun := fun c => σ c • x
        map_add' := hadd
        map_smul' := hsmul }, (key (by rw [hσ, map_one])).trans (one_smul B x)⟩

section

variable (sh : CommRingCat.UpperShriek.{u}) [IsNoetherianRing A] [IsNoetherianRing B] {f : A ⟶ B}
  {p : B ⟶ C} {g : A ⟶ C} (w : f ≫ p = g) (hp : p.hom.Finite) (hq : f.hom.QuasiFinite)
  (ht : f.hom.FiniteType) (hq' : g.hom.QuasiFinite) (ht' : g.hom.FiniteType) (M : ModuleCat.{u} A)

theorem supportInclusion_app : ∃ e : (sh.functor g hq' ht').obj M ≅
      (ModuleCat.coextendScalars p.hom).obj ((sh.functor f hq ht).obj M),
    (supportInclusion sh f p g w hp hq ht hq' ht').app M =
      (ModuleCat.restrictScalars p.hom).map e.hom ≫
        (ModuleCat.restrictCoextendScalarsAdj p.hom).counit.app _ := by
  subst w
  exact ⟨(sh.compIso f p hq ht (.of_finite hp) (.of_finite hp)).app M ≪≫
    (sh.finiteIso p _ _ hp).app _, by
      simp only [supportInclusion, eqToHom_refl, Category.id_comp]
      rfl⟩

/-- The inclusion of the sections with support in `Spec C` is injective. -/
theorem supportInclusion_injective (hps : Function.Surjective p.hom) :
    Function.Injective ((supportInclusion sh f p g w hp hq ht hq' ht').app M) := by
  obtain ⟨e, he⟩ := supportInclusion_app sh w hp hq ht hq' ht' M
  rw [he]
  exact (counit_app_injective hps _).comp (ConcreteCategory.bijective_of_isIso e.hom).1

/-- The sections with support in `Spec C` are the elements killed by the kernel of `B → C`. -/
theorem mem_range_supportInclusion (hps : Function.Surjective p.hom)
    (x : (sh.functor f hq ht).obj M) :
    x ∈ Set.range ((supportInclusion sh f p g w hp hq ht hq' ht').app M) ↔
      ∀ b ∈ RingHom.ker p.hom, b • x = 0 := by
  obtain ⟨e, he⟩ := supportInclusion_app sh w hp hq ht hq' ht' M
  rw [← mem_range_counit_app hps, he]
  exact (congrArg (x ∈ ·) ((ConcreteCategory.bijective_of_isIso e.hom).2.range_comp
    ((ModuleCat.restrictCoextendScalarsAdj p.hom).counit.app _))).to_iff

end

end ComplementaryLemmas.UpperShriek
