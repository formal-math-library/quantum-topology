import Canon.Lemmas.ComplementaryLemmas.DeRham.TwoAffine
import Mathlib.Algebra.Module.Projective

/-!
# The Hodge filtration on the first de Rham cohomology

Let all one-forms on the affine opens of a separated scheme be closed, as on a smooth curve. Then
the classes of the global one-forms in the first de Rham cohomology are the kernel of the map to the
first cohomology of the structure sheaf.

## Main definitions

* `ComplementaryLemmas.DeRham.formClass`: the class of a global one-form.

## Main results

* `ComplementaryLemmas.DeRham.exact_formClass_toCechCohomologyOne`: the exact sequence above.
* `ComplementaryLemmas.DeRham.injective_formClass`,
  `ComplementaryLemmas.DeRham.surjective_toCechCohomologyOne`: the Hodge filtration degenerates if this can
  be seen on two affine opens that cover the scheme.
* `ComplementaryLemmas.DeRham.bijective_smul_globalOneForms`,
  `ComplementaryLemmas.DeRham.nonempty_linearEquiv_cechCohomologyOne`: the global one-forms and the first
  cohomology of the structure sheaf of a curve of genus one.
-/

universe u

open CategoryTheory AlgebraicGeometry AbelianScheme KaehlerDifferential

noncomputable section

namespace ComplementaryLemmas.DeRham

attribute [local instance] sectionsAlgebra

variable {R : Type u} [CommRing R] {X : Over (Spec (.of R))} [X.left.IsSeparated]

/-- A global one-form restricts to the common part of two affine opens in two equal ways. -/
theorem restrictKaehler_globalOneForms (w : globalOneForms X) (U V : X.left.affineOpens) :
    restrictKaehler X (inf_le_left : U.1 ⊓ V.1 ≤ U.1) (w.1 U) =
      restrictKaehler X inf_le_right (w.1 V) :=
  (w.2 U ⟨_, U.2.inf V.2⟩ inf_le_left).trans (w.2 V ⟨_, U.2.inf V.2⟩ inf_le_right).symm

variable (hclosed : ∀ (V : X.left.affineOpens) (w : Ω[Γ(X.left, V.1)⁄R]),
  exteriorDerivative R _ w = 0)

/-- The class of a global one-form, if one-forms are closed. -/
def formClass : globalOneForms X →ₗ[R] CohomologyOne X fun V : X.left.affineOpens => V.1 :=
  CohomologyOne.mk X _ ∘ₗ LinearMap.codRestrict _
    ((LinearMap.inl R _ _) ∘ₗ (globalOneForms X).subtype) fun w => by
      refine Prod.ext (funext fun V => hclosed V _) (Prod.ext (funext fun U => funext fun V => ?_)
        (map_zero (cechOne X _)))
      change restrictKaehler X _ (w.1 V) - restrictKaehler X _ (w.1 U) - D R _ 0 = 0
      rw [restrictKaehler_globalOneForms, sub_self, map_zero, sub_zero]

/-- **The Hodge filtration.** The classes of the global one-forms are the kernel of the map to the
first cohomology of the structure sheaf. -/
theorem exact_formClass_toCechCohomologyOne :
    Function.Exact (formClass hclosed)
      (toCechCohomologyOne X fun V : X.left.affineOpens => V.1) := fun x => by
  constructor
  · intro h
    obtain ⟨w, c, hc, rfl⟩ := exists_globalOneForms_of_toCechCohomologyOne_eq_zero h
    exact ⟨w, congrArg (CohomologyOne.mk X _) (Subtype.ext hc.symm)⟩
  · rintro ⟨w, rfl⟩
    exact (CechCohomologyOne.mk_eq_zero X _ _).2 ⟨0, map_zero _⟩

/-- If the Hodge filtration degenerates and the first cohomology of the structure sheaf is
projective, the first de Rham cohomology is the sum of the global one-forms and this module. -/
theorem nonempty_linearEquiv_prod (hinj : Function.Injective (formClass hclosed))
    (hsurj : Function.Surjective (toCechCohomologyOne X fun V : X.left.affineOpens => V.1))
    [Module.Projective R (CechCohomologyOne X fun V : X.left.affineOpens => V.1)] :
    Nonempty ((CohomologyOne X fun V : X.left.affineOpens => V.1) ≃ₗ[R]
      globalOneForms X × CechCohomologyOne X fun V : X.left.affineOpens => V.1) := by
  obtain ⟨l, hl⟩ := Module.projective_lifting_property _ LinearMap.id hsurj
  exact ⟨((exact_formClass_toCechCohomologyOne hclosed).splitSurjectiveEquiv hinj ⟨l, hl⟩).1⟩

variable {W₀ W₁ : X.left.affineOpens} (hcov : W₀.1 ⊔ W₁.1 = ⊤)

include hcov

/-- The class of a global one-form determines the form if the functions on `X` are constant. -/
theorem injective_formClass (hconst : ∀ {a₀ : Γ(X.left, W₀.1)} {a₁ : Γ(X.left, W₁.1)},
      restrictSections X (inf_le_left : W₀.1 ⊓ W₁.1 ≤ W₀.1) a₀ =
        restrictSections X inf_le_right a₁ →
      ∃ r : R, a₀ = algebraMap R _ r ∧ a₁ = algebraMap R _ r) :
    Function.Injective (formClass hclosed) := by
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  obtain ⟨g, hg⟩ := (CohomologyOne.mk_eq_zero X _ _).1 hw
  have hg' : cechZero X _ g = 0 := congrArg Prod.snd hg
  have h : restrictSections X (inf_le_right : W₀.1 ⊓ W₁.1 ≤ W₁.1) (g W₁) -
      restrictSections X inf_le_left (g W₀) = 0 := congrFun (congrFun hg' W₀) W₁
  obtain ⟨r, h₀, h₁⟩ := hconst (sub_eq_zero.1 h).symm
  have hr : cechZero X (fun V : X.left.affineOpens => V.1) (fun V => algebraMap R _ r) = 0 :=
    funext fun U => funext fun V => by
      change restrictSections X _ (algebraMap R _ r) - restrictSections X _ (algebraMap R _ r) = 0
      rw [AlgHom.commutes, AlgHom.commutes, sub_self]
  have hg₀ := (existsUnique_cechZero_eq (U := fun V : X.left.affineOpens => V.1) hcov
    (map_zero (cechOne X _)) h).unique ⟨hg', rfl, rfl⟩ ⟨hr, h₀.symm, h₁.symm⟩
  refine Subtype.ext (funext fun V => ?_)
  have hV : D R _ (g V) = w.1 V := congrFun (congrArg Prod.fst hg) V
  rw [← hV, hg₀]
  exact (D R _).map_algebraMap r

include hclosed in
/-- Every class in the first cohomology of the structure sheaf comes from the first de Rham
cohomology if the functions on `W₀ ⊓ W₁` have differentials that are differences of one-forms. -/
theorem surjective_toCechCohomologyOne
    (hD : ∀ b : Γ(X.left, W₀.1 ⊓ W₁.1), ∃ w₀ w₁,
      restrictKaehler X inf_le_right w₁ - restrictKaehler X inf_le_left w₀ = D R _ b) :
    Function.Surjective (toCechCohomologyOne X fun V : X.left.affineOpens => V.1) := fun c => by
  obtain ⟨⟨f, hf⟩, rfl⟩ := CechCohomologyOne.mk_surjective X _ c
  obtain ⟨w₀, w₁, h⟩ := hD (f W₀ W₁)
  obtain ⟨w, ⟨hw, -, -⟩, -⟩ := existsUnique_restrictKaehler_sub_eq
    (U := fun V : X.left.affineOpens => V.1) hcov (fun V => V.2) hf h
  exact ⟨CohomologyOne.mk X _ ⟨(w, f), LinearMap.mem_ker.2 (Prod.ext
    (funext fun V => hclosed V _) (Prod.ext (funext fun U => funext fun V => sub_eq_zero.2 (hw U V))
      hf))⟩, rfl⟩

/-- If the functions on `X` are constant, the global one-forms are the multiples of a global
frame. -/
theorem bijective_smul_globalOneForms {w : globalOneForms X}
    (hw : ∀ V, Function.Bijective fun a : Γ(X.left, V.1) => a • w.1 V)
    (hconst : ∀ {a₀ : Γ(X.left, W₀.1)} {a₁ : Γ(X.left, W₁.1)},
      restrictSections X (inf_le_left : W₀.1 ⊓ W₁.1 ≤ W₀.1) a₀ =
        restrictSections X inf_le_right a₁ →
      ∃ r : R, a₀ = algebraMap R _ r ∧ a₁ = algebraMap R _ r)
    (hinj : ∀ r : R, algebraMap R Γ(X.left, W₀.1) r = 0 → r = 0) :
    Function.Bijective fun r : R => r • w := by
  constructor
  · intro r s hrs
    refine sub_eq_zero.1 (hinj _ ((hw W₀).1 ?_))
    have h : r • w.1 W₀ = s • w.1 W₀ := congrArg (fun w => w.1 W₀) hrs
    change algebraMap R Γ(X.left, W₀.1) (r - s) • w.1 W₀ = (0 : Γ(X.left, W₀.1)) • w.1 W₀
    rw [algebraMap_smul, sub_smul, h, sub_self, zero_smul]
  · intro η
    obtain ⟨a₀, ha₀⟩ := (hw W₀).2 (η.1 W₀)
    obtain ⟨a₁, ha₁⟩ := (hw W₁).2 (η.1 W₁)
    let V : X.left.affineOpens := ⟨_, W₀.2.inf W₁.2⟩
    have h₀ : restrictSections X (inf_le_left : W₀.1 ⊓ W₁.1 ≤ W₀.1) a₀ • w.1 V = η.1 V := by
      rw [← η.2 W₀ V inf_le_left, ← ha₀, restrictKaehler_smul, w.2 W₀ V inf_le_left]
    have h₁ : restrictSections X (inf_le_right : W₀.1 ⊓ W₁.1 ≤ W₁.1) a₁ • w.1 V = η.1 V := by
      rw [← η.2 W₁ V inf_le_right, ← ha₁, restrictKaehler_smul, w.2 W₁ V inf_le_right]
    obtain ⟨r, rfl, rfl⟩ := hconst ((hw V).1 (h₀.trans h₁.symm))
    have hd (η : globalOneForms X) (U V : X.left.affineOpens) :
        restrictKaehler X (inf_le_right : U.1 ⊓ V.1 ≤ V.1) (η.1 V) -
          restrictKaehler X inf_le_left (η.1 U) = D R _ 0 := by
      rw [restrictKaehler_globalOneForms, sub_self, map_zero]
    exact ⟨r, Subtype.ext ((existsUnique_restrictKaehler_sub_eq
      (U := fun V : X.left.affineOpens => V.1) (f := 0) hcov (fun V => V.2) (map_zero _)
      (hd η W₀ W₁)).unique
        ⟨hd (r • w), (algebraMap_smul _ r _).symm.trans ha₀, (algebraMap_smul _ r _).symm.trans ha₁⟩
        ⟨hd η, rfl, rfl⟩)⟩

/-- The first cohomology of the structure sheaf, if it is generated by a function on `W₀ ⊓ W₁`. -/
theorem nonempty_linearEquiv_cechCohomologyOne {m : Γ(X.left, W₀.1 ⊓ W₁.1)}
    (hm : ∀ b, ∃ (g₀ : Γ(X.left, W₀.1)) (g₁ : Γ(X.left, W₁.1)) (r : R),
      b = r • m + restrictSections X inf_le_right g₁ - restrictSections X inf_le_left g₀)
    (hm' : ∀ {r : R} {g₀ : Γ(X.left, W₀.1)} {g₁ : Γ(X.left, W₁.1)},
      r • m = restrictSections X inf_le_right g₁ - restrictSections X inf_le_left g₀ → r = 0) :
    Nonempty (R ≃ₗ[R] CechCohomologyOne X fun V : X.left.affineOpens => V.1) := by
  obtain ⟨f, hf, g₀, g₁, h⟩ := exists_cechOne_eq_zero
    (U := fun V : X.left.affineOpens => V.1) hcov (fun V => V.2) m
  let c : CechCohomologyOne X fun V : X.left.affineOpens => V.1 :=
    CechCohomologyOne.mk X _ ⟨f, LinearMap.mem_ker.2 hf⟩
  refine ⟨.ofBijective (LinearMap.toSpanSingleton R _ c) ⟨?_, ?_⟩⟩
  · refine (injective_iff_map_eq_zero _).2 fun r hr => ?_
    obtain ⟨g, hg⟩ := (CechCohomologyOne.mk_eq_zero X _ (r • ⟨f, LinearMap.mem_ker.2 hf⟩)).1 hr
    have hg : restrictSections X (inf_le_right : W₀.1 ⊓ W₁.1 ≤ W₁.1) (g W₁) -
        restrictSections X inf_le_left (g W₀) = r • f W₀ W₁ := congrFun (congrFun hg W₀) W₁
    refine hm' (g₀ := g W₀ - r • g₀) (g₁ := g W₁ - r • g₁) ?_
    rw [h, smul_sub, smul_add] at hg
    rw [map_sub, map_sub, map_smul, map_smul, sub_sub_sub_comm, hg]
    abel
  · intro c'
    obtain ⟨⟨f', hf'⟩, rfl⟩ := CechCohomologyOne.mk_surjective X _ c'
    obtain ⟨g₀', g₁', r, h'⟩ := hm (f' W₀ W₁)
    obtain ⟨g, ⟨hg, -, -⟩, -⟩ := existsUnique_cechZero_eq
      (U := fun V : X.left.affineOpens => V.1) (f := r • f - f') hcov
      (by rw [map_sub, map_smul, hf, LinearMap.mem_ker.1 hf', smul_zero, sub_zero])
      (g₀ := r • g₀ - g₀') (g₁ := r • g₁ - g₁') (by
        change _ = r • f W₀ W₁ - f' W₀ W₁
        rw [h, h', map_sub, map_sub, map_smul, map_smul, smul_sub, smul_add]
        abel)
    exact ⟨r, sub_eq_zero.1 ((CechCohomologyOne.mk_eq_zero X _
      (r • ⟨f, LinearMap.mem_ker.2 hf⟩ - ⟨f', hf'⟩)).2 ⟨g, hg⟩)⟩

end ComplementaryLemmas.DeRham
