import Canon.AlgebraicGeometry.Perverse.Constructible
import Canon.Lemmas.ComplementaryLemmas.ConstructibleSheaf.LocallyConstantKernel
import Canon.Lemmas.MicrolocalSheaf.Strata.ConstantSheaves
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Sheaves on a point as iterated extensions

A sheaf on a point with a stalk of finite dimension is an iterated extension of copies of the
constant sheaf of rank one.

## Main results

* `ComplementaryLemmas.isIteratedExtension_of_finite_stalk`.
-/

universe u

open CategoryTheory Limits TopologicalSpace TopCat.Sheaf TopCat.Sheaf.Microlocal MicrolocalSheaf

noncomputable section

namespace ComplementaryLemmas

variable {k : Type u} [Field k] {X : TopCat.{u}} [Subsingleton X]

/-- A nonzero sheaf on a point has an epimorphism to the constant sheaf of rank one. -/
theorem exists_epi_constantSheafObj (G : X.Sheaf (ModuleCat.{u} k)) (hG : ¬ IsZero G) :
    ∃ g : G ⟶ constantSheafObj k X (ModuleCat.of k k), Epi g := by
  obtain ⟨M, ⟨e⟩⟩ := (isConstant_of_subsingleton G).mem_essImage
  have hM : Nontrivial M := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hG (((constantSheaf _ _).map_isZero (ModuleCat.isZero_of_subsingleton M)).of_iso e.symm)
  obtain ⟨v, hv⟩ := exists_ne (0 : M)
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one k hv
  have h₁ : Epi (ModuleCat.ofHom φ) := (ModuleCat.epi_iff_surjective _).2 fun a ↦
    ⟨a • v, (φ.map_smul a v).trans (by rw [hφ, smul_eq_mul, mul_one])⟩
  have := Functor.preservesEpimorphisms_of_adjunction
    (constantSheafAdj (Opens.grothendieckTopology X) (ModuleCat.{u} k) isTerminalTop)
  let e' : G ≅ constantSheafObj k X M := e.symm
  have h₂ : Epi (show constantSheafObj k X M ⟶ constantSheafObj k X (ModuleCat.of k k) from
    (constantSheaf (Opens.grothendieckTopology X) _).map (ModuleCat.ofHom φ)) :=
      (constantSheaf (Opens.grothendieckTopology X) _).map_epi (ModuleCat.ofHom φ)
  exact ⟨e'.hom ≫ _, epi_comp' inferInstance h₂⟩

/-- A sheaf on a point with a stalk of finite dimension is an iterated extension of copies of the
constant sheaf of rank one. -/
theorem isIteratedExtension_of_finite_stalk {P : ObjectProperty (X.Sheaf (ModuleCat.{u} k))}
    (hP : P (constantSheafObj k X (ModuleCat.of k k))) (x : X) (G : X.Sheaf (ModuleCat.{u} k))
    (h : Module.Finite k (G.presheaf.stalk x)) : P.IsIteratedExtension G := by
  induction hn : Module.finrank k (G.presheaf.stalk x) using Nat.strong_induction_on generalizing G
    with
  | _ n ih =>
    by_cases hG : IsZero G
    · exact .zero hG
    obtain ⟨g, hg⟩ := exists_epi_constantSheafObj G hG
    let S := ShortComplex.mk (kernel.ι g) g (kernel.condition g)
    have hS : S.ShortExact := ⟨ShortComplex.exact_kernel g⟩
    have hT : (S.map (moduleStalk k x)).ShortExact := hS.map_of_exact _
    have : Module.Finite k (S.map (moduleStalk k x)).X₂ := h
    have h₁ : Module.Finite k (S.map (moduleStalk k x)).X₁ :=
      Module.Finite.of_injective _ hT.moduleCat_injective_f
    have h₃ : Module.finrank k (S.map (moduleStalk k x)).X₃ = 1 :=
      (TopCat.constantSheafStalkIso X (ModuleCat.of k k) x).toLinearEquiv.finrank_eq.trans
        (Module.finrank_self k)
    refine .extension S hS (ih _ ?_ _ h₁ rfl) hP
    have h₂ := LinearMap.finrank_range_add_finrank_ker (S.map (moduleStalk k x)).g.hom
    rw [LinearMap.range_eq_top.2 hT.moduleCat_surjective_g, finrank_top, h₃,
      ← hT.exact.moduleCat_range_eq_ker,
      LinearMap.finrank_range_of_inj hT.moduleCat_injective_f] at h₂
    exact (Nat.lt_of_lt_of_eq (Nat.lt_one_add_iff.2 le_rfl) h₂).trans_eq hn

end ComplementaryLemmas
