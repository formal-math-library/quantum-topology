/-
Totalisations of exact functors into complexes of right modules.
-/
import Canon.Lemmas.Algebra.Homology.TotalPreserves
import Canon.Lemmas.Algebra.Homology.TotalisationAdditive
import Canon.Lemmas.Algebra.Homology.TotalisationPrecomp
import Canon.Lemmas.Algebra.Homology.TotalisationQuasiIso
import Canon.Lemmas.Algebra.Homology.TruncationDevissage
import Canon.Lemmas.Algebra.Homology.TwoSidedBar.Derived
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory

/-!
# Totalisations of exact functors into complexes of right modules

Coproducts of right modules are exact.  So a functor into complexes of right modules that is exact
in every degree totalises to one carrying short exact sequences of complexes to short exact
sequences.

## Main results

* `CategoryTheory.Linear.RightModule.hasExactColimitsOfShape_discrete`
* `HomologicalComplex₂.shortExact_map_totalisation`
* `HomologicalComplex₂.quasiIso_totalisationMap_app_of_bounded`: dévissage for a natural map from
  such a totalisation to an exact functor.
-/

universe w v v' u u'

open CategoryTheory Limits ComplexShape

noncomputable section

namespace CategoryTheory.Linear.RightModule

/-- **Coproducts of right modules are exact.** -/
instance hasExactColimitsOfShape_discrete {k : Type v} [CommRing k] {C : Type v} [SmallCategory C]
    [Preadditive C] [Linear k C] (J : Type) :
    HasExactColimitsOfShape (Discrete J) (RightModule k C) := by
  let ι := (IsLinearCopresheaf k C).ι
  have : PreservesFiniteLimits ι := ⟨fun _ _ _ => inferInstance⟩
  have : PreservesColimitsOfShape (Discrete J) ι := inferInstance
  have : PreservesFiniteLimits ((Functor.whiskeringRight (Discrete J) _ _).obj ι) := ⟨fun K _ _ =>
    inferInstance⟩
  have : PreservesFiniteLimits
      ((colim : (Discrete J ⥤ RightModule k C) ⥤ RightModule k C) ⋙ ι) :=
    preservesFiniteLimits_of_natIso (preservesColimitNatIso ι).symm
  exact ⟨⟨fun K _ _ => preservesLimitsOfShape_of_reflects_of_preserves _ ι⟩⟩

end CategoryTheory.Linear.RightModule

namespace HomologicalComplex₂

variable {A : Type u'} [Category.{v'} A] [Abelian A] {B : Type u} [Category.{v} B] [Abelian B]
  [∀ K : HomologicalComplex₂ B (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  (Φ : A ⥤ CochainComplex B ℤ) [Φ.Additive]
  [∀ n, HasColimitsOfShape (Discrete (totalDegree n)) B]
  [∀ n, HasExactColimitsOfShape (Discrete (totalDegree n)) B]

/-- **A totalisation of a functor exact in every degree keeps short exact sequences short
exact.** -/
theorem shortExact_map_totalisation
    [∀ q, PreservesFiniteLimits (Φ ⋙ HomologicalComplex.eval B (up ℤ) q)]
    [∀ q, PreservesFiniteColimits (Φ ⋙ HomologicalComplex.eval B (up ℤ) q)]
    {S : ShortComplex (CochainComplex A ℤ)} (hS : S.ShortExact) :
    (S.map (totalisation Φ)).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n => by
    let G := totalisation Φ ⋙ HomologicalComplex.eval B (up ℤ) n
    have : PreservesFiniteLimits G := preservesFiniteLimits_totalisation_eval Φ n
    have : PreservesFiniteColimits G := ⟨fun J _ _ =>
      preservesColimitsOfShape_totalisation_eval Φ n J⟩
    exact hS.map_of_exact G

section Devissage

variable {R : Type*} [Ring R] {σ : Type*} {G : σ → B ⥤ ModuleCat.{w} R}
  [∀ i, (G i).Additive] [∀ i, PreservesFiniteLimits (G i)] [∀ i, PreservesFiniteColimits (G i)]
  [∀ L : HomologicalComplex₂ (ModuleCat.{w} R) (up ℤ) (up ℤ), L.HasTotal (up ℤ)]
  [∀ (i : σ) (J : Type), PreservesColimitsOfShape (Discrete J) (G i)]
  (hG : JointlyReflectIsomorphisms G) {E : Type*} [Category E] [Abelian E] (F : E ⥤ A)
  [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [∀ q, PreservesFiniteLimits (Φ ⋙ HomologicalComplex.eval B (up ℤ) q)]
  [∀ q, PreservesFiniteColimits (Φ ⋙ HomologicalComplex.eval B (up ℤ) q)]
  (hΦ : ∀ {K L : CochainComplex A ℤ} (f : K ⟶ L), QuasiIso f → QuasiIso ((totalisation Φ).map f))
  {J : E ⥤ B} [J.Additive] [PreservesFiniteLimits J] [PreservesFiniteColimits J]
  (τ : F ⋙ Φ ⟶ J ⋙ HomologicalComplex.single B (up ℤ) 0)

omit [∀ n, HasColimitsOfShape (Discrete (totalDegree n)) B]
  [∀ n, HasExactColimitsOfShape (Discrete (totalDegree n)) B]
  [∀ q, PreservesFiniteLimits (Φ ⋙ HomologicalComplex.eval B (up ℤ) q)]
  [∀ q, PreservesFiniteColimits (Φ ⋙ HomologicalComplex.eval B (up ℤ) q)]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F] [PreservesFiniteLimits J]
  [PreservesFiniteColimits J] in
include hG in
/-- A totalised natural map at an object in one degree. -/
theorem quasiIso_totalisationMap_app_single (k : ℤ) {H : E} (h : QuasiIso (τ.app H)) :
    QuasiIso ((totalisationMap τ).app ((HomologicalComplex.single E (up ℤ) k).obj H)) := by
  rw [hG.quasiIso_iff]
  intro i
  refine quasiIso_map_totalMap (G i) ((NatTrans.mapHomologicalComplex τ (up ℤ)).app _) ?_
  let S := (HomologicalComplex.single E (up ℤ) k).obj H
  have hz (j : ℤ) (hj : j ≠ k) : IsZero (S.X j) :=
    HomologicalComplex.isZero_single_obj_X (up ℤ) k H j hj
  refine quasiIso_totalMap_of_bounded _ k
    (fun j hj => ((G i).mapHomologicalComplex (up ℤ)).map_isZero
      ((F ⋙ Φ).map_isZero (hz j (by omega))))
    (fun j hj => ((G i).mapHomologicalComplex (up ℤ)).map_isZero
      ((J ⋙ HomologicalComplex.single B (up ℤ) 0).map_isZero (hz j (by omega)))) fun j => ?_
  have : QuasiIso (τ.app (S.X j)) := by
    by_cases hj : j = k
    · subst hj
      exact ((HomologicalComplex.quasiIso B (up ℤ)).arrow_mk_iso_iff
        (Arrow.isoMk ((F ⋙ Φ).mapIso (HomologicalComplex.singleObjXSelf (up ℤ) j H))
          ((J ⋙ HomologicalComplex.single B (up ℤ) 0).mapIso
            (HomologicalComplex.singleObjXSelf (up ℤ) j H)) (τ.naturality _))).2
        ((HomologicalComplex.mem_quasiIso_iff _).2 h) |> (HomologicalComplex.mem_quasiIso_iff _).1
    · have : IsIso (τ.app (S.X j)) :=
        IsZero.isIso ((F ⋙ Φ).map_isZero (hz j hj))
          ((J ⋙ HomologicalComplex.single B (up ℤ) 0).map_isZero (hz j hj)) _
      infer_instance
  exact inferInstanceAs (QuasiIso (((G i).mapHomologicalComplex (up ℤ)).map (τ.app (S.X j))))

include hG hΦ in
/-- **A natural map to an exact functor that resolves it at the cohomology objects of a bounded
complex totalises to a quasi-isomorphism there.** -/
theorem quasiIso_totalisationMap_app_of_bounded {a b : ℤ} (K : CochainComplex E ℤ) [K.IsGE a]
    [K.IsLE b] (h : ∀ (p : ℤ) (H : E), Nonempty (H ≅ K.homology p) → QuasiIso (τ.app H)) :
    QuasiIso ((totalisationMap τ).app K) := by
  refine CochainComplex.quasiIso_app_of_bounded (totalisation (F ⋙ Φ))
    (fun S hS => ?_) (fun {K L} f hf => ?_)
    (fun S hS => shortExact_map_totalisation _ hS) (fun {K L} f hf => ?_)
    (totalisationMap τ) (a := a) (b := b) K
      fun p H e => quasiIso_totalisationMap_app_single Φ hG F τ p (h p H e)
  · have (q : ℤ) : PreservesFiniteLimits ((F ⋙ Φ) ⋙ HomologicalComplex.eval B (up ℤ) q) :=
      inferInstanceAs (PreservesFiniteLimits (F ⋙ (Φ ⋙ HomologicalComplex.eval B (up ℤ) q)))
    have (q : ℤ) : PreservesFiniteColimits ((F ⋙ Φ) ⋙ HomologicalComplex.eval B (up ℤ) q) :=
      inferInstanceAs (PreservesFiniteColimits (F ⋙ (Φ ⋙ HomologicalComplex.eval B (up ℤ) q)))
    exact shortExact_map_totalisation _ hS
  · have : QuasiIso ((F.mapHomologicalComplex (up ℤ)).map f) :=
      HomologicalComplex.quasiIso_map_of_preservesHomology _ _
    let e := totalisationPrecompIso F Φ
    exact ((HomologicalComplex.quasiIso B (up ℤ)).arrow_mk_iso_iff
      (Arrow.isoMk (e.app _) (e.app _) (e.hom.naturality f).symm)).1
      ((HomologicalComplex.mem_quasiIso_iff _).2 (hΦ _ this)) |>
        (HomologicalComplex.mem_quasiIso_iff _).1
  · have : QuasiIso ((J.mapHomologicalComplex (up ℤ)).map f) :=
      HomologicalComplex.quasiIso_map_of_preservesHomology _ _
    exact ((HomologicalComplex.quasiIso B (up ℤ)).arrow_mk_iso_iff
      (Arrow.isoMk ((totalisationSingleIso J).app _) ((totalisationSingleIso J).app _)
        ((totalisationSingleIso J).hom.naturality f).symm)).2
      ((HomologicalComplex.mem_quasiIso_iff _).2 this) |>
        (HomologicalComplex.mem_quasiIso_iff _).1

end Devissage

end HomologicalComplex₂

end
