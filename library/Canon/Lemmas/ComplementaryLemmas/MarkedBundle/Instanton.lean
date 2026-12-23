/-
The bundle of one instanton over the four-sphere.
-/
import Canon.Lemmas.ComplementaryLemmas.InstantonCategory.InverseMap
import Canon.Lemmas.ComplementaryLemmas.MarkedBundle.EmptySurface
import Canon.Lemmas.ComplementaryLemmas.MarkedBundle.SphereBundle
import Canon.Lemmas.ComplementaryLemmas.MarkedBundle.SphereRotation
import Canon.Lemmas.Topology.FiberBundle.PrincipalPullback

/-!
# The bundle of one instanton over the four-sphere

Without a surface, singular bundle data on the four-sphere are an `SO(3)`-bundle.  Two unit balls
with their trivial bundles, glued by the rotations of the unit quaternions, give a bundle that is
trivial off one point, but has no section.

## Main results

* `ComplementaryLemmas.EmptySurface.exists_section_iff`: isomorphic bundle data both have a section, or
  neither.
* `ComplementaryLemmas.EmptySurface.exists_instanton`: the bundle of one instanton.
-/

open Bundle Manifold Metric Module MulOpposite Set Topology InstantonFloer Published2.Rotation
open scoped ContDiff Quaternion

namespace ComplementaryLemmas.EmptySurface

attribute [local instance] chartedSpace SurfaceBundleData.topE

section Section

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]
  [IsManifold (𝓡 4) ∞ X] [RiemannianBundle (fun x : X => TangentSpace (𝓡 4) x)]
  {o : TangentOrientation (𝓡 4) X 4}

/-- If two singular bundle data without a surface are isomorphic, then both bundles have a section,
or neither. -/
theorem exists_section_iff {D D' : SurfaceBundleData o isNormalTube} {Q : Set D.bundle.E}
    {Q' : Set D'.bundle.E} {Φ : D.bundle.E → D'.bundle.E}
    (h : IsBundleDataMap D.bundle Q D'.bundle Q' univ id Φ) :
    (∃ σ : X → D.bundle.E, Continuous σ ∧ ∀ x, (D.bundle.proj (σ x)).proj = x) ↔
      ∃ σ : X → D'.bundle.E, Continuous σ ∧ ∀ x, (D'.bundle.proj (σ x)).proj = x := by
  have key {D D' : SurfaceBundleData o isNormalTube} {Q : Set D.bundle.E} {Q' : Set D'.bundle.E}
      {Φ : D.bundle.E → D'.bundle.E} (h : IsBundleDataMap D.bundle Q D'.bundle Q' univ id Φ) :
      (∃ σ : X → D.bundle.E, Continuous σ ∧ ∀ x, (D.bundle.proj (σ x)).proj = x) →
        ∃ σ : X → D'.bundle.E, Continuous σ ∧ ∀ x, (D'.bundle.proj (σ x)).proj = x :=
    fun ⟨σ, hσ, hp⟩ => ⟨fun x => Φ (σ x), h.1.comp_continuous hσ fun _ => mem_univ _,
      fun x => (h.2.2.1 _ (mem_univ _)).trans (hp x)⟩
  have hK : range (incl X) = ∅ := range_eq_empty _
  have hp (D : SurfaceBundleData o isNormalTube) :
      IsDoubleCover (rangeFactorization (incl X) ∘ D.cover) :=
    ⟨fun ⟨_, e, _⟩ => e.elim, fun ⟨_, e, _⟩ => e.elim⟩
  obtain ⟨Φ', h', -⟩ := IsBundleDataMap.exists_inverse (f := .refl X) h isOpen_univ
    (hK ▸ isClosed_empty) (image_id _) (hp D) (hp D')
  exact ⟨key h, key h'⟩

end Section

/-- **The bundle of one instanton over the four-sphere.**  It is isomorphic to the trivial bundle
off a point `a`, but has no section. -/
theorem exists_instanton (a : sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :
    ∃ (P : SO3Bundle (Doubled (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)))
      (Φ : P.E → Doubled (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) × SO3),
      (∀ Q Q', IsBundleDataMap P Q (PrincipalBundle.trivial _ SO3) Q' {a}ᶜ id Φ) ∧
        ¬ ∃ σ : sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 → P.E,
          Continuous σ ∧ ∀ x, (P.proj (σ x)).proj = x := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 5)) = 4 + 1) := ⟨by simp⟩
  have : IsTopologicalGroup SO3 := Matrix.isTopologicalGroup_specialOrthogonalGroup 3
  let e : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : ℍ[ℝ]) 1 :=
    sphereHomeomorphOfLinearIsometryEquiv Quaternion.linearIsometryEquivTuple.symm
  let u : C(sphere (0 : ℍ[ℝ]) 1, SO3) :=
    ⟨ofUnitQuaternion, AddedInstanton.continuous_ofUnitQuaternion⟩
  have hu : ¬ (u.comp ⟨e, e.continuous⟩).Nullhomotopic := fun h => by
    refine AddedInstanton.not_nullhomotopic_ofUnitQuaternion ?_
    convert h.comp_left ⟨e.symm, e.symm.continuous⟩
    ext q : 1
    simp [u]
  obtain ⟨P, c, hc, hce, hP⟩ := PrincipalBundle.exists_sphere (n := 4) a hu
  let F : C(Doubled (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1), _) := ⟨_, continuous_proj⟩
  refine ⟨P.pullback F, fun q => (q.1.1, c q.1.2), fun Q Q' => ⟨?_, fun g q _ => ?_, fun q _ => rfl,
    fun q q' _ hq h => ?_, fun q _ ⟨e, _⟩ => e.elim⟩, ?_⟩
  · refine (continuous_fst.comp continuous_subtype_val).continuousOn.prodMk (hc.comp
      (continuous_snd.comp continuous_subtype_val).continuousOn fun q hq => ?_)
    rw [mem_preimage, q.2]
    exact hq
  · exact Prod.ext rfl (hce g _)
  · obtain ⟨g, hg⟩ := (P.pullback F).exists_smul_eq (congrArg Prod.fst h).symm
    have h1 : c q.1.2 * g = c q.1.2 := by
      rw [← hce]
      exact (congrArg (fun q => c q.1.2) hg).trans (congrArg Prod.snd h)
    rw [← hg, mul_eq_left.1 h1, op_one, one_smul]
  · rintro ⟨σ, hσ, h⟩
    exact hP ⟨fun x => (σ x).1.2, continuous_snd.comp (continuous_subtype_val.comp hσ),
      fun x => (σ x).2.trans (h x)⟩

end ComplementaryLemmas.EmptySurface
