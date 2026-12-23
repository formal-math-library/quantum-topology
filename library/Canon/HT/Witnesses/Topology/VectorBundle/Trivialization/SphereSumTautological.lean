import Canon.Topology.VectorBundle.Trivialization
import Canon.Topology.VectorBundle.Constructions
import Canon.Topology.VectorBundle.Classical.Examples
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

open Bundle Projectivization
open scoped LinearAlgebra.Projectivization InnerProductSpace

local notation "𝔼" n:max => EuclideanSpace ℝ (Fin n)
local notation "𝕊" n:max => Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 : ℝ)

noncomputable section

namespace HT.Witnesses.SphereSum

theorem sphereTangent_isCompl_sphereNormal (x : 𝕊 2) :
    IsCompl (sphereTangentSpace 2 x) (sphereNormalSpace 2 x) :=
  (Submodule.isCompl_orthogonal (sphereNormalSpace 2 x)).symm

def sumFiberEquiv (x : 𝕊 2) :
    (SphereTangent 2 ×ᵇ SphereNormal 2) x ≃ₗ[ℝ] EuclideanTrivial (𝕊 2) 3 x :=
  Submodule.prodEquivOfIsCompl (sphereTangentSpace 2 x) (sphereNormalSpace 2 x)
    (sphereTangent_isCompl_sphereNormal x)

def sphereSumMap :
    BundleMap ℝ (𝔼 2 × ℝ) (SphereTangent 2 ×ᵇ SphereNormal 2) (𝔼 3)
      (EuclideanTrivial (𝕊 2) 3) where
  baseMap := id
  fiberEquiv := sumFiberEquiv
  continuous_toFun := by
    have hpair : Continuous fun p : TotalSpace (𝔼 2 × ℝ) (SphereTangent 2 ×ᵇ SphereNormal 2) =>
        ((⟨p.proj, p.snd.1⟩ : TotalSpace (𝔼 2) (SphereTangent 2)),
          (⟨p.proj, p.snd.2⟩ : TotalSpace ℝ (SphereNormal 2))) :=
      continuous_induced_dom
    have hT : Continuous fun p : TotalSpace (𝔼 2) (SphereTangent 2) =>
        Trivial.homeomorphProd (𝕊 2) (𝔼 (2 + 1)) (VectorSubbundle.inclusion p) :=
      (Trivial.homeomorphProd _ _).continuous.comp continuous_induced_dom
    have hN : Continuous fun p : TotalSpace ℝ (SphereNormal 2) =>
        Trivial.homeomorphProd (𝕊 2) (𝔼 (2 + 1)) (VectorSubbundle.inclusion p) :=
      (Trivial.homeomorphProd _ _).continuous.comp continuous_induced_dom
    have h1 := hT.comp (continuous_fst.comp hpair)
    have h2 := hN.comp (continuous_snd.comp hpair)
    refine Continuous.congr ((Trivial.homeomorphProd (𝕊 2) (𝔼 3)).symm.continuous.comp
      (h1.fst.prodMk (h1.snd.add h2.snd))) fun p => ?_
    rfl

theorem sphereSumMap_cover_add_bijective :
    (∀ x : 𝕊 2, sphereSumMap.baseMap x = x) ∧
      (∀ (x : 𝕊 2) (v : SphereTangent 2 x) (w : SphereNormal 2 x),
        sphereSumMap.toFun ⟨x, (v, w)⟩ =
          ⟨x, (Subtype.val (v : sphereTangentSpace 2 x) +
            Subtype.val (w : sphereNormalSpace 2 x) : 𝔼 3)⟩) ∧
      ∀ x : 𝕊 2, Function.Bijective (sphereSumMap.fiberEquiv x) :=
  ⟨fun _ => rfl, fun _ _ _ => rfl, fun x => (sphereSumMap.fiberEquiv x).bijective⟩

end HT.Witnesses.SphereSum

namespace HT.Witnesses.TautInclusion

def lineToPlane : 𝔼 2 →ₗ[ℝ] 𝔼 3 where
  toFun v := !₂[v 0, v 1, 0]
  map_add' v w := by
    ext i
    fin_cases i <;> simp
  map_smul' c v := by
    ext i
    fin_cases i <;> simp

theorem lineToPlane_injective : Function.Injective lineToPlane := by
  intro v w h
  have h0 := congrArg (fun u : 𝔼 3 => u 0) h
  have h1 := congrArg (fun u : 𝔼 3 => u 1) h
  simp only [lineToPlane, LinearMap.coe_mk, AddHom.coe_mk] at h0 h1
  ext i
  fin_cases i
  · simpa using h0
  · simpa using h1

theorem submodule_map_lineToPlane (x : ℙ ℝ (𝔼 2)) :
    (Projectivization.map lineToPlane lineToPlane_injective x).submodule =
      x.submodule.map lineToPlane := by
  induction x using Projectivization.ind with
  | h v hv =>
    rw [Projectivization.map_mk, Projectivization.submodule_mk, Projectivization.submodule_mk,
      Submodule.map_span, Set.image_singleton]

theorem continuous_projectiveLineToPlane :
    Continuous (Projectivization.map lineToPlane lineToPlane_injective :
      ℙ ℝ (𝔼 2) → ℙ ℝ (𝔼 3)) := by
  have hg : Continuous fun v : {v : 𝔼 2 // v ≠ 0} =>
      (⟨lineToPlane v, (map_ne_zero_iff _ lineToPlane_injective).2 v.2⟩ : {w : 𝔼 3 // w ≠ 0}) :=
    (lineToPlane.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _
  exact Continuous.quotient_map' hg _

def tautFiberEquiv (x : ℙ ℝ (𝔼 2)) :
    Projectivization.Tautological ℝ (𝔼 2) x ≃ₗ[ℝ]
      Projectivization.Tautological ℝ (𝔼 3)
        (Projectivization.map lineToPlane lineToPlane_injective x) :=
  (Submodule.equivMapOfInjective lineToPlane lineToPlane_injective x.submodule).trans
    (LinearEquiv.ofEq _ _ (submodule_map_lineToPlane x).symm)

def tautInclusionMap :
    BundleMap ℝ ℝ (Projectivization.Tautological ℝ (𝔼 2)) ℝ
      (Projectivization.Tautological ℝ (𝔼 3)) where
  baseMap := Projectivization.map lineToPlane lineToPlane_injective
  fiberEquiv := tautFiberEquiv
  continuous_toFun := by
    refine continuous_induced_rng.2 ?_
    have h0 : Continuous (Projectivization.Tautological.inclusion ℝ (𝔼 2)) :=
      continuous_induced_dom
    exact (continuous_projectiveLineToPlane.comp h0.fst).prodMk
      (lineToPlane.continuous_of_finiteDimensional.comp h0.snd)

theorem tautInclusionMap_cover_apply :
    (∀ (v : 𝔼 2) (hv : v ≠ 0), tautInclusionMap.baseMap (Projectivization.mk ℝ v hv) =
        Projectivization.mk ℝ !₂[v 0, v 1, 0]
          ((map_ne_zero_iff _ lineToPlane_injective).2 hv)) ∧
      (∀ (x : ℙ ℝ (𝔼 2)) (v : Projectivization.Tautological ℝ (𝔼 2) x),
        ((tautInclusionMap.toFun ⟨x, v⟩).snd : 𝔼 3) = !₂[(v : 𝔼 2) 0, (v : 𝔼 2) 1, 0]) ∧
      Function.Injective tautInclusionMap.baseMap :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, Projectivization.map_injective _ lineToPlane_injective⟩

end HT.Witnesses.TautInclusion
