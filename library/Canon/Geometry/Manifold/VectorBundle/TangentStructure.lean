import Canon.Geometry.Manifold.VectorBundle.Tangent
import Canon.Topology.FiberBundle.Classical
import Canon.Topology.VectorBundle.Classical.Examples
import Canon.Topology.VectorBundle.StringStructure
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Mathlib.Topology.VectorBundle.ContinuousAlternatingMap


open Bundle
open scoped Manifold ContDiff

local notation "𝔼" n:max => EuclideanSpace ℝ (Fin n)
local notation "𝕊" n:max => Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 : ℝ)

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]

abbrev DifferentialFormBundle (p : ℕ) : M → Type _ :=
  fun x => TangentSpace I x [⋀^Fin p]→L[ℝ] Bundle.Trivial M ℝ x

structure AlmostComplexStructure (n : ℕ∞ω) [IsManifold I 1 M] where
  J (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x
  J_J (x : M) (v : TangentSpace I x) : J x (J x v) = -v
  contMDiff : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) n fun x =>
    TotalSpace.mk' (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x) (E →L[ℝ] E) x (J x)

end Manifold

namespace Bundle

variable {B : Type*} [TopologicalSpace B] (n : ℕ) (F : Type*) (E : B → Type*)
  [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]

structure SpinStructure extends GCocycle (InnerProductSpace.spin (𝔼 n)) B where
  frame : B → Trivialization (𝔼 n) (π F E)
  U_subset : ∀ a, U a ⊆ (frame a).baseSet
  frame_linear : ∀ a y, y ∈ U a → IsLinearMap ℝ fun v : E y => (frame a ⟨y, v⟩).2
  frame_compat : ∀ a b y, y ∈ U a → y ∈ U b → ∀ v : E y, (frame b ⟨y, v⟩).2 =
    InnerProductSpace.spinAd (transition a b y) (frame a ⟨y, v⟩).2

end Bundle

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]

def IsSpin [IsManifold I 1 M] : Prop :=
  Nonempty (Bundle.SpinStructure (Module.finrank ℝ E) E (TangentSpace I : M → Type _))

end Manifold

namespace LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

def invariantFraming [LieGroup I ∞ G] [FiniteDimensional ℝ E] (φ : GroupLieAlgebra I G ≃L[ℝ] F) :
    {e : Trivialization F (π E (TangentSpace I : G → Type _)) //
      e.baseSet = Set.univ ∧ ∀ g, IsLinearMap ℝ fun v : TangentSpace I g => (e ⟨g, v⟩).2} :=
  have hd : ∀ a g : G, MDifferentiableAt I I (a * ·) g := fun _ _ =>
    (contMDiff_mul_left (n := ∞)).mdifferentiableAt (by simp)
  have hT : Continuous (tangentMap (I.prod I) I (fun p : G × G => p.1 * p.2)) :=
    (contMDiff_mul I ∞).continuous_tangentMap (by simp)
  have hP : Continuous (equivTangentBundleProd I G I G).symm :=
    (contMDiff_equivTangentBundleProd_symm (n := 1)).continuous
  have hZ : Continuous (zeroSection E (TangentSpace I : G → Type _)) :=
    Trivialization.continuous_zeroSection ℝ
  have hmk : ∀ {x y : G} (v : E), x = y → (⟨x, v⟩ : TangentBundle I G) = ⟨y, v⟩ := by
    rintro x _ v rfl
    rfl
  have hmul : ∀ (a g : G) (v : E), tangentMap (I.prod I) I (fun p : G × G => p.1 * p.2)
      ((equivTangentBundleProd I G I G).symm (⟨a, 0⟩, ⟨g, v⟩)) =
        ⟨a * g, mfderiv I I (a * ·) g v⟩ := fun a g v => by
    simp only [tangentMap]
    rw [mfderiv_prod_eq_add_apply ((contMDiff_mul I ∞).mdifferentiableAt (by simp))]
    simp +instances
    refine heq_of_eq ?_
    have h0 : mfderiv I I (fun z : G => z * g) a (0 : TangentSpace I a) = 0 :=
      ContinuousLinearMap.map_zero _
    exact (congrArg (· + mfderiv I I (a * ·) g v) h0).trans (zero_add _)
  let h : TangentBundle I G ≃ₜ G × F :=
    { toFun := fun p => (p.proj, φ (mfderiv I I (p.proj⁻¹ * ·) p.proj p.2))
      invFun := fun q => ⟨q.1, mulInvariantVectorField (φ.symm q.2) q.1⟩
      left_inv := fun ⟨g, v⟩ => by
        have key := mfderiv_comp_apply (I' := I) g (hd g (g⁻¹ * g)) (hd g⁻¹ g) v
        have hc : ((g * ·) ∘ (g⁻¹ * ·)) = id := funext fun x => mul_inv_cancel_left g x
        rw [hc, mfderiv_id, inv_mul_cancel] at key
        refine congrArg (TotalSpace.mk g) ?_
        exact (congrArg (mfderiv I I (g * ·) 1)
          (φ.symm_apply_apply (mfderiv I I (g⁻¹ * ·) g v))).trans key.symm
      right_inv := fun ⟨g, w⟩ => by
        have key := mfderiv_comp_apply (I' := I) (1 : G) (hd g⁻¹ (g * 1)) (hd g 1) (φ.symm w)
        have hc : ((g⁻¹ * ·) ∘ (g * ·)) = id := funext fun x => inv_mul_cancel_left g x
        rw [hc, mfderiv_id, mul_one] at key
        have key2 : mfderiv I I (g⁻¹ * ·) g (mfderiv I I (g * ·) 1 (φ.symm w)) =
            (φ.symm w : E) := key.symm
        exact Prod.ext rfl ((congrArg (fun x : GroupLieAlgebra I G => φ x) key2).trans
          (φ.apply_symm_apply w))
      continuous_toFun := by
        refine (FiberBundle.continuous_proj E _).prodMk (φ.continuous.comp ?_)
        refine (FiberBundle.totalSpaceMk_isInducing E (TangentSpace I : G → Type _)
          (1 : G)).continuous_iff.mpr ?_
        have he : (fun p : TangentBundle I G =>
            (⟨1, mfderiv I I (p.proj⁻¹ * ·) p.proj p.2⟩ : TangentBundle I G)) =
            fun p => tangentMap (I.prod I) I (fun p : G × G => p.1 * p.2)
              ((equivTangentBundleProd I G I G).symm (⟨p.proj⁻¹, 0⟩, p)) := by
          funext ⟨g, v⟩
          exact (hmk _ (inv_mul_cancel g)).symm.trans (hmul g⁻¹ g v).symm
        have hc : Continuous fun p : TangentBundle I G =>
            tangentMap (I.prod I) I (fun p : G × G => p.1 * p.2)
              ((equivTangentBundleProd I G I G).symm (⟨p.proj⁻¹, 0⟩, p)) :=
          hT.comp (hP.comp (Continuous.prodMk (hZ.comp ((_root_.contMDiff_inv I ∞).continuous.comp
            (FiberBundle.continuous_proj E _))) continuous_id))
        rw [← he] at hc
        exact hc
      continuous_invFun := by
        have he : (fun q : G × F =>
            (⟨q.1, mulInvariantVectorField (φ.symm q.2) q.1⟩ : TangentBundle I G)) =
            fun q => tangentMap (I.prod I) I (fun p : G × G => p.1 * p.2)
              ((equivTangentBundleProd I G I G).symm (⟨q.1, 0⟩, ⟨1, φ.symm q.2⟩)) := by
          funext ⟨g, w⟩
          exact (hmk _ (mul_one g)).symm.trans (hmul g 1 (φ.symm w)).symm
        have hw : Continuous fun q : G × F => (⟨1, φ.symm q.2⟩ : TangentBundle I G) :=
          (FiberBundle.totalSpaceMk_isInducing E (TangentSpace I : G → Type _)
            (1 : G)).continuous.comp ((map_continuous φ.symm).comp continuous_snd)
        have hc : Continuous fun q : G × F =>
            tangentMap (I.prod I) I (fun p : G × G => p.1 * p.2)
              ((equivTangentBundleProd I G I G).symm (⟨q.1, 0⟩, ⟨1, φ.symm q.2⟩)) :=
          hT.comp (hP.comp (Continuous.prodMk (hZ.comp continuous_fst) hw))
        rw [← he] at hc
        exact hc }
  ⟨{ toOpenPartialHomeomorph := h.toOpenPartialHomeomorph
     baseSet := Set.univ
     open_baseSet := isOpen_univ
     source_eq := by simp only [Homeomorph.toOpenPartialHomeomorph_source, Set.preimage_univ]
     target_eq := by simp only [Homeomorph.toOpenPartialHomeomorph_target, Set.univ_prod_univ]
     proj_toFun := fun _ _ => rfl },
   rfl, fun g => (φ.toLinearMap.comp (mfderiv I I (g⁻¹ * ·) g).toLinearMap).isLinear⟩

end LieGroup

namespace Bundle

def unitSphereTangent (n : ℕ) : Set (TotalSpace (𝔼 n) (SphereTangent n)) :=
  @sphereBundle _ (𝔼 n) (SphereTangent n) fun x => inferInstanceAs (Norm (sphereTangentSpace n x))

end Bundle
