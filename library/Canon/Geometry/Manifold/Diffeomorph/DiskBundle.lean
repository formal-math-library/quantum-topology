import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.FiberBundle.Basic
import Mathlib.Topology.VectorBundle.Riemannian

open Set Filter Metric Topology Manifold
open scoped ContDiff

noncomputable section

local notation "𝔼" d:max => EuclideanSpace ℝ (Fin d)

section Diff

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]

def Diffeomorph.relNhds (A : Set M) : Subgroup (Equiv.Perm M) where
  carrier := {σ | (∃ φ : M ≃ₘ^∞⟮I, I⟯ M, ⇑φ = ⇑σ) ∧ ∀ᶠ x in 𝓝ˢ A, σ x = x}
  one_mem' := ⟨⟨Diffeomorph.refl I M ∞, rfl⟩, Eventually.of_forall fun _ => rfl⟩
  mul_mem' := by
    rintro σ τ ⟨⟨φ, hφ⟩, hσ⟩ ⟨⟨ψ, hψ⟩, hτ⟩
    refine ⟨⟨ψ.trans φ, by rw [Diffeomorph.coe_trans, hφ, hψ, Equiv.Perm.coe_mul]⟩, ?_⟩
    filter_upwards [hσ, hτ] with x h1 h2
    rw [Equiv.Perm.mul_apply, h2, h1]
  inv_mem' := by
    rintro σ ⟨⟨φ, hφ⟩, hσ⟩
    refine ⟨⟨φ.symm, funext fun x => ?_⟩, hσ.mono fun x hx => ?_⟩
    · rw [Equiv.Perm.eq_inv_iff_eq, ← hφ]; exact φ.apply_symm_apply x
    · rw [Equiv.Perm.inv_eq_iff_eq]; exact hx.symm

def diffDiskBoundary (d : ℕ) : Subgroup (Equiv.Perm (𝔼 d)) :=
  Diffeomorph.relNhds 𝓘(ℝ, 𝔼 d) (𝔼 d) (ball 0 1)ᶜ

def pseudoIsotopy : Subgroup (Equiv.Perm (M × Icc (0 : ℝ) 1)) :=
  Diffeomorph.relNhds (I.prod (𝓡∂ 1)) (M × Icc (0 : ℝ) 1)
    (I.boundary M ×ˢ univ ∪ univ ×ˢ {t : Icc (0 : ℝ) 1 | (t : ℝ) = 0})

def pseudoIsotopyDisk (d : ℕ) : Subgroup (Equiv.Perm (𝔼 d × Icc (0 : ℝ) 1)) :=
  Diffeomorph.relNhds (𝓘(ℝ, 𝔼 d).prod (𝓡∂ 1)) (𝔼 d × Icc (0 : ℝ) 1)
    ((ball 0 1)ᶜ ×ˢ univ ∪ univ ×ˢ {t : Icc (0 : ℝ) 1 | (t : ℝ) = 0})

variable {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  (J : ModelWithCorners ℝ EB HB) {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]

def verticalTangentBundle (π : M → B) : Set (TangentBundle I M) :=
  {v | mfderiv I J π v.proj v.snd = 0}

open scoped Bundle in
def unitVerticalTangentBundle [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    (p : M → B) : Set (TangentBundle I M) :=
  {v | v ∈ verticalTangentBundle I M J p ∧ ‖v.snd‖ = 1}

end Diff

def FiberBundleCore.fiberwiseBoundaryOf {ι B F : Type*} [TopologicalSpace B] [TopologicalSpace F]
    (Z : FiberBundleCore ι B F) (S : Set F) : Set Z.TotalSpace :=
  {p | (show F from p.2) ∈ S}

namespace EuclideanSpace

variable (d : ℕ)

def northPole : sphere (0 : 𝔼 (d + 1)) 1 :=
  ⟨single (Fin.last d) 1, by simp only [mem_sphere_iff_norm, sub_zero, PiLp.norm_single, norm_one]⟩

def upperHemisphere : Set (sphere (0 : 𝔼 (d + 1)) 1) := {x | 0 ≤ (x : 𝔼 (d + 1)) (Fin.last d)}

def upperHemispherePunctured : Set (sphere (0 : 𝔼 (d + 1)) 1) :=
  upperHemisphere d \ {northPole d}

def stereoEquator (x : 𝔼 (d + 1)) : 𝔼 d :=
  (1 - x (Fin.last d))⁻¹ • WithLp.toLp 2 fun i => x (Fin.castSucc i)

def stereoEquatorSymm (y : 𝔼 d) : sphere (0 : 𝔼 (d + 1)) 1 :=
  ⟨WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i => 2 / (‖y‖ ^ 2 + 1) * y i)
    ((‖y‖ ^ 2 - 1) / (‖y‖ ^ 2 + 1))), by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Real.norm_eq_abs, sq_abs,
      mul_pow, ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq]
    field_simp
    ring⟩

end EuclideanSpace

def diffDiskBoundary.sphereAct {d : ℕ} (σ : diffDiskBoundary d) (x : sphere (0 : 𝔼 (d + 1)) 1) :
    sphere (0 : 𝔼 (d + 1)) 1 :=
  if (x : 𝔼 (d + 1)) (Fin.last d) < 0 then
    EuclideanSpace.stereoEquatorSymm d ((σ : Equiv.Perm (𝔼 d)) (EuclideanSpace.stereoEquator d x))
  else x

variable {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  (J : ModelWithCorners ℝ EB HB) (B : Type*) [TopologicalSpace B] [ChartedSpace HB B]

structure DiskBundle (d : ℕ) where
  ι : Type
  baseSet : ι → Set B
  isOpen_baseSet : ∀ i, IsOpen (baseSet i)
  indexAt : B → ι
  mem_baseSet_at : ∀ b, b ∈ baseSet (indexAt b)
  coordChange : ι → ι → B → diffDiskBoundary d
  coordChange_self : ∀ i, ∀ b ∈ baseSet i, coordChange i i b = 1
  coordChange_comp : ∀ i j k, ∀ b ∈ baseSet i ∩ baseSet j ∩ baseSet k,
    coordChange j k b * coordChange i j b = coordChange i k b
  contMDiffOn_coordChange : ∀ i j, ContMDiffOn (J.prod 𝓘(ℝ, 𝔼 d)) 𝓘(ℝ, 𝔼 d) ∞
    (fun p : B × 𝔼 d => (coordChange i j p.1 : Equiv.Perm (𝔼 d)) p.2)
    ((baseSet i ∩ baseSet j) ×ˢ univ)
  collarRadius : ι → ℝ
  collarRadius_lt_one : ∀ i, collarRadius i < 1
  coordChange_collar : ∀ i j, ∀ b ∈ baseSet i ∩ baseSet j, ∀ v : 𝔼 d,
    max (collarRadius i) (collarRadius j) < ‖v‖ → (coordChange i j b : Equiv.Perm (𝔼 d)) v = v

structure PointedDiskBundle (d : ℕ) extends DiskBundle J B d where
  basePoint : B
  fiberIdent : diffDiskBoundary d

namespace DiskBundle

variable {J B} {d : ℕ} (Z : DiskBundle J B d)

def toFiberBundleCore : FiberBundleCore Z.ι B (𝔼 d) where
  baseSet := Z.baseSet
  isOpen_baseSet := Z.isOpen_baseSet
  indexAt := Z.indexAt
  mem_baseSet_at := Z.mem_baseSet_at
  coordChange i j b := (Z.coordChange i j b : Equiv.Perm (𝔼 d))
  coordChange_self i b hb v := by rw [Z.coordChange_self i b hb]; rfl
  continuousOn_coordChange i j := (Z.contMDiffOn_coordChange i j).continuousOn
  coordChange_comp i j k b hb v := by rw [← Z.coordChange_comp i j k b hb]; rfl

def totalSpace : Set Z.toFiberBundleCore.TotalSpace := {p | ‖(show 𝔼 d from p.2)‖ ≤ 1}

def fiberwiseBoundary : Set Z.toFiberBundleCore.TotalSpace := {p | ‖(show 𝔼 d from p.2)‖ = 1}

def sphereBundleCore : FiberBundleCore Z.ι B (OnePoint (𝔼 d)) where
  baseSet := Z.baseSet
  isOpen_baseSet := Z.isOpen_baseSet
  indexAt := Z.indexAt
  mem_baseSet_at := Z.mem_baseSet_at
  coordChange i j b := OnePoint.map (Z.coordChange i j b : Equiv.Perm (𝔼 d))
  coordChange_self i b hb v := by
    rw [Z.coordChange_self i b hb]; induction v using OnePoint.rec <;> rfl
  coordChange_comp i j k b hb v := by
    rw [← Z.coordChange_comp i j k b hb]; induction v using OnePoint.rec <;> rfl
  continuousOn_coordChange i j := by
    rintro ⟨b, x⟩ ⟨hb, -⟩
    have hU : (Z.baseSet i ∩ Z.baseSet j) ×ˢ (univ : Set (OnePoint (𝔼 d))) ∈ 𝓝 (b, x) :=
      (((Z.isOpen_baseSet i).inter (Z.isOpen_baseSet j)).prod isOpen_univ).mem_nhds ⟨hb, trivial⟩
    refine ContinuousAt.continuousWithinAt ?_
    induction x using OnePoint.rec with
    | infty =>
      have hK : (((↑) : 𝔼 d → OnePoint (𝔼 d)) ''
          closedBall 0 (max (Z.collarRadius i) (Z.collarRadius j)))ᶜ ∈ 𝓝 OnePoint.infty :=
        (OnePoint.isOpen_compl_image_coe.2 ⟨isClosed_closedBall, isCompact_closedBall _ _⟩).mem_nhds
          (by simp only [mem_compl_iff, mem_image, mem_closedBall, dist_zero_right, le_sup_iff,
            OnePoint.coe_ne_infty, and_false, exists_const, not_false_eq_true])
      refine continuous_snd.continuousAt.congr ?_
      filter_upwards [hU, prod_mem_nhds univ_mem hK] with ⟨b', x⟩ ⟨hb', _⟩ ⟨_, hx⟩
      induction x using OnePoint.rec with
      | infty => rfl
      | coe y =>
        have hy : max (Z.collarRadius i) (Z.collarRadius j) < ‖y‖ :=
          lt_of_not_ge fun h => hx ⟨y, mem_closedBall_zero_iff.2 h, rfl⟩
        exact congrArg _ (Z.coordChange_collar i j b' hb' y hy).symm
    | coe y =>
      have hc := ((Z.contMDiffOn_coordChange i j).continuousOn.continuousAt
        ((((Z.isOpen_baseSet i).inter (Z.isOpen_baseSet j)).prod isOpen_univ).mem_nhds
          (x := (b, y)) ⟨hb, trivial⟩))
      have he := (IsOpenEmbedding.id (X := B)).prodMap (OnePoint.isOpenEmbedding_coe (X := 𝔼 d))
      exact (he.continuousAt_iff (x := (b, y))).1 (OnePoint.continuous_coe.continuousAt.comp hc)

end DiskBundle
