/-
Open products of subsets of the line in a model disk that are model disks.
-/
import Canon.FactorizationHomology.Surface
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Coordinatewise diffeomorphisms of pieces of model disks

An open subset of a model disk cut out by a condition on each coordinate is diffeomorphic to a
model disk as soon as each coordinate has a smooth change of variable onto the line or the
closed half-line.

## Main results

* `FactorizationHomology.Surface.nonempty_diffeomorph_disk_of_coordinates`
-/

universe u

open Set TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace FactorizationHomology

namespace Surface

variable {s t : Bool}

/-- An open subset `V` of a model disk given by `p i ∈ A i` for each coordinate `i` is
diffeomorphic to the model disk of `σ'` when, for each `i`, the functions `f i` and `g i` are
smooth inverse bijections between the part of `A i` allowed by `σ` and the values allowed by
`σ'`. -/
theorem nonempty_diffeomorph_disk_of_coordinates {σ σ' : Finset (Fin 2)}
    (V : Opens (disk.{u} s σ)) (A : Fin 2 → Set ℝ)
    (hV : ∀ p, p ∈ V ↔ ∀ i, (ModelDisk.down p).val i ∈ A i)
    (f g : Fin 2 → ℝ → ℝ) (hf : ∀ i, ContDiffOn ℝ ∞ (f i) (A i))
    (hg : ∀ i, ContDiff ℝ ∞ (g i))
    (hfA : ∀ i x, x ∈ A i → (i ∈ σ → 0 ≤ x) → (i ∈ σ' → 0 ≤ f i x) ∧ g i (f i x) = x)
    (hgA : ∀ i y, (i ∈ σ' → 0 ≤ y) →
      g i y ∈ A i ∧ (i ∈ σ → 0 ≤ g i y) ∧ f i (g i y) = y) :
    Nonempty (V ≃ₘ^∞⟮(disk.{u} s σ).corners, (disk.{u} t σ').corners⟯ disk.{u} t σ') := by
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun y => WithLp.toLp 2 fun i => f i (y i)
  let G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun y => WithLp.toLp 2 fun i => g i (y i)
  have hF : ∀ x : V, F (ModelDisk.down x.1).val ∈ range (orthantCorners σ') := fun x => by
    rw [range_orthantCorners]
    exact fun i hi => (hfA i _ ((hV x.1).1 x.2 i) ((ModelDisk.down x.1).2 i)).1 hi
  have hG : ∀ y : disk.{u} t σ', G (ModelDisk.down y).val ∈ range (orthantCorners σ) := fun y => by
    rw [range_orthantCorners]
    exact fun i hi => (hgA i _ ((ModelDisk.down y).2 i)).2.1 hi
  let fwd : V → disk.{u} t σ' := fun x =>
    ModelDisk.up ((orthantCorners σ').symm (F (ModelDisk.down x.1).val))
  have hmem : ∀ y : disk.{u} t σ',
      (ModelDisk.up ((orthantCorners σ).symm (G (ModelDisk.down y).val)) : disk.{u} s σ) ∈ V :=
    fun y => by
      refine (hV _).2 fun i => ?_
      change ((orthantCorners σ) ((orthantCorners σ).symm (G (ModelDisk.down y).val))) i ∈ A i
      rw [(orthantCorners σ).right_inv (hG y)]
      exact (hgA i _ ((ModelDisk.down y).2 i)).1
  let inv : disk.{u} t σ' → V := fun y => ⟨_, hmem y⟩
  have hto : ContMDiff (disk.{u} s σ).corners (disk.{u} t σ').corners ∞ fwd := by
    have hval : ContMDiff (disk.{u} s σ).corners 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
        fun x : V => (ModelDisk.down x.1).val :=
      ((show ContMDiff (disk.{u} s σ).corners 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
          fun p : disk.{u} s σ => (ModelDisk.down p).val from
        (ModelWithCorners.contMDiff (orthantCorners σ)).comp
          (ModelDisk.contMDiff_down.{u} (orthantCorners σ) ∞))).comp contMDiff_subtype_val
    have hFA : ContDiffOn ℝ ∞ F {y | ∀ i, y i ∈ A i} := by
      rw [contDiffOn_euclidean]
      exact fun i => (hf i).comp
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.contDiffOn
        fun y hy => hy i
    exact (ModelDisk.contMDiff_up.{u} (orthantCorners σ') ∞).comp
      ((orthantCorners σ').contMDiffOn_symm.comp_contMDiff
        (hFA.contMDiffOn.comp_contMDiff hval fun x => (hV x.1).1 x.2) hF)
  have hinv : ContMDiff (disk.{u} t σ').corners (disk.{u} s σ).corners ∞ inv := by
    have hGd : ContDiff ℝ ∞ G := by
      rw [contDiff_euclidean]
      exact fun i => (hg i).comp
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
    have h : ContMDiff (disk.{u} t σ').corners (disk.{u} s σ).corners ∞
        fun y => (inv y).1 :=
      (ModelDisk.contMDiff_up.{u} (orthantCorners σ) ∞).comp
        ((orthantCorners σ).contMDiffOn_symm.comp_contMDiff
          (hGd.contMDiff.comp ((ModelWithCorners.contMDiff (orthantCorners σ')).comp
            (ModelDisk.contMDiff_down.{u} (orthantCorners σ') ∞))) hG)
    intro y
    rw [← ContMDiffAt.subtypeVal_comp_iff]
    exact h y
  refine ⟨{ toFun := fwd, invFun := inv, left_inv := fun x => ?_, right_inv := fun y => ?_,
            contMDiff_toFun := hto, contMDiff_invFun := hinv }⟩
  · refine Subtype.ext ?_
    change ModelDisk.up ((orthantCorners σ).symm
      (G ((orthantCorners σ') ((orthantCorners σ').symm (F (ModelDisk.down x.1).val))))) = x.1
    rw [(orthantCorners σ').right_inv (hF x)]
    have h : G (F (ModelDisk.down x.1).val) = orthantCorners σ (ModelDisk.down x.1) :=
      PiLp.ext fun i => (hfA i _ ((hV x.1).1 x.2 i) ((ModelDisk.down x.1).2 i)).2
    rw [h, (orthantCorners σ).left_inv]
    exact ModelDisk.up_down x.1
  · change ModelDisk.up ((orthantCorners σ').symm
      (F ((orthantCorners σ) ((orthantCorners σ).symm (G (ModelDisk.down y).val))))) = y
    rw [(orthantCorners σ).right_inv (hG y)]
    have h : F (G (ModelDisk.down y).val) = orthantCorners σ' (ModelDisk.down y) :=
      PiLp.ext fun i => (hgA i _ ((ModelDisk.down y).2 i)).2.2
    rw [h, (orthantCorners σ').left_inv]
    exact ModelDisk.up_down y

end Surface

end FactorizationHomology
