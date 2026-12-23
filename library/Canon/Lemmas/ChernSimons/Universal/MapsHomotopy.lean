/-
Homotopies of frame maps as families of connection maps.
-/
import Canon.Lemmas.ChernSimons.Universal.FrameCalculus
import Canon.Lemmas.ChernSimons.Universal.Space
import Canon.Topology.FiberBundle.Principal

/-!
# Homotopies of frame maps

A homotopy of frame valued functions on the total space of a bundle, commuting with the unitary
maps that relate two points of both ends and keeping the form `p (N^* dN)` of the first end with
no component in time, is an equivariant family of maps into the frames that pulls the form of the
frames back to the constant family.

## Main results

* `ChernSimons.Universal.exists_frameFamily_of_homotopy`: the family.
-/

open Bundle MulOpposite ContinuousLinearMap
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons.Universal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {X : Type} [TopologicalSpace X]
  {EQ HQ : Type} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [TopologicalSpace HQ]
  {IQ : ModelWithCorners ℝ EQ HQ} {Q : PrincipalBundle.{0} G X} [ChartedSpace HQ Q.E]

/-- A homotopy of the linear maps of two equivariant maps into the frames which commutes with
unitary maps and keeps the pullback of the form is a family of equivariant maps into the frames
pulling the form back to the constant family at `A`. -/
theorem exists_frameFamily_of_homotopy (R : FrameRep I G) {F₀ F₁ : Q.E → FrameSpace R K}
    (h₀ : ContMDiff IQ 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) ∞ F₀)
    (hg₀ : ∀ (g : G) q, F₀ (op g • q) = op g • F₀ q)
    (hg₁ : ∀ (g : G) q, F₁ (op g • q) = op g • F₁ q)
    {A : ∀ q : Q.E, TangentSpace IQ q →L[ℝ] GroupLieAlgebra I G}
    (hA₀ : ∀ q v, frameForm R.proj (F₀ q).val
      (mfderiv IQ 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) F₀ q v) = A q v)
    {k : ℝ × Q.E → (EuclideanSpace ℂ (Fin R.n) →L[ℂ] K)}
    (hk : ContMDiff (𝓘(ℝ, ℝ).prod IQ) 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) ∞ k)
    (hkmem : ∀ z, k z ∈ frames (EuclideanSpace ℂ (Fin R.n)) K)
    (hk₀ : ∀ q, k (0, q) = (F₀ q).val) (hk₁ : ∀ q, k (1, q) = (F₁ q).val)
    (hku : ∀ u ∈ unitary (EuclideanSpace ℂ (Fin R.n) →L[ℂ] EuclideanSpace ℂ (Fin R.n)),
      ∀ q q', (F₀ q').val = (F₀ q).val ∘L u → (F₁ q').val = (F₁ q).val ∘L u →
        ∀ t, k (t, q') = k (t, q) ∘L u)
    (hkp : ∀ (t : ℝ) q (s : ℝ) v, frameForm R.proj (k (t, q))
        (mfderiv (𝓘(ℝ, ℝ).prod IQ) 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) k (t, q) (s, v)) =
      frameForm R.proj (F₀ q).val
        (mfderiv IQ 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) (fun y => (F₀ y).val) q v)) :
    ∃ L : ℝ × Q.E → FrameSpace R K,
      ContMDiff (𝓘(ℝ, ℝ).prod IQ) 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) ∞ L ∧
      (∀ (g : G) t q, L (t, op g • q) = op g • L (t, q)) ∧
      (∀ z w, frameForm R.proj (L z).val
        (mfderiv (𝓘(ℝ, ℝ).prod IQ) 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) L z w) =
          A z.2 (mfderiv (𝓘(ℝ, ℝ).prod IQ) IQ Prod.snd z w)) ∧
      (∀ q, L (0, q) = F₀ q) ∧ ∀ q, L (1, q) = F₁ q := by
  let L : ℝ × Q.E → FrameSpace R K := fun z => ⟨k z, hkmem z⟩
  have hL : ContMDiff (𝓘(ℝ, ℝ).prod IQ) 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) ∞ L :=
    FrameSpace.contMDiff_iff.2 hk
  refine ⟨L, hL, fun g t q => FrameSpace.ext ?_, fun z w => ?_, fun q => FrameSpace.ext (hk₀ q),
    fun q => FrameSpace.ext (hk₁ q)⟩
  · refine hku (R.rep g) ?_ q _ (congrArg Subtype.val (hg₀ g q))
      (congrArg Subtype.val (hg₁ g q)) t
    refine Unitary.mem_iff.2 ⟨R.star_mul_self g, ?_⟩
    rw [R.star_rep, ← map_mul, mul_inv_cancel, map_one]
  · obtain ⟨t, q⟩ := z
    obtain ⟨s, v⟩ := w
    have h := FrameSpace.mfderiv_coe_comp (hL.mdifferentiableAt (x := (t, q)) (by simp))
    refine (congrArg (frameForm R.proj (k (t, q))) (DFunLike.congr_fun h (s, v)).symm).trans ?_
    refine (hkp t q s v).trans ?_
    refine (congrArg (frameForm R.proj (F₀ q).val) (DFunLike.congr_fun
      (FrameSpace.mfderiv_coe_comp (h₀.mdifferentiableAt (x := q) (by simp))) v)).trans ?_
    refine (hA₀ q v).trans ?_
    rw [mfderiv_snd]
    rfl

end ChernSimons.Universal
