import Canon.CobordismLow.Structured.Proofs.SmallSimplices.OpenCover
import Canon.Lemmas.HigherCat.FreeEquivariantLift
import Canon.Bordism.Higher.LinearAction
import Canon.Other.Proofs.HigherCategory.Bordism.FrameSpace
import Mathlib.Topology.TietzeExtension

/-!
# Frames of planes in the stable space

A simplex of frames is a family over an extended simplex of independent `n`-tuples of vectors in
`ℝ^∞`, all in one `ℝ^N`.  The orthogonal group turns them.  Every boundary of a simplex of frames
has a filler, so their simplicial set is a contractible space of parameters with an action: it is
the space of the planes in which the standard caps are placed.

## Main definitions

* `CobordismProgram.Oriented.frameParams n`: the simplicial set of frames.

## Main results

* `CobordismProgram.Oriented.exists_frameParams_filler`: boundaries have fillers.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set HigherCat HigherBord
open CobordismLow (extComplex)

noncomputable section

namespace CobordismProgram.Oriented

variable {n : ℕ}

/-- Tuples of `n` vectors in `ℝ^∞`. -/
abbrev StableTuple (n : ℕ) : Type := Fin n → ℕ → ℝ

/-- The families of independent tuples with all vectors in one `ℝ^N`. -/
def frameSubcomplex (n : ℕ) : (extComplex (StableTuple n)).Subcomplex where
  obj L := {u | (∀ s : ExtSimplex L.unop.len,
      LinearIndependent ℝ ((show C(ExtSimplex L.unop.len, StableTuple n) from u) s)) ∧
    ∃ N, ∀ (s : ExtSimplex L.unop.len) (j : Fin n) (r : ℕ), N ≤ r →
      (show C(ExtSimplex L.unop.len, StableTuple n) from u) s j r = 0}
  map _ _ hu := ⟨fun _ ↦ hu.1 _, hu.2.choose, fun _ ↦ hu.2.choose_spec _⟩

/-- The simplicial set of frames of `n`-planes in `ℝ^∞`. -/
abbrev frameParams (n : ℕ) : SSet.{0} := (frameSubcomplex n).toSSet

/-- A turned tuple of independent vectors is independent. -/
theorem linearIndependent_frameSMul {V : Type*} [AddCommGroup V] [Module ℝ V]
    (g : Matrix.orthogonalGroup (Fin n) ℝ) {v : Fin n → V} (hv : LinearIndependent ℝ v) :
    LinearIndependent ℝ (Canon.frameSMul g v) := by
  refine Fintype.linearIndependent_iff.2 fun c hc ↦ ?_
  have h0 : Matrix.vecMul c (g : Matrix (Fin n) (Fin n) ℝ) = 0 := funext fun i ↦ by
    refine Fintype.linearIndependent_iff.1 hv _ ?_ i
    refine Eq.trans ?_ hc
    simp only [Matrix.vecMul, dotProduct, Canon.frameSMul, Finset.smul_sum, smul_smul,
      Finset.sum_smul]
    exact Finset.sum_comm
  have h1 := congrArg (fun x ↦ Matrix.vecMul x (g : Matrix (Fin n) (Fin n) ℝ).transpose) h0
  rw [Matrix.vecMul_vecMul, Matrix.zero_vecMul] at h1
  have hg := (Matrix.mem_orthogonalGroup_iff _ _).mp g.2
  rw [show (g : Matrix (Fin n) (Fin n) ℝ) * (g : Matrix (Fin n) (Fin n) ℝ).transpose = 1 from hg,
    Matrix.vecMul_one] at h1
  exact congrFun h1

/-- A simplex of frames turned by a simplex of matrices. -/
def turnFrames {L : SimplexCategoryᵒᵖ}
    (g : (extComplex (Matrix.orthogonalGroup (Fin n) ℝ)).obj L) (u : (frameParams n).obj L) :
    (frameParams n).obj L :=
  ⟨(⟨fun s : ExtSimplex L.unop.len ↦ Canon.frameSMul
      ((show C(ExtSimplex L.unop.len, _) from g) s)
      ((show C(ExtSimplex L.unop.len, StableTuple n) from u.1) s), by
        have hg : Continuous fun s : ExtSimplex L.unop.len ↦
            (((show C(ExtSimplex L.unop.len, Matrix.orthogonalGroup (Fin n) ℝ) from g) s :
              Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) :=
          continuous_subtype_val.comp (show C(ExtSimplex L.unop.len, _) from g).continuous
        have hu := (show C(ExtSimplex L.unop.len, StableTuple n) from u.1).continuous
        exact continuous_pi fun j ↦ continuous_finsetSum Finset.univ fun i _ ↦
          (((continuous_apply i).comp (continuous_apply j)).comp hg).smul
            ((continuous_apply i).comp hu)⟩ : C(ExtSimplex L.unop.len, StableTuple n)),
    fun s ↦ linearIndependent_frameSMul _ (u.2.1 s),
    u.2.2.choose, fun s j r hr ↦ by
      change Canon.frameSMul (V := ℕ → ℝ) _ _ j r = 0
      simp [Canon.frameSMul, Finset.sum_apply, u.2.2.choose_spec s _ r hr]⟩

/-- The action of the orthogonal group on frames. -/
instance frameParamsModObj :
    ModObj (extComplex (Matrix.orthogonalGroup (Fin n) ℝ)) (frameParams n) where
  smul :=
    { app := fun L ↦ ↾fun z ↦ turnFrames z.1 z.2
      naturality := fun L L' f ↦ by
        ext ⟨g, u⟩
        exact Subtype.ext rfl }
  one_smul := by
    ext L ⟨e, u⟩
    exact Subtype.ext (ContinuousMap.ext fun s ↦ Canon.frameSMul_one _)
  mul_smul := by
    ext L ⟨⟨g, h⟩, u⟩
    exact Subtype.ext (ContinuousMap.ext fun s ↦ Canon.frameSMul_mul _ _ _)

/-- Combinations of a tuple in a first part of `ℝ^∞` and of the coordinate vectors after it are
independent as soon as the weight of the latter is not zero. -/
theorem linearIndependent_add_tail {N : ℕ} (v : StableTuple n)
    (hv : ∀ j r, N ≤ r → v j r = 0) {t : ℝ} (ht : t ≠ 0) :
    LinearIndependent ℝ fun j : Fin n ↦ v j + t • Pi.single (N + j.1) (1 : ℝ) := by
  refine Fintype.linearIndependent_iff.2 fun c hc i ↦ ?_
  have h := congrFun hc (N + i.1)
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply, Pi.zero_apply,
    hv _ _ (Nat.le_add_right N i.1), zero_add, smul_eq_mul, Pi.single_apply] at h
  simpa [Fin.val_inj, mul_ite, ht] using h

/-- **Boundaries of frames have fillers.** -/
theorem exists_frameParams_filler (m : ℕ) (f : (∂Δ[m] : SSet.{0}) ⟶ frameParams n) :
    ∃ g : Δ[m] ⟶ frameParams n, ∂Δ[m].ι ≫ g = f := by
  obtain _ | l := m
  · refine ⟨SSet.yonedaEquiv.symm
      ⟨(ContinuousMap.const (ExtSimplex 0) fun j ↦ Pi.single j.1 1 :
        C(ExtSimplex 0, StableTuple n)), fun _ ↦ ?_, n, fun _ j r hr ↦ ?_⟩,
      SSet.boundary.hom_ext₀⟩
    · simpa using linearIndependent_add_tail (N := 0) (0 : StableTuple n) (fun _ _ _ ↦ rfl)
        one_ne_zero
    · exact Pi.single_eq_of_ne (by omega) _
  let f' : (∂Δ[l + 1] : SSet.{0}) ⟶ (CobordismLow.extSub (univ : Set (StableTuple n))).toSSet :=
    f ≫ SSet.Subcomplex.homOfLE fun _ u _ _ ↦ mem_univ _
  let σ : Fin (l + 2) → C(ExtSimplex l, StableTuple n) := CobordismLow.boundaryFace univ f'
  have hσ : ∀ j z, LinearIndependent ℝ (σ j z) := fun j ↦
    (SSet.yonedaEquiv (SSet.boundary.ι j ≫ f)).2.1
  have hσN : ∀ j, ∃ N, ∀ z i r, N ≤ r → σ j z i r = 0 := fun j ↦
    (SSet.yonedaEquiv (SSet.boundary.ι j ≫ f)).2.2
  choose N₀ hN₀ using hσN
  let N := Finset.univ.sup N₀
  have hN : ∀ j z i r, N ≤ r → σ j z i r = 0 := fun j z i r hr ↦
    hN₀ j z i r ((Finset.le_sup (Finset.mem_univ j)).trans hr)
  have hcoord : ∀ k, Continuous fun y : ExtSimplex (l + 1) ↦ y.1 k := fun k ↦
    (continuous_apply k).comp continuous_subtype_val
  let B : Set (ExtSimplex (l + 1)) := ⋃ j, {y | y.1 j = 0}
  have hB : IsClosed B := isClosed_iUnion_of_finite fun j ↦ isClosed_eq (hcoord j) continuous_const
  classical
  let h₀ : ExtSimplex (l + 1) → Fin n → Fin N → ℝ := fun y i r ↦
    if hy : ∃ j, y.1 j = 0 then σ hy.choose (ExtSimplex.faceProj hy.choose y) i r else 0
  have hval : ∀ y j, y.1 j = 0 → h₀ y = fun i (r : Fin N) ↦ σ j (ExtSimplex.faceProj j y) i r := by
    intro y j hj
    have hy : ∃ j, y.1 j = 0 := ⟨j, hj⟩
    funext i r
    exact (dif_pos hy).trans (congrArg (fun v : StableTuple n ↦ v i r)
      (CobordismLow.boundaryFace_faceProj_eq univ f' _ j y hy.choose_spec hj))
  have hcont : ContinuousOn h₀ B :=
    (locallyFinite_of_finite _).continuousOn_iUnion
      (fun j ↦ isClosed_eq (hcoord j) continuous_const) fun j ↦
      ContinuousOn.congr (f := fun y i (r : Fin N) ↦ σ j (ExtSimplex.faceProj j y) i r)
        (continuous_pi fun i ↦ continuous_pi fun (r : Fin N) ↦ (continuous_apply (r : ℕ)).comp
          ((continuous_apply i).comp ((σ j).continuous.comp
            (ExtSimplex.continuous_faceProj j)))).continuousOn fun y hy ↦ hval y j hy
  obtain ⟨V, hV⟩ := ContinuousMap.exists_restrict_eq hB ⟨B.domRestrict h₀, hcont.domRestrict⟩
  let lift : (Fin n → Fin N → ℝ) → StableTuple n := fun v i r ↦
    if hr : r < N then v i ⟨r, hr⟩ else 0
  have hlift : Continuous lift := continuous_pi fun i ↦ continuous_pi fun r ↦ by
    by_cases hr : r < N
    · simp only [lift, dif_pos hr]
      exact (continuous_apply (⟨r, hr⟩ : Fin N)).comp (continuous_apply i)
    · simpa [lift, dif_neg hr] using continuous_const
  let w : ExtSimplex (l + 1) → ℝ := fun y ↦ ∏ k, y.1 k
  let τ : C(ExtSimplex (l + 1), StableTuple n) :=
    ⟨fun y i ↦ lift (V y) i + w y • Pi.single (N + i.1) 1, continuous_pi fun i ↦
      ((continuous_apply i).comp (hlift.comp V.continuous)).add
        ((continuous_finsetProd _ fun k _ ↦ hcoord k).smul continuous_const)⟩
  have hτ : ∀ y j, y.1 j = 0 → τ y = σ j (ExtSimplex.faceProj j y) := by
    intro y j hj
    have hVy : V y = h₀ y := DFunLike.congr_fun hV ⟨y, mem_iUnion.2 ⟨j, hj⟩⟩
    funext i r
    show lift (V y) i r + w y • (Pi.single (N + i.1) 1 : ℕ → ℝ) r = _
    rw [hVy, hval y j hj, show w y = 0 from Finset.prod_eq_zero (Finset.mem_univ j) hj, zero_smul,
      add_zero]
    by_cases hr : r < N
    · exact dif_pos hr
    · exact (dif_neg hr).trans (hN _ _ _ _ (not_lt.1 hr)).symm
  have hzero : ∀ y i r, N ≤ r → lift (V y) i r = 0 := fun y i r hr ↦ dif_neg (not_lt.2 hr)
  have hind : ∀ y, LinearIndependent ℝ (τ y) := fun y ↦ by
    by_cases hy : ∃ j, y.1 j = 0
    · obtain ⟨j, hj⟩ := hy
      exact hτ y j hj ▸ hσ _ _
    · exact linearIndependent_add_tail _ (hzero y)
        (Finset.prod_ne_zero_iff.2 fun k _ hk ↦ hy ⟨k, hk⟩)
  refine ⟨SSet.yonedaEquiv.symm ⟨τ, hind, N + n, fun y i r hr ↦ ?_⟩,
    SSet.boundary.hom_ext fun j ↦ ?_⟩
  · change lift (V y) i r + w y • (Pi.single (N + i.1) 1 : ℕ → ℝ) r = 0
    rw [hzero y i r (by omega), Pi.single_eq_of_ne (by omega), smul_zero, add_zero]
  · apply SSet.yonedaEquiv.injective
    rw [← Category.assoc, SSet.boundary.ι_ι, SSet.stdSimplex.yonedaEquiv_δ_comp]
    erw [Equiv.apply_symm_apply]
    refine Subtype.ext (ContinuousMap.ext fun z ↦ ?_)
    have h0 := ExtSimplex.map_succAbove_val_self j z
    exact (hτ _ j h0).trans (congrArg (σ j) (ExtSimplex.faceProj_map j z))

end CobordismProgram.Oriented
