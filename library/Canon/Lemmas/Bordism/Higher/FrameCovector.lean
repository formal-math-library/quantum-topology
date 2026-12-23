import Canon.Bordism.Higher.Structured
import Mathlib.LinearAlgebra.CrossProduct

/-!
# The box coordinates read in a frame

At every point of a framed family of bordisms the frame is a basis of the vertical tangent space.
So the differential of the `i`-th box coordinate has components in the frame, a vector of `ℝ^n`
that depends continuously on the point.  Where the coordinate in a direction lies in one of the
intervals, the vectors of the coordinates from that direction on are linearly independent: this is
how the cuts of a framed bordism show in its framing.

## Main definitions

* `HigherBord.StrSimplex.frameVec j x`: the `j`-th vector of the frame at `x`.
* `HigherBord.StrSimplex.frameCovec i x`: the `i`-th box coordinate read in the frame at `x`.

## Main results

* `HigherBord.StrSimplex.continuous_frameCovec`: it is continuous.
* `HigherBord.StrSimplex.linearIndependent_frameCovec`: the coordinates from a direction on are
  independent over the intervals of that direction.
* `HigherBord.StrSimplex.cross_frameCovec_ne_zero`: the case of the last two of three directions.
* `HigherBord.StrSimplex.eq_frameCovec_of_graphInf`: the coordinate read off the graph.
-/

open Bundle Matrix

noncomputable section

namespace HigherBord.StrSimplex

variable {r n d l : ℕ} {k : Fin d → ℕ}
  (σ : StrSimplex (EuclideanSpace ℝ (Fin n)) (Trivial PUnit (EuclideanSpace ℝ (Fin n))) r n d k l)

/-- The `j`-th vector of the frame of a framed family at the point `x`. -/
def frameVec (j : Fin n) (x : σ.M) : (Fin r → ℝ) × (Fin d → ℝ) :=
  ((σ.triv x).symm (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin n))).1

/-- The vectors of the frame depend continuously on the point. -/
theorem continuous_frameVec (j : Fin n) : Continuous (σ.frameVec j) := by
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j 1
  let s : σ.M → TotalSpace (EuclideanSpace ℝ (Fin n))
      (Pullback σ.base (Trivial PUnit (EuclideanSpace ℝ (Fin n)))) := fun x => ⟨x, e⟩
  have hs : Continuous s := by
    refine (inducing_pullbackTotalSpaceEmbedding (EuclideanSpace ℝ (Fin n))
      (Trivial PUnit (EuclideanSpace ℝ (Fin n))) σ.base).continuous_iff.2 ?_
    refine continuous_id.prodMk ?_
    refine (Bundle.Trivial.homeomorphProd PUnit (EuclideanSpace ℝ (Fin n))).comp_continuous_iff.1 ?_
    exact σ.continuous_base.prodMk continuous_const
  have h : ∀ x, σ.frameVec j x = (σ.isHomeomorph_triv.homeomorph.symm (s x)).1.2 := fun x => by
    have hx : σ.isHomeomorph_triv.homeomorph.symm (s x) =
        ⟨(x.1, σ.frameVec j x), x.2, ((σ.triv x).symm e).2⟩ := by
      refine (Homeomorph.symm_apply_eq _).2 ?_
      exact congrArg (TotalSpace.mk x) ((σ.triv x).apply_symm_apply e).symm
    rw [hx]
  rw [show σ.frameVec j = fun x => _ from funext h]
  exact continuous_snd.comp (continuous_subtype_val.comp
    (σ.isHomeomorph_triv.homeomorph.symm.continuous.comp hs))

/-- The `i`-th box coordinate read in the frame at `x`: its components are the `i`-th box
coordinates of the vectors of the frame. -/
def frameCovec (i : Fin d) (x : σ.M) : Fin n → ℝ := fun j => (σ.frameVec j x).2 i

/-- The box coordinates read in the frame depend continuously on the point. -/
theorem continuous_frameCovec (i : Fin d) : Continuous (σ.frameCovec i) :=
  continuous_pi fun j => (continuous_apply i).comp (continuous_snd.comp (σ.continuous_frameVec j))

/-- A vertical tangent vector is the combination of the frame with its components. -/
theorem sum_smul_frameVec (x : σ.M) (v : verticalSpace σ.M x) :
    ∑ j, (σ.triv x v : EuclideanSpace ℝ (Fin n)) j • σ.frameVec j x = v.1 := by
  let w : EuclideanSpace ℝ (Fin n) := σ.triv x v
  have h : w = ∑ j, w j • EuclideanSpace.single j (1 : ℝ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  have h1 : v = ∑ j, w j • (σ.triv x).symm (EuclideanSpace.single j (1 : ℝ) :
      EuclideanSpace ℝ (Fin n)) := by
    rw [← (σ.triv x).symm_apply_apply v]
    refine (congrArg (σ.triv x).symm h).trans ?_
    simp
  conv_rhs => rw [h1]
  simp [frameVec, w]

/-- The `i`-th component in the box of a vertical tangent vector is the pairing of the `i`-th box
coordinate, read in the frame, with the components of the vector. -/
theorem frameCovec_dotProduct (i : Fin d) (x : σ.M) (v : verticalSpace σ.M x) :
    σ.frameCovec i x ⬝ᵥ (σ.triv x v : EuclideanSpace ℝ (Fin n)).ofLp = v.1.2 i := by
  conv_rhs => rw [← σ.sum_smul_frameVec x v]
  simp [dotProduct, frameCovec, mul_comm, Prod.snd_sum, Finset.sum_apply]

variable {σ}

/-- The `i`-th box coordinate read in the frame is the only covector that pairs with the components
of every vertical tangent vector to its `i`-th component in the box. -/
theorem eq_frameCovec {i : Fin d} {x : σ.M} {a : Fin n → ℝ}
    (h : ∀ v : verticalSpace σ.M x,
      a ⬝ᵥ (σ.triv x v : EuclideanSpace ℝ (Fin n)).ofLp = v.1.2 i) : a = σ.frameCovec i x := by
  funext j
  have h1 := h ((σ.triv x).symm (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin n)))
  rw [LinearEquiv.apply_symm_apply] at h1
  simpa [frameCovec, frameVec] using h1

/-- **Independence of the box coordinates.**  At a point whose coordinate in the direction `i₀`
lies in one of the intervals, the box coordinates from `i₀` on are independent in the frame. -/
theorem linearIndependent_frameCovec {i₀ : Fin d} {m : Fin (k i₀ + 1)} {x : σ.M}
    (h₁ : (σ.I i₀).a m x.1.2.2 ≤ x.1.2.1 i₀) (h₂ : x.1.2.1 i₀ ≤ (σ.I i₀).b m x.1.2.2) :
    LinearIndependent ℝ fun j : {j : Fin d // i₀ ≤ j} => σ.frameCovec j x := by
  classical
  obtain ⟨hx, c, F, -, hF, -, hsurj⟩ := σ.cut_submersive i₀ m x.1 x.2 h₁ h₂
  refine Fintype.linearIndependent_iff.2 fun g hg j => ?_
  obtain ⟨e, he, hpe⟩ := hsurj (Pi.single j 1, 0) ⟨trivial, Submodule.zero_mem _⟩
  have h3 : e.2.2 = 0 := congrArg Prod.snd hpe
  have he' : (e.1, e.2.1) ∈ verticalSpace σ.M x := by
    rw [verticalSpace, Submodule.mem_comap, tangentSpace_eq_ker hF hx]
    have h4 : ((e.1, e.2.1, 0) : Ambient r d l) = e := by rw [← h3]
    exact (congrArg (fderiv ℝ F x.1.toAmbient) h4).trans he
  let w : Fin n → ℝ := (σ.triv x ⟨_, he'⟩ : EuclideanSpace ℝ (Fin n)).ofLp
  have h4 : ∀ i : {i : Fin d // i₀ ≤ i}, σ.frameCovec i x ⬝ᵥ w = (Pi.single j 1 : _ → ℝ) i :=
    fun i => (σ.frameCovec_dotProduct i x ⟨_, he'⟩).trans (congrFun (congrArg Prod.fst hpe) i)
  have h5 := congrArg (fun a : Fin n → ℝ => a ⬝ᵥ w) hg
  simpa [sum_dotProduct, smul_dotProduct, h4, Pi.single_apply] using h5

/-- At a point whose `i`-th coordinate lies in one of the intervals the `i`-th box coordinate does
not vanish in the frame. -/
theorem frameCovec_ne_zero {i : Fin d} {m : Fin (k i + 1)} {x : σ.M}
    (h₁ : (σ.I i).a m x.1.2.2 ≤ x.1.2.1 i) (h₂ : x.1.2.1 i ≤ (σ.I i).b m x.1.2.2) :
    σ.frameCovec i x ≠ 0 :=
  (linearIndependent_frameCovec h₁ h₂).ne_zero ⟨i, le_rfl⟩

/-- In dimension three the last two box coordinates are independent in the frame wherever the
second coordinate lies in one of the intervals. -/
theorem cross_frameCovec_ne_zero {r l : ℕ} {k : Fin 3 → ℕ}
    {σ : StrSimplex (EuclideanSpace ℝ (Fin 3)) (Trivial PUnit (EuclideanSpace ℝ (Fin 3))) r 3 3 k l}
    {m : Fin (k 1 + 1)} {x : σ.M} (h₁ : (σ.I 1).a m x.1.2.2 ≤ x.1.2.1 1)
    (h₂ : x.1.2.1 1 ≤ (σ.I 1).b m x.1.2.2) : σ.frameCovec 1 x ⨯₃ σ.frameCovec 2 x ≠ 0 := by
  refine crossProduct_ne_zero_iff_linearIndependent.2 ?_
  let f : Fin 2 → {j : Fin 3 // 1 ≤ j} := ![⟨1, le_rfl⟩, ⟨2, by decide⟩]
  have hf : Function.Injective f := by decide
  have h : ![σ.frameCovec 1 x, σ.frameCovec 2 x] =
      (fun j : {j : Fin 3 // 1 ≤ j} => σ.frameCovec j x) ∘ f := by
    funext i
    fin_cases i <;> rfl
  rw [h]
  exact (linearIndependent_frameCovec h₁ h₂).comp f hf

/-- The box coordinates read in the frame, in terms of the graph of the family. -/
theorem frameCovec_dotProduct_of_mem_graphInf {i : Fin d} {x : σ.M}
    {z : GraphInf (EuclideanSpace ℝ (Fin n)) (Trivial PUnit (EuclideanSpace ℝ (Fin n))) d l}
    (hz : z ∈ σ.graphInf) (hx : z.1.1 = x.1.toInf) :
    σ.frameCovec i x ⬝ᵥ (z.2.2 : EuclideanSpace ℝ (Fin n)).ofLp = z.1.2.2 i := by
  obtain ⟨q, rfl⟩ := hz
  obtain rfl : x = ⟨q.1.1, q.2.1⟩ := Subtype.ext (Total.toInf_injective hx).symm
  exact σ.frameCovec_dotProduct i ⟨q.1.1, q.2.1⟩ ⟨q.1.2, q.2.2⟩

/-- A covector that pairs with the graph of the family, at one point, as the `i`-th box coordinate
does is the `i`-th box coordinate read in the frame. -/
theorem eq_frameCovec_of_graphInf {i : Fin d} {x : σ.M} {a : Fin n → ℝ}
    (h : ∀ z ∈ σ.graphInf, z.1.1 = x.1.toInf →
      a ⬝ᵥ (z.2.2 : EuclideanSpace ℝ (Fin n)).ofLp = z.1.2.2 i) : a = σ.frameCovec i x :=
  eq_frameCovec fun v => h _ ⟨⟨(x.1, v.1), x.2, v.2⟩, rfl⟩ rfl

end HigherBord.StrSimplex
