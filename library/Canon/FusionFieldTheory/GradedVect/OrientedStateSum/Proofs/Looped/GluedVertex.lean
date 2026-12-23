/-
Seam simplices of two halves glue to one.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.SeamIntervals
import Canon.Lemmas.Bordism.GluingPlanar
import Canon.Lemmas.Bordism.Higher.CircleBordism
import Canon.Lemmas.Bordism.Higher.StrStabilize
import Canon.Lemmas.FusionFieldTheory.Closed.Manifold
import Canon.Lemmas.FusionFieldTheory.Closed.StrGlue

/-!
# Gluing seam simplices

Let the lower half of one closed manifold cut at a seam and the upper half of another one go into
a closed manifold by local diffeomorphisms that preserve orientation, cover it and identify
exactly the points with the same image in the stable ambient space. If the two structures agree
over the band of the seam, one seam simplex of the manifold has the lower half of the first and
the upper half of the second as its parts on the nose.

## Main results

* `FusionFieldTheory.exists_gluedStrSimplex`: the simplex.
-/

open Bundle Module Set Function CategoryTheory Opposite Simplicial HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace FusionFieldTheory

variable {X Q : Type} [TopologicalSpace X]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
  {φ : Q → OrthonormalFrameB 3 E}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]
  {M₁ : Type} [TopologicalSpace M₁] [ChartedSpace (EuclideanHalfSpace 3) M₁]
  [IsManifold (𝓡∂ 3) ∞ M₁]

/-- The point of an embedding in the ambient space. -/
def ambientPoint {R : ℕ} (j : M → (Fin R → ℝ) × (Fin 3 → ℝ)) (m : M) : Total R 3 0 :=
  ((j m).1, (j m).2, ExtSimplex.vertex 0)

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] in
/-- A point of the graph of a structure on an embedded manifold is over one of its points. -/
theorem exists_of_mem_graphInf {R : ℕ} {K : Fin 3 → ℕ}
    {σ : StrSimplex (EuclideanSpace ℝ (Fin 3)) E R 3 3 K 0}
    {j : M → (Fin R → ℝ) × (Fin 3 → ℝ)} {s : Set M} (hM : σ.M = ambientPoint j '' s)
    {z : GraphInf (EuclideanSpace ℝ (Fin 3)) E 3 0} (hz : z ∈ σ.graphInf) :
    ∃ m ∈ s, z.1.1 = (ambientPoint j m).toInf := by
  obtain ⟨q, rfl⟩ := hz
  obtain ⟨m, hm, hq⟩ := hM.le q.2.1
  exact ⟨m, hm, (congrArg Total.toInf hq).symm⟩

/-- Graphs determine the manifolds under them. -/
theorem M_eq_of_graphInf_eq {R : ℕ} {K K' : Fin 3 → ℕ}
    {σ : StrSimplex (EuclideanSpace ℝ (Fin 3)) E R 3 3 K 0}
    {σ' : StrSimplex (EuclideanSpace ℝ (Fin 3)) E R 3 3 K' 0}
    (h : σ.graphInf ⊆ σ'.graphInf) : σ.M ⊆ σ'.M := fun x hx => by
  obtain ⟨q, hq⟩ := h ⟨⟨(x, 0), hx, Submodule.zero_mem _⟩, rfl⟩
  have e : q.1.1 = x := Total.toInf_injective (congrArg (fun z => z.1.1) hq)
  exact e ▸ q.2.1

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] in
/-- **A part of a simplex, padded.** -/
theorem exists_padded_part {R₁ R : ℕ} (hR : R₁ ≤ R) {K K' : Fin 3 → ℕ}
    (σ : StrSimplex (EuclideanSpace ℝ (Fin 3)) E R₁ 3 3 K 0)
    {j : M → (Fin R₁ → ℝ) × (Fin 3 → ℝ)} (hM : σ.M = range (ambientPoint j))
    (g : ∀ i : Fin 3, Fin (K' i + 1) →o Fin (K i + 1)) :
    ∃ σ' : StrSimplex (EuclideanSpace ℝ (Fin 3)) E R 3 3 K' 0,
      σ'.I = (fun i => (σ.I i).reindex (g i)) ∧
      σ'.graphInf = σ.graphInf ∩ {z | z.1.1.2 ∈ boxFamily fun i => (σ.I i).reindex (g i)} ∧
      σ'.M = ambientPoint (fun m => padProd R₁ R 3 (j m)) ''
        {m | ((j m).2, ExtSimplex.vertex 0) ∈ boxFamily fun i => (σ.I i).reindex (g i)} := by
  obtain ⟨τ, hI, hG⟩ := σ.exists_graphInf_eq hR
  have hτM : τ.M = range (ambientPoint fun m => padProd R₁ R 3 (j m)) := by
    ext x
    constructor
    · intro hx
      obtain ⟨m, -, hm⟩ := exists_of_mem_graphInf (s := univ) (hM.trans image_univ.symm)
        (hG.le (show ((x.toInf, (extendZero R (0 : Fin R → ℝ), (0 : Fin 3 → ℝ))),
          τ.total ⟨(x, 0), hx, Submodule.zero_mem _⟩) ∈ τ.graphInf from
            ⟨⟨(x, 0), hx, Submodule.zero_mem _⟩, rfl⟩))
      exact ⟨m, Total.toInf_injective ((toInf_padProd hR 3 (j m) _).trans hm.symm)⟩
    · rintro ⟨m, rfl⟩
      have hm : ambientPoint j m ∈ σ.M := hM.ge (mem_range_self m)
      obtain ⟨q, hq⟩ := hG.ge ⟨⟨(ambientPoint j m, 0), hm, Submodule.zero_mem _⟩, rfl⟩
      have e : q.1.1 = ambientPoint (fun m => padProd R₁ R 3 (j m)) m :=
        Total.toInf_injective ((congrArg (fun z => z.1.1) hq).trans
          (toInf_padProd hR 3 (j m) _).symm)
      exact e ▸ q.2.1
  refine ⟨τ.reindex g, ?_, ?_, ?_⟩
  · rw [← hI]
    rfl
  · rw [StrSimplex.graphInf_reindex, hG, hI]
  · change τ.M ∩ Prod.snd ⁻¹' boxFamily (fun i => (τ.I i).reindex (g i)) = _
    rw [hI, hτM]
    exact image_preimage_eq_range_inter.symm

/-- At the image of a local diffeomorphism a map that composed with it is an immersion, padded,
is an immersion, with the differentials of the bases of the source. -/
theorem of_comp_eventuallyEq {o₁ : Manifold.Orientation (𝓡∂ 3) M₁}
    {o : Manifold.Orientation (𝓡∂ 3) M} {T : M₁ → M} {x : M₁}
    (hT : IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ T x) (ho : o₁.PreservesAt o T x)
    {R₁ R : ℕ} (hR : R₁ ≤ R) {j₁ : M₁ → (Fin R₁ → ℝ) × (Fin 3 → ℝ)}
    (hj : ContMDiff (𝓡∂ 3) 𝓘(ℝ, (Fin R₁ → ℝ) × (Fin 3 → ℝ)) ∞ j₁)
    (hd : Function.Injective (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R₁ → ℝ) × (Fin 3 → ℝ)) j₁ x))
    {J : M → (Fin R → ℝ) × (Fin 3 → ℝ)} (he : (J ∘ T) =ᶠ[𝓝 x] padProd R₁ R 3 ∘ j₁) :
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) ∞ J (T x) ∧
      Function.Injective (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) J (T x)) ∧
      (∀ v, mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) J (T x)
          (mfderiv (𝓡∂ 3) (𝓡∂ 3) T x v) =
        padProd R₁ R 3 (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R₁ → ℝ) × (Fin 3 → ℝ)) j₁ x v)) ∧
      ∀ b₁ : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡∂ 3) x),
        b₁.orientation = o₁.toFun x →
        ∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡∂ 3) (T x)),
          b.orientation = o.toFun (T x) ∧ ∀ i, b i = mfderiv (𝓡∂ 3) (𝓡∂ 3) T x (b₁ i) := by
  have hJ : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) ∞ J (T x) :=
    Manifold.contMDiffAt_of_comp_isLocalDiffeomorphAt hT
      (((padProd R₁ R 3).contMDiff.comp hj).contMDiffAt.congr_of_eventuallyEq he)
  have hv : ∀ v, mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) J (T x)
      (mfderiv (𝓡∂ 3) (𝓡∂ 3) T x v) =
        padProd R₁ R 3 (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R₁ → ℝ) × (Fin 3 → ℝ)) j₁ x v) := fun v => by
    have h1 := DFunLike.congr_fun (mfderiv_comp x (hJ.mdifferentiableAt (by simp))
      (hT.mdifferentiableAt (by simp))) v
    refine h1.symm.trans ?_
    refine (DFunLike.congr_fun he.mfderiv_eq v).trans ?_
    exact mfderiv_padProd_comp R (hj.mdifferentiableAt (by simp)) v
  obtain ⟨A, hA, hor⟩ := ho
  refine ⟨hJ, fun v w h => ?_, hv, fun b₁ hb₁ => ⟨b₁.map A, ?_, fun i => ?_⟩⟩
  · obtain ⟨v', rfl⟩ := A.surjective v
    obtain ⟨w', rfl⟩ := A.surjective w
    refine congrArg A (hd (padProd_injective hR 3 ?_))
    rw [← hv, ← hv, ← hA, ← hA, h]
  · rw [Basis.orientation_map, hb₁, ← hor]
    change _ = _root_.Orientation.reindex ℝ _ (Equiv.refl (Fin _)) _
    rw [_root_.Orientation.reindex_refl]
    rfl
  · exact (hA _)

variable [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M]
  {o : Manifold.Orientation (𝓡∂ 3) M}
  {M₂ : Type} [TopologicalSpace M₂] [ChartedSpace (EuclideanHalfSpace 3) M₂]
  [IsManifold (𝓡∂ 3) ∞ M₂]

/-- The selection of the two intervals of a short edge in the last direction. -/
def seamSide (a : Fin 3) : ∀ i : Fin 3,
    Fin (((loopIndex 2 ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))) i).len + 1) →o
      Fin (seamSteps i + 1) :=
  fun i => (loopedMap (SimplexCategory.δ a) i).toOrderHom

/-- The boxes of the lower edge are below the upper end of the middle interval. -/
theorem mem_seamSide_two {c : Fin 3 → ℝ} (h0 : c 0 = 0) (h1 : c 1 = 0) (h4 : |c 2| < 4) :
    (c, ExtSimplex.vertex 0) ∈ boxFamily
      (fun i => (seamIntervals i).reindex (seamSide 2 i)) ↔ c 2 < 1 / 2 := by
  constructor
  · intro h
    exact (h 2).2
  · intro h i
    fin_cases i
    · exact ⟨show (-2 : ℝ) < c 0 by rw [h0]; norm_num, show c 0 < (2 : ℝ) by rw [h0]; norm_num⟩
    · exact ⟨show (-2 : ℝ) < c 1 by rw [h1]; norm_num, show c 1 < (2 : ℝ) by rw [h1]; norm_num⟩
    · exact ⟨show -4 - 1 < c 2 by linarith [(abs_lt.1 h4).1], h⟩

/-- The boxes of the upper edge are above the lower end of the middle interval. -/
theorem mem_seamSide_zero {c : Fin 3 → ℝ} (h0 : c 0 = 0) (h1 : c 1 = 0) (h4 : |c 2| < 4) :
    (c, ExtSimplex.vertex 0) ∈ boxFamily
      (fun i => (seamIntervals i).reindex (seamSide 0 i)) ↔ -(1 / 2) < c 2 := by
  constructor
  · intro h
    exact (h 2).1
  · intro h i
    fin_cases i
    · exact ⟨show (-2 : ℝ) < c 0 by rw [h0]; norm_num, show c 0 < (2 : ℝ) by rw [h0]; norm_num⟩
    · exact ⟨show (-2 : ℝ) < c 1 by rw [h1]; norm_num, show c 1 < (2 : ℝ) by rw [h1]; norm_num⟩
    · exact ⟨h, show c 2 < 4 + 1 by linarith [(abs_lt.1 h4).2]⟩

/-- **The glued seam simplex.** -/
theorem exists_gluedStrSimplex {o₁ : Manifold.Orientation (𝓡∂ 3) M₁}
    {o₂ : Manifold.Orientation (𝓡∂ 3) M₂} {R₁ R₂ : ℕ}
    {j₁ : M₁ → (Fin R₁ → ℝ) × (Fin 3 → ℝ)} {j₂ : M₂ → (Fin R₂ → ℝ) × (Fin 3 → ℝ)}
    (hj₁ : ContMDiff (𝓡∂ 3) 𝓘(ℝ, (Fin R₁ → ℝ) × (Fin 3 → ℝ)) ∞ j₁)
    (hj₂ : ContMDiff (𝓡∂ 3) 𝓘(ℝ, (Fin R₂ → ℝ) × (Fin 3 → ℝ)) ∞ j₂)
    (hi₁ : Function.Injective j₁) (hi₂ : Function.Injective j₂)
    (hd₁ : ∀ x, Function.Injective (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R₁ → ℝ) × (Fin 3 → ℝ)) j₁ x))
    (hd₂ : ∀ x, Function.Injective (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R₂ → ℝ) × (Fin 3 → ℝ)) j₂ x))
    (hc₁ : ∀ x, (j₁ x).2 0 = 0 ∧ (j₁ x).2 1 = 0 ∧ |(j₁ x).2 2| < 4)
    (hc₂ : ∀ x, (j₂ x).2 0 = 0 ∧ (j₂ x).2 1 = 0 ∧ |(j₂ x).2 2| < 4)
    (hr₁ : ∀ x, |(j₁ x).2 2| ≤ 1 / 2 → ∃ v,
      (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R₁ → ℝ) × (Fin 3 → ℝ)) j₁ x v).2 2 ≠ 0)
    (hr₂ : ∀ x, |(j₂ x).2 2| ≤ 1 / 2 → ∃ v,
      (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R₂ → ℝ) × (Fin 3 → ℝ)) j₂ x v).2 2 ≠ 0)
    (σ₁ : StrSimplex (EuclideanSpace ℝ (Fin 3)) E R₁ 3 3 seamSteps 0)
    (σ₂ : StrSimplex (EuclideanSpace ℝ (Fin 3)) E R₂ 3 3 seamSteps 0)
    (hI₁ : σ₁.I = seamIntervals) (hI₂ : σ₂.I = seamIntervals)
    (hM₁ : σ₁.M = range (ambientPoint j₁)) (hM₂ : σ₂.M = range (ambientPoint j₂))
    (hp₁ : ∀ m, ∃ (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ
        (TangentSpace (𝓡∂ 3) m)) (q : Q), b.orientation = o₁.toFun m ∧
      ∀ i, (((ambientPoint j₁ m).toInf, extendZeroProd R₁ 3
          (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R₁ → ℝ) × (Fin 3 → ℝ)) j₁ m (b i))),
          (⟨(φ q).proj, (φ q).basis (Fin.cast finrank_euclideanSpace_fin i)⟩ :
            TotalSpace (EuclideanSpace ℝ (Fin 3)) E)) ∈ σ₁.graphInf)
    (hp₂ : ∀ m, ∃ (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ
        (TangentSpace (𝓡∂ 3) m)) (q : Q), b.orientation = o₂.toFun m ∧
      ∀ i, (((ambientPoint j₂ m).toInf, extendZeroProd R₂ 3
          (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R₂ → ℝ) × (Fin 3 → ℝ)) j₂ m (b i))),
          (⟨(φ q).proj, (φ q).basis (Fin.cast finrank_euclideanSpace_fin i)⟩ :
            TotalSpace (EuclideanSpace ℝ (Fin 3)) E)) ∈ σ₂.graphInf)
    {S : M₁ → M} {T : M₂ → M}
    (hS : ∀ x, (j₁ x).2 2 < 1 / 2 →
      IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ S x ∧ o₁.PreservesAt o S x)
    (hT : ∀ y, -(1 / 2) < (j₂ y).2 2 →
      IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ T y ∧ o₂.PreservesAt o T y)
    (hSi : InjOn S {x | (j₁ x).2 2 < 1 / 2}) (hTi : InjOn T {y | -(1 / 2) < (j₂ y).2 2})
    (hcov : ∀ z, (∃ x, (j₁ x).2 2 < 1 / 2 ∧ S x = z) ∨
      ∃ y, -(1 / 2) < (j₂ y).2 2 ∧ T y = z)
    (hiff : ∀ x y, (j₁ x).2 2 < 1 / 2 → -(1 / 2) < (j₂ y).2 2 →
      (S x = T y ↔ extendZeroProd R₁ 3 (j₁ x) = extendZeroProd R₂ 3 (j₂ y)))
    (hband : σ₁.graphInf ∩ {z | |z.1.1.2.1 2| < 1 / 2} =
      σ₂.graphInf ∩ {z | |z.1.1.2.1 2| < 1 / 2}) :
    ∃ (R : ℕ) (j : M → (Fin R → ℝ) × (Fin 3 → ℝ))
      (σ : StrSimplex (EuclideanSpace ℝ (Fin 3)) E R 3 3 seamSteps 0),
      ContMDiff (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) ∞ j ∧ Function.Injective j ∧
      (∀ x, Function.Injective (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) j x)) ∧
      (∀ x, (j x).2 0 = 0 ∧ (j x).2 1 = 0 ∧ |(j x).2 2| < 4) ∧
      σ.I = seamIntervals ∧ σ.M = range (ambientPoint j) ∧
      (∀ m, ∃ (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ
          (TangentSpace (𝓡∂ 3) m)) (q : Q), b.orientation = o.toFun m ∧
        ∀ i, (((ambientPoint j m).toInf, extendZeroProd R 3
            (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) j m (b i))),
            (⟨(φ q).proj, (φ q).basis (Fin.cast finrank_euclideanSpace_fin i)⟩ :
              TotalSpace (EuclideanSpace ℝ (Fin 3)) E)) ∈ σ.graphInf) ∧
      σ.graphInf ∩ {z | z.1.1.2.1 2 < 1 / 2} = σ₁.graphInf ∩ {z | z.1.1.2.1 2 < 1 / 2} ∧
      σ.graphInf ∩ {z | -(1 / 2) < z.1.1.2.1 2} =
        σ₂.graphInf ∩ {z | -(1 / 2) < z.1.1.2.1 2} := by
  classical
  set R := max R₁ R₂
  have hR₁ : R₁ ≤ R := le_max_left _ _
  have hR₂ : R₂ ≤ R := le_max_right _ _
  -- the embedding
  let J : M → (Fin R → ℝ) × (Fin 3 → ℝ) := fun z =>
    if h : ∃ x, (j₁ x).2 2 < 1 / 2 ∧ S x = z then padProd R₁ R 3 (j₁ h.choose)
    else padProd R₂ R 3 (j₂ ((hcov z).resolve_left h).choose)
  have hJS : ∀ x, (j₁ x).2 2 < 1 / 2 → J (S x) = padProd R₁ R 3 (j₁ x) := fun x hx => by
    have h : ∃ x', (j₁ x').2 2 < 1 / 2 ∧ S x' = S x := ⟨x, hx, rfl⟩
    simp only [J, dif_pos h, hSi h.choose_spec.1 hx h.choose_spec.2]
  have hJT : ∀ y, -(1 / 2) < (j₂ y).2 2 → J (T y) = padProd R₂ R 3 (j₂ y) := fun y hy => by
    by_cases h : ∃ x, (j₁ x).2 2 < 1 / 2 ∧ S x = T y
    · obtain ⟨x, hx, hxy⟩ := h
      rw [← hxy, hJS x hx]
      refine extendZeroProd_injective R 3 ?_
      rw [extendZeroProd_padProd hR₁, extendZeroProd_padProd hR₂]
      exact (hiff x y hx hy).1 hxy
    · simp only [J, dif_neg h]
      obtain ⟨hy', hyy⟩ := ((hcov (T y)).resolve_left h).choose_spec
      rw [hTi hy' hy hyy]
  have hSe : ∀ x, (j₁ x).2 2 < 1 / 2 → (J ∘ S) =ᶠ[𝓝 x] padProd R₁ R 3 ∘ j₁ := fun x hx => by
    filter_upwards [(isOpen_lt (((continuous_apply 2).comp continuous_snd).comp hj₁.continuous)
      continuous_const).mem_nhds hx] with x' hx'
    exact hJS x' hx'
  have hTe : ∀ y, -(1 / 2) < (j₂ y).2 2 → (J ∘ T) =ᶠ[𝓝 y] padProd R₂ R 3 ∘ j₂ := fun y hy => by
    filter_upwards [(isOpen_lt continuous_const
      (((continuous_apply 2).comp continuous_snd).comp hj₂.continuous)).mem_nhds hy] with y' hy'
    exact hJT y' hy'
  have hS' := fun x (hx : (j₁ x).2 2 < 1 / 2) =>
    of_comp_eventuallyEq (hS x hx).1 (hS x hx).2 hR₁ hj₁ (hd₁ x) (hSe x hx)
  have hT' := fun y (hy : -(1 / 2) < (j₂ y).2 2) =>
    of_comp_eventuallyEq (hT y hy).1 (hT y hy).2 hR₂ hj₂ (hd₂ y) (hTe y hy)
  have hJ : ContMDiff (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) ∞ J := fun z => by
    rcases hcov z with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    exacts [(hS' x hx).1, (hT' y hy).1]
  have hJd : ∀ z, Function.Injective (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) J z) :=
    fun z => by
      rcases hcov z with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
      exacts [(hS' x hx).2.1, (hT' y hy).2.1]
  have hJc : ∀ z, (J z).2 0 = 0 ∧ (J z).2 1 = 0 ∧ |(J z).2 2| < 4 := fun z => by
    rcases hcov z with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · rw [hJS x hx]
      exact hc₁ x
    · rw [hJT y hy]
      exact hc₂ y
  have hmix : ∀ x y, (j₁ x).2 2 < 1 / 2 → -(1 / 2) < (j₂ y).2 2 →
      J (S x) = J (T y) → S x = T y := fun x y hx hy he => (hiff x y hx hy).2 (by
    rw [← extendZeroProd_padProd hR₁ 3 (j₁ x), ← extendZeroProd_padProd hR₂ 3 (j₂ y),
      ← hJS x hx, ← hJT y hy, he])
  have hJi : Function.Injective J := fun z z' he => by
    rcases hcov z with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩ <;>
      rcases hcov z' with ⟨x', hx', rfl⟩ | ⟨y', hy', rfl⟩
    · rw [hJS x hx, hJS x' hx'] at he
      rw [hi₁ (padProd_injective hR₁ 3 he)]
    · exact hmix x y' hx hy' he
    · exact (hmix x' y hx' hy he.symm).symm
    · rw [hJT y hy, hJT y' hy'] at he
      rw [hi₂ (padProd_injective hR₂ 3 he)]
  -- the bordism
  have hreg : ∀ z, |(J z).2 2| ≤ 1 / 2 → ∃ v,
      (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) J z v).2 2 ≠ 0 := fun z hz => by
    rcases hcov z with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · rw [hJS x hx] at hz
      obtain ⟨v, hv⟩ := hr₁ x hz
      exact ⟨mfderiv (𝓡∂ 3) (𝓡∂ 3) S x v, by rw [(hS' x hx).2.2.1 v]; exact hv⟩
    · rw [hJT y hy] at hz
      obtain ⟨v, hv⟩ := hr₂ y hz
      exact ⟨mfderiv (𝓡∂ 3) (𝓡∂ 3) T y v, by rw [(hT' y hy).2.2.1 v]; exact hv⟩
  obtain ⟨τ, hτI, hτM⟩ := exists_pBordSimplex_range_of_cuts hJ hJi hJd (K := seamSteps)
    seamIntervals (fun z i => by
      obtain ⟨h0, h1, h4⟩ := hJc z
      fin_cases i
      · exact ⟨show (-2 : ℝ) < (J z).2 0 by rw [h0]; norm_num,
          show (J z).2 0 < (2 : ℝ) by rw [h0]; norm_num⟩
      · exact ⟨show (-2 : ℝ) < (J z).2 1 by rw [h1]; norm_num,
          show (J z).2 1 < (2 : ℝ) by rw [h1]; norm_num⟩
      · exact ⟨show -4 - 1 < (J z).2 2 by linarith [(abs_lt.1 h4).1],
          show (J z).2 2 < 4 + 1 by linarith [(abs_lt.1 h4).2]⟩)
    (fun z i s ha hb w => by
      obtain ⟨h0, h1, h4⟩ := hJc z
      fin_cases i
      · fin_cases s
        · exact absurd (h0 ▸ show (J z).2 0 ≤ -1 from hb) (by norm_num)
        · exact absurd (h0 ▸ show (1 : ℝ) ≤ (J z).2 0 from ha) (by norm_num)
      · fin_cases s
        · exact absurd (h1 ▸ show (J z).2 1 ≤ -1 from hb) (by norm_num)
        · exact absurd (h1 ▸ show (1 : ℝ) ≤ (J z).2 1 from ha) (by norm_num)
      · fin_cases s
        · exact absurd (show (J z).2 2 ≤ -4 from hb) (by linarith [(abs_lt.1 h4).1])
        · obtain ⟨v, hv⟩ := hreg z (abs_le.2 ⟨ha, hb⟩)
          refine ⟨(w 2 / (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) J z v).2 2) • v,
            fun i' hi' => ?_⟩
          obtain rfl : i' = 2 := le_antisymm (Fin.le_last i') hi'
          rw [map_smul]
          exact div_mul_cancel₀ (w 2) hv
        · exact absurd (show (4 : ℝ) ≤ (J z).2 2 from ha) (by linarith [(abs_lt.1 h4).2]))
  -- the two parts
  obtain ⟨u₁, hu₁I, hu₁G, hu₁M⟩ := exists_padded_part hR₁ σ₁ hM₁ (seamSide 2)
  obtain ⟨u₂, hu₂I, hu₂G, hu₂M⟩ := exists_padded_part hR₂ σ₂ hM₂ (seamSide 0)
  rw [hI₁] at hu₁I hu₁G hu₁M
  rw [hI₂] at hu₂I hu₂G hu₂M
  have hb₁ : {m | ((j₁ m).2, ExtSimplex.vertex 0) ∈
      boxFamily fun i => (seamIntervals i).reindex (seamSide 2 i)} = {m | (j₁ m).2 2 < 1 / 2} :=
    ext fun m => mem_seamSide_two (hc₁ m).1 (hc₁ m).2.1 (hc₁ m).2.2
  have hb₂ : {m | ((j₂ m).2, ExtSimplex.vertex 0) ∈
      boxFamily fun i => (seamIntervals i).reindex (seamSide 0 i)} =
        {m | -(1 / 2) < (j₂ m).2 2} :=
    ext fun m => mem_seamSide_zero (hc₂ m).1 (hc₂ m).2.1 (hc₂ m).2.2
  rw [hb₁] at hu₁M
  rw [hb₂] at hu₂M
  let u : Bool → StrSimplex (EuclideanSpace ℝ (Fin 3)) E R 3 3
      (fun i => ((loopIndex 2 ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))) i).len) 0 :=
    fun b => cond b u₁ u₂
  have hpt₁ : ∀ x, (j₁ x).2 2 < 1 / 2 →
      ambientPoint (fun m => padProd R₁ R 3 (j₁ m)) x = ambientPoint J (S x) := fun x hx => by
    simp only [ambientPoint, hJS x hx]
  have hpt₂ : ∀ y, -(1 / 2) < (j₂ y).2 2 →
      ambientPoint (fun m => padProd R₂ R 3 (j₂ m)) y = ambientPoint J (T y) := fun y hy => by
    simp only [ambientPoint, hJT y hy]
  have hcoord : ∀ {K : Fin 3 → ℕ} (ρ : StrSimplex (EuclideanSpace ℝ (Fin 3)) E R 3 3 K 0) {N : Type}
      {jN : N → (Fin R → ℝ) × (Fin 3 → ℝ)} {s : Set N}, ρ.M = ambientPoint jN '' s →
      ∀ z ∈ ρ.graphInf, ∃ m ∈ s, z.1.1.2 = ((jN m).2, ExtSimplex.vertex 0) :=
    fun ρ _ _ _ h z hz => by
      obtain ⟨q, rfl⟩ := hz
      obtain ⟨m, hm, hq⟩ := h.le q.2.1
      exact ⟨m, hm, (congrArg Prod.snd hq).symm⟩
  obtain ⟨σ, hσI, hσG⟩ := exists_strSimplex_of_cover τ u (fun b => by
      cases b
      · change u₂.M = τ.M ∩ Prod.snd ⁻¹' boxFamily u₂.I
        rw [hu₂M, hτM, hu₂I]
        ext p
        constructor
        · rintro ⟨y, hy, rfl⟩
          refine ⟨⟨T y, (hpt₂ y hy).symm⟩, ?_⟩
          exact (mem_seamSide_zero (hc₂ y).1 (hc₂ y).2.1 (hc₂ y).2.2).2 hy
        · rintro ⟨⟨z, rfl⟩, hz⟩
          have hlow : -(1 / 2) < (J z).2 2 :=
            (mem_seamSide_zero (hJc z).1 (hJc z).2.1 (hJc z).2.2).1 hz
          rcases hcov z with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
          · rw [hJS x hx] at hlow
            have hlow' : -(1 / 2) < (j₁ x).2 2 := hlow
            -- a point of the band
            obtain ⟨w, hwG, hwx⟩ : ∃ w ∈ σ₂.graphInf, w.1.1 = (ambientPoint j₁ x).toInf := by
              have hm : ambientPoint j₁ x ∈ σ₁.M := hM₁.ge (mem_range_self x)
              refine ⟨_, (hband.le ⟨⟨⟨(ambientPoint j₁ x, 0), hm, Submodule.zero_mem _⟩, rfl⟩,
                abs_lt.2 ⟨hlow', hx⟩⟩).1, rfl⟩
            obtain ⟨y, -, hy⟩ := exists_of_mem_graphInf (s := univ)
              (hM₂.trans image_univ.symm) hwG
            have he : (ambientPoint j₁ x).toInf = (ambientPoint j₂ y).toInf := hwx.symm.trans hy
            have he2 : (j₁ x).2 = (j₂ y).2 := congrArg (fun p => p.2.1) he
            have hy' : -(1 / 2) < (j₂ y).2 2 := he2 ▸ hlow'
            have hxy : S x = T y := (hiff x y hx hy').2
              (Prod.ext (congrArg (fun p => p.1) he) he2)
            exact ⟨y, hy', (hpt₂ y hy').trans (congrArg (ambientPoint J) hxy).symm⟩
          · exact ⟨y, hy, hpt₂ y hy⟩
      · change u₁.M = τ.M ∩ Prod.snd ⁻¹' boxFamily u₁.I
        rw [hu₁M, hτM, hu₁I]
        ext p
        constructor
        · rintro ⟨x, hx, rfl⟩
          refine ⟨⟨S x, (hpt₁ x hx).symm⟩, ?_⟩
          exact (mem_seamSide_two (hc₁ x).1 (hc₁ x).2.1 (hc₁ x).2.2).2 hx
        · rintro ⟨⟨z, rfl⟩, hz⟩
          have hhigh : (J z).2 2 < 1 / 2 :=
            (mem_seamSide_two (hJc z).1 (hJc z).2.1 (hJc z).2.2).1 hz
          rcases hcov z with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
          · exact ⟨x, hx, hpt₁ x hx⟩
          · rw [hJT y hy] at hhigh
            have hhigh' : (j₂ y).2 2 < 1 / 2 := hhigh
            obtain ⟨w, hwG, hwy⟩ : ∃ w ∈ σ₁.graphInf, w.1.1 = (ambientPoint j₂ y).toInf := by
              have hm : ambientPoint j₂ y ∈ σ₂.M := hM₂.ge (mem_range_self y)
              refine ⟨_, (hband.ge ⟨⟨⟨(ambientPoint j₂ y, 0), hm, Submodule.zero_mem _⟩, rfl⟩,
                abs_lt.2 ⟨hy, hhigh'⟩⟩).1, rfl⟩
            obtain ⟨x, -, hx⟩ := exists_of_mem_graphInf (s := univ)
              (hM₁.trans image_univ.symm) hwG
            have he : (ambientPoint j₁ x).toInf = (ambientPoint j₂ y).toInf := hx.symm.trans hwy
            have he2 : (j₁ x).2 = (j₂ y).2 := congrArg (fun p => p.2.1) he
            have hx' : (j₁ x).2 2 < 1 / 2 := he2 ▸ hhigh'
            have hxy : S x = T y := (hiff x y hx' hy).2
              (Prod.ext (congrArg (fun p => p.1) he) he2)
            exact ⟨x, hx', (hpt₁ x hx').trans (congrArg (ambientPoint J) hxy)⟩)
    (by
      rw [hτM]
      rintro _ ⟨z, rfl⟩
      refine mem_iUnion.2 ?_
      rcases hcov z with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
      · exact ⟨true, hu₁M.ge ⟨x, hx, hpt₁ x hx⟩⟩
      · exact ⟨false, hu₂M.ge ⟨y, hy, hpt₂ y hy⟩⟩)
    (fun b c => by
      rintro z ⟨hz, hzb⟩
      cases b <;> cases c
      · exact hz
      · obtain ⟨y, hy, hzy⟩ := hcoord u₂ hu₂M z hz
        change z.1.1.2 ∈ boxFamily u₁.I at hzb
        rw [hu₁I] at hzb
        refine hu₁G.ge ⟨(hband.ge ⟨(hu₂G.le hz).1, ?_⟩).1, hzb⟩
        exact abs_lt.2 ⟨(congrArg (fun p => p.1 2) hzy).symm ▸ hy, (hzb 2).2⟩
      · obtain ⟨x, hx, hzx⟩ := hcoord u₁ hu₁M z hz
        change z.1.1.2 ∈ boxFamily u₂.I at hzb
        rw [hu₂I] at hzb
        refine hu₂G.ge ⟨(hband.le ⟨(hu₁G.le hz).1, ?_⟩).1, hzb⟩
        exact abs_lt.2 ⟨(hzb 2).1, (congrArg (fun p => p.1 2) hzx).symm ▸ hx⟩
      · exact hz)
  have hU : σ.graphInf = u₁.graphInf ∪ u₂.graphInf := by
    rw [hσG]
    ext z
    simp [u, or_comm]
  have hin₁ : ∀ z ∈ σ₁.graphInf, z.1.1.2.1 2 < 1 / 2 → z ∈ u₁.graphInf := fun z hz hlt => by
    refine hu₁G.ge ⟨hz, ?_⟩
    obtain ⟨m, -, hm⟩ := exists_of_mem_graphInf (s := univ) (hM₁.trans image_univ.symm) hz
    have hm2 : z.1.1.2 = ((j₁ m).2, ExtSimplex.vertex 0) := congrArg Prod.snd hm
    change z.1.1.2 ∈ boxFamily (fun i => (seamIntervals i).reindex (seamSide 2 i))
    rw [hm2] at hlt ⊢
    exact (mem_seamSide_two (hc₁ m).1 (hc₁ m).2.1 (hc₁ m).2.2).2 hlt
  have hin₂ : ∀ z ∈ σ₂.graphInf, -(1 / 2) < z.1.1.2.1 2 → z ∈ u₂.graphInf := fun z hz hlt => by
    refine hu₂G.ge ⟨hz, ?_⟩
    obtain ⟨m, -, hm⟩ := exists_of_mem_graphInf (s := univ) (hM₂.trans image_univ.symm) hz
    have hm2 : z.1.1.2 = ((j₂ m).2, ExtSimplex.vertex 0) := congrArg Prod.snd hm
    change z.1.1.2 ∈ boxFamily (fun i => (seamIntervals i).reindex (seamSide 0 i))
    rw [hm2] at hlt ⊢
    exact (mem_seamSide_zero (hc₂ m).1 (hc₂ m).2.1 (hc₂ m).2.2).2 hlt
  refine ⟨R, J, σ, hJ, hJi, hJd, hJc, hσI.trans hτI, ?_, fun z => ?_, ?_, ?_⟩
  · refine subset_antisymm (fun p hp => ?_) ?_
    · have hpG : ((p.toInf, (extendZero R (0 : Fin R → ℝ), (0 : Fin 3 → ℝ))),
          σ.total ⟨(p, 0), hp, Submodule.zero_mem _⟩) ∈ u₁.graphInf ∪ u₂.graphInf :=
        hU.le ⟨⟨(p, 0), hp, Submodule.zero_mem _⟩, rfl⟩
      rcases hpG with ⟨q, hq⟩ | ⟨q, hq⟩
      · have e : q.1.1 = p := Total.toInf_injective (congrArg (fun z => z.1.1) hq)
        obtain ⟨x, hx, hxe⟩ := hu₁M.le q.2.1
        exact ⟨S x, ((hpt₁ x hx).symm.trans hxe).trans e⟩
      · have e : q.1.1 = p := Total.toInf_injective (congrArg (fun z => z.1.1) hq)
        obtain ⟨y, hy, hye⟩ := hu₂M.le q.2.1
        exact ⟨T y, ((hpt₂ y hy).symm.trans hye).trans e⟩
    · rintro _ ⟨z, rfl⟩
      rcases hcov z with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
      · exact M_eq_of_graphInf_eq (subset_union_left.trans hU.ge) (hu₁M.ge ⟨x, hx, hpt₁ x hx⟩)
      · exact M_eq_of_graphInf_eq (subset_union_right.trans hU.ge) (hu₂M.ge ⟨y, hy, hpt₂ y hy⟩)
  · rcases hcov z with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · obtain ⟨b₁, q, hb₁, hq⟩ := hp₁ x
      obtain ⟨b, hb, hbi⟩ := (hS' x hx).2.2.2 b₁ hb₁
      refine ⟨b, q, hb, fun i => hU.ge (Or.inl ?_)⟩
      rw [hbi, (hS' x hx).2.2.1, ← hpt₁ x hx]
      erw [extendZeroProd_padProd hR₁]
      rw [show (ambientPoint (fun m => padProd R₁ R 3 (j₁ m)) x).toInf =
        (ambientPoint j₁ x).toInf from toInf_padProd hR₁ 3 (j₁ x) _]
      exact hin₁ _ (hq i) hx
    · obtain ⟨b₂, q, hb₂, hq⟩ := hp₂ y
      obtain ⟨b, hb, hbi⟩ := (hT' y hy).2.2.2 b₂ hb₂
      refine ⟨b, q, hb, fun i => hU.ge (Or.inr ?_)⟩
      rw [hbi, (hT' y hy).2.2.1, ← hpt₂ y hy]
      erw [extendZeroProd_padProd hR₂]
      rw [show (ambientPoint (fun m => padProd R₂ R 3 (j₂ m)) y).toInf =
        (ambientPoint j₂ y).toInf from toInf_padProd hR₂ 3 (j₂ y) _]
      exact hin₂ _ (hq i) hy
  · ext z
    constructor
    · rintro ⟨hz, hlt⟩
      rcases hU.le hz with h | h
      · exact ⟨(hu₁G.le h).1, hlt⟩
      · obtain ⟨h2, hbox⟩ := hu₂G.le h
        exact hband.ge ⟨h2, abs_lt.2 ⟨(hbox 2).1, hlt⟩⟩ |>.imp_right fun _ => hlt
    · exact fun ⟨hz, hlt⟩ => ⟨hU.ge (Or.inl (hin₁ z hz hlt)), hlt⟩
  · ext z
    constructor
    · rintro ⟨hz, hlt⟩
      rcases hU.le hz with h | h
      · obtain ⟨h1, hbox⟩ := hu₁G.le h
        exact hband.le ⟨h1, abs_lt.2 ⟨hlt, (hbox 2).2⟩⟩ |>.imp_right fun _ => hlt
      · exact ⟨(hu₂G.le h).1, hlt⟩
    · exact fun ⟨hz, hlt⟩ => ⟨hU.ge (Or.inr (hin₂ z hz hlt)), hlt⟩

end FusionFieldTheory
