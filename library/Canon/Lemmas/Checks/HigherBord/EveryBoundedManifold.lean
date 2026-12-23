import Canon.Bordism.Higher.BoundedManifold
import Canon.Lemmas.Checks.HigherBord.ClosedDouble
import Canon.Lemmas.FusionFieldTheory.Closed.Manifold

/-!
# Every compact oriented manifold with boundary is a bordism with coloured boundary

For every classifying pair of the inclusion of `SO(n)` in `O(n)` and every compact oriented
`n`-manifold with boundary, some bordism with coloured boundary is that manifold: one half of its
double, a closed manifold on which the structure is constructed.

## Main results

* `Checks.BoundedManifold.exists_isOrientedManifold`
-/

open CategoryTheory Opposite Bundle Module Set HigherBord Simplicial
open scoped Manifold ContDiff

namespace Checks.BoundedManifold

section

variable {m : ℕ} {X Q : Type} [TopologicalSpace X] [TopologicalSpace Q]
  [MulAction (Matrix.rotationGroup (m + 1)) Q] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin (m + 1))) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin (m + 1))) E]
  [VectorBundle ℝ (EuclideanSpace ℝ (Fin (m + 1))) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (m + 1))) E]
  {pr : Q → X} {φ : Q → (orthonormalFrameBundle (m + 1) E).TotalSpace}
  {W : Type} [TopologicalSpace W] [T2Space W] [SecondCountableTopology W]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) W] [IsManifold (𝓡∂ (m + 1)) ∞ W] [CompactSpace W]

/-- The statement below for the dimension `m + 1`. -/
private theorem exists_isOrientedManifold_succ
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion (m + 1) :
      Matrix.rotationGroup (m + 1) →* Matrix.orthogonalGroup (Fin (m + 1)) ℝ) pr φ)
    (o : Manifold.Orientation (𝓡∂ (m + 1)) W) :
    ∃ p : (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin (m + 1))) E (m + 1) (m + 1)).obj
        (1 : ℕ)).obj (op fun _ : Fin (m + 1) => SimplexCategory.mk 1)) _⦋0⦌,
      PBordStrBdryGamma.IsOrientedManifold pr φ p W o := by
  obtain ⟨N, i, h, hi, hii, hio, hh, hri, hbd, hdh⟩ := exists_closed_half o
  obtain ⟨r, e, he, hemb, hde⟩ := exists_embedding_euclidean_of_compact (I := 𝓡∂ (m + 1))
    (M := N.carrier)
  -- the embedding of the double, with the height as first coordinate
  let Λ : ℝ × EuclideanSpace ℝ (Fin r) →L[ℝ] (Fin (r + 1) → ℝ) × (Fin (m + 1) → ℝ) :=
    (ContinuousLinearMap.pi (Fin.cons (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin r)))
      fun k => (EuclideanSpace.proj k).comp
        (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin r))))).prod 0
  have hΛ : Function.Injective Λ := fun a b hab => by
    refine Prod.ext (congrFun (congrArg Prod.fst hab) 0) ?_
    ext k
    exact congrFun (congrArg Prod.fst hab) k.succ
  let g : N.carrier → ℝ × EuclideanSpace ℝ (Fin r) := fun x => (h x, e x)
  have hg : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin r)) ∞ g := hh.prodMk_space he
  let j : N.carrier → (Fin (r + 1) → ℝ) × (Fin (m + 1) → ℝ) := fun x => Λ (g x)
  have hj : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, (Fin (r + 1) → ℝ) × (Fin (m + 1) → ℝ)) ∞ j :=
    Λ.contMDiff.comp hg
  -- a linear function of the embedding has the expected differential
  have hL : ∀ {F F' : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F']
      [NormedSpace ℝ F'] (L : F →L[ℝ] F') {u : N.carrier → F}
      (_ : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, F) ∞ u) (x : N.carrier) (v : TangentSpace (𝓡∂ (m + 1)) x),
      mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, F') (fun x => L (u x)) x v =
        L (mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, F) u x v) := by
    intro F F' _ _ _ _ L u hu x v
    change mfderiv (𝓡∂ (m + 1)) _ (L ∘ u) x v = _
    rw [mfderiv_comp x L.differentiableAt.mdifferentiableAt (hu.mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv, L.fderiv]
    rfl
  have hinj : Function.Injective j := fun x y hxy => hemb.injective (congrArg Prod.snd (hΛ hxy))
  have hd : ∀ x, Function.Injective
      (mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, (Fin (r + 1) → ℝ) × (Fin (m + 1) → ℝ)) j x) := by
    intro x v w hvw
    refine hde x ?_
    have h1 := hL (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin r))) hg x
    refine (h1 v).trans (Eq.trans ?_ (h1 w).symm)
    exact congrArg Prod.snd (hΛ (((hL Λ hg x v).symm.trans hvw).trans (hL Λ hg x w)))
  have hd0 : ∀ x v, (mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, (Fin (r + 1) → ℝ) × (Fin (m + 1) → ℝ)) j x v).1 0 =
      mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) h x v := fun x v =>
    (congrArg (fun u : (Fin (r + 1) → ℝ) × (Fin (m + 1) → ℝ) => u.1 0) (hL Λ hg x v)).trans
      (hL (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin r))) hg x v).symm
  -- the structured bordism on the double
  have hbtw : ∀ x k, (aroundZero (n := m + 1) k).b 0 (ExtSimplex.vertex 0) < (j x).2 k ∧
      (j x).2 k < (aroundZero (n := m + 1) k).a 1 (ExtSimplex.vertex 0) := fun x k => by
    simp [j, Λ, aroundZero, IntSimplex.constPair]
  have hcut : ∀ x k t, (aroundZero (n := m + 1) k).a t (ExtSimplex.vertex 0) ≤ (j x).2 k →
      ¬(j x).2 k ≤ (aroundZero (n := m + 1) k).b t (ExtSimplex.vertex 0) := by
    intro x k t h1 h2
    fin_cases t
    · exact not_le.2 (hbtw x k).1 h2
    · exact not_le.2 (hbtw x k).2 h1
  obtain ⟨τ, hτI, hτM⟩ := FusionFieldTheory.exists_pBordSimplex_range_of_cuts hj hinj hd aroundZero
    (fun x k => ⟨((aroundZero k).lt 0 _).trans (hbtw x k).1,
      (hbtw x k).2.trans ((aroundZero k).lt (Fin.last 1) _)⟩)
    fun x k t h1 h2 => absurd h2 (hcut x k t h1)
  obtain ⟨σ, hσI, hσM, hσ⟩ :=
    FusionFieldTheory.exists_strSimplex_range hφ N.orientation hj hinj hd τ hτM
  -- the half where the height is not negative
  have h0 : ∀ u : Fin (r + 1) → ℝ, extendZero (r + 1) u 0 = u 0 := fun u => dif_pos (Nat.succ_pos r)
  have hpt : ∀ z ∈ σ.graphInf, ∃ x,
      Total.toInf ((j x).1, (j x).2, ExtSimplex.vertex 0) = z.1.1 := fun z hz =>
    hσM.subset ⟨z, hz, rfl⟩
  have htr : GraphInf.IsTransverse τ.I σ.graphInf := by
    refine ⟨fun z hz hz0 => ?_, fun k t z hz _ h1 h2 => ?_⟩
    · obtain ⟨x, hx⟩ := hpt z hz
      have hx0 : h x = 0 := by
        rw [← hx] at hz0
        exact (h0 (j x).1).symm.trans hz0
      obtain ⟨b, q, -, hb⟩ := hσ x
      obtain ⟨k, hk⟩ : ∃ k, mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) h x (b k) ≠ 0 := by
        by_contra! hall
        exact hdh x hx0 (ContinuousLinearMap.coe_injective (b.ext hall))
      exact ⟨_, hb k, hx, fun h1 => hk ((hd0 x (b k)).symm.trans ((h0 _).symm.trans h1))⟩
    · obtain ⟨x, hx⟩ := hpt z hz
      rw [← hx, hτI] at h1 h2
      exact (hcut x k t h1 h2).elim
  have hji : ∀ w v, mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, (Fin (r + 1) → ℝ) × (Fin (m + 1) → ℝ)) (j ∘ i) w v =
      mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, (Fin (r + 1) → ℝ) × (Fin (m + 1) → ℝ)) j (i w)
        (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) i w v) := fun w v => by
    rw [mfderiv_comp w (hj.mdifferentiableAt (by simp)) (hi.mdifferentiableAt (by simp))]
    rfl
  let q : StableStrTuple (EuclideanSpace ℝ (Fin (m + 1))) E (m + 1) (m + 1) 1 (fun _ => 1) 0 :=
    ⟨(τ.I, fun _ => σ.graphInf), ⟨r + 1, fun _ => ⟨σ, hσI, rfl⟩⟩,
      fun β β' hβ => absurd (Subsingleton.elim (α := Fin 1) β β') hβ⟩
  refine ⟨⟨(τ.I, fun _ => σ.graphInf ∩ GraphInf.halfSpace _ E (m + 1) 0), q, rfl, fun _ => htr,
    fun _ => rfl⟩, hφ, r + 1, j ∘ i, hj.comp hi, hinj.comp hii, ?_, ?_, fun w => ?_,
    fun w k => ?_, fun w => ?_⟩
  · intro w v v' hvv'
    obtain ⟨A, hA, -⟩ := hio w
    refine A.injective ((hA v).trans ((hd (i w) ?_).trans (hA v').symm))
    exact (hji w v).symm.trans (hvv'.trans (hji w v'))
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, ⟨hz, hz0⟩, rfl⟩
      obtain ⟨x, hx⟩ := hpt z hz
      obtain ⟨w, rfl⟩ : x ∈ range i := by
        rw [hri]
        change 0 ≤ z.1.1.1 0 at hz0
        rw [← hx] at hz0
        exact hz0.trans_eq (h0 (j x).1)
      exact ⟨w, hx⟩
    · rintro _ ⟨w, rfl⟩
      obtain ⟨z, hz, hzw⟩ := hσM.superset ⟨i w, rfl⟩
      refine ⟨z, ⟨hz, ?_⟩, hzw⟩
      change 0 ≤ z.1.1.1 0
      have hw : 0 ≤ h (i w) := hri.subset (mem_range_self w)
      exact hw.trans_eq ((h0 (j (i w)).1).symm.trans
        (congrArg (fun y : TotalInf (m + 1) 0 => y.1 0) hzw).symm)
  · rw [hbd w]
    exact (congrArg (· = 0) (h0 (j (i w)).1)).symm.to_iff
  · change (τ.I k).b 0 _ < _ ∧ _ < (τ.I k).a 1 _
    rw [hτI]
    exact hbtw (i w) k
  · obtain ⟨b, u, hb, hbu⟩ := hσ (i w)
    obtain ⟨A, hA, hAo⟩ := hio w
    refine ⟨b.map A.symm, u, ?_, fun k => ⟨?_, ?_⟩⟩
    · have hA' : Orientation.map _ A (o.toFun w) = N.orientation.toFun (i w) :=
        (Manifold.Orientation.reindex_finCongr_self _ _).symm.trans hAo
      rw [Basis.orientation_map, hb, ← hA']
      exact (Orientation.map _ A).symm_apply_apply _
    · have hv : mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, (Fin (r + 1) → ℝ) × (Fin (m + 1) → ℝ)) (j ∘ i) w
          (b.map A.symm k) = mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, (Fin (r + 1) → ℝ) × (Fin (m + 1) → ℝ)) j
            (i w) (b k) := by
        rw [hji, ← hA, Basis.map_apply, LinearEquiv.apply_symm_apply]
      rw [hv]
      exact hbu k
    · exact (hri.subset (mem_range_self w)).trans_eq (h0 (j (i w)).1).symm

end

variable {n : ℕ} [NeZero n] {X Q : Type} [TopologicalSpace X] [TopologicalSpace Q]
  [MulAction (Matrix.rotationGroup n) Q] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
  {pr : Q → X} {φ : Q → (orthonormalFrameBundle n E).TotalSpace}
  {W : Type} [TopologicalSpace W] [T2Space W] [SecondCountableTopology W]
  [ChartedSpace (EuclideanHalfSpace n) W] [IsManifold (𝓡∂ n) ∞ W] [CompactSpace W]

/-- **Every compact oriented manifold with boundary is a bordism with coloured boundary.** For a
classifying pair of the inclusion of `SO(n)` in `O(n)` and a compact oriented `n`-manifold with
boundary some vertex of the level `(1, …, 1)` of the bordisms with coloured boundary is that
manifold, with its whole boundary coloured and with that orientation. -/
theorem exists_isOrientedManifold
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion n :
      Matrix.rotationGroup n →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (o : Manifold.Orientation (𝓡∂ n) W) :
    ∃ p : (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin n)) E n n).obj (1 : ℕ)).obj
        (op fun _ : Fin n => SimplexCategory.mk 1)) _⦋0⦌,
      PBordStrBdryGamma.IsOrientedManifold pr φ p W o := by
  cases n with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m => exact exists_isOrientedManifold_succ hφ o

end Checks.BoundedManifold
