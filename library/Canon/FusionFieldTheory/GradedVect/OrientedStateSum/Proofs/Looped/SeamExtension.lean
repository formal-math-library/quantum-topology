/-
Seam simplices carried along maps of the parts below the seam.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.BordismImage
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.HalfCells
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.SeamCells
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.SurfaceComparison
import Canon.Lemmas.FusionFieldTheory.Closed.FamilyExtension

/-!
# Seam simplices carried along maps of the lower parts

Let `T` map the part of a closed manifold below the height seven eighths to that of another one,
preserving orientation, the heights near the seam, and moving the band along a diffeomorphism of
the surfaces.  A seam simplex of the second manifold then gives one of the first with the same
band and the transported surface, and with the same points and structure below the height one
half, so with the same lower edge.

## Main results

* `FusionFieldTheory.IsSeamSimplex.isBordismImage`: a seam simplex is an image of its manifold.
* `FusionFieldTheory.exists_seamCut`, `FusionFieldTheory.exists_seamPBordSimplex`: a
  manifold with a regular seam as a bordism.
* `FusionFieldTheory.exists_seamSimplex_extension`: **the seam simplex carried back**.
-/

open Bundle Module Set Function CategoryTheory Simplicial HigherBord HigherCat BordismB
  HigherCat.NUpleSimplicialSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace FusionFieldTheory

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] in
/-- The points of a seam are in its boxes. -/
theorem mem_boxFamily_seamIntervals {c : Fin 3 → ℝ} (h0 : c 0 = 0) (h1 : c 1 = 0)
    (h4 : |c 2| < 4) : (c, ExtSimplex.vertex (0 : Fin 1)) ∈ boxFamily seamIntervals := by
  have h := abs_lt.1 h4
  intro i
  fin_cases i
  · exact ⟨show (-2 : ℝ) < c 0 by rw [h0]; norm_num, show c 0 < 2 by rw [h0]; norm_num⟩
  · exact ⟨show (-2 : ℝ) < c 1 by rw [h1]; norm_num, show c 1 < 2 by rw [h1]; norm_num⟩
  · exact ⟨show (-4 - 1 : ℝ) < c 2 by linarith [h.1], show c 2 < 4 + 1 by linarith [h.2]⟩

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] in
/-- A linear map whose height does not vanish meets the cuts of a seam at a point whose height is
in the middle interval. -/
theorem exists_seamCut {R : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : V →ₗ[ℝ] (Fin R → ℝ) × (Fin 3 → ℝ)) {c : Fin 3 → ℝ} (h0 : c 0 = 0) (h1 : c 1 = 0)
    (h4 : |c 2| < 4) (hreg : |c 2| ≤ 1 / 2 → ∃ v, (D v).2 2 ≠ 0) {i : Fin 3}
    {k : Fin (seamSteps i + 1)} (ha : (seamIntervals i).a k (ExtSimplex.vertex 0) ≤ c i)
    (hb : c i ≤ (seamIntervals i).b k (ExtSimplex.vertex 0)) (w : Fin 3 → ℝ) :
    ∃ v, ∀ i', i ≤ i' → (D v).2 i' = w i' := by
  have h4' := abs_lt.1 h4
  fin_cases i
  · fin_cases k
    · exact absurd (show c 0 ≤ -1 from hb) (by rw [h0]; norm_num)
    · exact absurd (show (1 : ℝ) ≤ c 0 from ha) (by rw [h0]; norm_num)
  · fin_cases k
    · exact absurd (show c 1 ≤ -1 from hb) (by rw [h1]; norm_num)
    · exact absurd (show (1 : ℝ) ≤ c 1 from ha) (by rw [h1]; norm_num)
  · fin_cases k
    · exact absurd (show c 2 ≤ -4 from hb) (by linarith [h4'.1])
    · obtain ⟨v, hv⟩ := hreg (abs_le.2 ⟨show -(1 / 2 : ℝ) ≤ c 2 from ha, hb⟩)
      refine ⟨(w 2 / (D v).2 2) • v, fun i' hi' => ?_⟩
      obtain rfl : i' = 2 := le_antisymm (Fin.le_last i') hi'
      refine (congrArg (fun u : (Fin R → ℝ) × (Fin 3 → ℝ) => u.2 2) (map_smul D _ v)).trans ?_
      exact div_mul_cancel₀ (w 2) hv
    · exact absurd (show (4 : ℝ) ≤ c 2 from ha) (by linarith [h4'.2])

/-- **A closed manifold with a regular seam is a bordism** cut by the intervals of a seam. -/
theorem exists_seamPBordSimplex [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M] {R : ℕ}
    {j : M → (Fin R → ℝ) × (Fin 3 → ℝ)}
    (hj : ContMDiff (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) ∞ j) (hji : Function.Injective j)
    (hjd : ∀ x, Function.Injective (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) j x))
    (hc : ∀ x, (j x).2 0 = 0 ∧ (j x).2 1 = 0 ∧ |(j x).2 2| < 4)
    (hreg : ∀ x, |(j x).2 2| ≤ 1 / 2 →
      ∃ v, (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) j x v).2 2 ≠ 0) :
    ∃ τ : PBordSimplex R 3 3 seamSteps 0, τ.I = seamIntervals ∧
      τ.M = range fun m => ((j m).1, (j m).2, ExtSimplex.vertex 0) := by
  exact exists_pBordSimplex_range_of_cuts hj hji hjd seamIntervals
    (fun m i => mem_boxFamily_seamIntervals (hc m).1 (hc m).2.1 (hc m).2.2 i)
    fun m _ _ ha hb w => exists_seamCut
      (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) j m).toLinearMap (hc m).1 (hc m).2.1
      (hc m).2.2 (hreg m) ha hb w

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] in
/-- The middle part of a simplex is determined by its part below one half. -/
theorem inter_middle_eq {X : Type} {E : X → Type}
    {G G' : Set (GraphInf (EuclideanSpace ℝ (Fin 3)) E 3 0)}
    (h : G ∩ {z | z.1.1.2.1 2 < 1 / 2} = G' ∩ {z | z.1.1.2.1 2 < 1 / 2}) :
    G ∩ {z | |z.1.1.2.1 2| < 1 / 2} = G' ∩ {z | |z.1.1.2.1 2| < 1 / 2} := by
  ext z
  have hlt : |z.1.1.2.1 2| < 1 / 2 → z.1.1.2.1 2 < 1 / 2 := (le_abs_self _).trans_lt
  exact ⟨fun hz => ⟨(h.le ⟨hz.1, hlt hz.2⟩).1, hz.2⟩, fun hz => ⟨(h.ge ⟨hz.1, hlt hz.2⟩).1, hz.2⟩⟩

variable {X Q : Type} [TopologicalSpace X]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
  {φ : Q → OrthonormalFrameB 3 E}
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 3) M} {r : ℕ} {e : S → (Fin r → ℝ) × (Fin 2 → ℝ)} {g : S → X}
  {A : ∀ y, ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E (g y)} {β : ℝ × S → M}
  {R : ℕ} {j : M → (Fin R → ℝ) × (Fin 3 → ℝ)}
  {σ : StrSimplex (EuclideanSpace ℝ (Fin 3)) E R 3 3 seamSteps 0}

/-- Equal padded values are one point of the ambient space. -/
theorem toInf_ambientPoint_congr {R₀ R₁ : ℕ} {M₀ M₁ : Type}
    {k₀ : M₀ → (Fin R₀ → ℝ) × (Fin 3 → ℝ)} {k₁ : M₁ → (Fin R₁ → ℝ) × (Fin 3 → ℝ)} {x : M₀}
    {y : M₁} (h : extendZeroProd R₀ 3 (k₀ x) = extendZeroProd R₁ 3 (k₁ y)) :
    (ambientPoint k₀ x).toInf = (ambientPoint k₁ y).toInf :=
  congrArg (fun u : (ℕ → ℝ) × (Fin 3 → ℝ) => ((u.1, u.2, ExtSimplex.vertex 0) : TotalInf 3 0)) h

omit [IsManifold (𝓡 2) ∞ S] in
/-- **A seam simplex is an image of its manifold**, all of whose points are in the boxes. -/
theorem IsSeamSimplex.isBordismImage (hσ : IsSeamSimplex φ o e g A β j σ)
    (t : StableStrTuple (EuclideanSpace ℝ (Fin 3)) E 3 3 1 seamSteps 0)
    (hI : t.1.1 = seamIntervals) (hG : t.1.2 0 = σ.graphInf) :
    IsBordismImage φ o t j := by
  obtain ⟨-, hc, ⟨-, hM⟩, hp, -⟩ := hσ
  refine ⟨?_, fun m _ => ?_⟩
  · rw [hG, hI]
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨m, -, hm⟩ := exists_of_mem_graphInf (hM.trans image_univ.symm) hz
      exact ⟨m, mem_boxFamily_seamIntervals (hc m).1 (hc m).2.1 (hc m).2.2, hm.symm⟩
    · rintro ⟨m, -, rfl⟩
      exact ⟨_, ⟨⟨(ambientPoint j m, 0), hM.ge (mem_range_self m), Submodule.zero_mem _⟩, rfl⟩,
        rfl⟩
  · obtain ⟨b, q, hb, hq⟩ := hp m
    refine ⟨b.reindex (finCongr finrank_euclideanSpace_fin), PositiveFrame.ofPoint q, ?_,
      fun i => ?_⟩
    · rw [← hb]
      congr 1
      ext k
      simp
    · rw [hG, Basis.reindex_apply]
      exact hq ((finCongr finrank_euclideanSpace_fin).symm i)

/-- Two tuples that agree over a point on three independent vectors agree over it. -/
theorem mem_graph_of_forall_mem {K K' : Fin 3 → ℕ}
    (p : StableStrTuple (EuclideanSpace ℝ (Fin 3)) E 3 3 1 K 0)
    (p' : StableStrTuple (EuclideanSpace ℝ (Fin 3)) E 3 3 1 K' 0) {y : TotalInf 3 0}
    {u : Fin 3 → (ℕ → ℝ) × (Fin 3 → ℝ)} (hu : LinearIndependent ℝ u)
    {a : Fin 3 → TotalSpace (EuclideanSpace ℝ (Fin 3)) E}
    (h : ∀ i, ((y, u i), a i) ∈ p.1.2 0) (h' : ∀ i, ((y, u i), a i) ∈ p'.1.2 0)
    {w : (ℕ → ℝ) × (Fin 3 → ℝ)} {b : TotalSpace (EuclideanSpace ℝ (Fin 3)) E}
    (hw : ((y, w), b) ∈ p.1.2 0) : ((y, w), b) ∈ p'.1.2 0 := by
  obtain ⟨x, V, L, hG⟩ := p.exists_linearEquiv_graph 0 ⟨_, hw, rfl⟩
  have hfin : finrank ℝ (E x) = 3 :=
    ((trivializationAt (EuclideanSpace ℝ (Fin 3)) E x).linearEquivAt ℝ x
      (mem_baseSet_trivializationAt _ E x)).finrank_eq.trans finrank_euclideanSpace_fin
  have hV : ∀ i, u i ∈ V := fun i => ((hG _ _).1 (h i)).1
  have : FiniteDimensional ℝ (E x) := Module.finite_of_finrank_pos (by rw [hfin]; norm_num)
  have : FiniteDimensional ℝ V := L.symm.finiteDimensional
  have hspan : Submodule.span ℝ (range u) = V :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 (range_subset_iff.2 hV))
      (by rw [finrank_span_eq_card hu, L.finrank_eq, hfin, Fintype.card_fin])
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
    (hspan.symm ▸ ((hG _ _).1 hw).1)
  have ha : ∀ i, a i = ⟨x, L ⟨u i, hV i⟩⟩ := fun i => ((hG _ _).1 (h i)).2
  have h1 := p.sum_smul_mem_graph 0 (x := y) (u := u) (y := x) (e := fun i => L ⟨u i, hV i⟩)
    (fun i => mem_of_eq_of_mem (congrArg (Prod.mk (y, u i)) (ha i).symm) (h i)) c
  have h2 := p'.sum_smul_mem_graph 0 (x := y) (u := u) (y := x) (e := fun i => L ⟨u i, hV i⟩)
    (fun i => mem_of_eq_of_mem (congrArg (Prod.mk (y, u i)) (ha i).symm) (h' i)) c
  rw [hc] at h1 h2
  rwa [graph_value_unique p hw h1]

variable [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 3) Q]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E] {pr : Q → X}
  [T2Space M] [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M]
  {M' : Type} [TopologicalSpace M'] [CompactSpace M'] [ChartedSpace (EuclideanHalfSpace 3) M']
  [IsManifold (𝓡∂ 3) ∞ M'] {o' : Manifold.Orientation (𝓡∂ 3) M'}
  {S' : Type} [TopologicalSpace S'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S']
  [IsManifold (𝓡 2) ∞ S'] {r' : ℕ} {e' : S' → (Fin r' → ℝ) × (Fin 2 → ℝ)} {g' : S' → X}
  {A' : ∀ y, ((Fin r' → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E (g' y)} {β' : ℝ × S' → M'}
  {R' : ℕ} {j' : M' → (Fin R' → ℝ) × (Fin 3 → ℝ)}
  {σ' : StrSimplex (EuclideanSpace ℝ (Fin 3)) E R' 3 3 seamSteps 0}

omit [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 2) ∞ S'] in
/-- **A seam simplex carried back along a map of the lower parts.** -/
theorem exists_seamSimplex_extension
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 3 :
      Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr φ)
    (hσ : IsSeamSimplex φ o e g A β j σ) (hσ' : IsSeamSimplex φ o' e' g' A' β' j' σ')
    (hβ : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) ∞ β)
    (he' : ContMDiff (𝓡 2) 𝓘(ℝ, (Fin r' → ℝ) × (Fin 2 → ℝ)) ∞ e')
    (h : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S') {T : M → M'}
    (hT : ∀ x, (j x).2 2 < 7 / 8 →
      IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ T x ∧ o.PreservesAt o' T x)
    (hTi : InjOn T {x | (j x).2 2 < 7 / 8})
    (hTs : ∀ z, (j' z).2 2 < 7 / 8 → ∃ x, (j x).2 2 < 7 / 8 ∧ T x = z)
    (hTβ : ∀ p : ℝ × S, -1 ≤ p.1 → T (β p) = β' (p.1, h p.2))
    (hTlow : ∀ x, (j x).2 2 ≤ -1 → (j' (T x)).2 2 ≤ -1) :
    ∃ (R₁ : ℕ) (j₁ : M → (Fin R₁ → ℝ) × (Fin 3 → ℝ))
      (σ₁ : StrSimplex (EuclideanSpace ℝ (Fin 3)) E R₁ 3 3 seamSteps 0),
      IsSeamSimplex φ o (fun y => e' (h y)) (fun y => g' (h y)) (fun y => A' (h y)) β j₁ σ₁ ∧
      (∀ x, 1 ≤ (j x).2 2 → 1 ≤ (j₁ x).2 2) ∧ (∀ x, (j x).2 2 ≤ -1 → (j₁ x).2 2 ≤ -1) ∧
      σ₁.graphInf ∩ {z | z.1.1.2.1 2 < 1 / 2} = σ'.graphInf ∩ {z | z.1.1.2.1 2 < 1 / 2} := by
  classical
  obtain ⟨⟨hj, hji, hjd⟩, hc, -, -, ⟨hband, honly, -, -⟩, -⟩ := id hσ
  obtain ⟨⟨hj', hji', hjd'⟩, hc', ⟨hI', hM'⟩, -, ⟨hband', -, heq', hwide'⟩, hmid'⟩ := id hσ'
  let f : M → ℝ := fun x => (j x).2 2
  have hfc : Continuous f := (continuous_apply 2).comp (continuous_snd.comp hj.continuous)
  -- the map on the lower part is an immersion
  have hTd : ∀ x, f x < 7 / 8 → Bijective (mfderiv (𝓡∂ 3) (𝓡∂ 3) T x) := fun x hx => by
    obtain ⟨D, hD, -⟩ := (hT x hx).2
    rw [show (⇑(mfderiv (𝓡∂ 3) (𝓡∂ 3) T x)) = D from funext fun v => (hD v).symm]
    exact D.bijective
  have hTm : ∀ x, f x < 7 / 8 → MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3) T x := fun x hx =>
    (hT x hx).1.mdifferentiableAt (by simp)
  let V : Set M := {x | f x < 7 / 8}
  have hV : IsOpen V := isOpen_lt hfc continuous_const
  have hcomp : ∀ x ∈ V, ∀ v, mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R' → ℝ) × (Fin 3 → ℝ)) (j' ∘ T) x v =
      mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R' → ℝ) × (Fin 3 → ℝ)) j' (T x)
        (mfderiv (𝓡∂ 3) (𝓡∂ 3) T x v) := fun x hx v =>
    mfderiv_comp_apply x (hj'.mdifferentiableAt (by simp)) (hTm x hx) v
  obtain ⟨R₁, J, χ, U, hRb, -, -, hJ, hJi, hJd, -, -, -, hχ, hχ0, hJ2, hU, hKU, hUV, hJU⟩ :=
    exists_family_extension (F := ℝ) hj hji hjd hj hji hjd (μ := fun _ => (1 / 2 : ℝ))
      contDiff_const (fun _ => ⟨by norm_num, by norm_num⟩) hV
      (isClosed_le hfc (continuous_const (y := (3 / 4 : ℝ)))).isCompact
      (fun x (hx : f x ≤ 3 / 4) => show f x < 7 / 8 by linarith) (JB := fun _ x => j' (T x))
      (fun q hq => ((hj'.contMDiffAt.comp q ((hT q.2 hq.2).1.contMDiffAt.comp q
        contMDiffAt_snd)).contMDiffWithinAt))
      (fun _ => fun x hx y hy hxy => hTi hx hy (hji' hxy))
      (fun _ x hx => by
        intro u v huv
        change mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R' → ℝ) × (Fin 3 → ℝ)) (j' ∘ T) x u =
          mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R' → ℝ) × (Fin 3 → ℝ)) (j' ∘ T) x v at huv
        rw [hcomp x hx, hcomp x hx] at huv
        exact (hTd x hx).1 (hjd' _ huv))
      ((isCompact_range (continuous_fst.comp hj'.continuous)).isBounded.subset
        (by rintro _ ⟨q, -, rfl⟩; exact mem_range_self (T q.2)))
      (fun _ ht => absurd ht (by norm_num)) (fun _ ht => absurd ht (by norm_num))
  let j₁ : M → (Fin R₁ → ℝ) × (Fin 3 → ℝ) := J 0
  have hj₁ : ContMDiff (𝓡∂ 3) 𝓘(ℝ, (Fin R₁ → ℝ) × (Fin 3 → ℝ)) ∞ j₁ :=
    (hJ.comp (contMDiff_const.prodMk contMDiff_id) :)
  have hj₁2 : ∀ x i, (j₁ x).2 i = χ x * (j' (T x)).2 i + (1 - χ x) * (j x).2 i := fun x i => by
    have := congrFun (hJ2 0 x) i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [this]
    ring
  have hTf : ∀ p : ℝ × S, |p.1| ≤ 1 → (j' (T (β p))).2 2 = p.1 := fun p hp => by
    rw [hTβ p (abs_le.1 hp).1, hband' (p.1, h p.2) hp]
  have hheight : ∀ p : ℝ × S, |p.1| ≤ 1 → (j₁ (β p)).2 2 = p.1 := fun p hp => by
    rw [hj₁2, hTf p hp, hband p hp]
    ring
  have hlow : ∀ x, |f x| < 1 ∨ f x ≥ 1 ∧ (j₁ x).2 2 ≥ 1 ∨ f x ≤ -1 ∧ (j₁ x).2 2 ≤ -1 := by
    intro x
    rcases lt_or_ge |f x| 1 with h1 | h1
    · exact Or.inl h1
    rcases le_abs.1 h1 with h2 | h2
    · refine Or.inr (Or.inl ⟨h2, ?_⟩)
      rw [hj₁2, hχ0 x fun hx => absurd (show f x < 7 / 8 from hx) (by linarith)]
      simpa [f] using h2
    · have h2' : f x ≤ -1 := by linarith
      refine Or.inr (Or.inr ⟨h2', ?_⟩)
      obtain ⟨hχl, hχu⟩ := hχ x
      have h3 := hTlow x h2'
      rw [hj₁2]
      nlinarith
  have honly₁ : ∀ x, |(j₁ x).2 2| < 1 → ∃ p : ℝ × S, |p.1| < 1 ∧ β p = x := fun x hx => by
    rcases hlow x with h1 | ⟨-, h2⟩ | ⟨-, h2⟩
    · exact honly x h1
    · linarith [(abs_lt.1 hx).2]
    · linarith [(abs_lt.1 hx).1]
  have hsame : ∀ x, |f x| < 1 → (j₁ x).2 2 = f x := fun x hx => by
    obtain ⟨p, hp, rfl⟩ := honly x hx
    rw [hheight p hp.le]
    exact (hband p hp.le).symm
  have hc₁ : ∀ x, (j₁ x).2 0 = 0 ∧ (j₁ x).2 1 = 0 ∧ |(j₁ x).2 2| < 4 := fun x => by
    refine ⟨by rw [hj₁2, (hc x).1, (hc' (T x)).1]; ring,
      by rw [hj₁2, (hc x).2.1, (hc' (T x)).2.1]; ring, ?_⟩
    obtain ⟨hl, hu⟩ := abs_lt.1 (hc x).2.2
    obtain ⟨hl', hu'⟩ := abs_lt.1 (hc' (T x)).2.2
    obtain ⟨hχl, hχu⟩ := hχ x
    rw [hj₁2, abs_lt]
    rcases hχl.eq_or_lt with h0 | h0
    · rw [← h0]
      constructor <;> linarith
    · constructor <;> nlinarith
  have hj₁U : ∀ x ∈ U, j₁ x = padProd R' R₁ 3 (j' (T x)) := fun x hx => (hJU 0 x hx).2
  have hj₁e : ∀ x ∈ U, extendZeroProd R₁ 3 (j₁ x) = extendZeroProd R' 3 (j' (T x)) := fun x hx => by
    rw [hj₁U x hx, extendZeroProd_padProd hRb]
  have hj₁d : ∀ x ∈ U, ∀ v, mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R₁ → ℝ) × (Fin 3 → ℝ)) j₁ x v =
      mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R₁ → ℝ) × (Fin 3 → ℝ)) (fun z => padProd R' R₁ 3 (j' z)) (T x)
        (mfderiv (𝓡∂ 3) (𝓡∂ 3) T x v) := fun x hx v => by
    have he : j₁ =ᶠ[𝓝 x] (fun z => padProd R' R₁ 3 (j' z)) ∘ T := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact hj₁U y hy
    rw [he.mfderiv_eq]
    exact mfderiv_comp_apply x (((padProd R' R₁ 3).contMDiff.comp hj').mdifferentiableAt
      (by simp)) (hTm x (hUV hx)) v
  -- the frames
  let t' : StableStrTuple (EuclideanSpace ℝ (Fin 3)) E 3 3 1 seamSteps 0 :=
    ⟨(seamIntervals, fun _ => σ'.graphInf), ⟨R', fun _ => ⟨σ', hI', rfl⟩⟩,
      fun a a' h => absurd (Subsingleton.elim (α := Fin 1) a a') h⟩
  have himg : IsBordismImage φ o' t' fun z => padProd R' R₁ 3 (j' z) :=
    (hσ'.isBordismImage t' rfl rfl).pad hRb fun z => hj'.mdifferentiableAt (by simp)
  have hp' : ContMDiff (𝓡∂ 3) 𝓘(ℝ, (Fin R₁ → ℝ) × (Fin 3 → ℝ)) ∞
      fun z => padProd R' R₁ 3 (j' z) := (padProd R' R₁ 3).contMDiff.comp hj'
  have hpd : ∀ z, Function.Injective (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R₁ → ℝ) × (Fin 3 → ℝ))
      (fun z => padProd R' R₁ 3 (j' z)) z) := fun z =>
    injective_mfderiv_linear_comp (padProd R' R₁ 3) (padProd_injective hRb 3)
      (hj'.mdifferentiableAt (by simp)) (hjd' z)
  have : Nonempty (PositiveFrame φ) := hφ.2.1.1.map PositiveFrame.ofPoint
  obtain ⟨F', hF'c, hF'g, hF'v⟩ := himg.exists_frames
    (L := solidDeriv fun z => padProd R' R₁ 3 (j' z))
    (fun z => (euclid R₁ 3).injective.comp (hpd z))
    ((euclid R₁ 3).continuous.comp ((continuous_snd.comp (tangentBundleModelSpaceHomeomorph
      𝓘(ℝ, (Fin R₁ → ℝ) × (Fin 3 → ℝ))).continuous).comp (hp'.continuous_tangentMap (by simp))))
    hp'
  have hbox : ∀ z, ((padProd R' R₁ 3 (j' z)).2, ExtSimplex.vertex (0 : Fin 1)) ∈
      boxFamily t'.1.1 := fun z =>
    mem_boxFamily_seamIntervals (hc' z).1 (hc' z).2.1 (hc' z).2.2
  let O := {z : EmbeddedFrames o (solidDeriv j₁) // EmbeddedFrames.proj z ∈ U}
  have hframe : ∀ z : O, IsEmbeddedFrame o' (solidDeriv fun z => padProd R' R₁ 3 (j' z))
      (T (EmbeddedFrames.proj z.1)) (EmbeddedFrames.vec z.1) := fun z => by
    obtain ⟨hv, b, hb, hbv⟩ : IsEmbeddedFrame o (solidDeriv j₁) (EmbeddedFrames.proj z.1)
      (EmbeddedFrames.vec z.1) := z.1.2
    obtain ⟨D, hD, hDo⟩ := (hT _ (hUV z.2)).2
    refine ⟨hv, b.map D, ?_, fun i => ?_⟩
    · rw [← hDo, ← hb]
      rw [show (b.map D).reindex (finCongr finrank_euclideanSpace_fin.symm) =
        (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).map D from
          Basis.eq_of_apply_eq fun i => rfl,
        Basis.orientation_map]
      rfl
    · rw [← hbv i, Basis.map_apply, hD]
      exact congrArg (euclid R₁ 3) (hj₁d _ z.2 _).symm
  let Θ : O → EmbeddedFrames o' (solidDeriv fun z => padProd R' R₁ 3 (j' z)) := fun z =>
    EmbeddedFrames.mk (T (EmbeddedFrames.proj z.1)) (EmbeddedFrames.vec z.1) (hframe z)
  let f₀ : EmbeddedFrames o (solidDeriv j₁) → PositiveFrame φ := fun z =>
    if hz : EmbeddedFrames.proj z ∈ U then F' (Θ ⟨z, hz⟩) else Classical.arbitrary _
  have hf₀ : ContinuousOn f₀ (EmbeddedFrames.proj ⁻¹' U) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hf : (EmbeddedFrames.proj ⁻¹' U).domRestrict f₀ = fun z : O => F' (Θ z) :=
      funext fun z => dif_pos z.2
    rw [hf]
    have hTc : ContinuousOn T U := fun x hx => (hTm x (hUV hx)).continuousAt.continuousWithinAt
    have hΘ : Continuous Θ := Continuous.subtype_mk
      ((hTc.comp_continuous (EmbeddedFrames.continuous_proj.comp continuous_subtype_val)
        fun z => z.2).prodMk (EmbeddedFrames.continuous_vec.comp continuous_subtype_val)) _
    exact hF'c.comp_continuous hΘ fun z => hbox _
  have hP := isPrincipalBundle_solidFrames (o := o) hj₁ (hJd 0)
  have hfg₀ : ∀ z, EmbeddedFrames.proj z ∈ U → ∀ γ : Matrix.rotationGroup 3,
      f₀ (γ • z) = γ • f₀ z := fun z hz γ => by
    have hz' : EmbeddedFrames.proj (γ • z) ∈ U := by rwa [hP.map_smul γ z]
    simp only [f₀, dif_pos hz, dif_pos hz']
    exact hF'g γ (Θ ⟨z, hz⟩) (hbox _)
  have hK : IsCompact {x | f x ≤ 3 / 4} := (isClosed_le hfc continuous_const).isCompact
  have hchart : ∀ x : M, ∃ c : OpenPartialHomeomorph M (Fin 3 → ℝ), x ∈ c.source := by
    intro x
    obtain ⟨c, hxc, -⟩ := Manifold.exists_openPartialHomeomorph_of_isInteriorPoint
      (I := 𝓡∂ 3) (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)))
      (BoundarylessManifold.isInteriorPoint (x := x)) Filter.univ_mem
    exact ⟨c.transHomeomorph (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph, hxc⟩
  obtain ⟨F, hF, hFK⟩ := exists_continuousMap_smul_eqOn hP hchart
    (PositiveFrame.subsingleton_homotopyGroup hφ) hK hU hKU hf₀ hfg₀
  -- the simplex
  have hreg₁ : ∀ x, |(j₁ x).2 2| ≤ 1 / 2 →
      ∃ v, (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R₁ → ℝ) × (Fin 3 → ℝ)) j₁ x v).2 2 ≠ 0 := fun x hx => by
    obtain ⟨p, hp, rfl⟩ := honly₁ x (by linarith)
    exact exists_mfderiv_height_ne_zero hβ hj₁ hheight hp
  obtain ⟨τ, hτI, hτM⟩ := exists_seamPBordSimplex hj₁ (hJi 0) (hJd 0) hc₁ hreg₁
  obtain ⟨σ₁, hσI, hσS, hσF⟩ := exists_strSimplex_of_positiveFrames o hj₁ (hJi 0) (hJd 0) τ hτM F hF
  have hσM : σ₁.M = range (ambientPoint j₁) := image_injective.2 Total.toInf_injective
    (σ₁.image_graphInf.symm.trans (hσS.trans (range_comp Total.toInf _)))
  let t₁ : StableStrTuple (EuclideanSpace ℝ (Fin 3)) E 3 3 1 seamSteps 0 :=
    ⟨(seamIntervals, fun _ => σ₁.graphInf), ⟨R₁, fun _ => ⟨σ₁, hσI.trans hτI, rfl⟩⟩,
      fun a a' h => absurd (Subsingleton.elim (α := Fin 1) a a') h⟩
  have hproj := hP.surjective
  -- over the lower part the structure is that of `σ'`
  have hval : ∀ m, f m ≤ 3 / 4 → ∃ u : Fin 3 → (ℕ → ℝ) × (Fin 3 → ℝ), LinearIndependent ℝ u ∧
      ∀ i, ∃ w, (((ambientPoint j₁ m).toInf, u i), w) ∈ σ₁.graphInf ∧
        (((ambientPoint j₁ m).toInf, u i), w) ∈ σ'.graphInf := fun m hm => by
    obtain ⟨z, rfl⟩ := hproj m
    have hz : EmbeddedFrames.proj z ∈ U := hKU hm
    obtain ⟨b, -, hb⟩ := exists_basis_vec z rfl
    refine ⟨fun i => extendZeroProd R₁ 3 ((euclid R₁ 3).symm (EmbeddedFrames.vec z i)), ?_,
      fun i => ⟨_, hσF z i, ?_⟩⟩
    · exact (z.2.1.linearIndependent).map' ((extendZeroProd R₁ 3).comp
        (euclid R₁ 3).symm.toLinearEquiv.toLinearMap) (LinearMap.ker_eq_bot.2 fun v v' h =>
          (euclid R₁ 3).symm.injective (extendZeroProd_injective R₁ 3 h))
    · rw [show F z = F' (Θ ⟨z, hz⟩) from (hFK hm).trans (dif_pos hz)]
      have hv := hF'v (Θ ⟨z, hz⟩) i (mfderiv (𝓡∂ 3) (𝓡∂ 3) T (EmbeddedFrames.proj z) (b i))
        ((congrArg (euclid R₁ 3) (hj₁d _ hz _).symm).trans (hb i)) (hbox _)
      have e1 : (Total.toInf ((padProd R' R₁ 3 (j' (T (EmbeddedFrames.proj z)))).1,
          (padProd R' R₁ 3 (j' (T (EmbeddedFrames.proj z)))).2,
          ExtSimplex.vertex (0 : Fin 1))) = (ambientPoint j₁ (EmbeddedFrames.proj z)).toInf := by
        rw [← hj₁U _ hz]
        rfl
      have e2 : mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R₁ → ℝ) × (Fin 3 → ℝ))
          (fun z => padProd R' R₁ 3 (j' z)) (T (EmbeddedFrames.proj z))
          (mfderiv (𝓡∂ 3) (𝓡∂ 3) T (EmbeddedFrames.proj z) (b i)) =
            (euclid R₁ 3).symm (EmbeddedFrames.vec z i) :=
        (hj₁d _ hz _).symm.trans (((euclid R₁ 3).symm_apply_apply _).symm.trans
          (congrArg (euclid R₁ 3).symm (hb i)))
      refine Set.mem_of_eq_of_mem ?_ hv
      exact Prod.ext (Prod.ext e1.symm (congrArg (extendZeroProd R₁ 3) e2).symm) rfl
  have hfaces : σ₁.graphInf ∩ {z | z.1.1.2.1 2 < 1 / 2} =
      σ'.graphInf ∩ {z | z.1.1.2.1 2 < 1 / 2} := by
    let G : SimplexCategory := ⦋1⦌
    let δ := fun i : Fin 3 => (loopedMap (SimplexCategory.δ (2 : Fin 3)) i).toOrderHom
    let B : Set ((Fin 3 → ℝ) × ExtSimplex 0) := boxFamily fun i => (seamIntervals i).reindex (δ i)
    have hB : ∀ (c : Fin 3 → ℝ), c 0 = 0 → c 1 = 0 → -4 < c 2 →
        ((c, ExtSimplex.vertex (0 : Fin 1)) ∈ B ↔ c 2 < 1 / 2) := by
      intro c h0 h1 h4
      refine (mem_seamBox_iff _ _ h0 h1).trans ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
      change (-4 - 1 : ℝ) < c 2
      linarith
    have hset : ∀ {R₀ : ℕ} {M₀ : Type} (k : M₀ → (Fin R₀ → ℝ) × (Fin 3 → ℝ))
        (ρ : StrSimplex (EuclideanSpace ℝ (Fin 3)) E R₀ 3 3 seamSteps 0),
        ρ.M = range (ambientPoint k) →
        (∀ x, (k x).2 0 = 0 ∧ (k x).2 1 = 0 ∧ |(k x).2 2| < 4) →
          ρ.graphInf ∩ {z | z.1.1.2.1 2 < 1 / 2} = ρ.graphInf ∩ {z | z.1.1.2 ∈ B} := by
      intro R₀ M₀ k ρ hρ hk
      ext z
      refine and_congr_right fun hz => ?_
      obtain ⟨m, -, hm⟩ := exists_of_mem_graphInf (hρ.trans image_univ.symm) hz
      change z.1.1.2.1 2 < 1 / 2 ↔ z.1.1.2 ∈ B
      rw [hm]
      exact (hB _ (hk m).1 (hk m).2.1 (abs_lt.1 (hk m).2.2).1).symm
    rw [hset j₁ σ₁ hσM hc₁, hset j' σ' hM' hc']
    -- the points
    have hlt : ∀ x, (j₁ x).2 2 < 1 / 2 → f x < 1 / 2 := fun x hx => by
      rcases hlow x with h1 | ⟨-, h2⟩ | ⟨h2, -⟩
      · rwa [← hsame x h1]
      · linarith
      · linarith
    have hlt' : ∀ x, f x < 7 / 8 → ((j' (T x)).2 2 < 1 / 2 ↔ f x < 1 / 2) := fun x hx => by
      rcases hlow x with h1 | ⟨h2, -⟩ | ⟨h2, -⟩
      · obtain ⟨p, hp, rfl⟩ := honly x h1
        rw [hTf p hp.le, show f (β p) = p.1 from hband p hp.le]
      · linarith
      · exact iff_of_true ((hTlow x h2).trans_lt (by norm_num)) (by linarith)
    have hpt : ∀ x, f x ≤ 3 / 4 →
        (ambientPoint j₁ x).toInf = (ambientPoint j' (T x)).toInf := fun x hx => by
      exact toInf_ambientPoint_congr (hj₁e x (hKU hx))
    refine graph_eq_of_forall_mem (k := fun i => (seamLevel G i).len)
      (k' := fun i => (seamLevel G i).len) (t₁.reindex δ) (t'.reindex δ) ?_ ?_
    · ext y
      constructor
      · rintro ⟨z, ⟨hz, hzB⟩, rfl⟩
        obtain ⟨m, -, hm⟩ := exists_of_mem_graphInf (hσM.trans image_univ.symm) hz
        have h2 : (j₁ m).2 2 < 1 / 2 := by
          have hzB' : z.1.1.2 ∈ B := hzB
          rw [hm] at hzB'
          exact (hB _ (hc₁ m).1 (hc₁ m).2.1 (abs_lt.1 (hc₁ m).2.2).1).1 hzB'
        have h3 := hlt m h2
        refine ⟨_, ⟨⟨⟨(ambientPoint j' (T m), 0), hM'.ge (mem_range_self _),
          Submodule.zero_mem _⟩, rfl⟩, ?_⟩, (hpt m (by linarith)).symm.trans hm.symm⟩
        change ((j' (T m)).2, ExtSimplex.vertex (0 : Fin 1)) ∈ B
        exact (hB _ (hc' _).1 (hc' _).2.1 (abs_lt.1 (hc' _).2.2).1).2
          ((hlt' m (by linarith)).2 h3)
      · rintro ⟨z, ⟨hz, hzB⟩, rfl⟩
        obtain ⟨m', -, hm⟩ := exists_of_mem_graphInf (hM'.trans image_univ.symm) hz
        have h2 : (j' m').2 2 < 1 / 2 := by
          have hzB' : z.1.1.2 ∈ B := hzB
          rw [hm] at hzB'
          exact (hB _ (hc' m').1 (hc' m').2.1 (abs_lt.1 (hc' m').2.2).1).1 hzB'
        obtain ⟨x, hx, rfl⟩ := hTs m' (by linarith)
        have h3 := (hlt' x hx).1 h2
        refine ⟨_, ⟨⟨⟨(ambientPoint j₁ x, 0), hσM.ge (mem_range_self _),
          Submodule.zero_mem _⟩, rfl⟩, ?_⟩, (hpt x (by linarith)).trans hm.symm⟩
        change ((j₁ x).2, ExtSimplex.vertex (0 : Fin 1)) ∈ B
        refine (hB _ (hc₁ _).1 (hc₁ _).2.1 (abs_lt.1 (hc₁ _).2.2).1).2 ?_
        rcases hlow x with h1 | ⟨h4, -⟩ | ⟨-, h4⟩
        · rwa [hsame x h1]
        · linarith
        · linarith
    · rintro _ ⟨z, ⟨hz, hzB⟩, rfl⟩
      obtain ⟨m, -, hm⟩ := exists_of_mem_graphInf (hσM.trans image_univ.symm) hz
      have hzB' : z.1.1.2 ∈ B := hzB
      rw [hm] at hzB'
      have h3 := hlt m ((hB _ (hc₁ m).1 (hc₁ m).2.1 (abs_lt.1 (hc₁ m).2.2).1).1 hzB')
      obtain ⟨u, hu, he⟩ := hval m (by linarith)
      refine ⟨u, hu, fun i => ?_⟩
      obtain ⟨w, h1, h2⟩ := he i
      beta_reduce
      rw [hm]
      exact ⟨w, ⟨h1, hzB'⟩, h2, hzB'⟩
  have hcases : ∀ m, ∃ (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ
      (TangentSpace (𝓡∂ 3) m)) (q : Q), b.orientation = o.toFun m ∧
    ∀ i, (((ambientPoint j₁ m).toInf, extendZeroProd R₁ 3
        (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R₁ → ℝ) × (Fin 3 → ℝ)) j₁ m (b i))),
        (⟨(φ q).proj, (φ q).basis (Fin.cast finrank_euclideanSpace_fin i)⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin 3)) E)) ∈ σ₁.graphInf := fun m => by
    obtain ⟨z, rfl⟩ := hproj m
    obtain ⟨b, hbo, hb⟩ := exists_basis_vec z rfl
    let dj : TangentSpace (𝓡∂ 3) (EmbeddedFrames.proj z) →ₗ[ℝ] (ℕ → ℝ) × (Fin 3 → ℝ) :=
      (extendZeroProd R₁ 3).comp
        (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R₁ → ℝ) × (Fin 3 → ℝ)) j₁ (EmbeddedFrames.proj z)).toLinearMap
    obtain ⟨b', q, hdet, hb'⟩ := exists_basis_mem_graph t₁
      (x := (ambientPoint j₁ (EmbeddedFrames.proj z)).toInf) dj (F z) b fun i =>
        Set.mem_of_eq_of_mem (congrArg (fun v => (((ambientPoint j₁ (EmbeddedFrames.proj z)).toInf,
          extendZeroProd R₁ 3 v), (⟨(F z).proj, (F z).vec i⟩ :
            TotalSpace (EuclideanSpace ℝ (Fin 3)) E)))
          (((euclid R₁ 3).symm_apply_apply _).symm.trans (congrArg (euclid R₁ 3).symm (hb i))))
          (hσF z i)
    refine ⟨b'.reindex (finCongr finrank_euclideanSpace_fin.symm), q, ?_, fun i => ?_⟩
    · rw [← hbo]
      refine ((Basis.orientation_eq_iff_det_pos _ _).2 ?_).symm
      rw [Basis.det_reindex]
      refine lt_of_lt_of_eq hdet (congrArg b.det (funext fun i => ?_))
      simp
    · rw [Basis.reindex_apply]
      exact hb' _
  refine ⟨R₁, j₁, σ₁, ⟨⟨hj₁, hJi 0, hJd 0⟩, hc₁, ⟨hσI.trans hτI, hσM⟩, hcases,
    ⟨hheight, honly₁, fun p hp => ?_, fun p hp s u => ?_⟩, ?_⟩, fun x hx => ?_, fun x hx => ?_,
    hfaces⟩
  · have hU' : β p ∈ U := hKU (show f (β p) ≤ 3 / 4 by
      rw [show f (β p) = p.1 from hband p (by linarith)]; exact (le_abs_self _).trans hp)
    rw [hj₁e _ hU', hTβ p (by linarith [(abs_le.1 hp).1])]
    exact heq' (p.1, h p.2) hp
  · -- the structure on the wide band
    have hm : f (β p) ≤ 3 / 4 := by
      rw [show f (β p) = p.1 from hband p (by linarith)]
      exact ((le_abs_self _).trans hp).trans (by norm_num)
    obtain ⟨b, hb, hmem⟩ := hval (β p) hm
    have hpt : (ambientPoint j₁ (β p)).toInf = (ambientPoint j' (β' (p.1, h p.2))).toInf := by
      rw [← hTβ p (by linarith [(abs_le.1 hp).1])]
      exact toInf_ambientPoint_congr (hj₁e _ (hKU hm))
    choose w hw₁ hw' using hmem
    rw [hpt] at hw₁ hw' ⊢
    have hde : mfderiv (𝓡 2) 𝓘(ℝ, (Fin r' → ℝ) × (Fin 2 → ℝ)) (fun y => e' (h y)) p.2 u =
        mfderiv (𝓡 2) 𝓘(ℝ, (Fin r' → ℝ) × (Fin 2 → ℝ)) e' (h p.2)
          (mfderiv (𝓡 2) (𝓡 2) h p.2 u) :=
      mfderiv_comp_apply p.2 (he'.mdifferentiableAt (by simp))
        (h.contMDiff.mdifferentiableAt (by simp)) u
    rw [hde]
    exact mem_graph_of_forall_mem t' t₁ hb (fun i => hw' i) (fun i => hw₁ i)
      (hwide' (p.1, h p.2) hp s _)
  · rw [inter_middle_eq hfaces, hmid']
    refine (productGraph_comp (ContinuousLinearMap.id ℝ _) (fun _ => rfl) he' h.contMDiff
      h.surjective (fun x => (h.mfderivToContinuousLinearEquiv (by simp) x).surjective)
      seamSurfaceIntervals fun _ _ _ => rfl).symm
  · rcases hlow x with h1 | ⟨-, h2⟩ | ⟨h2, -⟩
    · linarith [(abs_lt.1 h1).2, (show 1 ≤ f x from hx)]
    · exact h2
    · linarith [(show 1 ≤ f x from hx)]
  · rcases hlow x with h1 | ⟨h2, -⟩ | ⟨-, h2⟩
    · linarith [(abs_lt.1 h1).1, (show f x ≤ -1 from hx)]
    · linarith [(show f x ≤ -1 from hx)]
    · exact h2

end FusionFieldTheory
