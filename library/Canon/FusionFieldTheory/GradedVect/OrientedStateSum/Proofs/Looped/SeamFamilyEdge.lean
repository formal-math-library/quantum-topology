/-
An edge between seam simplices along a motion of the surface.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.SeamExtension

/-!
# Edges between seam simplices

Two seam simplices of one closed manifold with one band, whose heights are on the same sides, are
the ends of an edge of bordisms cut at the seam when the framed surface of the first moves to that
of the second: the edge is the motion on the band and joins the two simplices outside it, and its
middle is the product of the motion with the middle interval.

## Main results

* `FusionFieldTheory.exists_seamFamilyEdge`: the edge.
-/

open Bundle Module Set Function CategoryTheory Simplicial HigherBord HigherCat BordismB
  HigherCat.NUpleSimplicialSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace FusionFieldTheory

section Derivatives

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- Forgetting coordinates filled up with zeros. -/
theorem padProd_leftInverse {r R : ℕ} (hr : r ≤ R) (n : ℕ) :
    Function.LeftInverse (padProd R r n) (padProd r R n) := fun u => by
  refine Prod.ext (funext fun k => ?_) rfl
  simp [padProd, padCLM, lt_of_lt_of_le k.2 hr]

/-- Horizontal vectors that are equal in the infinite space stay so with a height. -/
theorem extendZeroProd_withHeight_congr {r r' : ℕ} {v : (Fin r → ℝ) × (Fin 2 → ℝ)}
    {v' : (Fin r' → ℝ) × (Fin 2 → ℝ)} (h : extendZeroProd r 2 v = extendZeroProd r' 2 v')
    (c : ℝ) :
    extendZeroProd r 3 (withHeight r (v, c)) = extendZeroProd r' 3 (withHeight r' (v', c)) := by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  refine Prod.ext h1 ?_
  change (withHeight r (v, c)).2 = (withHeight r' (v', c)).2
  rw [withHeight_snd, withHeight_snd, show v.2 = v'.2 from h2]

/-- Maps that are equal in the infinite space have differentials that are. -/
theorem extendZeroProd_mfderiv_congr {r r' : ℕ} {f : S → (Fin r → ℝ) × (Fin 2 → ℝ)}
    {f' : S → (Fin r' → ℝ) × (Fin 2 → ℝ)} {y : S}
    (hf : MDifferentiableAt (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) f y)
    (hf' : MDifferentiableAt (𝓡 2) 𝓘(ℝ, (Fin r' → ℝ) × (Fin 2 → ℝ)) f' y)
    (h : ∀ z, extendZeroProd r 2 (f z) = extendZeroProd r' 2 (f' z))
    (u : TangentSpace (𝓡 2) y) :
    extendZeroProd r 2 (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) f y u) =
      extendZeroProd r' 2 (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r' → ℝ) × (Fin 2 → ℝ)) f' y u) := by
  have hl : r ≤ max r r' := le_max_left _ _
  have hr : r' ≤ max r r' := le_max_right _ _
  have he : padProd r (max r r') 2 ∘ f = padProd r' (max r r') 2 ∘ f' := funext fun z =>
    extendZeroProd_injective _ 2 (by
      simp only [Function.comp_apply, extendZeroProd_padProd hl, extendZeroProd_padProd hr, h z])
  have hd := congrArg (fun F => mfderiv (𝓡 2) 𝓘(ℝ, (Fin (max r r') → ℝ) × (Fin 2 → ℝ)) F y u) he
  refine (extendZeroProd_padProd hl 2 _).symm.trans (Eq.trans ?_ (extendZeroProd_padProd hr 2 _))
  exact congrArg (extendZeroProd _ 2)
    ((mfderiv_linear_comp _ hf u).symm.trans (hd.trans (mfderiv_linear_comp _ hf' u)))

/-- Near a point of a band on which a map is a product, its differential is that of the product. -/
theorem mfderiv_of_eventuallyEq_band {β : ℝ × S → M} {p : ℝ × S}
    (hβ : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) β p) {r N : ℕ}
    {e : S → (Fin r → ℝ) × (Fin 2 → ℝ)}
    (he : MDifferentiableAt (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e p.2)
    (C : (Fin r → ℝ) × (Fin 3 → ℝ) →L[ℝ] (Fin N → ℝ) × (Fin 3 → ℝ))
    {j : M → (Fin N → ℝ) × (Fin 3 → ℝ)}
    (hj : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, (Fin N → ℝ) × (Fin 3 → ℝ)) j (β p))
    (heq : j ∘ β =ᶠ[𝓝 p] fun q => C (withHeight r (e q.2, q.1)))
    (t : ℝ) (u : TangentSpace (𝓡 2) p.2) :
    mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin N → ℝ) × (Fin 3 → ℝ)) j (β p)
        (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) β p (t, u)) =
      C (withHeight r (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e p.2 u, t)) := by
  have h2 : HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡 2))
      𝓘(ℝ, ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ) (fun q : ℝ × S => (e q.2, q.1)) p
      (((mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e p.2).comp
        (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 2)))).prod
          (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 2)))) := by
    have h1 : HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ))
        (fun q : ℝ × S => e q.2) p
        ((mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e p.2).comp
          (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 2)))) :=
      he.hasMFDerivAt.comp p (hasMFDerivAt_snd p)
    have h3 : HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) (fun q : ℝ × S => q.1) p
        (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 2))) := hasMFDerivAt_fst p
    exact ⟨h1.1.prodMk h3.1, h1.2.prodMk h3.2⟩
  have h := (ContinuousLinearMap.hasMFDerivAt (C.comp (withHeight r))).comp p h2
  have h' := hj.hasMFDerivAt.comp p hβ.hasMFDerivAt
  exact DFunLike.congr_fun (hasMFDerivAt_unique h' (h.congr_of_eventuallyEq heq)) (t, u)

/-- Constant intervals restricted to an end are the intervals. -/
theorem spatial_spatial_const {k : ℕ} (I : IntSimplex k 0) (b : Fin 2) :
    (I.spatial fun _ : Fin (1 + 1) => (0 : Fin (0 + 1))).spatial (fun _ : Fin (0 + 1) => b) = I :=
  IntSimplex.ext (funext fun j => funext fun _ => congrArg (I.a j) (Subsingleton.elim _ _))
    (funext fun j => funext fun _ => congrArg (I.b j) (Subsingleton.elim _ _))

/-- The boxes of constant intervals. -/
theorem mem_boxFamily_spatial_const {K : Fin 3 → ℕ} (I : ∀ i, IntSimplex (K i) 0)
    (c : Fin 3 → ℝ) (s : ExtSimplex 1) :
    (c, s) ∈ boxFamily (fun i => (I i).spatial fun _ : Fin (1 + 1) => (0 : Fin (0 + 1))) ↔
      (c, ExtSimplex.vertex (0 : Fin 1)) ∈ boxFamily I := by
  simp only [boxFamily, mem_ofPred_eq, IntSimplex.spatial, ExtSimplex.eq_vertex_zero]

end Derivatives

variable {X Q : Type} [TopologicalSpace X]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
  [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 3) Q]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E]
  {pr : Q → X} {φ : Q → OrthonormalFrameB 3 E}
  {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [BoundarylessManifold (𝓡∂ 3) M]
  {S : Type} [TopologicalSpace S] [CompactSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 3) M} {oS : Manifold.Orientation (𝓡 2) S}
  {r r' R R' R₂ : ℕ} {e : S → (Fin r → ℝ) × (Fin 2 → ℝ)} {e' : S → (Fin r' → ℝ) × (Fin 2 → ℝ)}
  {g : S → X} {A : ∀ y, ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E (g y)}
  {g' : S → X} {A' : ∀ y, ((Fin r' → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E (g' y)}
  {β : ℝ × S → M} {j : M → (Fin R → ℝ) × (Fin 3 → ℝ)} {j' : M → (Fin R' → ℝ) × (Fin 3 → ℝ)}
  {σ : StrSimplex (EuclideanSpace ℝ (Fin 3)) E R 3 3 seamSteps 0}
  {σ' : StrSimplex (EuclideanSpace ℝ (Fin 3)) E R' 3 3 seamSteps 0}
  {H : (Fin 1 → ℝ) → S → (Fin R₂ → ℝ) × (Fin 2 → ℝ)} {gt : (Fin 1 → ℝ) × S → X}
  {At : ∀ q, ((Fin R₂ → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E (gt q)}

/-- **An edge between two seam simplices along a motion of the surface.** -/
theorem exists_seamFamilyEdge
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 3 :
      Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr φ)
    (hβ : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) ∞ β) (hβi : Function.Injective β)
    (hpos : ∀ (p : ℝ × S) (b : Basis (Fin 2) ℝ (TangentSpace (𝓡 2) p.2)),
      (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = oS.toFun p.2 →
        ∃ c : Basis (Fin 3) ℝ (TangentSpace (𝓡∂ 3) (β p)),
          (c.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun (β p) ∧
          c 0 = mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) β p ((0 : ℝ), b 0) ∧
          c 1 = mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) β p ((0 : ℝ), b 1) ∧
          c 2 = mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) β p
            ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))))
    (he : ContMDiff (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) ∞ e)
    (he' : ContMDiff (𝓡 2) 𝓘(ℝ, (Fin r' → ℝ) × (Fin 2 → ℝ)) ∞ e')
    (hσ : IsSeamSimplex φ o e g A β j σ) (hσ' : IsSeamSimplex φ o e' g' A' β j' σ')
    (hup : ∀ x, 1 ≤ (j x).2 2 → 1 ≤ (j' x).2 2) (hlow : ∀ x, (j x).2 2 ≤ -1 → (j' x).2 2 ≤ -1)
    (hH : ContMDiff (𝓘(ℝ, Fin 1 → ℝ).prod (𝓡 2)) 𝓘(ℝ, (Fin R₂ → ℝ) × (Fin 2 → ℝ)) ∞
      (fun q : (Fin 1 → ℝ) × S => H q.1 q.2))
    (hHi : ∀ s, Function.Injective (H s))
    (hHd : ∀ s y, Function.Injective
      (mfderiv (𝓡 2) 𝓘(ℝ, (Fin R₂ → ℝ) × (Fin 2 → ℝ)) (H s) y))
    (hH0 : ∀ s y, (H s y).2 = 0) (hgt : Continuous gt)
    (hAt : Continuous fun z : ((Fin 1 → ℝ) × S) × (((Fin R₂ → ℝ) × (Fin 2 → ℝ)) × ℝ) =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) (gt z.1) (At z.1 z.2))
    (hfr : ∀ s, IsFraming φ oS (H s) (fun y => gt (s, y)) fun y => At (s, y))
    (h₀ : ∀ s : Fin 1 → ℝ, s 0 ≤ 1 / 3 → ∀ y,
      extendZeroProd R₂ 2 (H s y) = extendZeroProd r 2 (e y) ∧ ∀ u c,
      (⟨gt (s, y), At (s, y) (mfderiv (𝓡 2) 𝓘(ℝ, (Fin R₂ → ℝ) × (Fin 2 → ℝ)) (H s) y u, c)⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin 3)) E) =
        ⟨g y, A y (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e y u, c)⟩)
    (h₁ : ∀ s : Fin 1 → ℝ, 2 / 3 ≤ s 0 → ∀ y,
      extendZeroProd R₂ 2 (H s y) = extendZeroProd r' 2 (e' y) ∧ ∀ u c,
      (⟨gt (s, y), At (s, y) (mfderiv (𝓡 2) 𝓘(ℝ, (Fin R₂ → ℝ) × (Fin 2 → ℝ)) (H s) y u, c)⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin 3)) E) =
        ⟨g' y, A' y (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r' → ℝ) × (Fin 2 → ℝ)) e' y u, c)⟩)
    (t t' : StableStrTuple (EuclideanSpace ℝ (Fin 3)) E 3 3 1 seamSteps 0)
    (htI : t.1.1 = seamIntervals) (htG : t.1.2 0 = σ.graphInf)
    (htI' : t'.1.1 = seamIntervals) (htG' : t'.1.2 0 = σ'.graphInf) :
    ∃ γ : StableStrTuple (EuclideanSpace ℝ (Fin 3)) E 3 3 1 seamSteps 1,
      (γ.1.1 = fun i => (seamIntervals i).spatial fun _ : Fin (1 + 1) => (0 : Fin (0 + 1))) ∧
      γ.spatial (fun _ : Fin (0 + 1) => (0 : Fin 2)) = t ∧
      γ.spatial (fun _ : Fin (0 + 1) => (1 : Fin 2)) = t' ∧
      (∀ y ∈ GraphInf.support (EuclideanSpace ℝ (Fin 3)) E (γ.1.2 0),
        y.2.1 0 = 0 ∧ y.2.1 1 = 0 ∧ |y.2.1 2| < 4) ∧
      (γ.reindex seamMiddle).1.2 0 = productGraph H
        (fun i => (seamSurfaceIntervals i).spatial fun _ : Fin (1 + 1) => (0 : Fin (0 + 1)))
        (fun q => gt (q.1, q.2.1)) fun q => At (q.1, q.2.1) := by
  classical
  have hti : IsBordismImage φ o t j := hσ.isBordismImage t htI htG
  have hti' : IsBordismImage φ o t' j' := hσ'.isBordismImage t' htI' htG'
  obtain ⟨⟨hj, hji, hjd⟩, hc, -, -, ⟨hband, honly, heq, hwide⟩, -⟩ := hσ
  obtain ⟨⟨hj', hji', hjd'⟩, hc', -, -, ⟨hband', -, heq', hwide'⟩, -⟩ := hσ'
  have hHs : ∀ s, ContMDiff (𝓡 2) 𝓘(ℝ, (Fin R₂ → ℝ) × (Fin 2 → ℝ)) ∞ (H s) := fun s =>
    (hH.comp (contMDiff_const.prodMk contMDiff_id) :)
  -- the band
  have hemb : Topology.IsOpenEmbedding β :=
    hβ.isLocalHomeomorph.isOpenEmbedding_of_injective hβi
  let V : Set M := β '' {p | |p.1| < 5 / 8}
  let K : Set M := β '' {p | |p.1| ≤ 1 / 2}
  have hV : IsOpen V := hemb.isOpenMap _ (isOpen_lt continuous_fst.abs continuous_const)
  have hK : IsCompact K := by
    refine IsCompact.image ?_ hemb.continuous
    have h : ({p | |p.1| ≤ 1 / 2} : Set (ℝ × S)) = Icc (-(1 / 2) : ℝ) (1 / 2) ×ˢ univ := by
      ext p
      simp [abs_le]
    rw [h]
    exact isCompact_Icc.prod isCompact_univ
  have hKV : K ⊆ V := image_mono fun p (hp : |p.1| ≤ 1 / 2) => lt_of_le_of_lt hp (by norm_num)
  -- the plateaus
  let μ : (Fin 1 → ℝ) → ℝ := fun s => Real.smoothTransition (3 * s 0 - 1)
  have hμ : ContDiff ℝ ∞ μ := Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (contDiff_apply ℝ ℝ (0 : Fin 1))).sub contDiff_const)
  have hμ₀ : ∀ s, μ s = 0 → s 0 ≤ 1 / 3 := fun s hs => by
    by_contra h
    exact (Real.smoothTransition.pos_of_pos (show 0 < 3 * s 0 - 1 by linarith)).ne' hs
  have hμ₁ : ∀ s, μ s = 1 → 2 / 3 ≤ s 0 := fun s hs => by
    by_contra h
    exact (Real.smoothTransition.lt_one_of_lt_one (show 3 * s 0 - 1 < 1 by linarith)).ne hs
  let JB : (Fin 1 → ℝ) → M → (Fin R₂ → ℝ) × (Fin 3 → ℝ) := fun s =>
    Function.extend β (fun p => withHeight R₂ (H s p.2, p.1)) 0
  have hJB : ∀ s p, JB s (β p) = withHeight R₂ (H s p.2, p.1) := fun s p =>
    hβi.extend_apply _ _ _
  have hBbdd : Bornology.IsBounded
      ((fun q : (Fin 1 → ℝ) × M => (JB q.1 q.2).1) '' (univ ×ˢ V)) := by
    refine (((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod isCompact_univ).image
      (continuous_fst.comp (hH.continuous.comp
        ((continuous_pi fun _ => continuous_fst).prodMk continuous_snd)))).isBounded.subset ?_
    rintro _ ⟨⟨s, _⟩, ⟨-, ⟨p, -, rfl⟩⟩, rfl⟩
    refine ⟨((projIcc (0 : ℝ) 1 zero_le_one (s 0) : ℝ), p.2),
      ⟨(projIcc (0 : ℝ) 1 zero_le_one (s 0)).2, mem_univ _⟩, ?_⟩
    refine Eq.trans ?_ (congrArg Prod.fst (hJB s p)).symm
    change (H (fun _ => (projIcc (0 : ℝ) 1 zero_le_one (s 0) : ℝ)) p.2).1 = (H s p.2).1
    refine congrArg Prod.fst (extendZeroProd_injective R₂ 2 ?_)
    rcases le_total (s 0) 0 with h | h
    · rw [projIcc_of_le_left _ h, (h₀ _ (by norm_num) _).1, (h₀ s (by linarith) _).1]
    rcases le_total 1 (s 0) with h' | h'
    · rw [projIcc_of_right_le _ h', (h₁ _ (by norm_num) _).1, (h₁ s (by linarith) _).1]
    · rw [projIcc_of_mem _ ⟨h, h'⟩, ← funext fun i : Fin 1 => congrArg s (Subsingleton.elim i 0)]
  obtain ⟨N, J, χ, U, hR₂, hR, hR', hJ, hJi, hJd, hJb, hJ₀, hJ₁, hχ, hχ0, hJ2, hU, hKU, hUV,
      hJU⟩ :=
    exists_family_extension hj hji hjd hj' hji' hjd' hμ
      (fun s => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩) hV hK hKV
      (JB := JB)
      (by
        rintro ⟨s, m⟩ ⟨-, hm⟩
        obtain ⟨p, -, rfl⟩ := hm
        have hl := (hβ p).localInverse_contMDiffAt
        have hq : ContMDiffAt (𝓘(ℝ, Fin 1 → ℝ).prod (𝓡∂ 3))
            ((𝓘(ℝ, Fin 1 → ℝ)).prod (𝓘(ℝ, ℝ).prod (𝓡 2))) ∞
            (fun q : (Fin 1 → ℝ) × M => (q.1, (hβ p).localInverse q.2)) (s, β p) :=
          contMDiffAt_fst.prodMk (hl.comp (s, β p) contMDiffAt_snd)
        have hF : ContMDiff ((𝓘(ℝ, Fin 1 → ℝ)).prod (𝓘(ℝ, ℝ).prod (𝓡 2)))
            𝓘(ℝ, (Fin R₂ → ℝ) × (Fin 3 → ℝ)) ∞
            (fun q : (Fin 1 → ℝ) × ℝ × S => withHeight R₂ (H q.1 q.2.2, q.2.1)) :=
          (withHeight R₂).contMDiff.comp ((hH.comp (contMDiff_fst.prodMk
            (contMDiff_snd.comp contMDiff_snd))).prodMk_space (contMDiff_fst.comp contMDiff_snd))
        refine (((hF.contMDiffAt).comp _ hq).congr_of_eventuallyEq ?_).contMDiffWithinAt
        filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
          ((hβ p).localInverse.open_source.mem_nhds (hβ p).localInverse_mem_source)] with q hq'
        exact (congrArg (JB q.1) ((hβ p).localInverse_right_inv hq').symm).trans (hJB q.1 _))
      (fun s x hx y hy hxy => by
        obtain ⟨p, -, rfl⟩ := hx
        obtain ⟨q, -, rfl⟩ := hy
        rw [hJB, hJB] at hxy
        obtain ⟨h2, h1⟩ := Prod.mk.inj (withHeight_injective hxy)
        exact congrArg β (Prod.ext h1 (hHi s h2)))
      (fun s x hx => by
        obtain ⟨p, -, rfl⟩ := hx
        have hd : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, (Fin R₂ → ℝ) × (Fin 3 → ℝ)) (JB s) (β p) := by
          refine ((((withHeight R₂).contMDiff.comp (((hHs s).comp contMDiff_snd).prodMk_space
            contMDiff_fst)).mdifferentiableAt (by simp)).comp (β p)
              ((hβ p).localInverse_mdifferentiableAt (by simp))).congr_of_eventuallyEq ?_
          filter_upwards [(hβ p).localInverse.open_source.mem_nhds
            (hβ p).localInverse_mem_source] with y hy
          exact (congrArg (JB s) ((hβ p).localInverse_right_inv hy).symm).trans (hJB s _)
        have hs := fun a u => mfderiv_of_eventuallyEq_band ((hβ p).mdifferentiableAt (by simp))
          ((hHs s).mdifferentiableAt (by simp)) (ContinuousLinearMap.id ℝ _) hd
          (Filter.Eventually.of_forall fun q => hJB s q) a u
        intro v w hvw
        obtain ⟨⟨a, u⟩, rfl⟩ := ((hβ p).mfderivToContinuousLinearEquiv (by simp)).surjective v
        obtain ⟨⟨a', u'⟩, rfl⟩ := ((hβ p).mfderivToContinuousLinearEquiv (by simp)).surjective w
        have h := withHeight_injective ((hs a u).symm.trans (hvw.trans (hs a' u')))
        obtain ⟨h2, rfl⟩ := Prod.mk.inj h
        rw [hHd s p.2 h2])
      hBbdd
      (fun s hs m hm => by
        obtain ⟨p, hp, rfl⟩ := hm
        rw [hJB, heq p ((le_of_lt hp).trans (by norm_num))]
        exact extendZeroProd_withHeight_congr (h₀ s (hμ₀ s hs) p.2).1 _)
      (fun s hs m hm => by
        obtain ⟨p, hp, rfl⟩ := hm
        rw [hJB, heq' p ((le_of_lt hp).trans (by norm_num))]
        exact extendZeroProd_withHeight_congr (h₁ s (hμ₁ s hs) p.2).1 _)
  have hJs : ∀ s, ContMDiff (𝓡∂ 3) 𝓘(ℝ, (Fin N → ℝ) × (Fin 3 → ℝ)) ∞ (J s) := fun s =>
    (hJ.comp (contMDiff_const.prodMk contMDiff_id) :)
  -- the height of the family
  have hcoord : ∀ s m (i : Fin 3), (J s m).2 i = χ m * (JB s m).2 i +
      (1 - χ m) * ((1 - μ s) * (j m).2 i + μ s * (j' m).2 i) := fun s m i => by
    rw [hJ2]
    simp
    ring
  have hJBV : ∀ s m, χ m ≠ 0 → ∃ p : ℝ × S, |p.1| < 5 / 8 ∧ β p = m ∧
      (JB s m).2 = ![0, 0, p.1] := fun s m hm => by
    obtain ⟨p, hp, rfl⟩ : m ∈ V := by
      by_contra h
      exact hm (hχ0 m h)
    refine ⟨p, hp, rfl, ?_⟩
    rw [hJB, withHeight_snd, hH0]
    rfl
  have hmid : ∀ s (p : ℝ × S), |p.1| ≤ 1 → (J s (β p)).2 2 = p.1 := fun s p hp => by
    rw [hcoord, hband p hp, hband' p hp]
    rcases eq_or_ne (χ (β p)) 0 with h | h
    · rw [h]
      ring
    · obtain ⟨q, -, hq, h2⟩ := hJBV s _ h
      obtain rfl := hβi hq
      rw [h2, show (![0, 0, q.1] : Fin 3 → ℝ) 2 = q.1 from rfl]
      ring
  have hJc : ∀ s m, (J s m).2 0 = 0 ∧ (J s m).2 1 = 0 ∧ |(J s m).2 2| < 4 := fun s m => by
    obtain ⟨hχl, hχu⟩ := hχ m
    have hμl : 0 ≤ μ s := Real.smoothTransition.nonneg _
    have hμu : μ s ≤ 1 := Real.smoothTransition.le_one _
    obtain ⟨hl, hu⟩ := abs_lt.1 (hc m).2.2
    obtain ⟨hl', hu'⟩ := abs_lt.1 (hc' m).2.2
    have hmix : abs ((1 - μ s) * (j m).2 2 + μ s * (j' m).2 2) < 4 := by
      rw [abs_lt]
      rcases hμl.eq_or_lt with h | h
      · rw [← h]
        constructor <;> linarith
      · constructor <;> nlinarith
    rcases eq_or_ne (χ m) 0 with h | h
    · refine ⟨?_, ?_, ?_⟩
      · rw [hcoord, h, (hc m).1, (hc' m).1]; ring
      · rw [hcoord, h, (hc m).2.1, (hc' m).2.1]; ring
      · rwa [hcoord, h, zero_mul, zero_add, sub_zero, one_mul]
    · obtain ⟨p, hp, rfl, h2⟩ := hJBV s m h
      refine ⟨?_, ?_, ?_⟩
      · rw [hcoord, h2, (hc _).1, (hc' _).1]
        simp
      · rw [hcoord, h2, (hc _).2.1, (hc' _).2.1]
        simp
      · rw [hmid s p (by linarith [abs_nonneg p.1])]
        linarith
  have honlyJ : ∀ s m, |(J s m).2 2| ≤ 1 / 2 → ∃ p : ℝ × S, |p.1| ≤ 1 / 2 ∧ β p = m := by
    intro s m hm
    by_cases h : |(j m).2 2| < 1
    · obtain ⟨p, hp, rfl⟩ := honly m h
      rw [hmid s p hp.le] at hm
      exact ⟨p, hm, rfl⟩
    · exfalso
      have hχm : χ m = 0 := by
        by_contra hne
        obtain ⟨p, hp, rfl, -⟩ := hJBV s m hne
        rw [hband p (by linarith)] at h
        exact h (by linarith)
      have hμl : 0 ≤ μ s := Real.smoothTransition.nonneg _
      have hμu : μ s ≤ 1 := Real.smoothTransition.le_one _
      rw [hcoord, hχm] at hm
      obtain ⟨hm1, hm2⟩ := abs_le.1 hm
      rcases le_abs'.1 (not_lt.1 h) with h' | h'
      · have h2 := hlow m h'
        nlinarith [mul_le_mul_of_nonneg_left h2 hμl,
          mul_le_mul_of_nonneg_left h' (sub_nonneg.2 hμu)]
      · have h2 := hup m h'
        nlinarith [mul_le_mul_of_nonneg_left h2 hμl,
          mul_le_mul_of_nonneg_left h' (sub_nonneg.2 hμu)]
  have hJband : ∀ s (p : ℝ × S), β p ∈ U →
      J s (β p) = padProd R₂ N 3 (withHeight R₂ (H s p.2, p.1)) := fun s p hp => by
    rw [(hJU s _ hp).2, hJB]
  have hdJ : ∀ s (p : ℝ × S), β p ∈ U → ∀ (a : ℝ) (u : EuclideanSpace ℝ (Fin 2)),
      mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin N → ℝ) × (Fin 3 → ℝ)) (J s) (β p)
          (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) β p (a, u)) =
        padProd R₂ N 3 (withHeight R₂
          (mfderiv (𝓡 2) 𝓘(ℝ, (Fin R₂ → ℝ) × (Fin 2 → ℝ)) (H s) p.2 u, a)) := fun s p hp a u => by
    refine mfderiv_of_eventuallyEq_band ((hβ p).mdifferentiableAt (by simp))
      ((hHs s).mdifferentiableAt (by simp)) (padProd R₂ N 3) ((hJs s).mdifferentiableAt (by simp))
      ?_ a u
    filter_upwards [(hU.preimage hemb.continuous).mem_nhds hp] with q hq
    exact hJband s q hq
  -- the structure of the band
  have : Nonempty X := hφ.2.1.1.map pr
  let Z : (Fin 1 → ℝ) × M → Σ x : X, ((Fin N → ℝ) × (Fin 3 → ℝ) →ₗ[ℝ] E x) := fun q =>
    Function.extend β (fun p : ℝ × S => (⟨gt (q.1, p.2), (At (q.1, p.2)).comp
        ((heightSplit R₂).comp (padProd N R₂ 3)).toLinearMap⟩ :
          Σ x : X, ((Fin N → ℝ) × (Fin 3 → ℝ) →ₗ[ℝ] E x)))
      (fun _ => ⟨Classical.arbitrary X, 0⟩) q.2
  have hZ : ∀ s p w, (⟨(Z (s, β p)).1, (Z (s, β p)).2 w⟩ :
      TotalSpace (EuclideanSpace ℝ (Fin 3)) E) =
        ⟨gt (s, p.2), At (s, p.2) (heightSplit R₂ (padProd N R₂ 3 w))⟩ := fun s p w =>
    congrArg (fun z : Σ x : X, ((Fin N → ℝ) × (Fin 3 → ℝ) →ₗ[ℝ] E x) =>
      (⟨z.1, z.2 w⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E)) (hβi.extend_apply _ _ p)
  have hAJ : ∀ s (p : ℝ × S), β p ∈ U → ∀ (a : ℝ) (u : EuclideanSpace ℝ (Fin 2)),
      (⟨(Z (s, β p)).1, (Z (s, β p)).2 (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin N → ℝ) × (Fin 3 → ℝ)) (J s)
          (β p) (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) β p (a, u)))⟩ :
            TotalSpace (EuclideanSpace ℝ (Fin 3)) E) =
        ⟨gt (s, p.2), At (s, p.2)
          (mfderiv (𝓡 2) 𝓘(ℝ, (Fin R₂ → ℝ) × (Fin 2 → ℝ)) (H s) p.2 u, a)⟩ := by
    intro s p hp a u
    rw [hdJ s p hp a u, hZ]
    exact congrArg (fun w => TotalSpace.mk' _ (gt (s, p.2)) (At (s, p.2) w))
      ((congrArg (heightSplit R₂) (padProd_leftInverse hR₂ 3 _)).trans (heightSplit_withHeight _))
  have hextd : ∀ s (p : ℝ × S), β p ∈ U → ∀ (a : ℝ) (u : EuclideanSpace ℝ (Fin 2)),
      extendZeroProd N 3 (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin N → ℝ) × (Fin 3 → ℝ)) (J s) (β p)
          (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) β p (a, u))) =
        extendZeroProd R₂ 3 (withHeight R₂
          (mfderiv (𝓡 2) 𝓘(ℝ, (Fin R₂ → ℝ) × (Fin 2 → ℝ)) (H s) p.2 u, a)) := fun s p hp a u =>
    (congrArg (extendZeroProd N 3) (hdJ s p hp a u)).trans (extendZeroProd_padProd hR₂ 3 _)
  -- the intervals
  let I : ∀ i : Fin 3, IntSimplex (seamSteps i) 1 := fun i =>
    (seamIntervals i).spatial fun _ : Fin (1 + 1) => (0 : Fin (0 + 1))
  have hboxI : ∀ s m, (familyPoint J (s, m)).2 ∈ boxFamily I := fun s m =>
    (mem_boxFamily_spatial_const seamIntervals _ _).2
      (mem_boxFamily_seamIntervals (hJc s m).1 (hJc s m).2.1 (hJc s m).2.2)
  have hμz : μ (fun _ => 0) = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
  have hμo : μ (fun _ => 1) = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  have hVU : ∀ m ∈ U, ∃ p : ℝ × S, |p.1| < 5 / 8 ∧ β p = m := fun m hm => hUV hm
  have hpt : ∀ {R₀ : ℕ} {k : M → (Fin R₀ → ℝ) × (Fin 3 → ℝ)} (hk : R₀ ≤ N) (m : M),
      Total.toInf ((padProd R₀ N 3 (k m)).1, (padProd R₀ N 3 (k m)).2,
        ExtSimplex.vertex (0 : Fin 1)) = (ambientPoint k m).toInf := fun hk m =>
    toInf_padProd hk 3 _ _
  obtain ⟨γ, hγI, hγ₀, hγ₁, hγM, hγv⟩ := exists_edge_of_family (n := 3) (φ := φ) (o := o)
    (p := t) (p' := t') hφ I
    (fun i => by rw [htI]; exact spatial_spatial_const _ _)
    (fun i => by rw [htI']; exact spatial_spatial_const _ _)
    J hJ hJi hJd hJb
    (fun q hq => absurd (BoundarylessManifold.isInteriorPoint (x := q.2))
      (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint q.2 |>.1 hq))
    (fun s m _ i k ha hb w => by
      refine exists_seamCut (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin N → ℝ) × (Fin 3 → ℝ)) (J s) m).toLinearMap
        (hJc s m).1 (hJc s m).2.1 (hJc s m).2.2 (fun hm => ?_)
        (le_of_eq_of_le (congrArg ((seamIntervals i).a k) (Subsingleton.elim _ _)) ha)
        (hb.trans_eq (congrArg ((seamIntervals i).b k) (Subsingleton.elim _ _))) w
      obtain ⟨p, hp, rfl⟩ := honlyJ s m hm
      refine ⟨mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) β p
        ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))), ?_⟩
      have h := congrArg (fun w : (ℕ → ℝ) × (Fin 3 → ℝ) => w.2 2)
        (hextd s p (hKU ⟨p, hp, rfl⟩) 1 0)
      refine ne_of_eq_of_ne (h.trans ?_) one_ne_zero
      exact congrFun (withHeight_snd _ _) 2)
    (by rw [hJ₀ _ hμz]; exact hti.pad hR fun m => hj.mdifferentiableAt (by simp))
    (by rw [hJ₁ _ hμo]; exact hti'.pad hR' fun m => hj'.mdifferentiableAt (by simp))
    (V := U) hU hK hKU
    (fun m _ => by
      rw [htI]
      exact mem_boxFamily_seamIntervals (hJc _ m).1 (hJc _ m).2.1 (hJc _ m).2.2)
    (fun m _ => by
      rw [htI']
      exact mem_boxFamily_seamIntervals (hJc _ m).1 (hJc _ m).2.1 (hJc _ m).2.2)
    (fun q => (Z q).1) (fun q => (Z q).2)
    (by
      rw [continuousOn_iff_continuous_domRestrict]
      let bi : U → ℝ × S := fun m => hemb.isEmbedding.toHomeomorph.symm
        ⟨m, image_subset_range _ _ (hUV m.2)⟩
      have hbi : ∀ m : U, β (bi m) = m := fun m => congrArg Subtype.val
        (hemb.isEmbedding.toHomeomorph.apply_symm_apply ⟨m.1, image_subset_range _ _ (hUV m.2)⟩)
      have hbic : Continuous bi := hemb.isEmbedding.toHomeomorph.symm.continuous.comp
        (continuous_subtype_val.subtype_mk _)
      let D := {w : ((Fin 1 → ℝ) × M) × ((Fin N → ℝ) × (Fin 3 → ℝ)) //
        w ∈ ((univ : Set (Fin 1 → ℝ)) ×ˢ U) ×ˢ (univ : Set ((Fin N → ℝ) × (Fin 3 → ℝ)))}
      have hm : Continuous fun w : D => bi ⟨w.1.1.2, w.2.1.2⟩ := hbic.comp
        ((continuous_snd.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk _)
      refine (hAt.comp ((((continuous_fst.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp hm)) : Continuous fun w : D =>
          (w.1.1.1, (bi ⟨w.1.1.2, w.2.1.2⟩).2)).prodMk ((heightSplit R₂).continuous.comp
            ((padProd N R₂ 3).continuous.comp
              (continuous_snd.comp continuous_subtype_val))))).congr fun w => ?_
      refine (hZ w.1.1.1 (bi ⟨w.1.1.2, w.2.1.2⟩) w.1.2).symm.trans ?_
      exact congrArg (fun m => TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) (Z (w.1.1.1, m)).1
        ((Z (w.1.1.1, m)).2 w.1.2)) (hbi _))
    (fun s m hm => by
      obtain ⟨p, -, rfl⟩ := hVU m hm
      let e₂ : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))) ≃ Fin 2 :=
        finCongr finrank_euclideanSpace_fin
      obtain ⟨bb, hbb⟩ : ∃ bb : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ
          (TangentSpace (𝓡 2) p.2), bb.orientation = oS.toFun p.2 := by
        have : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) := e₂.nonempty
        have : FiniteDimensional ℝ (TangentSpace (𝓡 2) p.2) :=
          inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 2)))
        exact ⟨Orientation.someBasis (oS.toFun p.2) (Fintype.card_fin _),
          Orientation.someBasis_orientation _ _⟩
      obtain ⟨c, hco, hc0, hc1, hc2⟩ := hpos p (bb.reindex e₂) (by
        rw [← hbb]
        congr 1
        ext i
        simp [e₂])
      obtain ⟨y, hy⟩ := (hfr s).2.2 p.2 bb hbb
      refine ⟨c, y, hco, fun i => Eq.trans ?_ (hy i)⟩
      fin_cases i
      · change (⟨(Z (s, β p)).1, (Z (s, β p)).2 (mfderiv _ _ (J s) (β p) (c 0))⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin 3)) E) = _
        rw [hc0]
        refine (hAJ s p hm 0 _).trans ?_
        simp [e₂]
        rfl
      · change (⟨(Z (s, β p)).1, (Z (s, β p)).2 (mfderiv _ _ (J s) (β p) (c 1))⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin 3)) E) = _
        rw [hc1]
        refine (hAJ s p hm 0 _).trans ?_
        simp [e₂]
        rfl
      · change (⟨(Z (s, β p)).1, (Z (s, β p)).2 (mfderiv _ _ (J s) (β p) (c 2))⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin 3)) E) = _
        rw [hc2]
        refine (hAJ s p hm 1 0).trans ?_
        exact congrArg (fun v => TotalSpace.mk' _ (gt (s, p.2)) (At (s, p.2) (v, 1))) (map_zero _))
    (fun s hs m hm _ v => by
      obtain ⟨p, hp, rfl⟩ := hVU m hm
      obtain ⟨⟨a, u⟩, rfl⟩ := ((hβ p).mfderivToContinuousLinearEquiv (by simp)).surjective v
      rw [htG]
      refine Set.mem_of_eq_of_mem ?_ (hwide p hp.le a u)
      refine Prod.ext (Prod.ext ?_ ?_) ?_
      · rw [hJ₀ _ hμz]
        exact hpt hR _
      · refine (hextd _ p hm a u).trans (extendZeroProd_withHeight_congr
          (extendZeroProd_mfderiv_congr ((hHs _).mdifferentiableAt (by simp))
            (he.mdifferentiableAt (by simp)) (fun z => (h₀ _ (by norm_num) z).1) u) a)
      · exact (hAJ _ p hm a u).trans ((h₀ _ hs.le p.2).2 u a))
    (fun s hs m hm _ v => by
      obtain ⟨p, hp, rfl⟩ := hVU m hm
      obtain ⟨⟨a, u⟩, rfl⟩ := ((hβ p).mfderivToContinuousLinearEquiv (by simp)).surjective v
      rw [htG']
      refine Set.mem_of_eq_of_mem ?_ (hwide' p hp.le a u)
      refine Prod.ext (Prod.ext ?_ ?_) ?_
      · rw [hJ₁ _ hμo]
        exact hpt hR' _
      · refine (hextd _ p hm a u).trans (extendZeroProd_withHeight_congr
          (extendZeroProd_mfderiv_congr ((hHs _).mdifferentiableAt (by simp))
            (he'.mdifferentiableAt (by simp)) (fun z => (h₁ _ (by norm_num) z).1) u) a)
      · exact (hAJ _ p hm a u).trans ((h₁ _ hs.le p.2).2 u a))
    (fun s m hm v => by
      obtain ⟨p, hp, rfl⟩ := hm
      have hU' : β p ∈ U := hKU ⟨p, hp, rfl⟩
      obtain ⟨⟨a, u⟩, rfl⟩ := ((hβ p).mfderivToContinuousLinearEquiv (by simp)).surjective v
      refine (hAJ s p hU' a u).trans (Eq.trans ?_ (hAJ _ p hU' a u).symm)
      rcases le_total (s 0) 0 with h | h
      · rw [projIcc_of_le_left _ h, (h₀ _ (by linarith) p.2).2 u a, (h₀ _ (by norm_num) p.2).2 u a]
      rcases le_total 1 (s 0) with h' | h'
      · rw [projIcc_of_right_le _ h', (h₁ _ (by linarith) p.2).2 u a,
          (h₁ _ (by norm_num) p.2).2 u a]
      · rw [projIcc_of_mem _ ⟨h, h'⟩,
          ← funext fun i : Fin 1 => congrArg s (Subsingleton.elim i 0)])
  refine ⟨γ, hγI, hγ₀, hγ₁, fun y hy => ?_, ?_⟩
  · obtain ⟨⟨s, m⟩, -, rfl⟩ := hγM.le hy
    exact hJc s m
  -- the middle
  let Is : ∀ i : Fin 3, IntSimplex (surfaceSteps i) 1 := fun i =>
    (seamSurfaceIntervals i).spatial fun _ : Fin (1 + 1) => (0 : Fin (0 + 1))
  obtain ⟨σs, -, hσs, -⟩ := exists_surfaceSimplex hH hHi hHd Is (by
      refine hBbdd.subset ?_
      rintro _ ⟨⟨s, y⟩, rfl⟩
      refine ⟨(s, β (0, y)), ⟨mem_univ _, _, show |(0 : ℝ)| < 5 / 8 by norm_num, rfl⟩, ?_⟩
      exact congrArg Prod.fst (hJB s (0, y)))
    (fun s y => by
      rw [hH0]
      exact ⟨show (-1 : ℝ) < 0 by norm_num, show (0 : ℝ) < 1 by norm_num⟩)
    (fun s y => by
      rw [hH0]
      exact ⟨show (-1 : ℝ) < 0 by norm_num, show (0 : ℝ) < 1 by norm_num⟩)
    (g := fun q => gt (q.1, q.2.1)) (hgt.comp (continuous_fst.prodMk
      (continuous_fst.comp continuous_snd))) (fun q => At (q.1, q.2.1))
    (hAt.comp (((continuous_fst.comp continuous_fst).prodMk
      (continuous_fst.comp (continuous_snd.comp continuous_fst))).prodMk continuous_snd))
    fun q u c hq => (hfr q.1).eq_zero q.2.1 u c hq
  have hmbox : ∀ s m, (familyPoint J (s, m)).2 ∈
      boxFamily (fun i => (I i).reindex (seamMiddle i)) ↔ |(J s m).2 2| < 1 / 2 := fun s m => by
    refine ⟨fun h => abs_lt.2 (h 2), fun h i => ?_⟩
    fin_cases i
    · exact ⟨(show (-2 : ℝ) < (J s m).2 0 by rw [(hJc s m).1]; norm_num),
        (show (J s m).2 0 < 2 by rw [(hJc s m).1]; norm_num)⟩
    · exact ⟨(show (-2 : ℝ) < (J s m).2 1 by rw [(hJc s m).2.1]; norm_num),
        (show (J s m).2 1 < 2 by rw [(hJc s m).2.1]; norm_num)⟩
    · exact abs_lt.1 h
  have hpoint : ∀ s (p : ℝ × S), β p ∈ U →
      (familyPoint J (s, β p)).toInf = (productPoint H (s, p.2, p.1)).toInf := fun s p hp => by
    have h : extendZeroProd N 3 (J s (β p)) =
        extendZeroProd R₂ 3 (withHeight R₂ (H s p.2, p.1)) := by
      rw [hJband s p hp, extendZeroProd_padProd hR₂]
    exact congrArg (fun w : (ℕ → ℝ) × (Fin 3 → ℝ) => ((w.1, w.2, timePoint s) : TotalInf 3 1)) h
  have hmidI : ∀ z : GraphInf (EuclideanSpace ℝ (Fin 3)) E 3 1,
      z ∈ (γ.reindex seamMiddle).1.2 0 ↔
        z ∈ γ.1.2 0 ∧ z.1.1.2 ∈ boxFamily (fun i => (I i).reindex (seamMiddle i)) := fun z => by
    change z ∈ γ.1.2 0 ∧ z.1.1.2 ∈ boxFamily (fun i => (γ.1.1 i).reindex (seamMiddle i)) ↔ _
    rw [hγI]
  have hsupp : ∀ y, y ∈ GraphInf.support (EuclideanSpace ℝ (Fin 3)) E
      ((γ.reindex seamMiddle).1.2 0) ↔
        ∃ s, ∃ p : ℝ × S, |p.1| < 1 / 2 ∧ (familyPoint J (s, β p)).toInf = y := fun y => by
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨hz1, hz2⟩ := (hmidI z).1 hz
      obtain ⟨⟨s, m⟩, -, hsm⟩ := hγM.le ⟨z, hz1, rfl⟩
      rw [show z.1.1.2 = (familyPoint J (s, m)).2 from
        (congrArg (fun y : TotalInf 3 1 => y.2) hsm).symm] at hz2
      have h := (hmbox s m).1 hz2
      obtain ⟨p, hp, rfl⟩ := honlyJ s m h.le
      rw [hmid s p (by linarith)] at h
      exact ⟨s, p, h, hsm⟩
    · rintro ⟨s, p, hp, rfl⟩
      obtain ⟨z, hz, hzy⟩ := hγM.ge ⟨(s, β p), hboxI s _, rfl⟩
      refine ⟨z, (hmidI z).2 ⟨hz, ?_⟩, hzy⟩
      rw [show z.1.1.2 = (familyPoint J (s, β p)).2 from
        congrArg (fun y : TotalInf 3 1 => y.2) hzy]
      refine (hmbox s _).2 ?_
      rwa [hmid s p (by linarith)]
  rw [← hσs]
  refine graph_eq_of_forall_mem (γ.reindex seamMiddle) σs ?_ fun y hy => ?_
  · ext y
    rw [hsupp, hσs]
    constructor
    · rintro ⟨s, p, hp, rfl⟩
      exact ⟨_, ⟨(s, p.2, p.1), abs_lt.1 hp, 0, 0, rfl⟩,
        (hpoint s p (hKU ⟨p, hp.le, rfl⟩)).symm⟩
    · rintro ⟨_, ⟨⟨s, x, c⟩, hc₂, u, c', rfl⟩, rfl⟩
      have h : |c| < 1 / 2 := abs_lt.2 hc₂
      exact ⟨s, (c, x), h, hpoint s (c, x) (hKU ⟨(c, x), h.le, rfl⟩)⟩
  · obtain ⟨s, p, hp, rfl⟩ := (hsupp y).1 hy
    have hU' : β p ∈ U := hKU ⟨p, hp.le, rfl⟩
    let b : Basis (Fin 3) ℝ (TangentSpace (𝓡∂ 3) (β p)) :=
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    let D : TangentSpace (𝓡∂ 3) (β p) →ₗ[ℝ] (ℕ → ℝ) × (Fin 3 → ℝ) := (extendZeroProd N 3).comp
      (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin N → ℝ) × (Fin 3 → ℝ)) (J s) (β p)).toLinearMap
    refine ⟨fun i => D (b i), b.linearIndependent.map' D (LinearMap.ker_eq_bot.2 fun v w h =>
      hJd s _ (extendZeroProd_injective N 3 h)), fun i => ⟨_, (hmidI _).2
        ⟨hγv s (β p) ⟨p, hp.le, rfl⟩ (hboxI s _) (b i),
          (hmbox s _).2 (by rwa [hmid s p (by linarith)])⟩, ?_⟩⟩
    obtain ⟨⟨a, u⟩, hau⟩ := ((hβ p).mfderivToContinuousLinearEquiv (by simp)).surjective (b i)
    rw [hσs]
    refine ⟨(s, p.2, p.1), abs_lt.1 hp, u, a, ?_⟩
    refine Prod.ext (Prod.ext (hpoint s p hU').symm ?_) ?_
    · exact (hextd s p hU' a u).symm.trans (congrArg D hau)
    · refine (hAJ s p hU' a u).symm.trans ?_
      exact congrArg (fun v => TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) (Z (s, β p)).1
        ((Z (s, β p)).2 (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin N → ℝ) × (Fin 3 → ℝ)) (J s) (β p) v))) hau

end FusionFieldTheory
