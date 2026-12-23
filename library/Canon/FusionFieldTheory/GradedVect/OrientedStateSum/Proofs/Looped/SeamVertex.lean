/-
A closed manifold cut at a seam, with prescribed structure near the seam.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.SeamFrames
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.SeamIntervals
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.SurfaceVertices
import Canon.Lemmas.FusionFieldTheory.Closed.SeamEmbedding

/-!
# Cutting at a seam

Let a surface bound on both sides in a closed oriented manifold of dimension three, through a
bicollar, with a height equal to the first coordinate in the band. Given an embedding of the
surface and a framing, the manifold has an embedding with that height and a structure with
positive frames whose part over the small interval around zero is, on the nose, the product of
the surface with this interval; on a wider band it contains the framing of the surface.

## Main definitions and results

* `FusionFieldTheory.seamMiddle`: the position of the middle vertex.
* `FusionFieldTheory.exists_seamStrSimplex`: the structured manifold.
-/

open Bundle Module Set Function CategoryTheory Opposite Simplicial HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace
open scoped Manifold ContDiff

noncomputable section

namespace FusionFieldTheory

/-- The position of the middle vertex in the cell cut at a seam. -/
def seamMiddle : ∀ i : Fin 3, Fin (surfaceSteps i + 1) →o
    Fin (seamSteps i + 1) := fun i =>
  match i with
  | 0 => OrderHom.id
  | 1 => OrderHom.id
  | 2 => OrderHom.const _ 1

variable {X Q : Type} [TopologicalSpace X]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
  {φ : Q → OrthonormalFrameB 3 E} {V : Type} [AddCommGroup V] [Module ℝ V]

/-- A tuple that sends the images of a basis to a positive frame sends those of a basis of the
same orientation to a frame of the pair. -/
theorem exists_basis_mem_graph {K : Fin 3 → ℕ}
    (p : StableStrTuple (EuclideanSpace ℝ (Fin 3)) E 3 3 1 K 0) {x : TotalInf 3 0}
    (D : V →ₗ[ℝ] (ℕ → ℝ) × (Fin 3 → ℝ)) (y : PositiveFrame φ) (b : Basis (Fin 3) ℝ V)
    (h : ∀ i, ((x, D (b i)), (⟨y.proj, y.vec i⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E)) ∈
      p.1.2 0) :
    ∃ (b' : Basis (Fin 3) ℝ V) (q : Q), 0 < b.det b' ∧ ∀ i,
      ((x, D (b' i)), (⟨(φ q).proj, (φ q).basis i⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin 3)) E)) ∈ p.1.2 0 := by
  obtain ⟨q, C, hC, hq⟩ := y.exists_coord
  have hdet : IsUnit C.det := hC.ne'.isUnit
  let T : V →ₗ[ℝ] V := Matrix.toLin b b C⁻¹.transpose
  have hT : ∀ i, T (b i) = ∑ k, C⁻¹ i k • b k := fun i => Matrix.toLin_self _ _ _ _
  have hTdet : LinearMap.det T = (C.det)⁻¹ := by
    rw [LinearMap.det_toLin, Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  have hTu : IsUnit (LinearMap.det T) := by
    rw [hTdet]
    exact (inv_ne_zero hC.ne').isUnit
  have : FiniteDimensional ℝ V := Module.Finite.of_basis b
  let T' : V ≃ₗ[ℝ] V := LinearMap.equivOfDetNeZero T hTu.ne_zero
  refine ⟨b.map T', q, ?_, fun i => ?_⟩
  · have hb : (⇑(b.map T') : Fin 3 → V) = T ∘ b := funext fun i => rfl
    rw [hb, Basis.det_comp, b.det_self, mul_one, hTdet]
    exact inv_pos.2 hC
  · have hsum := p.sum_smul_mem_graph 0 (u := fun k => D (b k)) (y := (φ q).proj)
      (e := fun k => ∑ j, C k j • (φ q).basis j) (fun k => by
        have e := hq k
        exact e ▸ h k) (fun k => C⁻¹ i k)
    have h1 : D (b.map T' i) = ∑ k, C⁻¹ i k • D (b k) := by
      rw [show b.map T' i = T (b i) from rfl, hT, map_sum]
      exact Finset.sum_congr rfl fun k _ => map_smul _ _ _
    have h2 : ∑ k, C⁻¹ i k • ∑ j, C k j • (φ q).basis j = (φ q).basis i := by
      simp only [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_smul, ← Matrix.mul_apply, Matrix.nonsing_inv_mul C hdet,
        Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
        if_true]
    rw [h1, ← h2]
    exact hsum

variable [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 3) Q]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E] {pr : Q → X}
  {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [BoundarylessManifold (𝓡∂ 3) M]
  {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]

omit [T2Space S] in
/-- **Cutting at a seam with prescribed middle.** -/
theorem exists_seamStrSimplex
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 3 :
      Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr φ)
    (o : Manifold.Orientation (𝓡∂ 3) M) (oS : Manifold.Orientation (𝓡 2) S)
    {β : ℝ × S → M} (hβ : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) ∞ β)
    (hβi : Function.Injective β)
    (hpos : ∀ (p : ℝ × S) (b : Basis (Fin 2) ℝ (TangentSpace (𝓡 2) p.2)),
      (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = oS.toFun p.2 →
        ∃ c : Basis (Fin 3) ℝ (TangentSpace (𝓡∂ 3) (β p)),
          (c.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun (β p) ∧
          c 0 = mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) β p ((0 : ℝ), b 0) ∧
          c 1 = mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) β p ((0 : ℝ), b 1) ∧
          c 2 = mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) β p
            ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))))
    {f : M → ℝ} (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ) ∞ f) (hband : ∀ p : ℝ × S, |p.1| ≤ 1 → f (β p) = p.1)
    (honly : ∀ x, |f x| < 1 → ∃ p : ℝ × S, |p.1| < 1 ∧ β p = x) (hbound : ∀ x, |f x| < 4)
    {r : ℕ} {e : S → (Fin r → ℝ) × (Fin 2 → ℝ)}
    (he : ContMDiff (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) ∞ e) (hei : Function.Injective e)
    (hde : ∀ y, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e y))
    (he0 : ∀ y, (e y).2 = 0)
    {g : S → X} {A : ∀ y, ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E (g y)}
    (hA : IsFraming φ oS e g A) :
    ∃ (R : ℕ) (j : M → (Fin R → ℝ) × (Fin 3 → ℝ))
      (σ : StrSimplex (EuclideanSpace ℝ (Fin 3)) E R 3 3
        seamSteps 0),
      r ≤ R ∧ ContMDiff (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) ∞ j ∧ Function.Injective j ∧
      (∀ x, Function.Injective (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) j x)) ∧
      (∀ x, (j x).2 = ![0, 0, f x]) ∧
      (∀ p : ℝ × S, |p.1| ≤ 3 / 4 → j (β p) = padProd r R 3 (withHeight r (e p.2, p.1))) ∧
      σ.I = seamIntervals ∧ σ.M = range (fun x => ((j x).1, (j x).2, ExtSimplex.vertex 0)) ∧
      (∀ m, ∃ (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡∂ 3) m))
          (q : Q), b.orientation = o.toFun m ∧
        ∀ i, ((Total.toInf ((j m).1, (j m).2, ExtSimplex.vertex 0),
            (extendZero R (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) j m (b i)).1,
              (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) j m (b i)).2)),
            (⟨(φ q).proj, (φ q).basis (Fin.cast finrank_euclideanSpace_fin i)⟩ :
              TotalSpace (EuclideanSpace ℝ (Fin 3)) E)) ∈ σ.graphInf) ∧
      (∀ p : ℝ × S, |p.1| ≤ 5 / 8 → ∀ (s : ℝ) (u : EuclideanSpace ℝ (Fin 2)),
        ((Total.toInf ((j (β p)).1, (j (β p)).2, ExtSimplex.vertex 0),
            extendZeroProd R 3 (padProd r R 3 (withHeight r
              (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e p.2 u, s)))),
          (⟨g p.2, A p.2 (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e p.2 u, s)⟩ :
            TotalSpace (EuclideanSpace ℝ (Fin 3)) E)) ∈ σ.graphInf) ∧
      σ.graphInf ∩ {z | |z.1.1.2.1 2| < 1 / 2} =
        productGraph (l := 0) (fun _ => e) seamSurfaceIntervals (fun q => g q.2.1)
          (fun q => A q.2.1) := by
  -- the embedding
  let ι := ContinuousLinearMap.inl ℝ (Fin r → ℝ) (Fin 2 → ℝ)
  have hιe : ⇑ι ∘ (fun y => (e y).1) = e := funext fun y => Prod.ext rfl (he0 y).symm
  have he₁ : ContMDiff (𝓡 2) 𝓘(ℝ, Fin r → ℝ) ∞ fun y => (e y).1 :=
    (ContinuousLinearMap.fst ℝ (Fin r → ℝ) (Fin 2 → ℝ)).contMDiff.comp he
  obtain ⟨R, j, hrR, hj, hinj, hd, hcoord, hjβ₁⟩ := exists_embedding_of_bicollar hβ hβi hf hband
    honly he₁ (fun y y' h => hei (Prod.ext h ((he0 y).trans (he0 y').symm)))
    fun y => injective_mfderiv_of_linear_comp ι (he₁.mdifferentiableAt (by simp))
      (hιe.symm ▸ hde y)
  have hjβ : ∀ p : ℝ × S, |p.1| ≤ 3 / 4 → j (β p) = padProd r R 3 (withHeight r (e p.2, p.1)) :=
    fun p hp => (hjβ₁ p hp).trans (congrArg (padProd r R 3)
      (Prod.ext rfl (((withHeight_snd (e p.2) p.1).trans (by simp [he0])).symm)))
  have hβd : ∀ p, MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) β p := fun p =>
    hβ.contMDiff.mdifferentiableAt (by simp)
  have hband' : ∀ x, |f x| ≤ 1 / 2 → ∃ p : ℝ × S, β p = x ∧ p.1 = f x := fun x hx => by
    obtain ⟨p, hp, rfl⟩ := honly x (by linarith)
    exact ⟨p, rfl, (hband p hp.le).symm⟩
  -- the bordism
  have hbox : ∀ m i, (seamIntervals i).a 0 (ExtSimplex.vertex 0) < (j m).2 i ∧
      (j m).2 i < (seamIntervals i).b (Fin.last _) (ExtSimplex.vertex 0) := by
    intro m i
    have := abs_lt.1 (hbound m)
    rw [hcoord]
    fin_cases i
    · exact ⟨show (-2 : ℝ) < 0 by norm_num, show (0 : ℝ) < 2 by norm_num⟩
    · exact ⟨show (-2 : ℝ) < 0 by norm_num, show (0 : ℝ) < 2 by norm_num⟩
    · exact ⟨show (-4 - 1 : ℝ) < f m by linarith, show f m < 4 + 1 by linarith⟩
  have hcut : ∀ m i s, (seamIntervals i).a s (ExtSimplex.vertex 0) ≤ (j m).2 i →
      (j m).2 i ≤ (seamIntervals i).b s (ExtSimplex.vertex 0) → ∀ w : Fin 3 → ℝ,
        ∃ v : TangentSpace (𝓡∂ 3) m, ∀ i', i ≤ i' →
          (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) j m v).2 i' = w i' := by
    intro m i s h1 h2 w
    have := abs_lt.1 (hbound m)
    rw [hcoord] at h1 h2
    fin_cases i
    · fin_cases s
      · exact absurd (show (0 : ℝ) ≤ -1 from h2) (by norm_num)
      · exact absurd (show (1 : ℝ) ≤ 0 from h1) (by norm_num)
    · fin_cases s
      · exact absurd (show (0 : ℝ) ≤ -1 from h2) (by norm_num)
      · exact absurd (show (1 : ℝ) ≤ 0 from h1) (by norm_num)
    · fin_cases s
      · exact absurd (show f m ≤ -4 from h2) (by linarith)
      · obtain ⟨p, rfl, hp⟩ := hband' m (abs_le.2 ⟨show -(1 / 2 : ℝ) ≤ f m from h1, h2⟩)
        have hp34 : |p.1| < 3 / 4 := by
          rw [hp]
          exact lt_of_le_of_lt (abs_le.2 ⟨show -(1 / 2 : ℝ) ≤ _ from h1, h2⟩) (by norm_num)
        refine ⟨mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) β p (w 2, (0 : EuclideanSpace ℝ (Fin 2))),
          fun i' hi' => ?_⟩
        obtain rfl : i' = 2 := le_antisymm (Fin.le_last i') hi'
        refine (congrArg (fun v : (Fin R → ℝ) × (Fin 3 → ℝ) => v.2 2)
          (mfderiv_seam (hβd p) he hj hjβ hp34 (w 2) 0)).trans ?_
        exact congrFun (withHeight_snd (r := r)
          (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e p.2 0) (w 2)) 2
      · exact absurd (show (4 : ℝ) ≤ f m from h1) (by linarith)
  obtain ⟨τ, hτI, hτM⟩ := exists_pBordSimplex_range_of_cuts hj hinj hd
    (K := seamSteps)
    seamIntervals hbox hcut
  -- the structure
  obtain ⟨F, hF, hFA⟩ := exists_equivariant_extend_seam hφ o oS hβ hβi hpos hrR he hj hd hjβ hA
  obtain ⟨σ, hσI, hσS, hσF⟩ := exists_strSimplex_of_positiveFrames o hj hinj hd τ hτM F hF
  let pt : M → TotalInf 3 0 := fun m => Total.toInf ((j m).1, (j m).2, ExtSimplex.vertex 0)
  let dj : ∀ m, TangentSpace (𝓡∂ 3) m →ₗ[ℝ] (ℕ → ℝ) × (Fin 3 → ℝ) := fun m =>
    (extendZeroProd R 3).comp
      (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) j m).toLinearMap
  have hdj : ∀ m, Function.Injective (dj m) := fun m v v' h =>
    hd m (extendZeroProd_injective R 3 h)
  have hframe : ∀ (m : M) (z : EmbeddedFrames o (solidDeriv j)), EmbeddedFrames.proj z = m →
      ∃ b : Basis (Fin 3) ℝ (TangentSpace (𝓡∂ 3) m),
        (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun m ∧
        (∀ i, mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) j m (b i) =
          (euclid R 3).symm (EmbeddedFrames.vec z i)) ∧
        ∀ i, ((pt m, dj m (b i)),
          (⟨(F z).proj, (F z).vec i⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E)) ∈
            σ.graphInf := by
    rintro m z rfl
    obtain ⟨b, hbo, hb⟩ := exists_basis_vec z rfl
    have hbi : ∀ i, mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) j (EmbeddedFrames.proj z)
        (b i) = (euclid R 3).symm (EmbeddedFrames.vec z i) := fun i =>
      ((euclid R 3).symm_apply_apply _).symm.trans (congrArg (euclid R 3).symm (hb i))
    exact ⟨b, hbo, hbi, fun i => Set.mem_of_eq_of_mem
      (congrArg (fun v => ((pt (EmbeddedFrames.proj z), extendZeroProd R 3 v),
        (⟨(F z).proj, (F z).vec i⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E))) (hbi i))
      (hσF z i)⟩
  let t : StableStrTuple (EuclideanSpace ℝ (Fin 3)) E 3 3 1 seamSteps 0 :=
    ⟨(seamIntervals, fun _ => σ.graphInf), ⟨R, fun _ => ⟨σ, hσI.trans hτI, rfl⟩⟩,
      fun a a' h => absurd (Subsingleton.elim (α := Fin 1) a a') h⟩
  have hproj := (isPrincipalBundle_solidFrames (o := o) hj hd).surjective
  -- the structure on the band
  have hgraph : ∀ p : ℝ × S, |p.1| ≤ 5 / 8 → ∀ (s : ℝ) (u : EuclideanSpace ℝ (Fin 2)),
      ((pt (β p), extendZeroProd R 3 (padProd r R 3 (withHeight r
          (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e p.2 u, s)))),
        (⟨g p.2, A p.2 (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e p.2 u, s)⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin 3)) E)) ∈ σ.graphInf := by
    intro p hp s u
    let W : ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] (ℕ → ℝ) × (Fin 3 → ℝ) :=
      (extendZeroProd R 3).comp ((padProd r R 3).comp (withHeight r)).toLinearMap
    have hW : Function.Injective W := fun v w h =>
      withHeight_injective (padProd_injective hrR 3 (extendZeroProd_injective R 3 h))
    obtain ⟨z, hz⟩ := hproj (β p)
    obtain ⟨b, -, hb, hbF⟩ := hframe _ z hz
    have hdβ : ∀ t v, W (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e p.2 v, t) =
        dj (β p) (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) β p (t, v)) := fun t v =>
      (congrArg (extendZeroProd R 3)
        (mfderiv_seam (hβd p) he hj hjβ (lt_of_le_of_lt hp (by norm_num)) t v)).symm
    choose c hc using fun i => ((hβ p).mfderivToContinuousLinearEquiv (by simp)).surjective (b i)
    let v : Fin 3 → ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ := fun i =>
      (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e p.2 (c i).2, (c i).1)
    have hv : ∀ i, W (v i) = dj (β p) (b i) := fun i =>
      (hdβ _ _).trans (congrArg (dj (β p)) (hc i))
    have hFv : ∀ i, (⟨(F z).proj, (F z).vec i⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E) =
        ⟨g p.2, A p.2 (v i)⟩ := fun i => hFA z p hp hz i (v i)
      ((extendZeroProd_injective R 3 (hv i)).trans (hb i))
    let a := b.repr (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) β p (s, u))
    have hsum := t.sum_smul_mem_graph 0 (x := pt (β p)) (u := fun i => dj (β p) (b i))
      (y := g p.2) (e := fun i => A p.2 (v i)) (fun i => Set.mem_of_eq_of_mem (congrArg (Prod.mk _) (hFv i).symm) (hbF i)) fun i => a i
    have ha : ∑ i, a i • dj (β p) (b i) =
        W (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e p.2 u, s) := by
      refine Eq.trans ?_ (hdβ s u).symm
      conv_rhs => rw [← b.sum_repr (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) β p (s, u)), map_sum]
      simp only [map_smul]
      rfl
    have hva : ∑ i, a i • v i =
        (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e p.2 u, s) := by
      refine hW ((map_sum W _ _).trans (Eq.trans ?_ ha))
      exact Finset.sum_congr rfl fun i _ => (map_smul W _ _).trans (congrArg _ (hv i))
    have hA' : ∑ i, a i • A p.2 (v i) =
        A p.2 (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e p.2 u, s) := by
      refine Eq.trans ?_ (congrArg (A p.2) hva)
      exact ((map_sum (A p.2) _ _).trans (Finset.sum_congr rfl fun i _ => map_smul _ _ _)).symm
    refine Set.mem_of_eq_of_mem ?_ hsum
    exact Prod.ext (Prod.ext rfl ha.symm) (congrArg (TotalSpace.mk' _ (g p.2)) hA'.symm)
  refine ⟨R, j, σ, hrR, hj, hinj, hd, hcoord, hjβ, hσI.trans hτI, ?_, fun m => ?_, hgraph, ?_⟩
  · refine image_injective.2 Total.toInf_injective ?_
    exact σ.image_graphInf.symm.trans (hσS.trans (range_comp Total.toInf _))
  · obtain ⟨z, rfl⟩ := hproj m
    obtain ⟨b, hbo, -, hbF⟩ := hframe _ z rfl
    obtain ⟨b', q, hdet, hb'⟩ := exists_basis_mem_graph t (dj (EmbeddedFrames.proj z)) (F z) b hbF
    refine ⟨b'.reindex (finCongr finrank_euclideanSpace_fin.symm), q, ?_, fun i => ?_⟩
    · rw [← hbo]
      refine ((Basis.orientation_eq_iff_det_pos _ _).2 ?_).symm
      rw [Basis.det_reindex]
      refine lt_of_lt_of_eq hdet (congrArg b.det (funext fun i => ?_))
      simp
    · rw [Basis.reindex_apply]
      exact hb' _
  -- the band
  obtain ⟨p₀, -, hp₀, -, -⟩ := exists_isSurface_of_isFraming (φ := φ) (o := oS) he hei hde
    seamSurfaceIntervals (fun y => by
      rw [he0]
      exact ⟨⟨show (-1 : ℝ) < 0 by norm_num, show (0 : ℝ) < 1 by norm_num⟩,
        show (-1 : ℝ) < 0 by norm_num, show (0 : ℝ) < 1 by norm_num⟩)
    (g := fun q => g q.1) (fun q => A q.1) (hA.1.comp continuous_fst)
    (hA.2.1.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)) fun _ => hA
  have hboxm : ∀ m, ((j m).2, ExtSimplex.vertex 0) ∈
      boxFamily (fun i => (seamIntervals i).reindex (seamMiddle i)) ↔ |f m| < 1 / 2 := by
    intro m
    rw [hcoord]
    refine ⟨fun h => abs_lt.2 (h 2), fun h i => ?_⟩
    fin_cases i
    · exact ⟨show (-2 : ℝ) < 0 by norm_num, show (0 : ℝ) < 2 by norm_num⟩
    · exact ⟨show (-2 : ℝ) < 0 by norm_num, show (0 : ℝ) < 2 by norm_num⟩
    · exact abs_lt.1 h
  have hsub : ∀ w ∈ σ.graphInf, ∃ m, pt m = w.1.1 := fun w hw =>
    hσS.subset ⟨w, hw, rfl⟩
  have hmid : (t.reindex seamMiddle).1.2 0 = σ.graphInf ∩ {z | |z.1.1.2.1 2| < 1 / 2} := by
    ext w
    refine and_congr_right fun hw => ?_
    obtain ⟨m, hm⟩ := hsub w hw
    have h2 : w.1.1.2 = ((j m).2, ExtSimplex.vertex 0) :=
      (congrArg (fun y : TotalInf 3 0 => y.2) hm).symm
    change w.1.1.2 ∈ boxFamily _ ↔ |w.1.1.2.1 2| < 1 / 2
    rw [h2]
    refine (hboxm m).trans ?_
    simp [hcoord]
  rw [← hmid, ← hp₀]
  have hpoint : ∀ p : ℝ × S, |p.1| ≤ 3 / 4 →
      pt (β p) = (productPoint (l := 0) (fun _ => e) ((0 : Fin 0 → ℝ), p.2, p.1)).toInf := by
    intro p hp
    simp only [pt]
    rw [hjβ p hp]
    exact Prod.ext (extendZero_padCLM hrR _)
      (Prod.ext rfl (ExtSimplex.eq_vertex_zero _).symm)
  have hsupp : GraphInf.support (EuclideanSpace ℝ (Fin 3)) E ((t.reindex seamMiddle).1.2 0) =
      pt '' {m | |f m| < 1 / 2} := by
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [hmid] at hw
      obtain ⟨m, hm⟩ := hsub w hw.1
      refine ⟨m, ?_, hm⟩
      have h : |w.1.1.2.1 2| < 1 / 2 := hw.2
      rw [← hm] at h
      simpa [pt, Total.toInf, hcoord] using h
    · rintro ⟨m, hm, rfl⟩
      obtain ⟨w, hw, hwm⟩ := hσS.superset (mem_range_self m)
      refine ⟨w, ⟨hw, ?_⟩, hwm⟩
      have h2 : w.1.1.2 = ((j m).2, ExtSimplex.vertex 0) :=
        congrArg (fun y : TotalInf 3 0 => y.2) hwm
      change w.1.1.2 ∈ boxFamily _
      rw [h2]
      exact (hboxm m).2 hm
  refine graph_eq_of_forall_mem (t.reindex seamMiddle) p₀ ?_ fun y hy => ?_
  · rw [hsupp, hp₀]
    ext y
    constructor
    · rintro ⟨m, hm, rfl⟩
      obtain ⟨p, rfl, hp⟩ := hband' m (le_of_lt hm)
      have h : |p.1| < 1 / 2 := hp ▸ hm
      exact ⟨_, ⟨((0 : Fin 0 → ℝ), p.2, p.1), abs_lt.1 h, 0, 0, rfl⟩,
        (hpoint p (by linarith)).symm⟩
    · rintro ⟨_, ⟨⟨s, x, c⟩, hc, u, c', rfl⟩, rfl⟩
      have h : |c| < 1 / 2 := abs_lt.2 hc
      refine ⟨β (c, x), show |f (β (c, x))| < 1 / 2 by rwa [hband (c, x) (by linarith)],
        (hpoint (c, x) (show |c| ≤ 3 / 4 by linarith)).trans ?_⟩
      obtain rfl : s = 0 := Subsingleton.elim _ _
      rfl
  · rw [hsupp] at hy
    obtain ⟨m, hm, rfl⟩ := hy
    obtain ⟨p, rfl, hp⟩ := hband' m (le_of_lt hm)
    have h12 : |p.1| < 1 / 2 := hp ▸ hm
    obtain ⟨z, hz⟩ := hproj (β p)
    obtain ⟨b, -, hb, hbF⟩ := hframe _ z hz
    refine ⟨fun i => dj (β p) (b i), b.linearIndependent.map' _ (LinearMap.ker_eq_bot.2 (hdj _)),
      fun i => ⟨_, ⟨hbF i, ?_⟩, ?_⟩⟩
    · exact (hboxm (β p)).2 hm
    · obtain ⟨⟨s, u⟩, hsu⟩ := ((hβ p).mfderivToContinuousLinearEquiv (by simp)).surjective (b i)
      have hdb : mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) j (β p) (b i) =
          padProd r R 3 (withHeight r
            (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e p.2 u, s)) := by
        rw [← hsu]
        exact mfderiv_seam (hβd p) he hj hjβ (by linarith) s u
      rw [hp₀]
      refine ⟨((0 : Fin 0 → ℝ), p.2, p.1), abs_lt.1 h12, u, s, ?_⟩
      refine Prod.ext (Prod.ext (hpoint p (by linarith)).symm ?_)
        (hFA z p (by linarith) hz i _ (hdb.symm.trans (hb i))).symm
      exact (extendZeroProd_padProd hrR 3 _).symm.trans (congrArg (extendZeroProd R 3) hdb).symm

end FusionFieldTheory
