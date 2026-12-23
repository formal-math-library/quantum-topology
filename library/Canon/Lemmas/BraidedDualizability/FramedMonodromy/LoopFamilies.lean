/-
Every mapping loop is a simplex of a planar family.
-/
import Canon.Lemmas.Bordism.Higher.MappingLoopClass
import Canon.Lemmas.BraidedDualizability.FramedMonodromy.PlanarFamilies

/-!
# A mapping loop as a simplex of a family over the plane

The embeddings of a mapping loop may be taken in the finite dimensional space in which the edge
lies, and the framing of the edge then is a continuous family of matrices in the framing of the
manifold, defined for all times. So the edge is the simplex of a family over the plane along its
time.

## Main results

* `BraidedDualizability.FFT.exists_planarFamily_of_isMappingLoop`: the family.
-/

open CategoryTheory Opposite Bundle Set Function HigherBord HigherCat
open scoped Manifold ContDiff Simplicial Topology

noncomputable section

namespace BraidedDualizability.FFT

/-- The linear map to the plane that reads the time of a point of the extended 1-simplex. -/
abbrev timeLine : (Fin 2 → ℝ) →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.proj (1 : Fin 2)).prod 0

/-- The point of the extended 1-simplex with a given time. -/
def timePoint (t : ℝ) : ExtSimplex 1 := ⟨![1 - t, t], by simp [Fin.sum_univ_two]⟩

/-- A point of the extended 1-simplex is the point with its time. -/
theorem timePoint_self (s : ExtSimplex 1) : timePoint (s.1 1) = s := by
  refine Subtype.ext (funext fun i => ?_)
  have h : s.1 0 + s.1 1 = 1 := by simpa [Fin.sum_univ_two] using s.2
  fin_cases i
  · show 1 - s.1 1 = s.1 0
    linarith
  · rfl

/-- The point with a given time depends smoothly on it. -/
theorem contDiff_timePoint : ContDiff ℝ ∞ fun t => (timePoint t).1 := by
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · exact contDiff_const.sub contDiff_id
  · exact contDiff_id

variable {n r : ℕ} [NeZero n] {K : Fin n → SimplexCategory} {M : Type} [TopologicalSpace M]
  [T2Space M] [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (𝓡∂ n) ∞ M] [CompactSpace M] [BoundarylessManifold (𝓡∂ n) M]
  {F : (x : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace (𝓡∂ n) x}
  {hF : Manifold.IsTangentFraming F}

omit [NeZero n] in
/-- A family of injective endomorphisms of a finite dimensional space that is continuous on each
vector is a continuous family of units. -/
theorem exists_continuous_units {X : Type*} [TopologicalSpace X]
    {L : X → (EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))}
    (hc : ∀ v, Continuous fun x => L x v) (hinj : ∀ x, Injective (L x)) :
    ∃ u : C(X, (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))ˣ),
      ∀ x v, (u x).val v = L x v := by
  let e : X → EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) := fun x =>
    (LinearEquiv.ofBijective (L x)
      ⟨hinj x, LinearMap.injective_iff_surjective.1 (hinj x)⟩).toContinuousLinearEquiv
  refine ⟨⟨fun x => (ContinuousLinearEquiv.unitsEquiv ℝ _).symm (e x), ?_⟩, fun _ _ => rfl⟩
  exact (Units.isOpenEmbedding_val (R := EuclideanSpace ℝ (Fin n) →L[ℝ]
    EuclideanSpace ℝ (Fin n))).isInducing.continuous_iff.2 (continuous_clm_apply.2 hc)

/-- A mapping loop is the simplex, along the time, of a family over the plane that starts at the
marking, ends at its composite with the diffeomorphism and has there, at the times between, the
matrices of the homotopy. -/
theorem exists_planarFamily_of_isMappingLoop
    {γ : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋1⦌}
    {j : M → (Fin r → ℝ) × (Fin n → ℝ)} {a : Manifold.FramedMCG hF}
    (hγ : PBordFrGamma.IsMappingLoop γ M hF j a) :
    ∃ (φ : Manifold.FramedDiffeo hF) (R : ℕ) (D : PlanarFamily n R (fun i => (K i).len) M),
      (QuotientGroup.mk φ : Manifold.FramedMCG hF) = a ∧ D.simplex hF timeLine = γ ∧
      (∀ x, extendZeroProd R n (D.map ((0, 0), x)) = extendZeroProd r n (j x)) ∧
      (∀ x, extendZeroProd R n (D.map ((1, 0), x)) =
        extendZeroProd r n (j (φ.toHomeomorph x))) ∧
      ∀ (t : unitInterval) (x : M),
        D.matrix (((t : ℝ), 0), x) = φ.homotopy (unitInterval.symm t, x) := by
  obtain ⟨hK, -, φ, r', J, ha, hJ, hinj, hd, h0, h1, hsupp, hgap, hfr⟩ := hγ
  obtain ⟨R, hR⟩ := γ.2.1
  obtain ⟨σ, hσI, hσG⟩ := hR 0
  have hsuppσ : GraphInf.support (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) (γ.1.2 0) = Total.toInf '' σ.M :=
    hσG ▸ σ.image_graphInf
  have hex : ∀ t x, ∃ z ∈ σ.M, Total.toInf z =
      Total.toInf ((J t x).1, (J t x).2, timePoint t) := fun t x => by
    have hm : Total.toInf ((J t x).1, (J t x).2, timePoint t) ∈
        GraphInf.support (EuclideanSpace ℝ (Fin n))
          (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) (γ.1.2 0) := by
      rw [hsupp]
      exact ⟨(timePoint t, x), rfl⟩
    rwa [hsuppσ] at hm
  -- the embeddings in the space of the edge
  let G : ℝ → M → (Fin R → ℝ) × (Fin n → ℝ) := fun t x => padProd r' R n (J t x)
  have hG : ∀ t x, (((G t x).1, (G t x).2, timePoint t) : Total R n 1) ∈ σ.M ∧
      extendZeroProd R n (G t x) = extendZeroProd r' n (J t x) := fun t x => by
    obtain ⟨z, hz, e⟩ := hex t x
    have e' : extendZeroProd R n (z.1, z.2.1) = extendZeroProd r' n (J t x) :=
      Prod.ext (congrArg (fun w : TotalInf n 1 => w.1) e :)
        (congrArg (fun w : TotalInf n 1 => w.2.1) e :)
    have hp : ((z.1, z.2.1) : (Fin R → ℝ) × (Fin n → ℝ)) = G t x :=
      eq_padProd_of_toInf_eq (s := ExtSimplex.vertex 0)
        (Prod.ext (congrArg (fun u : (ℕ → ℝ) × (Fin n → ℝ) => u.1) e')
          (Prod.ext (congrArg (fun u : (ℕ → ℝ) × (Fin n → ℝ) => u.2) e') rfl))
    rw [← hp]
    have hs : z.2.2 = timePoint t := congrArg (fun w : TotalInf n 1 => w.2.2) e
    exact ⟨hs ▸ hz, e'⟩
  have hGs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ n)) 𝓘(ℝ, (Fin R → ℝ) × (Fin n → ℝ)) ∞
      fun q : ℝ × M => G q.1 q.2 := (padProd r' R n).contMDiff.comp hJ
  have hJt : ∀ t, MDifferentiable (𝓡∂ n) 𝓘(ℝ, (Fin r' → ℝ) × (Fin n → ℝ)) (J t) := fun t =>
    (hJ.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp)
  have hGt : ∀ t, MDifferentiable (𝓡∂ n) 𝓘(ℝ, (Fin R → ℝ) × (Fin n → ℝ)) (G t) := fun t =>
    (hGs.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp)
  have hGd : ∀ t x w, extendZeroProd R n (mfderiv (𝓡∂ n) _ (G t) x w) =
      extendZeroProd r' n (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r' → ℝ) × (Fin n → ℝ)) (J t) x w) :=
    fun t x w => extendZeroProd_mfderiv_eq (hGt t x) (hJt t x) (fun y => (hG t y).2) w
  have hGi : ∀ t, Injective (G t) := fun t x y h => hinj t (extendZeroProd_injective r' n
    ((hG t x).2.symm.trans ((congrArg (extendZeroProd R n) h).trans (hG t y).2)))
  have hGm : ∀ t x, Injective (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin R → ℝ) × (Fin n → ℝ)) (G t) x) :=
    fun t x v w h => hd t x (extendZeroProd_injective r' n
      ((hGd t x v).symm.trans ((congrArg (extendZeroProd R n) h).trans (hGd t x w))))
  have hGb : Bornology.IsBounded (range fun q : ℝ × M => (G q.1 q.2).1) :=
    σ.isBounded.subset (range_subset_iff.2 fun q => ⟨_, (hG q.1 q.2).1, rfl⟩)
  -- the family with the constant framing and its vertical spaces
  let D₀ : EmbeddedFamily n R 1 (fun i => (K i).len) M :=
    { map := fun q => G (q.1 1) q.2
      smooth := hGs.comp (((contDiff_apply ℝ ℝ (1 : Fin 2)).contMDiff.comp contMDiff_fst).prodMk
        contMDiff_snd)
      injective := fun s => hGi (s.1 1)
      immersive := fun s x => hGm (s.1 1) x
      bounded := hGb.subset (range_subset_iff.2 fun q => ⟨(q.1.1 1, q.2), rfl⟩)
      frame := fun _ => F
      continuous_frame := hF.1.comp continuous_snd
      level := hK
      I := γ.1.1
      between := fun s x i => by
        have e : (G (s.1 1) x).2 = (J (s.1 1) x).2 := congrArg Prod.snd (hG (s.1 1) x).2
        rw [e]
        exact hgap s x i }
  have hcar : D₀.carrier = σ.M := by
    refine Set.Subset.antisymm (range_subset_iff.2 fun q => ?_) fun z hz => ?_
    · have h := (hG (q.1.1 1) q.2).1
      rwa [timePoint_self] at h
    · obtain ⟨⟨s, x⟩, e⟩ := (hsuppσ.symm.trans hsupp).subset ⟨z, hz, rfl⟩
      refine ⟨(s, x), Total.toInf_injective (Eq.trans ?_ e)⟩
      exact Prod.ext (congrArg Prod.fst (hG (s.1 1) x).2 :)
        (Prod.ext (congrArg Prod.snd (hG (s.1 1) x).2 :) rfl)
  have hpair : ∀ q : ExtSimplex 1 × M, (((G (q.1.1 1) q.2).1, (G (q.1.1 1) q.2).2, q.1) :
      Total R n 1) ∈ σ.M := fun q => hcar ▸ (D₀.carrierPoint q).2
  have hvert : ∀ q v, D₀.frameImage q v ∈
      verticalSpace σ.M ((G (q.1.1 1) q.2).1, (G (q.1.1 1) q.2).2, q.1) := fun q v => by
    have e := D₀.frameImage_mem (D₀.carrierHomeomorph q) v
    rw [D₀.carrierHomeomorph.symm_apply_apply] at e
    exact hcar ▸ e
  -- the framing of the edge on the images of the given one
  let emb : ExtSimplex 1 × M → EuclideanSpace ℝ (Fin n) → verticalBundle σ.M := fun q v =>
    ⟨(((G (q.1.1 1) q.2).1, (G (q.1.1 1) q.2).2, q.1), D₀.frameImage q v), hpair q, hvert q v⟩
  let L : ExtSimplex 1 × M → (EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :=
    fun q => (σ.triv ⟨_, hpair q⟩).toLinearMap.comp
      ((D₀.frameImage q).toLinearMap.codRestrict _ (hvert q))
  have hLc : ∀ v, Continuous fun q => L q v := fun v => by
    have hemb : Continuous fun q => emb q v := by
      refine (Continuous.prodMk ?_
        (D₀.continuous_frameImage.clm_apply continuous_const)).subtype_mk _
      exact continuous_subtype_val.comp
        (D₀.carrierHomeomorph.continuous : Continuous fun q => D₀.carrierHomeomorph q)
    exact continuous_snd.comp ((Bundle.Trivial.isInducing_toProd PUnit.{1}
      (EuclideanSpace ℝ (Fin n))).continuous.comp (σ.continuous_total.comp hemb))
  have hLi : ∀ q, Injective (L q) := fun q v w h =>
    D₀.injective_frameImage q (congrArg Subtype.val ((σ.triv _).injective h))
  obtain ⟨u, hu⟩ := exists_continuous_units hLc hLi
  -- the family over the plane
  let τ : C((ℝ × ℝ) × M, ExtSimplex 1 × M) :=
    ⟨fun q => (timePoint q.1.1, q.2),
      ((contDiff_timePoint.continuous.subtype_mk _).comp continuous_fst.fst).prodMk continuous_snd⟩
  have hI : ∀ (g : ExtSimplex 1 → ℝ), ExtSimplex.IsSmooth g →
      ContDiff ℝ ∞ fun q : ℝ × ℝ => g (timePoint q.1) := by
    rintro g ⟨g', hg', e⟩
    simp only [← e]
    exact (hg'.comp contDiff_timePoint).comp contDiff_fst
  let D : PlanarFamily n R (fun i => (K i).len) M :=
    { map := fun q => G q.1.1 q.2
      smooth := hGs.comp ((contDiff_fst.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
      injective := fun q => hGi q.1
      immersive := fun q x => hGm q.1 x
      bounded := hGb.subset (range_subset_iff.2 fun q => ⟨(q.1.1, q.2), rfl⟩)
      matrix := ⟨fun q => (u (τ q))⁻¹, (u.continuous.comp τ.continuous).inv⟩
      level := hK
      lo := fun i b q => (γ.1.1 i).a b (timePoint q.1)
      hi := fun i b q => (γ.1.1 i).b b (timePoint q.1)
      smooth_lo := fun i b => hI _ ((γ.1.1 i).smooth_a b)
      smooth_hi := fun i b => hI _ ((γ.1.1 i).smooth_b b)
      lt := fun i b _ => (γ.1.1 i).lt b _
      lo_mono := fun i b b' h _ => (γ.1.1 i).a_mono b b' h _
      hi_mono := fun i b b' h _ => (γ.1.1 i).b_mono b b' h _
      between := fun q x i => D₀.between (timePoint q.1) x i }
  have hmem : ∀ q v, (((D.point timeLine q, D.vector F timeLine q v), ⟨PUnit.unit, v⟩) :
      GraphInf (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n 1) ∈
        γ.1.2 0 := by
    rintro ⟨s, x⟩ v
    rw [← hσG]
    have ht : timePoint (timeLine s.1).1 = s := timePoint_self s
    refine ⟨emb (s, x) ((u (τ ((timeLine s.1), x)))⁻¹.val v), Prod.ext rfl ?_⟩
    refine congrArg (TotalSpace.mk PUnit.unit) ?_
    change L (s, x) ((u (τ (timeLine s.1, x)))⁻¹.val v) = v
    rw [← hu]
    change (u (s, x) * (u (timePoint (timeLine s.1).1, x))⁻¹).val v = v
    rw [ht, mul_inv_cancel]
    rfl
  refine ⟨φ, R, D, ha, ?_, fun x => (hG 0 x).2.trans (Prod.ext (h0 x).1 (h0 x).2),
    fun x => (hG 1 x).2.trans (by rw [h1]; exact Prod.ext (h0 _).1 (h0 _).2), fun t x => ?_⟩
  · refine StableStrTuple.eq_of_frame (funext fun i => IntSimplex.ext
      (funext fun b => funext fun s => congrArg ((γ.1.1 i).a b) (timePoint_self s))
      (funext fun b => funext fun s => congrArg ((γ.1.1 i).b b) (timePoint_self s)))
      (D.support_simplex hF timeLine) (hsuppσ.trans ?_) (D.mem_simplex hF timeLine) hmem
    rw [← hcar]
    exact (range_comp _ _).symm
  · have ht : 1 - (timePoint (t : ℝ)).1 1 ∈ unitInterval := (unitInterval.symm t).2
    have e := hfr (timePoint t) ht x
    have hp : D.point timeLine (timePoint t, x) =
        Total.toInf ((J t x).1, (J t x).2, timePoint t) :=
      Prod.ext (congrArg Prod.fst (hG t x).2 :)
        (Prod.ext (congrArg Prod.snd (hG t x).2 :) rfl)
    refine Units.ext (ContinuousLinearMap.ext fun v => ?_)
    have e' := StableStrTuple.eq_of_mem_graph γ 0 (hmem (timePoint t, x)) (hp.symm ▸ e v)
    exact ((F x).injective (hGm _ x (extendZeroProd_injective R n
      ((hGd _ x _).trans e')))).symm

end BraidedDualizability.FFT
