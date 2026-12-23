/-
Paths of structured surfaces along isotopies, in dimension two and stabilised.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.FrameDescent
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.TangentTransfer
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Stabilise.SurfaceFamily
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Stabilise.SurfaceVertex
import Canon.Lemmas.FusionFieldTheory.ClosedCells.FamilyLift
import Canon.Lemmas.FusionFieldTheory.Closed.AvoidingCells

/-!
# Paths of structured surfaces

An isotopy of an oriented surface, with differentials `Λ t ∘ D`, between two embeddings that have
linear maps sending positive bases of the tangent planes to positive frames carries such linear
maps at all times, with the given values at the ends.  Between the intervals it is then a path of
closed cells of the planar bordisms that moves the surface, and its stabilisation is the product
of the isotopy with the unit interval, structured by framings.

## Main results

* `FusionFieldTheory.Stabilise.exists_linearMaps_isotopy`: the linear maps.
* `FusionFieldTheory.Stabilise.exists_surfaceEdge`: the path.
* `FusionFieldTheory.Stabilise.exists_framing_family`: the framings of its stabilisation.
-/

open Bundle Module Set Function Topology CategoryTheory Opposite Simplicial HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace
open scoped Manifold ContDiff

noncomputable section

namespace FusionFieldTheory.Stabilise

variable {X Q : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  {φ : Q → OrthonormalFrameB 2 E}
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {o : Manifold.Orientation (𝓡 2) S} {r : ℕ}

section Isotopy

variable [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 2) Q]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E] [CompactSpace S] [T2Space S]
  {pr : Q → X} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Linear maps along an isotopy.** Linear maps at the two ends that send positive bases of the
tangent planes to positive frames extend to such linear maps at all times. -/
theorem exists_linearMaps_isotopy
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 2 :
      Matrix.rotationGroup 2 →* Matrix.orthogonalGroup (Fin 2) ℝ) pr φ)
    {D : ∀ x : S, TangentSpace (𝓡 2) x →ₗ[ℝ] V} (hD : ∀ x, Function.Injective (D x))
    (hDc : Continuous fun ξ : TangentBundle (𝓡 2) S => D ξ.1 ξ.2)
    {H : (Fin 1 → ℝ) → S → (Fin r → ℝ) × (Fin 2 → ℝ)}
    (hd : ∀ t x, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) (H t) x))
    {Λ : (Fin 1 → ℝ) → V →L[ℝ] (Fin r → ℝ) × (Fin 2 → ℝ)} (hΛc : Continuous Λ)
    (hΛ : ∀ t x v, mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) (H t) x v = Λ t (D x v))
    {g₀ g₁ : S → X} (hg₀ : Continuous g₀) (hg₁ : Continuous g₁)
    (A₀ : ∀ x, ((Fin r → ℝ) × (Fin 2 → ℝ)) →ₗ[ℝ] E (g₀ x))
    (A₁ : ∀ x, ((Fin r → ℝ) × (Fin 2 → ℝ)) →ₗ[ℝ] E (g₁ x))
    (hA₀ : Continuous fun z : S × ((Fin r → ℝ) × (Fin 2 → ℝ)) =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) (g₀ z.1) (A₀ z.1 z.2))
    (hA₁ : Continuous fun z : S × ((Fin r → ℝ) × (Fin 2 → ℝ)) =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) (g₁ z.1) (A₁ z.1 z.2))
    (hpos₀ : ∀ x (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ
        (TangentSpace (𝓡 2) x)), b.orientation = o.toFun x → ∃ y : PositiveFrame φ, ∀ i,
      (⟨g₀ x, A₀ x (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) (H fun _ => 0) x
        (b (Fin.cast finrank_euclideanSpace_fin.symm i)))⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin 2)) E) = ⟨y.proj, y.vec i⟩)
    (hpos₁ : ∀ x (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ
        (TangentSpace (𝓡 2) x)), b.orientation = o.toFun x → ∃ y : PositiveFrame φ, ∀ i,
      (⟨g₁ x, A₁ x (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) (H fun _ => 1) x
        (b (Fin.cast finrank_euclideanSpace_fin.symm i)))⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin 2)) E) = ⟨y.proj, y.vec i⟩) :
    ∃ (g : (Fin 1 → ℝ) × S → X) (A : ∀ q, ((Fin r → ℝ) × (Fin 2 → ℝ)) →ₗ[ℝ] E (g q)),
      Continuous g ∧
      Continuous (fun z : ((Fin 1 → ℝ) × S) × ((Fin r → ℝ) × (Fin 2 → ℝ)) =>
        TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) (g z.1) (A z.1 z.2)) ∧
      (∀ t x (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡 2) x)),
        b.orientation = o.toFun x → ∃ y : PositiveFrame φ, ∀ i,
          (⟨g (t, x), A (t, x) (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) (H t) x
            (b (Fin.cast finrank_euclideanSpace_fin.symm i)))⟩ :
              TotalSpace (EuclideanSpace ℝ (Fin 2)) E) = ⟨y.proj, y.vec i⟩) ∧
      ∀ x v,
        (⟨g (fun _ => 0, x), A (fun _ => 0, x)
            (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) (H fun _ => 0) x v)⟩ :
              TotalSpace (EuclideanSpace ℝ (Fin 2)) E) =
          ⟨g₀ x, A₀ x (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) (H fun _ => 0) x v)⟩ ∧
        (⟨g (fun _ => 1, x), A (fun _ => 1, x)
            (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) (H fun _ => 1) x v)⟩ :
              TotalSpace (EuclideanSpace ℝ (Fin 2)) E) =
          ⟨g₁ x, A₁ x (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) (H fun _ => 1) x v)⟩ := by
  let e := (euclid r 2).toContinuousLinearMap
  let Λ' : (Fin 1 → ℝ) → V →L[ℝ] EuclideanSpace ℝ (Fin r ⊕ Fin 2) := fun t => e.comp (Λ t)
  obtain ⟨R, hR, hRD⟩ := exists_transfer o hD hDc (Λ := Λ')
    (continuous_const.clm_comp hΛc) fun t x u h => by
      have h0 : mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) (H t) x u = 0 :=
        (hΛ t x u).trans ((euclid r 2).injective (h.trans (map_zero _).symm))
      rw [show u = 0 from hd t x (h0.trans (map_zero _).symm), map_zero]
  have hfr : ∀ {gₑ : S → X} (Aₑ : ∀ x, ((Fin r → ℝ) × (Fin 2 → ℝ)) →ₗ[ℝ] E (gₑ x))
      (t : Fin 1 → ℝ),
      (∀ x (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡 2) x)),
        b.orientation = o.toFun x → ∃ y : PositiveFrame φ, ∀ i,
          (⟨gₑ x, Aₑ x (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) (H t) x
            (b (Fin.cast finrank_euclideanSpace_fin.symm i)))⟩ :
              TotalSpace (EuclideanSpace ℝ (Fin 2)) E) = ⟨y.proj, y.vec i⟩) →
      ∀ z : EmbeddedFrames o D, ∃ y : PositiveFrame φ, ∀ i,
        (⟨gₑ z.proj, ((Aₑ z.proj).comp (Λ t).toLinearMap) (z.vec i)⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin 2)) E) = ⟨y.proj, y.vec i⟩ := fun Aₑ t h z => by
    obtain ⟨b, hb, hbv⟩ : ∃ b : Basis (Fin 2) ℝ (TangentSpace (𝓡 2) z.proj),
        (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun z.proj ∧
          ∀ i, D z.proj (b i) = z.vec i := z.2.2
    obtain ⟨y, hy⟩ := h z.proj _ hb
    refine ⟨y, fun i => Eq.trans (congrArg (fun u => TotalSpace.mk' _ _ (Aₑ z.proj u)) ?_) (hy i)⟩
    have hi : (b.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm))
        (Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm i) = b i := by simp
    rw [hi]
    exact (congrArg (Λ t) (hbv i).symm).trans (hΛ t _ _).symm
  have : Nonempty (PositiveFrame φ) := hφ.2.1.1.map PositiveFrame.ofPoint
  obtain ⟨g', A', hg', hA', hfr', hends⟩ := exists_linearMaps_homotopy (o := o) (L := D) hφ
    exists_chart_fin hD hDc hg₀ hg₁ (fun x => (A₀ x).comp (Λ fun _ => 0).toLinearMap)
    (fun x => (A₁ x).comp (Λ fun _ => 1).toLinearMap)
    (hA₀.comp (continuous_fst.prodMk ((Λ fun _ => 0).continuous.comp continuous_snd)))
    (hA₁.comp (continuous_fst.prodMk ((Λ fun _ => 1).continuous.comp continuous_snd)))
    (hfr A₀ _ hpos₀) (hfr A₁ _ hpos₁)
  let A : ∀ q : (Fin 1 → ℝ) × S, ((Fin r → ℝ) × (Fin 2 → ℝ)) →ₗ[ℝ] E (g' (q.1 0) q.2) :=
    fun q => (A' (q.1 0) q.2).comp ((R q).comp e).toLinearMap
  have hval : ∀ t x v, A (t, x) (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) (H t) x v) =
      A' (t 0) x (D x v) := fun t x v => by
    rw [hΛ]
    exact congrArg (A' (t 0) x) (hRD t x v)
  have htime : Continuous fun q : (Fin 1 → ℝ) × S => (q.1 0, q.2) :=
    ((continuous_apply 0).comp continuous_fst).prodMk continuous_snd
  refine ⟨fun q => g' (q.1 0) q.2, A, hg'.comp htime,
    hA'.comp ((htime.comp continuous_fst).prodMk
      (((hR.comp continuous_fst).clm_comp continuous_const).clm_apply continuous_snd)),
    fun t x c hc => ?_, fun x v => ⟨?_, ?_⟩⟩
  · obtain ⟨z, rfl⟩ := (EmbeddedFrames.isPrincipalBundle_proj (o := o) hD hDc).surjective x
    obtain ⟨b, hbo, hbv⟩ : ∃ b : Basis (Fin 2) ℝ (TangentSpace (𝓡 2) z.proj),
        (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun z.proj ∧
          ∀ i, D z.proj (b i) = z.vec i := z.2.2
    obtain ⟨y, hy⟩ := hfr' (t 0) z
    let c₂ := c.reindex (finCongr finrank_euclideanSpace_fin)
    have hco : (c₂.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation =
        o.toFun z.proj := by
      rw [← hc]
      congr 1
      ext i
      simp [c₂]
    obtain ⟨y', hy'⟩ := y.exists_recombine (D := (b.toMatrix c₂).transpose) (by
      rw [Matrix.det_transpose, ← Basis.det_apply]
      exact EmbeddedFrames.det_pos_of_orientation_eq hbo hco)
    refine ⟨y', fun i => Eq.trans ?_ (hy' i)⟩
    have hi : c (Fin.cast finrank_euclideanSpace_fin.symm i) = c₂ i := by simp [c₂]
    have hsum : D z.proj (c₂ i) = ∑ j, b.repr (c₂ i) j • z.vec j :=
      (congrArg (D z.proj) (b.sum_repr (c₂ i)).symm).trans ((map_sum _ _ _).trans
        (Finset.sum_congr rfl fun j _ => (map_smul _ _ _).trans (congrArg _ (hbv j))))
    refine (congrArg (TotalSpace.mk' _ _) ((congrArg (A (t, z.proj))
      (congrArg _ hi)).trans ((hval t z.proj (c₂ i)).trans (congrArg _ hsum)))).trans ?_
    obtain ⟨p, w, hw⟩ := y
    obtain rfl : g' (t 0) z.proj = p := congrArg TotalSpace.proj (hy 0)
    refine congrArg (TotalSpace.mk _) ((map_sum _ _ _).trans (Finset.sum_congr rfl fun j _ => ?_))
    exact (map_smul _ _ _).trans (congrArg _ (TotalSpace.mk_injective _ (hy j)))
  · rw [hval]
    refine (hends x v).1.trans ?_
    change (⟨g₀ x, A₀ x (Λ (fun _ => 0) (D x v))⟩ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E) = _
    rw [hΛ]
  · rw [hval]
    refine (hends x v).2.trans ?_
    change (⟨g₁ x, A₁ x (Λ (fun _ => 1) (D x v))⟩ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E) = _
    rw [hΛ]

end Isotopy

omit [TopologicalSpace X] [∀ x, InnerProductSpace ℝ (E x)] in
/-- A time is the point of the interval at its vertex. -/
theorem map_const_timePoint (i : Fin 2) :
    ExtSimplex.map (fun _ : Fin (0 + 1) => i) (timePoint (0 : Fin 0 → ℝ)) =
      timePoint (fun _ : Fin 1 => ((i : ℕ) : ℝ)) := by
  rw [ExtSimplex.eq_vertex_zero (timePoint _), ExtSimplex.map_vertex,
    ← timePoint_tail (ExtSimplex.vertex i)]
  refine congrArg timePoint (funext fun k => ?_)
  obtain rfl : k = 0 := Subsingleton.elim _ _
  fin_cases i <;> simp [ExtSimplex.vertex]

variable [CompactSpace S] {H : (Fin 1 → ℝ) → S → (Fin r → ℝ) × (Fin 2 → ℝ)}

/-- **The path of structured surfaces.** A family of surfaces between the intervals, with linear
maps injective on the tangent planes, is a path of closed cells of the planar bordisms that moves
the surface, between its members at the times zero and one. -/
theorem exists_surfaceEdge
    (hH : ContMDiff (𝓘(ℝ, Fin 1 → ℝ).prod (𝓡 2)) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) ∞
      (fun q : (Fin 1 → ℝ) × S => H q.1 q.2))
    (hinj : ∀ t, Function.Injective (H t))
    (hd : ∀ t x, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) (H t) x))
    (hbdd : Bornology.IsBounded (range fun q : (Fin 1 → ℝ) × S => (H q.1 q.2).1))
    (I : ∀ i : Fin (0 + 2), IntSimplex (loopIndex 2 (zeroIndex 0) i).len 1)
    (hbtw : ∀ t x i, (I i).b 0 (timePoint t) < (H t x).2 i ∧
      (H t x).2 i < (I i).a (Fin.last _) (timePoint t))
    {g : (Fin 1 → ℝ) × S → X} (hg : Continuous g)
    (A : ∀ q, ((Fin r → ℝ) × (Fin 2 → ℝ)) →ₗ[ℝ] E (g q))
    (hA : Continuous fun z : ((Fin 1 → ℝ) × S) × ((Fin r → ℝ) × (Fin 2 → ℝ)) =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) (g z.1) (A z.1 z.2))
    (hker : ∀ q v, A q (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) (H q.1) q.2 v) = 0 →
      v = 0) :
    ∃ σ : Δ[1] ⟶ ((PBordStrGamma (EuclideanSpace ℝ (Fin 2)) E 2 (0 + 2)).obj (1 : ℕ)).obj
        (op (loopIndex 2 (zeroIndex 0))),
      (SSet.yonedaEquiv σ).1.1 = I ∧ (SSet.yonedaEquiv σ).1.2 0 = surfaceGraph H g A ∧
      HasUnitFaceFamily 2 (PBordStrGamma (EuclideanSpace ℝ (Fin 2)) E 2 (0 + 2)) (zeroIndex 0) σ ∧
      (∀ (i : Fin 2) (p : (((PBordStrGamma (EuclideanSpace ℝ (Fin 2)) E 2 (0 + 2)).obj
          (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0)))) _⦋0⦌),
        (∀ j, (I j).spatial (fun _ : Fin (0 + 1) => i) = p.1.1 j) →
        p.1.2 0 = surfaceGraph (l := 0) (fun _ => H fun _ => ((i : ℕ) : ℝ))
          (fun q => g (fun _ => ((i : ℕ) : ℝ), q.2)) (fun q => A (fun _ => ((i : ℕ) : ℝ), q.2)) →
        StableStrTuple.spatial (fun _ : Fin 1 => i) (SSet.yonedaEquiv σ) = p) ∧
      ∃ Φ : C(ℝ × S, TotalInf 2 1), Function.Injective Φ ∧
        GraphInf.support (EuclideanSpace ℝ (Fin 2)) E ((SSet.yonedaEquiv σ).1.2 0) = range Φ ∧
        (∀ t x, (Φ (t, x)).2.2.1 1 = t) ∧
        ∀ t x, Φ (t, x) = (familyPoint H (fun _ => t, x)).toInf := by
  obtain ⟨s, hsI, hsG⟩ := exists_surfaceFamily hH hinj hd hbdd
    (k := fun i : Fin (0 + 2) => (loopIndex 2 (zeroIndex 0) i).len)
    (funext fun i => by fin_cases i <;> rfl) I hbtw hg A hA hker
  let Φ : C(ℝ × S, TotalInf 2 1) := ⟨fun q => (familyPoint H (fun _ => q.1, q.2)).toInf, by
    have hq : Continuous fun q : ℝ × S => H (fun _ => q.1) q.2 :=
      hH.continuous.comp ((continuous_pi fun _ => continuous_fst).prodMk continuous_snd)
    have hext : Continuous (extendZero r) := continuous_pi fun i => by
      by_cases h : i < r
      · simpa [extendZero, h] using continuous_apply (⟨i, h⟩ : Fin r)
      · simpa [extendZero, h] using continuous_const
    exact (hext.comp (continuous_fst.comp hq)).prodMk
      ((continuous_snd.comp hq).prodMk
        ((contDiff_timePoint.continuous.comp (continuous_pi fun _ => continuous_fst)).subtype_mk
          _))⟩
  have htime : ∀ t x, (Φ (t, x)).2.2.1 1 = t := fun t x => by
    simp [Φ, familyPoint, timePoint, Total.toInf]
  have hsupp : GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (s.1.2 0) = range Φ := by
    rw [hsG, support_surfaceGraph]
    refine Set.Subset.antisymm (range_subset_iff.2 fun q => ⟨(q.1 0, q.2), ?_⟩)
      (range_subset_iff.2 fun q => ⟨(fun _ => q.1, q.2), rfl⟩)
    exact congrArg (fun t => (familyPoint H (t, q.2)).toInf)
      (funext fun k => congrArg q.1 (Subsingleton.elim _ _))
  refine ⟨SSet.yonedaEquiv.symm s, ?_⟩
  erw [Equiv.apply_symm_apply]
  refine ⟨hsI, hsG, fun L φ i hi hφ => ?_, fun i p hpI hpG => ?_, Φ, ?_, hsupp, htime,
    fun _ _ => rfl⟩
  · refine SSet.yonedaEquiv.injective ?_
    simp only [SSet.yonedaEquiv_comp]
    erw [Equiv.apply_symm_apply]
    refine map_eq_map_unit_of_avoids (k := 2) (K := zeroIndex 0) (p := s) ?_ L φ i hi hφ
    intro y hy j hj c
    obtain ⟨q, rfl⟩ := hsupp.le hy
    rw [show s.1.1 = I from hsI]
    obtain ⟨h0, h1⟩ := hbtw (fun _ => q.1) q.2 j
    rcases (show (c : ℕ) = 0 ∨ (c : ℕ) = 1 by
      have : (c : ℕ) < 1 + 1 := lt_of_lt_of_eq c.2 (by fin_cases j <;> rfl)
      omega) with hc | hc
    · obtain rfl : c = 0 := Fin.ext hc
      exact Or.inr h0.le
    · obtain rfl : c = Fin.last _ := Fin.ext (hc.trans (by fin_cases j <;> rfl))
      exact Or.inl h1.le
  · refine Subtype.ext (Prod.ext (funext fun j => ?_) (funext fun β => ?_))
    · change (s.1.1 j).spatial (fun _ : Fin (0 + 1) => i) = p.1.1 j
      rw [hsI]
      exact hpI j
    · obtain rfl : β = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact ((congrArg (GraphInf.map _ ⁻¹' ·) hsG).trans
        (preimage_surfaceGraph g A _ _ (map_const_timePoint i))).trans hpG.symm
  · rintro ⟨t, x⟩ ⟨t', x'⟩ h
    obtain rfl : t = t' := (htime t x).symm.trans
      ((congrArg (fun z : TotalInf 2 1 => z.2.2.1 1) h).trans (htime t' x'))
    refine Prod.ext rfl (hinj (fun _ => t) (Prod.ext ?_ ?_))
    · exact extendZero_injective r (congrArg (fun z : TotalInf 2 1 => z.1) h)
    · exact congrArg (fun z : TotalInf 2 1 => z.2.1) h

section Framing

variable {X' Q' : Type} [TopologicalSpace X'] {E' : X' → Type} [∀ x, NormedAddCommGroup (E' x)]
  [∀ x, InnerProductSpace ℝ (E' x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E')]
  {φ' : Q' → OrthonormalFrameB 3 E'} {u : Q → Q'}
  {Φ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E × ℝ → TotalSpace (EuclideanSpace ℝ (Fin 3)) E'}
  {l : ℕ} {H : (Fin l → ℝ) → S → (Fin r → ℝ) × (Fin 2 → ℝ)}

omit [CompactSpace S] [FiberBundle (EuclideanSpace ℝ (Fin 2)) E]
  [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E] in
/-- **The framings of a stabilised family.** Linear maps that give positive frames on the positive
bases of the tangent planes at all times give, through `Φ`, framings at all times, and with them
the stabilisation of the family is the product with the unit interval. -/
theorem exists_framing_family (hΦ : IsStabilisingIso Φ)
    (hframe : ∀ q, IsStabilisedFrame Φ (φ q) (φ' (u q)))
    {g : (Fin l → ℝ) × S → X} (hg : Continuous g)
    (A : ∀ q, ((Fin r → ℝ) × (Fin 2 → ℝ)) →ₗ[ℝ] E (g q))
    (hA : Continuous fun z : ((Fin l → ℝ) × S) × ((Fin r → ℝ) × (Fin 2 → ℝ)) =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) (g z.1) (A z.1 z.2))
    (hpos : ∀ t x (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ
        (TangentSpace (𝓡 2) x)), b.orientation = o.toFun x → ∃ y : PositiveFrame φ, ∀ i,
      (⟨g (t, x), A (t, x) (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) (H t) x
        (b (Fin.cast finrank_euclideanSpace_fin.symm i)))⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin 2)) E) = ⟨y.proj, y.vec i⟩) :
    ∃ (g' : (Fin l → ℝ) × S → X')
      (A' : ∀ q, ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E' (g' q)),
      Continuous g' ∧
      Continuous (fun z : ((Fin l → ℝ) × S) × (((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ) =>
        TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) (g' z.1) (A' z.1 z.2)) ∧
      (∀ t, IsFraming φ' o (H t) (fun x => g' (t, x)) fun x => A' (t, x)) ∧
      (∀ q v c, (⟨g' q, A' q (v, c)⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E') =
        Φ (⟨g q, A q v⟩, c)) ∧
      ∀ I : ∀ i : Fin 3, IntSimplex (surfaceSteps i) l, I 2 = IntSimplex.unit _ l →
        stabiliseGraph Φ (surfaceGraph H g A) =
          productGraph H I (fun q => g' (q.1, q.2.1)) fun q => A' (q.1, q.2.1) := by
  obtain ⟨hc, ψ, Ψ, hψ, hΨ⟩ := id hΦ
  let A' : ∀ q, ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E' (ψ (g q)) := fun q =>
    (Ψ (g q)).toLinearMap.comp ((A q).prodMap LinearMap.id)
  have hval : ∀ q v c, (⟨ψ (g q), A' q (v, c)⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E') =
      Φ (⟨g q, A q v⟩, c) := fun q v c => (hΨ (⟨g q, A q v⟩, c)).symm
  have hA' : Continuous fun z : ((Fin l → ℝ) × S) × (((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ) =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) (ψ (g z.1)) (A' z.1 z.2) :=
    (hc.comp ((hA.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd))).congr fun z => (hval z.1 z.2.1 z.2.2).symm
  refine ⟨fun q => ψ (g q), A', hψ.comp hg, hA',
    fun t => ⟨(hψ.comp hg).comp (continuous_const.prodMk continuous_id),
      hA'.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd),
      fun x b hb => ?_⟩,
    hval, fun I hI => stabiliseGraph_surfaceGraph I hI A A' hval⟩
  obtain ⟨g₁, A₁, -, -, hfr, hval₁⟩ := exists_framing_stabilise hΦ hframe o
    (hg.comp (continuous_const.prodMk continuous_id)) (fun x => A (t, x))
    (hA.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)) (hpos t)
  obtain ⟨y, hy⟩ := hfr x b hb
  have hkey : ∀ w, (⟨ψ (g (t, x)), A' (t, x) w⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E') =
      ⟨g₁ x, A₁ x w⟩ := fun w => (hval _ w.1 w.2).trans (hval₁ x w.1 w.2).symm
  exact ⟨y, fun i => (hkey _).trans (hy i)⟩

end Framing

end FusionFieldTheory.Stabilise
