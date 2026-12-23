import Canon.CobordismProgram.CobordismCategory.Proofs.Topological.CompactFamily
import Canon.CobordismProgram.CobordismCategory.Proofs.Topological.EmbTopology
import Canon.CobordismProgram.CobordismCategory.Proofs.Topological.GraphMember
import Canon.Lemmas.ComparisonTheorems.CobordismCategory.Stages

/-!
# Charts of families of embedded manifolds

A continuous family of embeddings of a manifold in a euclidean space has charts that depend smoothly
on the point and continuously on the parameter, also in another euclidean space that contains the
images.  So have the cylinders over embeddings at one time.

## Main definitions

* `ComparisonTheorems.CobordismCategory.changeStage k N`: the first `N` coordinates of a point of `ℝ^k`.
* `ComparisonTheorems.CobordismCategory.cylinderPoint N f`: the cylinder over a family of embeddings.

## Main results

* `ComparisonTheorems.CobordismCategory.isFamilyOn_of_admissible`
* `ComparisonTheorems.CobordismCategory.hasChartAt_emb`
* `ComparisonTheorems.CobordismCategory.hasChartAt_cylinderPoint`
-/

open Set Filter Canon.Bordism CobordismProgram.Submanifolds CobordismProgram.Topological Manifold
open TopCat hiding carrier
open FurtherTheorems.TopologicalCobordism (isSmoothAlongFibres_comp isSmoothAlongFibres_pair)
open scoped Topology ContDiff

noncomputable section

namespace ComparisonTheorems.CobordismCategory

/-! ### Families parametrised by compact spaces -/

section Compact

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {D : FieldKind E}

/-- The kind of fields that are functions to the space of values of a given kind. -/
def functionKind (D : FieldKind E) : FieldKind E where
  Value := D.Value
  IsAdmissible _ _ := True
  map _ y := y
  map_id _ := rfl
  map_comp _ _ _ := rfl
  map_congr _ _ := rfl
  isAdmissible_map _ _ := trivial
  continuous_map := continuous_snd

variable [FiniteDimensional ℝ E] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {K Q : Type*} [TopologicalSpace K] [CompactSpace K] [TopologicalSpace Q]
  {φ : K × Q → E} {y : K × Q → D.Value} {v : Q → Member D} {W : Set (E × Q)} {d : ℕ}

/-- Injective images of a compact space form a family where there are charts and the values are
admissible. -/
theorem isFamilyOn_of_admissible (hF : Module.finrank ℝ F = d) (hφ : Continuous φ)
    (hy : Continuous y) (hinj : ∀ q, Function.Injective fun k ↦ φ (k, q)) (hW : IsOpen W)
    (hv : ∀ k q, v q (φ (k, q)) = some (y (k, q)))
    (hv' : ∀ p ∈ W, p ∈ familyGraph v → ∃ k, φ (k, p.2) = p.1)
    (hc : ∀ k q, (φ (k, q), q) ∈ W → HasChartAt F (D := functionKind D) φ y k q)
    (ha : ∀ k q, (φ (k, q), q) ∈ W →
      D.IsAdmissible (tangentSpan (carrier (v q)) (φ (k, q))) (y (k, q))) :
    IsFamilyOn D d W v := by
  have h : IsFamilyOn (functionKind D) d W v :=
    isFamilyOn_of_compact hF hφ hy hinj hW hv hv' hc
  refine ⟨h.isSubmanifold, h.isClosed, h.continuous_value, fun p hp ↦ ?_⟩
  obtain ⟨k, hk⟩ := hv' p.1 hp p.2
  have hval : fieldValue v p = y (k, p.1.2) :=
    Option.some_injective _ ((some_fieldValue v p).trans (hk ▸ hv k p.1.2))
  rw [hval, ← hk]
  exact ha k p.1.2 (by rwa [hk])

end Compact

/-! ### Change of the number of coordinates -/

/-- The first `N` coordinates of a point of `ℝ^k`. -/
def changeStage (k N : ℕ) : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  LinearMap.toContinuousLinearMap (truncate N ∘ₗ Finsupp.lcoeFun ∘ₗ finiteCoordinates k)

/-- A point of `ℝ^k` in `ℝ^N` does not move. -/
theorem finiteCoordinates_changeStage {k N : ℕ} {e : EuclideanSpace ℝ (Fin k)}
    (he : finiteCoordinates k e ∈ LinearMap.range (finiteCoordinates N)) :
    finiteCoordinates N (changeStage k N e) = finiteCoordinates k e :=
  finiteCoordinates_truncate he

section Embeddings

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {k N : ℕ}

/-- The derivative of a map to `ℝ^k` with values in `ℝ^N` has values in `ℝ^N`. -/
theorem mem_range_of_hasFDerivAt {g : F → EuclideanSpace ℝ (Fin k)}
    {A : F →L[ℝ] EuclideanSpace ℝ (Fin k)} {u : F} (hA : HasFDerivAt g A u)
    (hg : ∀ᶠ x in 𝓝 u, finiteCoordinates k (g x) ∈ LinearMap.range (finiteCoordinates N)) (v : F) :
    finiteCoordinates k (A v) ∈ LinearMap.range (finiteCoordinates N) := by
  refine mem_range_finiteCoordinates_iff.2 fun i hi ↦ ?_
  let l : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (Finsupp.lapply i ∘ₗ finiteCoordinates k)
  have hl : HasFDerivAt (fun _ : F ↦ (0 : ℝ)) (l.comp A) u :=
    (l.hasFDerivAt.comp u hA).congr_of_eventuallyEq
      (hg.mono fun x hx ↦ (mem_range_finiteCoordinates_iff.1 hx i hi).symm)
  exact DFunLike.congr_fun (hl.unique (hasFDerivAt_const 0 u)) v

variable [FiniteDimensional ℝ F] {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {Q : Type}
  [TopologicalSpace Q] {f : Q → Emb (EuclideanSpace ℝ (Fin k)) I M}
  {D : FieldKind (EuclideanSpace ℝ (Fin N))}

omit [FiniteDimensional ℝ F] in
/-- The derivative of an embedding in a chart is injective. -/
theorem exists_hasFDerivAt_emb (j : Emb (EuclideanSpace ℝ (Fin k)) I M) {m : M}
    (hm : I.IsInteriorPoint m) : ∃ A : F →L[ℝ] EuclideanSpace ℝ (Fin k),
      HasFDerivAt (fun x ↦ j.1 ((extChartAt I m).symm x)) A (extChartAt I m m) ∧
        Function.Injective A :=
  ⟨_, ((j.1.contMDiff m).mdifferentiableAt (by simp)).hasMFDerivAt.2.hasFDerivAt
    (mem_interior_iff_mem_nhds.1 hm),
      IsImmersionAt.mfderiv_injective (by simp) (j.2.isImmersion.isImmersionAt m)⟩

/-- **Embeddings in one euclidean space have charts** in another one that contains the images. -/
theorem hasChartAt_emb (hf : Continuous f)
    (hN : ∀ q m, finiteCoordinates k ((f q).1 m) ∈ LinearMap.range (finiteCoordinates N))
    {y : M × Q → D.Value} {m : M} (hm : I.IsInteriorPoint m) (q : Q) :
    HasChartAt F (D := functionKind D) (fun p : M × Q ↦ changeStage k N ((f p.2).1 p.1)) y m q := by
  obtain ⟨A, hA, hinj⟩ := exists_hasFDerivAt_emb (f q) hm
  refine ⟨interior (extChartAt I m).target, (extChartAt I m).symm, extChartAt I m m,
    isOpen_interior, I.isInteriorPoint_iff.1 hm, extChartAt_to_inv m, fun U' hU' ↦ ?_,
    isSmoothAlongFibres_comp (isSmoothAlongFibres_linear (changeStage k N))
      (isSmoothAlongFibres_emb hf m) fun _ _ ↦ mem_univ _, ?_, trivial⟩
  · filter_upwards [extChartAt_source_mem_nhds (I := I) m,
      (continuousAt_extChartAt (I := I) m).preimage_mem_nhds hU'] with m' h₁ h₂
    exact ⟨_, h₂, (extChartAt I m).left_inv h₁⟩
  · have hd : fibreDeriv (fun z : F × Q ↦ changeStage k N ((f z.2).1 ((extChartAt I m).symm z.1)))
        (extChartAt I m m, q) = (changeStage k N).comp A :=
      ((changeStage k N).hasFDerivAt.comp _ hA).fderiv
    refine (congrArg (fun L : F →L[ℝ] _ ↦ Function.Injective L) hd).mpr fun v w h ↦ ?_
    have key := mem_range_of_hasFDerivAt hA (.of_forall fun x ↦ hN q _)
    have h' : changeStage k N (A v) = changeStage k N (A w) := h
    exact hinj (finiteCoordinates_injective k ((finiteCoordinates_changeStage (key v)).symm.trans
      ((congrArg _ h').trans (finiteCoordinates_changeStage (key w)))))

end Embeddings

/-! ### Cylinders -/

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {k N : ℕ} [FiniteDimensional ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {Q : Type}
  [TopologicalSpace Q] {f : Q → Emb (EuclideanSpace ℝ (Fin (k + 1))) I M}
  {D : FieldKind (EuclideanSpace ℝ (Fin (N + 1)))}

/-- The point of the cylinder over the image of an embedding that lies at one time, in the first
coordinate. -/
def cylinderPoint (N : ℕ) (f : Q → Emb (EuclideanSpace ℝ (Fin (k + 1))) I M)
    (p : (M × Icc (-1 : ℝ) 1) × Q) : EuclideanSpace ℝ (Fin (N + 1)) :=
  changeStage (k + 1) (N + 1) ((f p.2).1 p.1.1) + EuclideanSpace.single 0 (p.1.2 : ℝ)

/-- **The cylinders over the images of embeddings** at one time have charts. -/
theorem hasChartAt_cylinderPoint (hf : Continuous f)
    (hN : ∀ q m, finiteCoordinates (k + 1) ((f q).1 m) ∈
      LinearMap.range (finiteCoordinates (N + 1)))
    (h₀ : ∀ q m m', (f q).1 m 0 = (f q).1 m' 0)
    {y : (M × Icc (-1 : ℝ) 1) × Q → D.Value} {m : M} (hm : I.IsInteriorPoint m)
    {τ : Icc (-1 : ℝ) 1} (hτ : (τ : ℝ) ∈ Ioo (-1 : ℝ) 1) (q : Q) :
    HasChartAt (F × ℝ) (D := functionKind D) (cylinderPoint N f) y (m, τ) q := by
  obtain ⟨A, hA, hinj⟩ := exists_hasFDerivAt_emb (f q) hm
  have h1 : (-1 : ℝ) ≤ 1 := by norm_num
  let c : F × ℝ → M × Icc (-1 : ℝ) 1 := fun x ↦ ((extChartAt I m).symm x.1, projIcc (-1) 1 h1 x.2)
  let e₀ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (N + 1)) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single 0 1)
  have he₀ : ∀ t, e₀ t = EuclideanSpace.single 0 t := fun t ↦ by
    ext i
    by_cases hi : i = 0 <;> simp [e₀, hi]
  have h₁ : IsSmoothAlongFibres (fun z : (F × ℝ) × Q ↦ z.1.1)
      ((interior (extChartAt I m).target ×ˢ Ioo (-1 : ℝ) 1) ×ˢ univ) :=
    isSmoothAlongFibres_linear (ContinuousLinearMap.fst ℝ F ℝ)
  have h₂ : IsSmoothAlongFibres (fun z : (F × ℝ) × Q ↦ z.1.2)
      ((interior (extChartAt I m).target ×ˢ Ioo (-1 : ℝ) 1) ×ˢ univ) :=
    isSmoothAlongFibres_linear (ContinuousLinearMap.snd ℝ F ℝ)
  have h₃ := isSmoothAlongFibres_comp (isSmoothAlongFibres_linear
    ((changeStage (k + 1) (N + 1)).coprod e₀)) (isSmoothAlongFibres_pair (isSmoothAlongFibres_comp
      (isSmoothAlongFibres_emb hf m) h₁ fun z hz ↦ ⟨hz.1.1, trivial⟩) h₂) fun _ _ ↦ mem_univ _
  have hc : ∀ z ∈ (interior (extChartAt I m).target ×ˢ Ioo (-1 : ℝ) 1) ×ˢ (univ : Set Q),
      cylinderPoint N f (c z.1, z.2) = (changeStage (k + 1) (N + 1)).coprod e₀
        ((f z.2).1 ((extChartAt I m).symm z.1.1), z.1.2) := fun z hz ↦ by
    have : (projIcc (-1) 1 h1 z.1.2 : ℝ) = z.1.2 :=
      congrArg Subtype.val (projIcc_of_mem h1 ⟨hz.1.2.1.le, hz.1.2.2.le⟩)
    rw [ContinuousLinearMap.coprod_apply, he₀, ← this]
    rfl
  have hO := (isOpen_interior (s := (extChartAt I m).target)).prod
    (isOpen_Ioo (a := (-1 : ℝ)) (b := 1))
  have hu : (extChartAt I m m, (τ : ℝ)) ∈ interior (extChartAt I m).target ×ˢ Ioo (-1 : ℝ) 1 :=
    ⟨I.isInteriorPoint_iff.1 hm, hτ⟩
  refine ⟨_, c, (extChartAt I m m, τ), hO, hu, Prod.ext (extChartAt_to_inv m) (projIcc_val h1 τ),
    fun U' hU' ↦ ?_, isSmoothAlongFibres_of_local fun z hz ↦ ⟨_, _, hO.prod isOpen_univ, hz, h₃,
      hc⟩, ?_, trivial⟩
  · have hg : ContinuousAt (fun p : M × Icc (-1 : ℝ) 1 ↦ (extChartAt I m p.1, (p.2 : ℝ)))
        (m, τ) := (ContinuousAt.comp (g := extChartAt I m) (continuousAt_extChartAt m)
      continuousAt_fst).prodMk (by fun_prop)
    filter_upwards [hg.preimage_mem_nhds hU', continuousAt_fst.preimage_mem_nhds
      (extChartAt_source_mem_nhds (I := I) m)] with p h₁ h₂
    exact ⟨_, h₁, Prod.ext ((extChartAt I m).left_inv h₂) (projIcc_val h1 p.2)⟩
  · have hd : fibreDeriv (fun z : (F × ℝ) × Q ↦ cylinderPoint N f (c z.1, z.2))
        ((extChartAt I m m, (τ : ℝ)), q) = ((changeStage (k + 1) (N + 1)).coprod e₀).comp
          (A.prodMap (ContinuousLinearMap.id ℝ ℝ)) := by
      refine (HasFDerivAt.congr_of_eventuallyEq (((changeStage (k + 1) (N + 1)).coprod
        e₀).hasFDerivAt.comp _ (hA.prodMap (extChartAt I m m, (τ : ℝ)) (hasFDerivAt_id _)))
          (eventually_of_mem (hO.mem_nhds hu) fun x hx ↦ ?_)).fderiv
      exact hc (x, q) ⟨hx, trivial⟩
    refine (congrArg (fun L : F × ℝ →L[ℝ] _ ↦ Function.Injective L) hd).mpr ?_
    have key := mem_range_of_hasFDerivAt hA (.of_forall fun x ↦ hN q _)
    have hA₀ : ∀ v, A v 0 = 0 := fun v ↦ by
      let l : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] ℝ := EuclideanSpace.proj 0
      exact DFunLike.congr_fun (((l.hasFDerivAt.comp _ hA).congr_of_eventuallyEq
        (.of_forall fun x ↦ (h₀ q m _))).unique (hasFDerivAt_const ((f q).1 m 0) _)) v
    rintro ⟨v, s⟩ ⟨w, t⟩ h
    have h' : changeStage (k + 1) (N + 1) (A v) + EuclideanSpace.single 0 s =
        changeStage (k + 1) (N + 1) (A w) + EuclideanSpace.single 0 t := by
      rw [← he₀, ← he₀]
      exact h
    have hz : ∀ v, changeStage (k + 1) (N + 1) (A v) 0 = 0 := fun v ↦ by
      rw [← finiteCoordinates_succ_zero, finiteCoordinates_changeStage (key v),
        finiteCoordinates_succ_zero, hA₀]
    have hst : s = t := by
      have := congrArg (fun e : EuclideanSpace ℝ (Fin (N + 1)) ↦ e 0) h'
      simpa [hz] using this
    subst hst
    refine Prod.ext (hinj (finiteCoordinates_injective (k + 1)
      ((finiteCoordinates_changeStage (key v)).symm.trans
      ((congrArg _ (add_right_cancel h')).trans (finiteCoordinates_changeStage (key w)))))) rfl

end ComparisonTheorems.CobordismCategory
