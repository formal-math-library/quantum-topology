/-
The direction of a boundary curve of a disoriented surface, read off from a collar.
-/
import Canon.Lemmas.Checks.DisorientedCobordism.Basic
import Canon.Lemmas.Checks.OpenClosed.CollarOrientation
import Canon.Lemmas.Manifold.HalfSpaceModelMap
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Lemmas.Manifold.OutwardTransfer

/-!
# Directions of boundary curves and collars

## Main result

* `ClarkMorrisonWalker.directedAlong_of_carriesOrientation`: a collar that preserves orientation
  runs against the boundary of the regions.
-/

open Set Function Topology Module Manifold
open scoped Manifold ContDiff

noncomputable section

namespace ClarkMorrisonWalker

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold (𝓡∂ 2) ∞ X] {d : Khovanov.DisorientedManifold (𝓡∂ 2) X}

/-- The inward vector of the bottom of a half-open band, turned over, points outward. -/
theorem isOutwardPointing_band (t : ℝ) : IsOutwardPointing ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
    ((halfLineMk 0, t) : EuclideanHalfSpace 1 × ℝ)
    ((-EuclideanSpace.single 0 1, 0) : EuclideanSpace ℝ (Fin 1) × ℝ) := by
  refine ⟨?_, 1, one_pos, fun s hs _ => ?_⟩
  · show (halfLineMk 0, t) ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (EuclideanHalfSpace 1 × ℝ)
    rw [ModelWithCorners.boundary_of_boundaryless_right]
    refine ⟨?_, mem_univ _⟩
    rw [HalfSpace.mem_boundary_iff]
    exact halfLineCoord_mk_of_nonneg le_rfl
  · rw [extChartAt_prod, ModelWithCorners.range_prod, interior_prod_eq,
      interior_range_modelWithCornersEuclideanHalfSpace]
    refine ⟨?_, by simp⟩
    have h : (extChartAt (𝓡∂ 1) (halfLineMk 0) (halfLineMk 0) : EuclideanSpace ℝ (Fin 1)) 0 = 0 :=
      halfLineCoord_mk_of_nonneg le_rfl
    show 0 < ((extChartAt (𝓡∂ 1) (halfLineMk 0) (halfLineMk 0) -
      s • -EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))) 0
    rw [PiLp.sub_apply, h]
    simpa using hs

/-- **Directions and collars.**  The bottom of a collar is directed as the boundary of the region,
outward normal first, if the collar reverses orientation. -/
theorem directedAlong_of_carriesOrientation {f : EuclideanHalfSpace 1 × ℝ → X} {t : ℝ} {b : Bool}
    (hf : MDifferentiableAt ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) f (halfLineMk 0, t))
    (hb : (𝓡∂ 2).IsBoundaryPoint (f (halfLineMk 0, t))) (hx : f (halfLineMk 0, t) ∉ d.seam)
    (ho : CarriesOrientation (E := EuclideanSpace ℝ (Fin 1) × ℝ) (E' := EuclideanSpace ℝ (Fin 2))
      ((BordismB.halfLine.prod lineOrientation).toFun (halfLineMk 0, t))
      (if b then -d.orient _ hx else d.orient _ hx)
      (mfderiv ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) f (halfLineMk 0, t))) :
    DirectedAlong d (f (halfLineMk 0, t))
      (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun s : ℝ => f (halfLineMk 0, s)) t (1 : ℝ)) b := by
  obtain ⟨A, hA, hAo⟩ := ho
  have h : finrank ℝ ℝ + 1 = finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [finrank_self, finrank_euclideanSpace_fin]
  let u : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (EuclideanSpace ℝ (Fin 1)) :=
    (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm)
  let w : Basis (Fin (finrank ℝ ℝ)) ℝ ℝ :=
    (Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)
  let ℓ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).toLinearMap ∘ₗ LinearMap.fst ℝ _ ℝ) ∘ₗ
      A.symm.toLinearMap
  have hℓ : ∀ q, ℓ (A q) = q.1 0 := fun q => by simp [ℓ]
  obtain ⟨c, hc0, hc⟩ := Checks.exists_basis_cons h (L := A.toLinearMap ∘ₗ LinearMap.inr ℝ _ ℝ)
    (A.injective.comp fun _ _ e => congrArg Prod.snd e) w (ℓ := ℓ) (fun q => (hℓ _).trans rfl)
    (v := A (-EuclideanSpace.single 0 1, 0)) (by rw [hℓ]; simp)
  have key := Checks.map_prod_eq_neg_iff (e := u)
    (fun i => by simp [u, Subsingleton.elim _ (0 : Fin 1)]) A ℓ (fun q => (hℓ _).trans rfl)
    (by rw [hℓ]; simp) w.orientation (d.orient _ hx) h w c (by rw [hc0, hℓ]; simp) hc
  let e : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    c.reindex (finCongr finrank_euclideanSpace_fin)
  have he0 : e 0 = A (-EuclideanSpace.single 0 1, 0) :=
    ((c.reindex_apply _ _).trans (congrArg c (Fin.ext (by simp)))).trans hc0
  have he1 : e 1 = A (0, 1) := by
    refine ((c.reindex_apply _ _).trans (congrArg c ?_)).trans
      ((hc ⟨0, by rw [finrank_self]; exact one_pos⟩).trans (by simp [w]))
    ext
    simp
  refine ⟨hx, e, ?_, ?_, ?_⟩
  · exact (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => IsOutwardPointing (𝓡∂ 2)
      (f (halfLineMk 0, t)) v) (he0.trans (hA _))).mpr
      ((isOutwardPointing_band t).map_mfderiv hf ((funext hA : ⇑A = _) ▸ A.bijective) hb)
  · exact he1.trans ((hA _).trans (Checks.mfderiv_bottom hf (1 : ℝ)))
  · have he : e.reindex (finCongr finrank_euclideanSpace_fin.symm) = c := by
      ext i
      simp [e]
    refine (?_ : (e.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation =
      d.orient _ hx ↔ b = true)
    rw [he]
    cases b
    · refine iff_of_false (fun h => ?_) Bool.false_ne_true
      exact Module.Ray.ne_neg_self (d.orient _ hx) (hAo.symm.trans (key.2 (iff_of_true rfl h)))
    · exact iff_of_true ((key.1 hAo).1 rfl) rfl

end ClarkMorrisonWalker
