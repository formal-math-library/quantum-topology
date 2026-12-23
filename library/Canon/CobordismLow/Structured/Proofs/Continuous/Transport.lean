import Canon.Bridge.Proofs.HigherBord.Smoothing.Tuples
import Canon.CobordismLow.Structured.Proofs.Continuous.Retraction

/-!
# Smoothing tuples of bordisms with a transport of tangent spaces

A roomy tuple of families with smooth intervals, smooth on some faces, deforms to a smooth one
together with a continuous map back to the tuple and linear isomorphisms of the tangent spaces,
identical at the start and over the faces.  Fields of every kind follow the deformation.

The proof works in `ℝ^N` and the chart of the simplex.  Projections onto tangent spaces near the
tuple are injective on the tangent spaces at the nearest point of the tuple, and surject onto the
times over slightly enlarged intervals: both are open conditions, kept by the smoothing.

## Main definitions

* `CobordismLow.lastTimes`: the times from a direction on, in coordinates.
* `CobordismLow.smoothedPart`: a part of the deformed tuple, back in the ambient space.

## Main results

* `CobordismLow.exists_isOpen_injOn_tangent`: the first condition.
* `CobordismLow.isParamFamilyIn_smoothedPart`: the deformed parts are families.
* `CobordismLow.exists_tupleTransport`: the transport.
-/

open Set Filter Canon.Bordism HigherBord
open scoped ContDiff Topology unitInterval

namespace CobordismLow

/-- Injective maps out of a finite-dimensional space form an open set. -/
theorem isOpen_setOfPred_injective {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] :
    IsOpen {A : E →L[ℝ] X | Function.Injective A} := by
  refine isOpen_iff_mem_nhds.2 fun A hA ↦ ?_
  obtain ⟨r, hr⟩ := A.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hA)
  let R : X →L[ℝ] E := r.toContinuousLinearMap
  have hRA : R.comp A = 1 := ContinuousLinearMap.ext fun x ↦ DFunLike.congr_fun hr x
  have hc : Continuous fun B : E →L[ℝ] X ↦ R.comp B := continuous_const.clm_comp continuous_id
  filter_upwards [(Units.isOpen.preimage hc).mem_nhds
    (show IsUnit (R.comp A) from hRA ▸ isUnit_one)] with B hB x y h
  exact (ContinuousLinearMap.isUnit_iff_bijective.1 hB).1 (congrArg R h)

section Tangent

variable {n : ℕ} {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Near a fibrewise submanifold closed in an open set there are a retraction and an open condition
on linear maps, met by the projections onto the tangent spaces, making them injective on the
tangent spaces at the retracts. -/
theorem exists_isOpen_injOn_tangent {S B : Set (E × V)} (hS : IsFibrewiseSubmanifold n S)
    (hB : IsOpen B) (hSB : S ⊆ B) (hcl : ∀ x ∈ closure S, x ∈ B → x ∈ S) :
    ∃ (U : Set (E × V)) (r : E × V → E) (T : Set ((E × V) × (E →L[ℝ] E))),
      IsOpen T ∧ ContinuousOn r U ∧ (∀ x ∈ U, (r x, x.2) ∈ S) ∧ (∀ x ∈ S, r x = x.1) ∧
      (∀ x ∈ S, ∀ P : E →L[ℝ] E, IsIdempotentElem P → LinearMap.range P.toLinearMap =
        Submodule.span ℝ (tangentConeAt ℝ {e | (e, x.2) ∈ S} x.1) → (x, P) ∈ T) ∧
      ∀ z ∈ T, z.1 ∈ U ∧
        InjOn z.2 (Submodule.span ℝ (tangentConeAt ℝ {e | (e, z.1.2) ∈ S} (r z.1))) := by
  obtain ⟨U, r, hU, hSU, hrc, hrS, hrid⟩ := exists_retraction_nhds hS hB hSB hcl
  obtain ⟨g, Wg, hWg, hSWg, hg, hgS, -⟩ := exists_defectMap hS
  let Pr : E × V → E →L[ℝ] E := fun x ↦ 1 - fibreDeriv g (r x, x.2)
  have hPrc : ContinuousOn Pr U := continuousOn_const.sub
    ((hg.fibreDeriv hWg).continuousOn.comp (hrc.prodMk continuous_snd.continuousOn)
      fun x hx ↦ hSWg (hrS x hx))
  have hPrfix : ∀ x ∈ U, ∀ v ∈ Submodule.span ℝ
      (tangentConeAt ℝ {e | (e, x.2) ∈ S} (r x)), Pr x v = v := fun x hx v hv ↦ by
    rw [← (hgS _ (hrS x hx)).2.2] at hv
    show v - fibreDeriv g (r x, x.2) v = v
    rw [show fibreDeriv g (r x, x.2) v = 0 from hv, sub_zero]
  have hPrmem : ∀ x ∈ U, ∀ v, Pr x v ∈ Submodule.span ℝ
      (tangentConeAt ℝ {e | (e, x.2) ∈ S} (r x)) := fun x hx v ↦ by
    rw [← (hgS _ (hrS x hx)).2.2]
    show fibreDeriv g (r x, x.2) (v - fibreDeriv g (r x, x.2) v) = 0
    rw [map_sub, show fibreDeriv g (r x, x.2) (fibreDeriv g (r x, x.2) v) = _ from
      DFunLike.congr_fun (hgS _ (hrS x hx)).2.1.eq v, sub_self]
  let test : (E × V) × (E →L[ℝ] E) → E →L[ℝ] E × E := fun z ↦
    (z.2.comp (Pr z.1)).prod (1 - Pr z.1)
  refine ⟨U, r, {z | z.1 ∈ U ∧ Function.Injective (test z)}, ?_, hrc, hrS, hrid,
    fun x hx P hP hrange ↦ ⟨hSU hx, ?_⟩, fun z hz ↦ ⟨hz.1, fun x hx y hy h ↦ hz.2 ?_⟩⟩
  · refine ContinuousOn.isOpen_inter_preimage ?_ (hU.preimage continuous_fst)
      isOpen_setOfPred_injective
    have h := hPrc.comp continuous_fst.continuousOn (fun z hz ↦ hz :
      MapsTo (Prod.fst : (E × V) × (E →L[ℝ] E) → _) (Prod.fst ⁻¹' U) U)
    exact (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp_continuousOn
      ((continuous_snd.continuousOn.clm_comp h).prodMk (continuousOn_const.sub h))
  · refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
    have h1 : P (Pr x v) = 0 := congrArg Prod.fst hv
    have h2 : v - Pr x v = 0 := congrArg Prod.snd hv
    rw [sub_eq_zero] at h2
    have h3 := hPrmem x (hSU hx) v
    rw [← h2, hrid x hx, ← hrange] at h3
    obtain ⟨u, rfl⟩ := h3
    rw [← h2] at h1
    rwa [show P (P.toLinearMap u) = P.toLinearMap u from DFunLike.congr_fun hP.eq u] at h1
  · exact Prod.ext
      (show z.2 (Pr _ x) = z.2 (Pr _ y) by
        rw [hPrfix _ hz.1 x hx, hPrfix _ hz.1 y hy, h])
      (show x - Pr _ x = y - Pr _ y by
        rw [hPrfix _ hz.1 x hx, hPrfix _ hz.1 y hy, sub_self, sub_self])

end Tangent

variable {n d m l N : ℕ} {k : Fin d → ℕ}

/-- The times from a direction on, of a vector in `ℝ^N × ℝ^d`. -/
noncomputable def lastTimes (N : ℕ) (i : Fin d) :
    (Fin N → ℝ) × (Fin d → ℝ) →L[ℝ] ({j : Fin d // i ≤ j} → ℝ) :=
  ContinuousLinearMap.pi fun j ↦
    (ContinuousLinearMap.proj j.1).comp (ContinuousLinearMap.snd ℝ _ _)

/-- The image of a map of `ℝ^N × ℝ^d` surjects onto the times from `i` on exactly when the map
followed by these times is surjective. -/
theorem surjectsOntoTimesFrom_map_range_iff {i : Fin d}
    {P : (Fin N → ℝ) × (Fin d → ℝ) →L[ℝ] (Fin N → ℝ) × (Fin d → ℝ)} :
    SurjectsOntoTimesFrom ((LinearMap.range P.toLinearMap).map (inclLinear d N).toLinearMap) i ↔
      Function.Surjective ((lastTimes N i).comp P) := by
  refine ⟨fun h w ↦ ?_, fun h w ↦ ?_⟩
  · obtain ⟨e, ⟨u, ⟨a, rfl⟩, rfl⟩, he⟩ := h fun j ↦ if hj : i ≤ j then w ⟨j, hj⟩ else 0
    exact ⟨a, funext fun j' ↦ (he j'.1 j'.2).trans (dif_pos j'.2)⟩
  · obtain ⟨a, ha⟩ := h fun j' ↦ w j'.1
    exact ⟨_, ⟨_, ⟨a, rfl⟩, rfl⟩, fun j' hj' ↦ congrFun ha ⟨j', hj'⟩⟩

/-- Surjecting onto the times over closed intervals depending continuously on the parameter is an
open condition on a point and a linear map. -/
theorem isOpen_setOfPred_surjective_lastTimes {V : Type} [TopologicalSpace V]
    (lo hi : ∀ i, Fin (k i + 1) → C(V, ℝ)) :
    IsOpen {z : (((Fin N → ℝ) × (Fin d → ℝ)) × V) ×
        ((Fin N → ℝ) × (Fin d → ℝ) →L[ℝ] (Fin N → ℝ) × (Fin d → ℝ)) |
      ∀ i j, z.1.1.2 i ∈ Icc (lo i j z.1.2) (hi i j z.1.2) →
        Function.Surjective ((lastTimes N i).comp z.2)} := by
  simp only [imp_iff_not_or, Set.ofPred_forall]
  refine isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦ ?_
  have ht : Continuous fun x : ((Fin N → ℝ) × (Fin d → ℝ)) × V ↦ x.1.2 i :=
    (continuous_apply i).comp continuous_fst.snd
  have hband : IsClosed {x : ((Fin N → ℝ) × (Fin d → ℝ)) × V |
      x.1.2 i ∈ Icc (lo i j x.2) (hi i j x.2)} :=
    (isClosed_le ((lo i j).continuous.comp continuous_snd) ht).inter
      (isClosed_le ht ((hi i j).continuous.comp continuous_snd))
  exact (hband.isOpen_compl.preimage continuous_fst).union
    (isOpen_setOfPred_surjective.preimage (continuous_const.clm_comp continuous_snd))

/-- The members of a tuple in `ℝ^N` have bounded heights. -/
theorem exists_forall_height_le {Q : Type} [TopologicalSpace Q] (G : ParamFamily n d m k Q)
    (hN : ∀ β, IsParamFamilyIn n N G.grid (G.part β)) :
    ∃ C, ∀ x : ((Fin N → ℝ) × (Fin d → ℝ)) × Q, paramIncl N x ∈ G.total → ‖x.1.1‖ ≤ C := by
  have hb : ∀ β, ∀ j : Fin N, ∃ C, ∀ p ∈ G.part β, ‖p.1.1 j‖ ≤ C := fun β j ↦ by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1
      (Bornology.forall_isBounded_image_eval_iff.2 (hN β).bounded (j : ℕ))
    exact ⟨C, fun p hp ↦ hC _ ⟨p.1.1, ⟨p, hp, rfl⟩, rfl⟩⟩
  choose C hC using hb
  refine ⟨∑ β, ∑ j, |C β j|, fun x hx ↦
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j ↦ ?_⟩
  obtain ⟨β, hβ⟩ := mem_iUnion.1 hx
  have h1 : ‖x.1.1 j‖ ≤ C β j := by simpa [paramIncl] using hC β j _ hβ
  refine (h1.trans (le_abs_self _)).trans ((Finset.single_le_sum (f := fun j ↦ |C β j|)
    (fun j _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans ?_)
  exact Finset.single_le_sum (f := fun β ↦ ∑ j, |C β j|)
    (fun β _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _) (Finset.mem_univ β)

/-- The coordinates over which the times lie in the box of a grid form an open set. -/
theorem isOpen_setOfPred_mem_box (K : ParamGrid k (ExtSimplex l)) :
    IsOpen {x : ((Fin N → ℝ) × (Fin d → ℝ)) × (Fin l → ℝ) |
      (x.1.2, (ExtSimplex.chart l).symm x.2) ∈ K.box} := by
  have ht : ∀ i : Fin d, Continuous fun x : ((Fin N → ℝ) × (Fin d → ℝ)) × (Fin l → ℝ) ↦ x.1.2 i :=
    fun i ↦ (continuous_apply i).comp continuous_fst.snd
  have hg : ∀ g : C(ExtSimplex l, ℝ), Continuous fun x : ((Fin N → ℝ) × (Fin d → ℝ)) ×
      (Fin l → ℝ) ↦ g ((ExtSimplex.chart l).symm x.2) :=
    fun g ↦ g.continuous.comp ((ExtSimplex.chart l).symm.continuous.comp continuous_snd)
  rw [show {x : ((Fin N → ℝ) × (Fin d → ℝ)) × (Fin l → ℝ) |
      (x.1.2, (ExtSimplex.chart l).symm x.2) ∈ K.box} = ⋂ i : Fin d,
        {x | K.lo i 0 ((ExtSimplex.chart l).symm x.2) < x.1.2 i} ∩
          {x | x.1.2 i < K.hi i (Fin.last (k i)) ((ExtSimplex.chart l).symm x.2)} by
    ext x; simp [ParamGrid.box]]
  exact isOpen_iInter_of_finite fun i ↦
    (isOpen_lt (hg _) (ht i)).inter (isOpen_lt (ht i) (hg _))

/-- A family smooth along the maps into some faces deforms to a smooth one, keeping an open
condition and the family over these faces. -/
theorem exists_familySmoothing_faces {F : Finset (Fin (l + 1))}
    {S B : Set (((Fin N → ℝ) × (Fin d → ℝ)) × (Fin l → ℝ))} (hS : IsFibrewiseSubmanifold n S)
    (hB : IsOpen B) (hSB : S ⊆ B) (hcl : ∀ x ∈ closure S, x ∈ B → x ∈ S)
    (hsm : ∀ j ∈ F, ∀ γ : (Fin l → ℝ) → ExtSimplex l, ContDiff ℝ ∞ (fun v ↦ (γ v).1) →
      (∀ v, (γ v).1 j = 0) → IsSmoothFamilyOn n
        ((fun x : ((Fin N → ℝ) × (Fin d → ℝ)) × (Fin l → ℝ) ↦
          (x.1, ExtSimplex.chart l (γ x.2))) ⁻¹' S) univ)
    {T : Set ((((Fin N → ℝ) × (Fin d → ℝ)) × (Fin l → ℝ)) ×
      ((Fin N → ℝ) × (Fin d → ℝ) →L[ℝ] (Fin N → ℝ) × (Fin d → ℝ)))} (hT : IsOpen T)
    (hST : ∀ x ∈ S, ∀ P : (Fin N → ℝ) × (Fin d → ℝ) →L[ℝ] (Fin N → ℝ) × (Fin d → ℝ),
      IsIdempotentElem P → LinearMap.range P.toLinearMap =
        Submodule.span ℝ (tangentConeAt ℝ {e | (e, x.2) ∈ S} x.1) → (x, P) ∈ T) :
    ∃ Z P, IsFamilySmoothing n S B (faceUnion F) T Z P := by
  refine exists_familySmoothing hS hB hSB hcl (isClosed_faceUnion F)
    {ψ | ∃ j ∈ F, ∃ γ : (Fin l → ℝ) → ExtSimplex l, ContDiff ℝ ∞ (fun v ↦ (γ v).1) ∧
      (∀ v, (γ v).1 j = 0) ∧ ψ = ExtSimplex.chart l ∘ γ} ?_
    (fun g W' hg ↦ isRelSmooth_faceUnion F fun j hj γ hγ hγj ↦
      hg _ ⟨j, hj, γ, hγ, hγj, rfl⟩) hT hST
  rintro _ ⟨j, hj, γ, hγ, hγj, rfl⟩
  exact ⟨contDiff_pi.2 fun i ↦ (contDiff_apply ℝ ℝ i.succ).comp hγ, hsm j hj γ hγ hγj⟩

/-- A map between two subspaces of equal dimension, injective on the first and with the second
as range, carries the first onto the second, also after including into the ambient space. -/
theorem injOn_and_map_inclLinear {P : (Fin N → ℝ) × (Fin d → ℝ) →L[ℝ] (Fin N → ℝ) × (Fin d → ℝ)}
    {V V' : Submodule ℝ ((Fin N → ℝ) × (Fin d → ℝ))} (hinj : InjOn P V)
    (hP : LinearMap.range P.toLinearMap = V')
    (hdim : Module.finrank ℝ V = Module.finrank ℝ V') :
    InjOn ((inclLinear d N).comp (P.comp (projLinear d N)))
        (V.map (inclLinear d N).toLinearMap : Set (Canon.Bordism.Ambient d)) ∧
      (V.map (inclLinear d N).toLinearMap).map
          ((inclLinear d N).comp (P.comp (projLinear d N))).toLinearMap =
        V'.map (inclLinear d N).toLinearMap := by
  have hpi : ∀ u, projLinear d N (inclLinear d N u) = u := projLinear_inclLinear
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
    have h' : inclLinear d N (P (projLinear d N (inclLinear d N x))) =
        inclLinear d N (P (projLinear d N (inclLinear d N y))) := h
    rw [hpi x, hpi y] at h'
    exact congrArg (inclLinear d N) (hinj hx hy (Function.LeftInverse.injective hpi h'))
  · rw [← Submodule.map_comp, show ((inclLinear d N).comp
      (P.comp (projLinear d N))).toLinearMap.comp (inclLinear d N).toLinearMap =
        (inclLinear d N).toLinearMap.comp P.toLinearMap from
        LinearMap.ext fun x ↦ congrArg (fun u ↦ inclLinear d N (P u)) (hpi x), Submodule.map_comp,
      ← hP]
    congr 1
    refine Submodule.eq_of_le_of_finrank_eq LinearMap.map_le_range ?_
    rw [hP, ← hdim]
    exact (LinearEquiv.ofBijective (P.toLinearMap.submoduleMap _)
      ⟨fun x y h ↦ Subtype.ext (hinj x.2 y.2 (congrArg Subtype.val h)),
        LinearMap.submoduleMap_surjective _ _⟩).finrank_eq.symm

/-- A point over the simplex and a time of deformation, in `ℝ^N` and the chart of the simplex. -/
noncomputable def chartCoord (N : ℕ) (p : Canon.Bordism.Ambient d × (ExtSimplex l × I)) :
    ((Fin N → ℝ) × (Fin d → ℝ)) × ((Fin l → ℝ) × I) :=
  (projLinear d N p.1, (ExtSimplex.chart l p.2.1, p.2.2))

/-- The coordinates are continuous. -/
theorem continuous_chartCoord : Continuous (chartCoord (d := d) (l := l) N) :=
  ((projLinear d N).continuous.comp continuous_fst).prodMk
    (((ExtSimplex.chart l).continuous.comp continuous_snd.fst).prodMk continuous_snd.snd)

/-- The coordinates of a point of `ℝ^N`. -/
theorem chartCoord_paramIncl (x : ((Fin N → ℝ) × (Fin d → ℝ)) × (ExtSimplex l × I)) :
    chartCoord N (paramIncl N x) = (x.1, (ExtSimplex.chart l x.2.1, x.2.2)) := by
  rw [paramIncl_eq]
  exact Prod.ext (projLinear_inclLinear x.1) rfl

/-- The part of a deformed tuple lying in an open set of coordinates and parameters. -/
def smoothedPart (N : ℕ) (Z : Set (((Fin N → ℝ) × (Fin d → ℝ)) × ((Fin l → ℝ) × I)))
    (U : Set (((Fin N → ℝ) × (Fin d → ℝ)) × (Fin l → ℝ))) :
    Set (Canon.Bordism.Ambient d × (ExtSimplex l × I)) :=
  {p | (∀ j, N ≤ j → p.1.1 j = 0) ∧ chartCoord N p ∈ Z ∧
    ((chartCoord N p).1, (chartCoord N p).2.1) ∈ U}

/-- A point of `ℝ^N` is in a part exactly when its coordinates are. -/
theorem paramIncl_mem_smoothedPart_iff
    {Z : Set (((Fin N → ℝ) × (Fin d → ℝ)) × ((Fin l → ℝ) × I))}
    {U : Set (((Fin N → ℝ) × (Fin d → ℝ)) × (Fin l → ℝ))}
    (x : ((Fin N → ℝ) × (Fin d → ℝ)) × (ExtSimplex l × I)) :
    paramIncl N x ∈ smoothedPart N Z U ↔
      (x.1, (ExtSimplex.chart l x.2.1, x.2.2)) ∈ Z ∧ (x.1, ExtSimplex.chart l x.2.1) ∈ U := by
  show _ ∧ chartCoord N (paramIncl N x) ∈ Z ∧ _ ↔ _
  rw [chartCoord_paramIncl]
  exact and_iff_right fun j hj ↦ dif_neg (not_lt.2 hj)

section Deformed

variable {G : ParamFamily n d m k (ExtSimplex l)}
  {S B : Set (((Fin N → ℝ) × (Fin d → ℝ)) × (Fin l → ℝ))} {H : Set (Fin l → ℝ)}
  {T : Set ((((Fin N → ℝ) × (Fin d → ℝ)) × (Fin l → ℝ)) ×
    ((Fin N → ℝ) × (Fin d → ℝ) →L[ℝ] (Fin N → ℝ) × (Fin d → ℝ)))}
  {Z : Set (((Fin N → ℝ) × (Fin d → ℝ)) × ((Fin l → ℝ) × I))}
  {P : ((Fin N → ℝ) × (Fin d → ℝ)) × ((Fin l → ℝ) × I) →
    (Fin N → ℝ) × (Fin d → ℝ) →L[ℝ] (Fin N → ℝ) × (Fin d → ℝ)}

/-- The tangent spaces of a deformed part are the ranges of the projections. -/
theorem paramTangent_smoothedPart (hZ : IsFamilySmoothing n S B H T Z P)
    {U : Set (((Fin N → ℝ) × (Fin d → ℝ)) × (Fin l → ℝ))} (hU : IsOpen U)
    {p : Canon.Bordism.Ambient d × (ExtSimplex l × I)} (hp : p ∈ smoothedPart N Z U) :
    paramTangent (smoothedPart N Z U) p =
      (LinearMap.range (P (chartCoord N p)).toLinearMap).map (inclLinear d N).toLinearMap := by
  obtain ⟨x, rfl⟩ := exists_paramIncl hp.1
  obtain ⟨hz, hzU⟩ := (paramIncl_mem_smoothedPart_iff x).1 hp
  rw [paramTangent_paramIncl (N := N) (fun y hy ↦ hy.1) x, chartCoord_paramIncl, hZ.range_eq _ hz]
  congr 2
  refine tangentConeAt_congr (nhdsWithin_eq_iff_eventuallyEq.2 (Filter.eventuallyEq_set.2 ?_))
  have hev : ∀ᶠ e in 𝓝 x.1, (e, ExtSimplex.chart l x.2.1) ∈ U :=
    ((Continuous.prodMk_left (ExtSimplex.chart l x.2.1)).tendsto x.1).eventually
      (hU.mem_nhds hzU)
  filter_upwards [hev] with e he
  exact (paramIncl_mem_smoothedPart_iff (e, x.2)).trans (and_iff_left he)

/-- **The parts of a deformed tuple are families of bordisms**, when they are cut out by disjoint
open sets, their heights are bounded and their projections surject onto the times over the
intervals. -/
theorem isParamFamilyIn_smoothedPart (hZ : IsFamilySmoothing n S B H T Z P)
    (hB : B = {x | (x.1.2, (ExtSimplex.chart l).symm x.2) ∈ G.grid.box})
    {U : Fin m → Set (((Fin N → ℝ) × (Fin d → ℝ)) × (Fin l → ℝ))} (hU : ∀ β, IsOpen (U β))
    (hUd : Pairwise (Function.onFun Disjoint U)) (hUZ : ∀ z ∈ Z, ∃ β, (z.1, z.2.1) ∈ U β)
    {C : ℝ} (hC : ∀ z ∈ Z, ‖z.1.1‖ ≤ C)
    (hcut : ∀ z ∈ Z, ∀ i j, z.1.2 i ∈ Icc (G.grid.lo i j ((ExtSimplex.chart l).symm z.2.1))
        (G.grid.hi i j ((ExtSimplex.chart l).symm z.2.1)) →
      Function.Surjective ((lastTimes N i).comp (P z))) (β : Fin m) :
    IsParamFamilyIn n N (G.grid.pull ⟨Prod.fst, continuous_fst⟩ : ParamGrid k (ExtSimplex l × I))
      (smoothedPart N Z (U β)) := by
  have hπ : Continuous fun z : ((Fin N → ℝ) × (Fin d → ℝ)) × ((Fin l → ℝ) × I) ↦ (z.1, z.2.1) :=
    continuous_fst.prodMk continuous_snd.fst
  have hbox : ∀ p : Canon.Bordism.Ambient d × (ExtSimplex l × I),
      ((chartCoord N p).1, (chartCoord N p).2.1) ∈ B ↔
        paramTime p ∈ (G.grid.pull ⟨Prod.fst, continuous_fst⟩).box := fun p ↦ by
    rw [hB]
    show (p.1.2, (ExtSimplex.chart l).symm (ExtSimplex.chart l p.2.1)) ∈ G.grid.box ↔ _
    rw [Homeomorph.symm_apply_apply]
    rfl
  refine
    { mem_box := fun p hp ↦ (hbox p).1 (hZ.mem _ hp.2.1).1
      eq_zero := fun p hp ↦ hp.1
      isFibrewiseSubmanifold := ?_
      isClosed := fun p hp hpB ↦ ?_
      bounded := ?_
      submersive := fun p hp i j hj ↦ ?_ }
  · have h : IsFibrewiseSubmanifold n (Z ∩ (fun z ↦ (z.1, z.2.1)) ⁻¹' U β) := .of_local fun z hz ↦
      ⟨Z, _, hZ.isFibrewiseSubmanifold, hz.1, (hU β).preimage hπ, hz.2,
        fun w hw ↦ and_iff_left hw⟩
    convert h.preimage (((ExtSimplex.chart l).continuous.comp continuous_fst).prodMk
      continuous_snd) using 1
    ext x
    exact paramIncl_mem_smoothedPart_iff x
  · have hz : chartCoord N p ∈ Z :=
      hZ.isClosed _ (map_mem_closure continuous_chartCoord hp fun _ h ↦ h.2.1) ((hbox p).2 hpB)
    refine ⟨fun j hj ↦ closure_minimal (fun y hy ↦ hy.1 j hj) (isClosed_eq
      ((continuous_apply j).comp (continuous_fst.comp continuous_fst)) continuous_const) hp,
      hz, ?_⟩
    obtain ⟨γ, hγ⟩ := hUZ _ hz
    obtain ⟨y, hyU, hy⟩ := mem_closure_iff.1 hp _
      ((hU γ).preimage (hπ.comp continuous_chartCoord)) hγ
    rcases eq_or_ne γ β with rfl | hne
    · exact hγ
    · exact absurd hy.2.2 (disjoint_left.1 (hUd hne) hyU)
  · refine Bornology.forall_isBounded_image_eval_iff.1 fun j ↦ ?_
    refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := max C 0)).subset ?_
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    rw [mem_closedBall_zero_iff]
    by_cases hj : j < N
    · exact ((norm_le_pi_norm (projLinear d N p.1).1 ⟨j, hj⟩).trans (hC _ hp.2.1)).trans
        (le_max_left _ _)
    · show ‖p.1.1 j‖ ≤ _
      rw [hp.1 j (not_lt.1 hj), norm_zero]
      exact le_max_right _ _
  · rw [paramTangent_smoothedPart hZ (hU β) hp]
    refine surjectsOntoTimesFrom_map_range_iff.2 (hcut _ hp.2.1 i j ?_)
    show p.1.2 i ∈ Icc (G.grid.lo i j ((ExtSimplex.chart l).symm (ExtSimplex.chart l p.2.1)))
      (G.grid.hi i j ((ExtSimplex.chart l).symm (ExtSimplex.chart l p.2.1)))
    rw [Homeomorph.symm_apply_apply]
    exact hj

end Deformed

/-- A tuple in `ℝ^N` and the chart of the simplex is a fibrewise submanifold, closed in the box,
with the tangent spaces of the tuple. -/
theorem chartTotal_facts {G : ParamFamily n d m k (ExtSimplex l)}
    (hN : ∀ β, IsParamFamilyIn n N G.grid (G.part β)) :
    let S : Set (((Fin N → ℝ) × (Fin d → ℝ)) × (Fin l → ℝ)) :=
      (fun x ↦ paramIncl N (x.1, (ExtSimplex.chart l).symm x.2)) ⁻¹' G.total
    let B : Set (((Fin N → ℝ) × (Fin d → ℝ)) × (Fin l → ℝ)) :=
      {x | (x.1.2, (ExtSimplex.chart l).symm x.2) ∈ G.grid.box}
    IsFibrewiseSubmanifold n S ∧ S ⊆ B ∧ (∀ x ∈ closure S, x ∈ B → x ∈ S) ∧
      ∀ x ∈ S, paramTangent G.total (paramIncl N (x.1, (ExtSimplex.chart l).symm x.2)) =
        (Submodule.span ℝ (tangentConeAt ℝ {e | (e, x.2) ∈ S} x.1)).map
          (inclLinear d N).toLinearMap := by
  intro S B
  have hcont : Continuous fun x : ((Fin N → ℝ) × (Fin d → ℝ)) × (Fin l → ℝ) ↦
      paramIncl N (x.1, (ExtSimplex.chart l).symm x.2) := (continuous_paramIncl N).comp
    (continuous_fst.prodMk ((ExtSimplex.chart l).symm.continuous.comp continuous_snd))
  have hzero : ∀ p ∈ G.total, ∀ j, N ≤ j → p.1.1 j = 0 := fun p hp ↦ by
    obtain ⟨β, hβ⟩ := mem_iUnion.1 hp
    exact (hN β).eq_zero p hβ
  refine ⟨(G.isFibrewiseSubmanifold_total hN).preimage (ExtSimplex.chart l).symm.continuous,
    fun x hx ↦ ?_, fun x hx hxB ↦ ?_, fun x _ ↦ ?_⟩
  · obtain ⟨β, hβ⟩ := mem_iUnion.1 hx
    exact (hN β).mem_box _ hβ
  · have hx' := map_mem_closure (t := G.total) hcont hx fun _ h ↦ h
    rw [ParamFamily.total, closure_iUnion_of_finite] at hx'
    obtain ⟨β, hβ⟩ := mem_iUnion.1 hx'
    exact mem_iUnion.2 ⟨β, (hN β).isClosed _ hβ hxB⟩
  · have h := paramTangent_paramIncl hzero (x.1, (ExtSimplex.chart l).symm x.2)
    exact h

/-- Over a parameter and a time where a deformation has not changed the tuple, its parts have the
points of the parts of the tuple. -/
theorem mem_smoothedPart_iff_of_fixed {G : ParamFamily n d m k (ExtSimplex l)}
    (hN : ∀ β, IsParamFamilyIn n N G.grid (G.part β))
    {Z : Set (((Fin N → ℝ) × (Fin d → ℝ)) × ((Fin l → ℝ) × I))}
    {U : Fin m → Set (((Fin N → ℝ) × (Fin d → ℝ)) × (Fin l → ℝ))}
    (hUd : Pairwise (Function.onFun Disjoint U))
    (hGU : ∀ β, ∀ x : ((Fin N → ℝ) × (Fin d → ℝ)) × (Fin l → ℝ),
      paramIncl N (x.1, (ExtSimplex.chart l).symm x.2) ∈ G.part β → x ∈ U β)
    {s : ExtSimplex l} {t : I}
    (hfix : ∀ e', (e', (ExtSimplex.chart l s, t)) ∈ Z ↔
      paramIncl N (e', (ExtSimplex.chart l).symm (ExtSimplex.chart l s)) ∈ G.total)
    (β : Fin m) (e : Canon.Bordism.Ambient d) :
    (e, (s, t)) ∈ smoothedPart N Z (U β) ↔ (e, s) ∈ G.part β := by
  have he : (∀ j, N ≤ j → e.1 j = 0) →
      paramIncl N (projLinear d N e, (ExtSimplex.chart l).symm (ExtSimplex.chart l s)) = (e, s) :=
    fun h0 ↦ by
      rw [Homeomorph.symm_apply_apply]
      exact paramIncl_projLinear (p := (e, s)) h0
  constructor
  · rintro ⟨h0, hz, hU'⟩
    obtain ⟨γ, hγ⟩ := mem_iUnion.1 ((hfix _).1 hz)
    rcases eq_or_ne γ β with rfl | hne
    · exact he h0 ▸ hγ
    · exact absurd hU' (disjoint_left.1 (hUd hne) (hGU γ _ hγ))
  · intro hes
    have h0 := (hN β).eq_zero _ hes
    rw [← he h0] at hes
    exact ⟨h0, (hfix _).2 (mem_iUnion.2 ⟨β, hes⟩), hGU β (projLinear d N e, _) hes⟩

/-- A projection onto a space is the identity on it, also after including into the ambient
space. -/
theorem eqOn_inclLinear_proj {P : (Fin N → ℝ) × (Fin d → ℝ) →L[ℝ] (Fin N → ℝ) × (Fin d → ℝ)}
    (hP : IsIdempotentElem P) {V : Submodule ℝ ((Fin N → ℝ) × (Fin d → ℝ))}
    (hV : LinearMap.range P.toLinearMap = V) :
    EqOn ((inclLinear d N).comp (P.comp (projLinear d N))) id
      (V.map (inclLinear d N).toLinearMap : Set (Canon.Bordism.Ambient d)) := by
  rintro _ ⟨x, hx, rfl⟩
  rw [← hV] at hx
  obtain ⟨u, rfl⟩ := hx
  show inclLinear d N (P (projLinear d N (inclLinear d N (P u)))) = inclLinear d N (P u)
  rw [projLinear_inclLinear]
  exact congrArg _ (DFunLike.congr_fun hP.eq u)

/-- A roomy tuple with smooth intervals, smooth on some faces, deforms to a smooth roomy tuple
with a continuous map to the tuple and continuous linear isomorphisms from the tangent spaces
there, both the identity at the start and over the hyperplanes of the faces. -/
theorem exists_tupleTransport (G : ParamFamily n d m k (ExtSimplex l))
    (F : Finset (Fin (l + 1))) (hr : IsRoomyFamily G.member)
    (hF : IsSmoothOnFaces n F G.member)
    (hG : ∀ i j, ExtSimplex.IsSmooth (G.grid.lo i j) ∧ ExtSimplex.IsSmooth (G.grid.hi i j)) :
    ∃ (W : ParamFamily n d m k (ExtSimplex l × I)) (ρ : C(W.total, G.total))
      (L : W.total → Canon.Bordism.Ambient d →L[ℝ] Canon.Bordism.Ambient d),
      Continuous (fun q : W.total × Canon.Bordism.Ambient d ↦ L q.1 q.2) ∧
      (∀ p : W.total, InjOn (L p) (paramTangent G.total (ρ p).1) ∧
        (paramTangent G.total (ρ p).1).map (L p).toLinearMap = paramTangent W.total p.1) ∧
      (∃ p : StablePBordTuple n d m k l, p.toFamily.member = fun s ↦ W.member (s, 1)) ∧
      IsRoomyFamily (fun s ↦ W.member (s, 1)) ∧
      ∀ (s : ExtSimplex l) (t : I), (t = 0 ∨ ∃ j ∈ F, s.1 j = 0) →
        W.member (s, t) = G.member s ∧ ∀ p : W.total, p.1.2 = (s, t) →
          (ρ p).1 = (p.1.1, s) ∧ EqOn (L p) id (paramTangent G.total (ρ p).1) := by
  classical
  obtain ⟨N₀, hN₀⟩ := G.exists_forall_isParamFamilyIn
  obtain ⟨r, hsm⟩ := exists_isSmoothFamilyOn_faces hF
  set N := max N₀ r
  have hN : ∀ β, IsParamFamilyIn n N G.grid (G.part β) := fun β ↦
    (hN₀ β).mono (le_max_left _ _)
  let E := (Fin N → ℝ) × (Fin d → ℝ)
  let ch := ExtSimplex.chart l
  -- the tuple in coordinates
  let toP : E × (Fin l → ℝ) → Canon.Bordism.Ambient d × ExtSimplex l :=
    fun x ↦ paramIncl N (x.1, ch.symm x.2)
  have htoP : Continuous toP := (continuous_paramIncl N).comp
    (continuous_fst.prodMk (ch.symm.continuous.comp continuous_snd))
  have htoP_of : ∀ {e : Canon.Bordism.Ambient d} {s : ExtSimplex l}, (∀ j, N ≤ j → e.1 j = 0) →
      toP (projLinear d N e, ch s) = (e, s) := fun {e s} he ↦ by
    show paramIncl N (projLinear d N e, ch.symm (ch s)) = _
    rw [Homeomorph.symm_apply_apply]
    exact paramIncl_projLinear (p := (e, s)) he
  let S : Set (E × (Fin l → ℝ)) := toP ⁻¹' G.total
  let B : Set (E × (Fin l → ℝ)) := {x | (x.1.2, ch.symm x.2) ∈ G.grid.box}
  have hB : IsOpen B := isOpen_setOfPred_mem_box G.grid
  obtain ⟨hS, hSB, hcl, htanS⟩ := chartTotal_facts hN
  -- separated neighbourhoods of the parts
  obtain ⟨U, hU, hSU, hUd⟩ := exists_disjoint_open_nhds (fun β ↦ toP ⁻¹' G.part β)
    fun β γ hne ↦ disjoint_left.2 fun x hx hx' ↦ disjoint_left.1 (G.disjoint hne)
      ((hN β).isClosed _ (map_mem_closure htoP hx fun _ h ↦ h) ((hN γ).mem_box _ hx')) hx'
  -- a bound on the heights and margins over the intervals
  obtain ⟨C, hC⟩ := exists_forall_height_le G hN
  obtain ⟨δ, hδ⟩ := exists_continuous_forall_mem_convex_of_local_const
    (t := fun v : Fin l → ℝ ↦ {δ : ℝ | 0 < δ ∧ (G.member (ch.symm v)).Cuts δ})
    (fun v ↦ OrdConnected.convex ⟨fun a ha b hb c hc ↦ ⟨ha.1.trans_le hc.1, hb.2.mono hc.2⟩⟩)
    fun v ↦ (hr.2 (ch.symm v)).imp fun c hc ↦
      (ch.symm.continuous.continuousAt.eventually hc.2).mono fun y hy ↦ ⟨hc.1, hy⟩
  -- a retraction onto the tuple, and the open condition
  obtain ⟨V, r, T₀, hT₀, hrc, hrS, hrid, hST₀, hT₀inj⟩ :=
    exists_isOpen_injOn_tangent hS hB hSB hcl
  let lo : ∀ i, Fin (k i + 1) → C(Fin l → ℝ, ℝ) := fun i j ↦
    (G.grid.lo i j).comp ⟨ch.symm, ch.symm.continuous⟩ - δ
  let hi : ∀ i, Fin (k i + 1) → C(Fin l → ℝ, ℝ) := fun i j ↦
    (G.grid.hi i j).comp ⟨ch.symm, ch.symm.continuous⟩ + δ
  let T : Set ((E × (Fin l → ℝ)) × (E →L[ℝ] E)) :=
    {z | z.1 ∈ ⋃ β, U β} ∩ {z | ‖z.1.1.1‖ < C + 1} ∩
      {z | ∀ i j, z.1.1.2 i ∈ Icc (lo i j z.1.2) (hi i j z.1.2) →
        Function.Surjective ((lastTimes N i).comp z.2)} ∩ T₀
  have hT : IsOpen T := (((isOpen_iUnion hU).preimage continuous_fst).inter
    (isOpen_lt (continuous_norm.comp (continuous_fst.comp
      (continuous_fst.comp continuous_fst))) continuous_const) |>.inter
    (isOpen_setOfPred_surjective_lastTimes lo hi)).inter hT₀
  have hST : ∀ x ∈ S, ∀ P : E →L[ℝ] E, IsIdempotentElem P → LinearMap.range P.toLinearMap =
      Submodule.span ℝ (tangentConeAt ℝ {e | (e, x.2) ∈ S} x.1) → (x, P) ∈ T := by
    intro x hx P hP hrange
    obtain ⟨β, hβ⟩ := mem_iUnion.1 (show toP x ∈ G.total from hx)
    refine ⟨⟨⟨mem_iUnion.2 ⟨β, hSU β hβ⟩,
      (hC (x.1, ch.symm x.2) hx).trans_lt (lt_add_one C)⟩, fun i j hb ↦
        surjectsOntoTimesFrom_map_range_iff.1 ?_⟩, hST₀ x hx P hP hrange⟩
    have hcut : SurjectsOntoTimesFrom (paramTangent (G.part β) (toP x)) i :=
      (hδ x.2).2 β (toP x).1 hβ i j hb
    rwa [← G.paramTangent_total hβ, htanS x hx, ← hrange] at hcut
  -- the deformation in coordinates
  obtain ⟨Z, P, hZ⟩ := exists_familySmoothing_faces (F := F) hS hB hSB hcl
    (fun j hj γ hγ hγj ↦ by
      convert hsm N (le_max_right _ _) j hj γ hγ hγj using 1
      ext x
      show paramIncl N (x.1, ch.symm (ch (γ x.2))) ∈ G.total ↔ paramIncl N (x.1, γ x.2) ∈ G.total
      rw [Homeomorph.symm_apply_apply]) hT hST
  -- back in the ambient space
  let co : Canon.Bordism.Ambient d × (ExtSimplex l × I) → E × ((Fin l → ℝ) × I) := chartCoord N
  have hco : Continuous co := continuous_chartCoord
  let π : E × ((Fin l → ℝ) × I) → E × (Fin l → ℝ) := fun z ↦ (z.1, z.2.1)
  have hπ : Continuous π := continuous_fst.prodMk continuous_snd.fst
  let part : Fin m → Set (Canon.Bordism.Ambient d × (ExtSimplex l × I)) := fun β ↦
    smoothedPart N Z (U β)
  have hUβ : ∀ z ∈ Z, ∃ β, π z ∈ U β := fun z hz ↦ mem_iUnion.1 (hZ.mem z hz).2.1.1.1
  have hfam : ∀ β, IsParamFamilyIn n N (G.grid.pull ⟨Prod.fst, continuous_fst⟩) (part β) :=
    isParamFamilyIn_smoothedPart hZ rfl hU hUd hUβ (C := C + 1)
      (fun z hz ↦ (hZ.mem z hz).2.1.1.2.le) fun z hz i j hb ↦ (hZ.mem z hz).2.1.2 i j
        ⟨(sub_le_self _ (hδ z.2.1).1.le).trans hb.1,
          hb.2.trans (le_add_of_nonneg_right (hδ z.2.1).1.le)⟩
  let W : ParamFamily n d m k (ExtSimplex l × I) :=
    ⟨G.grid.pull ⟨Prod.fst, continuous_fst⟩, part, fun β ↦ ⟨N, hfam β⟩, fun β γ hne ↦
      disjoint_left.2 fun p hp hp' ↦ disjoint_left.1 (hUd hne) hp.2.2 hp'.2.2⟩
  -- the map back and the maps of tangent spaces
  have hmem : MapsTo co W.total Z := fun p hp ↦ by
    obtain ⟨β, hβ⟩ := mem_iUnion.1 hp
    exact hβ.2.1
  have hV' : ∀ p : W.total, π (co p.1) ∈ V := fun p ↦ (hT₀inj _ (hZ.mem _ (hmem p.2)).2.2).1
  let back : E × (Fin l → ℝ) → E × (Fin l → ℝ) := fun x ↦ (r x, x.2)
  let ρ : C(W.total, G.total) :=
    ⟨fun p ↦ ⟨toP (back (π (co p.1))), hrS _ (hV' p)⟩,
      (htoP.comp ((hrc.comp_continuous ((hπ.comp hco).comp continuous_subtype_val) hV').prodMk
        (continuous_snd.comp ((hπ.comp hco).comp continuous_subtype_val)))).subtype_mk _⟩
  let L : W.total → Canon.Bordism.Ambient d →L[ℝ] Canon.Bordism.Ambient d := fun p ↦
    (inclLinear d N).comp ((P (co p.1)).comp (projLinear d N))
  have hρtan : ∀ p : W.total, paramTangent G.total (ρ p).1 = (Submodule.span ℝ
      (tangentConeAt ℝ {e | (e, (π (co p.1)).2) ∈ S} (r (π (co p.1))))).map
        (inclLinear d N).toLinearMap := fun p ↦
    htanS (back (π (co p.1))) (hrS _ (hV' p))
  have hco_eq : ∀ e s t, π (co (e, (s, t))) = (projLinear d N e, ch s) := fun _ _ _ ↦ rfl
  have hcuts : ∀ s t, (W.member (s, t)).Cuts (δ (ch s)) := by
    intro s t β e he i j hj
    have hb : e.2 i ∈ Icc (lo i j (ch s)) (hi i j (ch s)) := by
      show e.2 i ∈ Icc (G.grid.lo i j (ch.symm (ch s)) - δ (ch s))
        (G.grid.hi i j (ch.symm (ch s)) + δ (ch s))
      rw [Homeomorph.symm_apply_apply]
      exact hj
    show SurjectsOntoTimesFrom (paramTangent (part β) (e, (s, t))) i
    rw [paramTangent_smoothedPart hZ (hU β) he]
    exact surjectsOntoTimesFrom_map_range_iff.2 ((hZ.mem _ he.2.1).2.1.2 i j hb)
  refine ⟨W, ρ, L, ?_, fun p ↦ ?_, ?_, ⟨fun s i ↦ hr.1 s i, fun s₀ ↦ ⟨δ (ch s₀) / 2,
    half_pos (hδ _).1, ?_⟩⟩, fun s t hst ↦ ?_⟩
  · refine (inclLinear d N).continuous.comp (Continuous.clm_apply ?_
      ((projLinear d N).continuous.comp continuous_snd))
    exact hZ.continuousOn_proj.comp_continuous
      (hco.comp (continuous_subtype_val.comp continuous_fst)) fun q ↦ hmem q.1.2
  · obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
    rw [hρtan, W.paramTangent_total hβ, paramTangent_smoothedPart hZ (hU β) hβ]
    refine injOn_and_map_inclLinear (hT₀inj _ (hZ.mem _ (hmem p.2)).2.2).2 rfl ?_
    rw [hZ.range_eq _ (hmem p.2),
      hZ.isFibrewiseSubmanifold.finrank_span_tangentConeAt (hmem p.2)]
    exact hS.finrank_span_tangentConeAt (p := back (π (co p.1))) (hrS _ (hV' p))
  · -- smooth at the end
    obtain ⟨p, hp⟩ : (W.pull (⟨fun s ↦ (s, 1), by fun_prop⟩ :
        C(ExtSimplex l, ExtSimplex l × I))).IsSmooth := by
      refine ParamFamily.isSmooth_of_isSmoothFamilyOn (N := N) _ (fun i j ↦ (hG i j).1)
        (fun i j ↦ (hG i j).2) (fun β p hp ↦ hp.1) ?_
      convert hZ.isSmoothFamilyOn_one using 1
      ext x
      simp only [mem_ofPred_eq, ParamFamily.total, mem_iUnion]
      show (∃ β, paramIncl N (x.1, (ch.symm x.2, (1 : I))) ∈ part β) ↔ _
      simp only [part, paramIncl_mem_smoothedPart_iff]
      refine ⟨fun ⟨β, h⟩ ↦ h.1, fun h ↦ ?_⟩
      obtain ⟨β, hβ⟩ := hUβ _ h
      exact ⟨β, h, hβ⟩
    exact ⟨p, funext fun s ↦ congrArg (fun G' ↦ ParamFamily.member G' s) hp⟩
  · have hev : ∀ᶠ s in 𝓝 s₀, δ (ch s₀) / 2 < δ (ch s) :=
      (δ.continuous.comp ch.continuous).continuousAt.eventually_const_lt (half_lt_self (hδ _).1)
    filter_upwards [hev] with s hs
    exact (hcuts s 1).mono hs.le
  · have hkey : ∀ e', ((e', (ch s, t)) ∈ Z ↔ (e', ch s) ∈ S) ∧
        ((e', ch s) ∈ S → P (e', (ch s, t)) = P (e', (ch s, 0))) := by
      intro e'
      rcases hst with rfl | ⟨j, hj, hjs⟩
      · exact ⟨hZ.mem_zero_iff _ _, fun _ ↦ rfl⟩
      · have hH : ch s ∈ faceUnion F := ⟨j, hj, by rw [Homeomorph.symm_apply_apply]; exact hjs⟩
        exact ⟨hZ.mem_iff_of_mem _ hH _ _, hZ.proj_eq_of_mem _ hH _ _⟩
    refine ⟨?_, ?_⟩
    · exact FamilyMember.ext rfl rfl (funext fun β ↦ Set.ext fun e ↦
        mem_smoothedPart_iff_of_fixed hN hUd (fun γ x hx ↦ hSU γ hx) (fun e' ↦ (hkey e').1) β e)
    · rintro ⟨⟨e, q⟩, hp⟩ rfl
      obtain ⟨β, hβ⟩ := mem_iUnion.1 hp
      have h0 : ∀ j, N ≤ j → e.1 j = 0 := hβ.1
      have hS' : (projLinear d N e, ch s) ∈ S := (hkey _).1.1 hβ.2.1
      have hr0 : r (projLinear d N e, ch s) = projLinear d N e := hrid _ hS'
      have hz0 : (projLinear d N e, (ch s, (0 : I))) ∈ Z := (hZ.mem_zero_iff _ _).2 hS'
      have hρe : (ρ ⟨(e, (s, t)), hp⟩).1 = (e, s) := by
        show toP (r (π (co (e, (s, t)))), ch s) = _
        rw [hco_eq, hr0, htoP_of h0]
      refine ⟨hρe, ?_⟩
      rw [hρtan, show (π (co (e, (s, t)))).2 = ch s from rfl,
        show r (π (co (e, (s, t)))) = projLinear d N e from hr0]
      have hL : L ⟨(e, (s, t)), hp⟩ = (inclLinear d N).comp
          ((P (projLinear d N e, (ch s, (0 : I)))).comp (projLinear d N)) := by
        show (inclLinear d N).comp ((P (co (e, (s, t)))).comp (projLinear d N)) = _
        rw [show P (co (e, (s, t))) = _ from (hkey _).2 hS']
      rw [hL]
      refine eqOn_inclLinear_proj (hZ.isIdempotentElem _ hz0) ?_
      rw [hZ.range_eq _ hz0]
      simp only [hZ.mem_zero_iff]
      rfl

end CobordismLow
