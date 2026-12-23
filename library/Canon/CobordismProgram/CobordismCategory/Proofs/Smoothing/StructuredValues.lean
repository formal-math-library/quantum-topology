import Canon.CobordismProgram.CobordismCategory.Proofs.Emptying.TangentProjection
import Canon.CobordismProgram.CobordismCategory.Proofs.Smoothing.LongSmoothing
import Canon.CobordismProgram.CobordismCategory.Proofs.Smoothing.SubmersionEquations
import Canon.CobordismProgram.StructuredFamily
import Canon.CobordismProgram.TangentialStructure
import Canon.CobordismProgram.Theta.Proofs.ValuePlanes

/-!
# Smooth structured families as members with values

A structured long family in `ℝ^r × ℝ` is the graph of a bundle map `f` to `θ^*γ_d`.  At a point it
gives the value `(x, b)` of a `θ`-structure: `x` is the point under `f` and the columns `b` are
the vectors which `f` carries to the projections of the unit vectors of `ℝ^∞` onto `θ x`.  So the
smooth families of long manifolds with values are the structured long families, and their graphs
recover them.

## Main definitions

* `CobordismProgram.Smoothing.valueGraph`: the graph of the bundle map of a family of members.

## Main results

* `CobordismProgram.Smoothing.exists_bundleMap_valueGraph`
* `CobordismProgram.Smoothing.exists_valueGraph_eq`
* `CobordismProgram.Smoothing.valueGraph_inj`
* `CobordismProgram.Smoothing.valueGraph_comp`
-/

open Set Filter Bundle Canon.Bordism HigherBord CobordismProgram.Submanifolds
open scoped ContDiff Topology

noncomputable section

namespace CobordismProgram.Smoothing

open TangentialFibre Theta

variable {r d l : ℕ} {X : Type} [TopologicalSpace X] {θ : C(X, TopCat.infiniteGrassmannian d)}

/-- The bundle map of a family of members with values, as a graph in `ℝ^∞`: over a point with
value `(x, b)` the image of `w ∈ θ x` under the columns `b` goes to `w`. -/
def valueGraph (v : ExtSimplex l → Member (thetaKind θ (EuclideanSpace ℝ (Fin (r + 1))))) :
    Set (GraphInf (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) 1 l) :=
  {z | ∃ (e : EuclideanSpace ℝ (Fin (r + 1))) (s : ExtSimplex l)
      (y : X × (ℕ → EuclideanSpace ℝ (Fin (r + 1)))) (w : TangentialFibre θ y.1),
    v s e = some y ∧
      z = ((Total.toInf ((splitCoords r e).1, (splitCoords r e).2, s),
        (extendZero r (splitCoords r (columnsMap y.2 (vec w))).1,
          (splitCoords r (columnsMap y.2 (vec w))).2)), ⟨y.1, w⟩)}

/-- Restriction along an affine map of extended simplices is pullback of the graph. -/
theorem valueGraph_comp {m : ℕ}
    (v : ExtSimplex l → Member (thetaKind θ (EuclideanSpace ℝ (Fin (r + 1)))))
    (f : Fin (m + 1) → Fin (l + 1)) :
    valueGraph (v ∘ ExtSimplex.map f) = GraphInf.map f ⁻¹' valueGraph v := by
  ext z
  constructor
  · rintro ⟨e, s, y, w, hy, rfl⟩
    exact ⟨e, ExtSimplex.map f s, y, w, hy, rfl⟩
  · rintro ⟨e, s, y, w, hy, hz⟩
    have hs : ExtSimplex.map f z.1.1.2.2 = s := congrArg (fun q ↦ q.1.1.2.2) hz
    refine ⟨e, z.1.1.2.2, y, w, (congrArg (fun t ↦ v t e) hs).trans hy, ?_⟩
    exact Prod.ext (Prod.ext (Prod.ext (congrArg (fun q ↦ q.1.1.1) hz)
      (Prod.ext (congrArg (fun q ↦ q.1.1.2.1) hz) rfl))
      (congrArg (fun q ↦ q.1.2) hz :)) (congrArg Prod.snd hz :)

/-- The points of a family of members in `ℝ^r × ℝ × |Δ^l|_e`. -/
def pointSet {D : FieldKind (EuclideanSpace ℝ (Fin (r + 1)))} (v : ExtSimplex l → Member D) :
    Set (Total r 1 l) :=
  {x | ((splitCoords r).symm (x.1, x.2.1), x.2.2) ∈ familyGraph v}

/-- The vertical tangent space of the points of a family at a point is the tangent space of the
member. -/
theorem map_verticalSpace_pointSet {D : FieldKind (EuclideanSpace ℝ (Fin (r + 1)))}
    {v : ExtSimplex l → Member D} {n : ℕ}
    (hv : IsSmoothFamilyOn n (coordGraph v) univ) {x : Total r 1 l} (hx : x ∈ pointSet v) :
    (verticalSpace (pointSet v) x).map (splitCoords r).symm.toLinearMap =
      tangentSpan (carrier (v x.2.2)) ((splitCoords r).symm (x.1, x.2.1)) := by
  rw [← span_tangentConeAt_eq_verticalSpace hx (isSubmersiveOnAt_of_isSmoothFamilyOn hv hx),
    ← tangentSpan, show (x.1, x.2.1) = splitCoords r ((splitCoords r).symm (x.1, x.2.1)) from
      ((splitCoords r).apply_symm_apply _).symm, ← tangentSpan_preimage_splitCoords,
    ContinuousLinearEquiv.symm_apply_apply]
  congr 1
  ext e
  show ((splitCoords r).symm (splitCoords r e), x.2.2) ∈ familyGraph v ↔ _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  rfl

/-- The orthogonal projection onto the tangent space of a fibrewise submanifold, as a plane. -/
def tangentPlane {E P : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace P] {S : Set (E × P)}
    (hS : IsFibrewiseSubmanifold d S) (p : S) : RealGrassmannian d E :=
  ⟨(tangentSpan {e | (e, p.1.2) ∈ S} p.1.1).starProjection, isStarProjection_starProjection, by
    rw [Submodule.range_starProjection]
    exact hS.finrank_span_tangentConeAt p.2⟩

/-- The plane is the tangent space. -/
theorem toSubmodule_tangentPlane {E P : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace P] {S : Set (E × P)}
    (hS : IsFibrewiseSubmanifold d S) (p : S) :
    (tangentPlane hS p).toSubmodule = tangentSpan {e | (e, p.1.2) ∈ S} p.1.1 :=
  Submodule.range_starProjection _

/-- The plane varies continuously. -/
theorem continuous_tangentPlane {E P : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace P] {S : Set (E × P)}
    (hS : IsFibrewiseSubmanifold d S) : Continuous (tangentPlane hS) :=
  (Emptying.continuous_tangentProjection hS).subtype_mk _

/-- Vectors of a fibre of `θ^*γ_d` with the same coordinates are equal. -/
theorem vec_inj {x : X} {w w' : TangentialFibre θ x} (h : (⇑(vec w) : ℕ → ℝ) = ⇑(vec w')) :
    w = w' :=
  vec_injective (DFunLike.coe_injective h)

/-- A smooth family of long manifolds with values is a structured long family in `ℝ^r × ℝ`. -/
theorem exists_bundleMap_valueGraph {B : Set ℝ}
    {v : ExtSimplex l → Member (thetaKind θ (EuclideanSpace ℝ (Fin (r + 1))))}
    (hv : IsSmoothLongFamily (thetaKind θ _) d B v) :
    ∃ f : verticalBundle (pointSet v) → TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ),
      CobordismProgram.IsFamily d univ (pointSet v) ∧
        IsBundleMap (EuclideanSpace ℝ (Fin d)) (pointSet v) f ∧ bundleGraph f = valueGraph v := by
  obtain ⟨⟨⟨hv, hvc⟩, -⟩, hsm⟩ := hv
  set sp := splitCoords r
  have hM : CobordismProgram.IsFamily d univ (pointSet v) := by
    refine ⟨fun _ _ ↦ trivial, fun K _ hK ↦ ?_, fun x hx ↦
      isSubmersiveOnAt_of_isSmoothFamilyOn hsm hx⟩
    have hK₂ : IsCompact (Prod.snd '' K) := hK.image continuous_snd
    obtain ⟨R, hR⟩ := (hK.image (f := fun q : (Fin 1 → ℝ) × ExtSimplex l ↦ ‖q.1‖)
      continuous_fst.norm).bddAbove
    let toT : EuclideanSpace ℝ (Fin (r + 1)) × ExtSimplex l → Total r 1 l :=
      fun p ↦ ((sp p.1).1, (sp p.1).2, p.2)
    have hto : Continuous toT := (continuous_fst.comp (sp.continuous.comp continuous_fst)).prodMk
      (((continuous_snd.comp (sp.continuous.comp continuous_fst))).prodMk continuous_snd)
    refine ((hvc.isCompact_inter hv hK₂ hK₂.isClosed R).image hto).of_isClosed_subset
      (IsClosed.inter ?_ (hK.isClosed.preimage continuous_snd)) ?_
    · have hcl : IsClosed (familyGraph v) :=
        isClosed_of_closure_subset fun p hp ↦ hv.isClosed p hp trivial
      exact hcl.preimage ((sp.symm.continuous.comp (continuous_fst.prodMk
        (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd))
    · rintro x ⟨hx, hxK⟩
      refine ⟨(sp.symm (x.1, x.2.1), x.2.2), ⟨hx, ⟨x.2, hxK, rfl⟩, fun i hi ↦ ?_⟩, ?_⟩
      · rw [Fin.ext (Nat.lt_one_iff.1 hi) (b := (0 : Fin (r + 1))),
          show sp.symm (x.1, x.2.1) 0 = x.2.1 0 from rfl, ← Real.norm_eq_abs]
        exact (norm_le_pi_norm x.2.1 0).trans (hR ⟨_, hxK, rfl⟩)
      · simp only [toT]
        rw [sp.apply_symm_apply]
  -- the value, the plane and the inverse of the value at a point
  let pt : verticalBundle (pointSet v) → familyGraph v := fun q ↦
    ⟨(sp.symm (q.1.1.1, q.1.1.2.1), q.1.1.2.2), q.2.1⟩
  have hpt : Continuous pt := by
    have h : Continuous fun q : verticalBundle (pointSet v) ↦ q.1.1 :=
      continuous_fst.comp continuous_subtype_val
    exact ((sp.symm.continuous.comp (h.fst.prodMk h.snd.fst)).prodMk h.snd.snd).subtype_mk _
  let P : familyGraph v → ValuePlane θ (r + 1) := fun p ↦
    ⟨(tangentPlane hv.isSubmanifold p, fieldValue v p), by
      rw [toSubmodule_tangentPlane]
      exact hv.isAdmissible p⟩
  have hP : Continuous P :=
    ((continuous_tangentPlane hv.isSubmanifold).prodMk hv.continuous_value).subtype_mk _
  choose W hW hWu hWcol using fun (q : verticalBundle (pointSet v)) ↦
    combine_structureColumn (P (pt q)) (sp.symm q.1.2)
  let f : verticalBundle (pointSet v) →
      TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) :=
    fun q ↦ ⟨(fieldValue v (pt q)).1, (⟨W q, hW q⟩ : ↥(θ (fieldValue v (pt q)).1).1)⟩
  have hfix : ∀ q, columnsMap (fieldValue v (pt q)).2 (W q) = sp.symm q.1.2 := fun q ↦ by
    refine (hWcol q).trans (Submodule.starProjection_eq_self_iff.2 ?_)
    exact (map_verticalSpace_pointSet hsm q.2.1).le (Submodule.mem_map_of_mem q.2.2)
  have hfc : Continuous f := by
    refine continuous_induced_rng.2 ?_
    have hx : Continuous fun q ↦ (fieldValue v (pt q)).1 :=
      continuous_fst.comp (hv.continuous_value.comp hpt)
    refine hx.prodMk (continuous_pi fun n ↦ ?_)
    show Continuous fun q ↦ W q n
    rw [show (fun q ↦ W q n) = fun q ↦ ∑ i, sp.symm q.1.2 i *
        (structureColumn (P (pt q)) i : ℕ → ℝ) n from
      funext fun q ↦ (congrFun (hWu q) n).trans (combine_apply _ _ _)]
    exact continuous_finsetSum _ fun i _ ↦
      ((PiLp.continuous_apply 2 _ i).comp (sp.symm.continuous.comp
        (continuous_snd.comp continuous_subtype_val))).mul
      ((continuous_apply n).comp ((continuous_structureColumn i).comp (hP.comp hpt)))
  have hfeq : ∀ q y, fieldValue v (pt q) = y → ∀ w : TangentialFibre θ y.1,
      sp.symm q.1.2 = columnsMap y.2 (vec w) → f q = ⟨y.1, w⟩ := by
    rintro q y rfl w hw
    refine congrArg (TotalSpace.mk' (EuclideanSpace ℝ (Fin d)) _) (vec_injective ?_)
    exact sub_eq_zero.1 ((hv.isAdmissible (pt q)).2.2 _ (Submodule.sub_mem _ (hW q) (vec_mem w))
      (by rw [map_sub, sub_eq_zero]; exact (hfix q).trans hw))
  refine ⟨f, hM, ⟨hfc, fun x ↦ ?_⟩, ?_⟩
  · -- at each point the inverse of the columns
    let q₀ : verticalBundle (pointSet v) := ⟨(x.1, 0), x.2, Submodule.zero_mem _⟩
    let y := fieldValue v (pt q₀)
    have hval : IsThetaValue θ
        ((verticalSpace (pointSet v) x.1).map sp.symm.toLinearMap) y := by
      rw [map_verticalSpace_pointSet hsm x.2]
      exact hv.isAdmissible (pt q₀)
    let T : TangentialFibre θ y.1 →ₗ[ℝ] verticalSpace (pointSet v) x.1 :=
      { toFun := fun w ↦ ⟨sp (columnsMap y.2 (vec w)), by
          have h : columnsMap y.2 (vec w) ∈
              (verticalSpace (pointSet v) x.1).map sp.symm.toLinearMap := by
            rw [← hval.2.1]
            exact Submodule.mem_map_of_mem (vec_mem w)
          obtain ⟨u, hu, hu'⟩ := h
          rw [← hu']
          show sp (sp.symm u) ∈ _
          rwa [sp.apply_symm_apply]⟩
        map_add' := fun w w' ↦ Subtype.ext (by
          show sp (columnsMap y.2 (vec (w + w'))) = _
          rw [vec_add, map_add, map_add]
          rfl)
        map_smul' := fun c w ↦ Subtype.ext (by
          show sp (columnsMap y.2 (vec (c • w))) = _
          rw [vec_smul, map_smul, map_smul]
          rfl) }
    have hinj : Function.Injective T := (injective_iff_map_eq_zero T).2 fun w hw ↦
      vec_injective (hval.2.2 _ (vec_mem w)
        (sp.injective ((congrArg Subtype.val hw :).trans (map_zero sp).symm)))
    have hsurj : Function.Surjective T := fun u ↦ by
      have h : sp.symm u.1 ∈ (θ y.1).1.map (columnsMap y.2) := by
        rw [hval.2.1]
        exact Submodule.mem_map_of_mem u.2
      obtain ⟨w, hw, hwu⟩ := h
      refine ⟨(⟨w, hw⟩ : ↥(θ y.1).1), Subtype.ext ?_⟩
      show sp (columnsMap y.2 w) = u.1
      rw [hwu, sp.apply_symm_apply]
    refine ⟨y.1, (LinearEquiv.ofBijective T ⟨hinj, hsurj⟩).symm, fun u ↦ ?_⟩
    refine congrArg (TotalSpace.mk' (EuclideanSpace ℝ (Fin d)) y.1) (hinj ?_)
    refine (Subtype.ext ?_).trans
      ((LinearEquiv.ofBijective T ⟨hinj, hsurj⟩).apply_symm_apply u).symm
    show sp (columnsMap y.2 (W ⟨(x.1, u.1), x.2, u.2⟩)) = u.1
    rw [show columnsMap y.2 (W ⟨(x.1, u.1), x.2, u.2⟩) = sp.symm u.1 from
      hfix ⟨(x.1, u.1), x.2, u.2⟩, sp.apply_symm_apply]
  · ext z
    constructor
    · rintro ⟨q, rfl⟩
      refine ⟨(pt q).1.1, (pt q).1.2, fieldValue v (pt q),
        (⟨W q, hW q⟩ : ↥(θ (fieldValue v (pt q)).1).1), (some_fieldValue v (pt q)).symm, ?_⟩
      show _ = ((Total.toInf ((sp (sp.symm (q.1.1.1, q.1.1.2.1))).1,
        (sp (sp.symm (q.1.1.1, q.1.1.2.1))).2, q.1.1.2.2), (extendZero r
          (sp (columnsMap (fieldValue v (pt q)).2 (W q))).1,
          (sp (columnsMap (fieldValue v (pt q)).2 (W q))).2)), f q)
      rw [hfix q, sp.apply_symm_apply, sp.apply_symm_apply]
    · rintro ⟨e, s, y, w, hy, rfl⟩
      have hmem : (e, s) ∈ familyGraph v := by
        show (v s e).isSome = true
        rw [hy]
        rfl
      have hx : (((sp e).1, (sp e).2, s) : Total r 1 l) ∈ pointSet v := by
        show (sp.symm (sp e), s) ∈ familyGraph v
        rwa [sp.symm_apply_apply]
      obtain rfl : fieldValue v ⟨(e, s), hmem⟩ = y :=
        Option.some_injective _ ((some_fieldValue v _).trans hy)
      have hu : sp (columnsMap (fieldValue v ⟨(e, s), hmem⟩).2 (vec w)) ∈
          verticalSpace (pointSet v) ((sp e).1, (sp e).2, s) := by
        have h : columnsMap (fieldValue v ⟨(e, s), hmem⟩).2 (vec w) ∈
            tangentSpan (carrier (v s)) (sp.symm ((sp e).1, (sp e).2)) := by
          rw [show ((sp e).1, (sp e).2) = sp e from rfl, sp.symm_apply_apply,
            ← (hv.isAdmissible ⟨(e, s), hmem⟩).2.1]
          exact Submodule.mem_map_of_mem (vec_mem w)
        rw [← map_verticalSpace_pointSet hsm hx] at h
        obtain ⟨u, hu, hu'⟩ := h
        rw [← hu']
        show sp (sp.symm u) ∈ _
        rwa [sp.apply_symm_apply]
      let q : verticalBundle (pointSet v) :=
        ⟨(((sp e).1, (sp e).2, s), sp (columnsMap (fieldValue v ⟨(e, s), hmem⟩).2 (vec w))),
          hx, hu⟩
      refine ⟨q, Prod.ext rfl ?_⟩
      have hq : pt q = ⟨(e, s), hmem⟩ := Subtype.ext (Prod.ext (sp.symm_apply_apply e) rfl)
      exact hfeq q _ (congrArg (fieldValue v) hq) w (sp.symm_apply_apply _)

/-- Every structured long family in `ℝ^r × ℝ` comes from a smooth family of members with
values. -/
theorem exists_valueGraph_eq {M : Set (Total r 1 l)}
    {f : verticalBundle M → TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ)}
    (hM : CobordismProgram.IsFamily d univ M)
    (hf : IsBundleMap (EuclideanSpace ℝ (Fin d)) M f) :
    ∃ v : ExtSimplex l → Member (thetaKind θ (EuclideanSpace ℝ (Fin (r + 1)))),
      IsSmoothLongFamily (thetaKind θ _) d ∅ v ∧ valueGraph v = bundleGraph f := by
  classical
  set sp := splitCoords r
  let S : Set (EuclideanSpace ℝ (Fin (r + 1)) × ExtSimplex l) := Prod.map sp id ⁻¹' bundleSet M
  have hS : IsFibrewiseSubmanifold d S :=
    (isFibrewiseSubmanifold_of_submersion hM.submersion).preimage_continuousLinearEquiv sp
  have hvert : ∀ p : S, verticalSpace M ((sp p.1.1).1, (sp p.1.1).2, p.1.2) =
      (tangentSpan {e | (e, p.1.2) ∈ S} p.1.1).comap sp.symm.toLinearMap := fun p ↦ by
    have hx : (((sp p.1.1).1, (sp p.1.1).2, p.1.2) : Total r 1 l) ∈ M := p.2
    rw [← span_tangentConeAt_eq_verticalSpace hx (hM.submersion _ hx),
      show {e | (e, p.1.2) ∈ S} = sp ⁻¹' {u | (u, p.1.2) ∈ bundleSet M} from rfl,
      tangentSpan_preimage_splitCoords,
      Submodule.comap_map_eq_of_injective sp.symm.injective]
  let T : S → RealGrassmannian d (EuclideanSpace ℝ (Fin (r + 1))) := tangentPlane hS
  let q : ∀ p : S, EuclideanSpace ℝ (Fin (r + 1)) → verticalBundle M := fun p u ↦
    ⟨(((sp p.1.1).1, (sp p.1.1).2, p.1.2), sp ((T p).1 u)), p.2, by
      simp only
      rw [hvert, Submodule.mem_comap]
      exact (congrArg (· ∈ tangentSpan {e | (e, p.1.2) ∈ S} p.1.1) (sp.symm_apply_apply _)).mpr
        (Submodule.starProjection_apply_mem _ u)⟩
  have hq : ∀ u, Continuous fun p ↦ q p u := fun u ↦ by
    have h₁ : Continuous fun p : S ↦ sp p.1.1 :=
      sp.continuous.comp (continuous_fst.comp continuous_subtype_val)
    exact ((h₁.fst.prodMk (h₁.snd.prodMk (continuous_snd.comp continuous_subtype_val))).prodMk
      (sp.continuous.comp ((continuous_subtype_val.comp (continuous_tangentPlane hS)).clm_apply
        continuous_const))).subtype_mk _
  choose b L hbL using fun p : S ↦
    hf.2 ⟨((sp p.1.1).1, (sp p.1.1).2, p.1.2), p.2⟩
  let g : ∀ p : S, EuclideanSpace ℝ (Fin (r + 1)) →ₗ[ℝ] TangentialFibre θ (b p) := fun p ↦
    { toFun := fun u ↦ L p ⟨(q p u).1.2, (q p u).2.2⟩
      map_add' := fun u u' ↦ by
        rw [← map_add]
        exact congrArg (L p) (Subtype.ext (by simp [q]))
      map_smul' := fun c u ↦ by
        rw [RingHom.id_apply, ← map_smul]
        exact congrArg (L p) (Subtype.ext (by simp [q])) }
  have hg : ∀ p u, f (q p u) = ⟨b p, g p u⟩ := fun p u ↦
    hbL p ⟨(q p u).1.2, (q p u).2.2⟩
  let A : S → Fin (r + 1) → ℕ → ℝ := fun p i ↦ ⇑(vec (g p (EuclideanSpace.single i 1)))
  have hA : ∀ p u, combine (A p) u = ⇑(vec (g p u)) := fun p u ↦ by
    funext n
    rw [combine_apply]
    conv_rhs => rw [← (EuclideanSpace.basisFun (Fin (r + 1)) ℝ).sum_repr u, map_sum]
    show _ = (coords (b p) (∑ i, _) : ℕ → ℝ) n
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, map_smul]
    simp [coords, A]
  have hstr : ∀ p, IsStructure θ (T p) (b p) (A p) := fun p ↦ by
    refine ⟨fun u ↦ ?_, fun u ↦ ⟨vec (g p u), vec_mem _, (hA p u).symm⟩, fun u hu ↦ ?_⟩
    · rw [hA, hA]
      refine congrArg (fun w ↦ ⇑(vec w)) (congrArg (L p) (Subtype.ext ?_))
      show sp ((T p).1 ((T p).1 u)) = sp ((T p).1 u)
      rw [projection_idem]
    · rw [hA] at hu
      have h0 : g p u = 0 := vec_inj (hu.trans Finsupp.coe_zero.symm)
      exact sp.injective ((congrArg Subtype.val ((L p).map_eq_zero_iff.1 h0)).trans
        (map_zero sp).symm)
  let Q : S → LinearPlane θ (r + 1) := fun p ↦ ⟨(T p, b p, A p), hstr p⟩
  have hQ : Continuous Q := by
    have hincl : ∀ u, Continuous fun p ↦ TangentialFibre.incl (f (q p u)) := fun u ↦
      continuous_induced_dom.comp (hf.1.comp (hq u))
    refine ((continuous_tangentPlane hS).prodMk (Continuous.prodMk ?_ ?_)).subtype_mk _
    · exact (continuous_fst.comp (hincl 0)).congr fun p ↦ by
        simp only [Function.comp_apply, hg]; rfl
    · exact continuous_pi fun i ↦ (continuous_snd.comp (hincl (EuclideanSpace.single i 1))).congr
        fun p ↦ by simp only [Function.comp_apply, hg]; rfl
  have hloc : LocallyCompactSpace (ExtSimplex l) :=
    (ExtSimplex.chart l).isClosedEmbedding.locallyCompactSpace
  let v : ExtSimplex l → Member (thetaKind θ (EuclideanSpace ℝ (Fin (r + 1)))) := fun s e ↦
    if h : (e, s) ∈ S then some (b ⟨(e, s), h⟩, valueColumns (Q ⟨(e, s), h⟩)) else none
  have hgraph : familyGraph v = S := by
    ext p
    show (v p.2 p.1).isSome = true ↔ _
    by_cases h : p ∈ S
    · exact iff_of_true (by rw [show v p.2 p.1 = _ from dif_pos h]; rfl) h
    · exact iff_of_false (by rw [show v p.2 p.1 = _ from dif_neg h]; simp) h
  have hmem : ∀ p : familyGraph v, p.1 ∈ S := fun p ↦ hgraph.le p.2
  have hvval : ∀ p : familyGraph v,
      fieldValue v p = (b ⟨p.1, hmem p⟩, valueColumns (Q ⟨p.1, hmem p⟩)) := fun p ↦
    Option.some_injective _ ((some_fieldValue v p).trans (dif_pos (hmem p)))
  have hvfam : Submanifolds.IsFamily (thetaKind θ _) d univ v :=
    { subset := fun _ ↦ subset_univ _
      isSubmanifold := hgraph ▸ hS
      isClosed := fun p hp _ ↦ by
        rw [hgraph] at hp ⊢
        have hMc : IsClosed S := by
          refine IsClosed.preimage (by fun_prop) ?_
          refine isClosed_of_closure_subset fun y hy ↦ ?_
          obtain ⟨K, hK, hKy⟩ := exists_compact_mem_nhds (y.1.2, y.2)
          let toT : ((Fin r → ℝ) × (Fin 1 → ℝ)) × ExtSimplex l → Total r 1 l :=
            fun z ↦ (z.1.1, z.1.2, z.2)
          have hto : Continuous toT := by fun_prop
          have hN : (fun z : ((Fin r → ℝ) × (Fin 1 → ℝ)) × ExtSimplex l ↦ (z.1.2, z.2)) ⁻¹' K
              ∈ 𝓝 y := ((continuous_snd.comp continuous_fst).prodMk
            continuous_snd).continuousAt.preimage_mem_nhds hKy
          have hy' : y ∈ closure (bundleSet M ∩ (fun z ↦ (z.1.2, z.2)) ⁻¹' K) :=
            (mem_closure_iff_nhds.2 fun U hU ↦ by
              obtain ⟨z, ⟨hzU, hzK⟩, hzM⟩ := mem_closure_iff_nhds.1 hy _ (inter_mem hU hN)
              exact ⟨z, hzU, hzM, hzK⟩)
          exact ((hM.isCompact_inter K (subset_univ _) hK).isClosed.preimage
              hto |>.closure_subset_iff.2
            (fun z hz ↦ ⟨hz.1, hz.2⟩) hy').1
        exact hMc.closure_subset hp
      continuous_value := by
        have hc : Continuous fun p : familyGraph v ↦ Q ⟨p.1, hmem p⟩ :=
          hQ.comp (continuous_subtype_val.subtype_mk _)
        exact ((continuous_fst.comp (continuous_snd.comp (continuous_subtype_val.comp hc))).prodMk
          (continuous_pi fun m ↦ (continuous_valueColumns m).comp hc)).congr
          fun p ↦ (hvval p).symm
      isAdmissible := fun p ↦ by
        rw [hvval]
        have h := isThetaValue_valueColumns (Q ⟨p.1, hmem p⟩)
        rw [show (Q ⟨p.1, hmem p⟩).1.1 = tangentPlane hS ⟨p.1, hmem p⟩ from rfl,
          toSubmodule_tangentPlane] at h
        rw [show tangentSpan (carrier (v p.1.2)) p.1.1 = tangentSpan {e | (e, p.1.2) ∈ S} p.1.1 from
          congrArg (tangentSpan · p.1.1) (Set.ext fun e ↦ Set.ext_iff.1 hgraph (e, p.1.2))]
        exact h }
  have hconf : IsConfined 1 v := by
    intro s₀ R
    obtain ⟨K, hK, hKs⟩ := exists_compact_mem_nhds s₀
    obtain ⟨C, hC⟩ := ((hM.isCompact_inter _ (subset_univ _)
      ((isCompact_closedBall (0 : Fin 1 → ℝ) |R|).prod hK)).image
        (f := fun x : Total r 1 l ↦ ‖x.1‖) continuous_fst.norm).bddAbove
    refine ⟨C, eventually_of_mem hKs fun s hs e he hR i hi ↦ ?_⟩
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 fun h : i = 0 ↦ by simp [h] at hi
    have h2 : ‖(sp e).2‖ ≤ |R| := (pi_norm_le_iff_of_nonneg (abs_nonneg R)).2
      fun _ ↦ (hR 0 (Nat.one_pos)).trans (le_abs_self R)
    exact ((Real.norm_eq_abs _).ge.trans (norm_le_pi_norm (sp e).1 i)).trans
      (hC ⟨((sp e).1, (sp e).2, s), ⟨(Set.ext_iff.1 hgraph (e, s)).1 he, by
        simpa using h2, hs⟩, rfl⟩)
  refine ⟨v, ⟨⟨⟨hvfam, hconf⟩, fun s ↦ isRegularAt_empty _⟩, ?_⟩, ?_⟩
  · convert isSmoothFamilyOn_of_submersion hM.submersion using 1
    ext x
    show (sp.symm x.1, (ExtSimplex.chart l).symm x.2) ∈ familyGraph v ↔ _
    rw [hgraph]
    show (sp (sp.symm x.1), (ExtSimplex.chart l).symm x.2) ∈ bundleSet M ↔ _
    rw [sp.apply_symm_apply]
    rfl
  -- the graph
  have hkey : ∀ (p : S) {w : TangentialFibre θ (b p)},
      (T p).1 (columnsMap (valueColumns (Q p)) (vec w)) =
          columnsMap (valueColumns (Q p)) (vec w) ∧
        g p (columnsMap (valueColumns (Q p)) (vec w)) = w := fun p w ↦
    ⟨(columnsMap_valueColumns (Q p) (vec_mem w)).1,
      vec_inj ((hA p _).symm.trans (columnsMap_valueColumns (Q p) (vec_mem w)).2)⟩
  ext z
  constructor
  · rintro ⟨e, s, y, w, hy, rfl⟩
    have he : (e, s) ∈ S := by
      rw [← hgraph]
      show (v s e).isSome = true
      rw [hy]
      rfl
    obtain rfl : (b ⟨(e, s), he⟩, valueColumns (Q ⟨(e, s), he⟩)) = y :=
      Option.some_injective _ ((dif_pos he).symm.trans hy)
    obtain ⟨h1, h2⟩ := hkey ⟨(e, s), he⟩ (w := w)
    refine ⟨q ⟨(e, s), he⟩ (columnsMap (valueColumns (Q ⟨(e, s), he⟩)) (vec w)), Prod.ext ?_
      ((hg _ _).trans (congrArg _ h2))⟩
    exact congrArg (fun u ↦ (Total.toInf ((sp e).1, (sp e).2, s),
      (extendZero r (sp u).1, (sp u).2))) h1
  · rintro ⟨⟨⟨x, u⟩, hxM, hu⟩, rfl⟩
    have hp : (sp.symm (x.1, x.2.1), x.2.2) ∈ S := by
      show (sp (sp.symm (x.1, x.2.1)), x.2.2) ∈ bundleSet M
      rw [sp.apply_symm_apply]
      exact hxM
    set p : S := ⟨(sp.symm (x.1, x.2.1), x.2.2), hp⟩
    have hxp : (((sp p.1.1).1, (sp p.1.1).2, p.1.2) : Total r 1 l) = x := by
      show ((sp (sp.symm (x.1, x.2.1))).1, (sp (sp.symm (x.1, x.2.1))).2, x.2.2) = x
      rw [sp.apply_symm_apply]
    have hTu : (T p).1 (sp.symm u) = sp.symm u := by
      refine Submodule.starProjection_eq_self_iff.2 ?_
      have h := hvert p
      rw [hxp] at h
      rw [h] at hu
      exact hu
    refine ⟨p.1.1, p.1.2, (b p, valueColumns (Q p)), g p (sp.symm u), dif_pos hp, ?_⟩
    have hcol : columnsMap (valueColumns (Q p)) (vec (g p (sp.symm u))) = sp.symm u :=
      structure_injective (hstr p) (hkey p).1 hTu
        ((hA p _).trans ((congrArg (fun w ↦ ⇑(vec w)) (hkey p).2).trans (hA p _).symm))
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · show x.toInf = Total.toInf _
      rw [hxp]
    · show _ = (extendZero r (sp (columnsMap (valueColumns (Q p)) (vec (g p (sp.symm u))))).1,
        (sp (columnsMap (valueColumns (Q p)) (vec (g p (sp.symm u))))).2)
      rw [hcol, sp.apply_symm_apply]
    · refine (congrArg f (Subtype.ext ?_)).trans (hg p (sp.symm u))
      simp only [q, hTu, hxp, sp.apply_symm_apply]

/-- The graph determines the members and their values. -/
theorem valueGraph_inj {v v' : ExtSimplex l → Member (thetaKind θ (EuclideanSpace ℝ (Fin (r + 1))))}
    (hv : Submanifolds.IsFamily (thetaKind θ _) d univ v)
    (hv' : Submanifolds.IsFamily (thetaKind θ _) d univ v') (h : valueGraph v = valueGraph v') :
    v = v' := by
  have key : ∀ {v v' : ExtSimplex l → Member (thetaKind θ (EuclideanSpace ℝ (Fin (r + 1))))},
      Submanifolds.IsFamily (thetaKind θ _) d univ v →
      Submanifolds.IsFamily (thetaKind θ _) d univ v' → valueGraph v ⊆ valueGraph v' →
      ∀ (s : ExtSimplex l) (e : EuclideanSpace ℝ (Fin (r + 1))) y,
        v s e = some y → v' s e = some y := by
    intro v v' hv hv' hsub s e y hy
    have hmem : (e, s) ∈ familyGraph v := by
      show (v s e).isSome = true
      rw [hy]
      rfl
    have hy' : fieldValue v ⟨(e, s), hmem⟩ = y :=
      Option.some_injective _ ((some_fieldValue v _).trans hy)
    have hadm : IsThetaValue θ (tangentSpan (carrier (v s)) e) y :=
      hy' ▸ hv.isAdmissible ⟨(e, s), hmem⟩
    have hat : ∀ w : TangentialFibre θ y.1, ∃ y', v' s e = some y' ∧ y'.1 = y.1 ∧
        columnsMap y'.2 (vec w) = columnsMap y.2 (vec w) := by
      intro w
      obtain ⟨e', s', y', w', hy'', hz⟩ := hsub ⟨e, s, y, w, hy, rfl⟩
      simp only [Prod.ext_iff, Total.toInf] at hz
      obtain ⟨⟨⟨h₁, h₂, h₃⟩, h₄, h₅⟩, h₆⟩ := hz
      obtain rfl : e = e' :=
        (splitCoords r).injective (Prod.ext (extendZero_injective r h₁) h₂)
      obtain rfl : s = s' := h₃
      refine ⟨y', hy'', (congrArg TotalSpace.proj h₆).symm, ?_⟩
      rw [show vec w = vec w' from congrArg (fun p ↦ vec p.snd) h₆]
      exact ((splitCoords r).injective (Prod.ext (extendZero_injective r h₄) h₅)).symm.trans
        (by rw [show vec w = vec w' from congrArg (fun p ↦ vec p.snd) h₆])
    obtain ⟨y', hy'', hbase, -⟩ := hat 0
    rw [hy'']
    have hmem' : (e, s) ∈ familyGraph v' := by
      show (v' s e).isSome = true
      rw [hy'']
      rfl
    have hadm' : IsThetaValue θ (tangentSpan (carrier (v' s)) e) y' := by
      rw [← Option.some_injective _ ((some_fieldValue v' ⟨(e, s), hmem'⟩).trans hy'')]
      exact hv'.isAdmissible ⟨(e, s), hmem'⟩
    refine congrArg some (Prod.ext hbase (funext fun m ↦ ?_))
    obtain ⟨y'', hy₃, -, hm⟩ := hat (⟨_, (projColumn_spec (θ y.1) m).1⟩ : ↥(θ y.1).1)
    rw [show y'' = y' from Option.some_injective _ (hy₃.symm.trans hy'')] at hm
    refine Eq.trans ?_ (hadm.1 m)
    refine Eq.trans ?_ hm
    show y'.2 m = columnsMap y'.2 (projColumn (θ y.1) m)
    rw [← hbase, hadm'.1 m]
  funext s e
  cases hy : v s e with
  | some y => exact (key hv hv' h.le s e y hy).symm
  | none =>
    cases hy' : v' s e with
    | none => rfl
    | some y => exact absurd (hy.symm.trans (key hv' hv h.ge s e y hy')) (by simp)

end CobordismProgram.Smoothing
