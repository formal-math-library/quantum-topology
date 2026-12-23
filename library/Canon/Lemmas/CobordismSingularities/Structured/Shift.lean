import Canon.CobordismSingularities.Structured.Bord
import Canon.Lemmas.CobordismSingularities.Shape

/-!
# Structured bordisms moved off a new hyperplane

A bordism of the truncation of a structured shape, moved off the new hyperplane, with empty new
stratum and empty new wall, is a bordism of the shape.

## Main results

* `CobordismSingularities.IsWallMap.shift`: the move of an identification of a wall.
* `CobordismSingularities.StructuredShape.isTuple_shiftGraphs`: the move of a bordism.
-/

open CategoryTheory Bundle HigherBord

open scoped ContDiff

namespace CobordismSingularities

variable {n k l m : ℕ} {K : Fin n → ℕ}

/-- A sequence which vanishes from `r` on is given by its first `r` terms. -/
theorem extendZero_restrict {r : ℕ} {v : ℕ → ℝ} (hv : ∀ p, r ≤ p → v p = 0) :
    extendZero r (fun p => v p) = v := by
  funext p
  unfold extendZero
  split
  · rfl
  · exact (hv p (by omega)).symm

/-- Putting a coordinate in front commutes with taking the part in the coordinates of a
stratum. -/
theorem indicator_stratumCoords_shiftInf {j : ℕ} (h : j ≤ k) (c : ℝ) (v : ℕ → ℝ) :
    (stratumCoords (k + 1) j).indicator (shiftInf c v) =
      shiftInf c ((stratumCoords k j).indicator v) := by
  classical
  funext p
  cases p with
  | zero => exact Set.indicator_of_mem (zero_mem_stratumCoords h) _
  | succ p =>
    simp only [Set.indicator_apply, shiftInf, succ_mem_stratumCoords_iff h]

/-- A single radial coordinate and a sequence, moved off a new hyperplane. -/
theorem single_radial_add_shiftInf {i : ℕ} (h : i < k) (c a : ℝ) (w : ℕ → ℝ) :
    Pi.single (radialCoord (k + 1) i) a + shiftInf c w =
      shiftInf c (Pi.single (radialCoord k i) a + w) := by
  funext p
  rw [radialCoord_succ h]
  cases p with
  | zero => simp [shiftInf, Pi.single_eq_of_ne]
  | succ p =>
    simp only [Pi.add_apply, shiftInf, add_left_inj]
    by_cases hp : p = radialCoord k i
    · subst hp
      rw [Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hp, Pi.single_eq_of_ne fun e => hp (Nat.succ_injective e)]

/-- A sequence that vanishes from `r` on with a coordinate put in front. -/
theorem shiftInf_extendZero (r : ℕ) (c : ℝ) (v : Fin r → ℝ) :
    shiftInf c (extendZero r v) = extendZero (r + 1) (Fin.cons c v) := by
  funext p
  cases p with
  | zero => simp [shiftInf, extendZero]
  | succ p =>
    show extendZero r v p = _
    unfold extendZero
    by_cases h : p < r
    · rw [dif_pos h, dif_pos (Nat.succ_lt_succ h)]
      exact (Fin.cons_succ (α := fun _ => ℝ) c v ⟨p, h⟩).symm
    · rw [dif_neg h, dif_neg fun h' => h (Nat.lt_of_succ_lt_succ h')]

/-- The move of the sources of identifications of walls off a new hyperplane. -/
private def shiftSource (p : FamilyVector n l × PointVector) : FamilyVector n l × PointVector :=
  (((shiftInf 1 p.1.1.1, p.1.1.2), (shiftInf 0 p.1.2.1, p.1.2.2)), p.2)

/-- The inverse of `shiftSource`. -/
private def unshiftSource (p : FamilyVector n l × PointVector) : FamilyVector n l × PointVector :=
  (((fun q => p.1.1.1 (q + 1), p.1.1.2), (fun q => p.1.2.1 (q + 1), p.1.2.2)), p.2)

/-- `unshiftSource` is a left inverse of `shiftSource`. -/
private theorem unshiftSource_shiftSource (p : FamilyVector n l × PointVector) :
    unshiftSource (shiftSource p) = p := rfl

/-- Putting a constant in front of a sequence is continuous. -/
private theorem continuous_shiftInf (c : ℝ) : Continuous (shiftInf c) := by
  refine continuous_pi fun p => ?_
  cases p with
  | zero => exact continuous_const
  | succ p => exact continuous_apply p

/-- `unshiftSource` is continuous. -/
private theorem continuous_unshiftSource :
    Continuous (unshiftSource : FamilyVector n l × PointVector → _) := by
  have h : Continuous fun v : ℕ → ℝ => fun q => v (q + 1) :=
    continuous_pi fun q => continuous_apply (q + 1)
  exact (((h.comp (continuous_fst.comp (continuous_fst.comp continuous_fst))).prodMk
    (continuous_snd.comp (continuous_fst.comp continuous_fst))).prodMk
    ((h.comp (continuous_fst.comp (continuous_snd.comp continuous_fst))).prodMk
      (continuous_snd.comp (continuous_snd.comp continuous_fst)))).prodMk continuous_snd

/-- An identification of a wall moved off a new hyperplane is one in the length increased by
one. -/
theorem IsWallMap.shift {i : ℕ} (hi : i < k) {D : Set (FamilyVector n l × PointVector)}
    {W : Set (WallGraph n l)} (h : IsWallMap k i D W) :
    IsWallMap (k + 1) i
      ((fun p => (((shiftInf 1 p.1.1.1, p.1.1.2), (shiftInf 0 p.1.2.1, p.1.2.2)), p.2)) '' D)
      (WallGraph.shift '' W) := by
  change IsWallMap (k + 1) i (shiftSource '' D) (WallGraph.shift '' W)
  obtain ⟨ι, hW, hc, hinj, hproj, hpt, hlin, hsm⟩ := h
  refine ⟨fun p => (shiftInf 1 (ι (unshiftSource p)).1, shiftInf 0 (ι (unshiftSource p)).2),
    ?_, ?_, ?_, ?_, ?_, fun s e => ?_, ?_⟩
  · subst hW
    rw [Set.image_image, Set.image_image]
    rfl
  · refine ((continuous_shiftInf 1).comp_continuousOn' ?_).prodMk
      ((continuous_shiftInf 0).comp_continuousOn' ?_)
    · exact continuous_fst.comp_continuousOn' (hc.comp continuous_unshiftSource.continuousOn
        fun _ ⟨p, hp, e⟩ => e ▸ hp)
    · exact continuous_snd.comp_continuousOn' (hc.comp continuous_unshiftSource.continuousOn
        fun _ ⟨p, hp, e⟩ => e ▸ hp)
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ he
    rw [hinj hp hq ?_]
    have h1 : shiftInf 1 (ι p).1 = shiftInf 1 (ι q).1 := congrArg (fun x => x.1.1) he
    have h2 : shiftInf 0 (ι p).2 = shiftInf 0 (ι q).2 := congrArg (fun x => x.1.2) he
    exact Prod.ext (Prod.ext (shiftInf_injective 1 h1) (shiftInf_injective 0 h2))
      (congrArg (fun x => x.2) he :)
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨h1, h2, h3, h4⟩ := hproj p hp
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [unshiftSource_shiftSource]
    · show _ = shiftInf 1 p.1.1.1
      rw [indicator_stratumCoords_shiftInf hi, h1]
    · show _ = shiftInf 0 p.1.2.1
      rw [indicator_stratumCoords_shiftInf hi, h2]
    · rw [radialCoord_succ hi]
      exact h3
    · rw [radialCoord_succ hi]
      exact h4
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ e1 e2
    refine congrArg (shiftInf 1) (hpt p hp q hq ?_ e2)
    exact Prod.ext (shiftInf_injective 1 (congrArg (fun x => x.1) e1 :))
      (congrArg (fun x => x.2) e1 :)
  · obtain ⟨L, hL⟩ := hlin (fun q => s.1 (q + 1), s.2) e
    let tailL : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) :=
      { toFun := fun v q => v (q + 1), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    let shiftL : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) :=
      { toFun := shiftInf 0
        map_add' := fun u v => funext fun p => by cases p <;> simp [shiftInf]
        map_smul' := fun a v => funext fun p => by cases p <;> simp [shiftInf] }
    refine ⟨shiftL ∘ₗ L ∘ₗ (tailL.prodMap LinearMap.id).prodMap LinearMap.id, ?_⟩
    rintro _ ⟨p, hp, rfl⟩ e1 e2
    exact congrArg (shiftInf 0) (hL p hp
      (congrArg (fun x : TotalInf n l => (((fun q => x.1 (q + 1)), x.2) : TotalInf n l)) e1) e2)
  · rintro _ ⟨p₀, hp₀, rfl⟩
    obtain ⟨U, hU, hpU, r, r', Ψ, ⟨hΨ, hΨc⟩, hr⟩ := hsm p₀ hp₀
    let tail : TotalInf n l → TotalInf n l := fun x => (fun q => x.1 (q + 1), x.2)
    have htail : Continuous tail :=
      (continuous_pi fun q => (continuous_apply (q + 1)).comp continuous_fst).prodMk continuous_snd
    let put : (Fin r' → ℝ) →L[ℝ] (Fin (r' + 1) → ℝ) :=
      ContinuousLinearMap.pi (Fin.cons 0 fun q => ContinuousLinearMap.proj q)
    let c : Fin (r' + 1) → ℝ := Fin.cons 1 0
    have hput : ∀ v, put v = Fin.cons 0 v := fun v => funext fun q => by
      cases q using Fin.cases <;> simp [put]
    have hcons : ∀ v : Fin r' → ℝ, put v + c = Fin.cons 1 v := fun v => by
      rw [hput]
      funext q
      cases q using Fin.cases <;> simp [c]
    refine ⟨tail ⁻¹' U, hU.preimage htail, hpU, r, r' + 1,
      fun x e => put (Ψ (tail x) e) + c,
      ⟨fun x hx => (put.contDiff.comp (hΨ _ hx)).add contDiff_const, fun q => ?_⟩, ?_⟩
    · have hcd : ∀ x ∈ tail ⁻¹' U, ∀ e, iteratedFDeriv ℝ q (fun e => put (Ψ (tail x) e) + c) e =
          put.compContinuousMultilinearMap (iteratedFDeriv ℝ q (Ψ (tail x)) e) +
            iteratedFDeriv ℝ q (fun _ : Fin r → ℝ => c) e := fun x hx e => by
        have h1 : ContDiff ℝ q (Ψ (tail x)) := (hΨ _ hx).of_le (WithTop.coe_le_coe.2 le_top)
        rw [← put.iteratedFDeriv_comp_left h1.contDiffAt le_rfl]
        exact iteratedFDeriv_add_apply (put.contDiff.comp h1).contDiffAt contDiff_const.contDiffAt
      refine ContinuousOn.congr ?_ fun p hp => hcd p.1 hp.1 p.2
      refine ContinuousOn.add ?_ ?_
      · exact ((ContinuousLinearMap.compContinuousMultilinearMapL ℝ
          (fun _ : Fin q => Fin r → ℝ) (Fin r' → ℝ) (Fin (r' + 1) → ℝ)
          put).continuous.comp_continuousOn ((hΨc q).comp
          (f := fun p : TotalInf n l × (Fin r → ℝ) => (tail p.1, p.2))
          ((htail.comp continuous_fst).prodMk continuous_snd).continuousOn fun p hp => hp))
      · exact ((contDiff_const.continuous_iteratedFDeriv le_rfl).comp
          continuous_snd).continuousOn
    rintro _ ⟨p, hp, rfl⟩ hs h0
    have h0' : p.1.2 = 0 := by
      refine Prod.ext ?_ (congrArg Prod.snd h0 :)
      funext q
      exact congrFun (congrArg Prod.fst h0) (q + 1)
    obtain ⟨e, u, h1, h2⟩ := hr p hp hs h0'
    refine ⟨e, u, h1, ?_⟩
    have hd : fderiv ℝ (fun e => put (Ψ p.1.1 e) + c) e u = put (fderiv ℝ (Ψ p.1.1) e u) := by
      have hh := ((put.hasFDerivAt.comp e (((hΨ _ hs).differentiable (by simp)) e).hasFDerivAt
        ).add_const c).fderiv
      exact congrArg (fun L : (Fin r → ℝ) →L[ℝ] (Fin (r' + 1) → ℝ) => L u) hh
    show (shiftInf 1 (ι p).1, shiftInf 0 (ι p).2) =
      (extendZero (r' + 1) (put (Ψ p.1.1 e) + c),
        extendZero (r' + 1) (fderiv ℝ (fun e => put (Ψ p.1.1 e) + c) e u))
    rw [h2, hd, hcons, hput, shiftInf_extendZero, shiftInf_extendZero]

/-- The move off a new hyperplane commutes with the maps of extended simplices. -/
theorem WallGraph.preimage_map_shift {l' : ℕ} (f : Fin (l' + 1) → Fin (l + 1))
    (W : Set (WallGraph n l)) :
    WallGraph.map f ⁻¹' (WallGraph.shift '' W) = WallGraph.shift '' (WallGraph.map f ⁻¹' W) := by
  ext w
  constructor
  · rintro ⟨v, hv, he⟩
    have ht : (w.1.1.1.2.1, ExtSimplex.map f w.1.1.1.2.2) = v.1.1.1.2 :=
      (congrArg (fun x => x.1.1.1.2) he :).symm
    refine ⟨((((v.1.1.1.1, w.1.1.1.2), v.1.1.2), v.1.2), v.2), ?_, ?_⟩
    · have e : WallGraph.map f ((((v.1.1.1.1, w.1.1.1.2), v.1.1.2), v.1.2), v.2) = v :=
        Prod.ext (Prod.ext (Prod.ext (Prod.ext rfl ht) rfl) rfl) rfl
      show WallGraph.map f _ ∈ W
      rw [e]
      exact hv
    · refine Prod.ext (Prod.ext (Prod.ext (Prod.ext ?_ rfl) ?_) ?_) (congrArg Prod.snd he :)
      · exact (congrArg (fun x => x.1.1.1.1) he :)
      · exact (congrArg (fun x => x.1.1.2) he :)
      · exact (congrArg (fun x => x.1.2) he :)
  · rintro ⟨v, hv, rfl⟩
    exact ⟨WallGraph.map f v, hv, rfl⟩

namespace StructuredShape

/-- The product with the cones commutes with the move off a new hyperplane. -/
theorem coneGraph_shift (X : StructuredShape n (k + 1)) (i : Fin k) (j : Fin ((i : ℕ) + 1))
    (G : Set ((X.truncate k (Nat.le_succ k)).Graph i.succ l)) (W : Set (WallGraph n l)) :
    X.coneGraph i.castSucc j (GraphInf.shift 1 '' G) (WallGraph.shift '' W) =
      GraphInf.shift 1 '' (X.truncate k (Nat.le_succ k)).coneGraph i j G W := by
  ext z
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, zE, hE, p, ⟨q, hq, he⟩, a, b, ha, hv, h1, h2, h3⟩
    have hq1 : q.1 = (w.1, zE.1.1) := by
      refine Prod.ext (Prod.ext (Prod.ext ?_ (congrArg (fun x => x.1.1.1.2) he :))
        (Prod.ext ?_ (congrArg (fun x => x.1.1.2.2) he :))) (congrArg (fun x => x.1.2) he :)
      · exact shiftInf_injective 1 (congrArg (fun x => x.1.1.1.1) he :)
      · exact shiftInf_injective 0 (congrArg (fun x => x.1.1.2.1) he :)
    have hp1 : shiftInf 1 q.2.1 = p.1 := congrArg (fun x => x.2.1) he
    have hp2 : shiftInf 0 q.2.2 = p.2 := congrArg (fun x => x.2.2) he
    refine ⟨(((Pi.single (radialCoord k i) a + q.2.1, w.1.1.2),
      (Pi.single (radialCoord k i) b + q.2.2, w.1.2.2)), zE.2),
      ⟨w, hw, zE, hE, q.2, ?_, a, b, ha, hv, rfl, rfl, rfl⟩, ?_⟩
    · rw [← hq1]
      exact hq
    · refine Prod.ext (Prod.ext ?_ ?_) h3.symm
      · show ((shiftInf 1 (Pi.single (radialCoord k i) a + q.2.1), w.1.1.2) : TotalInf n l) = _
        rw [h1, ← hp1]
        exact Prod.ext (single_radial_add_shiftInf i.isLt 1 a _).symm rfl
      · show ((shiftInf 0 (Pi.single (radialCoord k i) b + q.2.2), w.1.2.2) :
          (ℕ → ℝ) × (Fin n → ℝ)) = _
        rw [h2, ← hp2]
        exact Prod.ext (single_radial_add_shiftInf i.isLt 0 b _).symm rfl
  · rintro ⟨z', ⟨w, hw, zE, hE, p, hp, a, b, ha, hv, h1, h2, h3⟩, rfl⟩
    refine ⟨_, ⟨w, hw, rfl⟩, zE, hE, _, ⟨_, hp, rfl⟩, a, b, ha, hv, ?_, ?_, h3⟩
    · show ((shiftInf 1 z'.1.1.1, z'.1.1.2) : TotalInf n l) = _
      rw [h1]
      exact Prod.ext (single_radial_add_shiftInf i.isLt 1 a _).symm rfl
    · show ((shiftInf 0 z'.1.2.1, z'.1.2.2) : (ℕ → ℝ) × (Fin n → ℝ)) = _
      rw [h2]
      exact Prod.ext (single_radial_add_shiftInf i.isLt 0 b _).symm rfl

/-- A bordism of the truncation, moved off the new hyperplane, with empty new stratum and empty
new wall, is a bordism of the shape. -/
theorem isTuple_shiftGraphs (X : StructuredShape n (k + 1)) (hX : X.IsDatumShape)
    (p : (X.truncate k (Nat.le_succ k)).Tuple m K l) :
    X.IsTuple p.intervals (X.shiftGraphs p.strata) (shiftWalls p.walls) := by
  have hcast : ∀ (j : Fin (k + 1)) (β : Fin m),
      X.shiftGraphs p.strata j.castSucc β = GraphInf.shift 1 '' p.strata j β := fun j β => by
    simp only [shiftGraphs, Fin.lastCases_castSucc]
    rfl
  have hlast : ∀ β : Fin m, X.shiftGraphs p.strata (Fin.last (k + 1)) β = ∅ := fun β => by
    simp only [shiftGraphs, Fin.lastCases_last]
  have hWcast : ∀ (i : Fin k) (j : Fin ((i : ℕ) + 1)) (β : Fin m),
      shiftWalls p.walls i.castSucc j β = WallGraph.shift '' p.walls i j β := fun i j β => by
    simp only [shiftWalls, Fin.lastCases_castSucc]
  have hWlast : ∀ j (β : Fin m), shiftWalls p.walls (Fin.last k) j β = ∅ := fun j β => by
    simp only [shiftWalls, Fin.lastCases_last]
  refine ⟨fun j => ?_, fun j β z hz q hq => ?_, fun i j β => ?_, fun i j β => ?_,
    fun i i' j β => ?_, hX⟩
  · induction j using Fin.lastCases with
    | last =>
      rw [show X.shiftGraphs p.strata (Fin.last (k + 1)) = fun _ => ∅ from funext hlast]
      exact isBundleStratum_empty _
    | cast j =>
      rw [show X.shiftGraphs p.strata j.castSucc = fun β => GraphInf.shift 1 '' p.strata j β from
        funext (hcast j)]
      have hj : k + 1 - (j.castSucc : ℕ) = k - (j : ℕ) + 1 := by
        rw [Fin.val_castSucc]
        omega
      rw [hj]
      exact (p.2.1 j).shift
  · induction j using Fin.lastCases with
    | last =>
      rw [hlast] at hz
      exact hz.elim
    | cast j =>
      rw [hcast] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      have hjk : (j : ℕ) ≤ k := Nat.le_of_lt_succ j.isLt
      cases q with
      | zero => exact absurd (zero_mem_stratumCoords hjk) hq
      | succ q => exact p.2.2.1 j β w hw q fun h => hq ((succ_mem_stratumCoords_iff hjk).2 h)
  · induction i using Fin.lastCases with
    | last =>
      have e : X.wallDomain (Fin.last k) j (X.shiftGraphs p.strata (Fin.last k).succ β) = ∅ := by
        refine Set.eq_empty_of_forall_notMem ?_
        rintro q ⟨zS, hS, -⟩
        have hS' : zS ∈ X.shiftGraphs p.strata (Fin.last (k + 1)) β := hS
        rw [hlast] at hS'
        exact hS'
      rw [e, hWlast]
      exact ⟨fun _ => 0, (Set.image_empty _).symm, continuousOn_empty _,
        Set.injOn_empty _, fun _ h => h.elim, fun _ h => h.elim,
        fun _ _ => ⟨0, fun _ h => h.elim⟩, fun _ h => h.elim⟩
    | cast i =>
      have e : X.wallDomain i.castSucc j (X.shiftGraphs p.strata i.castSucc.succ β) =
          (fun q => (((shiftInf 1 q.1.1.1, q.1.1.2), (shiftInf 0 q.1.2.1, q.1.2.2)), q.2)) ''
            (X.truncate k (Nat.le_succ k)).wallDomain i j (p.strata i.succ β) := by
        rw [show X.shiftGraphs p.strata i.castSucc.succ β = GraphInf.shift 1 '' p.strata i.succ β
          from hcast i.succ β]
        ext q
        constructor
        · rintro ⟨_, ⟨w, hw, rfl⟩, zE, hE, hx, rfl⟩
          exact ⟨(w.1, zE.1.1), ⟨w, hw, zE, hE, hx, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨w, hw, zE, hE, hx, rfl⟩, rfl⟩
          exact ⟨_, ⟨w, hw, rfl⟩, zE, hE, hx, rfl⟩
      rw [e, hWcast]
      exact (p.2.2.2.1 i j β).shift i.isLt
  · induction i using Fin.lastCases with
    | last =>
      refine ⟨fun _ => 1, continuousOn_const, fun _ _ => one_pos, fun z hz => iff_of_false ?_ ?_⟩
      · intro hmem
        have hmem' : z ∈ X.shiftGraphs p.strata (Fin.castSucc (j.castLE le_rfl)) β := hmem
        rw [hcast] at hmem'
        obtain ⟨w, -, rfl⟩ := hmem'
        have h0 : radialCoord (k + 1) (Fin.last k : ℕ) = 0 := by simp [radialCoord]
        rw [h0] at hz
        exact lt_irrefl (1 : ℝ) hz
      · rintro ⟨zS, hS, -⟩
        have hS' : zS ∈ X.shiftGraphs p.strata (Fin.last (k + 1)) β := hS
        rw [hlast] at hS'
        exact hS'
    | cast i =>
      obtain ⟨ε, hc, hpos, hε⟩ := p.2.2.2.2.1 i j β
      refine ⟨ε, hc, hpos, fun z hz => ?_⟩
      have e : X.shiftGraphs p.strata i.castSucc.succ β = GraphInf.shift 1 '' p.strata i.succ β :=
        hcast i.succ β
      rw [e, hWcast]
      have e' := X.coneGraph_shift i j (p.strata i.succ β) (p.walls i j β)
      refine Iff.trans ?_ (Set.ext_iff.1 e' z).symm
      show z ∈ X.shiftGraphs p.strata (j.castLE (Nat.succ_le_succ i.isLt.le)).castSucc β ↔ _
      rw [hcast]
      have hlt : ∀ w : (X.truncate k (Nat.le_succ k)).Graph
            (j.castLE (Nat.succ_le_succ i.isLt.le)) l,
          GraphInf.shift 1 w = z → w.1.1.1 (radialCoord k i) < ε w.1.1.2 := by
        rintro w rfl
        have hz' : shiftInf 1 w.1.1.1 (radialCoord (k + 1) i) < ε w.1.1.2 := hz
        rwa [radialCoord_succ i.isLt] at hz'
      exact ⟨fun ⟨w, hw, hwz⟩ => ⟨w, (hε w (hlt w hwz)).1 hw, hwz⟩,
        fun ⟨w, hw, hwz⟩ => ⟨w, (hε w (hlt w hwz)).2 hw, hwz⟩⟩
  · induction i using Fin.lastCases with
    | last =>
      refine ⟨fun _ => 1, continuousOn_const, fun _ _ => one_pos, fun zS hS => ?_⟩
      have hS' : zS ∈ X.shiftGraphs p.strata (Fin.last (k + 1)) β := hS
      rw [hlast] at hS'
      exact hS'.elim
    | cast i =>
      obtain ⟨ε, hc, hpos, hε⟩ := p.2.2.2.2.2.1 i i' j β
      refine ⟨ε, hc, hpos, ?_⟩
      rw [show X.shiftGraphs p.strata i.castSucc.succ β = GraphInf.shift 1 '' p.strata i.succ β
        from hcast i.succ β]
      intro _ ⟨w, hw, hwS⟩ eS heS y e' q q' a a' b b' ha ha1 ha' ha'1 hv hy hq hq'
      subst hwS
      rw [hWcast] at hy
      have hq₀ : _ ∈ shiftWalls p.walls (i'.castLE i.isLt.le).castSucc j β := hq
      rw [hWcast] at hq₀
      rw [hWcast]
      obtain ⟨y₀, hy₀, hye⟩ := hy
      obtain ⟨q₀, hq₀', hqe⟩ := hq₀
      have hy1 : y₀.1 = (w.1, eS.1.1) := by
        refine Prod.ext (Prod.ext (Prod.ext ?_ (congrArg (fun x => x.1.1.1.2) hye :))
          (Prod.ext ?_ (congrArg (fun x => x.1.1.2.2) hye :))) (congrArg (fun x => x.1.2) hye :)
        · exact shiftInf_injective 1 (congrArg (fun x => x.1.1.1.1) hye :)
        · exact shiftInf_injective 0 (congrArg (fun x => x.1.1.2.1) hye :)
      obtain rfl : (shiftInf 1 y₀.2.1, shiftInf 0 y₀.2.2) = y := congrArg (fun x => x.2) hye
      obtain rfl : (shiftInf 1 q₀.2.1, shiftInf 0 q₀.2.2) = q := congrArg (fun x => x.2) hqe
      have hy2 : ((w.1, eS.1.1), y₀.2) ∈ p.walls i i'.succ β := hy1 ▸ hy₀
      have hq1 : q₀.1 = (((Pi.single (radialCoord k i) a + y₀.2.1, w.1.1.2),
          (Pi.single (radialCoord k i) b + y₀.2.2, w.1.2.2)), e') := by
        refine Prod.ext (Prod.ext (Prod.ext ?_ (congrArg (fun x => x.1.1.1.2) hqe :))
          (Prod.ext ?_ (congrArg (fun x => x.1.1.2.2) hqe :))) (congrArg (fun x => x.1.2) hqe :)
        · refine shiftInf_injective 1 ((congrArg (fun x => x.1.1.1.1) hqe :).trans ?_)
          exact single_radial_add_shiftInf i.isLt 1 a _
        · refine shiftInf_injective 0 ((congrArg (fun x => x.1.1.2.1) hqe :).trans ?_)
          exact single_radial_add_shiftInf i.isLt 0 b _
      have key := hε w hw eS heS y₀.2 e' q₀.2 q' a a' b b' ha ha1 ha' ha'1 hv hy2
        (hq1 ▸ hq₀') hq'
      refine ⟨_, key, Prod.ext rfl (Prod.ext ?_ ?_)⟩ <;>
      · funext p
        show shiftInf _ _ p = _
        simp only [Pi.sub_apply, Pi.add_apply]
        simp only [Fin.val_castSucc, radialCoord_succ (i'.isLt.trans i.isLt),
          radialCoord_succ i.isLt]
        cases p with
        | zero => simp [shiftInf]
        | succ p => simp [shiftInf, Pi.single_apply]

end StructuredShape

end CobordismSingularities
