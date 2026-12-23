import Canon.CobordismGeneral.Sites.Proofs.Patches.Labelled
import Canon.CobordismProgram.Wall.Proofs.Collar.Germ
import Mathlib.Analysis.Calculus.Deriv.Pi

/-!
# Patches with a standard collar along the wall

Placed patches in coordinates `u` have their first position a positive multiple of the last
coordinate.  When near each of their points on the wall, which are those with last coordinate zero,
nothing else depends on that coordinate, except that the last time rises by the square of the
first position, and when there the frame is a frame of the hyperplane of coordinates followed by a
positive multiple of the last coordinate vector, their labelled families have a standard collar.

## Main definitions

* `CobordismProgram.Collar.wallCoords u`: the coordinates with the last one put to zero.
* `CobordismProgram.Collar.IsCollarPatches A lam`: the condition.

## Main results

* `CobordismProgram.Collar.IsCollarPatches.hasCollar_labelled`: the labelled families have a
  standard collar.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon Canon.Bordism HigherCat CobordismLow
open CobordismGeneral.Sites (labelled value_labelled)
open CobordismGeneral.Generation (Coord)
open CobordismLow (Opens.value)
open scoped Topology

noncomputable section

namespace CobordismProgram.Collar

variable {n : ℕ}

/-- The coordinates with the last one put to zero. -/
def wallCoords (u : Coord (n + 1)) : Coord (n + 1) :=
  Function.update u (Fin.last n) 0

/-- The last one is then zero. -/
theorem wallCoords_last (u : Coord (n + 1)) : wallCoords u (Fin.last n) = 0 :=
  Function.update_self ..

/-- Nothing changes when it was. -/
theorem wallCoords_of_eq_zero {u : Coord (n + 1)} (h : u (Fin.last n) = 0) : wallCoords u = u := by
  rw [wallCoords, ← h, Function.update_eq_self]

/-- Two points with one first position and one shear are equal. -/
theorem eq_of_collarShear_eq {x y : Bordism.Ambient (n + 1)} (h : collarShear n x = collarShear n y)
    (h0 : x.1 0 = y.1 0) : x = y := by
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
  refine Prod.ext (funext fun j ↦ ?_) (funext fun r ↦ ?_)
  · rcases eq_or_ne j 0 with rfl | hj
    · exact h0
    · simpa [collarShear, hj] using congrFun h₁ j
  · rcases eq_or_ne r (Fin.last n) with rfl | hr
    · have := congrFun h₂ (Fin.last n)
      simp only [collarShear, Function.update_self] at this
      rw [h0] at this
      linarith
    · simpa [collarShear, hr] using congrFun h₂ r

variable {P : Type*} [TopologicalSpace P] {m : ℕ}

/-- Patches whose first position is a positive multiple of the last coordinate, with a standard
collar in coordinates near their points on the wall. -/
structure IsCollarPatches (A : Patches P (n + 1) m) (lam : P → ℝ) : Prop where
  /-- The factor is positive. -/
  pos : ∀ p, 0 < lam p
  /-- It varies continuously. -/
  continuous : Continuous lam
  /-- The first position is that multiple of the last coordinate. -/
  fst_zero : ∀ i, ∀ q ∈ A.dom i, (A.point i q).1 0 = lam q.2 * q.1 (Fin.last n)
  /-- Near the wall the point over coordinates lies over the one on the wall. -/
  product : ∀ i, ∀ q ∈ A.dom i, q.1 (Fin.last n) = 0 → ∀ᶠ q' in 𝓝 q,
    collarShear n (A.point i q') = A.point i (wallCoords q'.1, q'.2)
  /-- On the wall the first vectors of the frame are in the hyperplane. -/
  frame_tangent : ∀ i, ∀ q ∈ A.dom i, q.1 (Fin.last n) = 0 →
    ∀ j : Fin n, A.frame i q j.castSucc (Fin.last n) = 0
  /-- The last one is a positive multiple of the last coordinate vector. -/
  frame_normal : ∀ i, ∀ q ∈ A.dom i, q.1 (Fin.last n) = 0 →
    ∃ c > 0, A.frame i q (Fin.last n) = Pi.single (Fin.last n) c

variable [T2Space P] {k : Fin (n + 1) → ℕ} {A : Patches P (n + 1) m} {D : MovingGrid P k}
  {lam : P → ℝ} (h : IsCollarPatches A lam) (hA : A.IsPlaced D)
include h hA

omit h [T2Space P] in
/-- A linear function of the vector of the derivative along a line in the coordinates. -/
theorem apply_deriv_single {i : Fin A.num} {q : Coord (n + 1) × P}
    (hq : q ∈ A.dom i) (L : (Fin A.coords → ℝ) × Coord (n + 1) →L[ℝ] ℝ) (r : Fin (n + 1)) :
    L (A.deriv i q (Pi.single r 1)) =
      _root_.deriv (fun y ↦ L (A.param i (Function.update q.1 r y, q.2))) (q.1 r) := by
  have hd : HasFDerivAt (fun x ↦ A.param i (x, q.2)) (A.deriv i q)
      (Function.update q.1 r (q.1 r)) := by
    rw [Function.update_eq_self]
    exact (hA.smooth i).hasFDerivAt hq
  exact ((L.hasFDerivAt.comp _ hd).comp_hasDerivAt (q.1 r)
    (hasDerivAt_update q.1 r (q.1 r))).deriv.symm

omit [T2Space P] in
/-- The first position of the vector of the derivative. -/
theorem IsCollarPatches.fst_deriv {i : Fin A.num} {q : Coord (n + 1) × P} (hq : q ∈ A.dom i)
    (v : Coord (n + 1)) :
    (inclLinear (n + 1) A.coords (A.deriv i q v)).1 0 = lam q.2 * v (Fin.last n) := by
  let L : (Fin A.coords → ℝ) × Coord (n + 1) →L[ℝ] ℝ :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ℕ ↦ ℝ) 0).comp
      (ContinuousLinearMap.fst ℝ (ℕ → ℝ) (Coord (n + 1)))).comp (inclLinear (n + 1) A.coords)
  let M : Coord (n + 1) →L[ℝ] ℝ := lam q.2 • ContinuousLinearMap.proj (Fin.last n)
  have hnear : ∀ᶠ x in 𝓝 q.1, (x, q.2) ∈ A.dom i :=
    (Continuous.prodMk_left q.2).continuousAt.eventually ((hA.isOpen i).mem_nhds hq)
  have hd := (L.hasFDerivAt.comp q.1 ((hA.smooth i).hasFDerivAt hq))
  have hM : HasFDerivAt (fun x ↦ L (A.param i (x, q.2))) M q.1 :=
    M.hasFDerivAt.congr_of_eventuallyEq (hnear.mono fun x hx ↦ h.fst_zero i _ hx)
  exact DFunLike.congr_fun (hd.unique hM) v

omit [T2Space P] in
/-- On the wall the last coordinate vector goes to the direction of the first position. -/
theorem IsCollarPatches.deriv_single {i : Fin A.num} {q : Coord (n + 1) × P} (hq : q ∈ A.dom i)
    (h0 : q.1 (Fin.last n) = 0) (c : ℝ) :
    inclLinear (n + 1) A.coords (A.deriv i q (Pi.single (Fin.last n) c)) =
      (Pi.single 0 (lam q.2 * c), 0) := by
  have hline : Tendsto (fun y : ℝ ↦ ((Function.update q.1 (Fin.last n) y, q.2) : Coord (n + 1) × P))
      (𝓝 0) (𝓝 q) := by
    refine Continuous.tendsto' ((continuous_const.update _ continuous_id).prodMk
      continuous_const) _ _ ?_
    rw [id_eq, ← h0, Function.update_eq_self]
  have hev : ∀ᶠ y in 𝓝 (0 : ℝ),
      collarShear n (A.point i (Function.update q.1 (Fin.last n) y, q.2)) = A.point i q ∧
        (A.point i (Function.update q.1 (Fin.last n) y, q.2)).1 0 = lam q.2 * y := by
    filter_upwards [hline.eventually (h.product i q hq h0),
      hline.eventually ((hA.isOpen i).mem_nhds hq)] with y hy hdom
    refine ⟨hy.trans ?_, by simpa using h.fst_zero i _ hdom⟩
    rw [wallCoords, Function.update_idem, ← h0, Function.update_eq_self]
  have hsingle : Pi.single (Fin.last n) c = c • (Pi.single (Fin.last n) 1 : Coord (n + 1)) := by
    rw [← Pi.single_smul', smul_eq_mul, mul_one]
  rw [hsingle, map_smul, map_smul]
  refine Prod.ext (funext fun j ↦ ?_) (funext fun r ↦ ?_)
  · rcases eq_or_ne j 0 with rfl | hj
    · simp [h.fst_deriv hA hq, mul_comm c]
    · have hd := apply_deriv_single hA hq
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ℕ ↦ ℝ) j).comp
          (ContinuousLinearMap.fst ℝ (ℕ → ℝ) (Coord (n + 1)))).comp
            (inclLinear (n + 1) A.coords)) (Fin.last n)
      rw [h0, Filter.EventuallyEq.deriv_eq (f := fun _ ↦ (A.point i q).1 j) ?_, deriv_const'] at hd
      · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.proj_apply] at hd
        simp [hd, hj]
      · filter_upwards [hev] with y hy
        simpa [collarShear, hj, Patches.point] using congrFun (congrArg Prod.fst hy.1) j
  · have hd := apply_deriv_single hA hq
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) r).comp
        (ContinuousLinearMap.snd ℝ (ℕ → ℝ) (Coord (n + 1)))).comp
          (inclLinear (n + 1) A.coords)) (Fin.last n)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.proj_apply, h0] at hd
    refine (congrArg (c * ·) hd).trans ?_
    have hr : (fun y ↦ (inclLinear (n + 1) A.coords
        (A.param i (Function.update q.1 (Fin.last n) y, q.2))).2 r) =ᶠ[𝓝 0]
          fun y ↦ (A.point i q).2 r +
            (if r = Fin.last n then lam q.2 ^ 2 else 0) * y ^ 2 := by
      filter_upwards [hev] with y hy
      have := congrFun (congrArg Prod.snd hy.1) r
      rcases eq_or_ne r (Fin.last n) with rfl | hr
      · simp only [collarShear, Function.update_self, hy.2] at this
        rw [if_pos rfl, ← this]
        simp only [Patches.point]
        ring
      · simpa [collarShear, hr, Patches.point] using this
    have h2 : HasDerivAt (fun y : ℝ ↦ (A.point i q).2 r +
        (if r = Fin.last n then lam q.2 ^ 2 else 0) * y ^ 2) 0 0 :=
      (((hasDerivAt_pow 2 (0 : ℝ)).const_mul _).const_add _).congr_deriv (by simp)
    rw [hr.deriv_eq, h2.deriv]
    simp

/-- **Labelled families of collared patches have a standard collar.** -/
theorem IsCollarPatches.hasCollar_labelled {tag : Fin A.num → Coord (n + 1) × P →
      Fin (n + 1) → Coord (n + 1)} (ha : ∀ i, ContinuousOn (tag i) (A.dom i)) {a : SimplexCategory}
    (g : C(Canon.TopologicalSimplex a.len, P)) : HasCollar (labelled hA ha g) := by
  refine
    { frame_tangent := fun p hp j ↦ ?_
      frame_normal := fun p hp ↦ ?_
      product := fun p hp ↦ ?_ }
  all_goals
    obtain ⟨i, u, hu, he⟩ := (hA.mem_total_family_iff g p.1).1 p.2
    have h0 : u (Fin.last n) = 0 := by
      have := h.fst_zero i _ hu
      rw [he, hp] at this
      exact (mul_eq_zero.1 this.symm).resolve_left (h.pos _).ne'
  · rw [value_labelled hA ha g p hu he]
    show (inclLinear (n + 1) A.coords _).1 0 = 0
    rw [h.fst_deriv hA hu, h.frame_tangent i _ hu h0 j, mul_zero]
  · obtain ⟨c, hc, hframe⟩ := h.frame_normal i _ hu h0
    refine ⟨lam (g p.1.2) * c, mul_pos (h.pos _) hc, ?_⟩
    rw [value_labelled hA ha g p hu he]
    show inclLinear (n + 1) A.coords _ = _
    rw [hframe, h.deriv_single hA hu h0]
  · let x₀ : A.Index a.len := (i, u, p.1.2)
    -- near the index the coordinates are collared and stay in the domain
    have hgood : ∀ᶠ x : Coord (n + 1) × Canon.TopologicalSimplex a.len in 𝓝 (u, p.1.2),
        collarShear n (A.point i (x.1, g x.2)) = A.point i (wallCoords x.1, g x.2) ∧
          (x.1, g x.2) ∈ A.dom i ∧ (wallCoords x.1, g x.2) ∈ A.dom i := by
      have hmap : Continuous fun x : Coord (n + 1) × Canon.TopologicalSimplex a.len ↦
          ((x.1, g x.2) : Coord (n + 1) × P) := by fun_prop
      have hwall : Tendsto (fun x : Coord (n + 1) × Canon.TopologicalSimplex a.len ↦
          ((wallCoords x.1, g x.2) : Coord (n + 1) × P)) (𝓝 (u, p.1.2)) (𝓝 (u, g p.1.2)) := by
        refine Continuous.tendsto' ((continuous_fst.update _ continuous_const).prodMk
          (g.continuous.comp continuous_snd)) _ _ ?_
        exact Prod.ext (wallCoords_of_eq_zero h0) rfl
      filter_upwards [(hmap.tendsto _).eventually (h.product i _ hu h0),
        (hmap.tendsto (u, p.1.2)).eventually ((hA.isOpen i).mem_nhds hu),
        hwall.eventually ((hA.isOpen i).mem_nhds hu)] with x h₁ h₂ h₃
      exact ⟨h₁, h₂, h₃⟩
    have hmem : ∀ {x : Coord (n + 1)} {s : Canon.TopologicalSimplex a.len}, (x, g s) ∈ A.dom i →
        ((A.point i (x, g s), s) : Point (n + 1) a.len) ∈ (hA.family g).total := fun hx ↦
      (hA.mem_total_family_iff g _).2 ⟨i, _, hx, rfl⟩
    -- points of the family near the point come from coordinates near the index
    have hnear : ∀ W ∈ 𝓝 (u, p.1.2), ∀ᶠ z in 𝓝 (p : Point (n + 1) a.len),
        z ∈ (hA.family g).total → ∃ x, (x, z.2) ∈ W ∧ (x, g z.2) ∈ A.dom i ∧
          A.point i (x, g z.2) = z.1 := fun W hW ↦ by
      have hidx : ({y | y.1 = i ∧ y.2 ∈ W} : Set (A.Index a.len)) ∈ 𝓝 (hA.paramOf g p) := by
        rw [hA.paramOf_eq g p hu he]
        exact inter_mem (((isOpen_discrete {i}).preimage continuous_fst).mem_nhds rfl)
          (continuous_snd.continuousAt.preimage_mem_nhds hW)
      have hsub := (hA.continuous_paramOf g).continuousAt.preimage_mem_nhds hidx
      replace hsub := (mem_nhds_subtype _ p _).1 hsub
      obtain ⟨V, hV, hVsub⟩ := hsub
      filter_upwards [hV] with z hz hzmem
      obtain ⟨hi, hW'⟩ := hVsub (show (⟨z, hzmem⟩ : (hA.family g).total) ∈ Subtype.val ⁻¹' V
        from hz)
      obtain ⟨hsupp, hpoint⟩ := hA.paramOf_mem g ⟨z, hzmem⟩
      rw [A.pointMap_eq] at hpoint
      generalize hA.paramOf g ⟨z, hzmem⟩ = y at hi hW' hsupp hpoint
      obtain ⟨i', x, s⟩ := y
      obtain rfl : i' = i := hi
      obtain ⟨h₁, rfl⟩ := Prod.ext_iff.1 hpoint
      exact ⟨x, hW', hsupp, h₁⟩
    obtain ⟨U, hU, T, hT, hUT⟩ : ∃ U ∈ 𝓝 u, ∃ T ∈ 𝓝 p.1.2, U ×ˢ T ⊆ _ :=
      mem_nhds_prod_iff.1 hgood
    have hlift : Tendsto (fun z : (Coord (n + 1) × ℝ) × Canon.TopologicalSimplex a.len ↦
        Function.update z.1.1 (Fin.last n) (z.1.2 / lam (g z.2))) (𝓝 ((u, 0), p.1.2)) (𝓝 u) := by
      refine Continuous.tendsto' (continuous_fst.fst.update _ (continuous_fst.snd.div
        (h.continuous.comp (g.continuous.comp continuous_snd)) fun z ↦ (h.pos _).ne')) _ _ ?_
      show Function.update u (Fin.last n) (0 / _) = u
      rw [zero_div, ← h0, Function.update_eq_self]
    obtain ⟨V, hV, R, hR, hVR⟩ := mem_nhds_prod_iff.1 (hlift hU)
    obtain ⟨U', hU', E, hE, hUE⟩ := mem_nhds_prod_iff.1 hV
    have hx0 : ∀ᶠ z in 𝓝 (p : Point (n + 1) a.len), z.1.1 0 ∈ E :=
      (Continuous.tendsto' ((continuous_apply 0).comp continuous_fst.fst) _ _ hp).eventually hE
    filter_upwards [hnear (U ×ˢ T) (prod_mem_nhds hU hT),
      (tendsto_collarShear n hp).eventually (hnear (U' ×ˢ univ) (prod_mem_nhds hU' univ_mem)),
      continuous_snd.continuousAt.preimage_mem_nhds hT,
      continuous_snd.continuousAt.preimage_mem_nhds hR, hx0] with z hz hz' hzT hzR hzE
    constructor
    · intro hzmem
      obtain ⟨x, hxW, -, hx⟩ := hz hzmem
      obtain ⟨hprod, -, hwall⟩ := hUT hxW
      rw [hx] at hprod
      have := hmem (s := z.2) hwall
      rwa [← hprod] at this
    · intro hzmem
      obtain ⟨x, hxW, hxdom, hx⟩ := hz' hzmem
      have hx0' : x (Fin.last n) = 0 := by
        have := h.fst_zero i _ hxdom
        rw [hx] at this
        simp only [collarShear, Function.update_self] at this
        exact (mul_eq_zero.1 this.symm).resolve_left (h.pos _).ne'
      -- the point over the lifted coordinates is the given one
      let x' : Coord (n + 1) := Function.update x (Fin.last n) (z.1.1 0 / lam (g z.2))
      have hx'U : x' ∈ U := hVR (show ((x, z.1.1 0), z.2) ∈ V ×ˢ R from ⟨hUE ⟨hxW.1, hzE⟩, hzR⟩)
      obtain ⟨hprod, hdom, -⟩ := hUT (show (x', z.2) ∈ U ×ˢ T from ⟨hx'U, hzT⟩)
      have hw : wallCoords x' = x := by
        simp only [wallCoords, x', Function.update_idem]
        rw [← hx0', Function.update_eq_self]
      simp only at hprod
      rw [hw, hx] at hprod
      have hfirst := h.fst_zero i _ hdom
      simp only [x', Function.update_self] at hfirst
      rw [mul_div_cancel₀ _ (h.pos _).ne'] at hfirst
      have := hmem (s := z.2) hdom
      rwa [eq_of_collarShear_eq hprod hfirst] at this

end CobordismProgram.Collar
