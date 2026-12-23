import Canon.HigherFusion.GappedBoundary.Proofs.Sheets.TimeChange
import Canon.Other.Proofs.Lemmas.HigherCategory.Manifold.SmoothAlongFibres

/-!
# Deformations of sheets over a point

A sheet over a point is joined to its pullbacks along the end of a path of changes of times, as
long as the path starts at the identity and keeps the conditions on sheets; and to the same sheet
with the frame read at moved points, as long as the height does not see the move.

## Main results

* `HigherFusion.Sheets.exists_diagonalPath`: changes of each time by itself.
* `HigherFusion.Sheets.exists_upperPath`: changes of the times from a direction on.
* `HigherFusion.Sheets.exists_framePath`: moves of the frame.
-/

open CategoryTheory Simplicial Opposite Set Function Filter Canon Canon.Bordism
open scoped Topology ContDiff
attribute [local instance] Canon.TopologicalSimplex.uniqueZero

noncomputable section

namespace HigherFusion.Sheets

variable {n : ℕ} {v : MultiSimplex n}

/-- The only point of the parameters of a sheet over a point, as a constant map. -/
abbrev toPoint : C(TopologicalSimplex (⦋1⦌ : SimplexCategory).len,
    TopologicalSimplex (⦋0⦌ : SimplexCategory).len) :=
  ContinuousMap.const _ default

/-- The point of the interval of parameters at an end. -/
abbrev endPoint (i : Fin 2) :
    TopologicalSimplex (⦋1⦌ : SimplexCategory).len :=
  TopologicalSimplex.map (SimplexCategory.δ i : ⦋0⦌ ⟶ ⦋1⦌) default

/-- A point over an end of the interval. -/
theorem map_δ_eq_endPoint (i : Fin 2) (s : TopologicalSimplex (⦋0⦌ : SimplexCategory).len) :
    TopologicalSimplex.map (SimplexCategory.δ i : ⦋0⦌ ⟶ ⦋1⦌) s = endPoint i := by
  rw [Subsingleton.elim s default]

/-- Times in the box of a grid over a point, at its only parameter. -/
theorem mem_box_default {k : Fin n → ℕ}
    {I : IntervalGrid k (⦋0⦌ : SimplexCategory).len}
    {x : (Fin n → ℝ) × TopologicalSimplex (⦋0⦌ : SimplexCategory).len} (hx : x ∈ I.box) :
    (x.1, default) ∈ I.box := by
  rw [Subsingleton.elim (default : TopologicalSimplex (⦋0⦌ : SimplexCategory).len) x.2]
  exact hx

variable (S : Sheet (fun i ↦ (v i).len) (⦋0⦌ : SimplexCategory).len)

/-- A sheet over the interval which reads as `S` at its start joins it to its end. -/
theorem π₀_mk_eq_end (H : Sheet (fun i ↦ (v i).len) (⦋1⦌ : SimplexCategory).len)
    (hgrid : H.grid.reindex (fun _ ↦ OrderHom.id) (SimplexCategory.δ 1 : ⦋0⦌ ⟶ ⦋1⦌) = S.grid)
    (h : ∀ t, (t, default) ∈ S.grid.box →
      H.height (t, endPoint 1) = S.height (t, default) ∧
        H.frame (t, endPoint 1) = S.frame (t, default)) :
    SSet.π₀.mk S.point =
      SSet.π₀.mk (H.reindex (a := ⦋0⦌) (fun _ ↦ OrderHom.id) (SimplexCategory.δ 0)).point := by
  refine π₀_mk_endAt H (Sheet.family_congr hgrid (fun x hx ↦ ?_) fun x hx ↦ ?_) rfl
  · show H.height (x.1, TopologicalSimplex.map _ x.2) = S.height (x.1, x.2)
    rw [map_δ_eq_endPoint, Subsingleton.elim x.2 default]
    exact (h x.1 (mem_box_default (I := S.grid) (hgrid ▸ hx))).1
  · show H.frame (x.1, TopologicalSimplex.map _ x.2) = S.frame (x.1, x.2)
    rw [map_δ_eq_endPoint, Subsingleton.elim x.2 default]
    exact (h x.1 (mem_box_default (I := S.grid) (hgrid ▸ hx))).2

/-- The blend of a time with its new value. -/
def blend (ψ : ℝ → ℝ) (u t : ℝ) : ℝ := (1 - u) * t + u * ψ t

theorem contDiff_blend {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ fun x : ℝ × ℝ ↦ blend ψ x.2 x.1 :=
  ((contDiff_const.sub contDiff_snd).mul contDiff_fst).add
    (contDiff_snd.mul (hψ.comp contDiff_fst))

theorem hasDerivAt_blend {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (u t : ℝ) :
    HasDerivAt (blend ψ u) ((1 - u) * 1 + u * deriv ψ t) t :=
  ((hasDerivAt_id t).const_mul (1 - u)).add
    (((hψ.differentiable (by simp)) t).hasDerivAt.const_mul u)

/-- **A sheet over a point and its pullback along increasing changes of each time.** -/
theorem exists_diagonalPath (ψ : Fin n → ℝ → ℝ) (hψ : ∀ i, ContDiff ℝ ∞ (ψ i))
    (hpos : ∀ i t, 0 < deriv (ψ i) t) (w : C(unitInterval, unitInterval)) (hw₀ : w 0 = 0)
    (hw₁ : w 1 = 1) (J : IntervalGrid (fun i ↦ (v i).len) (⦋1⦌ : SimplexCategory).len)
    (hJ : J.reindex (fun _ ↦ OrderHom.id) (SimplexCategory.δ 1 : ⦋0⦌ ⟶ ⦋1⦌) = S.grid)
    (hmap : ∀ s i t, t ∈ Ioo ((J i).lo 0 s) ((J i).hi (Fin.last _) s) →
      blend (ψ i) (w (edgeTime s)) t ∈
        Ioo ((S.grid i).lo 0 default) ((S.grid i).hi (Fin.last _) default))
    (hcuts : ∀ s i j t, t ∈ Ioo ((J i).lo 0 s) ((J i).hi (Fin.last _) s) →
      t ∈ Icc ((J i).lo j s) ((J i).hi j s) → ∃ j',
        blend (ψ i) (w (edgeTime s)) t ∈
          Icc ((S.grid i).lo j' default) ((S.grid i).hi j' default)) :
    ∃ T : Sheet (fun i ↦ (v i).len) (⦋0⦌ : SimplexCategory).len,
      SSet.π₀.mk S.point = SSet.π₀.mk T.point ∧
      T.grid = J.reindex (fun _ ↦ OrderHom.id) (SimplexCategory.δ 0 : ⦋0⦌ ⟶ ⦋1⦌) ∧
      ∀ x, T.height x = S.height (fun i ↦ ψ i (x.1 i), default) ∧
        ∀ c i, T.frame x c i =
          (deriv (ψ i) (x.1 i))⁻¹ * S.frame (fun i ↦ ψ i (x.1 i), default) c i := by
  let F : (Fin n → ℝ) × TopologicalSimplex (⦋1⦌ : SimplexCategory).len → Fin n → ℝ :=
    fun x i ↦ blend (ψ i) (w (edgeTime x.2)) (x.1 i)
  let lam : (Fin n → ℝ) × TopologicalSimplex (⦋1⦌ : SimplexCategory).len → Fin n → ℝ :=
    fun x i ↦ (1 - w (edgeTime x.2)) * 1 + w (edgeTime x.2) * deriv (ψ i) (x.1 i)
  have hg : ContDiff ℝ ∞ fun x : (Fin n → ℝ) × ℝ ↦ fun i ↦ blend (ψ i) x.2 (x.1 i) :=
    contDiff_pi.2 fun i ↦ (contDiff_blend (hψ i)).comp
      (((contDiff_apply ℝ ℝ i).comp contDiff_fst).prodMk contDiff_snd)
  have hF : IsSmoothAlongFibres F J.box := IsSmoothAlongFibres.of_contDiff_param hg
    (continuous_subtype_val.comp (w.continuous.comp edgeTime.continuous)) _
  have hd : ∀ x ∈ J.box, ∀ u i, fibreDeriv F x u i = lam x i * u i := fun x hx u i ↦ by
    have h₁ := hasFDerivAt_pi'.1 (hF.hasFDerivAt hx) i
    have h₂ : HasFDerivAt (fun e : Fin n → ℝ ↦ blend (ψ i) (w (edgeTime x.2)) (e i))
        (lam x i • ContinuousLinearMap.proj i) x.1 :=
      HasDerivAt.comp_hasFDerivAt (f := fun e : Fin n → ℝ ↦ e i) x.1
        (hasDerivAt_blend (hψ i) _ _) (hasFDerivAt_apply (𝕜 := ℝ) i x.1)
    simpa using DFunLike.congr_fun (h₁.unique h₂) u
  have h : S.IsDiagonalChange J F toPoint lam :=
    { smooth := hF
      mapsTo := fun x hx i ↦ hmap x.2 i (x.1 i) (hx i)
      continuousOn := by
        refine (continuous_pi fun i ↦ ?_).continuousOn
        have hc := (hψ i).continuous_deriv (by simp)
        fun_prop
      pos := fun x _ i ↦ by
        rcases (w (edgeTime x.2)).2.1.lt_or_eq with hu | hu
        · exact add_pos_of_nonneg_of_pos
            (by simpa using (w (edgeTime x.2)).2.2) (mul_pos hu (hpos i _))
        · simp [lam, ← hu]
      deriv := hd
      cuts := fun x hx i j hj ↦ hcuts x.2 i j (x.1 i) (hx i) hj }
  have hu : ∀ i : Fin 2, edgeTime (endPoint i) = if i = 0 then 1 else 0 := fun i ↦ by
    fin_cases i
    · exact edgeTime_δ_zero default
    · exact edgeTime_δ_one default
  refine ⟨_, π₀_mk_eq_end S (S.diagonalChange lam h) hJ fun t ht ↦ ⟨?_, ?_⟩, rfl, fun x ↦ ?_⟩
  · simp [Sheet.diagonalChange, Sheet.movedPoint, F, hu, hw₀, blend]
  · funext c i
    simp [Sheet.diagonalChange, Sheet.movedPoint, F, lam, hu, hw₀, blend]
  · constructor
    · simp [Sheet.diagonalChange, Sheet.movedPoint, F, map_δ_eq_endPoint, hu, hw₁, blend]
    · intro c i
      simp [Sheet.diagonalChange, Sheet.movedPoint, F, lam, map_δ_eq_endPoint, hu, hw₁, blend]

/-- **A sheet over a point and its pullback along a change of the times from `m` on.** -/
theorem exists_upperPath (m : Fin n) (g : (Fin n → ℝ) × ℝ → Fin n → ℝ)
    (hg : ContDiff ℝ ∞ g) (hg₀ : ∀ t, g (t, 0) = t)
    (hlin : ∀ t u, ∀ c < m, ∀ e : ℝ, g (t + e • Pi.single c 1, u) = g (t, u) + e • Pi.single c 1)
    (hmap : ∀ t (u : unitInterval), (t, default) ∈ S.grid.box → (g (t, u), default) ∈ S.grid.box)
    (hdich : ∀ t, (t, default) ∈ S.grid.box → (∀ᶠ y in 𝓝 t, ∀ u, g (y, u) = y) ∨
      ∀ u : unitInterval, ∃ j,
        g (t, u) m ∈ Icc ((S.grid m).lo j default) ((S.grid m).hi j default))
    (hcuts : ∀ t (u : unitInterval), (t, default) ∈ S.grid.box → ∀ i j,
      t i ∈ Icc ((S.grid i).lo j default) ((S.grid i).hi j default) → ∃ i' ≤ i, ∃ j',
        g (t, u) i' ∈ Icc ((S.grid i').lo j' default) ((S.grid i').hi j' default)) :
    ∃ T : Sheet (fun i ↦ (v i).len) (⦋0⦌ : SimplexCategory).len,
      SSet.π₀.mk S.point = SSet.π₀.mk T.point ∧ T.grid = S.grid ∧
      ∀ x, T.height x = S.height (g (x.1, 1), default) := by
  let J : IntervalGrid (fun i ↦ (v i).len) (⦋1⦌ : SimplexCategory).len :=
    S.grid.reindex (fun _ ↦ OrderHom.id) (SimplexCategory.σ 0 : ⦋1⦌ ⟶ ⦋0⦌)
  have hs : ∀ s, TopologicalSimplex.map (SimplexCategory.σ 0 : ⦋1⦌ ⟶ ⦋0⦌) s = default :=
    fun s ↦ Subsingleton.elim (α := TopologicalSimplex (⦋0⦌ : SimplexCategory).len) _ _
  have hI : ∀ i j s, (J i).lo j s = (S.grid i).lo j default ∧
      (J i).hi j s = (S.grid i).hi j default := fun i j s ↦
    ⟨congrArg ((S.grid i).lo j) (hs s), congrArg ((S.grid i).hi j) (hs s)⟩
  have hbox : ∀ x, x ∈ J.box → (x.1, default) ∈ S.grid.box := fun x hx i ↦ by
    have := hx i
    rwa [(hI i 0 x.2).1, (hI i (Fin.last _) x.2).2] at this
  let F : (Fin n → ℝ) × TopologicalSimplex (⦋1⦌ : SimplexCategory).len → Fin n → ℝ :=
    fun x ↦ g (x.1, edgeTime x.2)
  have hF : IsSmoothAlongFibres F J.box := IsSmoothAlongFibres.of_contDiff_param hg
    (continuous_subtype_val.comp edgeTime.continuous) _
  have h : S.IsUpperChange J F toPoint m :=
    { smooth := hF
      mapsTo := fun x hx ↦ hmap x.1 (edgeTime x.2) (hbox x hx)
      fixed := fun x hx c hc ↦ by
        have h₁ := (hF.hasFDerivAt hx).hasLineDerivAt (Pi.single c (1 : ℝ))
        have h₂ : HasLineDerivAt ℝ (fun e ↦ F (e, x.2)) (Pi.single c (1 : ℝ)) x.1
            (Pi.single c (1 : ℝ)) := by
          show HasDerivAt (fun e : ℝ ↦ g (x.1 + e • Pi.single c (1 : ℝ), edgeTime x.2)) _ 0
          simp only [hlin _ _ c hc]
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single c (1 : ℝ))).const_add
            (g (x.1, edgeTime x.2))
        exact HasDerivAt.unique h₁ h₂
      dichotomy := fun x hx ↦ (hdich x.1 (hbox x hx)).imp (fun hid ↦ by
        filter_upwards [(continuous_fst.continuousAt (x := x)).eventually hid.eventually_nhds]
          with y hy
        exact (EventuallyEq.fderiv_eq (f₁ := fun e ↦ F (e, y.2)) (f := id)
          (hy.mono fun z hz ↦ hz _)).trans fderiv_id) fun hj ↦ hj _
      cuts := fun x hx i j hj ↦ by
        rw [(hI i j x.2).1, (hI i j x.2).2] at hj
        exact hcuts x.1 _ (hbox x hx) i j hj }
  refine ⟨_, π₀_mk_eq_end S (S.upperChange m h) ?_ fun t ht ↦ ?_, ?_, fun x ↦ ?_⟩
  · show J.reindex _ _ = _
    funext i
    ext j s
    · exact (hI i j _).1.trans (congrArg _ (Subsingleton.elim _ _))
    · exact (hI i j _).2.trans (congrArg _ (Subsingleton.elim _ _))
  · have hu : (edgeTime (endPoint 1) : ℝ) = 0 := congrArg Subtype.val (edgeTime_δ_one default)
    have hmoved : Sheet.movedPoint F toPoint (t, endPoint 1) = (t, default) :=
      Prod.ext (by simp [Sheet.movedPoint, F, hu, hg₀]) rfl
    have hD : fibreDeriv F (t, endPoint 1) = ContinuousLinearMap.id ℝ _ := by
      rw [fibreDeriv, show (fun e ↦ F (e, (t, endPoint 1).2)) = id from
        funext fun e ↦ by simp [F, hu, hg₀]]
      exact fderiv_id
    constructor
    · show S.height (Sheet.movedPoint F toPoint (t, endPoint 1)) = _
      rw [hmoved]
    · show S.upperFrame F toPoint m (t, endPoint 1) = _
      funext c
      simp [Sheet.upperFrame, Sheet.shear, hmoved, hD]
  · show (S.upperChange m h).grid.reindex _ _ = _
    funext i
    ext j s
    · exact (hI i j _).1.trans (congrArg _ (Subsingleton.elim _ _))
    · exact (hI i j _).2.trans (congrArg _ (Subsingleton.elim _ _))
  · have hu : (edgeTime (endPoint 0) : ℝ) = 1 := congrArg Subtype.val (edgeTime_δ_zero default)
    show S.height (g (x.1, edgeTime (TopologicalSimplex.map _ x.2)), default) = _
    rw [map_δ_eq_endPoint, hu]

/-- **A sheet over a point and the sheet with the frame read at moved times.** -/
theorem exists_framePath (g : (Fin n → ℝ) × ℝ → Fin n → ℝ) (hg : Continuous g)
    (hg₀ : ∀ t, g (t, 0) = t)
    (hmap : ∀ t (u : unitInterval), (t, default) ∈ S.grid.box → (g (t, u), default) ∈ S.grid.box)
    (hsee : ∀ t (u : unitInterval), (t, default) ∈ S.grid.box →
      S.height (g (t, u), default) = S.height (t, default) ∧
        fibreDeriv S.height (g (t, u), default) = fibreDeriv S.height (t, default)) :
    ∃ T : Sheet (fun i ↦ (v i).len) (⦋0⦌ : SimplexCategory).len,
      SSet.π₀.mk S.point = SSet.π₀.mk T.point ∧ T.grid = S.grid ∧
      ∀ x, T.height x = S.height (x.1, default) ∧
        T.frame x = S.frame (g (x.1, 1), default) := by
  let H₀ := S.reindex (a := ⦋1⦌) (fun _ ↦ OrderHom.id) (SimplexCategory.σ 0)
  have hs : ∀ s, TopologicalSimplex.map (SimplexCategory.σ 0 : ⦋1⦌ ⟶ ⦋0⦌) s = default :=
    fun s ↦ Subsingleton.elim (α := TopologicalSimplex (⦋0⦌ : SimplexCategory).len) _ _
  have hbox : ∀ x, x ∈ H₀.grid.box → (x.1, default) ∈ S.grid.box := fun x hx ↦
    mem_box_default (I := S.grid) (x := (x.1, TopologicalSimplex.map _ x.2))
      (S.grid.mapsTo_box_reindex _ _ hx)
  let H : Sheet (fun i ↦ (v i).len) (⦋1⦌ : SimplexCategory).len :=
    { H₀ with
      frame := fun x ↦ S.frame (g (x.1, edgeTime x.2), default)
      continuousOn_frame := S.continuousOn_frame.comp
        (f := fun x : (Fin n → ℝ) × TopologicalSimplex (⦋1⦌ : SimplexCategory).len ↦
          (g (x.1, (edgeTime x.2 : ℝ)), (default : TopologicalSimplex (⦋0⦌ : SimplexCategory).len)))
        ((hg.comp (continuous_fst.prodMk (continuous_subtype_val.comp
          (edgeTime.continuous.comp continuous_snd)))).prodMk continuous_const).continuousOn
        fun x hx ↦ hmap _ _ (hbox x hx)
      frame_indep := fun x hx ↦ S.frame_indep _ (hmap _ _ (hbox x hx))
      inward := fun x hx h0 c hc ↦ by
        have h0' : S.height (x.1, default) = 0 := by rw [← hs x.2]; exact h0
        obtain ⟨e₁, e₂⟩ := hsee x.1 (edgeTime x.2) (hbox x hx)
        have := S.inward _ (hmap x.1 (edgeTime x.2) (hbox x hx)) (e₁.trans h0') c hc
        rw [e₂] at this
        show 0 < fibreDeriv S.height (x.1, TopologicalSimplex.map _ x.2) _
        rw [hs]
        exact this }
  have hH : ∀ i : Fin 2, H.grid.reindex (fun _ ↦ OrderHom.id)
      (SimplexCategory.δ i : ⦋0⦌ ⟶ ⦋1⦌) = S.grid := fun i ↦ by
    show (S.grid.reindex _ _).reindex _ _ = _
    rw [IntervalGrid.reindex_reindex, Subsingleton.elim (SimplexCategory.δ i ≫ _) (𝟙 _)]
    exact S.grid.reindex_id
  refine ⟨_, π₀_mk_eq_end S H (hH 1) fun t ht ↦ ⟨?_, ?_⟩, hH 0, fun x ↦ ⟨?_, ?_⟩⟩
  · show S.height (t, _) = _
    rw [hs]
  · show S.frame (g (t, edgeTime _), default) = _
    rw [edgeTime_δ_one]
    simp [hg₀]
  · show S.height (x.1, _) = _
    rw [hs]
  · show S.frame (g (x.1, edgeTime _), default) = _
    rw [edgeTime_δ_zero]
    rfl

end HigherFusion.Sheets
