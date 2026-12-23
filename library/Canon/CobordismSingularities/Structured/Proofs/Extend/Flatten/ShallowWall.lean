import Canon.CobordismSingularities.Structured.Proofs.Extend.Flatten.DeepFamily
import Canon.CobordismSingularities.Structured.Proofs.Extend.Flatten.Strata

/-!
# The shallower walls after a step of flattening

For `i < i₀` the stratum `i + 1` is pushed, and the identification of its wall is read at the
pushed vector of the stratum, keeping the coordinate and component of this vector.

## Main definitions

* `CobordismSingularities.Extend.shallowFun c W d ι`: the new identification.

## Main results

* `CobordismSingularities.Extend.mem_shallowSource_iff`: where it is defined.
* `CobordismSingularities.Extend.shallowWall_eq`: the new wall is its graph.
* `CobordismSingularities.Extend.isWallMap_shallowWall`: it is an identification of the wall.
-/

open Bundle Function HigherBord Set
open scoped ContDiff

noncomputable section

namespace CobordismSingularities.Extend

variable {n k m l : ℕ}

/-- A sequence is determined by an update at a coordinate and its value there. -/
theorem eq_of_update_eq {c : ℕ} {x x' : ℕ → ℝ} {a a' : ℝ} (h : update x c a = update x' c a')
    (h' : x c = x' c) : x = x' :=
  funext fun q => by
    rcases eq_or_ne q c with rfl | hq
    · exact h'
    · simpa [hq] using congrFun h q

/-- The identification at the pushed vector of the stratum, with its coordinate and component. -/
def shallowFun (c : ℕ) (W : ℝ) (d : ExtSimplex l → ℝ)
    (ι : FamilyVector n l × PointVector → PointVector) (q : FamilyVector n l × PointVector) :
    PointVector :=
  (update (ι (movePush c W d q.1, q.2)).1 c (q.1.1.1 c),
    update (ι (movePush c W d q.1, q.2)).2 c (q.1.2.1 c))

/-- Pushing a point is continuous. -/
theorem continuous_movePoint_push (c : ℕ) {W : ℝ} {d : ExtSimplex l → ℝ} (hd : IsPushDepth W d) :
    Continuous fun y : TotalInf n l => setPt c (push W (d y.2.2) (y.1 c)) y :=
  (continuous_fst.update c ((continuous_push W).comp
    ((hd.continuous.comp (continuous_snd.comp continuous_snd)).prodMk
      ((continuous_apply c).comp continuous_fst)))).prodMk continuous_snd

/-- Pushing a point and vector is continuous. -/
theorem continuous_movePush (c : ℕ) {W : ℝ} {d : ExtSimplex l → ℝ} (hd : IsPushDepth W d) :
    Continuous (movePush (n := n) c W d) :=
  ((continuous_movePoint_push c hd).comp continuous_fst).prodMk
    (((continuous_fst.comp continuous_snd).update c (((continuous_pushRate W).comp
      ((hd.continuous.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))).prodMk
        ((continuous_apply c).comp (continuous_fst.comp continuous_fst)))).mul
        ((continuous_apply c).comp (continuous_fst.comp continuous_snd)))).prodMk
      (continuous_snd.comp continuous_snd))

variable {X : SingularityShape n k} {K : Fin n → ℕ} {p : X.toStructured.Tuple m K l}
  {β : Fin m} {i₀ i : Fin k} {A W : ℝ} {d : ExtSimplex l → ℝ}
  (h : IsCorrectable p i₀ A W d) (hi : i < i₀) (j : Fin ((i : ℕ) + 1))

include h hi in
/-- **The domain of a shallower wall after the step.** -/
theorem mem_shallowSource_iff {q : FamilyVector n l × PointVector} :
    q ∈ X.toStructured.wallDomain i j (flatStrata p i₀ A W d i.succ β) ↔
      0 ≤ q.1.1.1 (radialCoord k i₀) ∧
        (movePush (radialCoord k i₀) W d q.1, q.2) ∈ wallSource p i j β := by
  constructor
  · rintro ⟨zS, hS, zE, hE, hx, rfl⟩
    obtain ⟨h0, z', hz', he⟩ := (mem_image_fst_flatStrata h
      (j := ⟨(i : ℕ) + 1, Nat.succ_lt_succ hi⟩) (y := zS.1)).1 ⟨zS, hS, rfl⟩
    have hlab := proj_eq_flatStrata h (j := ⟨(i : ℕ) + 1, Nat.succ_lt_succ hi⟩) hS hz'
      (congrArg Prod.fst he.symm)
    exact ⟨h0, z', hz', zE, hE, hx.trans hlab, Prod.ext he.symm rfl⟩
  · rintro ⟨h0, z', hz', zE, hE, hx, he⟩
    obtain ⟨he1, he2⟩ := Prod.ext_iff.1 he
    obtain ⟨zS, hS, hzS⟩ := (mem_image_fst_flatStrata h
      (j := ⟨(i : ℕ) + 1, Nat.succ_lt_succ hi⟩) (y := q.1)).2 ⟨h0, z', hz', he1.symm⟩
    have hlab := proj_eq_flatStrata h (j := ⟨(i : ℕ) + 1, Nat.succ_lt_succ hi⟩) hS hz'
      (by rw [hzS]; exact congrArg Prod.fst he1)
    exact ⟨zS, hS, zE, hE, hx.trans hlab.symm, Prod.ext hzS.symm he2⟩

include hi in
/-- The new identification lies over the old one. -/
theorem pushPair_shallowFun {q : FamilyVector n l × PointVector}
    (hq : (movePush (radialCoord k i₀) W d q.1, q.2) ∈ wallSource p i j β) :
    pushPair (radialCoord k i₀) W (d q.1.1.2.2)
        (shallowFun (radialCoord k i₀) W d (wallFun p i j β) q) =
      wallFun p i j β (movePush (radialCoord k i₀) W d q.1, q.2) := by
  obtain ⟨h1, h2, -, -⟩ := wallFun_proj hq
  have hc := radialCoord_mem_stratumCoords (k := k) (show (i : ℕ) < i₀ from hi) i₀.isLt
  have e1 := congrFun h1 (radialCoord k i₀)
  have e2 := congrFun h2 (radialCoord k i₀)
  rw [indicator_of_mem hc] at e1 e2
  refine Prod.ext ?_ ?_ <;> simp only [pushPair, shallowFun, update_self, update_idem] <;>
    refine update_eq_iff.2 ⟨?_, fun _ _ => rfl⟩
  · rw [e1]
    simp [movePush]
  · rw [e2]
    simp [movePush]

include h hi in
/-- **The new wall is the graph of the new identification.** -/
theorem shallowWall_eq :
    shallowWall (radialCoord k i₀) W d (p.walls i j β) =
      (fun q => (q, shallowFun (radialCoord k i₀) W d (wallFun p i j β) q)) ''
        X.toStructured.wallDomain i j (flatStrata p i₀ A W d i.succ β) := by
  ext ⟨q, y⟩
  constructor
  · rintro ⟨h0, hold, h1, h2⟩
    obtain ⟨hq, hval⟩ := mem_walls_iff.1 hold
    refine ⟨q, (mem_shallowSource_iff h hi j).2 ⟨h0, hq⟩, Prod.ext rfl ?_⟩
    refine eq_of_pushPair_eq h.depth.pos (h.depth.mem q.1.1.2.2).1
      ((pushPair_shallowFun hi j hq).trans hval) ?_
    simp only [shallowFun, update_self]
    exact h1.symm
  · rintro ⟨q', hq', he⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
    obtain ⟨h0, hq⟩ := (mem_shallowSource_iff h hi j).1 hq'
    exact ⟨h0, mem_walls_iff.2 ⟨hq, (pushPair_shallowFun hi j hq).symm⟩, update_self ..,
      update_self ..⟩

include h hi in
/-- **A shallower wall after the push is an identification of the wall.** -/
theorem isWallMap_shallowWall :
    IsWallMap k i (X.toStructured.wallDomain i j (flatStrata p i₀ A W d i.succ β))
      (shallowWall (radialCoord k i₀) W d (p.walls i j β)) := by
  have hd := h.depth
  set D' := X.toStructured.wallDomain i j (flatStrata p i₀ A W d i.succ β)
  have hold : ∀ q ∈ D', (movePush (radialCoord k i₀) W d q.1, q.2) ∈ wallSource p i j β :=
    fun q hq => ((mem_shallowSource_iff h hi j).1 hq).2
  have hc := radialCoord_mem_stratumCoords (k := k) (show (i : ℕ) < i₀ from hi) i₀.isLt
  have hne : radialCoord k i₀ ≠ radialCoord k i := fun he =>
    _root_.CobordismSingularities.radialCoord_notMem_stratumCoords i.isLt (Nat.lt_succ_self _)
      (he ▸ hc)
  refine ⟨shallowFun (radialCoord k i₀) W d (wallFun p i j β), shallowWall_eq h hi j, ?_, ?_, ?_,
    ?_, ?_, fun q₀ hq₀ => ?_⟩
  · have hy : ContinuousOn (fun q => wallFun p i j β (movePush (radialCoord k i₀) W d q.1, q.2))
        D' := continuousOn_wallFun.comp
      (((continuous_movePush _ hd).comp continuous_fst).prodMk continuous_snd).continuousOn hold
    intro q hq
    refine ContinuousWithinAt.prodMk
      ((continuous_fst.continuousAt.comp_continuousWithinAt (hy q hq)).update _
        ((continuous_apply _).comp (continuous_fst.comp
          (continuous_fst.comp continuous_fst))).continuousWithinAt) ?_
    exact (continuous_snd.continuousAt.comp_continuousWithinAt (hy q hq)).update _
      ((continuous_apply _).comp (continuous_fst.comp
        (continuous_snd.comp continuous_fst))).continuousWithinAt
  · intro q hq q' hq' he
    have he1 : shallowFun (radialCoord k i₀) W d (wallFun p i j β) q =
        shallowFun (radialCoord k i₀) W d (wallFun p i j β) q' := congrArg Prod.fst he
    have het : q.1.1.2 = q'.1.1.2 := congrArg (fun x => x.2.1) he
    have hev : q.1.2.2 = q'.1.2.2 := congrArg (fun x => x.2.2) he
    have h1 := pushPair_shallowFun hi j (hold q hq)
    rw [he1, het] at h1
    have hwall : wallImage p i j β (movePush (radialCoord k i₀) W d q.1, q.2) =
        wallImage p i j β (movePush (radialCoord k i₀) W d q'.1, q'.2) := by
      unfold wallImage
      rw [show wallFun p i j β (movePush (radialCoord k i₀) W d q.1, q.2) =
        wallFun p i j β (movePush (radialCoord k i₀) W d q'.1, q'.2) from
          h1.symm.trans (pushPair_shallowFun hi j (hold q' hq'))]
      exact Prod.ext (Prod.ext rfl het) (Prod.ext rfl hev)
    have hps := injOn_wallImage (hold q hq) (hold q' hq') hwall
    have hc1 := congrArg (fun u : PointVector => u.1 (radialCoord k i₀)) he1
    have hc2 := congrArg (fun u : PointVector => u.2 (radialCoord k i₀)) he1
    simp only [shallowFun, update_self] at hc1 hc2
    refine Prod.ext ?_ (congrArg Prod.snd hps :)
    exact Prod.ext (Prod.ext
        (eq_of_update_eq (congrArg (fun x => x.1.1.1) hps :) hc1) het)
      (Prod.ext (eq_of_update_eq (congrArg (fun x => x.1.2.1) hps :) hc2) hev)
  · intro q hq
    obtain ⟨p1, p2, p3, p4⟩ := wallFun_proj (hold q hq)
    refine ⟨funext fun c => ?_, funext fun c => ?_, ?_, ?_⟩
    · have hc' := congrFun p1 c
      rcases eq_or_ne c (radialCoord k i₀) with rfl | hcn
      · simp [shallowFun, indicator_of_mem hc]
      · by_cases hs : c ∈ stratumCoords k ((i : ℕ) + 1) <;>
          simpa [shallowFun, hs, hcn, movePush, setPt] using hc'
    · have hc' := congrFun p2 c
      rcases eq_or_ne c (radialCoord k i₀) with rfl | hcn
      · simp [shallowFun, indicator_of_mem hc]
      · by_cases hs : c ∈ stratumCoords k ((i : ℕ) + 1) <;>
          simpa [shallowFun, hs, hcn, movePush] using hc'
    · simpa [shallowFun, update_of_ne hne.symm] using p3
    · simpa [shallowFun, update_of_ne hne.symm] using p4
  · intro q hq q' hq' h1 h2
    simp only [shallowFun, h1, wallFun_fst_eq (hold q hq) (hold q' hq')
      (by simp [movePush, h1]) h2]
  · intro s e
    obtain ⟨L, hL⟩ := (p.2.2.2.1 i j β).choose_spec.2.2.2.2.2.1
      (setPt (radialCoord k i₀) (push W (d s.2.2) (s.1 (radialCoord k i₀))) s) e
    change ∀ q ∈ wallSource p i j β, q.1.1 = _ → q.2.1 = e →
      (wallFun p i j β q).2 = L (q.1.2, q.2.2) at hL
    let Φ : ((ℕ → ℝ) × (Fin n → ℝ)) × (ℕ → ℝ) →ₗ[ℝ] ((ℕ → ℝ) × (Fin n → ℝ)) × (ℕ → ℝ) :=
      { toFun := fun v => ((update v.1.1 (radialCoord k i₀)
          (pushRate W (d s.2.2) (s.1 (radialCoord k i₀)) * v.1.1 (radialCoord k i₀)), v.1.2), v.2)
        map_add' := fun v w => Prod.ext (Prod.ext (funext fun c => by
          rcases eq_or_ne c (radialCoord k i₀) with rfl | hc <;> simp [mul_add, *]) rfl) rfl
        map_smul' := fun a v => Prod.ext (Prod.ext (funext fun c => by
          rcases eq_or_ne c (radialCoord k i₀) with rfl | hc <;> simp [mul_left_comm, *]) rfl) rfl }
    let Θ : ((ℕ → ℝ) × (((ℕ → ℝ) × (Fin n → ℝ)) × (ℕ → ℝ))) →ₗ[ℝ] (ℕ → ℝ) :=
      { toFun := fun v => update v.1 (radialCoord k i₀) (v.2.1.1 (radialCoord k i₀))
        map_add' := fun v w => funext fun c => by
          rcases eq_or_ne c (radialCoord k i₀) with rfl | hc <;> simp [*]
        map_smul' := fun a v => funext fun c => by
          rcases eq_or_ne c (radialCoord k i₀) with rfl | hc <;> simp [*] }
    refine ⟨Θ.comp ((L.comp Φ).prod LinearMap.id), fun q hq h1 h2 => ?_⟩
    simp only [shallowFun, hL _ (hold q hq) (by simp [movePush, h1]) h2]
    simp [Θ, Φ, movePush, h1]
  · obtain ⟨U, hU, hqU, r, r₁', Ψ, hΨ, hr₁⟩ :=
      (p.2.2.2.1 i j β).choose_spec.2.2.2.2.2.2 _ (hold q₀ hq₀)
    obtain ⟨r', hr', hcr'⟩ : ∃ r', r₁' ≤ r' ∧ radialCoord k i₀ < r' :=
      ⟨max r₁' (radialCoord k i₀ + 1), le_max_left .., Nat.lt_of_succ_le (le_max_right ..)⟩
    obtain ⟨Ψ', hΨ', hpad⟩ := exists_family_ge hΨ le_rfl hr'
    let g : TotalInf n l → TotalInf n l := fun s =>
      setPt (radialCoord k i₀) (push W (d s.2.2) (s.1 (radialCoord k i₀))) s
    let c : Fin r' := ⟨radialCoord k i₀, hcr'⟩
    have hG : ContDiff ℝ ∞ (fun x : (Fin r → ℝ) × ℝ => x.1) := contDiff_fst
    have hF : ContDiff ℝ ∞ (fun x : ((Fin r → ℝ) × (Fin r' → ℝ)) × ℝ => update x.1.2 c x.2) :=
      contDiff_update_apply (contDiff_snd.comp contDiff_fst) contDiff_snd c
    refine ⟨g ⁻¹' U, hU.preimage (continuous_movePoint_push _ hd), hqU, r, r',
      fun s e => update (Ψ' (g s) e) c (s.1 (radialCoord k i₀)),
      isSmoothFamily_pre_post (hΨ'.comp_param (continuous_movePoint_push _ hd).continuousOn
        fun _ hs => hs) ((continuous_apply _).comp continuous_fst).continuousOn hG hF,
      fun q hq hqU' hzero => ?_⟩
    have hmv : (movePush (radialCoord k i₀) W d q.1).2 = 0 := by simp [movePush, hzero]
    obtain ⟨e₀, u₀, h1, h2⟩ := hr₁ _ (hold q hq) hqU' hmv
    obtain ⟨e, u, g1, g2⟩ := hpad (g q.1.1) hqU' e₀ u₀
    refine ⟨e, u, h1.trans g1, ?_⟩
    have hval : wallFun p i j β (movePush (radialCoord k i₀) W d q.1, q.2) =
        (extendZero r' (Ψ' (g q.1.1) e), extendZero r' (fderiv ℝ (Ψ' (g q.1.1)) e u)) :=
      h2.trans g2
    have hdiff := ((hΨ'.1 _ hqU').differentiable (by simp) e)
    have hd' : fderiv ℝ (fun x => update (Ψ' (g q.1.1) x) c (q.1.1.1 (radialCoord k i₀))) e u =
        update (fderiv ℝ (Ψ' (g q.1.1)) e u) c 0 := by
      refine fderiv_apply_eq_of_hasDerivAt_line ((contDiff_update_apply (hΨ'.1 _ hqU')
        contDiff_const c).differentiable (by simp) e) ?_
      exact hasDerivAt_update_apply (hdiff.hasFDerivAt.hasLineDerivAt u)
        (hasDerivAt_const 0 _) c
    show _ = (extendZero r' (update (Ψ' (g q.1.1) e) c _), extendZero r' (fderiv ℝ _ e u))
    rw [hd', extendZero_update_fin, extendZero_update_fin, shallowFun, hval,
      show q.1.2.1 = 0 from congrArg Prod.fst hzero]
    rfl

end CobordismSingularities.Extend
