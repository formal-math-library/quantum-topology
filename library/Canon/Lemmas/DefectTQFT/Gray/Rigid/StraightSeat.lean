import Canon.Lemmas.DefectTQFT.Gray.Rigid.SquareExtend
import Canon.Lemmas.DefectTQFT.Gray.Rigid.StraightPicture

/-!
# Symmetries of the boundary of a straight picture

A symmetry of the boundary of the cube that sends lines along the first axis to such lines on the
top and on the two facets of the middle coordinate, and keeps the strata of parallel surfaces,
differs on the bottom from such a map on every facet by a homeomorphism that is isotopic to the
identity along the surfaces. A bordism pictured in parallel surfaces with its end turned by it is
pictured with the end itself.

## Main results

* `DefectTQFT.IsLineTrack.symm`, `DefectTQFT.IsLineTrack.motion_compare_ends`.
* `DefectTQFT.SurfaceWord.exists_bottomTrack`.
* `DefectTQFT.Prebordism.IsPictured.of_straightSeat`.
-/

open Set

noncomputable section

universe u

namespace DefectTQFT

/-- The inverse of a track is a track of the inverse map. -/
theorem IsLineTrack.symm {g g' : ℝ × ℝ → ℝ × ℝ} {C : Set ℝ} {a b : ℝ}
    {T : ((ℝ × ℝ) × ℝ) ≃ₜ ((ℝ × ℝ) × ℝ)} (hT : IsLineTrack g C a b T)
    (h : ∀ p, g (g' p) = p) : IsLineTrack g' C a b T.symm where
  isPiecewiseAffine := hT.isPiecewiseAffine_symm
  isPiecewiseAffine_symm := hT.isPiecewiseAffine
  time := hT.time_symm
  start p s hs := T.symm_apply_eq.2 (hT.start p s hs).symm
  stop p s hs := T.symm_apply_eq.2 (by rw [hT.stop _ s hs, h])
  outside p hp s := T.symm_apply_eq.2 (hT.outside p hp s).symm
  lines c hc y s := by
    refine (hT.apply_fst_eq_iff hc _ s).1 ?_
    rw [show ((T.symm ((c, y), s)).1, s) = T.symm ((c, y), s) from
      Prod.ext rfl (hT.time_symm ((c, y), s)).symm, T.apply_symm_apply]

namespace IsLineTrack

variable {g : ℝ × ℝ → ℝ × ℝ} {C : Set ℝ} {a b : ℝ} {T : ((ℝ × ℝ) × ℝ) ≃ₜ ((ℝ × ℝ) × ℝ)}
  {τ : ℝ → ℝ}

/-- A motion along lines through both ends of the interval keeps the side of each coordinate
with respect to both ends. -/
theorem motion_compare_ends (hT : IsLineTrack g C a b T) (hτ : IsPiecewiseAffine τ)
    (hC : {0, 1} ⊆ C) (q : Fin 3 → ℝ) (i : Fin 3) {v : ℝ} (hv : v = 0 ∨ v = 1) :
    (hT.motion hτ q i < v ↔ q i < v) ∧ (v < hT.motion hτ q i ↔ v < q i) := by
  have hz : hT.motion hτ q 2 = q 2 := by
    show motionMap T τ q 2 = q 2
    simp [motionMap]
  fin_cases i
  · exact hT.motion_compare hτ (hC (by simpa using hv)) q
  · show (hT.motion hτ q 1 < v ↔ q 1 < v) ∧ (v < hT.motion hτ q 1 ↔ v < q 1)
    by_cases hq : q 1 ∈ Ioo (0 : ℝ) 1
    · have hq' : hT.motion hτ q 1 ∈ Ioo (0 : ℝ) 1 := by
        by_contra hn
        have h := hT.motion_outside hτ (q := hT.motion hτ q) (.inr hn)
        rw [(hT.motion hτ).injective h] at hn
        exact hn hq
      rcases hv with rfl | rfl
      · exact ⟨iff_of_false hq'.1.not_gt hq.1.not_gt, iff_of_true hq'.1 hq.1⟩
      · exact ⟨iff_of_true hq'.2 hq.2, iff_of_false hq'.2.not_gt hq.2.not_gt⟩
    · rw [hT.motion_outside hτ (.inr hq)]
      exact ⟨Iff.rfl, Iff.rfl⟩
  · show (hT.motion hτ q 2 < v ↔ q 2 < v) ∧ (v < hT.motion hτ q 2 ↔ v < q 2)
    simp only [hz, and_self]

/-- Such a motion keeps the cube. -/
theorem motion_mem_cube_iff (hT : IsLineTrack g C a b T) (hτ : IsPiecewiseAffine τ)
    (hC : {0, 1} ⊆ C) (q : Fin 3 → ℝ) :
    (∀ i, hT.motion hτ q i ∈ Icc (0 : ℝ) 1) ↔ ∀ i, q i ∈ Icc (0 : ℝ) 1 := by
  refine forall_congr' fun i => ?_
  simp only [mem_Icc, ← not_lt, (hT.motion_compare_ends hτ hC q i (.inl rfl)).1,
    (hT.motion_compare_ends hτ hC q i (.inr rfl)).2]

/-- Such a motion keeps every facet of the cube. -/
theorem motion_mem_cubeFacet_iff (hT : IsLineTrack g C a b T) (hτ : IsPiecewiseAffine τ)
    (hC : {0, 1} ⊆ C) (r : Fin 3 × Bool) (q : Fin 3 → ℝ) :
    hT.motion hτ q ∈ cubeFacet r ↔ q ∈ cubeFacet r := by
  have hI : ∀ z : Fin 3 → ℝ, z ∈ Icc (0 : Fin 3 → ℝ) 1 ↔ ∀ i, z i ∈ Icc (0 : ℝ) 1 := fun z =>
    ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩
  simp only [cubeFacet, mem_inter_iff, mem_ofPred_eq, hI, hT.motion_mem_cube_iff hτ hC]
  refine and_congr_right fun _ => ?_
  obtain ⟨h, h'⟩ := hT.motion_compare_ends hτ hC q r.1 (v := if r.2 then 1 else 0)
    (by cases r.2 <;> simp)
  rw [le_antisymm_iff, le_antisymm_iff (a := q r.1), ← not_lt, ← not_lt, ← not_lt, ← not_lt, h, h']

end IsLineTrack

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : A.data.D3}
  (f : SurfaceWord A.data a b)

namespace SurfaceWord

/-- A stratum kept is a surface kept. -/
theorem mem_levels_of_stratum_eq {x x' : ℝ} (h : (f.drawing x').stratum = (f.drawing x).stratum)
    (hx : x ∈ levels f) : x' ∈ levels f := by
  rcases drawing_cases f x' with ⟨-, u, hu⟩ | ⟨h', -⟩
  · rcases drawing_cases f x with ⟨h', -⟩ | ⟨-, w, hw⟩
    · exact absurd hx h'
    · rw [← hu, ← hw] at h
      exact absurd (congrArg Sigma.fst h) (by simp [Mark.stratum])
  · exact h'

/-- An injective map of the interval that fixes the ends and keeps the strata fixes every level. -/
theorem apply_eq_of_injOn {u : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 1)) (hi : InjOn u (Icc 0 1))
    (h0 : u 0 = 0) (h1 : u 1 = 1)
    (h : ∀ x ∈ Icc (0 : ℝ) 1, (f.drawing (u x)).stratum = (f.drawing x).stratum) {c : ℝ}
    (hc : c ∈ levels f) : u c = c := by
  obtain ⟨hm, -⟩ := strictMono_extend_of_injOn hu hi h0 h1
  have hin : ∀ c ∈ levels f, c ∈ Icc (0 : ℝ) 1 := fun c hc =>
    Ioo_subset_Icc_self (levels_subset f hc)
  have := eq_self_of_mapsTo_finite hm (S := (levels f : Set ℝ)) (levels f).finite_toSet
    (fun x hx => by
      simp only [(hin x hx).1, (hin x hx).2, min_eq_right, max_eq_right, sub_self, add_zero]
      exact mem_levels_of_stratum_eq f (h x (hin x hx)) hx) hc
  simpa [(hin c hc).1, (hin c hc).2] using this

/-- A map of the square that keeps its edges and the strata of parallel surfaces is, up to a map
keeping the middle coordinate, the end of a track that keeps the surfaces. -/
theorem exists_bottomTrack {F F' : ℝ × ℝ → ℝ × ℝ}
    (hF : IsPiecewiseAffineOn (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) F)
    (hF' : IsPiecewiseAffineOn (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) F')
    (hm : MapsTo F (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hm' : MapsTo F' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (h₁ : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, F' (F p) = p)
    (h₂ : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, F (F' p) = p)
    (hy : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ v : ℝ, v = 0 ∨ v = 1 →
      (p.1 = v → (F p).1 = v) ∧ (p.2 = v → (F p).2 = v))
    (hstr : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      (f.drawing (F p).1).stratum = (f.drawing p.1).stratum) :
    ∃ (G : ℝ × ℝ → ℝ × ℝ) (T : ((ℝ × ℝ) × ℝ) ≃ₜ ((ℝ × ℝ) × ℝ)),
      IsLineTrack G (↑(levels f) ∪ {0, 1}) (-1) 2 T ∧
      ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, (G (F p)).2 = p.2 := by
  set Q := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  have hinj : InjOn F Q := fun p hp q hq e => by rw [← h₁ p hp, e, h₁ q hq]
  have hlev : ∀ c ∈ levels f, ∀ v : ℝ, v = 0 ∨ v = 1 → (F (c, v)).1 = c := by
    intro c hc v hv
    have e01 : v ∈ Icc (0 : ℝ) 1 := by rcases hv with rfl | rfl <;> simp
    exact apply_eq_of_injOn f (u := fun x => (F (x, v)).1)
      (continuous_fst.comp_continuousOn (hF.continuousOn.comp
        (continuous_id.prodMk continuous_const).continuousOn fun x hx => ⟨hx, e01⟩))
      (fun x hx y hy' e => congrArg Prod.fst (hinj (show (x, v) ∈ Q from ⟨hx, e01⟩)
        (show (y, v) ∈ Q from ⟨hy', e01⟩) (Prod.ext e
          (((hy _ ⟨hx, e01⟩ v hv).2 rfl).trans ((hy _ ⟨hy', e01⟩ v hv).2 rfl).symm))))
      ((hy (0, v) ⟨left_mem_Icc.2 zero_le_one, e01⟩ 0 (.inl rfl)).1 rfl)
      ((hy (1, v) ⟨right_mem_Icc.2 zero_le_one, e01⟩ 1 (.inr rfl)).1 rfl)
      (fun x hx => hstr (x, v) ⟨hx, e01⟩) hc
  obtain ⟨P, g, band, U, hP2, hPlev, hPmono, hg, hg', hgfix, hU, hband1, hfac⟩ :=
    exists_edgeCorrection hF hF' hm hm' h₁ h₂ hy (levels_subset f) hlev
  -- the middle factor keeps the surfaces
  have hPedge : ∀ v : ℝ, v = 0 ∨ v = 1 → ∀ y ∈ Icc (0 : ℝ) 1, (P (v, y)).1 = v := by
    intro v hv y hy'
    have hp : (v, y) ∈ Q := ⟨by rcases hv with rfl | rfl <;> simp, hy'⟩
    have hx : (g (P (v, y))).1 = v := by
      rw [← hband1, hfac _ hp]
      exact (hy _ hp v hv).1 rfl
    have hfx := hgfix (g (P (v, y))) (.inl (by rw [hx]; rcases hv with rfl | rfl <;> simp))
    rw [g.injective hfx] at hx
    exact hx
  have hgstr : ∀ p : ℝ × ℝ, p.1 ∈ Icc 0 1 → p.2 ∈ Icc 0 1 →
      (f.drawing (g p).1).stratum = (f.drawing p.1).stratum := by
    intro p hp1 hp2
    obtain ⟨q, rfl⟩ := P.surjective p
    rw [hP2] at hp2
    have h0 := hPedge 0 (.inl rfl) q.2 hp2
    have h1 := hPedge 1 (.inr rfl) q.2 hp2
    have hm := hPmono q.2
    have hqQ : q ∈ Q := by
      refine ⟨⟨hm.le_iff_le.1 ?_, hm.le_iff_le.1 ?_⟩, hp2⟩
      · exact h0.trans_le hp1.1
      · exact hp1.2.trans_eq h1.symm
    have h := hstr q hqQ
    rw [← hfac q hqQ, hband1] at h
    rw [h]
    refine congrArg Mark.stratum (drawing_eq_of_compare f fun c hc => ?_)
    have e : (P (c, q.2)).1 = c := congrArg Prod.fst (hPlev c hc q.2)
    exact ⟨(hm.lt_iff_lt.symm.trans (iff_of_eq (congrArg (_ < ·) e))),
      (hm.lt_iff_lt.symm.trans (iff_of_eq (congrArg (· < _) e)))⟩
  obtain ⟨T₀, hT₀⟩ := exists_lineTrack (levels f) (levels_subset f) g hg hg' hgfix
    fun x hx => apply_fst_eq_of_stratum_eq f hgfix hgstr hx
  have hT₁ := (hT₀.mono (C' := ↑(levels f) ∪ {0, 1}) (a' := -1) (b' := 2) (by norm_num)
    (by norm_num) fun c hc => hc.imp (fun h => h) (by rintro (rfl | rfl) <;> simp)).trans hU
  refine ⟨_, _, hT₁.symm (g' := fun p => g.symm (band.symm p)) fun p => by simp, fun p hp => ?_⟩
  simp only [← hfac p hp, Homeomorph.symm_apply_apply, hP2]

end SurfaceWord

variable {M N : DefectObj D} {W : Prebordism M N}

/-- A bordism pictured in parallel surfaces with its outgoing end turned by a symmetry of the
boundary, which keeps lines along the first axis on the top and on the two facets of the middle
coordinate, is pictured with the end itself. -/
theorem Prebordism.IsPictured.of_straightSeat {ρ : M.complex.Space → Fin 3 → ℝ}
    {σ : N.complex.Space → Fin 3 → ℝ} {κ κ' : (Fin 3 → ℝ) → Fin 3 → ℝ} {δ : ℝ}
    (hW : W.IsPictured {q | ∀ i, q i ∈ Icc (0 : ℝ) 1} (fun q => f.drawing (q 0)) ρ
      fun x => κ (σ x))
    (hκ : ∀ π, FacetPair π κ κ')
    (hlines : ∀ k : Fin 2 × Bool, k ≠ (1, false) → ∀ p ∈ cubeFacet (k.1.succ, k.2),
      ∀ p' ∈ cubeFacet (k.1.succ, k.2),
        (∀ j, j ≠ 0 → p' j = p j) → ∀ j, j ≠ 0 → κ p' j = κ p j)
    (hkeep : ∀ p ∈ cubeFrontier (Fin 3),
      (f.drawing (κ p 0)).stratum = (f.drawing (p 0)).stratum)
    (hν : IsSphereDiagram δ fun q => f.drawing (q 0)) (h0 : 0 < δ) (h1 : δ ≤ 1 / 4)
    (hσ : ∀ x, σ x ∈ cubeFrontier (Fin 3))
    (hρ : ∀ x, (∀ i, ρ x i ∈ Icc (0 : ℝ) 1) ∧ δ ≤ cubeDepth (ρ x)) :
    W.IsPictured {q | ∀ i, q i ∈ Icc (0 : ℝ) 1} (fun q => f.drawing (q 0)) ρ σ := by
  -- the symmetry on the bottom
  let bot : ℝ × ℝ → Fin 3 → ℝ := fun p => ![p.1, p.2, 0]
  let π : Fin 3 × Bool := ((2 : Fin 3), false)
  have pbot : IsPiecewiseAffine bot := IsPiecewiseAffine.pi fun i => by
    fin_cases i
    exacts [IsPiecewiseAffine.fst, IsPiecewiseAffine.snd, IsPiecewiseAffine.const 0]
  let flat : (Fin 3 → ℝ) → ℝ × ℝ := fun q => (q 0, q 1)
  have pflat : IsPiecewiseAffine flat :=
    (IsPiecewiseAffine.id.apply 0).prodMk (IsPiecewiseAffine.id.apply 1)
  have mbot : ∀ {p}, p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 → bot p ∈ cubeFacet π := fun {p} hp => by
    refine ⟨⟨fun i => ?_, fun i => ?_⟩, by simp [π, bot]⟩ <;>
      fin_cases i <;> simp [bot, hp.1.1, hp.1.2, hp.2.1, hp.2.2]
  have mflat : ∀ {q}, q ∈ cubeFacet π →
      flat q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧ bot (flat q) = q := fun {q} hq => by
    refine ⟨⟨⟨hq.1.1 0, hq.1.2 0⟩, hq.1.1 1, hq.1.2 1⟩, funext fun i => ?_⟩
    have := hq.2
    fin_cases i <;> simp_all [π, bot, flat]
  have hfb : ∀ p, flat (bot p) = p := fun p => by simp [flat, bot]
  have hbF : ∀ {p}, p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 → bot (flat (κ (bot p))) = κ (bot p) :=
    fun hp => (mflat ((hκ π).map_mem π ⟨mbot hp, mbot hp⟩)).2
  have hbF' : ∀ {p}, p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 → bot (flat (κ' (bot p))) = κ' (bot p) :=
    fun hp => (mflat ((hκ π).inv_mem π ⟨mbot hp, mbot hp⟩)).2
  obtain ⟨G, T, hT, hG⟩ := SurfaceWord.exists_bottomTrack f
    (F := fun p => flat (κ (bot p))) (F' := fun p => flat (κ' (bot p)))
    ((pflat.piecewiseAffineOn univ).comp
      ((hκ π).pa_map.comp (pbot.piecewiseAffineOn _) fun p hp => mbot hp) fun _ _ => trivial)
    ((pflat.piecewiseAffineOn univ).comp
      ((hκ π).pa_inv.comp (pbot.piecewiseAffineOn _) fun p hp => mbot hp) fun _ _ => trivial)
    (fun p hp => (mflat ((hκ π).map_mem π ⟨mbot hp, mbot hp⟩)).1)
    (fun p hp => (mflat ((hκ π).inv_mem π ⟨mbot hp, mbot hp⟩)).1)
    (fun p hp => by simp only [hbF hp, (hκ π).inv_map _ (mbot hp), hfb])
    (fun p hp => by simp only [hbF' hp, (hκ π).map_inv _ (mbot hp), hfb])
    (fun p hp v hv => by
      have key : ∀ (i : Fin 3) (c : Bool), bot p i = (if c then 1 else 0) →
          κ (bot p) i = if c then 1 else 0 := fun i c e =>
        ((hκ π).map_mem (i, c) ⟨mbot hp, (mbot hp).1, e⟩).2
      rcases hv with rfl | rfl
      exacts [⟨fun e => by simpa using key 0 false (by simpa [bot] using e),
        fun e => by simpa using key 1 false (by simpa [bot] using e)⟩,
        ⟨fun e => by simpa using key 0 true (by simpa [bot] using e),
        fun e => by simpa using key 1 true (by simpa [bot] using e)⟩])
    (fun p hp => hkeep (bot p) (mem_iUnion.2 ⟨π, mbot hp⟩))
  -- it is pushed in a thin collar
  let τ : ℝ → ℝ := fun z => 1 - δ⁻¹ * z
  have hτ : IsPiecewiseAffine τ := (IsPiecewiseAffine.const 1).sub
    (IsPiecewiseAffine.const_mul IsPiecewiseAffine.id δ⁻¹)
  have hC01 : ({0, 1} : Set ℝ) ⊆ ↑f.levels ∪ {0, 1} := subset_union_right
  have still : ∀ q : Fin 3 → ℝ, δ ≤ q 2 → hT.motion hτ q = q := fun q hq =>
    hT.motion_of_nonpos hτ (by
      simp only [τ, sub_nonpos]
      rwa [← div_eq_inv_mul, one_le_div h0])
  set X : Set (Fin 3 → ℝ) := {q | ∀ i, q i ∈ Icc (0 : ℝ) 1}
  have inX : ∀ q, hT.motion hτ q ∈ X ↔ q ∈ X := hT.motion_mem_cube_iff hτ hC01
  have hd : ∀ x x', (∀ c ∈ (↑f.levels ∪ {0, 1} : Set ℝ), (x < c ↔ x' < c) ∧ (c < x ↔ c < x')) →
      f.drawing x = f.drawing x' := fun x x' h =>
    SurfaceWord.drawing_eq_of_compare f fun c hc => h c (.inl hc)
  have hvol := (SurfaceWord.isRegularPicture_straight f X).isTame.isVolume
  have hk := hT.keepsMarks_motion hτ hd (f.levels.finite_toSet.union (toFinite _))
    (fun x => (SurfaceWord.drawing_cases f x).imp (·.2) fun h => ⟨.inl h.1, h.2⟩)
    (X := X) (fun q hq => (inX q).2 hq) hvol
  have himg : hT.motion hτ '' X = X := subset_antisymm (image_subset_iff.2 fun q hq => (inX q).2 hq)
    fun q hq => ⟨(hT.motion hτ).symm q, (inX _).1 (by rwa [Homeomorph.apply_symm_apply]),
      Homeomorph.apply_symm_apply _ _⟩
  have hfacet : ∀ r (q : Fin 3 → ℝ), hT.motion hτ q ∈ cubeFacet r ↔ q ∈ cubeFacet r := fun r q =>
    hT.motion_mem_cubeFacet_iff hτ hC01 r q
  have hfacet' : ∀ r (q : Fin 3 → ℝ), (hT.motion hτ).symm q ∈ cubeFacet r ↔ q ∈ cubeFacet r :=
    fun r q => by rw [← hfacet, Homeomorph.apply_symm_apply]
  -- what is left is a symmetry
  have hpair : ∀ r, FacetPair r (fun p => hT.motion hτ (κ p))
      fun p => κ' ((hT.motion hτ).symm p) := fun r =>
    { pa_map := (hk.isPiecewiseAffine.piecewiseAffineOn univ).comp (hκ r).pa_map fun _ _ => trivial
      pa_inv := (hκ r).pa_inv.comp (hk.isPiecewiseAffine_symm.piecewiseAffineOn _)
        fun q hq => (hfacet' r q).2 hq
      map_mem := fun r' q hq => (hfacet r' _).2 ((hκ r).map_mem r' hq)
      inv_mem := fun r' q hq => (hκ r).inv_mem r' ⟨(hfacet' r q).2 hq.1, (hfacet' r' q).2 hq.2⟩
      inv_map := fun q hq => by simp only [Homeomorph.symm_apply_apply, (hκ r).inv_map q hq]
      map_inv := fun q hq => by
        simp only [(hκ r).map_inv _ ((hfacet' r q).2 hq), Homeomorph.apply_symm_apply] }
  have onBottom : ∀ q ∈ cubeFacet π,
      hT.motion hτ (κ q) 1 = q 1 ∧ hT.motion hτ (κ q) 2 = 0 := fun q hq => by
    obtain ⟨hm, he⟩ := mflat hq
    have h2 : κ q 2 = 0 := ((hκ π).map_mem π ⟨hq, hq⟩).2
    have hv := hG _ hm
    simp only [he] at hv
    have hm1 := hT.motion_of_one_le hτ (q := κ q) (by simp [τ, h2])
    exact ⟨(congrFun hm1 1).trans hv, (congrFun hm1 2).trans h2⟩
  have hsym : IsSphereSymmetry (fun p => hT.motion hτ (κ p))
      fun p => κ' ((hT.motion hτ).symm p) := ⟨hpair, by
    intro k q hq q' hq' hl j hj
    have hκq := (hκ (k.1.succ, k.2)).map_mem _ ⟨hq, hq⟩
    have hκq' := (hκ (k.1.succ, k.2)).map_mem _ ⟨hq', hq'⟩
    by_cases hk' : k = (1, false)
    · subst hk'
      have hq'' : q ∈ cubeFacet π := hq
      have hq''' : q' ∈ cubeFacet π := hq'
      fin_cases j
      · exact absurd rfl hj
      · exact ((onBottom q' hq''').1.trans (hl 1 (by decide))).trans (onBottom q hq'').1.symm
      · exact (onBottom q' hq''').2.trans (onBottom q hq'').2.symm
    · have fixed : ∀ r : Fin 3 → ℝ, r ∈ cubeFacet (k.1.succ, k.2) → hT.motion hτ r = r := by
        intro r hr
        obtain ⟨i, c⟩ := k
        have h2 := hr.2
        fin_cases i
        · exact hT.motion_outside hτ (.inr (by cases c <;> simp_all))
        · cases c
          · exact absurd rfl hk'
          · exact still r (by simp at h2; rw [h2]; linarith)
      simp only [fixed _ hκq, fixed _ hκq']
      exact hlines k hk' q hq q' hq' hl j hj⟩
  refine ((hW.push hk himg hvol).congr_places (σ₁ := fun x => hT.motion hτ (κ (σ x)))
    (fun x => still _ ?_) fun x => rfl).of_symmetry
    (e := fun p => hT.motion hτ (κ p)) hν h0 h1 hsym (fun p hp => ?_) (fun q hq => hq) 
    (fun q hq _ => hq) hvol hσ hρ
  · exact ((hρ x).2.trans (cubeDepth_le (ρ x) 2)).trans (min_le_left _ _)
  · rw [← hkeep p hp]
    exact congrArg Mark.stratum (hT.mark_motion hτ hd _)

end DefectTQFT

end
