/-
Filling the holes of a normal form.
-/
import Canon.Lemmas.DefectTQFT.Gray.Engine.Normal
import Canon.Lemmas.DefectTQFT.Gray.Frame.Triangular
import Canon.Lemmas.DefectTQFT.Bord.Retriangulation

/-!
# Filling holes

A normal form with two holes, each the image of the cube under a triangular map, for example one
that moves every coordinate increasingly by itself, composed with two normal forms whose outgoing
ends are the spheres around the holes, is a normal form: the two pictures are put into the holes.
As normal forms are flat, the margins through which the ends are joined do not show.

## Main definitions and results

* `DefectTQFT.IsAxisBox`, `DefectTQFT.IsTriangular.of_axisBox`,
  `DefectTQFT.IsSphereDiagram.congr`.
* `DefectTQFT.IsNormal.fill`: the composite with both holes filled.
-/

open Set Filter Topology CategoryTheory MonoidalCategory

noncomputable section

universe u

namespace DefectTQFT

open StratifiedComplex

/-- A piecewise affine homeomorphism of space that moves every coordinate increasingly by
itself; it carries the unit cube to an axis box. -/
structure IsAxisBox (H : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)) : Prop where
  isPiecewiseAffine : IsPiecewiseAffine H
  isPiecewiseAffine_symm : IsPiecewiseAffine H.symm
  exists_axes : ∃ g : Fin 3 → ℝ → ℝ, (∀ i, StrictMono (g i)) ∧ ∀ q i, H q i = g i (q i)

variable {L : Fin 4 → Type u}

/-- Axis boxes are triangular. -/
theorem IsTriangular.of_axisBox {H : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)} (h : IsAxisBox H) :
    IsTriangular H where
  isPiecewiseAffine := h.isPiecewiseAffine
  isPiecewiseAffine_symm := h.isPiecewiseAffine_symm
  le_iff i q r _ := by
    obtain ⟨g, hm, hg⟩ := h.exists_axes
    rw [hg, hg]
    exact (hm i).le_iff_le

/-- A turn pulled back along a triangular map is a turn. -/
theorem IsDrawingTurn.comp_triangular {μ : (Fin 3 → ℝ) → Mark L} {X S : Set (Fin 3 → ℝ)}
    {T : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)} {q : Fin 3 → ℝ} (ht : IsDrawingTurn X μ (T q))
    (hT : IsTriangular T) (hm : MapsTo T S X) : IsDrawingTurn S (fun r => μ (T r)) q := by
  set g : ℝ × ℝ → ℝ × ℝ := fun w => (T.symm ![0, w.1, w.2] 1, T.symm ![0, w.1, w.2] 2) with hg
  have hs := hT.symm
  have hinv : ∀ r, g (T r 1, T r 2) = (r 1, r 2) := fun r => by
    simp only [hg]
    rw [hs.apply_eq 1 _ (T r) fun j hj => by fin_cases j <;> simp at hj ⊢,
      hs.apply_eq 2 _ (T r) fun j hj => by fin_cases j <;> simp at hj ⊢, T.symm_apply_apply]
  have hfwd : ∀ w r, g w = (r 1, r 2) → (T r 1, T r 2) = w := fun w r e => by
    simp only [hg, Prod.ext_iff] at e
    rw [hT.apply_eq 1 r (T.symm ![0, w.1, w.2]) fun j hj => by
        fin_cases j <;> simp at hj ⊢ <;> simp [e],
      hT.apply_eq 2 r (T.symm ![0, w.1, w.2]) fun j hj => by
        fin_cases j <;> simp at hj ⊢ <;> simp [e],
      T.apply_symm_apply]
    rfl
  refine ht.comp T.continuous hm (g := g) ?_ (hinv q) (fun r _ w e => hfwd w r e) fun r _ z e => ?_
  · exact (((continuous_apply 1).comp (T.symm.continuous.comp (by fun_prop))).prodMk
      ((continuous_apply 2).comp (T.symm.continuous.comp (by fun_prop)))).continuousAt
  · simp only [hg] at e
    rw [hT.apply_eq 2 r (T.symm ![0, T q 1, z]) fun j hj => by
        fin_cases j <;> simp at hj ⊢ <;> simp [e],
      T.apply_symm_apply]
    rfl

/-- A picture pulled back along a triangular map stays bent. -/
theorem IsBentPicture.comp_triangular {μ : (Fin 3 → ℝ) → Mark L} {X S : Set (Fin 3 → ℝ)}
    (h : IsBentPicture μ X) {T : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)} (hT : IsTriangular T)
    (hm : MapsTo T S X) (hS : S ⊇ T ⁻¹' X) : IsBentPicture (fun q => μ (T q)) S where
  steady q hq hc := by
    rcases h.steady (T q) (hm hq) hc with ⟨h1, hn, ht⟩ | h'
    · exact .inl ⟨h1, mem_of_superset (T.continuous.continuousAt hn) hS,
        ht.comp_triangular hT hm⟩
    · exact .inr (((T.continuous.tendsto q).inf
        (tendsto_principal_principal.2 hm)).eventually h')
  folded q hq x hx := (h.folded _ (hm hq) x hx).comp_triangular hT hm
  finite_surface y z := ((h.finite_surface (T ![0, y, z] 1) (T ![0, y, z] 2)).preimage
    T.injective.injOn).subset fun r ⟨hr, h₁, h₂, h₃⟩ =>
      ⟨hm hr, hT.apply_eq 1 _ _ fun j hj => by fin_cases j <;> simp at hj ⊢ <;> assumption,
        hT.apply_eq 2 _ _ fun j hj => by fin_cases j <;> simp at hj ⊢ <;> assumption, h₃⟩
  finite_line z := ((h.finite_line (T ![0, 0, z] 2)).preimage T.injective.injOn).subset
    fun r ⟨hr, h₂, h₃⟩ =>
      ⟨hm hr, hT.apply_eq 2 _ _ fun j hj => by fin_cases j <;> simp at hj ⊢ <;> assumption, h₃⟩
  ne_point q hq := h.ne_point (T q) (hm hq)

/-- A triangular map carries bent pictures along. -/
theorem IsBentPicture.image_triangular {H : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)} (hH : IsTriangular H)
    {X : Set (Fin 3 → ℝ)} {μ μ' : (Fin 3 → ℝ) → Mark L} (hμ : IsBentPicture μ X)
    (h : ∀ q ∈ X, μ' (H q) = μ q) : IsBentPicture μ' (H '' X) := by
  refine IsBentPicture.congr
    (hμ.comp_triangular hH.symm (S := H '' X) ?_ (H.image_eq_preimage_symm X).superset) ?_
  · rintro _ ⟨q, hq, rfl⟩; rwa [H.symm_apply_apply]
  · rintro _ ⟨q, hq, rfl⟩; simp only [H.symm_apply_apply, h q hq]

variable {δ : ℝ} {μ μ' : (Fin 3 → ℝ) → Mark L}

/-- A sphere diagram only depends on the margin of the cube. -/
theorem IsSphereDiagram.congr (hμ : IsSphereDiagram δ μ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 4)
    (e : ∀ q : Fin 3 → ℝ, (∀ i, q i ∈ Icc (0 : ℝ) 1) → cubeDepth q ≤ 2 * δ → μ' q = μ q) :
    IsSphereDiagram δ μ' := by
  have hb : ∀ q ∈ cubeBoundary, μ' q = μ q := fun q hq => by
    obtain ⟨hq', hd⟩ := mem_cubeBoundary_iff.1 (mem_cubeFrontier.1
      (mem_cubeBoundary_iff_mem_cubeFrontier.1 hq))
    exact e q hq' (hd.trans_le (by linarith))
  have hf : ∀ π, ∀ q ∈ cubeFacet π, μ' q = μ q := fun π q hq =>
    hb q (cubeFacet_subset_cubeBoundary π hq)
  refine ⟨fun q hq => ?_, fun p hp => ?_, fun c q hq => ?_, fun c q hq q' hq' => ?_, fun k => ?_⟩
  · by_cases hd : cubeDepth q ≤ 2 * δ
    · rw [e q hq hd, hμ.flat q hq]
      refine (e (flatPoint δ q) (fun i => ⟨le_max_of_le_left (mul_nonneg zero_le_two h0),
        max_le (by linarith) ((min_le_left _ _).trans (by linarith))⟩) ?_).symm
      obtain ⟨i, c, he⟩ := exists_cubeDepth_eq q
      refine (cubeDepth_le _ i).trans ?_
      cases c <;> simp [endDist, flatPoint] at he ⊢ <;> grind
    · refine congrArg μ' (funext fun i => ?_)
      have := (not_le.1 hd).le.trans (cubeDepth_le q i)
      simp [endDist, flatPoint] at this ⊢
      grind
  · intro hc
    filter_upwards [hμ.steady p hp (hb p hp ▸ hc), self_mem_nhdsWithin] with q hq hqs
    rwa [hb q hqs, hb p hp]
  · rw [hf _ q hq]; exact hμ.bulk c q hq
  · rw [hf _ q hq, hf _ q' hq']; exact hμ.side c q hq q' hq'
  · obtain ⟨m, s, N, p, hs, hcr⟩ := hμ.strips k
    have heq : ∀ x t, μ' (cubeClamp (facePoint k x t)) = μ (cubeClamp (facePoint k x t)) := by
      intro x t
      refine hf (k.1.succ, k.2) _ ⟨cubeClamp_mem _, ?_⟩
      obtain ⟨i, c⟩ := k
      fin_cases i <;> cases c <;> simp [cubeClamp, facePoint, levelCoord]
    refine ⟨m, s, N, p, ?_, fun l hl t ht x c => heq x t ▸ hcr l hl t ht x c⟩
    simp only [heq]
    exact hs

variable {D : DefectData.{u} 3} {M M' N S S' : DefectObj D}

/-- A coordinate has a twin that flattening does not tell apart, in the margin when the
coordinate is an end of the interval; the coordinates near the twin have twins in the open
interval near the coordinate. -/
theorem exists_flatTwin (h0 : 0 < δ) (h1 : δ ≤ 1 / 4) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    ∃ b, max (2 * δ) (min (1 - 2 * δ) b) = max (2 * δ) (min (1 - 2 * δ) a) ∧
      ∀ η > 0, ∃ κ > 0, ∀ m, dist m b < κ →
        m ∈ Icc (0 : ℝ) 1 ∧ (a = 0 ∨ a = 1 → endDist m ≤ 2 * δ) ∧
          ∃ w ∈ Ioo (0 : ℝ) 1, dist w a < η ∧
            max (2 * δ) (min (1 - 2 * δ) w) = max (2 * δ) (min (1 - 2 * δ) m) := by
  simp only [Real.dist_eq, abs_lt, endDist]
  have key : ∀ {x : ℝ}, x ≤ 2 * δ → max (2 * δ) (min (1 - 2 * δ) x) = 2 * δ := fun hx =>
    max_eq_left (min_le_of_right_le hx)
  have key' : ∀ {x : ℝ}, 1 - 2 * δ ≤ x → max (2 * δ) (min (1 - 2 * δ) x) = 1 - 2 * δ := fun hx => by
    rw [min_eq_left hx, max_eq_right (by linarith)]
  rcases eq_or_ne a 0 with rfl | hz
  · refine ⟨δ, (key (by linarith)).trans (key (by linarith)).symm, fun η hη => ⟨δ, h0, fun m hm =>
      ⟨⟨by linarith, by linarith⟩, fun _ => min_le_of_left_le (by linarith), min (η / 2) δ, ?_⟩⟩⟩
    have := lt_min (half_pos hη) h0
    have := min_le_left (η / 2) δ
    have := min_le_right (η / 2) δ
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
      (key (by linarith)).trans (key (by linarith)).symm⟩
  rcases eq_or_ne a 1 with rfl | hz'
  · refine ⟨1 - δ, (key' (by linarith)).trans (key' (by linarith)).symm, fun η hη => ⟨δ, h0,
      fun m hm => ⟨⟨by linarith, by linarith⟩, fun _ => min_le_of_right_le (by linarith),
        1 - min (η / 2) δ, ?_⟩⟩⟩
    have := lt_min (half_pos hη) h0
    have := min_le_left (η / 2) δ
    have := min_le_right (η / 2) δ
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
      (key' (by linarith)).trans (key' (by linarith)).symm⟩
  · refine ⟨a, rfl, fun η hη => ⟨min η (min a (1 - a)), lt_min hη (lt_min (ha.1.lt_of_ne hz.symm)
      (by linarith [ha.2.lt_of_ne hz'])), fun m hm => ?_⟩⟩
    have := min_le_left η (min a (1 - a))
    have := (min_le_right η (min a (1 - a))).trans (min_le_left a (1 - a))
    have := (min_le_right η (min a (1 - a))).trans (min_le_right a (1 - a))
    exact ⟨⟨by linarith, by linarith⟩, fun h => h.elim (absurd · hz) (absurd · hz'), m,
      ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, rfl⟩

/-- A crease on the boundary of a hole that is filled by a normal form turns in the union: the
flat filling misses points on its side. -/
theorem IsNormal.isTurn_hole {f : M ⟶ N} {ψ : N.complex.Space → Fin 3 → ℝ}
    {X Y : Set (Fin 3 → ℝ)} {μ₁ μ' : (Fin 3 → ℝ) → Mark D.Label}
    {ρ : M.complex.Space → Fin 3 → ℝ} (h : IsNormal f δ ψ X μ₁ ρ)
    {H : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)} (hH : IsTriangular H)
    (hY : ∀ q : Fin 3 → ℝ, (∀ i, q i ∈ Ioo (0 : ℝ) 1) → H q ∉ Y)
    (e : ∀ q ∈ X, μ' (H q) = μ₁ q) {p : Fin 3 → ℝ} (hp : p ∈ cubeBoundary) {x : D.Label 2}
    (hx : μ' (H p) = .crease x) : IsDrawingTurn (Y ∪ H '' X) μ' (H p) := by
  obtain ⟨hp', hd⟩ := mem_cubeBoundary_iff.1 (mem_cubeFrontier.1
    (mem_cubeBoundary_iff_mem_cubeFrontier.1 hp))
  have hδ := h.margin_pos
  have hpX : p ∈ X := h.mem_of_depth p hp' (hd.trans_le (by linarith))
  rw [e p hpX] at hx
  have hp0 : p 0 ∈ Ioo (0 : ℝ) 1 := by
    have hb : ∀ c : Bool, p 0 ≠ if c then 1 else 0 := fun c hc => by
      have := h.isDiagram.bulk c p ⟨⟨fun i => (hp' i).1, fun i => (hp' i).2⟩, hc⟩
      rw [hx] at this
      exact absurd this (by decide : (2 : Fin 4) ≠ 3)
    exact ⟨(hp' 0).1.lt_of_ne (hb false).symm, (hp' 0).2.lt_of_ne (hb true)⟩
  obtain ⟨i₀, hi₀, hbd⟩ : ∃ i : Fin 3, i ≠ 0 ∧ (p i = 0 ∨ p i = 1) := by
    obtain ⟨i, hi⟩ := hp.2
    refine ⟨i, ?_, hi⟩
    rintro rfl
    rcases hi with hi | hi <;> linarith [hp0.1, hp0.2]
  -- a point `s` in the margin with the marks of `p`
  choose b hb hnear using fun i => exists_flatTwin hδ h.margin_le (hp' i)
  set s : Fin 3 → ℝ := ![p 0, b 1, b 2] with hs
  have hsb : ∀ i : Fin 3, i ≠ 0 → s i = b i := fun i hi => by
    fin_cases i
    · exact absurd rfl hi
    all_goals rfl
  have hb' : ∀ i, b i ∈ Icc (0 : ℝ) 1 ∧ (p i = 0 ∨ p i = 1 → endDist (b i) ≤ 2 * δ) := fun i => by
    obtain ⟨κ, hκ, hn⟩ := hnear i 1 one_pos
    exact ⟨(hn (b i) (by simpa using hκ)).1, (hn (b i) (by simpa using hκ)).2.1⟩
  have hs01 : ∀ i, s i ∈ Icc (0 : ℝ) 1 := fun i => by
    fin_cases i
    · exact hp' 0
    all_goals exact (hb' _).1
  have hflat : flatPoint δ s = flatPoint δ p := funext fun i => by
    fin_cases i
    · rfl
    all_goals exact hb _
  have hμs : μ₁ s = .crease x := (h.isDiagram.flat.eq_of_flatPoint_eq hs01 hp' hflat).trans hx
  have hsX : s ∈ X := h.mem_of_depth s hs01
    ((cubeDepth_le s i₀).trans (hsb i₀ hi₀ ▸ (hb' i₀).2 hbd))
  obtain ⟨V, hV, hn⟩ := h.isRegular.folded s hsX x hμs
  replace hn : (fun r => (r 1, r 2)) '' {r | r ∈ V ∩ X ∧ (μ₁ r).stratum = (μ₁ s).stratum} ∉
      𝓝 (s 1, s 2) := by
    rcases hn with ⟨-, hn⟩ | ⟨h1, -⟩
    · exact hn
    · rw [hμs] at h1; exact absurd h1 (by decide : (2 : Fin 4) ≠ 1)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hV
  refine ⟨H '' {r | dist (r 0) (p 0) < ε ∧ r 0 ∈ Ioo (0 : ℝ) 1}, ?_,
    .inl ⟨by rw [e p hpX, hx]; rfl, fun hU => hn ?_⟩⟩
  · exact H.isOpenMap.image_mem_nhds ((continuous_apply (0 : Fin 3)).continuousAt.preimage_mem_nhds
      (Filter.inter_mem (Metric.ball_mem_nhds (p 0) hε) (isOpen_Ioo.mem_nhds hp0)))
  -- the heights in the open square over which the union would lie
  set G : ℝ × ℝ → Fin 3 → ℝ := fun w => H ![p 0, w.1, w.2] with hG
  have hW : {w : ℝ × ℝ | (G w 1, G w 2) ∈
      (fun r => (r 1, r 2)) '' {r | r ∈ H '' {r | dist (r 0) (p 0) < ε ∧ r 0 ∈ Ioo (0 : ℝ) 1} ∩
        (Y ∪ H '' X) ∧ (μ' r).stratum = (μ' (H p)).stratum}} ∈ 𝓝 (p 1, p 2) := by
    have hc : Continuous G := H.continuous.comp (by fun_prop)
    refine (((continuous_apply 1).comp hc).prodMk ((continuous_apply 2).comp hc)).continuousAt ?_
    have e : G (p 1, p 2) = H p := congrArg H (funext fun i => by fin_cases i <;> rfl)
    simpa [e] using hU
  obtain ⟨η, hη, hWball⟩ := Metric.mem_nhds_iff.1 hW
  obtain ⟨κ₁, hκ₁, hn₁⟩ := hnear 1 η hη
  obtain ⟨κ₂, hκ₂, hn₂⟩ := hnear 2 η hη
  filter_upwards [Metric.ball_mem_nhds _ (lt_min (lt_min hκ₁ hκ₂) hε)] with m hm
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, lt_min_iff, lt_min_iff, lt_min_iff,
    lt_min_iff] at hm
  obtain ⟨hm01, hm₁, w₁, hw01, hwη₁, hwf₁⟩ := hn₁ m.1 hm.1.1.1
  obtain ⟨hm02, hm₂, w₂, hw02, hwη₂, hwf₂⟩ := hn₂ m.2 hm.2.1.2
  obtain ⟨r, ⟨⟨⟨t, ⟨ht, ht0⟩, rfl⟩, hru⟩, hrs⟩, hproj⟩ :=
    hWball (show (w₁, w₂) ∈ Metric.ball (p 1, p 2) η from max_lt hwη₁ hwη₂)
  simp only [hG, Prod.ext_iff] at hproj
  have e1 : t 1 = w₁ := hH.apply_symm_eq 1 t ![p 0, w₁, w₂] fun j hj => by
    fin_cases j <;> simp at hj
    exacts [hproj.1, hproj.2]
  have e2 : t 2 = w₂ := hH.apply_symm_eq 2 t ![p 0, w₁, w₂] fun j hj => by
    fin_cases j <;> simp at hj
    exact hproj.2
  have htI : ∀ i, t i ∈ Ioo (0 : ℝ) 1 := fun i => by
    fin_cases i
    · exact ht0
    · exact e1.symm ▸ hw01
    · exact e2.symm ▸ hw02
  obtain ⟨t', ht', et⟩ := hru.resolve_left (hY t htI)
  obtain rfl := H.injective et
  rw [e t' ht', e p hpX] at hrs
  -- move it to the depth of `s`
  set r' : Fin 3 → ℝ := ![t' 0, m.1, m.2] with hr'
  have hr01 : ∀ i, r' i ∈ Icc (0 : ℝ) 1 := fun i => by
    fin_cases i
    · exact Ioo_subset_Icc_self (htI 0)
    · exact hm01
    · exact hm02
  have hflat' : flatPoint δ r' = flatPoint δ t' := funext fun i => by
    fin_cases i
    · rfl
    · exact hwf₁.symm.trans (by rw [← e1]; rfl)
    · exact hwf₂.symm.trans (by rw [← e2]; rfl)
  refine ⟨r', ⟨⟨hball ?_, h.mem_of_depth r' hr01 ((cubeDepth_le r' i₀).trans ?_)⟩, ?_⟩, rfl⟩
  · rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro i
    fin_cases i
    · exact ht
    · exact hm.1.2
    · exact hm.2.2
  · fin_cases i₀
    · exact absurd rfl hi₀
    · exact hm₁ hbd
    · exact hm₂ hbd
  · rw [h.isDiagram.flat.eq_of_flatPoint_eq hr01 (fun i => Ioo_subset_Icc_self (htI i)) hflat', hrs,
      hx, hμs]

/-- A normal form in a hole: the picture, shrunk by its margin, and the shell around it. -/
theorem IsNormal.exists_pieces {f : M ⟶ S} {ν : (Fin 3 → ℝ) → Mark D.Label}
    {ψ : S.complex.PictureIso cubeBoundary ν fun q => [cubeOutward q]}
    (hν : IsTame cubeBoundary ν (fun q => [cubeOutward q]) 1) (hsteady : IsSteady cubeBoundary ν)
    {μ μ' : (Fin 3 → ℝ) → Mark D.Label} {X : Set (Fin 3 → ℝ)}
    {ρ : M.complex.Space → Fin 3 → ℝ}
    (h : IsNormal f δ (fun x => (ψ.toHomeomorph x).1) X μ ρ) (hbd : EqOn μ ν cubeBoundary)
    {H : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)} (hH : IsTriangular H) (hμ' : ∀ q ∈ X, μ' (H q) = μ q) :
    ∃ (A B : Set (Fin 3 → ℝ)) (κ : S.complex.Space → Fin 3 → ℝ) (W : DefectBordism M S),
      W.toHom = f ∧ A ∪ B = H '' X ∧ A ∩ B ⊆ range κ ∧
      (∀ a ∈ A, ∀ p : Fin 3 → ℝ, a = H p → δ ≤ cubeDepth p) ∧
      IsVolume A (markLabel μ') (markVolume μ' fun _ => []) ∧
      IsVolume B (markLabel μ') (markVolume μ' fun _ => []) ∧
      W.toPrebordism.IsPictured A μ' (fun x => H (ρ x)) κ ∧
      (Prebordism.cylinder S).IsPictured B μ' κ fun x => H (ψ.toHomeomorph x).1 := by
  obtain ⟨W, rfl, hW⟩ := h.pictured
  obtain ⟨T, hT, hTQ, -, -, hTk⟩ := exists_shrinkMap (L := D.Label) h.margin_pos.le h.margin_le
  set B₀ : Set (Fin 3 → ℝ) := {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ δ} with hB₀
  have hd : δ ≤ 2 * δ := by linarith [h.margin_pos]
  have hB₀X : B₀ ⊆ X := fun q hq => h.mem_of_depth q hq.1 (hq.2.trans hd)
  have inner : ∀ p, (∀ i, p i ∈ Icc (0 : ℝ) 1) → (∀ i, T p i ∈ Icc δ (1 - δ)) := fun p hp =>
    (Set.ext_iff.1 hTQ (T p)).1 ⟨p, hp, rfl⟩
  have fixed : ∀ p, (∀ i, p i ∈ Icc (0 : ℝ) 1) → 2 * δ ≤ cubeDepth p → T p = p := fun p hp hdp => by
    rw [hT p hp]
    funext i
    have := hdp.trans (cubeDepth_le p i)
    simp only [endDist, le_min_iff] at this
    refine shellCoord_of_mem ?_
    have hs : shellPush δ 0 = δ := by rw [shellPush_of_mem (left_mem_Icc.2 zero_le_one)]; ring
    rw [hs]
    exact ⟨this.1, by linarith [this.2]⟩
  have hTX : T '' X ⊆ X := by
    rintro _ ⟨p, hp, rfl⟩
    have hi := inner p (h.mem_cube p hp)
    by_cases hdp : 2 * δ ≤ cubeDepth p
    · rwa [fixed p (h.mem_cube p hp) hdp]
    · refine h.mem_of_depth _ (fun i => ⟨h.margin_pos.le.trans (hi i).1,
        (hi i).2.trans (by linarith [h.margin_pos])⟩) ?_
      by_contra hn
      refine hdp (le_of_eq_of_le rfl ?_)
      have hq : ∀ i, T p i ∈ Icc (0 : ℝ) 1 := fun i => ⟨h.margin_pos.le.trans (hi i).1,
        (hi i).2.trans (by linarith [h.margin_pos])⟩
      rw [← T.injective (fixed (T p) hq (not_le.1 hn).le)]
      exact (not_le.1 hn).le
  have hunion : T '' X ∪ B₀ = X := by
    refine subset_antisymm (union_subset hTX hB₀X) fun q hq => ?_
    by_cases hdq : cubeDepth q ≤ δ
    · exact .inr ⟨h.mem_cube q hq, hdq⟩
    obtain ⟨p, hp, rfl⟩ := (Set.ext_iff.1 hTQ q).2 fun i => by
      have := (not_le.1 hdq).le.trans (cubeDepth_le q i)
      simp only [endDist, le_min_iff] at this
      exact ⟨this.1, by linarith [this.2]⟩
    refine .inl ⟨p, ?_, rfl⟩
    by_cases hdp : 2 * δ ≤ cubeDepth p
    · rwa [fixed p hp hdp] at hq
    · exact h.mem_of_depth p hp (not_le.1 hdp).le
  have hvol : ∀ {Y}, Y ⊆ X → IsVolume Y (markLabel μ) (markVolume μ fun _ => []) :=
    fun hY => h.isRegular.isTame.isVolume.mono hY
  have hrX := (h.isRegular.image_triangular hH hμ').isTame.isVolume
  have hrA := hrX.mono (image_mono (f := H) hTX)
  have hrB := hrX.mono (image_mono (f := H) hB₀X)
  have hW' := ((hW.push (hTk h.isDiagram.flat h.mem_cube) rfl (hvol hTX)).push
    (hH.keepsMarks fun q hq => hμ' q (hTX hq)) rfl hrA).congr_places
    (ρ₁ := fun x => H (ρ x)) (σ₁ := fun x => H (shellMap δ ((ψ.toHomeomorph x).1, 0)))
    (fun x => congrArg H (fixed _ (h.depth_le x).1 (h.depth_le x).2))
    (fun x => congrArg H (hT _ (ψ.toHomeomorph x).2.1))
  have hC := (Prebordism.isPictured_cylinder_shell (μ := μ) ψ hν hsteady h.margin_pos h.margin_le
    (fun p hp s _ => (h.isDiagram.flat.shellMap_eq h.margin_pos.le h.margin_le hp.1 s).trans
      (hbd hp)) (hvol hB₀X)).push (hH.keepsMarks fun q hq => hμ' q (hB₀X hq)) rfl hrB
  refine ⟨H '' (T '' X), H '' B₀, _, W, rfl, by rw [← image_union, hunion], ?_, ?_, hrA, hrB, hW',
    hC.congr_places (fun _ => rfl) fun x => congrArg H (shellMap_one (ψ.toHomeomorph x).2.1)⟩
  · rintro _ ⟨⟨a, ⟨p, hp, rfl⟩, rfl⟩, b, hb, e⟩
    obtain rfl := H.injective e
    have hp' := h.mem_cube p hp
    have hTd : δ ≤ cubeDepth (T p) :=
      le_cubeDepth fun i => le_min (inner p hp' i).1 (by linarith [(inner p hp' i).2])
    obtain ⟨r, s, hr, hrd, hs, hrs⟩ := exists_eq_shellMap h.margin_pos h.margin_le hb.1 hb.2
    rw [← hrs, cubeDepth_shellMap h.margin_pos.le h.margin_le hr hrd,
      shellPush_of_mem hs] at hTd
    obtain rfl : s = 0 := le_antisymm (by nlinarith [h.margin_pos]) hs.1
    refine ⟨ψ.toHomeomorph.symm ⟨r, hr, (mem_cubeBoundary_iff.2 ⟨hr, hrd⟩).2⟩, ?_⟩
    simp only [Homeomorph.apply_symm_apply, hrs]
  · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ q e
    obtain rfl := H.injective e
    exact le_cubeDepth fun i => le_min (inner p (h.mem_cube p hp) i).1
      (by linarith [(inner p (h.mem_cube p hp) i).2])

variable {δ₁ δ₂ : ℝ}

/-- Normal forms put into the two holes of a normal form make a normal form of the composite. -/
theorem IsNormal.fill {f₁ : M ⟶ S} {f₂ : M' ⟶ S'} {g : S ⊗ S' ⟶ N}
    {ν₁ ν₂ : (Fin 3 → ℝ) → Mark D.Label}
    {ψ₁ : S.complex.PictureIso cubeBoundary ν₁ fun q => [cubeOutward q]}
    {ψ₂ : S'.complex.PictureIso cubeBoundary ν₂ fun q => [cubeOutward q]}
    (hν₁ : IsTame cubeBoundary ν₁ (fun q => [cubeOutward q]) 1)
    (hs₁ : IsSteady cubeBoundary ν₁)
    (hν₂ : IsTame cubeBoundary ν₂ (fun q => [cubeOutward q]) 1)
    (hs₂ : IsSteady cubeBoundary ν₂) {X X₁ X₂ : Set (Fin 3 → ℝ)}
    {μ μ₁ μ₂ μ' : (Fin 3 → ℝ) → Mark D.Label} {σ : N.complex.Space → Fin 3 → ℝ}
    {ρ₁ : M.complex.Space → Fin 3 → ℝ} {ρ₂ : M'.complex.Space → Fin 3 → ℝ}
    {H₁ H₂ : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)}
    (hg : IsNormal g δ σ X μ (tensorPlace (fun x => H₁ (ψ₁.toHomeomorph x).1)
      fun x => H₂ (ψ₂.toHomeomorph x).1))
    (h₁ : IsNormal f₁ δ₁ (fun x => (ψ₁.toHomeomorph x).1) X₁ μ₁ ρ₁)
    (hb₁ : EqOn μ₁ ν₁ cubeBoundary)
    (h₂ : IsNormal f₂ δ₂ (fun x => (ψ₂.toHomeomorph x).1) X₂ μ₂ ρ₂)
    (hb₂ : EqOn μ₂ ν₂ cubeBoundary) (hH₁ : IsTriangular H₁) (hH₂ : IsTriangular H₂)
    (hole₁ : ∀ q : Fin 3 → ℝ, (∀ i, q i ∈ Icc (0 : ℝ) 1) → (∀ i, H₁ q i ∈ Icc (0 : ℝ) 1) ∧
      2 * δ ≤ cubeDepth (H₁ q) ∧ (H₁ q ∈ X → q ∈ cubeBoundary))
    (hole₂ : ∀ q : Fin 3 → ℝ, (∀ i, q i ∈ Icc (0 : ℝ) 1) → (∀ i, H₂ q i ∈ Icc (0 : ℝ) 1) ∧
      2 * δ ≤ cubeDepth (H₂ q) ∧ (H₂ q ∈ X → q ∈ cubeBoundary))
    (apart : ∀ p q : Fin 3 → ℝ, (∀ i, p i ∈ Icc (0 : ℝ) 1) → (∀ i, q i ∈ Icc (0 : ℝ) 1) →
      H₁ p ≠ H₂ q)
    (e : EqOn μ' μ X) (e₁ : ∀ q ∈ X₁, μ' (H₁ q) = μ₁ q) (e₂ : ∀ q ∈ X₂, μ' (H₂ q) = μ₂ q) :
    IsNormal ((f₁ ⊗ₘ f₂) ≫ g) δ σ (X ∪ H₁ '' X₁ ∪ H₂ '' X₂) μ'
      (tensorPlace (fun x => H₁ (ρ₁ x)) fun x => H₂ (ρ₂ x)) := by
  classical
  obtain ⟨A₁, B₁, κ₁, W₁, rfl, u₁, i₁, d₁, rA₁, rB₁, p₁, c₁⟩ :=
    h₁.exists_pieces hν₁ hs₁ hb₁ hH₁ e₁
  obtain ⟨A₂, B₂, κ₂, W₂, rfl, u₂, i₂, d₂, rA₂, rB₂, p₂, c₂⟩ :=
    h₂.exists_pieces hν₂ hs₂ hb₂ hH₂ e₂
  obtain ⟨V, rfl, hV⟩ := hg.pictured
  have into₁ : A₁ ⊆ H₁ '' X₁ ∧ B₁ ⊆ H₁ '' X₁ :=
    ⟨u₁ ▸ subset_union_left, u₁ ▸ subset_union_right⟩
  have into₂ : A₂ ⊆ H₂ '' X₂ ∧ B₂ ⊆ H₂ '' X₂ :=
    ⟨u₂ ▸ subset_union_left, u₂ ▸ subset_union_right⟩
  have disj : Disjoint (H₁ '' X₁) (H₂ '' X₂) := disjoint_left.2 fun a ha hb => by
    obtain ⟨p, hp, rfl⟩ := ha
    obtain ⟨q, hq, eq⟩ := hb
    exact apart p q (h₁.mem_cube p hp) (h₂.mem_cube q hq) eq.symm
  have hrX : IsBentPicture μ' X := hg.isRegular.congr e
  have closed : ∀ {A' B' : DefectObj D} {U : Prebordism A' B'} {Y : Set (Fin 3 → ℝ)}
      {ν : (Fin 3 → ℝ) → Mark D.Label} {r : A'.complex.Space → Fin 3 → ℝ}
      {s : B'.complex.Space → Fin 3 → ℝ}, U.IsPictured Y ν r s → IsClosed Y := fun hU => by
    obtain ⟨C, -, -⟩ := hU
    exact (isCompact_iff_compactSpace.2 C.toHomeomorph.compactSpace).isClosed
  have cA := (closed p₁).union (closed p₂)
  have cB := (closed c₁).union (closed c₂)
  have rH : IsBentPicture μ' (H₁ '' X₁ ∪ H₂ '' X₂) :=
    (h₁.isRegular.image_triangular hH₁ e₁).union (h₂.isRegular.image_triangular hH₂ e₂)
      (u₁ ▸ (closed p₁).union (closed c₁)) (u₂ ▸ (closed p₂).union (closed c₂))
      fun q hq => absurd hq.2 (disjoint_left.1 disj hq.1)
  have rA := rH.isTame.isVolume.mono (union_subset_union into₁.1 into₂.1)
  have rB := rH.isTame.isVolume.mono (union_subset_union into₁.2 into₂.2)
  set W := W₁.tensor W₂
  -- the ends inside and outside the shells
  set κ := tensorPlace κ₁ κ₂
  set κ' := tensorPlace (fun x => H₁ (ψ₁.toHomeomorph x).1) fun x => H₂ (ψ₂.toHomeomorph x).1
  have hA : W.toPrebordism.IsPictured (A₁ ∪ A₂) μ'
      (tensorPlace (fun x => H₁ (ρ₁ x)) fun x => H₂ (ρ₂ x)) κ :=
    Prebordism.IsDrawn.tensor W₁.hasEnds W₂.hasEnds rA₁ rA₂ p₁ p₂
      (disj.mono into₁.1 into₂.1) tensorPlace_left tensorPlace_right tensorPlace_left
      tensorPlace_right
  have hcyl := Prebordism.hasEnds_cylinder S
  have hcyl' := Prebordism.hasEnds_cylinder S'
  have hB : (Prebordism.cylinder (S.tensor S')).IsPictured (B₁ ∪ B₂) μ' κ κ' :=
    Prebordism.IsPictured.of_isoRelEnds (hcyl.tensor hcyl')
      (Prebordism.IsDrawn.tensor hcyl hcyl' rB₁ rB₂ c₁ c₂
        (disj.mono into₁.2 into₂.2) tensorPlace_left tensorPlace_right tensorPlace_left
        tensorPlace_right)
      (Prebordism.isoRelEnds_tensor_cylinder S S') rB
  have hrange : ∀ {a₁ : S.complex.Space → Fin 3 → ℝ} {a₂ : S'.complex.Space → Fin 3 → ℝ}
      {p : Fin 3 → ℝ}, (p ∈ range a₁ ∨ p ∈ range a₂) → p ∈ range (tensorPlace a₁ a₂) := by
    intro a₁ a₂ p hp
    rcases hp with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · obtain ⟨z, hz⟩ : ∃ z : (S.tensor S').complex.Space,
          z.1 = markPoint (2 * ·) S.complex.vertexFinset x.1 :=
        ⟨(Sub.union_left _ _).point (pushPoint (injOn_two_mul _) x), rfl⟩
      exact ⟨z, tensorPlace_left x z hz⟩
    · obtain ⟨z, hz⟩ : ∃ z : (S.tensor S').complex.Space,
          z.1 = markPoint (2 * · + 1) S'.complex.vertexFinset x.1 :=
        ⟨(Sub.union_right (meetAlong_two S.complex S'.complex).label_eq
          (meetAlong_two S.complex S'.complex).orient_eq).point
          (pushPoint (injOn_two_mul_add_one _) x), rfl⟩
      exact ⟨z, tensorPlace_right x z hz⟩
  have meet₁ : (A₁ ∪ A₂) ∩ (B₁ ∪ B₂) ⊆ range κ := by
    rintro p ⟨hp | hp, hp' | hp'⟩
    · exact hrange (.inl (i₁ ⟨hp, hp'⟩))
    · exact absurd (into₂.2 hp') (disjoint_left.1 disj (into₁.1 hp))
    · exact absurd (into₂.1 hp) (disjoint_left.1 disj (into₁.2 hp'))
    · exact hrange (.inr (i₂ ⟨hp, hp'⟩))
  have meet₂ : (B₁ ∪ B₂) ∩ X ⊆ range κ' := by
    rintro _ ⟨hp | hp, hp'⟩
    · obtain ⟨q, hq, rfl⟩ := into₁.2 hp
      exact hrange (.inl ⟨ψ₁.toHomeomorph.symm ⟨q, (hole₁ q (h₁.mem_cube q hq)).2.2 hp'⟩,
        by simp⟩)
    · obtain ⟨q, hq, rfl⟩ := into₂.2 hp
      exact hrange (.inr ⟨ψ₂.toHomeomorph.symm ⟨q, (hole₂ q (h₂.mem_cube q hq)).2.2 hp'⟩,
        by simp⟩)
  have far : Disjoint (A₁ ∪ A₂) X := disjoint_left.2 fun p hp hp' => by
    rcases hp with hp | hp
    · obtain ⟨q, hq, rfl⟩ := into₁.1 hp
      have hb := (hole₁ q (h₁.mem_cube q hq)).2.2 hp'
      rw [mem_cubeBoundary_iff_mem_cubeFrontier, mem_cubeFrontier, mem_cubeBoundary_iff] at hb
      linarith [d₁ _ hp q rfl, hb.2, h₁.margin_pos]
    · obtain ⟨q, hq, rfl⟩ := into₂.1 hp
      have hb := (hole₂ q (h₂.mem_cube q hq)).2.2 hp'
      rw [mem_cubeBoundary_iff_mem_cubeFrontier, mem_cubeFrontier, mem_cubeBoundary_iff] at hb
      linarith [d₂ _ hp q rfl, hb.2, h₂.margin_pos]
  have hsets : A₁ ∪ A₂ ∪ (B₁ ∪ B₂) ∪ X = X ∪ H₁ '' X₁ ∪ H₂ '' X₂ := by
    rw [← u₁, ← u₂]; ac_rfl
  have open₁ : ∀ q : Fin 3 → ℝ, (∀ i, q i ∈ Ioo (0 : ℝ) 1) → H₁ q ∉ X := fun q hq hX => by
    obtain ⟨i, hi | hi⟩ := ((hole₁ q fun i => Ioo_subset_Icc_self (hq i)).2.2 hX).2
    exacts [(hq i).1.ne' hi, (hq i).2.ne hi]
  have open₂ : ∀ q : Fin 3 → ℝ, (∀ i, q i ∈ Ioo (0 : ℝ) 1) → H₂ q ∉ X ∪ H₁ '' X₁ := by
    rintro q hq (hX | ⟨r, hr, er⟩)
    · obtain ⟨i, hi | hi⟩ := ((hole₂ q fun i => Ioo_subset_Icc_self (hq i)).2.2 hX).2
      exacts [(hq i).1.ne' hi, (hq i).2.ne hi]
    · exact apart r q (h₁.mem_cube r hr) (fun i => Ioo_subset_Icc_self (hq i)) er
  have c₁' : IsClosed (H₁ '' X₁) := u₁ ▸ (closed p₁).union (closed c₁)
  have hreg : IsBentPicture μ' (X ∪ H₁ '' X₁ ∪ H₂ '' X₂) := by
    refine (hrX.union (h₁.isRegular.image_triangular hH₁ e₁) (closed hV) c₁' ?_).union
      (h₂.isRegular.image_triangular hH₂ e₂) ((closed hV).union c₁')
      (u₂ ▸ (closed p₂).union (closed c₂)) ?_
    · rintro _ ⟨hq, r, hr, rfl⟩ x hx
      exact h₁.isTurn_hole hH₁ open₁ e₁ ((hole₁ r (h₁.mem_cube r hr)).2.2 hq) hx
    · rintro _ ⟨hq | ⟨t, ht, et⟩, r, hr, rfl⟩ x hx
      · exact h₂.isTurn_hole hH₂ open₂ e₂ ((hole₂ r (h₂.mem_cube r hr)).2.2 hq) hx
      · exact absurd et (apart t r (h₁.mem_cube t ht) (h₂.mem_cube r hr))
  have hcomp : (W.comp V).toPrebordism.IsPictured (A₁ ∪ A₂ ∪ (B₁ ∪ B₂) ∪ X) μ'
      (tensorPlace (fun x => H₁ (ρ₁ x)) fun x => H₂ (ρ₂ x)) σ :=
    Prebordism.IsDrawn.comp W.hasEnds V.hasEnds rA rB
      hrX.isTame.isVolume hA hB (hV.congr e.symm hrX.isTame.isVolume) meet₁ meet₂ far
  rw [hsets] at hcomp
  have cube : ∀ q ∈ X ∪ H₁ '' X₁ ∪ H₂ '' X₂, ∀ i, q i ∈ Icc (0 : ℝ) 1 := by
    rintro _ ((hq | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩)
    exacts [hg.mem_cube _ hq, (hole₁ q (h₁.mem_cube q hq)).1, (hole₂ q (h₂.mem_cube q hq)).1]
  refine ⟨hg.margin_pos, hg.margin_le, cube, fun q hq hd => .inl (.inl (hg.mem_of_depth q hq hd)),
    hreg, hg.isDiagram.congr hg.margin_pos.le hg.margin_le fun q hq hd =>
      e (hg.mem_of_depth q hq hd),
    hg.mem_frontier, fun z => ?_, W.comp V, rfl, hcomp⟩
  rcases exists_tensor_point M M' z with ⟨x, hx⟩ | ⟨x, hx⟩
  · rw [tensorPlace_left x z hx]
    exact ⟨(hole₁ _ (h₁.depth_le x).1).1, (hole₁ _ (h₁.depth_le x).1).2.1⟩
  · rw [tensorPlace_right x z hx]
    exact ⟨(hole₂ _ (h₂.depth_le x).1).1, (hole₂ _ (h₂.depth_le x).1).2.1⟩

end DefectTQFT
