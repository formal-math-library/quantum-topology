/-
The pieces that exhaust the holomorphic rectangles.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleMovedEnds
import Canon.Lemmas.FloerAnalysis.TRI.RectangleSetting

/-!
# Pieces of the spaces of rectangles

With the target embedded in a normed space by `e`, the piece of level `K` of the rectangles of
height `h` consists of those whose strip form has distance at most `K e^{-|t| / K}` to the values
at the two ends, and gradient at most the same away from the two punctures, and whose form in the
coordinate `(s, t)` at each puncture has distance to the value there and gradient at most
`K e^{t / K}`.  The pieces of the families take in the heights from a fifth to the level, grow
with the level and exhaust the rectangles of these heights.

## Main definitions and results

* `FloerAnalysis.IsPieceRectangle`, `FloerAnalysis.rectanglePieceSet`: the pieces.
* `FloerAnalysis.exists_isPieceRectangle_of_bounds`: bounds at the four ends give a piece.
* `FloerAnalysis.MultiAnalyticData.exists_mem_rectanglePieceSet`: the pieces exhaust.
-/

open Set Filter Metric Complex HeegaardFloer
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FloerAnalysis

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The rectangle `u` of height `h` lies in the piece of level `K`: see the introduction of the
file. -/
structure IsPieceRectangle (e : X → W) (x y z v : X) (h K : ℝ) (u : C(closedBall (0 : ℂ) 1, X)) :
    Prop where
  dist_left_le : ∀ p ∈ rectangleStrip h, p.2 ≤ 0 →
    dist (e (stripForm u p)) (e x) ≤ K * Real.exp (p.2 / K)
  dist_right_le : ∀ p ∈ rectangleStrip h, 0 ≤ p.2 →
    dist (e (stripForm u p)) (e v) ≤ K * Real.exp (-p.2 / K)
  norm_fderiv_le : ∀ p ∈ rectangleStrip h,
    (∀ c ∈ ({0, h} : Finset ℝ), 1 / 512 < cornerSize c (equivRealProdCLM.symm p)) →
      ‖fderivWithin ℝ (e ∘ stripForm u) strip p‖ ≤ K * Real.exp (-|p.2| / K)
  dist_first_le : ∀ w ∈ strip, Real.exp (2 * π * w.2) ≤ 1 / 16 →
    dist (e (stripForm u (holoMap (cornerInv 0) w))) (e y) ≤ K * Real.exp (w.2 / K)
  dist_second_le : ∀ w ∈ strip, Real.exp (2 * π * w.2) ≤ 1 / 16 →
    dist (e (stripForm u (holoMap (cornerInv h) w))) (e z) ≤ K * Real.exp (w.2 / K)
  norm_fderiv_corner_le : ∀ c ∈ ({0, h} : Finset ℝ), ∀ w ∈ strip,
    Real.exp (2 * π * w.2) ≤ 1 / 16 →
      ‖fderivWithin ℝ (fun q => e (stripForm u (holoMap (cornerInv c) q))) strip w‖ ≤
        K * Real.exp (w.2 / K)

/-- Deep at a puncture means below zero. -/
theorem neg_of_exp_le {t : ℝ} (h : Real.exp (2 * π * t) ≤ 1 / 16) : t < 0 := by
  have h' : Real.exp (2 * π * t) < 1 := h.trans_lt (by norm_num)
  nlinarith [Real.exp_lt_one_iff.1 h', Real.pi_pos]

omit [IsManifold 𝓘(ℝ, E) ∞ X] [ChartedSpace E X] in
/-- The pieces grow with the level. -/
theorem IsPieceRectangle.mono {e : X → W} {x y z v : X} {h K K' : ℝ}
    {u : C(closedBall (0 : ℂ) 1, X)} (hp : IsPieceRectangle e x y z v h K u) (hK : 0 < K)
    (hKK' : K ≤ K') : IsPieceRectangle e x y z v h K' u := by
  have hK' : 0 < K' := hK.trans_le hKK'
  have key : ∀ {a : ℝ}, a ≤ 0 → K * Real.exp (a / K) ≤ K' * Real.exp (a / K') := fun {a} ha => by
    refine mul_le_mul hKK' (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le hK'.le
    rw [div_le_div_iff₀ hK hK']
    nlinarith
  exact ⟨fun p hp' ht => (hp.dist_left_le p hp' ht).trans (key ht),
    fun p hp' ht => (hp.dist_right_le p hp' ht).trans (key (neg_nonpos.2 ht)),
    fun p hp' hc => (hp.norm_fderiv_le p hp' hc).trans (key (neg_nonpos.2 (abs_nonneg _))),
    fun w hw hd => (hp.dist_first_le w hw hd).trans (key (neg_of_exp_le hd).le),
    fun w hw hd => (hp.dist_second_le w hw hd).trans (key (neg_of_exp_le hd).le),
    fun c hc w hw hd => (hp.norm_fderiv_corner_le c hc w hw hd).trans
      (key (neg_of_exp_le hd).le)⟩

/-- The rectangles of the family `J` of heights from a fifth to `K`, with their vertices, in the
piece of level `K`. -/
def rectanglePieceSet {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] (Ta Tb Tc Td : Set X) (e : X → W) (K : ℝ)
    (J : ℝ × ℂ → ∀ q : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) q) :
    Set (ℝ × C(closedBall (0 : ℂ) 1, X)) :=
  {q | q.1 ∈ Icc (1 / 5) K ∧ ∃ x y z v, IsSmoothRectangle Ta Tb Tc Td J x y z v q.1 q.2 ∧
    IsPieceRectangle e x y z v q.1 K q.2}

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- **Bounds at the four ends give a piece.**  A map that is smooth on the strip without the two
punctures and tends exponentially, with its differential, to four points at the four ends, in
their coordinates, is in a piece. -/
theorem exists_isPieceRectangle_of_bounds {e : X → W} (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ e)
    {x y z v : X} {h : ℝ} (hh : 1 / 5 ≤ h) {u : C(closedBall (0 : ℂ) 1, X)}
    (hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ (stripForm u) (rectangleStrip h))
    (hx : ∃ η > 0, ∃ C₀ R₀ : ℝ, ∀ p ∈ strip, p.2 ≤ -R₀ →
      dist (e (stripForm u p)) (e x) ≤ C₀ * Real.exp (η * p.2) ∧
      ‖fderivWithin ℝ (e ∘ stripForm u) strip p‖ ≤ C₀ * Real.exp (η * p.2))
    (hv : ∃ η > 0, ∃ C₀ R₀ : ℝ, ∀ p ∈ strip, R₀ ≤ p.2 →
      dist (e (stripForm u p)) (e v) ≤ C₀ * Real.exp (-η * p.2) ∧
      ‖fderivWithin ℝ (e ∘ stripForm u) strip p‖ ≤ C₀ * Real.exp (-η * p.2))
    (hy : ∃ η > 0, ∃ C₀ R₀ : ℝ, ∀ p ∈ strip, R₀ ≤ (-1) * p.2 →
      dist (e (stripForm u (holoMap (cornerInv 0) p))) (e y) ≤
        C₀ * Real.exp (-η * ((-1) * p.2)) ∧
      ‖fderivWithin ℝ (e ∘ fun q => stripForm u (holoMap (cornerInv 0) q)) strip p‖ ≤
        C₀ * Real.exp (-η * ((-1) * p.2)))
    (hz : ∃ η > 0, ∃ C₀ R₀ : ℝ, ∀ p ∈ strip, R₀ ≤ (-1) * p.2 →
      dist (e (stripForm u (holoMap (cornerInv h) p))) (e z) ≤
        C₀ * Real.exp (-η * ((-1) * p.2)) ∧
      ‖fderivWithin ℝ (e ∘ fun q => stripForm u (holoMap (cornerInv h) q)) strip p‖ ≤
        C₀ * Real.exp (-η * ((-1) * p.2))) :
    ∃ K > 0, IsPieceRectangle e x y z v h K u := by
  obtain ⟨η₀, hη₀, C₀, R₀, hb₀⟩ := hx
  obtain ⟨η₃, hη₃, C₃, R₃, hb₃⟩ := hv
  obtain ⟨η₁, hη₁, C₁, R₁, hb₁⟩ := hy
  obtain ⟨η₂, hη₂, C₂, R₂, hb₂⟩ := hz
  have hC : IsSpaced ({0, h} : Finset ℝ) := isSpaced_pair hh
  have hS := rectangleStrip_eq h
  -- the bound of the values
  have hbd : Bornology.IsBounded (range fun w => e (u w)) :=
    (isCompact_range (he.continuous.comp u.continuous)).isBounded
  obtain ⟨B, hB⟩ := ((((hbd.insert (e x)).insert (e y)).insert (e z)).insert (e v)).subset_closedBall
    (e x)
  have hval : ∀ q, e (stripForm u q) ∈ range fun w => e (u w) := fun q => by
    unfold stripForm HeegaardFloer.diskExtension
    split_ifs with h
    · exact ⟨⟨_, h⟩, rfl⟩
    · exact ⟨_, rfl⟩
  have hd : ∀ q, ∀ w ∈ ({e x, e y, e z, e v} : Set W),
      dist (e (stripForm u q)) w ≤ B + B := by
    intro q w hw
    refine (dist_triangle_right _ _ (e x)).trans (add_le_add
      (mem_closedBall.1 (hB ?_)) (mem_closedBall.1 (hB ?_)))
    · exact mem_insert_of_mem _ (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_insert_of_mem _
        (hval q))))
    · rcases hw with rfl | rfl | rfl | rfl <;> simp
  -- the compact part away from the punctures
  set R := max (max (max R₀ R₃) (max R₁ R₂)) 1
  have hR : R₀ ≤ R ∧ R₃ ≤ R ∧ R₁ ≤ R ∧ R₂ ≤ R :=
    ⟨(le_max_left R₀ R₃).trans ((le_max_left _ _).trans (le_max_left _ _)),
      (le_max_right R₀ R₃).trans ((le_max_left _ _).trans (le_max_left _ _)),
      (le_max_left R₁ R₂).trans ((le_max_right _ _).trans (le_max_left _ _)),
      (le_max_right R₁ R₂).trans ((le_max_right _ _).trans (le_max_left _ _))⟩
  set f := e ∘ stripForm u with hf
  have hfs : ContDiffOn ℝ ∞ f (Punctured.puncturedStrip ({0, h} : Finset ℝ)) :=
    hS ▸ contMDiffOn_iff_contDiffOn.1 (he.comp_contMDiffOn hsm)
  set M : Set (ℝ × ℝ) := (Icc (0 : ℝ) 1 ×ˢ Icc (-R) R) ∩
    {p | ∀ c ∈ ({0, h} : Finset ℝ), 1 / 512 ≤ cornerSize c (equivRealProdCLM.symm p)}
  have hM : IsCompact M := by
    refine (isCompact_Icc.prod isCompact_Icc).inter_right ?_
    simp only [ofPred_forall]
    exact isClosed_biInter fun c _ =>
      isClosed_le continuous_const (contDiff_cornerSize c).continuous
  have hMP : M ⊆ Punctured.puncturedStrip ({0, h} : Finset ℝ) := fun p hp =>
    ⟨⟨hp.1.1, mem_univ _⟩, fun c hc h0 => by
      have := hp.2 c hc
      rw [h0] at this
      norm_num at this⟩
  obtain ⟨M₁, hM₁⟩ := hM.exists_bound_of_continuousOn
    ((hfs.continuousOn_fderivWithin (Punctured.uniqueDiffOn_puncturedStrip _) (by simp)).mono hMP)
  -- the compact parts at the punctures
  set Y : Set (ℝ × ℝ) :=
    (Icc (0 : ℝ) 1 ×ˢ Icc (-R) 0) ∩ {w | Real.exp (2 * π * w.2) ≤ 1 / 16}
  have hY : IsCompact Y :=
    (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le (by fun_prop) continuous_const)
  set O : Set (ℝ × ℝ) := strip ∩ {w | Real.exp (2 * π * w.2) < 1 / 12}
  have hO : UniqueDiffOn ℝ O := TR.uniqueDiffOn_strip.inter Punctured.isOpen_deep
  have hYO : Y ⊆ O := fun w hw => ⟨⟨hw.1.1, mem_univ _⟩,
    (show Real.exp (2 * π * w.2) ≤ 1 / 16 from hw.2).trans_lt (by norm_num)⟩
  have hg : ∀ c ∈ ({0, h} : Finset ℝ),
      ContDiffOn ℝ ∞ (fun q => e (stripForm u (holoMap (cornerInv c) q))) O := fun c hc w hw =>
    (hfs _ (Punctured.cornerInv_mem hC hc hw.1 hw.2).1).comp w
      (Punctured.contDiffAt_cornerInv (by
        have h' : Real.exp (2 * π * w.2) < 1 :=
          (show Real.exp (2 * π * w.2) < 1 / 12 from hw.2).trans (by norm_num)
        nlinarith [Real.exp_lt_one_iff.1 h', Real.pi_pos])).contDiffWithinAt
      fun q hq => (Punctured.cornerInv_mem hC hc hq.1 hq.2).1
  choose! D hD using fun c hc => hY.exists_bound_of_continuousOn
    (((hg c hc).continuousOn_fderivWithin hO (by simp)).mono hYO)
  set M' := max (max (max M₁ (B + B)) (max (D 0) (D h))) 0
  have hM' : M₁ ≤ M' ∧ B + B ≤ M' ∧ ∀ c ∈ ({0, h} : Finset ℝ), D c ≤ M' := by
    refine ⟨(le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)),
      (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)), fun c hc => ?_⟩
    rcases Finset.mem_insert.1 hc with e' | hc'
    · exact e' ▸ (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
    · exact Finset.mem_singleton.1 hc' ▸
        (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨K, hK⟩ : ∃ K : ℝ, 1 ≤ K ∧ (1 / η₀ ≤ K ∧ 1 / η₁ ≤ K ∧ 1 / η₂ ≤ K ∧ 1 / η₃ ≤ K) ∧
      R ≤ K ∧ (C₀ ≤ K ∧ C₁ ≤ K ∧ C₂ ≤ K ∧ C₃ ≤ K) ∧ Real.exp 1 * M' ≤ K :=
    ((eventually_ge_atTop _).and <| ((eventually_ge_atTop _).and <| (eventually_ge_atTop _).and <|
      (eventually_ge_atTop _).and (eventually_ge_atTop _)).and <| (eventually_ge_atTop _).and <|
      ((eventually_ge_atTop _).and <| (eventually_ge_atTop _).and <|
      (eventually_ge_atTop _).and (eventually_ge_atTop _)).and (eventually_ge_atTop _)).exists
  obtain ⟨hK1, ⟨l₀, l₁, l₂, l₃⟩, hKR, ⟨c₀, c₁, c₂, c₃⟩, hKM⟩ := hK
  have hgrad : ∀ c ∈ ({0, h} : Finset ℝ), ∀ w ∈ strip, Real.exp (2 * π * w.2) ≤ 1 / 16 →
      -w.2 < R → ‖fderivWithin ℝ (fun q => e (stripForm u (holoMap (cornerInv c) q))) strip w‖ ≤
        M' := by
    intro c hc w hw hdeep hwR
    have hwY : w ∈ Y := ⟨⟨hw.1, by linarith, (neg_of_exp_le hdeep).le⟩, hdeep⟩
    rw [fderivWithin_of_mem_nhdsWithin (show O ∈ 𝓝[strip] w from mem_nhdsWithin.2
      ⟨_, Punctured.isOpen_deep, (hYO hwY).2, fun _ hq => ⟨hq.2, hq.1⟩⟩)
      (TR.uniqueDiffOn_strip w hw)
      (((hg c hc).differentiableOn (by simp)) w (hYO hwY))]
    exact (hD c hc w hwY).trans (hM'.2.2 c hc)
  refine ⟨K, by linarith, ⟨fun p hp ht => ?_, fun p hp ht => ?_, fun p hp hc => ?_,
    fun w hw hdeep => ?_, fun w hw hdeep => ?_, fun c hc w hw hdeep => ?_⟩⟩
  · rw [show p.2 / K = -(-p.2) / K by ring]
    refine le_mul_exp_of_end (R := R) (M := M') hη₀ hK1 l₀ hKR c₀ hKM (fun hr _ => ?_)
      fun _ => (hd p _ (by simp)).trans hM'.2.1
    rw [show -η₀ * -p.2 = η₀ * p.2 by ring]
    exact (hb₀ p hp.1 (by linarith [hR.1])).1
  · exact le_mul_exp_of_end (R := R) (M := M') hη₃ hK1 l₃ hKR c₃ hKM
      (fun hr _ => (hb₃ p hp.1 (hR.2.1.trans hr)).1) fun _ => (hd p _ (by simp)).trans hM'.2.1
  · have hmid : |p.2| < R ∨ |p.2| < 0 → ‖fderivWithin ℝ f strip p‖ ≤ M' := fun hlt => by
      have h' : |p.2| < R := hlt.resolve_right (abs_nonneg _).not_gt
      have hpP : p ∈ Punctured.puncturedStrip ({0, h} : Finset ℝ) := hS ▸ hp
      rw [fderivWithin_of_mem_nhdsWithin (Punctured.puncturedStrip_mem_nhdsWithin hpP)
        (TR.uniqueDiffOn_strip p hp.1) ((hfs.differentiableOn (by simp)) p hpP)]
      exact (hM₁ p ⟨⟨hp.1.1, abs_le.1 h'.le⟩, fun c hc' => (hc c hc').le⟩).trans hM'.1
    rcases le_total 0 p.2 with ht | ht
    · refine le_mul_exp_of_end (R := R) (M := M') hη₃ hK1 l₃ hKR c₃ hKM (fun hr _ => ?_) hmid
      rw [abs_of_nonneg ht] at hr ⊢
      exact (hb₃ p hp.1 (hR.2.1.trans hr)).2
    · refine le_mul_exp_of_end (R := R) (M := M') hη₀ hK1 l₀ hKR c₀ hKM (fun hr _ => ?_) hmid
      rw [abs_of_nonpos ht] at hr ⊢
      rw [show -η₀ * -p.2 = η₀ * p.2 by ring]
      exact (hb₀ p hp.1 (by linarith [hR.1])).2
  · rw [show w.2 / K = -((-1) * w.2) / K by ring]
    exact le_mul_exp_of_end (R := R) (M := M') hη₁ hK1 l₁ hKR c₁ hKM
      (fun hr _ => (hb₁ w hw (hR.2.2.1.trans hr)).1) fun _ => (hd _ _ (by simp)).trans hM'.2.1
  · rw [show w.2 / K = -((-1) * w.2) / K by ring]
    exact le_mul_exp_of_end (R := R) (M := M') hη₂ hK1 l₂ hKR c₂ hKM
      (fun hr _ => (hb₂ w hw (hR.2.2.2.trans hr)).1) fun _ => (hd _ _ (by simp)).trans hM'.2.1
  · have hcur := hgrad c hc w hw hdeep
    rw [show w.2 / K = -((-1) * w.2) / K by ring]
    rcases Finset.mem_insert.1 hc with rfl | hc'
    · exact le_mul_exp_of_end (R := R) (M := M') hη₁ hK1 l₁ hKR c₁ hKM
        (fun hr _ => (hb₁ w hw (hR.2.2.1.trans hr)).2)
        fun hlt => hcur (by rcases hlt with h1 | h1 <;> linarith [neg_of_exp_le hdeep])
    · obtain rfl := Finset.mem_singleton.1 hc'
      exact le_mul_exp_of_end (R := R) (M := M') hη₂ hK1 l₂ hKR c₂ hKM
        (fun hr _ => (hb₂ w hw (hR.2.2.2.trans hr)).2)
        fun hlt => hcur (by rcases hlt with h1 | h1 <;> linarith [neg_of_exp_le hdeep])

end General

namespace MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}
  (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hio : i ≠ o)

include hij hjl hlo hio in
/-- **The pieces exhaust the rectangles of heights from a fifth on.** -/
theorem exists_mem_rectanglePieceSet
    {P : Fin 4 → ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P m))
    {ς : Fin 4 → ℝ → ℝ} {J : ℝ × ℂ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    (hJ : IsMovedRectangleFamily Δ.nearDiagonal Δ.metric P ς J)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W}
    (he : ContMDiff 𝓘(ℝ, Fin D.d → ℂ) 𝓘(ℝ, W) ∞ e)
    {x y z v : SymmetricProductSpace D.Surface D.d} {h : ℝ} (hh : 1 / 5 ≤ h)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : IsSmoothRectangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) J x y z v h u) :
    ∃ k : ℕ, (h, u) ∈ rectanglePieceSet (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) e (k + 1) J := by
  obtain ⟨hpos, hB, hf⟩ := hu
  obtain ⟨hx, hv, hy, hz⟩ := Δ.rectangle_moved_bounds hij hjl hlo hio hJ hpos hB hP hf he
  obtain ⟨η₁, hη₁, C₁, R₁, hb₁⟩ := hy
  obtain ⟨η₂, hη₂, C₂, R₂, hb₂⟩ := hz
  obtain ⟨K, hK, hp⟩ := exists_isPieceRectangle_of_bounds he hh hf.contMDiffOn_stripForm hx hv
    ⟨η₁, hη₁, C₁, R₁, fun p hp hR => (hb₁ p hp hR).2.2⟩
    ⟨η₂, hη₂, C₂, R₂, fun p hp hR => (hb₂ p hp hR).2.2⟩
  refine ⟨⌈max K h⌉₊, ⟨hh, ?_⟩, x, y, z, v, ⟨hpos, hB, hf⟩, hp.mono hK ?_⟩
  · exact (le_max_right K h).trans ((Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one))
  · exact (le_max_left K h).trans ((Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one))

end MultiAnalyticData

end FloerAnalysis
