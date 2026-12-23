/-
The small triangles at the tops of three waves in bands.
-/
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.FloerAnalysis.HS.SmallTriangles
import Canon.Lemmas.FloerAnalysis.ISO.BandPeriodicClasses
import Canon.Lemmas.FloerAnalysis.ISO.Proofs.BandTriangle
import Canon.Lemmas.FloerAnalysis.Triangle.Multiplicity

/-!
# The triangles at the tops

In every band of a band model of the waves `0`, `r sin` and `u` with `r > 0` there is a small
triangle with its vertices at the three tops, beyond the strip between the core and `u`.
Together they give a class of triangles of index zero at the top generators that avoids the
basepoints and has multiplicity zero off them.

## Main results

* `FloerAnalysis.Isotopy.BandTriangles`, `nonempty_bandTriangles`: the regions and their data.
* `FloerAnalysis.Isotopy.BandTriangles.exists_class`: the class.
* `FloerAnalysis.Isotopy.BandTriangles.compl_subset_closure`: points off regions and circles are
  dense off the regions.
-/

open Set Metric Function HeegaardFloer HeegaardFloer.ClassMaslov
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.Isotopy

variable {D : PointedDiagram} {z Q : Set D.Surface} {G : Fin D.d → ℝ × ℝ → D.Surface} {r : ℝ}
  {u : ℝ × ℝ}

/-- The regions at the tops, with their conformal maps, charts and directions of the edges. -/
structure BandTriangles (h : IsBandModel D z Q G ![0, (r, 0), u]) where
  /-- The regions. -/
  K : Fin D.d → Set D.Surface
  /-- The conformal maps. -/
  Φ : Fin D.d → D.Surface → ℂ
  /-- The inverse maps. -/
  Ψ : Fin D.d → ℂ → D.Surface
  /-- The charts. -/
  φ : Fin D.d → OpenPartialHomeomorph D.Surface ℂ
  /-- The parameters of the first edge. -/
  σa : ℝ → Fin D.d → Circle
  /-- The parameters of the second edge. -/
  σb : ℝ → Fin D.d → Circle
  /-- The parameters of the third edge. -/
  σc : ℝ → Fin D.d → Circle
  /-- The directions of the first edge. -/
  La : ℝ → Fin D.d → ℝ
  /-- The directions of the second edge. -/
  Lb : ℝ → Fin D.d → ℝ
  /-- The directions of the third edge. -/
  Lc : ℝ → Fin D.d → ℝ
  /-- The regions are triangles for the three families. -/
  region : ∀ k, IsTriangleRegion (K k) (⋃ j, range ((bandQuadruple h).curve 1 j))
    ((⋃ j, range ((bandQuadruple h).curve 2 j)) ∪ ⋃ j, range ((bandQuadruple h).curve 3 j))
    (Φ k) (Ψ k)
  /-- Each region lies in its band. -/
  subset_band : ∀ k, K k ⊆ G k '' {p | |p.2| < 1}
  /-- The regions are beyond the strips between the cores and the wave `u`. -/
  notMem_thin : ∀ k i t y, (0 < y ∧ y < wave u t) ∨ (wave u t < y ∧ y < 0) → G i (t, y) ∉ K k
  /-- The charts are in the atlas. -/
  chart_mem : ∀ k, φ k ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω D.Surface
  /-- The charts hold the regions. -/
  subset_source : ∀ k, K k ⊆ (φ k).source
  /-- The vertex of the first and second family. -/
  top₁ : (bandTop h 0 1).1 = SymmetricProductSpace.mk fun k => Ψ k (-Complex.I)
  /-- The vertex of the second and third family. -/
  top₂ : (bandTop h 1 2).1 = SymmetricProductSpace.mk fun k => Ψ k (-1)
  /-- The vertex of the first and third family. -/
  top₃ : (bandTop h 0 2).1 = SymmetricProductSpace.mk fun k => Ψ k Complex.I
  /-- The edges. -/
  edges : ∀ k, IsEdgeTurns (φ k) (Ψ k) ((bandQuadruple h).curve 1 k)
    ((bandQuadruple h).curve 2 k) ((bandQuadruple h).curve 3 k) (fun t => σa t k) (fun t => σb t k)
    (fun t => σc t k) (fun t => La t k) (fun t => Lb t k) (fun t => Lc t k)

/-- **The regions exist.** -/
theorem nonempty_bandTriangles (h : IsBandModel D z Q G ![0, (r, 0), u]) (hr : 0 < r) :
    Nonempty (BandTriangles h) := by
  have hr1 : r < 1 := by simpa [abs_of_pos hr] using h.small 1
  have hu1 : |u.1| + |u.2| < 1 := h.small 2
  have hu : u.2 ≠ 0 := fun e => h.independent (by simp [e])
  set u' := foldWave u u
  have hu' : u'.2 < 0 := foldWave_self_neg hu
  choose G' σ c ε hband hpos hσ hε hG' hwave htop using
    fun k => exists_normalBand (h.bands.isBand k) (G := G) u
  have habs : ∀ k y, |ε k * y| = |y| := fun k y => by
    rcases mul_self_eq_one_iff.1 (hε k) with e | e <;> simp [e]
  have hsmall : ∀ v ∈ ({0, (r, 0), u} : Set (ℝ × ℝ)), |v.1| + |v.2| < 1 := by
    rintro v (rfl | rfl | rfl)
    · simp
    · simpa [abs_of_pos hr] using hr1
    · exact hu1
  -- a point of the normal band on a family
  have hheight : ∀ k v, |v.1| + |v.2| < 1 → ∀ p : ℝ × ℝ, |p.2| < 1 →
      G' k p ∈ (⋃ j, range (bandCurve G v j)) → p.2 = wave (foldWave u v) p.1 := by
    intro k v hv p hp hmem
    simp only [mem_iUnion, h.bands.range_bandCurve, mem_range] at hmem
    obtain ⟨j, t, ht⟩ := hmem
    rw [hG'] at ht
    have hp' : |ε k * p.2| < 1 := by rwa [habs]
    have hv' := (abs_wave_le v t).trans_lt hv
    obtain rfl := h.bands.eq_of_apply_eq j k _ _ hv' hp' ht
    obtain ⟨h2, m, hm⟩ := (h.bands.isBand j).injective _ _ hv' hp' ht
    simp only at h2 hm
    rw [show t = σ j * p.1 + c j + m * (2 * π) by linarith,
      (periodic_wave v).int_mul m _, ← hwave] at h2
    exact (mul_left_cancel₀ (by intro e; simpa [e] using hε j) h2).symm
  have hcurve : ∀ k v, |v.1| + |v.2| < 1 → ∀ t,
      bandCurve G v k (Circle.exp (σ k * t + c k)) = G' k (t, wave (foldWave u v) t) := by
    intro k v hv t
    rw [h.bands.bandCurve_exp hv, hG', ← hwave]
  have hpoint : ∀ k v v', waveArg v v' ≠ π → topPoint G v v' k =
      G' k (waveArg (foldWave u v) (foldWave u v'),
        wave (foldWave u v) (waveArg (foldWave u v) (foldWave u v'))) := fun k v v' hne => by
    rw [topPoint, htop k v v' hne, hG', ← hwave]
  have h0 : wave (0 : ℝ × ℝ) = fun _ => 0 := funext fun t => by simp [wave]
  choose Φ Ψ φ σa σb σc La Lb Lc hreg hφ hsrc hx hv hy hedge using fun k =>
    (hband k).exists_waveTriangle (hpos k) hr hr1 hu' (by rwa [abs_foldWave])
      (A := ⋃ j, range (bandCurve G 0 j))
      (B := (⋃ j, range (bandCurve G (r, 0) j)) ∪ ⋃ j, range (bandCurve G u j))
      (fun p hp hA => by simpa [foldWave_zero, h0] using hheight k 0 (by simp) p hp hA)
      (fun p hp hB => hB.imp
        (fun hB => by
          simpa [foldWave_sine] using hheight k (r, 0) (hsmall _ (by simp)) p hp hB)
        (hheight k u hu1 p hp))
      (ca := bandCurve G 0 k) (cb := bandCurve G (r, 0) k) (cc := bandCurve G u k) (hσ k)
      (fun t => by simpa [foldWave_zero, h0] using hcurve k 0 (by simp) t)
      (fun t => by simpa [foldWave_sine] using hcurve k (r, 0) (hsmall _ (by simp)) t)
      (fun t => hcurve k u hu1 t)
  have hne : ∀ v : ℝ × ℝ, v.2 = 0 → waveArg v u ≠ π := fun v hv e =>
    hu (by simpa [hv] using (Complex.arg_eq_pi_iff.1 e).2)
  refine ⟨{
    K := fun k => G' k '' waveTriangle r u'
    Φ := Φ
    Ψ := Ψ
    φ := φ
    σa := fun t k => σa k t
    σb := fun t k => σb k t
    σc := fun t k => σc k t
    La := fun t k => La k t
    Lb := fun t k => Lb k t
    Lc := fun t k => Lc k t
    region := hreg
    subset_band := ?_
    notMem_thin := ?_
    chart_mem := hφ
    subset_source := hsrc
    top₁ := ?_
    top₂ := ?_
    top₃ := ?_
    edges := hedge }⟩
  · rintro k _ ⟨p, hp, rfl⟩
    exact ⟨_, by simpa [habs] using (mem_waveTriangle_spec hr hr1 hu' hp).2.2.1, (hG' k p).symm⟩
  · rintro k i t y hy ⟨p, hp, e⟩
    have hp' := mem_waveTriangle_spec hr hr1 hu' hp
    rw [hG'] at e
    have hy1 : |y| < 1 := by
      have := abs_lt.1 ((abs_wave_le u t).trans_lt hu1)
      rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_lt] <;> constructor <;> linarith
    have hp1 : |ε k * p.2| < 1 := by rw [habs]; exact hp'.2.2.1
    obtain rfl := h.bands.eq_of_apply_eq k i _ _ hp1 hy1 e
    obtain ⟨h2, m, hm⟩ := (h.bands.isBand k).injective _ _ hp1 hy1 e
    simp only at h2 hm
    rw [show t = σ k * p.1 + c k + (-m : ℤ) * (2 * π) by push_cast; linarith,
      (periodic_wave u).int_mul _ _, ← hwave, ← h2] at hy
    refine hp'.2.2.2 ?_
    rcases mul_self_eq_one_iff.1 (hε k) with e' | e' <;> simp [e'] at hy
    · exact hy
    · rcases hy with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact Or.inr ⟨h4, h3⟩
      · exact Or.inl ⟨h4, h3⟩
  · refine congrArg SymmetricProductSpace.mk (funext fun k => ?_)
    show topPoint G 0 (r, 0) k = _
    rw [hx, hpoint k _ _ (by rw [waveArg_zero_sine hr.le]; exact Real.pi_pos.ne), foldWave_zero,
      foldWave_sine, waveArg_zero_sine hr.le, h0]
  · refine congrArg SymmetricProductSpace.mk (funext fun k => ?_)
    show topPoint G (r, 0) u k = _
    rw [hy, hpoint k _ _ (hne _ rfl), foldWave_sine]
  · refine congrArg SymmetricProductSpace.mk (funext fun k => ?_)
    show topPoint G 0 u k = _
    rw [hv, hpoint k _ _ (hne _ rfl), foldWave_zero, h0]

namespace BandTriangles

variable {h : IsBandModel D z Q G ![0, (r, 0), u]} (T : BandTriangles h)

/-- The regions are pairwise disjoint. -/
theorem disjoint : Pairwise (Function.onFun Disjoint T.K) := fun i j hij => by
  refine disjoint_left.2 fun x hx hx' => hij ?_
  obtain ⟨p, hp, rfl⟩ := T.subset_band i hx
  obtain ⟨q, hq, e⟩ := T.subset_band j hx'
  exact (h.bands.eq_of_apply_eq j i q p hq hp e).symm

/-- A point off the bands is off the regions. -/
theorem notMem_of_mem {p : D.Surface} (hp : p ∈ range D.w ∪ z ∪ Q) (k : Fin D.d) : p ∉ T.K k :=
  fun hk => by
    obtain ⟨q, hq, rfl⟩ := T.subset_band k hk
    exact h.bands.notMem k q hq hp

/-- The products of the edges lie on the tori. -/
theorem mem_torus :
    (∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → (SymmetricProductSpace.mk fun k => T.Ψ k z) ∈
      torus (range ∘ (bandQuadruple h).curve 1)) ∧
    (∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → z.im ≤ 0 → (SymmetricProductSpace.mk fun k => T.Ψ k z) ∈
      torus (range ∘ (bandQuadruple h).curve 2)) ∧
    ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → 0 ≤ z.im → (SymmetricProductSpace.mk fun k => T.Ψ k z) ∈
      torus (range ∘ (bandQuadruple h).curve 3) := by
  have hpi := Real.pi_pos
  have key : ∀ z : ℂ, ‖z‖ = 1 → Complex.exp (z.arg * Complex.I) = z := fun z hz => by
    simpa [hz] using Complex.norm_mul_exp_arg_mul_I z
  refine ⟨fun z hz hre => ⟨_, fun k => ⟨_, ((T.edges k).param_a z.arg ?_).trans
    (by rw [key z hz])⟩, rfl⟩, fun z hz hre him => ?_, fun z hz hre him =>
    ⟨_, fun k => ⟨_, ((T.edges k).param_c z.arg ?_).trans (by rw [key z hz])⟩, rfl⟩⟩
  · exact abs_le.1 (Complex.abs_arg_le_pi_div_two_iff.2 hre)
  · obtain ⟨t, ht, e⟩ : ∃ t ∈ Icc π (3 * π / 2), Complex.exp ((t : ℂ) * Complex.I) = z := by
      set α := (-z).arg
      have h0 : 0 ≤ α := Complex.arg_nonneg_iff.2 (by simpa using him)
      have h1 : α ≤ π / 2 := (abs_le.1 (Complex.abs_arg_le_pi_div_two_iff.2 (by simpa using hre))).2
      refine ⟨α + π, ⟨by linarith, by linarith⟩, ?_⟩
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I, key _ (by simpa using hz)]
      ring
    exact ⟨_, fun k => ⟨_, ((T.edges k).param_b t ht).trans (by rw [e])⟩, rfl⟩
  · refine ⟨?_, Complex.arg_le_pi z⟩
    by_contra hlt
    push Not at hlt
    have h1 : z.re = Real.cos z.arg := by
      rw [Complex.cos_arg (norm_ne_zero_iff.1 (by rw [hz]; exact one_ne_zero)), hz, div_one]
    have h2 := Real.cos_pos_of_mem_Ioo (x := z.arg)
      ⟨by linarith [Complex.arg_nonneg_iff.2 him], hlt⟩
    linarith

/-- **The class at the tops.**  The product of the small triangles gives a class at the three top
generators that avoids the basepoints, has index zero and has multiplicity zero off the
regions. -/
theorem exists_class : ∃ ψ : TriangleClass (torus (range ∘ (bandQuadruple h).curve 1))
    (torus (range ∘ (bandQuadruple h).curve 2)) (torus (range ∘ (bandQuadruple h).curve 3))
    (bandTop h 0 1).1 (bandTop h 1 2).1 (bandTop h 0 2).1,
    IsWFreeTriangle (bandQuadruple h).w ψ ∧
      IsTriangleIndex (range ∘ (bandQuadruple h).curve 1) (range ∘ (bandQuadruple h).curve 2)
        (range ∘ (bandQuadruple h).curve 3) ψ 0 ∧
      ∀ p, (∀ k, p ∉ T.K k) → IsTriangleMultiplicity p ψ 0 := by
  obtain ⟨hta, htb, htc⟩ := T.mem_torus
  obtain ⟨v, hv, hvΨ, -, hmult⟩ :=
    exists_smallTriangle hta htb htc T.top₁ T.top₂ T.top₃ T.region
  refine ⟨Quot.mk _ ⟨v, hv⟩, fun i n => ⟨fun hn => ?_, ?_⟩, ?_, hmult⟩
  · exact isTriangleMultiplicity_unique (fun k =>
      ⟨fun e => (bandQuadruple h).w_notMem i 1 (mem_iUnion.2 ⟨k, e⟩),
        fun e => (bandQuadruple h).w_notMem i 2 (mem_iUnion.2 ⟨k, e⟩),
        fun e => (bandQuadruple h).w_notMem i 3 (mem_iUnion.2 ⟨k, e⟩)⟩) hn
      (hmult _ (T.notMem_of_mem (Or.inl (Or.inl (mem_range_self i)))))
  · rintro rfl
    exact hmult _ (T.notMem_of_mem (Or.inl (Or.inl (mem_range_self i))))
  · exact isTriangleIndex_smallTriangle T.region T.disjoint hvΨ hv T.chart_mem T.subset_source
      ((bandQuadruple h).isCurveFamily_curve 1) ((bandQuadruple h).isCurveFamily_curve 2)
      ((bandQuadruple h).isCurveFamily_curve 3) 1 1 1
      (fun t ht k => (T.edges k).param_a t ht) (fun t ht k => (T.edges k).param_c t ht)
      (fun t ht k => (T.edges k).param_b t ht) (fun k => (T.edges k).cont_a)
      (fun k => (T.edges k).cont_c) (fun k => (T.edges k).cont_b)
      (fun t ht k => (T.edges k).turn_a t ht) (fun t ht k => (T.edges k).turn_c t ht)
      (fun t ht k => (T.edges k).turn_b t ht) (mx := 0) (my := 0) (mv := 0)
      (fun k => by simpa using (T.edges k).vertex_x) (fun k => by simpa using (T.edges k).vertex_y)
      (fun k => by simpa using (T.edges k).vertex_v) fun k => by simp

/-- The points off the regions and off all circles are dense off the regions. -/
theorem compl_subset_closure : (⋃ k, T.K k)ᶜ ⊆
    closure ((⋃ k, T.K k)ᶜ ∩ (⋃ i, ⋃ c, range ((bandQuadruple h).curve i c))ᶜ) := by
  refine (bandQuadruple h).dense_compl_curves.open_subset_closure_inter (isClosed_iUnion_of_finite
    fun k => ?_).isOpen_compl
  exact ((T.region k).image_eq ▸ (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
    (T.region k).inv_continuousOn).isClosed

end BandTriangles

end FloerAnalysis.Isotopy

end
