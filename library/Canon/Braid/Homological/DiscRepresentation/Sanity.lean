import Canon.Braid.Homological.DiscRepresentation
import Canon.Braid.Homological.Representation.Sanity
import Canon.Lemmas.BraidGroup.LoopDegree
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# Tests for the Lawrence–Krammer representation of a marked disc

* A loop of pairs lifts to a path of the covering that ends at the translate of its origin by
  its winding monomial, so that exactly the loops of winding monomial `1` lift to loops; with a
  marked point the covering of the unit disc is path connected.
* The lift fixes every point above every pair of boundary points, so the representation depends
  neither on the two boundary points nor on the point chosen above them.
* For the unit disc the representation is `Braid.coverHomologyRep` in degree two, transported
  by an isomorphism of modules over the group ring; its values are inherited.
* A disc of centre `1 + I` and radius `3` and a square are marked discs; the whole plane is none,
  and no marked point lies on the boundary.
-/

namespace Braid.MarkedDiscSanity

open CategoryTheory unitInterval MarkedDisc

section General

variable (D : MarkedDisc)

/-- The class of a homeomorphism acts by the map that its lift induces on the second homology. -/
theorem coverHomologyRep_mk (h : D.homeoGroup) (v : D.coverHomology) :
    (D.coverHomologyRep (QuotientGroup.mk h)).val v =
      D.homologyMap ℤ (D.lift h : D.Cover ≃ₜ D.Cover) v :=
  rfl

/-- The element `g` of the group ring acts by the map that the covering transformation induces. -/
theorem of_smul (g : Multiplicative (ℤ × ℤ)) (v : D.coverHomology) :
    MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) g • v =
      D.homologyMap ℤ (D.deck g : D.Cover ≃ₜ D.Cover) v := by
  show (D.deckRep ℤ).asAlgebraHom (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) g) v = _
  rw [Representation.asAlgebraHom_of]
  rfl

/-- The lift lies above the action on pairs. -/
theorem proj_lift (h : D.homeoGroup) (x : D.Cover) :
    D.proj (D.lift h x) = D.configMap h (D.proj x) :=
  (D.isLift_liftFun h).2.1 x

/-- The lift fixes the base point. -/
theorem lift_coverBase (h : D.homeoGroup) : D.lift h D.coverBase = D.coverBase :=
  (D.isLift_liftFun h).2.2.2

/-- The base point lies above the pair `{d₁, d₂}`. -/
theorem proj_coverBase : D.proj D.coverBase = D.configBase :=
  rfl

/-- The lift is the only continuous map over the action that commutes with the covering
transformations and fixes the base point. -/
theorem lift_unique (h : D.homeoGroup) (F : D.Cover → D.Cover) (hF : Continuous F)
    (hp : ∀ x, D.proj (F x) = D.configMap h (D.proj x))
    (hd : ∀ a x, F (D.deck a x) = D.deck a (F x)) (hb : F D.coverBase = D.coverBase)
    (x : D.Cover) : F x = D.lift h x :=
  congrFun (IsLift.unique ⟨hF, hp, hd, hb⟩ (D.isLift_liftFun h)) x

/-- The covering transformation `q` adds `2 π i` to the first logarithm only. -/
theorem deck_q (x : D.Cover) :
    (D.deck (Multiplicative.ofAdd (1, 0)) x).1.2 =
      (x.1.2.1 + 2 * Real.pi * Complex.I, x.1.2.2) := by
  show ((x.1.2.1 + ((1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I)),
    (x.1.2.2 + ((0 : ℤ) : ℂ) * (2 * Real.pi * Complex.I))) = _
  simp

/-- The covering transformation `t` adds `2 π i` to the second logarithm only. -/
theorem deck_t (x : D.Cover) :
    (D.deck (Multiplicative.ofAdd (0, 1)) x).1.2 =
      (x.1.2.1, x.1.2.2 + 2 * Real.pi * Complex.I) := by
  show ((x.1.2.1 + ((0 : ℤ) : ℂ) * (2 * Real.pi * Complex.I)),
    (x.1.2.2 + ((1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I))) = _
  simp

/-- **The covering is the one of `φ`.**  A lift of a loop `γ` at the base configuration ends at
the translate of its origin by the winding monomial of `γ`. -/
theorem lift_end_eq_windingHom (γ : Path D.configBase D.configBase) (Γ : C(I, D.Cover))
    (hΓ : ∀ s, D.proj (Γ s) = γ s) :
    Γ 1 = D.deck (BraidGroup.windingHom D.marks D.configBase
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) (Γ 0) := by
  obtain ⟨g, hg⟩ := Complex.LogPairCover.exists_deck_eq _ _ (Γ 0) (Γ 1)
    (show D.proj (Γ 0) = D.proj (Γ 1) by rw [hΓ, hΓ, γ.source, γ.target])
  have hg' : D.deck g (Γ 0) = Γ 1 := hg
  suffices h : BraidGroup.windingHom D.marks D.configBase
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = g by rw [h, hg']
  have hU : Continuous fun s => (Γ s).1.2.1 :=
    continuous_fst.comp (continuous_snd.comp (continuous_subtype_val.comp Γ.continuous))
  have hV : Continuous fun s => (Γ s).1.2.2 :=
    continuous_snd.comp (continuous_snd.comp (continuous_subtype_val.comp Γ.continuous))
  have hU1 : (Γ 1).1.2.1 = (Γ 0).1.2.1 + ((Multiplicative.toAdd g).1 : ℂ) *
      (2 * Real.pi * Complex.I) := by rw [← hg']; rfl
  have hV1 : (Γ 1).1.2.2 = (Γ 0).1.2.2 + ((Multiplicative.toAdd g).2 : ℂ) *
      (2 * Real.pi * Complex.I) := by rw [← hg']; rfl
  have ha := BraidGroup.loopDegree_eq_ofAdd_of_exp_lift
    (γ.map (BraidGroup.punctureProduct (D := D.carrier) D.marks).continuous) ⟨_, hU⟩
    (fun s => (Γ s).2.1.trans (congrArg (fun c =>
      ((BraidGroup.punctureProduct (D := D.carrier) D.marks c : {z : ℂ // z ≠ 0}) : ℂ)) (hΓ s)))
    (Multiplicative.toAdd g).1 (by simp only [ContinuousMap.coe_mk]; rw [hU1]; ring)
  have hb := BraidGroup.loopDegree_eq_ofAdd_of_exp_lift
    (γ.map (BraidGroup.discriminant (D := D.carrier) D.marks).continuous) ⟨_, hV⟩
    (fun s => (Γ s).2.2.trans (congrArg (fun c =>
      ((BraidGroup.discriminant (D := D.carrier) D.marks c : {z : ℂ // z ≠ 0}) : ℂ)) (hΓ s)))
    (Multiplicative.toAdd g).2 (by simp only [ContinuousMap.coe_mk]; rw [hV1]; ring)
  refine Multiplicative.toAdd.injective (Prod.ext ?_ ?_)
  · exact congrArg Multiplicative.toAdd ha
  · exact congrArg Multiplicative.toAdd hb

/-- A loop at the base configuration lifts to a loop exactly when its winding monomial is `1`. -/
theorem lift_closed_iff (γ : Path D.configBase D.configBase) (Γ : C(I, D.Cover))
    (hΓ : ∀ s, D.proj (Γ s) = γ s) :
    Γ 1 = Γ 0 ↔ BraidGroup.windingHom D.marks D.configBase
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = 1 := by
  rw [lift_end_eq_windingHom D γ Γ hΓ]
  constructor
  · exact fun h => Complex.LogPairCover.eq_one_of_deck_eq _ _ h
  · intro h
    rw [h, map_one, Homeomorph.one_apply]

/-- A chart sends the frontier to the unit circle. -/
theorem norm_chart_eq_one {z : D.carrier} (hz : (z : ℂ) ∈ frontier D.carrier) :
    ‖(D.chart z : ℂ)‖ = 1 := by
  classical
  refine le_antisymm (mem_closedBall_zero_iff.1 (D.chart z).2) (not_lt.1 fun hlt => hz.2 ?_)
  let f : ℂ → ℂ := fun w =>
    if h : w ∈ Metric.closedBall (0 : ℂ) 1 then (D.chart.symm ⟨w, h⟩ : ℂ) else 0
  have hf : (Metric.closedBall (0 : ℂ) 1).domRestrict f = fun w => (D.chart.symm w : ℂ) :=
    funext fun w => dif_pos w.2
  have hc : ContinuousOn f (Metric.closedBall (0 : ℂ) 1) := by
    rw [continuousOn_iff_continuous_domRestrict, hf]
    exact continuous_subtype_val.comp D.chart.symm.continuous
  have hi : Set.InjOn f (Metric.ball (0 : ℂ) 1) := by
    intro a ha b hb hab
    simp only [f, dif_pos (Metric.ball_subset_closedBall ha),
      dif_pos (Metric.ball_subset_closedBall hb)] at hab
    exact congrArg Subtype.val (D.chart.symm.injective (Subtype.ext hab))
  have hopen : IsOpen (f '' Metric.ball (0 : ℂ) 1) :=
    Brouwer.isOpen_image_of_injOn Metric.isOpen_ball
      (hc.mono Metric.ball_subset_closedBall) hi
  refine interior_maximal ?_ hopen ⟨(D.chart z : ℂ), mem_ball_zero_iff.2 hlt, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    simp only [f, dif_pos (Metric.ball_subset_closedBall ha)]
    exact (D.chart.symm ⟨a, _⟩).2
  · simp only [f, dif_pos (D.chart z).2]
    simp

/-- The boundary point with angle `θ` in the chart. -/
noncomputable def circlePoint (θ : ℝ) : D.carrier :=
  D.chart.symm ⟨Complex.exp (θ * Complex.I),
    mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I θ).le⟩

/-- The points of given angle lie on the boundary. -/
theorem circlePoint_mem_frontier (θ : ℝ) : (circlePoint D θ : ℂ) ∈ frontier D.carrier :=
  Complex.mem_frontier_of_norm_chart_eq_one D.chart
    (by simp [circlePoint, Complex.norm_exp_ofReal_mul_I])

/-- Every boundary point has an angle. -/
theorem exists_circlePoint {z : D.carrier} (hz : (z : ℂ) ∈ frontier D.carrier) :
    ∃ θ : ℝ, circlePoint D θ = z := by
  refine ⟨Complex.arg (D.chart z), ?_⟩
  rw [circlePoint, Homeomorph.symm_apply_eq]
  refine Subtype.ext ?_
  have h := Complex.norm_mul_exp_arg_mul_I (D.chart z : ℂ)
  rw [norm_chart_eq_one D hz, Complex.ofReal_one, one_mul] at h
  exact h

/-- The points of angles `α` and `α + g` differ when `0 < g < 2 π`. -/
theorem circlePoint_ne (α : ℝ) {g : ℝ} (hg : g ∈ Set.Ioo 0 (2 * Real.pi)) :
    circlePoint D α ≠ circlePoint D (α + g) := by
  intro h
  have h' : Complex.exp (α * Complex.I) = Complex.exp (((α + g : ℝ) : ℂ) * Complex.I) :=
    congrArg Subtype.val (D.chart.symm.injective h)
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h'.symm
  have hg' : g = n * (2 * Real.pi) := by
    have := congrArg Complex.im hn
    simp at this
    linarith
  have h1 : (0 : ℝ) < n := by
    by_contra hcon
    nlinarith [hg.1, Real.pi_pos]
  have h2 : (n : ℝ) < 1 := by
    by_contra hcon
    nlinarith [hg.2, Real.pi_pos]
  have h3 : (0 : ℤ) < n := by exact_mod_cast h1
  have h4 : n < 1 := by exact_mod_cast h2
  omega

/-- Two distinct points of the boundary have angles `α` and `α + g` with `0 < g < 2 π`. -/
theorem exists_angles {x y : D.carrier} (hx : (x : ℂ) ∈ frontier D.carrier)
    (hy : (y : ℂ) ∈ frontier D.carrier) (hxy : x ≠ y) :
    ∃ α : ℝ, ∃ g ∈ Set.Ioo 0 (2 * Real.pi), circlePoint D α = x ∧ circlePoint D (α + g) = y := by
  obtain ⟨α, hα⟩ := exists_circlePoint D hx
  obtain ⟨β, hβ⟩ := exists_circlePoint D hy
  set g := toIcoMod Real.two_pi_pos 0 (β - α) with hg
  have hmem := toIcoMod_mem_Ico Real.two_pi_pos 0 (β - α)
  have hper : circlePoint D (α + g) = y := by
    rw [← hβ]
    unfold circlePoint
    congr 2
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-toIcoDiv Real.two_pi_pos 0 (β - α), ?_⟩
    rw [hg, ← self_sub_toIcoDiv_zsmul]
    simp only [zsmul_eq_mul]
    push_cast
    ring
  refine ⟨α, g, ⟨lt_of_le_of_ne hmem.1 fun h => hxy ?_, by simpa using hmem.2⟩, hα, hper⟩
  rw [← hα, ← hper, ← h, add_zero]

/-- The lift fixes every point above every pair of distinct boundary points, not only the chosen
point above `{d₁, d₂}`. -/
theorem lift_eq_self_of_boundary_pair (h : D.homeoGroup) (x : D.Cover) {z w : D.Unmarked}
    (hzw : z ≠ w) (hz : (z : ℂ) ∈ frontier D.carrier) (hw : (w : ℂ) ∈ frontier D.carrier)
    (hx : D.proj x = .mk z w hzw) : D.lift h x = x := by
  obtain ⟨α₀, g₀, hg₀, hα₀, hβ₀⟩ := exists_angles D
    (x := ⟨z, z.2.1⟩) (y := ⟨w, w.2.1⟩) hz hw
    (fun e => hzw (Subtype.ext (congrArg (fun v : D.carrier => (v : ℂ)) e)))
  obtain ⟨α₁, g₁, hg₁, hα₁, hβ₁⟩ := exists_angles D
    (x := ⟨D.d₁, (D.mem_unmarked_of_mem_frontier D.d₁_mem).1⟩)
    (y := ⟨D.d₂, (D.mem_unmarked_of_mem_frontier D.d₂_mem).1⟩) D.d₁_mem D.d₂_mem
    (fun e => D.d₁_ne_d₂ (congrArg (fun v : D.carrier => (v : ℂ)) e))
  let a : C(I, ℝ) := ⟨fun s => (1 - s) * α₀ + s * α₁, by fun_prop⟩
  let g : C(I, ℝ) := ⟨fun s => (1 - s) * g₀ + s * g₁, by fun_prop⟩
  have hg : ∀ s, g s ∈ Set.Ioo 0 (2 * Real.pi) := fun s =>
    (convex_Ioo (0 : ℝ) (2 * Real.pi)) hg₀ hg₁ (sub_nonneg.2 s.2.2) s.2.1 (sub_add_cancel _ _)
  let pt : ℝ → D.Unmarked := fun θ =>
    ⟨circlePoint D θ, D.mem_unmarked_of_mem_frontier (circlePoint_mem_frontier D θ)⟩
  have hpt : Continuous pt := by
    refine Continuous.subtype_mk (continuous_subtype_val.comp (D.chart.symm.continuous.comp ?_)) _
    exact (by fun_prop : Continuous fun θ : ℝ => Complex.exp (θ * Complex.I)).subtype_mk _
  have hne : ∀ s, pt (a s) ≠ pt (a s + g s) := fun s e =>
    circlePoint_ne D (a s) (hg s) (Subtype.ext (congrArg (fun v : D.Unmarked => (v : ℂ)) e))
  let γ : C(I, D.Config) := ⟨fun s => .mk (pt (a s)) (pt (a s + g s)) (hne s),
    continuous_quot_mk.comp (((hpt.comp a.continuous).prodMk
      (hpt.comp (a.continuous.add g.continuous))).subtype_mk _)⟩
  have hγ0 : γ 0 = D.proj x := by
    rw [hx]
    refine congrArg (Quot.mk _) (Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)))
    · show (circlePoint D (a 0) : ℂ) = z
      simp [a, hα₀]
    · show (circlePoint D (a 0 + g 0) : ℂ) = w
      simp [a, g, hβ₀]
  have hγ1 : γ 1 = D.configBase := by
    refine congrArg (Quot.mk _) (Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)))
    · show (circlePoint D (a 1) : ℂ) = D.d₁
      simp [a, hα₁]
    · show (circlePoint D (a 1 + g 1) : ℂ) = D.d₂
      simp [a, g, hβ₁]
  have hfix : ∀ s, D.configMap h (γ s) = γ s := fun s =>
    congrArg (Quot.mk _) (Subtype.ext (Prod.ext
      (Subtype.ext (congrArg (fun v : D.carrier => (v : ℂ))
        (h.2.1 _ (circlePoint_mem_frontier D _))))
      (Subtype.ext (congrArg (fun v : D.carrier => (v : ℂ))
        (h.2.1 _ (circlePoint_mem_frontier D _))))))
  obtain ⟨Γ, hΓ0, hΓ⟩ := Complex.LogPairCover.exists_path_lift _ _ γ x hγ0.symm
  have hΓ' : ∀ s, D.proj (Γ s) = γ s := hΓ
  have hpΓ : ∀ s, D.proj (D.lift h (Γ s)) = D.proj (Γ s) := fun s => by
    rw [proj_lift, hΓ', hfix]
  -- a difference of logarithms with values in `2 π i ℤ` is constant along the path
  have hcoord : ∀ c : D.Cover → ℂ, Continuous c →
      (∀ p q : D.Cover, D.proj p = D.proj q → Complex.exp (c p) = Complex.exp (c q)) →
      c (D.lift h (Γ 1)) = c (Γ 1) → c (D.lift h (Γ 0)) = c (Γ 0) := by
    intro c hc hcexp h1
    have hcont : Continuous fun s => c (D.lift h (Γ s)) - c (Γ s) :=
      (hc.comp ((D.lift h).continuous.comp Γ.continuous)).sub (hc.comp Γ.continuous)
    have h01 := Complex.eq_of_continuous_of_forall_exists_int_mul hcont (fun s => by
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (hcexp _ _ (hpΓ s))
      exact ⟨n, by rw [hn]; ring⟩) 0 1
    rw [h1, sub_self] at h01
    exact sub_eq_zero.1 h01
  have hbase : D.lift h (Γ 1) = Γ 1 := by
    obtain ⟨b, hb⟩ := Complex.LogPairCover.exists_deck_eq _ _ D.coverBase (Γ 1)
      (show D.proj D.coverBase = D.proj (Γ 1) by rw [hΓ', hγ1]; rfl)
    have hb' : D.deck b D.coverBase = Γ 1 := hb
    rw [← hb', lift_deck, lift_coverBase]
  rw [← hΓ0]
  refine Subtype.ext (Prod.ext (hpΓ 0) (Prod.ext ?_ ?_))
  · refine hcoord (fun p => p.1.2.1)
      (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)) (fun p q hpq => ?_)
      (by rw [hbase])
    rw [p.2.1, q.2.1, show p.1.1 = q.1.1 from hpq]
  · refine hcoord (fun p => p.1.2.2)
      (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)) (fun p q hpq => ?_)
      (by rw [hbase])
    rw [p.2.2, q.2.2, show p.1.1 = q.1.1 from hpq]

/-- The same disc and marked points with another pair of boundary points. -/
abbrev withBoundaryPair {e₁ e₂ : ℂ} (h₁ : e₁ ∈ frontier D.carrier)
    (h₂ : e₂ ∈ frontier D.carrier) (he : e₁ ≠ e₂) : MarkedDisc where
  __ := D
  d₁ := e₁
  d₂ := e₂
  d₁_mem := h₁
  d₂_mem := h₂
  d₁_ne_d₂ := he

/-- **The choice of `d₁`, `d₂` is harmless.**  With another pair of boundary points the lifts,
and so the representation, are unchanged. -/
theorem lift_withBoundaryPair {e₁ e₂ : ℂ} (h₁ : e₁ ∈ frontier D.carrier)
    (h₂ : e₂ ∈ frontier D.carrier) (he : e₁ ≠ e₂) (h : D.homeoGroup) (x : D.Cover) :
    (withBoundaryPair D h₁ h₂ he).lift h x = D.lift h x :=
  (lift_unique (withBoundaryPair D h₁ h₂ he) h (D.lift h) (D.lift h).continuous (proj_lift D h)
    (D.lift_deck h)
    (lift_eq_self_of_boundary_pair D h (withBoundaryPair D h₁ h₂ he).coverBase _ h₁ h₂ rfl)
    x).symm

/-- The representation with another pair of boundary points is the same representation. -/
theorem coverHomologyRep_withBoundaryPair {e₁ e₂ : ℂ} (h₁ : e₁ ∈ frontier D.carrier)
    (h₂ : e₂ ∈ frontier D.carrier) (he : e₁ ≠ e₂) (h : D.homeoGroup) (v : D.coverHomology) :
    ((withBoundaryPair D h₁ h₂ he).coverHomologyRep (QuotientGroup.mk h)).val v =
      (D.coverHomologyRep (QuotientGroup.mk h)).val v := by
  show D.homologyMap ℤ
      ((show D.Cover ≃ₜ D.Cover from (withBoundaryPair D h₁ h₂ he).lift h) : C(D.Cover, D.Cover)) v =
    D.homologyMap ℤ (D.lift h : D.Cover ≃ₜ D.Cover) v
  congr 2
  exact ContinuousMap.ext (lift_withBoundaryPair D h₁ h₂ he h)

end General

section UnitDisc

variable (P : Finset (Metric.ball (0 : ℂ) 1))

/-- The unit disc with the marked points `P` and the boundary points of `Braid.PairConfig.base`. -/
noncomputable abbrev ofUnitDisc : MarkedDisc where
  carrier := Metric.closedBall (0 : ℂ) 1
  nonempty_chart := ⟨Homeomorph.refl _⟩
  marks := P.map ⟨Subtype.val, Subtype.val_injective⟩
  marks_subset := by
    rw [interior_closedBall _ one_ne_zero, Finset.coe_map]
    rintro _ ⟨p, -, rfl⟩
    exact p.2
  d₁ := baseWest
  d₂ := baseEast
  d₁_mem := by
    rw [frontier_closedBall _ one_ne_zero, mem_sphere_zero_iff_norm]; exact norm_baseWest
  d₂_mem := by
    rw [frontier_closedBall _ one_ne_zero, mem_sphere_zero_iff_norm]; exact norm_baseEast
  d₁_ne_d₂ := baseWest_ne_baseEast

/-- The marked points are those of `Braid.punctures`. -/
theorem mem_marks (z : ℂ) : z ∈ (ofUnitDisc P).marks ↔ z ∈ punctures P := by
  simp [punctures]

/-- The homeomorphisms are those of `Braid.discHomeoGroup`. -/
theorem homeoGroup_ofUnitDisc : (ofUnitDisc P).homeoGroup = discHomeoGroup P := by
  ext h
  constructor
  · intro hh
    refine ⟨fun z hz => hh.1 z ?_, fun z => by rw [← mem_marks, ← mem_marks]; exact hh.2 z⟩
    rw [frontier_closedBall _ one_ne_zero, mem_sphere_zero_iff_norm]
    exact hz
  · intro hh
    refine ⟨fun z hz => hh.1 z ?_, fun z => by rw [mem_marks, mem_marks]; exact hh.2 z⟩
    rw [frontier_closedBall _ one_ne_zero, mem_sphere_zero_iff_norm] at hz
    exact hz

/-- A member of `Braid.discHomeoGroup P` as a homeomorphism of the marked unit disc. -/
noncomputable def member (h : discHomeoGroup P) : (ofUnitDisc P).homeoGroup :=
  ⟨h.1, by rw [homeoGroup_ofUnitDisc]; exact h.2⟩

/-- The two configuration spaces of the unit disc are the same. -/
noncomputable def configHomeo : PairConfig P ≃ₜ (ofUnitDisc P).Config where
  toFun := Quotient.lift
    (fun w : orderedConfig P => UnorderedConfigTwo.mk (X := (ofUnitDisc P).Unmarked)
      ⟨w.1.1, w.1.1.2, fun h => w.2.1 ((mem_marks P _).1 h)⟩
      ⟨w.1.2, w.1.2.2, fun h => w.2.2.1 ((mem_marks P _).1 h)⟩
      fun e => w.2.2.2 (Subtype.ext
        (congrArg (fun z : (ofUnitDisc P).Unmarked => (z : ℂ)) e)))
    (by
      rintro a b (hab | hab)
      · obtain rfl : a = b := Subtype.ext hab
        rfl
      · refine Quot.sound (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
        · exact congrArg (fun z : Metric.closedBall (0 : ℂ) 1 => (z : ℂ)) (congrArg Prod.snd hab).symm
        · exact congrArg (fun z : Metric.closedBall (0 : ℂ) 1 => (z : ℂ)) (congrArg Prod.fst hab).symm)
  invFun := Quot.lift
    (fun w => PairConfig.mk P ⟨w.1.1, w.1.1.2.1⟩ ⟨w.1.2, w.1.2.2.1⟩
      (fun h => w.1.1.2.2 ((mem_marks P _).2 h)) (fun h => w.1.2.2.2 ((mem_marks P _).2 h))
      fun e => w.2 (Subtype.ext
        (congrArg (fun z : Metric.closedBall (0 : ℂ) 1 => (z : ℂ)) e)))
    (by
      rintro a b hab
      exact Quotient.sound (Or.inr (by simp [hab])))
  left_inv c := by induction c using Quotient.inductionOn with | _ w => rfl
  right_inv c := by induction c using Quot.inductionOn with | _ w => rfl
  continuous_toFun := by
    refine Continuous.quotient_lift (continuous_quot_mk.comp ?_) _
    fun_prop
  continuous_invFun := by
    refine continuous_quot_lift _ (continuous_quotient_mk'.comp ?_)
    fun_prop

/-- The functions defining the two coverings agree. -/
theorem punctureProduct_configHomeo (c : PairConfig P) :
    ((ofUnitDisc P).turnsAboutMarks (configHomeo P c) : ℂ) = PairConfig.punctureProd P c ∧
      ((ofUnitDisc P).turnsAboutEachOther (configHomeo P c) : ℂ) = PairConfig.sepSq P c := by
  induction c using Quotient.inductionOn with
  | _ w => exact ⟨Finset.prod_map P _ _, rfl⟩

/-- The two coverings of the unit disc are the same. -/
noncomputable def coverHomeo : LKCover P ≃ₜ (ofUnitDisc P).Cover where
  toFun x := ⟨(configHomeo P x.1.1, x.1.2),
    x.2.1.trans (punctureProduct_configHomeo P _).1.symm,
    x.2.2.trans (punctureProduct_configHomeo P _).2.symm⟩
  invFun y := ⟨((configHomeo P).symm y.1.1, y.1.2),
    y.2.1.trans (by
      rw [← (punctureProduct_configHomeo P _).1, Homeomorph.apply_symm_apply]),
    y.2.2.trans (by
      rw [← (punctureProduct_configHomeo P _).2, Homeomorph.apply_symm_apply])⟩
  left_inv x := Subtype.ext (Prod.ext ((configHomeo P).symm_apply_apply _) rfl)
  right_inv y := Subtype.ext (Prod.ext ((configHomeo P).apply_symm_apply _) rfl)
  continuous_toFun := (((configHomeo P).continuous.comp
    (continuous_fst.comp continuous_subtype_val)).prodMk
    (continuous_snd.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun := (((configHomeo P).symm.continuous.comp
    (continuous_fst.comp continuous_subtype_val)).prodMk
    (continuous_snd.comp continuous_subtype_val)).subtype_mk _

/-- The comparison carries covering transformations to covering transformations. -/
theorem coverHomeo_deck (g : Multiplicative (ℤ × ℤ)) (x : LKCover P) :
    coverHomeo P (LKCover.deck P g x) = (ofUnitDisc P).deck g (coverHomeo P x) :=
  rfl

/-- The comparison carries the base point to the base point. -/
theorem coverHomeo_base : coverHomeo P (LKCover.base P) = (ofUnitDisc P).coverBase := by
  have h := punctureProduct_configHomeo P (PairConfig.base P)
  have hc : configHomeo P (PairConfig.base P) = (ofUnitDisc P).configBase := rfl
  refine Subtype.ext (Prod.ext hc (Prod.ext ?_ ?_))
  · show Complex.log (PairConfig.punctureProd P (PairConfig.base P)) = Complex.log _
    rw [← h.1, hc]
  · show Complex.log (PairConfig.sepSq P (PairConfig.base P)) = Complex.log _
    rw [← h.2, hc]

/-- The comparison carries lifts to lifts. -/
theorem coverHomeo_lift (h : discHomeoGroup P) (x : LKCover P) :
    coverHomeo P (LKCover.lift P h x) = (ofUnitDisc P).lift (member P h) (coverHomeo P x) := by
  have key := lift_unique (ofUnitDisc P) (member P h)
    (fun y => coverHomeo P (LKCover.lift P h ((coverHomeo P).symm y)))
    (by fun_prop) (fun y => ?_) (fun a y => ?_) ?_ (coverHomeo P x)
  · simpa using key
  · show configHomeo P (LKCover.proj P (LKCover.lift P h ((coverHomeo P).symm y))) = _
    rw [RepresentationSanity.proj_lift]
    have hy : (ofUnitDisc P).proj y = configHomeo P (LKCover.proj P ((coverHomeo P).symm y)) :=
      ((configHomeo P).apply_symm_apply _).symm
    rw [hy]
    induction LKCover.proj P ((coverHomeo P).symm y) using Quotient.inductionOn with
    | _ w => rfl
  · have hs : (coverHomeo P).symm ((ofUnitDisc P).deck a y) =
        LKCover.deck P a ((coverHomeo P).symm y) := by
      apply (coverHomeo P).injective
      rw [coverHomeo_deck, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
    show coverHomeo P (LKCover.lift P h ((coverHomeo P).symm ((ofUnitDisc P).deck a y))) = _
    rw [hs, LKCover.lift_deck, coverHomeo_deck]
  · show coverHomeo P (LKCover.lift P h ((coverHomeo P).symm _)) = _
    rw [← coverHomeo_base, Homeomorph.symm_apply_apply, RepresentationSanity.lift_base]

/-- The isomorphism of groups induced on homology. -/
noncomputable def homologyEquiv : coverHomology P 2 ≃+ (ofUnitDisc P).coverHomology :=
  (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 2).obj (ModuleCat.of ℤ ℤ)).mapIso
    (TopCat.isoOfHomeo (coverHomeo P))).toLinearEquiv.toAddEquiv

/-- The isomorphism intertwines self-maps that the comparison intertwines. -/
theorem homologyEquiv_map (f : C(LKCover P, LKCover P))
    (f' : C((ofUnitDisc P).Cover, (ofUnitDisc P).Cover))
    (hf : ∀ x, coverHomeo P (f x) = f' (coverHomeo P x)) (v : coverHomology P 2) :
    homologyEquiv P (coverHomologyMap P ℤ 2 f v) =
      (ofUnitDisc P).homologyMap ℤ f' (homologyEquiv P v) := by
  let F := (AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 2).obj (ModuleCat.of ℤ ℤ)
  have h : TopCat.ofHom f ≫ (TopCat.isoOfHomeo (coverHomeo P)).hom =
      (TopCat.isoOfHomeo (coverHomeo P)).hom ≫ TopCat.ofHom f' := TopCat.ext hf
  have h' := congrArg F.map h
  rw [F.map_comp, F.map_comp] at h'
  exact congrArg (fun φ => φ.hom v) h'

/-- The isomorphism is linear over the group ring. -/
theorem homologyEquiv_smul (a : MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))
    (v : coverHomology P 2) : homologyEquiv P (a • v) = a • homologyEquiv P v := by
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    rw [RepresentationSanity.of_smul, of_smul]
    exact homologyEquiv_map P _ _ (coverHomeo_deck P g) v
  | add a b ha hb => rw [add_smul, add_smul, map_add, ha, hb]
  | smul n a ha => rw [smul_assoc, smul_assoc, map_zsmul, ha]

/-- **The unit disc gives back `Braid.coverHomologyRep`.**  The isomorphism of modules carries the
action of a braid there to the action of the same braid here. -/
theorem coverHomologyRep_ofUnitDisc (h : discHomeoGroup P) (v : coverHomology P 2) :
    homologyEquiv P ((coverHomologyRep P 2 (QuotientGroup.mk h)).val v) =
      ((ofUnitDisc P).coverHomologyRep (QuotientGroup.mk (member P h))).val (homologyEquiv P v) :=
  homologyEquiv_map P _ _ (coverHomeo_lift P h) v

/-- With a marked point the covering of the unit disc is path connected. -/
theorem pathConnectedSpace_cover (hP : P.Nonempty) :
    PathConnectedSpace (ofUnitDisc P).Cover := by
  have := LKCoverSanity.pathConnectedSpace_of_nonempty hP
  exact (coverHomeo P).surjective.pathConnectedSpace (coverHomeo P).continuous

/-- With four marked points the half twist `σ₀` moves a class of the second homology. -/
theorem exists_coverHomologyRep_ne :
    ∃ v : (ofUnitDisc (standardPunctures 4)).coverHomology,
      ((ofUnitDisc (standardPunctures 4)).coverHomologyRep
        (QuotientGroup.mk (member _ (halfTwist 4 0)))).val v ≠ v := by
  obtain ⟨v, hv⟩ := RepresentationSanity.exists_coverHomologyRep_halfTwist_two_ne
  refine ⟨homologyEquiv _ v, fun h => hv ?_⟩
  rw [← coverHomologyRep_ofUnitDisc] at h
  exact (homologyEquiv _).injective h

/-- With four marked points `t` moves a class of the second homology. -/
theorem exists_t_smul_ne :
    ∃ v : (ofUnitDisc (standardPunctures 4)).coverHomology,
      MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (0, 1)) • v ≠ v := by
  obtain ⟨v, hv⟩ := RepresentationSanity.exists_t_smul_two_ne
  refine ⟨homologyEquiv _ v, fun h => hv ?_⟩
  rw [← homologyEquiv_smul] at h
  exact (homologyEquiv _).injective h

/-- In some disc a braid moves a class of the second homology of the covering. -/
theorem exists_disc_coverHomologyRep_ne :
    ∃ (D : MarkedDisc) (b : D.BraidGroup) (v : D.coverHomology),
      (D.coverHomologyRep b).val v ≠ v :=
  ⟨_, _, exists_coverHomologyRep_ne⟩

/-- In some disc the variable `t` moves a class of the second homology of the covering. -/
theorem exists_disc_t_smul_ne :
    ∃ (D : MarkedDisc) (v : D.coverHomology),
      MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (0, 1)) • v ≠ v :=
  ⟨_, exists_t_smul_ne⟩

/-- The full twist acts as multiplication by `q ^ (2 n) t ^ 2`. -/
theorem coverHomologyRep_fullTwist {r : ℝ} (hr : r < 1) (hP : ∀ p ∈ P, ‖(p : ℂ)‖ ≤ r)
    (v : (ofUnitDisc P).coverHomology) :
    ((ofUnitDisc P).coverHomologyRep (QuotientGroup.mk (member P (boundaryTwist P hr hP)))).val v =
      (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (1, 0)) ^ (2 * P.card) *
        MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (0, 1)) ^ 2) • v := by
  obtain ⟨w, rfl⟩ := (homologyEquiv P).surjective v
  rw [← coverHomologyRep_ofUnitDisc, ← homologyEquiv_smul,
    RepresentationSanity.coverHomologyRep_boundaryTwist]

/-- **Two marked points.**  For `B₂` the square of the half twist `σ₁`, with `σ₁` sent to the map
induced by its lift, acts as multiplication by `q ^ 4 t ^ 2`. -/
theorem coverHomologyRep_halfTwist_two_sq (v : (ofUnitDisc (standardPunctures 2)).coverHomology) :
    ((ofUnitDisc (standardPunctures 2)).coverHomologyRep
        (QuotientGroup.mk (member _ (halfTwist 2 0)))).val
      (((ofUnitDisc (standardPunctures 2)).coverHomologyRep
        (QuotientGroup.mk (member _ (halfTwist 2 0)))).val v) =
      (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (1, 0)) ^ 4 *
        MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (0, 1)) ^ 2) • v := by
  obtain ⟨w, rfl⟩ := (homologyEquiv (standardPunctures 2)).surjective v
  rw [← coverHomologyRep_ofUnitDisc, ← coverHomologyRep_ofUnitDisc, ← homologyEquiv_smul,
    RepresentationSanity.coverHomologyRep_halfTwist_two_sq]

/-- The two punctures `-1/2` and `1/2`. -/
noncomputable def halfPunctures : Finset (Metric.ball (0 : ℂ) 1) :=
  {⟨-1 / 2, by norm_num⟩, ⟨1 / 2, by norm_num⟩}

/-- For the punctures `∓1/2` the full twist acts as multiplication by `q ^ 4 t ^ 2`. -/
theorem exists_coverHomologyRep_halfPunctures_eq :
    ∃ b : (ofUnitDisc halfPunctures).BraidGroup, ∀ v : (ofUnitDisc halfPunctures).coverHomology,
      ((ofUnitDisc halfPunctures).coverHomologyRep b).val v =
        (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (1, 0)) ^ 4 *
          MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (0, 1)) ^ 2) • v := by
  obtain ⟨r, hr, hP⟩ := exists_lt_one_forall_norm_le halfPunctures
  refine ⟨QuotientGroup.mk (member _ (boundaryTwist halfPunctures hr hP)), fun v => ?_⟩
  have h := coverHomologyRep_fullTwist halfPunctures hr hP v
  have hc : halfPunctures.card = 2 := by
    rw [halfPunctures, Finset.card_pair]
    intro h
    have := congrArg (fun z : Metric.ball (0 : ℂ) 1 => (z : ℂ).re) h
    norm_num at this
  rw [hc] at h
  exact h

end UnitDisc

/-- The disc of centre `1 + I` and radius `3` with two marked points, one of them not real. -/
noncomputable abbrev shiftedDisc : MarkedDisc where
  carrier := Metric.closedBall (1 + Complex.I) 3
  nonempty_chart := ⟨(Homeomorph.subtype ((Homeomorph.subRight (1 + Complex.I)).trans
      (Homeomorph.smulOfNeZero (1 / 3 : ℝ) (by norm_num))) (fun z => by
        simp [dist_eq_norm]
        constructor <;> intro h <;> linarith))⟩
  marks := {1, 1 + 2 * Complex.I}
  marks_subset := by
    rw [interior_closedBall _ (by norm_num)]
    intro z hz
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · simp [dist_eq_norm]
    · simp [dist_eq_norm, two_mul]
  d₁ := 4 + Complex.I
  d₂ := -2 + Complex.I
  d₁_mem := by
    rw [frontier_closedBall _ (by norm_num), mem_sphere_iff_norm]
    norm_num
  d₂_mem := by
    rw [frontier_closedBall _ (by norm_num), mem_sphere_iff_norm]
    norm_num
  d₁_ne_d₂ := fun h => by
    have := congrArg Complex.re h
    norm_num at this

/-- At the base point of the shifted disc the logarithms are the real numbers `log 100` and
`log 36`. -/
theorem coverBase_shiftedDisc :
    shiftedDisc.coverBase.1.2 = ((Real.log 100 : ℂ), (Real.log 36 : ℂ)) := by
  refine Prod.ext ?_ ?_
  · show Complex.log (∏ p ∈ ({1, 1 + 2 * Complex.I} : Finset ℂ),
      ((4 + Complex.I) - p) * ((-2 + Complex.I) - p)) = _
    have hne : (1 : ℂ) ≠ 1 + 2 * Complex.I := fun h => by
      have := congrArg Complex.im h
      norm_num at this
    rw [Finset.prod_pair hne]
    rw [show ((4 + Complex.I - 1) * (-2 + Complex.I - 1)) *
      ((4 + Complex.I - (1 + 2 * Complex.I)) * (-2 + Complex.I - (1 + 2 * Complex.I))) =
        ((100 : ℝ) : ℂ) by apply Complex.ext <;> norm_num,
      ← Complex.ofReal_log (by norm_num)]
  · show Complex.log (((4 + Complex.I) - (-2 + Complex.I)) ^ 2) = _
    rw [show ((4 + Complex.I) - (-2 + Complex.I)) ^ 2 = ((36 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_log (by norm_num)]

/-- Without marked points the first logarithm at the base point vanishes: it is the one of an
empty product, whatever the two boundary points are. -/
theorem coverBase_fst_of_marks_eq_empty (D : MarkedDisc) (hD : D.marks = ∅) :
    D.coverBase.1.2.1 = 0 := by
  show Complex.log (∏ p ∈ D.marks, (D.d₁ - p) * (D.d₂ - p)) = 0
  rw [hD, Finset.prod_empty, Complex.log_one]

/-- A square is a marked disc, with two opposite corners as boundary points. -/
theorem exists_marked_square : ∃ D : MarkedDisc,
    D.carrier = Set.Icc (-1 : ℝ) 1 ×ℂ Set.Icc (-1 : ℝ) 1 ∧ D.marks = {0} := by
  have hcl : closure (Set.Icc (-1 : ℝ) 1 ×ℂ Set.Icc (-1 : ℝ) 1) =
      Set.Icc (-1 : ℝ) 1 ×ℂ Set.Icc (-1 : ℝ) 1 := by
    rw [Complex.closure_reProdIm, closure_Icc]
  have hint : interior (Set.Icc (-1 : ℝ) 1 ×ℂ Set.Icc (-1 : ℝ) 1) =
      Set.Ioo (-1 : ℝ) 1 ×ℂ Set.Ioo (-1 : ℝ) 1 := by
    rw [Complex.interior_reProdIm, interior_Icc]
  obtain ⟨e, -, he, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (s := Set.Icc (-1 : ℝ) 1 ×ℂ Set.Icc (-1 : ℝ) 1)
    ((convex_Icc _ _).linear_preimage Complex.reLm |>.inter
      ((convex_Icc _ _).linear_preimage Complex.imLm))
    ⟨0, by rw [hint]; simp [Complex.mem_reProdIm]⟩
    (Bornology.IsBounded.reProdIm (Metric.isBounded_Icc _ _) (Metric.isBounded_Icc _ _))
  rw [hcl] at he
  refine ⟨{ carrier := _, marks := {0}, d₁ := 1 + Complex.I, d₂ := -1 - Complex.I,
            nonempty_chart := ⟨(e.image _).trans (Homeomorph.setCongr he)⟩,
            marks_subset := ?_, d₁_mem := ⟨?_, ?_⟩, d₂_mem := ⟨?_, ?_⟩, d₁_ne_d₂ := ?_ },
    rfl, rfl⟩
  · rw [hint]; simp [Complex.mem_reProdIm]
  · rw [hcl]; simp [Complex.mem_reProdIm]
  · rw [hint]; simp [Complex.mem_reProdIm]
  · rw [hcl]; simp [Complex.mem_reProdIm]
  · rw [hint]; simp [Complex.mem_reProdIm]
  · intro h
    have := congrArg Complex.re h
    norm_num at this

/-- No marked point lies on the boundary, and the boundary points are not marked. -/
theorem disjoint_marks_frontier (D : MarkedDisc) :
    Disjoint (D.marks : Set ℂ) (frontier D.carrier) :=
  Set.disjoint_left.2 fun _ hz hf => hf.2 (D.marks_subset hz)

/-- The whole plane is not a marked disc: a disc is compact. -/
theorem carrier_ne_univ (D : MarkedDisc) : D.carrier ≠ Set.univ := by
  intro h
  have : CompactSpace D.carrier := D.chart.symm.compactSpace
  have hc := isCompact_iff_compactSpace.2 this
  rw [h] at hc
  exact not_compactSpace_iff.2 inferInstance ⟨hc⟩

end Braid.MarkedDiscSanity
