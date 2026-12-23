/-
Small loops about the components of a link in general position.
-/
import Canon.Other.Proofs.Lemmas.Knot.ComplementConnected
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.TubeLongitude
import Canon.Other.Proofs.Lemmas.Manifold.BasePointPath

/-!
# Small loops about the components of a link in general position

Every component of a link in general position has one class of meridians: the loops in a small
neighbourhood of a point of the component are, up to conjugation, powers of it, every
neighbourhood of the point has a loop in this class, and the Wirtinger generators of the arcs of
the component are conjugate to it.

## Main results

* `Canon.IsFreelyConj`: a closed curve represents a class up to conjugation;
* `Canon.LinkDiagram.Visits.exists_smallLoopClass`: the meridian classes of the components.
-/

noncomputable section

open Set Filter Topology Real FundamentalGroup
open scoped ContDiff unitInterval

namespace Canon

open SolidTorus

variable {X : Type*} [TopologicalSpace X] {x : X}

/-- Along every path to the base point the closed curve `γ` gives a conjugate of `g`. -/
def IsFreelyConj (γ : C(Circle, X)) (g : FundamentalGroup X x) : Prop :=
  ∀ c : Path (γ 1) x, IsConj (fundamentalGroupMulEquivOfPath c (curveClass γ)) g

/-- One path to the base point suffices. -/
theorem IsFreelyConj.of_path {γ : C(Circle, X)} {g : FundamentalGroup X x} (c : Path (γ 1) x)
    (h : IsConj (fundamentalGroupMulEquivOfPath c (curveClass γ)) g) : IsFreelyConj γ g :=
  fun c' => (isConj_equivOfPath c' c _).trans h

/-- The class of a closed curve along a path, up to conjugation, is that class. -/
theorem isFreelyConj_self (γ : C(Circle, X)) (c : Path (γ 1) x) :
    IsFreelyConj γ (fundamentalGroupMulEquivOfPath c (curveClass γ)) :=
  .of_path c (IsConj.refl _)

/-- Freely homotopic curves represent the same classes up to conjugation. -/
theorem IsFreelyConj.of_homotopic {γ γ' : C(Circle, X)} {g : FundamentalGroup X x}
    (hg : IsFreelyConj γ' g) (h : γ.Homotopic γ') : IsFreelyConj γ g := fun c => by
  obtain ⟨H⟩ := h
  exact (isConj_equivOfPath_curveClass ⟨H⟩ c ((H.evalAt 1).symm.trans c)).trans (hg _)

/-- A continuous map carries curves that represent a class up to conjugation to such curves. -/
theorem IsFreelyConj.map {Y : Type*} [TopologicalSpace Y]
    {γ : C(Circle, X)} {g : FundamentalGroup X x} (h : IsFreelyConj γ g) (f : C(X, Y))
    (c : Path (γ 1) x) : IsFreelyConj (f.comp γ) (FundamentalGroup.map f x g) := by
  refine IsFreelyConj.of_path (c.map f.continuous) ?_
  have h' := (FundamentalGroup.map f x).map_isConj (h c)
  rwa [map_equivOfPath, curveClass, ← fundamentalGroup_map_comp] at h'

/-- Conjugate elements have conjugate powers. -/
theorem _root_.IsConj.zpow_right {G : Type*} [Group G] {a b : G} (h : IsConj a b) (k : ℤ) :
    IsConj (a ^ k) (b ^ k) := by
  obtain ⟨c, rfl⟩ := isConj_iff.1 h
  exact isConj_iff.2 ⟨c, conj_zpow.symm⟩

/-- On the image of a torus the curve that winds `k` times round gives the `k`-th power of the
one that winds once. -/
theorem IsFreelyConj.zpow {Φ : C(Torus, X)} {g : FundamentalGroup X x}
    (hg : IsFreelyConj (Φ.comp (torusCurve 1 0)) g) (k : ℤ) :
    IsFreelyConj (Φ.comp (torusCurve k 0)) (g ^ k) := by
  have hy : ∀ k : ℤ, Φ 1 = Φ.comp (torusCurve k 0) 1 := fun k =>
    congrArg Φ (show (1 : Torus) = torusCurve k 0 1 by simp [torusCurve, Prod.ext_iff])
  have key : ∀ {y : X} (h : Φ 1 = y) (c : Path y x) (c₀ : Path (Φ 1) x)
      (a : FundamentalGroup Torus 1),
      IsConj (fundamentalGroupMulEquivOfPath c (mapOfEq Φ h a))
        (fundamentalGroupMulEquivOfPath c₀ (mapOfEq Φ rfl a)) := by
    rintro y rfl c c₀ a
    exact isConj_equivOfPath c c₀ _
  intro c
  set c₀ : Path (Φ 1) x := c.cast (hy k) rfl
  rw [← mapOfEq_torusBaseClass Φ (Φ.comp (torusCurve k 0)) k 0 (fun _ => rfl) (hy k)]
  refine (key (hy k) c c₀ _).trans ?_
  rw [show torusBaseClass k 0 = torusBaseClass 1 0 ^ k by
    rw [torusBaseClass_zpow, mul_one, mul_zero], map_zpow, map_zpow]
  refine IsConj.zpow_right ((key (hy 1) (c₀.cast (hy 1).symm rfl) c₀ _).symm.trans ?_) k
  rw [mapOfEq_torusBaseClass Φ (Φ.comp (torusCurve 1 0)) 1 0 (fun _ => rfl) (hy 1)]
  exact hg _

namespace LinkDiagram.Visits

variable {D : LinkDiagram} {L : Link} (V : D.Visits L)

/-- **The meridian classes of the components.**  For a link in general position there are
classes `m i`, one for each component, such that near each point of the component `i` the loops
off the link are powers of `m i` up to conjugation, one of them in each neighbourhood is `m i`,
the generators of the arcs that leave the visits of the component are conjugate to `m i`, and so
is the meridian of a component without visits. -/
theorem exists_smallLoopClass {x₀ : ↥L.complement} (hx₀ : x₀ ∈ L.upperRegion)
    {gμ : Fin D.numCrossings × Fin 4 → FundamentalGroup ↥L.complement x₀}
    (hgμ : V.HasEndValues (L.meridian hx₀ V.generic) gμ) :
    ∃ m : Fin L.numComponents → FundamentalGroup ↥L.complement x₀,
      (∀ v, IsConj (m (V.comp v)) (gμ (v.1, D.outSlot v.1 v.2))) ∧
      (∀ i, (∀ v, V.comp v ≠ i) → IsConj (m i) (L.meridian hx₀ V.generic i 0)) ∧
      (∀ i, ∀ p ∈ range (L.curve i), ∃ N ∈ 𝓝 p, ∀ γ : C(Circle, ↥L.complement),
        (∀ z, (γ z).1 ∈ N) → ∃ k : ℤ, IsFreelyConj γ (m i ^ k)) ∧
      ∀ i, ∀ p ∈ range (L.curve i), ∀ N ∈ 𝓝 p, ∃ γ : C(Circle, ↥L.complement),
        (∀ z, (γ z).1 ∈ N) ∧ IsFreelyConj γ (m i) := by
  classical
  obtain ⟨η, hη, hη0⟩ : ∃ η, (∀ x, η < V.edgeLength x) ∧ (0 : ℝ) < η :=
    ((eventually_all.2 fun x => nhdsWithin_le_nhds
      (eventually_lt_nhds (V.edgeLength_spec x).1)).and
        (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  -- one simple point after each visit and one on each component without visits
  let ι := (Fin D.numCrossings × Bool) ⊕ {i : Fin L.numComponents // ∀ v, V.comp v ≠ i}
  let pt : ι → Fin L.numComponents × ℝ :=
    Sum.elim (fun v => (V.comp v, V.time v + η)) fun i => (i.1, 0)
  have hsimple : ∀ a : ι, ¬ L.IsDoublePoint (pt a) := by
    rintro (v | ⟨i, hi⟩)
    · exact V.not_isDoublePoint_edge v (k := 0)
        ⟨by push_cast; linarith, by push_cast; linarith [hη v]⟩
    · intro hd
      obtain ⟨z, hz⟩ := (V.mem_range (i, 0)).2 ⟨⟨le_rfl, one_pos⟩, hd⟩
      exact hi z (congrArg Prod.fst hz)
  choose ρ₀ hρ₀ hcircle using fun v => Link.spanClass_circle_eq_meridian V.generic (hsimple v)
  obtain ⟨δ₀, hδ₀, hgap₀⟩ := V.exists_shift_pos
  obtain ⟨ε, ⟨hεv, hεg⟩, hε⟩ : ∃ ε : ℝ, ((∀ v, ε < ρ₀ v) ∧ ε < δ₀) ∧ 0 < ε :=
    (((eventually_all.2 fun v => nhdsWithin_le_nhds (eventually_lt_nhds (hρ₀ v))).and
      (nhdsWithin_le_nhds (eventually_lt_nhds hδ₀))).and
        (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  -- a tube along the vertical direction
  have hv : ∀ j, ∀ t c : ℝ,
      (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) ≠ c • deriv (L.curve j) t := by
    intro j t c e
    have himm : ((deriv (L.curve j) t 0, deriv (L.curve j) t 1) : ℝ × ℝ) ≠ 0 :=
      L.deriv_shadow j t ▸ V.generic.immersed j t
    have e0 := congrArg (· 0) e
    have e1 := congrArg (· 1) e
    have e2 := congrArg (· 2) e
    simp at e0 e1 e2
    rcases e0 with rfl | e0
    · simp at e2
    rcases e1 with rfl | e1
    · simp at e2
    exact himm (Prod.ext e0 e1)
  obtain ⟨δ, f, hδ, hδε, hf, hfv, hfc, -⟩ :=
    L.exists_tubeMaps_along (v := fun _ _ => !₂[0, 0, 1]) (fun _ => contDiff_const)
      (fun _ _ => rfl) hv hε
  have hfi : ∀ i, IsOpenEmbedding (f i) := fun i => by
    refine hf.comp (f := fun p => (i, p)) (.of_continuous_injective_isOpenMap (by fun_prop)
      (fun _ _ e => (Prod.ext_iff.1 e).2) fun s hs => ?_)
    convert (isOpen_discrete ({i} : Set (Fin L.numComponents))).prod hs using 1
    ext ⟨j, z, w⟩
    simp [eq_comm, and_comm]
  have hmem : ∀ i z (w : ℂ), w ≠ 0 → f i (z, w) ∈ L.complement := fun i z w hw h => by
    obtain ⟨j, t, e⟩ := mem_iUnion.1 h
    obtain ⟨z', hz'⟩ := (hfc j).symm.subset ⟨t, rfl⟩
    exact hw (congrArg (fun p => p.2.2)
      (hf.injective (a₁ := (i, z, w)) (a₂ := (j, z', 0)) (e.symm.trans hz'.symm)))
  let Φ : Fin L.numComponents → C(Torus, ↥L.complement) := fun i =>
    ⟨fun p => ⟨f i (p.1, (p.2 : ℂ)), hmem i _ _ (Circle.coe_ne_zero _)⟩,
      ((hfi i).continuous.comp (by fun_prop)).subtype_mk _⟩
  -- a homotopy through the tube
  have hhom : ∀ (i : Fin L.numComponents) (k : ℤ) (γ : C(Circle, ↥L.complement))
      (α : C(Circle, ℝ)) (θ : C(Circle, ℝ)) (r : C(Circle, ℝ)), (∀ z, 0 < r z) →
      (∀ z, (γ z).1 =
        f i (Circle.exp (α z), (r z : ℂ) * ((Circle.exp (θ z) * z ^ k : Circle) : ℂ))) →
      γ.Homotopic ((Φ i).comp (torusCurve k 0)) := by
    intro i k γ α θ r hr hγ
    let W : I × Circle → ℂ := fun p =>
      (((1 - (p.1 : ℝ)) * r p.2 + p.1 : ℝ) : ℂ) *
        ((Circle.exp ((1 - (p.1 : ℝ)) * θ p.2) * p.2 ^ k : Circle) : ℂ)
    have hW : ∀ p, W p ≠ 0 := fun p => by
      refine mul_ne_zero (Complex.ofReal_ne_zero.2 ?_) (Circle.coe_ne_zero _)
      rcases eq_or_lt_of_le p.1.2.1 with h | h
      · simp [← h, (hr p.2).ne']
      · have := mul_nonneg (sub_nonneg.2 p.1.2.2) (hr p.2).le
        linarith
    have hexp : Continuous fun p : I × Circle =>
        Circle.exp ((1 - (p.1 : ℝ)) * θ p.2) * p.2 ^ k := by fun_prop
    have hWc : Continuous W :=
      (by fun_prop : Continuous fun p : I × Circle =>
        (((1 - (p.1 : ℝ)) * r p.2 + p.1 : ℝ) : ℂ)).mul (continuous_subtype_val.comp hexp)
    refine ⟨⟨⟨fun p => ⟨f i (Circle.exp ((1 - (p.1 : ℝ)) * α p.2), W p), hmem i _ _ (hW p)⟩,
      ((hfi i).continuous.comp ((by fun_prop : Continuous fun p : I × Circle =>
        Circle.exp ((1 - (p.1 : ℝ)) * α p.2)).prodMk hWc)).subtype_mk _⟩,
      fun z => Subtype.ext ?_, fun z => Subtype.ext ?_⟩⟩
    · simp [W, hγ]
    · simp [W, Φ, torusCurve]
  -- the classes
  have hconn := Link.isPathConnected_complement L
  have hjoin : ∀ y : ↥L.complement, Nonempty (Path y x₀) := fun y =>
    (isPathConnected_iff_pathConnectedSpace.1 hconn).joined y x₀
  let m : Fin L.numComponents → FundamentalGroup ↥L.complement x₀ := fun i =>
    fundamentalGroupMulEquivOfPath (hjoin _).some (curveClass ((Φ i).comp (torusCurve 1 0)))
  have hm : ∀ i, IsFreelyConj ((Φ i).comp (torusCurve 1 0)) (m i) := fun i =>
    isFreelyConj_self _ _
  have hpoint : ∀ a : ι, IsConj (m (pt a).1) (L.meridian hx₀ V.generic (pt a).1 (pt a).2) := by
    intro v
    -- at a simple point the small circle is the meridian
    set i := (pt v).1
    set t₀ := (pt v).2
    set c : Circle := Circle.exp (2 * π * t₀)
    set ρ := δ * (√2)⁻¹
    have hρ : 0 < ρ := by positivity
    have hρε : ρ ≤ ε := le_trans (mul_le_of_le_one_right hδ.le
      (inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 one_le_two))) hδε
    have hval : ∀ u : Circle, f i (c, (u : ℂ)) =
        tubeCoordinates (L.curve i) (fun _ => !₂[0, 0, 1]) (t₀, ((ρ : ℝ) : ℂ) * u) := fun u => by
      rw [hfv i (t₀, (u : ℂ)), OpenPartialHomeomorph.univBall, dif_pos hδ]
      show tubeCoordinates _ _ (t₀, δ • ((√(1 + ‖(u : ℂ)‖ ^ 2))⁻¹ • (u : ℂ)) +ᵥ (0 : ℂ)) = _
      rw [vadd_eq_add, add_zero, smul_smul, Circle.norm_coe, one_pow, one_add_one_eq_two,
        Complex.real_smul]
    have hρgap : ∀ d, ρ < L.curve (V.comp (d, true)) (V.time (d, true)) 2 -
        L.curve (V.comp (d, false)) (V.time (d, false)) 2 := fun d =>
      lt_of_le_of_lt (hρε.trans hεg.le) (hgap₀ d)
    let g : C(ℝ, ↥L.complement) :=
      ⟨fun t => ⟨L.curve i t + ρ • !₂[0, 0, 1], V.shift_mem_complement hρ hρgap i t⟩,
        ((L.smooth i).continuous.add continuous_const).subtype_mk _⟩
    have hg : ∀ t, (g t).1 = L.curve i t + ρ • !₂[0, 0, 1] := fun _ => rfl
    let γ : C(Circle, ↥L.complement) := (Φ i).comp ⟨fun z => (c, z), by fun_prop⟩
    have hγ1 : γ 1 = g t₀ := Subtype.ext <| by
      show f i (c, ((1 : Circle) : ℂ)) = _
      rw [hval, hg, Circle.coe_one, mul_one]
      simp [tubeCoordinates]
    have hy₀ : γ 1 ∈ L.upperRegion :=
      hγ1 ▸ V.shift_mem_upperRegion hρ hg fun h => hsimple v h.isDoublePoint
    have hγh : IsFreelyConj γ (m i) := by
      refine (hm i).of_homotopic (hhom i 1 γ ⟨fun _ => 2 * π * t₀, by fun_prop⟩ 0 1
        (fun z => one_pos) fun z => ?_)
      simp [γ, Φ, c]
    let g' : C(ℝ, ↥L.complement) := γ.comp ⟨fun u => Circle.exp (2 * π * u), by fun_prop⟩
    have h0 : g' 0 = γ 1 := congrArg γ (show Circle.exp (2 * π * 0) = 1 by simp)
    have h1 : g' 1 = γ 1 := congrArg γ (show Circle.exp (2 * π * 1) = 1 by simp)
    have hg' : ∀ u, (g' u).1 = L.normalCircle i t₀ ρ u := fun u => by
      show f i (c, ((Circle.exp (2 * π * u) : Circle) : ℂ)) = _
      rw [hval, show ((Circle.exp (2 * π * u) : Circle) : ℂ) =
          ⟨Real.cos (2 * π * u), Real.sin (2 * π * u)⟩ from
        Complex.ext ((congrArg Complex.re (Circle.coe_exp _)).trans (Complex.exp_ofReal_mul_I_re _))
          ((congrArg Complex.im (Circle.coe_exp _)).trans (Complex.exp_ofReal_mul_I_im _))]
      simp only [tubeCoordinates, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
      simp [Link.normalCircle, normalVector, cross_apply]
    have hpath := L.isPathConnected_upperRegion.joinedIn _ hy₀ _ hx₀
    refine (hγh hpath.somePath).symm.trans ?_
    refine (fun {a b} (h : a = b) => h ▸ IsConj.refl a :
      ∀ {a b : FundamentalGroup ↥L.complement x₀}, a = b → IsConj a b) ?_
    rw [curveClass_eq_spanClass L.isSimplyConnected_upperRegion γ (g := g') (zero_add 1).symm
      (fun s => by rw [zero_add]; rfl) hy₀ (h0 ▸ hy₀) (h1 ▸ hy₀)]
    exact (equivOfPath_spanClass L.isSimplyConnected_upperRegion hx₀ hy₀ _
      (range_subset_iff.2 hpath.somePath_mem) _ _).trans
      (hcircle v ρ hρ (hρε.trans (hεv v).le) g' hg' _ hx₀ _ _)
  refine ⟨m, fun v => ?_, fun i hi => hpoint (.inr ⟨i, hi⟩), fun i p hp => ?_,
    fun i p hp N hN => ?_⟩
  · have h := hpoint (.inl v)
    rwa [show L.meridian hx₀ V.generic (pt (.inl v)).1 (pt (.inl v)).2 =
      gμ (v.1, D.outSlot v.1 v.2) from V.meridian_after_visit hx₀ hgμ v (hη v) hη0] at h
  · -- near a point of the component
    obtain ⟨z₀, rfl⟩ := (hfc i).symm.subset hp
    set U : Set (Circle × ℂ) :=
      {q | ((q.1 / z₀ : Circle) : ℂ) ∈ Complex.slitPlane} with hU
    have hUo : IsOpen U := Complex.isOpen_slitPlane.preimage (by fun_prop)
    refine ⟨f i '' U, ((hfi i).isOpenMap _ hUo).mem_nhds ⟨(z₀, 0), by simp [U], rfl⟩,
      fun γ hγ => ?_⟩
    let e := (hfi i).isEmbedding.toHomeomorph
    let q : C(Circle, Circle × ℂ) :=
      ⟨fun z => e.symm ⟨(γ z).1, image_subset_range _ _ (hγ z)⟩,
        e.symm.continuous.comp ((continuous_subtype_val.comp γ.continuous).subtype_mk _)⟩
    have hq : ∀ z, f i (q z) = (γ z).1 := fun z =>
      congrArg Subtype.val (e.apply_symm_apply ⟨(γ z).1, image_subset_range _ _ (hγ z)⟩)
    have hqU : ∀ z, q z ∈ U := fun z => by
      obtain ⟨a, ha, h⟩ := hγ z
      rwa [(hfi i).injective ((hq z).trans h.symm)]
    have hw : ∀ z, (q z).2 ≠ 0 := fun z h => by
      refine (γ z).2 ?_
      rw [← hq z, show q z = ((q z).1, 0) from Prod.ext rfl h]
      exact mem_iUnion.2 ⟨i, (hfc i).subset ⟨(q z).1, rfl⟩⟩
    have hu : ∀ z, (q z).2 / (‖(q z).2‖ : ℂ) ∈ Submonoid.unitSphere ℂ := fun z => by
      simp [Submonoid.unitSphere, hw z]
    let u : C(Circle, Circle) :=
      ⟨fun z => ⟨(q z).2 / (‖(q z).2‖ : ℂ), hu z⟩,
        Continuous.subtype_mk ((continuous_snd.comp q.continuous).div
          (Complex.continuous_ofReal.comp (continuous_norm.comp
            (continuous_snd.comp q.continuous)))
          fun z => by simpa using hw z) hu⟩
    obtain ⟨θ, k, hθ⟩ := exists_eq_exp_mul_zpow u
    let α : C(Circle, ℝ) :=
      ⟨fun z => (((q z).1 / z₀ : Circle) : ℂ).arg + (z₀ : ℂ).arg,
        (continuous_iff_continuousAt.2 fun z => ContinuousAt.comp
          (f := fun z => (((q z).1 / z₀ : Circle) : ℂ)) (Complex.continuousAt_arg (hqU z))
          (Continuous.continuousAt (continuous_subtype_val.comp
            ((continuous_fst.comp q.continuous).div' continuous_const)))).add continuous_const⟩
    refine ⟨k, ((hm i).zpow k).of_homotopic (hhom i k γ α θ
      ⟨fun z => ‖(q z).2‖, by fun_prop⟩ (fun z => norm_pos_iff.2 (hw z)) fun z => ?_)⟩
    rw [← hq z]
    congr 1
    refine Prod.ext ?_ ?_
    · simp [α, Circle.exp_add, Circle.exp_arg]
      rw [← Circle.coe_div, Circle.exp_arg, div_mul_cancel]
    · show (q z).2 = ((‖(q z).2‖ : ℝ) : ℂ) * ((Circle.exp (θ z) * z ^ k : Circle) : ℂ)
      rw [← hθ z]
      exact (mul_div_cancel₀ _ (by simpa using hw z)).symm
  · -- a small loop in the class
    obtain ⟨z₀, rfl⟩ := (hfc i).symm.subset hp
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
      ((hfi i).continuous.continuousAt.preimage_mem_nhds hN)
    let γ : C(Circle, ↥L.complement) :=
      ⟨fun z => ⟨f i (z₀, ((r / 2 : ℝ) : ℂ) * z),
          hmem i _ _ (mul_ne_zero (by simpa using hr.ne') (Circle.coe_ne_zero z))⟩,
        ((hfi i).continuous.comp (by fun_prop)).subtype_mk _⟩
    refine ⟨γ, fun z => hball ?_, (hm i).of_homotopic (hhom i 1 γ
      ⟨fun _ => (z₀ : ℂ).arg, continuous_const⟩ 0 ⟨fun _ => r / 2, continuous_const⟩
      (fun z => by simpa using hr) fun z => ?_)⟩
    · rw [Metric.mem_ball, Prod.dist_eq, dist_self, dist_zero_right, norm_mul, Circle.norm_coe,
        Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_one]
      exact max_lt hr (by linarith)
    · simp [γ, Circle.exp_arg]

end LinkDiagram.Visits

end Canon
