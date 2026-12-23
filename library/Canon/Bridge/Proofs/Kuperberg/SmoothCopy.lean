/-
A smooth copy of the surface of a Heegaard diagram with its circles and crossings.
-/
import Canon.Bridge.Proofs.Kuperberg.SurfaceSmoothing
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.Surface.OfType
import Canon.Lemmas.Manifold3.HandlebodySurface
import Canon.Manifold3.HeegaardCode
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.CrossingData
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.DiagramSystems
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.Reglue.Orientation

/-!
# The surface of a Heegaard code made smooth

The circles of a Heegaard diagram are only topological circles on a topological surface.  With a
suitable smooth structure on the surface they are smooth curves that cross transversely, and at
each crossing the horizontal plane of the straightening of space is a chart.

## Main definitions

* `Manifold3.SmoothCopy`: the smooth surface with the two cut systems and the charts.

## Main results

* `Manifold3.IsHeegaardCode.exists_smoothCopy`: the copy exists;
* `Manifold3.SmoothCopy.isCrossingCode`: with the orientation of the charts it has the same code.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff Real

namespace Manifold3

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The point of the horizontal plane of space with given complex coordinate. -/
private def planePoint (z : ℂ) : E3 := !₂[z.re, z.im, 0]

theorem continuous_planePoint : Continuous planePoint := by
  unfold planePoint
  fun_prop

theorem planePoint_injective : Injective planePoint := fun z w h =>
  Complex.ext (by simpa [planePoint] using congrArg (fun v : E3 => v 0) h)
    (by simpa [planePoint] using congrArg (fun v : E3 => v 1) h)

/-- A line through a point of an embedded circle that follows the circle covers all of the circle
near the point. -/
theorem exists_axis_nhd {X : Type*} [TopologicalSpace X] [T2Space X] {G : ℝ → X}
    (hG : Continuous G) (hGi : Injective G) {α : Circle → X} (hα : IsEmbedding α) {s : Circle}
    (h0 : G 0 = α s) {η : ℝ} (hη : η ≠ 0)
    (h : ∀ x : ℝ, ∃ θ : ℝ, |θ| < π ∧ 0 ≤ η * x * θ ∧ G x = α (s * Circle.exp θ)) :
    ∃ U : Set X, IsOpen U ∧ α s ∈ U ∧ (∀ z ∈ U, z ∈ range α → z ∈ range G) ∧
      ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∃ x : ℝ, 0 < η * x ∧ G x = α (s * Circle.exp θ) := by
  choose θ hθπ hθη hθG using h
  have hmem : ∀ x, G x ∈ range α := fun x => ⟨_, (hθG x).symm⟩
  let u : ℝ → Circle := fun x => hα.toHomeomorph.symm ⟨G x, hmem x⟩
  have hu : Continuous u := hα.toHomeomorph.symm.continuous.comp (hG.subtype_mk hmem)
  have huval : ∀ x, u x * s⁻¹ = Circle.exp (θ x) := fun x => by
    have : α (u x) = G x := congrArg Subtype.val (hα.toHomeomorph.apply_symm_apply ⟨G x, hmem x⟩)
    rw [hθG] at this
    rw [hα.injective this, mul_comm s, mul_inv_cancel_right]
  have harg : ∀ x, Complex.arg (Circle.exp (θ x) : ℂ) = θ x := fun x =>
    Circle.arg_exp (abs_lt.1 (hθπ x)).1 (abs_lt.1 (hθπ x)).2.le
  have hθc : Continuous θ := continuous_iff_continuousAt.2 fun x => by
    have h1 : ContinuousAt (fun y => Complex.arg ((u y * s⁻¹ : Circle) : ℂ)) x := by
      refine ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg ?_)
        (continuous_subtype_val.comp (hu.mul continuous_const)).continuousAt
      rw [huval, Complex.mem_slitPlane_iff_arg, harg]
      exact ⟨(abs_lt.1 (hθπ x)).2.ne, Circle.coe_ne_zero _⟩
    simpa only [huval, harg] using h1
  have hθi : Injective θ := fun x y hxy => hGi (by rw [hθG x, hθG y, hxy])
  have hθ0 : θ 0 = 0 := by
    have := congrArg (fun z => z * s⁻¹) (hα.injective (h0.symm.trans (hθG 0)))
    rw [mul_inv_cancel, mul_comm s, mul_inv_cancel_right] at this
    have h1 := congrArg (fun z : Circle => Complex.arg (z : ℂ)) this
    rw [harg] at h1
    simpa using h1.symm
  have hsign : ∀ x, x ≠ 0 → 0 < η * x * θ x := fun x hx =>
    (hθη x).lt_of_ne fun h0' => by
      rcases mul_eq_zero.1 h0'.symm with h1 | h1
      · exact mul_ne_zero hη hx h1
      · exact hx (hθi (h1.trans hθ0.symm))
  obtain ⟨a, ha, b, hb⟩ : ∃ a, θ a < 0 ∧ ∃ b, 0 < θ b := by
    refine ⟨-η⁻¹, ?_, η⁻¹, ?_⟩
    · have := hsign (-η⁻¹) (by simp [hη])
      rw [mul_neg, mul_inv_cancel₀ hη] at this
      linarith
    · have := hsign η⁻¹ (inv_ne_zero hη)
      rwa [mul_inv_cancel₀ hη, one_mul] at this
  set δ := min (-θ a) (θ b) with hδdef
  have hδ : 0 < δ := lt_min (by linarith) hb
  have hδπ : δ ≤ π := (min_le_right _ _).trans (abs_lt.1 (hθπ b)).2.le
  have hcov : ∀ t : ℝ, |t| < δ → ∃ x, G x = α (s * Circle.exp t) ∧ θ x = t := fun t ht => by
    obtain ⟨x, -, hx⟩ := intermediate_value_uIcc (hθc.continuousOn (s := uIcc a b))
      (show t ∈ uIcc (θ a) (θ b) from
        Icc_subset_uIcc ⟨by linarith [(abs_lt.1 ht).1, min_le_left (-θ a) (θ b)],
          by linarith [(abs_lt.1 ht).2, min_le_right (-θ a) (θ b)]⟩)
    exact ⟨x, by rw [hθG x, hx], hx⟩
  have hA : IsClosed {z : Circle | ((z * s⁻¹ : Circle) : ℂ).re ≤ Real.cos δ} :=
    isClosed_le (Complex.continuous_re.comp (continuous_subtype_val.comp
      (continuous_id.mul continuous_const))) continuous_const
  refine ⟨(α '' {z : Circle | ((z * s⁻¹ : Circle) : ℂ).re ≤ Real.cos δ})ᶜ,
    (hA.isCompact.image hα.continuous).isClosed.isOpen_compl, ?_, ?_, ?_⟩
  · rintro ⟨z, hz, hzs⟩
    rw [hα.injective hzs] at hz
    have : (1 : ℝ) ≤ Real.cos δ := by
      rwa [mem_ofPred_eq, mul_inv_cancel, Circle.coe_one, Complex.one_re] at hz
    linarith [Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hδπ hδ, Real.cos_zero]
  · rintro _ hzU ⟨z, rfl⟩
    set t := Complex.arg ((z * s⁻¹ : Circle) : ℂ)
    have ht : |t| < δ := by
      by_contra hle
      refine hzU ⟨z, ?_, rfl⟩
      show ((z * s⁻¹ : Circle) : ℂ).re ≤ Real.cos δ
      rw [← Complex.norm_mul_exp_arg_mul_I ((z * s⁻¹ : Circle) : ℂ)]
      simp only [Circle.norm_coe, Complex.ofReal_one, one_mul, Complex.exp_ofReal_mul_I_re]
      rw [← Real.cos_abs]
      exact Real.cos_le_cos_of_nonneg_of_le_pi hδ.le (Complex.abs_arg_le_pi _) (not_lt.1 hle)
    obtain ⟨x, hx, -⟩ := hcov t ht
    refine ⟨x, hx.trans (congrArg α ?_)⟩
    rw [Circle.exp_arg, mul_comm z, mul_inv_cancel_left]
  · filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
    obtain ⟨x, hx, hxt⟩ := hcov t (by rw [abs_of_pos ht.1]; exact ht.2)
    refine ⟨x, ?_, hx⟩
    have hx0 : x ≠ 0 := fun h0' => by rw [h0', hθ0] at hxt; linarith [ht.1]
    have := hsign x hx0
    rw [hxt] at this
    exact pos_of_mul_pos_left this ht.1.le

/-- A smooth copy of the surface of a Heegaard code: a closed surface mapped onto the Heegaard
surface, two cut systems on the circles with the crossings at the given times, and at each crossing
a straightening of space whose horizontal plane is a chart in which the two curves are axes. -/
structure SmoothCopy (T : Canon.ClosedOrientedManifold 3) {g n : ℕ} (H₁ H₂ : Set T.carrier)
    (α β : Fin g → Circle → T.carrier) (lower upper : Fin g → List (Fin n)) (ε : Fin n → ℤˣ)
    (F : Canon.ClosedOrientedManifold 2) where
  /-- The map onto the Heegaard surface. -/
  incl : F.carrier → T.carrier
  isEmbedding : IsEmbedding incl
  range_eq : range incl = H₁ ∩ H₂
  isSurfaceOfType : Canon.IsSurfaceOfType g 0 F.carrier
  /-- The lower system. -/
  lowerSystem : Canon.CutVertex g F.carrier
  /-- The upper system. -/
  upperSystem : Canon.CutVertex g F.carrier
  image_lower : ∀ i, incl '' (lowerSystem.curve i).range = range (α i)
  image_upper : ∀ j, incl '' (upperSystem.curve j).range = range (β j)
  /-- The lower circle of a crossing. -/
  lowerIdx : Fin n → Fin g
  /-- The upper circle of a crossing. -/
  upperIdx : Fin n → Fin g
  mem_lower : ∀ i x, x ∈ lower i ↔ lowerIdx x = i
  mem_upper : ∀ j x, x ∈ upper j ↔ upperIdx x = j
  /-- The time of a crossing on its lower curve. -/
  lowerTime : Fin n → ℝ
  /-- The time of a crossing on its upper curve. -/
  upperTime : Fin n → ℝ
  time_mem : ∀ x, lowerTime x ∈ Ico (0 : ℝ) 1 ∧ upperTime x ∈ Ico (0 : ℝ) 1
  pairwise_lower : ∀ i, (lower i).Pairwise fun x y => lowerTime x < lowerTime y
  pairwise_upper : ∀ j, (upper j).Pairwise fun x y => upperTime x < upperTime y
  eq_point : ∀ x, upperSystem.curve (upperIdx x) (upperTime x) =
    lowerSystem.curve (lowerIdx x) (lowerTime x)
  exists_crossing : ∀ i j (s t : ℝ), lowerSystem.curve i s = upperSystem.curve j t →
    ∃ x, lowerIdx x = i ∧ upperIdx x = j ∧
      lowerSystem.curve i (lowerTime x) = lowerSystem.curve i s
  point_injective : Injective fun x => lowerSystem.curve (lowerIdx x) (lowerTime x)
  /-- The straightening of space at a crossing. -/
  space : Fin n → E3 → T.carrier
  space_smooth : ∀ x, ContMDiff (𝓡 3) (𝓡 3) ∞ (space x)
  space_injective : ∀ x, Injective (space x)
  space_preserves : ∀ x, (Manifold.Orientation.euclidean 3).Preserves
    (Manifold.Orientation.ofOther T.orientation) (space x)
  space_mem_fst : ∀ x v, space x v ∈ H₁ ↔ v 2 ≤ 0
  space_mem_snd : ∀ x v, space x v ∈ H₂ ↔ 0 ≤ v 2
  /-- The chart of the surface at a crossing. -/
  chart : Fin n → OpenPartialHomeomorph F.carrier E2
  chart_mem : ∀ x, lowerSystem.curve (lowerIdx x) (lowerTime x) ∈ (chart x).source
  chart_point : ∀ x, chart x (lowerSystem.curve (lowerIdx x) (lowerTime x)) = 0
  space_eq : ∀ x, ∀ v : E3, v 2 = 0 → (Canon.planeLineSplit v).1 ∈ (chart x).target →
    incl ((chart x).symm (Canon.planeLineSplit v).1) = space x v
  chart_smooth : ∀ x, ContMDiffAt (𝓡 2) (𝓡 2) ∞ (chart x)
    (lowerSystem.curve (lowerIdx x) (lowerTime x))
  chart_regular : ∀ x, Bijective (mfderiv (𝓡 2) (𝓡 2) (chart x)
    (lowerSystem.curve (lowerIdx x) (lowerTime x)))
  chart_velocity_lower : ∀ x, mfderiv (𝓡 2) (𝓡 2) (chart x)
    (lowerSystem.curve (lowerIdx x) (lowerTime x))
    ((lowerSystem.curve (lowerIdx x)).velocity (lowerTime x)) = EuclideanSpace.single 0 (1 : ℝ)
  chart_velocity_upper : ∀ x, mfderiv (𝓡 2) (𝓡 2) (chart x)
    (lowerSystem.curve (lowerIdx x) (lowerTime x))
    ((upperSystem.curve (upperIdx x)).velocity (upperTime x)) =
      EuclideanSpace.single 1 ((ε x : ℤ) : ℝ)

/-- The surface of every Heegaard code has a smooth copy. -/
theorem IsHeegaardCode.exists_smoothCopy (T : Canon.ClosedOrientedManifold 3) {g n : ℕ}
    {H₁ H₂ : Set T.carrier} {α β : Fin g → Circle → T.carrier}
    {lower upper : Fin g → List (Fin n)} {ε : Fin n → ℤˣ}
    (h : IsHeegaardCode (Manifold.Orientation.ofOther T.orientation) H₁ H₂ α β lower upper ε) :
    ∃ F : Canon.ClosedOrientedManifold 2, ConnectedSpace F.carrier ∧
      Nonempty (SmoothCopy T H₁ H₂ α β lower upper ε F) := by
  classical
  obtain ⟨hd, i, j, sA, tB, hst, hx, hinj, hall, hl, hu⟩ := h
  obtain ⟨e₁, he₁⟩ := hd.isHeegaardSplitting.exists_homeomorph_fst
  -- the surface
  have hH₁ : IsCompact H₁ := by
    have := isCompact_iff_compactSpace.1 (isCompact_handlebody g)
    exact isCompact_iff_compactSpace.2 e₁.symm.compactSpace
  let Sg : Set T.carrier := H₁ ∩ H₂
  let eS : Sg ≃ₜ frontier (handlebody g) :=
    { toFun := fun q => ⟨(e₁ ⟨q.1, q.2.1⟩ : ℂ × ℝ), (he₁ ⟨q.1, q.2.1⟩).1 q.2.2⟩
      invFun := fun q => ⟨(e₁.symm ⟨q.1, frontier_subset_iff_isClosed.2
          (isClosed_handlebody g) q.2⟩ : T.carrier), Subtype.prop _,
        (he₁ _).2 (by rw [e₁.apply_symm_apply]; exact q.2)⟩
      left_inv := fun q => by simp
      right_inv := fun q => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hS : Canon.IsSurfaceOfType g 0 Sg :=
    (isOfType_frontier_handlebody g).isSurfaceOfType.of_homeomorph eS.symm
  have := hS.compactSpace
  have hX : Canon.HasPlaneCharts Sg := by
    refine Canon.hasPlaneCharts_of_manifoldInterior_eq_univ (compl_empty_iff.1 ?_)
    have := hS.boundaryComponents.some.isEmpty
    exact eq_empty_of_forall_notMem fun x hx => isEmptyElim (ConnectedComponents.mk
      (⟨x, hx⟩ : Canon.manifoldBoundary 2 Sg))
  -- the circles
  let ι' := Fin g ⊕ Fin g
  let K : ι' → Circle → T.carrier := Sum.elim α β
  have hKe : ∀ l, IsEmbedding (K l) := fun l => by
    cases l with
    | inl a => exact hd.lower_isEmbedding a
    | inr b => exact hd.upper_isEmbedding b
  have hKs : ∀ l z, K l z ∈ Sg := fun l z => by
    cases l with
    | inl a => exact hd.lower_subset a (mem_range_self z)
    | inr b => exact hd.upper_subset b (mem_range_self z)
  let turn : ℝ → Circle := fun u => Circle.exp (2 * π * u)
  have hturn : Continuous turn := Circle.exp.continuous.comp (continuous_const.mul continuous_id)
  let γ : ι' → ℝ → Sg := fun l u => ⟨K l (turn u), hKs l _⟩
  have hγmem : ∀ l (y : Sg), y ∈ range (γ l) ↔ (y : T.carrier) ∈ range (K l) := fun l y => by
    refine ⟨?_, fun ⟨z, hz⟩ => ⟨Complex.arg z / (2 * π), Subtype.ext ?_⟩⟩
    · rintro ⟨u, rfl⟩
      exact mem_range_self _
    · show K l (turn _) = _
      rw [← hz]
      simp [turn, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero Real.pi_ne_zero)]
  have hKc : ∀ l, Continuous (K l) := fun l => (hKe l).continuous
  -- the planes of the crossings
  choose hsplit hemb₁ hemb₂ hsub₁ hsub₂ ψ hψs hψi hψo hψa hψb hψ₁ hψ₂ hψx hψy using hx
  have hplane : ∀ x z, ψ x (planePoint z) ∈ Sg := fun x z =>
    ⟨(hψ₁ x _).2 (by simp [planePoint]), (hψ₂ x _).2 (by simp [planePoint])⟩
  let G : Fin n → ℂ → Sg := fun x z => ⟨ψ x (planePoint z), hplane x z⟩
  have hGc : ∀ x, Continuous (G x) := fun x =>
    ((hψs x).continuous.comp continuous_planePoint).subtype_mk _
  have hGi : ∀ x, Injective (G x) := fun x a b h =>
    planePoint_injective (hψi x (congrArg Subtype.val h))
  have hGo : ∀ x, IsOpenEmbedding (G x) := fun x =>
    .of_continuous_injective_isOpenMap (hGc x) (hGi x) fun O hO =>
      Canon.isOpen_image_of_planeCharts Canon.hasPlaneCharts_plane hX hO (hGc x).continuousOn
        (hGi x).injOn
  have hG0 : ∀ x, G x 0 = ⟨α (i x) (Circle.exp (sA x)), hKs (.inl (i x)) _⟩ := fun x =>
    Subtype.ext (by
      show ψ x (planePoint 0) = _
      rw [show planePoint 0 = 0 by ext k; fin_cases k <;> simp [planePoint]]
      exact hψa x)
  have hre : ∀ x (y : ℝ), ψ x !₂[y, 0, 0] = G x y := fun x y => by simp [G, planePoint]
  have him : ∀ x (y : ℝ), ψ x !₂[0, y, 0] = G x ((y : ℂ) * Complex.I) := fun x y => by
    simp [G, planePoint]
  have hε : ∀ x, ((ε x : ℤ) : ℝ) ≠ 0 ∧ (((ε x : ℤ) : ℝ) = 1 ∨ ((ε x : ℤ) : ℝ) = -1) := fun x => by
    rcases Int.units_eq_one_or (ε x) with e | e <;> simp [e]
  have haxA : ∀ x, ∃ U : Set T.carrier, IsOpen U ∧ α (i x) (Circle.exp (sA x)) ∈ U ∧
      (∀ z ∈ U, z ∈ range (α (i x)) → z ∈ range fun y : ℝ => (G x y : T.carrier)) ∧
      ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∃ y : ℝ, 0 < 1 * y ∧
        (G x y : T.carrier) = α (i x) (Circle.exp (sA x) * Circle.exp θ) := fun x =>
    exists_axis_nhd (continuous_subtype_val.comp ((hGc x).comp Complex.continuous_ofReal))
      (fun a b h => Complex.ofReal_injective (hGi x (Subtype.ext h))) (hd.lower_isEmbedding _)
      (by simpa using congrArg Subtype.val (hG0 x)) one_ne_zero
      fun y => by simpa [hre] using hψx x y
  have haxB : ∀ x, ∃ U : Set T.carrier, IsOpen U ∧ β (j x) (Circle.exp (tB x)) ∈ U ∧
      (∀ z ∈ U, z ∈ range (β (j x)) →
        z ∈ range fun y : ℝ => (G x ((y : ℂ) * Complex.I) : T.carrier)) ∧
      ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∃ y : ℝ, 0 < ((ε x : ℤ) : ℝ) * y ∧
        (G x ((y : ℂ) * Complex.I) : T.carrier) =
          β (j x) (Circle.exp (tB x) * Circle.exp θ) := fun x =>
    exists_axis_nhd (continuous_subtype_val.comp
        ((hGc x).comp (Complex.continuous_ofReal.mul continuous_const)))
      (fun a b h => by simpa using congrArg Complex.im (hGi x (Subtype.ext h)))
      (hd.upper_isEmbedding _)
      (by
        have := hψb x
        rw [show (0 : E3) = !₂[0, (0 : ℝ), 0] by ext k; fin_cases k <;> simp, him] at this
        simpa using this)
      (hε x).1
      fun y => by simpa [him] using hψy x y
  choose UA hUAo hUAm hUA hUA' using haxA
  choose UB hUBo hUBm hUB hUB' using haxB
  have hpt : ∀ x, α (i x) (Circle.exp (sA x)) = β (j x) (Circle.exp (tB x)) := fun x =>
    (hψa x).symm.trans (hψb x)
  let c : Fin n → OpenPartialHomeomorph Sg ℂ := fun x =>
    ((hGo x).toOpenPartialHomeomorph (G x)).symm.restrOpen
      (Subtype.val ⁻¹' (UA x ∩ UB x)) (((hUAo x).inter (hUBo x)).preimage continuous_subtype_val)
  have hcs : ∀ x y, y ∈ (c x).source ↔ y ∈ range (G x) ∧ (y : T.carrier) ∈ UA x ∧
      (y : T.carrier) ∈ UB x := fun x y => by simp [c]
  have hcG : ∀ x z, c x (G x z) = z := fun x z => (hGo x).toOpenPartialHomeomorph_left_inv _
  have hcsymm : ∀ x z, (c x).symm z = G x z := fun x z => rfl
  have hangA : ∀ x, turn (sA x / (2 * π)) = Circle.exp (sA x) := fun x => by
    simp [turn, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero Real.pi_ne_zero)]
  have hangB : ∀ x, turn (tB x / (2 * π)) = Circle.exp (tB x) := fun x => by
    simp [turn, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero Real.pi_ne_zero)]
  have hP0 : ∀ x, γ (.inl (i x)) (sA x / (2 * π)) = G x 0 := fun x => by
    rw [hG0]
    exact Subtype.ext (congrArg (α (i x)) (hangA x))
  have hsrc : ∀ x, G x 0 ∈ (c x).source := fun x => by
    rw [hcs, hG0]
    refine ⟨⟨0, hG0 x⟩, hUAm x, ?_⟩
    show α (i x) (Circle.exp (sA x)) ∈ UB x
    rw [hpt x]
    exact hUBm x
  have hscale : Tendsto (fun u : ℝ => 2 * π * u) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact ((by fun_prop : Continuous fun u : ℝ => 2 * π * u).tendsto' 0 0
        (by simp)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu using mul_pos Real.two_pi_pos hu
  let D : Canon.AxisCrossings Sg ι' (Fin n) :=
    { curve := γ
      continuous_curve := fun l => ((hKc l).comp hturn).subtype_mk _
      periodic_curve := fun l u => Subtype.ext (congrArg (K l) (by
        show Circle.exp (2 * π * (u + 1)) = _
        rw [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]))
      curve_injective_mod := fun l u v h => by
        obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((hKe l).injective (congrArg Subtype.val h))
        refine ⟨-m, ?_⟩
        push_cast
        nlinarith [Real.pi_pos]
      fst := fun x => .inl (i x)
      snd := fun x => .inr (j x)
      fstTime := fun x => sA x / (2 * π)
      sndTime := fun x => tB x / (2 * π)
      sign := fun x => ((ε x : ℤ) : ℝ)
      sign_eq := fun x => (hε x).2
      fst_ne_snd := fun x => by simp
      chart := c
      mem_source := fun x => by rw [hP0]; exact hsrc x
      map_point := fun x => (congrArg (c x) (hP0 x)).trans (hcG x 0)
      eq_point := fun x => Subtype.ext (by
        show β (j x) (turn _) = α (i x) (turn _)
        rw [hangA, hangB, hpt])
      im_eq_zero_iff := fun x y hy => by
        obtain ⟨⟨z, rfl⟩, hA, -⟩ := (hcs x y).1 hy
        rw [hcG, hγmem]
        refine ⟨fun hz => ?_, fun hz => ?_⟩
        · obtain ⟨θ, -, -, hθ⟩ := hψx x z.re
          refine ⟨Circle.exp (sA x) * Circle.exp θ, hθ.symm.trans ?_⟩
          rw [hre, show ((z.re : ℝ) : ℂ) = z from Complex.ext rfl (by simp [hz])]
        · obtain ⟨y, hy⟩ := hUA x _ hA hz
          rw [← hGi x (Subtype.ext hy)]
          exact Complex.ofReal_im y
      re_eq_zero_iff := fun x y hy => by
        obtain ⟨⟨z, rfl⟩, -, hB⟩ := (hcs x y).1 hy
        rw [hcG, hγmem]
        refine ⟨fun hz => ?_, fun hz => ?_⟩
        · obtain ⟨θ, -, -, hθ⟩ := hψy x z.im
          refine ⟨Circle.exp (tB x) * Circle.exp θ, hθ.symm.trans ?_⟩
          rw [him, show ((z.im : ℝ) : ℂ) * Complex.I = z from Complex.ext (by simp [hz]) (by simp)]
        · obtain ⟨y, hy⟩ := hUB x _ hB hz
          rw [← hGi x (Subtype.ext hy)]
          simp
      eventually_re_pos := fun x => by
        filter_upwards [hscale.eventually (hUA' x)] with u hu
        obtain ⟨y, hy, hy'⟩ := hu
        have : γ (.inl (i x)) (sA x / (2 * π) + u) = G x y := Subtype.ext (by
          rw [hy']
          show α (i x) (turn _) = _
          congr 1
          simp [turn, mul_add, Circle.exp_add,
            mul_div_cancel₀ _ (mul_ne_zero two_ne_zero Real.pi_ne_zero)])
        rw [this, hcG]
        simpa using hy
      eventually_im_pos := fun x => by
        filter_upwards [hscale.eventually (hUB' x)] with u hu
        obtain ⟨y, hy, hy'⟩ := hu
        have : γ (.inr (j x)) (tB x / (2 * π) + u) = G x ((y : ℂ) * Complex.I) := Subtype.ext (by
          rw [hy']
          show β (j x) (turn _) = _
          congr 1
          simp [turn, mul_add, Circle.exp_add,
            mul_div_cancel₀ _ (mul_ne_zero two_ne_zero Real.pi_ne_zero)])
        rw [this, hcG]
        simpa using hy
      point_injective := fun x y h => by
        have := congrArg Subtype.val h
        refine hinj x y ?_
        rw [← hangA x, ← hangA y]
        exact this
      exists_crossing := fun l l' hne u v h => by
        have h' : K l (turn u) = K l' (turn v) := congrArg Subtype.val h
        rcases l with a | a <;> rcases l' with b | b
        · exact absurd h' (Set.disjoint_iff_forall_ne.1 (hd.lower_disjoint
            fun e => hne (congrArg Sum.inl e)) (mem_range_self _) (mem_range_self _))
        · obtain ⟨x, hx⟩ := hall a b _ _ h'
          refine ⟨x, Subtype.ext ?_, .inl ⟨?_, ?_⟩⟩
          · show α (i x) (turn _) = α a (turn u)
            rw [hangA, hx]
          · refine congrArg Sum.inl (by_contra fun e => Set.disjoint_iff_forall_ne.1
              (hd.lower_disjoint e) (mem_range_self _) (mem_range_self _) hx)
          · refine congrArg Sum.inr (by_contra fun e => Set.disjoint_iff_forall_ne.1
              (hd.upper_disjoint e) (mem_range_self _) (mem_range_self _)
              ((hpt x).symm.trans (hx.trans h')))
        · obtain ⟨x, hx⟩ := hall b a _ _ h'.symm
          refine ⟨x, Subtype.ext ?_, .inr ⟨?_, ?_⟩⟩
          · show α (i x) (turn _) = β a (turn u)
            rw [hangA, hx]
            exact h'.symm
          · refine congrArg Sum.inl (by_contra fun e => Set.disjoint_iff_forall_ne.1
              (hd.lower_disjoint e) (mem_range_self _) (mem_range_self _) hx)
          · refine congrArg Sum.inr (by_contra fun e => Set.disjoint_iff_forall_ne.1
              (hd.upper_disjoint e) (mem_range_self _) (mem_range_self _)
              ((hpt x).symm.trans (hx.trans h'.symm)))
        · exact absurd h' (Set.disjoint_iff_forall_ne.1 (hd.upper_disjoint
            fun e => hne (congrArg Sum.inr e)) (mem_range_self _) (mem_range_self _)) }
  obtain ⟨cs, hman, γ', hrange, hloc⟩ := D.exists_smoothing hX
  obtain ⟨o⟩ := hS.orientable.isSmoothlyOrientable (n := 2) (M := Sg)
  let F : Canon.ClosedOrientedManifold 2 := { carrier := Sg, orientation := o }
  have : ConnectedSpace F.carrier := hS.connectedSpace
  have himage : ∀ l, (Subtype.val : Sg → T.carrier) '' (γ' l).range = range (K l) := fun l => by
    rw [hrange l]
    ext y
    refine ⟨?_, fun hy => ?_⟩
    · rintro ⟨z, hz, rfl⟩
      exact (hγmem l z).1 hz
    · obtain ⟨z, rfl⟩ := hy
      exact ⟨⟨K l z, hKs l z⟩, (hγmem l _).2 (mem_range_self z), rfl⟩
  have hmem : ∀ l (y : Sg), y ∈ (γ' l).range ↔ (y : T.carrier) ∈ range (K l) := fun l y => by
    rw [hrange]
    exact hγmem l y
  have hsys : ∀ (emb : Fin g → ι'), Injective emb →
      (∀ a b, a ≠ b → Disjoint (range (K (emb a))) (range (K (emb b)))) →
      IsConnected (Sg \ ⋃ a, range (K (emb a))) →
      Canon.IsCutSystem (F := F.carrier) fun a => γ' (emb a) := fun emb _ hdis hconn => by
    refine ⟨fun a b hab => ?_, ?_⟩
    · exact Set.disjoint_left.2 fun y h1 h2 =>
        Set.disjoint_left.1 (hdis a b hab) ((hmem _ y).1 h1) ((hmem _ y).1 h2)
    · have himg : (Subtype.val : Sg → T.carrier) '' (⋃ a, (γ' (emb a)).range)ᶜ =
          Sg \ ⋃ a, range (K (emb a)) := by
        ext y
        simp only [mem_image, mem_compl_iff, Set.mem_sdiff, mem_iUnion, not_exists]
        refine ⟨?_, fun ⟨h1, h2⟩ => ⟨⟨y, h1⟩, fun a h => h2 a ((hmem _ _).1 h), rfl⟩⟩
        rintro ⟨z, hz, rfl⟩
        exact ⟨z.2, fun a h => hz a ((hmem _ _).2 h)⟩
      rw [← himg] at hconn
      exact ⟨hconn.nonempty.of_image,
        IsEmbedding.subtypeVal.isInducing.isPreconnected_image.1 hconn.isPreconnected⟩
  have hA : Canon.IsCutSystem (F := F.carrier) fun a => γ' (.inl a) :=
    hsys Sum.inl Sum.inl_injective (fun a b h => hd.lower_disjoint h) hd.lower_connected
  have hB : Canon.IsCutSystem (F := F.carrier) fun a => γ' (.inr a) :=
    hsys Sum.inr Sum.inr_injective (fun a b h => hd.upper_disjoint h) hd.upper_connected
  let r : ℂ ≃ₗᵢ[ℝ] E2 := Complex.orthonormalBasisOneI.repr
  have hr1 : r 1 = EuclideanSpace.single 0 (1 : ℝ) := by
    ext k; fin_cases k <;> simp [r]
  have hrI : ∀ a : ℝ, r ((a : ℂ) * Complex.I) = EuclideanSpace.single 1 a := fun a => by
    ext k; fin_cases k <;> simp [r]
  let ch : Fin n → OpenPartialHomeomorph F.carrier E2 := fun x =>
    (c x).trans r.toHomeomorph.toOpenPartialHomeomorph
  have hpt' : ∀ x, γ' (.inl (i x)) (sA x / (2 * π)) = G x 0 := fun x =>
    (hloc x).1.trans (hP0 x)
  have hcd : ∀ x, ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ (c x) (G x 0) ∧
      Bijective (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (c x) (G x 0)) := fun x => by
    rw [← hP0 x]
    exact ⟨(hloc x).2.2.1.self_of_nhds, (hloc x).2.2.2.1⟩
  have hchd : ∀ x, HasMFDerivAt (𝓡 2) (𝓡 2) (ch x) (G x 0)
      (r.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (c x) (G x 0))) := fun x =>
    r.toContinuousLinearEquiv.toContinuousLinearMap.hasMFDerivAt.comp (G x 0)
      ((hcd x).1.mdifferentiableAt (by simp)).hasMFDerivAt
  have hvel : ∀ x l (τ : ℝ) (w : ℂ), γ' l τ = G x 0 →
      (∀ᶠ u in 𝓝 (0 : ℝ), c x (γ' l (τ + u)) = u • w) →
      mfderiv (𝓡 2) (𝓡 2) (ch x) (G x 0) ((γ' l).velocity τ) = r w := by
    intro x l τ w hτ hev
    have h1 := ((hcd x).1.mdifferentiableAt (by simp)).hasMFDerivAt
    rw [← hτ] at h1
    have h2 := h1.comp τ (((γ' l).contMDiff_toFun τ).mdifferentiableAt (by simp)).hasMFDerivAt
    have h3 : HasFDerivAt (fun u : ℝ => (u - τ) • w)
        ((ContinuousLinearMap.id ℝ ℝ).smulRight w) τ :=
      ((hasFDerivAt_id τ).sub_const τ).smul_const w
    have heq : c x ∘ (γ' l).toFun =ᶠ[𝓝 τ] fun u => (u - τ) • w := by
      have ht : Tendsto (fun u : ℝ => u - τ) (𝓝 τ) (𝓝 0) := by
        simpa using (continuous_sub_right τ).tendsto τ
      filter_upwards [ht.eventually hev] with u hu
      rw [Function.comp_apply, ← hu, add_sub_cancel]
    have h4 := DFunLike.congr_fun
      (hasMFDerivAt_unique (h3.congr_of_eventuallyEq heq).hasMFDerivAt h2) (1 : ℝ)
    rw [(hchd x).mfderiv]
    show r (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (c x) (G x 0) ((γ' l).velocity τ)) = r w
    refine congrArg r ?_
    rw [← hτ]
    refine h4.symm.trans ?_
    exact one_smul ℝ w
  refine ⟨F, inferInstance, ⟨{
    incl := Subtype.val
    isEmbedding := IsEmbedding.subtypeVal
    range_eq := Subtype.range_coe
    isSurfaceOfType := hS
    lowerSystem := ⟨fun a => γ' (.inl a), hA,
      fun γ hγ => hA.maximal_of_isSurfaceOfType hS γ hγ⟩
    upperSystem := ⟨fun a => γ' (.inr a), hB,
      fun γ hγ => hB.maximal_of_isSurfaceOfType hS γ hγ⟩
    image_lower := fun a => himage (.inl a)
    image_upper := fun a => himage (.inr a)
    lowerIdx := i
    upperIdx := j
    mem_lower := fun a x => (hl a).2 x
    mem_upper := fun a x => (hu a).2 x
    lowerTime := fun x => sA x / (2 * π)
    upperTime := fun x => tB x / (2 * π)
    time_mem := fun x => ?_
    pairwise_lower := fun a => (hl a).1.imp fun h => div_lt_div_of_pos_right h (by positivity)
    pairwise_upper := fun a => (hu a).1.imp fun h => div_lt_div_of_pos_right h (by positivity)
    eq_point := fun x => (hloc x).2.1.trans (hloc x).1.symm
    exists_crossing := ?_
    point_injective := fun x y hxy => D.point_injective
      (show D.curve _ _ = D.curve _ _ from (hloc x).1.symm.trans (hxy.trans (hloc y).1))
    space := ψ
    space_smooth := hψs
    space_injective := hψi
    space_preserves := hψo
    space_mem_fst := hψ₁
    space_mem_snd := hψ₂
    chart := ch
    chart_mem := fun x => by simpa [ch, hpt'] using hsrc x
    chart_point := fun x => by
      show r (c x (γ' _ _)) = 0
      rw [hpt', hcG, map_zero]
    space_eq := fun x v hv _ => ?_
    chart_smooth := fun x => by
      show ContMDiffAt (𝓡 2) (𝓡 2) ∞ (r ∘ c x) (γ' _ _)
      rw [hpt']
      exact r.toContinuousLinearEquiv.toContinuousLinearMap.contMDiff.contMDiffAt.comp _ (hcd x).1
    chart_regular := fun x => by
      show Bijective (mfderiv (𝓡 2) (𝓡 2) (ch x) (γ' _ _))
      rw [hpt', (hchd x).mfderiv]
      exact r.bijective.comp (hcd x).2
    chart_velocity_lower := fun x => ?_
    chart_velocity_upper := fun x => ?_ }⟩⟩
  · exact ⟨⟨div_nonneg (hst x).1.1.le (by positivity),
      (div_lt_one (by positivity)).2 (hst x).1.2⟩,
      div_nonneg (hst x).2.1.le (by positivity), (div_lt_one (by positivity)).2 (hst x).2.2⟩
  · intro a b u v huv
    have hu : γ' (.inl a) u ∈ range (D.curve (.inl a)) := hrange _ ▸ mem_range_self u
    have hv : γ' (.inr b) v ∈ range (D.curve (.inr b)) := hrange _ ▸ mem_range_self v
    obtain ⟨u', hu'⟩ := hu
    obtain ⟨v', hv'⟩ := hv
    obtain ⟨x, hx, hx'⟩ := D.exists_crossing (.inl a) (.inr b) (by simp) u' v'
      (by rw [hu', hv']; exact huv)
    rcases hx' with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · obtain rfl : i x = a := Sum.inl_injective ha
      obtain rfl : j x = b := Sum.inr_injective hb
      exact ⟨x, rfl, rfl, (hloc x).1.trans (hx.trans hu')⟩
    · simp [D] at ha
  · show ((c x).symm (r.symm (Canon.planeLineSplit v).1) : T.carrier) = ψ x v
    rw [hcsymm]
    show ψ x (planePoint (r.symm (Canon.planeLineSplit v).1)) = ψ x v
    congr 1
    have hw : ∀ w : E2, (r.symm w).re = w 0 ∧ (r.symm w).im = w 1 := fun w => by
      constructor <;> simp [r]
    ext k
    fin_cases k <;> simp [planePoint, hw, hv, Canon.planeLineSplit]
  · show mfderiv (𝓡 2) (𝓡 2) (ch x) (γ' _ _) ((γ' (.inl (i x))).velocity _) = _
    rw [hpt', hvel x _ _ 1 (hpt' x) ((hloc x).2.2.2.2.1.mono fun u hu => by
      rw [hu]; simp), hr1]
  · show mfderiv (𝓡 2) (𝓡 2) (ch x) (γ' _ _) ((γ' (.inr (j x))).velocity _) = _
    rw [hpt', hvel x _ _ ((((ε x : ℤ) : ℝ) : ℂ) * Complex.I)
      ((hloc x).2.1.trans (hP0 x)) ((hloc x).2.2.2.2.2.mono fun u hu => by
      rw [hu]; simp [D]; ring), hrI]

namespace SmoothCopy

variable {T : Canon.ClosedOrientedManifold 3} {g n : ℕ} {H₁ H₂ : Set T.carrier}
  {α β : Fin g → Circle → T.carrier} {lower upper : Fin g → List (Fin n)} {ε : Fin n → ℤˣ}
  {F : Canon.ClosedOrientedManifold 2} (S : SmoothCopy T H₁ H₂ α β lower upper ε F)

/-- The curves cross transversely. -/
theorem isTransverse (i j : Fin g) :
    (S.lowerSystem.curve i).IsTransverse (S.upperSystem.curve j) := by
  intro s t hst
  obtain ⟨x, rfl, rfl, hx⟩ := S.exists_crossing i j s t hst
  obtain ⟨m, hm⟩ := (S.lowerSystem.curve (S.lowerIdx x)).injective_mod _ _ hx
  obtain ⟨m', hm'⟩ := (S.upperSystem.curve (S.upperIdx x)).injective_mod (S.upperTime x) t
    (by rw [S.eq_point x, hx, hst])
  rw [hm, hm', Canon.SimpleClosedCurve.velocity_add_int, Canon.SimpleClosedCurve.velocity_add_int]
  set D : E2 →L[ℝ] E2 := mfderiv (𝓡 2) (𝓡 2) (S.chart x)
    (S.lowerSystem.curve (S.lowerIdx x) (S.lowerTime x))
  have hε : ((ε x : ℤ) : ℝ) ≠ 0 := by rcases Int.units_eq_one_or (ε x) with e | e <;> simp [e]
  refine eq_top_iff.2 fun v _ => Submodule.mem_span_pair.2 ⟨D v 0, D v 1 / ((ε x : ℤ) : ℝ), ?_⟩
  apply (S.chart_regular x).1
  show D _ = D v
  have h1 : D ((S.lowerSystem.curve (S.lowerIdx x)).velocity (S.lowerTime x)) =
      EuclideanSpace.single 0 (1 : ℝ) := S.chart_velocity_lower x
  have h2 : D ((S.upperSystem.curve (S.upperIdx x)).velocity (S.upperTime x)) =
      EuclideanSpace.single 1 ((ε x : ℤ) : ℝ) := S.chart_velocity_upper x
  rw [map_add, map_smul, map_smul, h1, h2]
  ext k
  fin_cases k <;> simp [hε]

/-- If the charts at the crossings are positive, the copy has the given code. -/
theorem isCrossingCode
    (hpos : ∀ x, Canon.PreservesOrientation
      (Canon.differential (𝓡 2) (𝓡 2) (S.chart x)
        (S.lowerSystem.curve (S.lowerIdx x) (S.lowerTime x))).toLinearMap
      (F.orientation.orient (S.lowerSystem.curve (S.lowerIdx x) (S.lowerTime x)))
      (Canon.euclideanOrientation 2)) :
    Canon.Kuperberg.IsCrossingCode F.orientation S.lowerSystem.curve S.upperSystem.curve upper lower
      (fun x => decide (ε x = 1)) S.lowerTime S.upperTime := by
  refine ⟨S.time_mem, fun x => ⟨S.upperIdx x, (S.mem_upper _ x).2 rfl,
      fun j hj => ((S.mem_upper j x).1 hj).symm⟩,
    fun x => ⟨S.lowerIdx x, (S.mem_lower _ x).2 rfl, fun i hi => ((S.mem_lower i x).1 hi).symm⟩,
    S.pairwise_upper, S.pairwise_lower, fun i j x hi hj => ?_, fun i j s hs t ht he => ?_,
    fun i j x hi hj => ?_⟩
  · obtain rfl := (S.mem_upper i x).1 hi
    obtain rfl := (S.mem_lower j x).1 hj
    exact S.eq_point x
  · obtain ⟨x, rfl, rfl, hx⟩ := S.exists_crossing j i t s he.symm
    have ht' : S.lowerTime x = t :=
      (S.lowerSystem.curve _).injOn_Ico 0 (by simpa using (S.time_mem x).1) (by simpa using ht) hx
    have hs' : S.upperTime x = s :=
      (S.upperSystem.curve _).injOn_Ico 0 (by simpa using (S.time_mem x).2) (by simpa using hs)
        (show S.upperSystem.curve _ (S.upperTime x) = S.upperSystem.curve _ s by
          rw [S.eq_point x, hx, he])
    refine ⟨x, ⟨(S.mem_upper _ x).2 rfl, (S.mem_lower _ x).2 rfl, hs', ht'⟩, ?_⟩
    rintro y ⟨-, hy2, -, hy4⟩
    refine S.point_injective ?_
    show S.lowerSystem.curve _ (S.lowerTime y) = _
    rw [(S.mem_lower _ y).1 hy2, hy4, ← ht']
  · obtain rfl := (S.mem_upper i x).1 hi
    obtain rfl := (S.mem_lower j x).1 hj
    obtain ⟨hfin, hiff⟩ := hpos x
    rw [hiff, Canon.euclideanOrientation, Canon.Basis.isPositiveFrame_orientation,
      Module.Basis.det_reindex]
    have hv : ∀ k : Fin 2, (Canon.frameMap (Canon.differential (𝓡 2) (𝓡 2) (S.chart x)
        (S.lowerSystem.curve (S.lowerIdx x) (S.lowerTime x))).toLinearMap hfin
        (![(S.lowerSystem.curve (S.lowerIdx x)).velocity (S.lowerTime x),
          (S.upperSystem.curve (S.upperIdx x)).velocity (S.upperTime x)] ∘
          Fin.cast finrank_euclideanSpace_fin)) (Fin.cast finrank_euclideanSpace_fin.symm k) =
        ![EuclideanSpace.single 0 (1 : ℝ), EuclideanSpace.single 1 ((ε x : ℤ) : ℝ)] k := by
      intro k
      fin_cases k
      · exact S.chart_velocity_lower x
      · exact S.chart_velocity_upper x
    have key : ∀ w : Fin 2 → E2, w = ![EuclideanSpace.single 0 (1 : ℝ),
        EuclideanSpace.single 1 ((ε x : ℤ) : ℝ)] →
        (decide (ε x = 1) = true ↔ 0 < (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det w) := by
      rintro w rfl
      rw [Module.Basis.det_apply, Matrix.det_fin_two]
      rcases Int.units_eq_one_or (ε x) with e | e <;> simp [e, Module.Basis.toMatrix_apply]
    exact key _ (funext hv)

end SmoothCopy

end Manifold3
