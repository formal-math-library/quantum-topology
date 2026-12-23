/-
Tests for drawn cell decompositions and dual graphs.
-/
import Canon.BordismPresentation.StringNet.Decomposition
import Canon.BordismPresentation.StringNet.Witnesses.Plane
import Canon.BordismPresentation.StringNet.Witnesses.TorusDual
import Canon.Lemmas.BordismPresentation.StringNet.Cells.CrossingHand
import Canon.Lemmas.BordismPresentation.StringNet.Planar.SphereCells
import Canon.Lemmas.BordismPresentation.StringNet.Surgery.Paths

/-!
# Tests for `CellDecomposition` and `IsDualGraph`

The square torus has a cell decomposition with one vertex, two edges and one square, whose dual
graph, one vertex and two closed edges, exists for all colours of the edges and of the face. The
dual graph determines the colour of every face and has as many vertices as there are faces. A
surface with a cell decomposition is compact, so the plane has none. The polygons run
counterclockwise along their sides and keep the orientation, a dart ends where the opposite one
starts, the dual edges cross from the left to the right, and a dual graph determines the colours
of the edges.

The sphere is cut by a loop into two 2-cells with one side each, and by an arc into one 2-cell, the
two sides of which are identified.
-/

namespace BordismPresentation.StringNet.DecompositionSanity

open CategoryTheory MonoidalCategory Set
open scoped Manifold

universe s v u t

/-- The square torus has a decomposition with one square. -/
theorem nonempty_torus :
    Nonempty (CellDecomposition Torus.orientation Torus.map Torus.base) :=
  ⟨Torus.decomposition⟩

/-- On the rim the square runs along the dart to the east and then along the one to the north. -/
theorem torus_cell_rim :
    Torus.decomposition.cell 0 (rim (1 / 8)) = Torus.decomposition.arc 0 (1 / 2) ∧
      Torus.decomposition.cell 0 (rim (3 / 8)) = Torus.decomposition.arc 1 (1 / 2) := by
  constructor
  · change Torus.proj (rim (1 / 8)) = Torus.proj ((1 / 2 : ℝ) • Torus.dir 0)
    have h : rim (1 / 8) = ⟨1 / 2, 0⟩ := by
      rw [rim, if_pos (by norm_num)]
      norm_num
    exact Torus.proj_eq_iff.2
      ⟨⟨0, by norm_num [h, Torus.dir]⟩, 0, by norm_num [h, Torus.dir]⟩
  · change Torus.proj (rim (3 / 8)) = Torus.proj ((1 / 2 : ℝ) • Torus.dir 1)
    have h : rim (3 / 8) = ⟨1, 1 / 2⟩ := by
      rw [rim, if_neg (by norm_num), if_pos (by norm_num)]
      norm_num
    exact Torus.proj_eq_iff.2
      ⟨⟨1, by norm_num [h, Torus.dir]⟩, 0, by norm_num [h, Torus.dir]⟩

/-- The rim passes the middles of the four sides counterclockwise from the lower one. -/
theorem rim_middles :
    rim (1 / 8) = ⟨1 / 2, 0⟩ ∧ rim (3 / 8) = ⟨1, 1 / 2⟩ ∧ rim (5 / 8) = ⟨1 / 2, 1⟩ ∧
      rim (7 / 8) = ⟨0, 1 / 2⟩ := by
  norm_num [rim]

/-- For the map of the square torus the middles of the four sides of the square go to the middles
of the darts, east, north, west and south, in this order counterclockwise. -/
theorem cell_sides (Δ : CellDecomposition Torus.orientation Torus.map Torus.base) :
    Δ.cell 0 ⟨1 / 2, 0⟩ = Δ.arc 0 (1 / 2) ∧ Δ.cell 0 ⟨1, 1 / 2⟩ = Δ.arc 1 (1 / 2) ∧
      Δ.cell 0 ⟨1 / 2, 1⟩ = Δ.arc 2 (1 / 2) ∧ Δ.cell 0 ⟨0, 1 / 2⟩ = Δ.arc 3 (1 / 2) := by
  have hl : (_root_.StringNet.walk Torus.map (Torus.base.1 0)).length = 4 := by
    rw [Torus.walk_base]; rfl
  have key : ∀ (j : ℕ) (hj : j < 4), Δ.cell 0 (rim ((j + 1 / 2) / 4)) =
      Δ.arc ([0, 1, 2, 3] : List (Fin 4))[j] (1 / 2) := fun j hj => by
    have := Δ.cell_rim 0 ⟨j, hj.trans_eq hl.symm⟩ (1 / 2) ⟨by norm_num, by norm_num⟩
    simp only [List.get_eq_getElem, Torus.walk_base, List.length_cons, List.length_nil] at this
    exact_mod_cast this
  obtain ⟨h0, h1, h2, h3⟩ := rim_middles
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := key 0 (by norm_num); norm_num at this h0; rw [h0] at this; exact this
  · have := key 1 (by norm_num); norm_num at this h1; rw [h1] at this; exact this
  · have := key 2 (by norm_num); norm_num at this h2; rw [h2] at this; exact this
  · have := key 3 (by norm_num); norm_num at this h3; rw [h3] at this; exact this

/-- The square reflected in its diagonal is no polygon of the torus: it reverses the
orientation. -/
theorem cell_ne_reflected (Δ : CellDecomposition Torus.orientation Torus.map Torus.base) :
    Δ.cell 0 ≠ fun z => Torus.proj ⟨z.im, z.re⟩ := by
  intro hc
  set z₀ : ℂ := ⟨1 / 2, 1 / 2⟩ with hz₀
  have hz : z₀ ∈ openUnitSquare := ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
  have hpos := Δ.cell_positive 0 z₀ hz
  rw [hc] at hpos
  obtain ⟨u, hu, A, hA, hsel⟩ :=
    hpos (chartAt ℂ (Torus.proj z₀)) (chart_mem_atlas ℂ _) (mem_chart_source ℂ _)
  let W : ℂ →ₗ[ℝ] ℂ := Complex.imLm.smulRight 1 + Complex.reLm.smulRight Complex.I
  let T : ℂ →ᵃ[ℝ] ℂ :=
    (Torus.translation (chartAt ℂ (Torus.proj z₀) (Torus.proj z₀) - z₀)).comp W.toAffineMap
  have hswap : Filter.Tendsto (fun z : ℂ => (⟨z.im, z.re⟩ : ℂ)) (nhds z₀) (nhds z₀) :=
    (show Continuous fun z : ℂ => (⟨z.im, z.re⟩ : ℂ) from
      Complex.equivRealProdCLM.symm.continuous.comp
        (Complex.continuous_im.prodMk Complex.continuous_re)).tendsto' z₀ z₀ rfl
  have hev := hswap.eventually
    (Torus.chart_proj_eventually (chart_mem_atlas ℂ (Torus.proj z₀)) (mem_chart_source ℂ _))
  have hmem : T ∈ A := by
    refine PL.affineMap_mem_of_forall_exists_eq T A
      ⟨z₀, mem_interior_iff_mem_nhds.2 (Filter.inter_mem hu hev)⟩ fun y hy => ?_
    obtain ⟨b, hb, hb'⟩ := hsel y hy.1
    have hy2 : chartAt ℂ (Torus.proj z₀) (Torus.proj ⟨y.im, y.re⟩) =
        Torus.translation (chartAt ℂ (Torus.proj z₀) (Torus.proj z₀) - z₀) ⟨y.im, y.re⟩ := hy.2
    refine ⟨b, hb, ?_⟩
    rw [show T y = Torus.translation (chartAt ℂ (Torus.proj z₀) (Torus.proj z₀) - z₀)
      ⟨y.im, y.re⟩ from congrArg
        (Torus.translation (chartAt ℂ (Torus.proj z₀) (Torus.proj z₀) - z₀))
        (show W y = (⟨y.im, y.re⟩ : ℂ) by apply Complex.ext <;> simp [W]), ← hy2]
    exact hb'
  have hdet := hA T hmem
  have hW : LinearMap.det W = -1 := by
    rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, W]
  simp [T, Torus.translation, hW] at hdet
  linarith

section Sphere

open StringNets StringNets.Octahedron

/-- One loop at one vertex, with a face on either side. -/
def loopMap : CombinatorialMapB (Fin 2) (Fin 1) (Fin 1) (Fin 2) :=
  CombinatorialMapB.ofTables ⟨![1, 0], ![1, 0], by decide, by decide⟩
    ⟨![1, 0], ![1, 0], by decide, by decide⟩
    ![0, 0] ![0, 0] ![0, 1] 2
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Either face has one side. -/
theorem walk_loopMap (d : Fin 2) : _root_.StringNet.walk loopMap d = [d] := by
  have h : loopMap.rot⁻¹ * loopMap.flip = 1 := by
    ext x
    fin_cases x <;> rfl
  change List.iterate (⇑(loopMap.rot⁻¹ * loopMap.flip)) d
    (Function.minimalPeriod (⇑(loopMap.rot⁻¹ * loopMap.flip)) d) = _
  rw [h, Equiv.Perm.coe_one, Function.minimalPeriod_id]
  rfl

/-- The two halves of the sphere, as discs. -/
noncomputable def half (f : Fin 2) : ℂ → Octahedron :=
  liftPoint (0, f = 0) ∘ ((sgn (f = 0) • diamondMap 1 : ℂ →ᵃ[ℝ] ℂ) : ℂ → ℂ)

theorem isEmbeddedDisc_half (f : Fin 2) : IsEmbeddedDisc orientation univ (half f) := by
  refine isEmbeddedDisc_liftPoint _ _ ?_ fun y hy => ?_
  · rw [AffineMap.smul_linear, LinearMap.det_smul, Complex.finrank_real_complex, pow_two,
      sgn_mul_self, one_mul]
    exact det_diamondMap_pos one_ne_zero
  · have h := size_diamondMap_le hy
    rw [size] at h ⊢
    simpa [abs_sgn] using h

theorem half_val (f : Fin 2) {z : ℂ} (hz : z ∈ unitSquare) :
    (half f z).1 = ![sgn (f = 0) * (1 - |z.re - z.im| - |z.re + z.im - 1|),
      sgn (f = 0) * (z.re - z.im), z.re + z.im - 1] := by
  have h := size_diamondMap_le hz
  rw [size] at h
  rw [half, Function.comp_apply, liftPoint_val _ (by simpa [abs_sgn] using h)]
  refine funext (forall_cyclic 0 ?_ ?_ ?_)
  · rw [lift_self]
    simp [abs_sgn, diamondMap_apply]
  · rw [lift_succ (0, _)]
    simp [diamondMap_apply]
  · rw [lift_succ_succ (0, _)]
    simp [diamondMap_apply, ← mul_assoc, sgn_mul_self]

/-- Inside the square the point is off the equator. -/
theorem depth_pos {z : ℂ} (hz : z ∈ openUnitSquare) :
    0 < 1 - |z.re - z.im| - |z.re + z.im - 1| := by
  obtain ⟨⟨a, b⟩, c, d⟩ := hz
  rcases abs_cases (z.re - z.im) with ⟨h, _⟩ | ⟨h, _⟩ <;>
    rcases abs_cases (z.re + z.im - 1) with ⟨h', _⟩ | ⟨h', _⟩ <;> rw [h, h'] <;> linarith

/-- On the sides of the square it is on the equator. -/
theorem depth_zero {z : ℂ} (hz : z ∈ unitSquare \ openUnitSquare) :
    1 - |z.re - z.im| - |z.re + z.im - 1| = 0 := by
  obtain ⟨t, ⟨h0, h1⟩, rfl⟩ := exists_rim_eq hz
  rw [rim]
  split_ifs <;> simp only
  · rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; ring
  · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring
  · rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; ring
  · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; ring

/-- Run backwards, the rim is reflected in the diagonal. -/
theorem rim_one_sub {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : rim (1 - t) = ⟨(rim t).im, (rim t).re⟩ := by
  obtain ⟨h0, h1⟩ := ht
  simp only [rim]
  split_ifs <;> apply Complex.ext <;> simp <;> linarith

/-- The sphere has a decomposition with one vertex, one edge and two faces with one side. -/
theorem nonempty_sphere_loop :
    Nonempty (CellDecomposition orientation loopMap ⟨id, by decide⟩) := by
  have hsub : openUnitSquare ⊆ unitSquare := fun z hz =>
    ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
  have h0 : ∀ d, half d (rim 0) = half 0 0 := fun d => Subtype.ext (by
    rw [half_val _ (rim_mem ⟨le_rfl, zero_le_one⟩).1, RimLoop.rim_zero, half_val 0 (by
      exact ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩)]
    simp)
  refine ⟨{
    point := fun _ => half 0 0
    arc := fun d t => half d (rim t)
    cell := half
    point_injective := fun _ _ _ => Subsingleton.elim _ _
    isPLPath := fun d => isPLPath_comp (isEmbeddedDisc_half d) RimLoop.isPLPath_rim fun t ht =>
      (rim_mem ht).1
    arc_flip := ?_
    arc_zero := ?_
    arc_injOn := fun d s hs t ht h => rim_injOn (Ioo_subset_Ico_self hs) (Ioo_subset_Ico_self ht)
      ((isEmbeddedDisc_half d).injOn (rim_mem (Ioo_subset_Icc_self hs)).1
        (rim_mem (Ioo_subset_Icc_self ht)).1 h)
    arc_notMem := ?_
    arc_disjoint := fun _ _ h => absurd (Subsingleton.elim _ _) h
    isPLMap_cell := fun f => (isEmbeddedDisc_half f).isPLMap
    cell_injOn := fun f => (isEmbeddedDisc_half f).injOn.mono hsub
    cell_positive := fun f => (isEmbeddedDisc_half f).positive
    cell_rim := ?_
    cell_notMem := ?_
    cell_disjoint := ?_
    cover := ?_ }⟩
  · -- `arc_flip`
    intro d t ht
    have h1 : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    refine Subtype.ext ?_
    rw [half_val _ (rim_mem ht).1, half_val _ (rim_mem h1).1, depth_zero (rim_mem ht),
      depth_zero (rim_mem h1), rim_one_sub ht]
    have hf : loopMap.flip d = if d = 0 then 1 else 0 := by fin_cases d <;> rfl
    rw [hf]
    fin_cases d <;> simp [sgn, add_comm]
  · -- `arc_zero`
    exact h0
  · -- `arc_notMem`
    rintro d t ht ⟨_, h⟩
    refine ht.1.ne (rim_injOn ⟨le_rfl, zero_lt_one⟩ (Ioo_subset_Ico_self ht)
      ((isEmbeddedDisc_half d).injOn (rim_mem ⟨le_rfl, zero_le_one⟩).1
        (rim_mem (Ioo_subset_Icc_self ht)).1 ((h0 d).trans h)))
  · -- `cell_rim`
    intro f
    rw [show _root_.StringNet.walk loopMap ((⟨id, by decide⟩ :
      {b : Fin 2 → Fin 2 // ∀ f, loopMap.face (b f) = f}).1 f) = [f] from walk_loopMap f]
    rintro ⟨j, hj⟩ t -
    obtain rfl : j = 0 := by simpa using hj
    simp
  · -- `cell_notMem`
    intro f z hz h
    have hz0 : (half f z).1 0 ≠ 0 := by
      rw [half_val f (hsub hz)]
      exact mul_ne_zero (fun h => by simpa [h] using sgn_mul_self (f = 0)) (depth_pos hz).ne'
    have hr : ∀ d, ∀ t ∈ Icc (0 : ℝ) 1, (half d (rim t)).1 0 = 0 := fun d t ht => by
      rw [half_val d (rim_mem ht).1, depth_zero (rim_mem ht)]
      simp
    rcases h with ⟨_, h⟩ | h
    · exact hz0 (by rw [← h, ← h0 0]; exact hr 0 0 ⟨le_rfl, zero_le_one⟩)
    · obtain ⟨d, t, ht, h⟩ := mem_iUnion.1 h
      exact hz0 (h ▸ hr d t ht)
  · -- `cell_disjoint`
    intro f f' hf z hz z' hz' h
    have := congrFun (congrArg Subtype.val h) 0
    rw [half_val f (hsub hz), half_val f' (hsub hz')] at this
    have h1 := depth_pos hz
    have h2 := depth_pos hz'
    fin_cases f <;> fin_cases f' <;> simp [sgn] at this hf <;> linarith
  · -- `cover`
    intro v
    obtain ⟨f, hf⟩ : ∃ f : Fin 2, sgn (f = 0) * v.1 0 = |v.1 0| := by
      obtain ⟨b, hb⟩ := exists_sgn_mul_eq_abs (v.1 0)
      exact ⟨if b then 0 else 1, by cases b <;> simpa using hb⟩
    have hv : |v.1 0| + |v.1 1| + |v.1 2| = 1 := v.2
    have ha : |sgn (f = 0) * v.1 1| = |v.1 1| := by rw [abs_mul, abs_sgn, one_mul]
    have h1 := abs_le.1 (show |sgn (f = 0) * v.1 1| ≤ 1 - |v.1 2| by linarith [abs_nonneg (v.1 0)])
    have h2 := neg_abs_le (v.1 2)
    have h3 := le_abs_self (v.1 2)
    let z : ℂ := ⟨(v.1 2 + 1 + sgn (f = 0) * v.1 1) / 2, (v.1 2 + 1 - sgn (f = 0) * v.1 1) / 2⟩
    have hz : z ∈ unitSquare :=
      ⟨⟨show 0 ≤ (_ : ℝ) / 2 by linarith, show (_ : ℝ) / 2 ≤ 1 by linarith⟩,
        show 0 ≤ (_ : ℝ) / 2 by linarith, show (_ : ℝ) / 2 ≤ 1 by linarith⟩
    have hzv : half f z = v := by
      refine Subtype.ext ?_
      rw [half_val f hz, show z.re - z.im = sgn (f = 0) * v.1 1 by simp [z]; ring,
        show z.re + z.im - 1 = v.1 2 by simp [z]; ring, ha,
        show 1 - |v.1 1| - |v.1 2| = sgn (f = 0) * v.1 0 by linarith, ← mul_assoc, ← mul_assoc,
        sgn_mul_self, one_mul, one_mul]
      exact funext (forall_cyclic 0 rfl rfl rfl)
    by_cases ho : z ∈ openUnitSquare
    · exact .inr (mem_iUnion.2 ⟨f, z, ho, hzv⟩)
    · obtain ⟨t, ht, htz⟩ := exists_rim_eq ⟨hz, ho⟩
      exact .inl (.inr (mem_iUnion.2 ⟨f, t, Ico_subset_Icc_self ht, by rw [← hzv, ← htz]⟩))

/-- The sphere has a decomposition with two vertices, one edge and one face, whose two sides are the
two sides of the edge. -/
theorem nonempty_sphere_arc :
    Nonempty (CellDecomposition orientation meridianMap meridianBase) ∧
      _root_.StringNet.walk meridianMap (meridianBase.1 0) = [0, 1] ∧
      meridianMap.flip (0 : Fin 2) = 1 :=
  ⟨⟨meridianCells⟩, walk_meridianBase, rfl⟩

end Sphere

section Dual

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- For all colours the torus has a dual graph. -/
theorem exists_dualGraph_torus (X : Fin 2 → C)
    (ψ : ∀ f, 𝟙_ C ⟶
      _root_.StringNet.boundaryWord Torus.map Torus.mapOrientation Torus.base.1 X f) :
    ∃ G, IsDualGraph Torus.decomposition Torus.mapOrientation X ψ G :=
  ⟨_, Torus.isDualGraph_dualGraph X ψ (Torus.lineObj_dualEnds X)⟩

/-- Some decomposition with one positive dart has a dual graph with any colour on its edges. -/
theorem exists_decomposition_dualGraph :
    ∀ {C : Type} [Category.{0} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
      (X : C), ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S)
      (_ : HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))) (σ : SurfaceOrientation S)
      (M : CombinatorialMapB (Fin 4) (Fin 1) (Fin 2) (Fin 1)) (o : _root_.StringNet.Orientation M)
      (base : {b : Fin 1 → Fin 4 // ∀ f, M.face (b f) = f}) (Δ : CellDecomposition σ M base)
      (ψ : ∀ f, 𝟙_ C ⟶ _root_.StringNet.boundaryWord M o base.1 (fun _ => X) f)
      (G : ColouredGraph C σ (range Δ.point)ᶜ),
      o.1 0 = true ∧ IsDualGraph Δ o (fun _ => X) ψ G := fun X =>
  ⟨Torus.T, inferInstance, inferInstance, inferInstance, Torus.orientation, Torus.map,
    Torus.mapOrientation, Torus.base, Torus.decomposition, fun _ => 0, _, rfl,
    Torus.isDualGraph_dualGraph _ _ (Torus.lineObj_dualEnds fun _ => X)⟩

/-- The four sides of one square, glued to two edges, carry the colours `X₀, X₁, X₀*, X₁*` in
counterclockwise order, and there is a dual graph for them. -/
theorem exists_dualGraph_sides :
    ∀ {C : Type} [Category.{0} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
      (X : Fin 2 → C), ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S)
      (_ : HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))) (σ : SurfaceOrientation S)
      (M : CombinatorialMapB (Fin 4) (Fin 1) (Fin 2) (Fin 1)) (o : _root_.StringNet.Orientation M)
      (base : {b : Fin 1 → Fin 4 // ∀ f, M.face (b f) = f}) (Δ : CellDecomposition σ M base)
      (ψ : ∀ f, 𝟙_ C ⟶ _root_.StringNet.boundaryWord M o base.1 X f)
      (G : ColouredGraph C σ (range Δ.point)ᶜ),
      (_root_.StringNet.walk M (base.1 0)).map (fun d => (M.edge d, o.1 d)) =
          [(0, true), (1, true), (0, false), (1, false)] ∧ IsDualGraph Δ o X ψ G := fun X =>
  ⟨Torus.T, inferInstance, inferInstance, inferInstance, Torus.orientation, Torus.map,
    Torus.mapOrientation, Torus.base, Torus.decomposition, fun _ => 0, _,
    by rw [Torus.walk_base]; decide, Torus.isDualGraph_dualGraph _ _ (Torus.lineObj_dualEnds X)⟩

/-- On the torus with its axes as edges no dual edge runs north from the centre: the edge across
the dart to the east runs from its left to its right. -/
theorem not_dualEdge_north (Δ : CellDecomposition Torus.orientation Torus.map Torus.base)
    (hΔ : Δ.arc = Torus.arc) (X : Fin 2 → C)
    (ψ : ∀ f, 𝟙_ C ⟶
      _root_.StringNet.boundaryWord Torus.map Torus.mapOrientation Torus.base.1 X f)
    (G : ColouredGraph C Torus.orientation (range Δ.point)ᶜ)
    (hG : IsDualGraph Δ Torus.mapOrientation X ψ G) (i : Fin G.numEdges) :
    ¬ EqOn (G.edge i) (fun t => Torus.proj ⟨1 / 2, 1 / 2 + t⟩) (Icc 0 1) := by
  intro hi
  obtain ⟨vf, ve, -, -, hcross, -⟩ := hG
  obtain ⟨e, rfl⟩ := ve.surjective i
  obtain ⟨d, hd, rfl⟩ : ∃ d, Torus.mapOrientation.1 d = true ∧ Torus.map.edge d = e := by
    fin_cases e
    exacts [⟨0, rfl, rfl⟩, ⟨1, rfl, rfl⟩]
  obtain ⟨h, φ, χ, hh, hφ, hφc, hφI, hχ, hχc, hχI, hon, -⟩ := hcross d hd
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hd' : d = 0 ∨ d = 1 := by fin_cases d <;> simp [Torus.mapOrientation] at hd ⊢
  rw [hΔ] at hon
  obtain ⟨hon1, hon2⟩ := hon _ hm
  rw [hi (hχI hm), show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at hon2
  obtain ⟨⟨m, hm'⟩, n, hn⟩ := Torus.proj_eq_iff.1 (hon1.trans hon2.symm)
  rcases hd' with rfl | rfl
  swap
  · exact Torus.ne_int (r := 1 / 2) (by norm_num) (by norm_num) (-m)
      (by simp [Torus.dir] at hm'; push_cast; linarith)
  simp [Torus.dir] at hm' hn
  obtain ⟨a0, a1⟩ := hφI hm
  obtain ⟨b0, b1⟩ := hχI hm
  have hφm : φ (1 / 2) = 1 / 2 := by
    linarith [Torus.int_eq_zero (r := φ (1 / 2) - 1 / 2) (by linarith) (by linarith) (m := m)
      (by simp; linarith)]
  have hχm : χ (1 / 2) = 1 / 2 := by
    linarith [Torus.int_eq_zero (r := χ (1 / 2) - 1 / 2) (by linarith) (by linarith) (m := -n - 1)
      (by push_cast; simp; linarith)]
  set y₀ : ℂ := ⟨1 / 2, 0⟩ with hy₀
  set c := chartAt ℂ (Torus.proj y₀) with hc
  have hnear := Torus.chart_proj_eventually (chart_mem_atlas ℂ (Torus.proj y₀))
    (mem_chart_source ℂ (Torus.proj y₀))
  have hI : Icc (0 : ℝ) 1 ∈ nhds (1 / 2 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  have hz : h ⟨1 / 2, 1 / 2⟩ = Torus.proj y₀ := by
    rw [← hon1, hφm]
    exact congrArg Torus.proj (by apply Complex.ext <;> simp [Torus.dir, hy₀])
  refine BordismPresentation.StringNets.not_crossing_upward hh (chart_mem_atlas ℂ (Torus.proj y₀))
    (by rw [hz]; exact mem_chart_source ℂ _) (congrArg c hz)
    (φ := fun u => φ u - 1 / 2) (χ := fun u => χ u - 1 / 2)
    (fun a ha b hb hab => by simpa using hφ ha hb hab) (by rw [hφm, sub_self])
    (fun a ha b hb hab => by simpa using hχ ha hb hab) (by rw [hχm, sub_self]) ?_ ?_
  · have hlim : Filter.Tendsto (fun u => φ u • Torus.dir 0) (nhds (1 / 2 : ℝ)) (nhds y₀) := by
      have := ((hφc.continuousAt hI).smul (continuousAt_const (y := Torus.dir 0))).tendsto
      simp only [Pi.smul_apply'] at this
      rwa [show φ (1 / 2) • Torus.dir 0 = y₀ by
        rw [hφm]; apply Complex.ext <;> simp [Torus.dir, hy₀]] at this
    filter_upwards [hlim.eventually hnear, hI] with u hu huI
    rw [← (hon u huI).1]
    refine (show _ = _ from hu).trans ?_
    apply Complex.ext <;> (simp [Torus.translation, Torus.dir, hy₀, hc]) <;> ring
  · have hlim : Filter.Tendsto (fun u => y₀ + (χ u - 1 / 2) • Complex.I) (nhds (1 / 2 : ℝ))
        (nhds y₀) := by
      have := (continuousAt_const (y := y₀) |>.add (((hχc.continuousAt hI).sub
        continuousAt_const (g := fun _ => (1 / 2 : ℝ))).smul
        (continuousAt_const (y := Complex.I)))).tendsto
      simp only [Pi.add_apply, Pi.smul_apply', Pi.sub_apply] at this
      rwa [hχm, sub_self, zero_smul, add_zero] at this
    filter_upwards [hlim.eventually hnear, hI] with u hu huI
    rw [← (hon u huI).2, hi (hχI huI)]
    beta_reduce
    rw [show Torus.proj ⟨1 / 2, 1 / 2 + χ u⟩ = Torus.proj (y₀ + (χ u - 1 / 2) • Complex.I) from
        Torus.proj_eq_iff.2 ⟨⟨0, by simp [hy₀]⟩, 1, by simp [hy₀]; ring⟩]
    refine (show _ = _ from hu).trans ?_
    apply Complex.ext <;> simp [Torus.translation, hy₀, hc] <;> ring

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {D V E F : Type t} [Finite D]
  {M : CombinatorialMapB D V E F} {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {Δ : CellDecomposition σ M base} {o : _root_.StringNet.Orientation M} {X X' : E → C}

/-- A dual graph determines the colours of the faces. -/
theorem colour_unique {ψ ψ' : ∀ f, 𝟙_ C ⟶ _root_.StringNet.boundaryWord M o base.1 X f}
    {G : ColouredGraph C σ (range Δ.point)ᶜ} (h : IsDualGraph Δ o X ψ G)
    (h' : IsDualGraph Δ o X ψ' G) : ψ = ψ' := by
  obtain ⟨vf, ve, hv, -, -, hf⟩ := h
  obtain ⟨vf', ve', hv', -, -, hf'⟩ := h'
  have hvf : ∀ f, vf f = vf' f := fun f => by
    obtain ⟨f', hf''⟩ := vf'.surjective (vf f)
    rw [← hf'']
    congr 1
    by_contra hne
    obtain ⟨z, hz, ez⟩ := hv f
    obtain ⟨z', hz', ez'⟩ := hv' f'
    rw [hf''] at ez'
    exact Δ.cell_disjoint f' f hne z' hz' z hz (ez'.trans ez.symm)
  funext f
  obtain ⟨-, e, he⟩ := hf f
  obtain ⟨-, e', he'⟩ := hf' f
  rw [← he, ← he']
  obtain ⟨v, hveq⟩ : ∃ v, vf f = v := ⟨_, rfl⟩
  revert e e'
  rw [← hvf f]
  intros
  rfl

/-- A dual graph determines the colours of the edges, since each of its edges crosses one edge of
the decomposition only. -/
theorem edgeColour_unique {ψ : ∀ f, 𝟙_ C ⟶ _root_.StringNet.boundaryWord M o base.1 X f}
    {ψ' : ∀ f, 𝟙_ C ⟶ _root_.StringNet.boundaryWord M o base.1 X' f}
    {G : ColouredGraph C σ (range Δ.point)ᶜ} (h : IsDualGraph Δ o X ψ G)
    (h' : IsDualGraph Δ o X' ψ' G) : X = X' := by
  obtain ⟨vf, ve, -, hc, hcr, -⟩ := h
  obtain ⟨vf', ve', -, hc', hcr', -⟩ := h'
  have hpos : ∀ e, ∃ d, o.1 d = true ∧ M.edge d = e := fun e => by
    obtain ⟨d, rfl⟩ := M.edge_surjective e
    by_cases hd : o.1 d = true
    · exact ⟨d, hd, rfl⟩
    · exact ⟨M.flip d, by rw [o.2 d]; simpa using hd,
        ((M.edge_eq_iff _ _).2 (Or.inr rfl)).symm⟩
  funext e
  obtain ⟨d, hd, rfl⟩ := hpos e
  obtain ⟨e', he'⟩ := ve'.surjective (ve (M.edge d))
  obtain ⟨d', hd', rfl⟩ := hpos e'
  obtain ⟨g, φ, χ, -, hφ, -, hφI, -, -, hχI, hon, -⟩ := hcr d hd
  obtain ⟨g', φ', χ', -, hφ', -, hφI', -, -, -, hon', hsk'⟩ := hcr' d' hd'
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hin : ∀ φ : ℝ → ℝ, StrictMonoOn φ (Icc 0 1) → MapsTo φ (Icc 0 1) (Icc 0 1) →
      φ (1 / 2) ∈ Ioo (0 : ℝ) 1 := fun φ hφ hφI =>
    ⟨(hφI h0).1.trans_lt (hφ h0 hm (by norm_num)),
      (hφ hm h1 (by norm_num)).trans_le (hφI h1).2⟩
  obtain ⟨e₁, e₂⟩ := hon _ hm
  obtain ⟨f₁, f₂⟩ := hon' _ hm
  norm_num at e₂ f₂
  have hsame : G.edge (ve (M.edge d)) (χ (1 / 2)) = Δ.arc d (φ (1 / 2)) := by
    rw [e₁]; norm_num [e₂]
  have hχ : χ (1 / 2) = χ' (1 / 2) :=
    (hsk' _ (hχI hm)).1 (by
      rw [he', hsame]
      exact Or.inr (mem_iUnion.2 ⟨d, mem_image_of_mem _ (hφI hm)⟩))
  have harc : Δ.arc d (φ (1 / 2)) = Δ.arc d' (φ' (1 / 2)) := by
    rw [← hsame, hχ, ← he', f₁]; norm_num [f₂]
  have hee : M.edge d = M.edge d' := by
    by_contra hne
    exact Δ.arc_disjoint d d' hne _ (hin φ hφ hφI) _ (hin φ' hφ' hφI') harc
  rw [← hc, ← hc', ← he', hee]

/-- Every edge of a dual graph meets the decomposition exactly once. -/
theorem existsUnique_mem_skeleton {ψ : ∀ f, 𝟙_ C ⟶ _root_.StringNet.boundaryWord M o base.1 X f}
    {G : ColouredGraph C σ (range Δ.point)ᶜ} (h : IsDualGraph Δ o X ψ G) (i : Fin G.numEdges) :
    ∃! t, t ∈ Icc (0 : ℝ) 1 ∧ G.edge i t ∈ Δ.skeleton := by
  obtain ⟨-, ve, -, -, hc, -⟩ := h
  obtain ⟨e, rfl⟩ := ve.surjective i
  obtain ⟨d, hd, rfl⟩ : ∃ d, o.1 d = true ∧ M.edge d = e := by
    obtain ⟨d, rfl⟩ := M.edge_surjective e
    by_cases hd : o.1 d = true
    · exact ⟨d, hd, rfl⟩
    · exact ⟨M.flip d, by rw [o.2 d]; simpa using hd,
        ((M.edge_eq_iff _ _).2 (Or.inr rfl)).symm⟩
  obtain ⟨-, -, χ, -, -, -, -, -, -, hχ, -, hsk⟩ := hc d hd
  have hm : χ (1 / 2) ∈ Icc (0 : ℝ) 1 := hχ ⟨by norm_num, by norm_num⟩
  exact ⟨χ (1 / 2), ⟨hm, (hsk _ hm).2 rfl⟩, fun t ht => (hsk t ht.1).1 ht.2⟩

/-- A dual graph has as many vertices as the decomposition has 2-cells, and as many edges as the
decomposition. -/
theorem card_dualGraph {ψ : ∀ f, 𝟙_ C ⟶ _root_.StringNet.boundaryWord M o base.1 X f}
    {G : ColouredGraph C σ (range Δ.point)ᶜ} (h : IsDualGraph Δ o X ψ G) :
    G.numVertices = Nat.card F ∧ G.numEdges = Nat.card E := by
  obtain ⟨vf, ve, -⟩ := h
  exact ⟨by rw [Nat.card_congr vf, Nat.card_fin], by rw [Nat.card_congr ve, Nat.card_fin]⟩

/-- The empty graph is dual to no decomposition with a face. -/
theorem not_isDualGraph_empty [Nonempty F]
    {ψ : ∀ f, 𝟙_ C ⟶ _root_.StringNet.boundaryWord M o base.1 X f} :
    ¬ IsDualGraph Δ o X ψ (ColouredGraph.empty σ _) := by
  rintro ⟨vf, -⟩
  exact (vf (Classical.arbitrary F)).elim0

/-- The path of a dart ends at the point of the vertex at which the opposite dart starts. -/
theorem arc_one (Δ : CellDecomposition σ M base) (d : D) :
    Δ.arc d 1 = Δ.point (M.vert (M.flip d)) := by
  rw [← Δ.arc_zero, Δ.arc_flip d 0 ⟨le_rfl, zero_le_one⟩, sub_zero]

/-- The polygons carry the segments of the closed square to piecewise-linear paths, also those that
end at a corner. -/
theorem isPLPath_segment (Δ : CellDecomposition σ M base) (f : F) {z w : ℂ} (hz : z ∈ unitSquare)
    (hw : w ∈ unitSquare) : IsPLPath fun t => Δ.cell f (AffineMap.lineMap z w t) :=
  StringNets.isPLMap_comp_affine (Δ.isPLMap_cell f) (AffineMap.lineMap z w) fun _ ht =>
    Convex.lineMap_mem (((convex_Icc 0 1).is_linear_preimage Complex.reLm.isLinear).inter
      ((convex_Icc 0 1).is_linear_preimage Complex.imLm.isLinear)) hz hw ht

/-- A surface with a cell decomposition is compact. -/
theorem isCompact_univ_of_decomposition (Δ : CellDecomposition σ M base) :
    IsCompact (univ : Set S) := by
  have : Finite F := Finite.of_surjective M.face M.face_surjective
  have : Finite V := Finite.of_surjective M.vert M.vert_surjective
  have hA : IsCompact (range Δ.point ∪ ⋃ d, Δ.arc d '' Icc (0 : ℝ) 1) :=
    (finite_range _).isCompact.union (isCompact_iUnion fun d =>
      isCompact_Icc.image_of_continuousOn
        (continuousOn_iff_continuous_domRestrict.2 (Δ.isPLPath d).1))
  have hsq : IsCompact unitSquare := isCompact_Icc.reProdIm isCompact_Icc
  have hB : IsCompact (⋃ f, Δ.cell f '' unitSquare) := isCompact_iUnion fun f =>
    hsq.image_of_continuousOn (continuousOn_iff_continuous_domRestrict.2 (Δ.isPLMap_cell f).1)
  convert hA.union hB using 1
  refine (eq_univ_of_forall fun x => ?_).symm
  refine (Δ.cover x).imp id fun hx => ?_
  obtain ⟨f, z, ⟨⟨a, b⟩, c, d⟩, rfl⟩ := mem_iUnion.1 hx
  exact mem_iUnion.2 ⟨f, z, ⟨⟨a.le, b.le⟩, c.le, d.le⟩, rfl⟩

end Dual

/-- The plane has no cell decomposition. -/
theorem isEmpty_plane {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F)
    (base : {b : F → D // ∀ f, M.face (b f) = f}) :
    IsEmpty (CellDecomposition planeOrientation M base) :=
  ⟨fun Δ => noncompact_univ ℂ (isCompact_univ_of_decomposition Δ)⟩

end BordismPresentation.StringNet.DecompositionSanity
