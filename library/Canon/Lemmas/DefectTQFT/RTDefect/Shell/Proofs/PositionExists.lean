/-
Every triangulated sphere has a standard position of its punctures.
-/
import Canon.Bridge.Proofs.Manifold.HomeomorphPreservesOrNeg
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.ChartEdges
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.ChartSign
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.RadialChart
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.TurnedCurves
import Canon.Lemmas.DefectTQFT.RTDefect.Shell.Proofs.ChartOrientation
import Canon.Lemmas.DefectTQFT.RTDefect.Shell.Proofs.PunctureVectors
import Canon.Lemmas.Supplements.RTDefect.Fans
import Canon.Lemmas.Manifold.Orientation.SphereNeg
import Canon.Lemmas.Surface.Proofs.MarkedSmoothing

/-!
# Standard positions exist

The surface of a decorated sphere `S` comes with a triangulation `τ` by `S` and a tangent vector at
each puncture.  A chart of `S` in which the equator is the line of the row becomes a diffeomorphism
`g` of this surface to the sphere, after an isotopy that keeps the punctures.  The differential of
`g` carries the tangent vectors to some vectors at the punctures of the row.  Turns at the punctures
bring them to the front.

## Main result

* `DefectTQFT.RTDefect.exists_isStandardPosition`.
-/

open AlgebraicTopology BordismB BordismPresentation.ModularFunctor CategoryTheory DGGPR TensorCat
open ComplementaryLemmas.RTDefect FurtherTheory.RTDefect FurtherNotions.RTDefect Filter Set
open scoped Topology Manifold ContDiff

noncomputable section

universe v u

namespace DefectTQFT.RTDefect

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}
  {d : SphereDrawing P E} {left right : ℕ} {back : ∀ b, Fin (d.marks b).length → ℕ}

/-- A chart of the decorated sphere becomes a diffeomorphism of its surface, with the punctures at
rest. -/
theorem IsEquatorChart.exists_diffeomorph {h : IsEquator d left right back}
    {c : d.sphere.Space ≃ₜ OnePoint ℂ} (hc : IsEquatorChart h c)
    (hmono : ∀ u w x y (a b : ℂ), IsEquatorEdge left right d u w → d.sphere.support x.1 ⊆ {u, w} →
      d.sphere.support y.1 ⊆ {u, w} → x.1 w < y.1 w → c x = a → c y = b → a.re < b.re)
    {τ : d.sphere.Space ≃ₜ d.surface.surface.carrier} (hτ : IsMarkedBy d τ) :
    ∃ (g : d.surface.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (ClosedOrientedManifold.sphere 2).carrier)
      (K : C(unitInterval × d.sphere.Space, OnePoint ℂ)),
      d.surface.surface.orientation.Preserves (ClosedOrientedManifold.sphere 2).orientation g ∧
        (∀ s, Function.Bijective fun x => K (s, x)) ∧ (∀ x, K (0, x) = c x) ∧
          (∀ x, rowChart (size d.marks) (K (1, x)) = g (τ x)) ∧
            ∀ (q : Puncture d.marks) x₀, d.sphere.support x₀.1 = {(d.marks q.1)[q.2]} →
              ∀ s, K (s, x₀) = (((place q : ℕ) : ℂ) : OnePoint ℂ) := by
  let ρ := rowChart (size d.marks)
  let b := τ.symm.trans (c.trans ρ)
  let V : Set d.sphere.Space := {x | ∃ q : Puncture d.marks, d.sphere.support x.1 =
    {(d.marks q.1)[q.2]}}
  have hV : V.Finite := by
    choose p hp using exists_support_eq_mark d
    refine (finite_range p).subset ?_
    rintro x ⟨q, hx⟩
    exact ⟨q, eq_of_support_eq_singleton (hp q) hx⟩
  obtain ⟨g, K, hK, hK0, hK1, hKV, hg⟩ := Surface.exists_diffeomorph_rel b (hV.image τ)
  refine ⟨g, ⟨fun p => c (τ.symm (K (p.1, τ p.2))), by fun_prop⟩, hg _ _ ?_,
    fun s => c.bijective.comp (τ.symm.bijective.comp ((hK s).comp τ.bijective)), fun x => ?_,
    fun x => hK1 (τ x), fun q x₀ hx₀ s => ?_⟩
  · obtain ⟨T, name, hT, rfl, -⟩ := hτ
    have : ConnectedSpace d.surface.surface.carrier :=
      (c.symm.trans (FieldTheoryResults.RTDefect.realise hT)).surjective.connectedSpace
        (c.symm.trans (FieldTheoryResults.RTDefect.realise hT)).continuous
    obtain ⟨s, hs, -⟩ := Supplements.exists_facesOf_three
      (isDefectSphere_sphere h.toEquatorialSphere) (c.symm OnePoint.infty).2.2.2.1
    obtain ⟨hs, hs3⟩ := mem_facesOf.1 hs
    exact homeomorphPreserves_realise hT hs hs3 (hc.hasChartSign hmono) _
  · simp [hK0]
  · simp only [ContinuousMap.coe_mk, hKV s _ (mem_image_of_mem τ ⟨q, hx₀⟩), τ.symm_apply_apply]
    exact hc.2.2.1 _ q hx₀

/-- The differential of a map that turns a chart. -/
theorem mfderiv_apply_of_turn {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] {R : ℂ → Y} {ψ : Y → Y} {j a : ℂ}
    (hR : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) R j) (hψ : MDifferentiableAt (𝓡 2) (𝓡 2) ψ (R j))
    (h : ∀ᶠ z in 𝓝 j, ψ (R z) = R (j + a * (z - j))) (ζ : ℂ) :
    (mfderiv (𝓡 2) (𝓡 2) ψ (R j) (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) R j ζ) : EuclideanSpace ℝ (Fin 2)) =
      mfderiv 𝓘(ℝ, ℂ) (𝓡 2) R j (a * ζ : ℂ) := by
  let T (z : ℂ) : ℂ := j + a * (z - j)
  have hTj : T j = j := by simp [T]
  have hT : HasFDerivAt T (a • ContinuousLinearMap.id ℝ ℂ) j :=
    (((hasFDerivAt_id _).sub_const _).const_mul _).const_add _
  have hR' : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓡 2) R (T j) (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) R j) := by
    rw [hTj]
    exact hR.hasMFDerivAt
  have h1 := hR'.comp j hT.hasMFDerivAt
  have h2 := (hψ.hasMFDerivAt.comp j hR.hasMFDerivAt).congr_of_eventuallyEq
    (show R ∘ T =ᶠ[𝓝 j] ψ ∘ R from h.mono fun z hz => hz.symm)
  exact DFunLike.congr_fun (hasMFDerivAt_unique h2 h1) ζ

/-- The edge from a puncture to the next vertex has a tangent vector in the chart of the row. -/
theorem exists_slope {τ : d.sphere.Space ≃ₜ d.surface.surface.carrier}
    {g : d.surface.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (ClosedOrientedManifold.sphere 2).carrier}
    {K : C(d.sphere.Space, OnePoint ℂ)} (hK : ∀ x, rowChart (size d.marks) (K x) = g (τ x))
    {q : Puncture d.marks} {m : MarkedPoint (regionProduct E d.regions).carrier d.surface.surface}
    {x : ℝ → d.sphere.Space} (hx : Continuous x) (hm : τ (x 0) = m.pt)
    (hd : HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡 2) (fun t => τ (x t)) (Icc 0 1) 0
      (ContinuousLinearMap.toSpanSingleton ℝ m.vec))
    (hx0 : K (x 0) = (((place q : ℕ) : ℂ) : OnePoint ℂ)) :
    ∃ (ζ : ℂ) (f : ℝ → ℂ), ζ ≠ 0 ∧
      (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (fun z : ℂ => rowChart (size d.marks) z) (place q : ℂ) ζ :
        EuclideanSpace ℝ (Fin 2)) = mfderiv (𝓡 2) (𝓡 2) g m.pt m.vec ∧
      (∀ᶠ u in 𝓝[>] 0, K (x u) = f u) ∧
        Tendsto (fun u : ℝ => (f u - place q) / u) (𝓝[>] 0) (𝓝 ζ) := by
  set j := place q
  let f (u : ℝ) : ℂ := (K (x u)).elim 0 id
  have hKx : Continuous fun u => K (x u) := K.continuous.comp hx
  have hne : K (x 0) ≠ OnePoint.infty := hx0 ▸ OnePoint.coe_ne_infty _
  have hf : ∀ᶠ u in 𝓝[>] 0, K (x u) = f u :=
    ((hKx.continuousAt.eventually (isClosed_singleton.isOpen_compl.mem_nhds hne)).filter_mono
      nhdsWithin_le_nhds).mono fun u hu => (coe_elim hu).symm
  have hf0 : Tendsto f (𝓝[>] 0) (𝓝 (j : ℂ)) := by
    have h := (ContinuousAt.comp (f := fun u => K (x u)) (x := 0)
      (Homeomorph.continuousAt_elim_zero hne) hKx.continuousAt).tendsto
    rw [Function.comp_apply, hx0] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hgd : HasMFDerivAt (𝓡 2) (𝓡 2) g (τ (x 0)) (mfderiv (𝓡 2) (𝓡 2) g m.pt) := by
    rw [hm]
    exact (g.mdifferentiable (by simp) _).hasMFDerivAt
  obtain ⟨ζ, hζ, hfζ⟩ := exists_tendsto_slope (γ := fun t => g (τ (x t)))
    (isLocalDiffeomorphAt_rowChart (mem_iUnion.2 ⟨j, Metric.mem_ball_self (by norm_num)⟩)) hf0
    (hf.mono fun u hu => by rw [← hu, hK]) (by rw [← hK, hx0])
    ((hgd.comp_hasMFDerivWithinAt 0 hd).congr_mfderiv
      (ContinuousLinearMap.comp_toSpanSingleton (R₁ := ℝ) _ _))
  refine ⟨ζ, f, fun h0 => m.vec_ne_zero ?_, hζ, hf, hfζ⟩
  exact (g.mfderivToContinuousLinearEquiv (by simp) m.pt).map_eq_zero_iff.1
    (hζ.symm.trans ((congrArg _ h0).trans (map_zero _)))

/-- An orientation-preserving diffeomorphism to the sphere that carries the marked points to the
punctures of the row is an isomorphism of decorated surfaces. -/
theorem exists_placedSurfaceIso
    {g : d.surface.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (punctureSphere d).surface.carrier}
    (hg : d.surface.surface.orientation.Preserves (punctureSphere d).surface.orientation g)
    {m : Puncture d.marks → MarkedPoint (regionProduct E d.regions).carrier d.surface.surface}
    (hm : d.surface.marks = range m) (hgm : ∀ q, MarkedPoint.map g (m q) = punctureMark d q) :
    ∃ F : SurfaceIso d.surface (punctureSphere d), F.toDiffeomorph = g := by
  refine ⟨⟨g, hg, ?_, ?_⟩, rfl⟩
  · rw [hm, marks_punctureSphere, ← range_comp]
    exact congrArg range (funext hgm)
  · have : Subsingleton (singularCohomologyB ℝ (punctureSphere d).surface.carrier ℝ 1) :=
      subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl
    refine Submodule.ext fun x => ?_
    rw [Subsingleton.elim x 0]
    simp

/-- A closed oriented surface that is homeomorphic to the sphere is diffeomorphic to it. -/
theorem exists_diffeomorph_sphere {S : BordismB.ClosedOrientedManifold 2}
    (e : OnePoint ℂ ≃ₜ S.carrier) :
    ∃ g : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (ClosedOrientedManifold.sphere 2).carrier,
      S.orientation.Preserves (ClosedOrientedManifold.sphere 2).orientation g := by
  have : ConnectedSpace S.carrier := e.surjective.connectedSpace e.continuous
  let o := Manifold.sphereOrientation 2
  obtain ⟨g, -, -, -, -, -, hg⟩ :=
    Surface.exists_diffeomorph_rel (e.symm.trans (rowChart 0)) finite_empty
  rcases S.orientation.homeomorphPreserves_or_neg o (e.symm.trans (rowChart 0)) with h | h
  · exact ⟨g, hg _ _ h⟩
  · obtain ⟨r, hr⟩ := Manifold.Orientation.diffeomorphic_neg_sphere two_pos o
    exact ⟨g.trans r, (Manifold.Orientation.neg_preserves_iff.2 hr).comp (hg _ _ h)
      (r.mdifferentiable (by simp)) (g.mdifferentiable (by simp))⟩

/-- **Standard positions exist**, if there are punctures. -/
theorem exists_isStandardPosition_of_pos (h : IsEquator d left right back)
    (hN : 0 < size d.marks) {τ : d.sphere.Space ≃ₜ d.surface.surface.carrier}
    (hτ : IsMarkedBy d τ) : ∃ F, IsStandardPosition h τ F := by
  obtain ⟨c, hc, hmono'⟩ := exists_isEquatorChart h hN
  have hmono : ∀ u w x y (a b : ℂ), IsEquatorEdge left right d u w → d.sphere.support x.1 ⊆ {u, w} →
      d.sphere.support y.1 ⊆ {u, w} → x.1 w < y.1 w → c x = a → c y = b → a.re < b.re :=
    fun u w x y a b huw hx hy hxy ha hb => hmono' u w huw x y hx hy hxy a b ha hb
  obtain ⟨g, K, hg, hKb, hK0, hK1, hKq⟩ := hc.exists_diffeomorph hmono hτ
  obtain ⟨m, hm, hmq⟩ := hτ.exists_marks
  let x (q : Puncture d.marks) (t : ℝ) : d.sphere.Space := edgePoint (pair_mem_faces_tangent q).2 t
  have hxc (q) : Continuous (x q) := continuous_edgePoint _
  have hx0 (q) : d.sphere.support (x q 0).1 = {(d.marks q.1)[q.2]} := support_edgePoint_zero _
  have hslope q := exists_slope (K := K.comp ((ContinuousMap.const _ 1).prodMk (.id _))) hK1 (hxc q)
    (hmq q).2.2.1 (hmq q).2.2.2 (hKq q _ (hx0 q) 1)
  choose ζ f hζ hgζ hf hfζ using hslope
  have hturn q := exists_isAbout_of_slope (place q) (K := fun p => K (p.1, x q p.2)) (by fun_prop)
    (hKq q _ (hx0 q)) (θ := if q.1 then 0 else Real.pi)
    (by
      filter_upwards [Ioo_mem_nhdsGT one_pos] with u hu s hs
      have h1 := (hKb s).1 (hs.trans (hKq q _ (hx0 q) s).symm)
      exact hu.1.ne' (injOn_edgePoint _ (pair_mem_faces_tangent q).1 (Ioo_subset_Icc_self hu)
        (left_mem_Icc.2 zero_le_one) h1))
    (by
      filter_upwards [Ioo_mem_nhdsGT one_pos] with u hu
      rw [hK0]
      exact hc.exists_apply_edgePoint hmono q (pair_mem_faces_tangent q).1 _ hu)
    (hζ q) (hf q) (hfζ q)
  choose w hw hturn using hturn
  -- the turns at the punctures
  let ν (q : Puncture d.marks) : ℂ :=
    -Real.log 4 + (if q.1 then -(Real.pi / 2) else 3 * Real.pi / 2 : ℝ) * Complex.I
  have hν (q) : Complex.exp (ν q) = -Complex.I / 4 := by
    have h1 : Complex.exp ((if q.1 then -(Real.pi / 2) else 3 * Real.pi / 2 : ℝ) * Complex.I) =
        -Complex.I := by
      split_ifs
      · rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg]
        simp
      · rw [show 3 * Real.pi / 2 = Real.pi + Real.pi / 2 by ring, Complex.ofReal_add, add_mul,
          Complex.exp_add, Complex.exp_pi_mul_I]
        simp
    rw [Complex.exp_add, h1, Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log (by norm_num)]
    push_cast
    ring
  choose pl hpl using (bijective_place (marks := d.marks)).2
  have hplq (q) : pl (place q) = q := bijective_place.1 (hpl (place q))
  obtain ⟨ψ, σ, hψ, hσ, hσ0, hσ1, hψj⟩ := exists_rowTurns fun j => ν (pl j) - w (pl j)
  let ρ := rowChart (size d.marks)
  have hψq (q : Puncture d.marks) : ∀ᶠ z : ℂ in 𝓝 (place q : ℂ), ∀ t, ψ t (ρ z) =
      ρ ((place q + Complex.exp (σ t * (ν q - w q)) * (z - place q) : ℂ) : OnePoint ℂ) := by
    simpa only [hplq] using hψj (place q)
  have hψself (q : Puncture d.marks) (t : ℝ) : ψ t (ρ ((place q : ℂ) : OnePoint ℂ)) =
      ρ ((place q : ℂ) : OnePoint ℂ) := by
    rw [(hψq q).self_of_nhds t, sub_self, mul_zero, add_zero]
  have hmap (q : Puncture d.marks) : MarkedPoint.map (g.trans (ψ 1)) (m q) = punctureMark d q := by
    have hpt : g (m q).pt = ρ ((place q : ℂ) : OnePoint ℂ) := by
      rw [← (hmq q).2.2.1, ← hK1, hKq q _ (hx0 q)]
    refine MarkedPoint.ext_of ?_ (hmq q).2.1 ?_ (hmq q).1
    · exact ((congrArg (ψ 1) hpt).trans (hψself q 1)).trans (punctureMark_pt d q).symm
    · have hψd : HasMFDerivAt (𝓡 2) (𝓡 2) (ψ 1) (g (m q).pt)
          (mfderiv (𝓡 2) (𝓡 2) (ψ 1) (ρ ((place q : ℂ) : OnePoint ℂ))) := by
        rw [hpt]
        exact ((ψ 1).mdifferentiable (by simp) _).hasMFDerivAt
      have h1 := (hψd.comp (m q).pt (g.mdifferentiable (by simp) _).hasMFDerivAt).mfderiv
      have h2 := mfderiv_apply_of_turn (R := fun z : ℂ => ρ z) (ψ := ψ 1)
        ((isLocalDiffeomorphAt_rowChart (mem_iUnion.2 ⟨place q, Metric.mem_ball_self
          (by norm_num)⟩)).mdifferentiableAt (by simp)) ((ψ 1).mdifferentiable (by simp) _)
        ((hψq q).mono fun z hz => hz 1) (ζ q)
      have h3 : Complex.exp (σ 1 * (ν q - w q)) * ζ q = -Complex.I / 4 := by
        rw [hσ1, Complex.ofReal_one, one_mul, Complex.exp_sub, hw, hν, div_mul_cancel₀ _ (hζ q)]
      rw [h3] at h2
      exact (DFunLike.congr_fun h1 (m q).vec).trans ((congrArg (mfderiv (𝓡 2) (𝓡 2) (ψ 1)
        (ρ ((place q : ℂ) : OnePoint ℂ))) (hgζ q).symm).trans (h2.trans (punctureMark_vec q).symm))
  obtain ⟨F, hF⟩ := exists_placedSurfaceIso ((hψ.preserves _ 1).comp hg
    ((ψ 1).mdifferentiable (by simp)) (g.mdifferentiable (by simp))) hm hmap
  refine ⟨F, fun _ => ⟨c, ⟨fun p => ρ.symm (ψ p.1 (ρ (K p))), ?_⟩, hc,
    fun s => ρ.symm.bijective.comp ((ψ s).bijective.comp (ρ.bijective.comp (hKb s))), fun x => ?_,
    fun x => ?_, fun q x₀ hx₀ => ⟨fun s => ?_, ?_⟩⟩⟩
  · have h1 : Continuous fun p : ℝ × (ClosedOrientedManifold.sphere 2).carrier => ψ p.1 p.2 :=
      hψ.contMDiff.continuous
    exact ρ.symm.continuous.comp (h1.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (ρ.continuous.comp K.continuous)))
  · simp [hψ.apply_zero, hK0]
  · change ρ (ρ.symm (ψ (1 : unitInterval) (ρ (K (1, x))))) = F.toDiffeomorph (τ x)
    rw [ρ.apply_symm_apply, hK1, hF]
    rfl
  · change ρ.symm (ψ s (ρ (K (s, x₀)))) = _
    rw [hKq q x₀ hx₀, hψself, ρ.symm_apply_apply]
  · have hπ := Real.pi_pos
    obtain ⟨δ, hδ, hP⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
      (hturn q (ν q - w q) σ hσ hσ0 hσ1 (Real.pi / 2) (by positivity) _ (hψq q))
    obtain rfl := eq_of_support_eq_singleton hx₀ (hx0 q)
    have hlt : ∀ᶠ y : d.sphere.Space in 𝓝 (x q 0), y.1 (d.tangent q.1 q.2) < δ := by
      refine (continuous_apply _ |>.comp continuous_subtype_val).continuousAt.eventually
        (gt_mem_nhds ?_)
      rw [Function.comp_apply, edgePoint_right _ (pair_mem_faces_tangent q).1
        (left_mem_Icc.2 zero_le_one)]
      exact hδ
    filter_upwards [hlt] with y hy hs a b γ hγ
    obtain ⟨-, hyx⟩ := eq_edgePoint (pair_mem_faces_tangent q).2 (pair_mem_faces_tangent q).1
      hs.subset
    have hy0 : 0 < y.1 (d.tangent q.1 q.2) := (y.2.1 _).lt_of_ne'
      ((StratifiedComplex.ne_zero_iff_mem_support _ _).2 (by simp [hs]))
    obtain ⟨θ', hθ', hab⟩ := hP ⟨hy0, hy⟩ a b γ fun s z hz hKz => by
      rw [hγ s]
      change ρ.symm (ψ s (ρ (K (s, y)))) = _
      rw [← hyx]
      change ρ.symm (ψ s (ρ (K (s, x q _)))) = _
      rw [hKz, hz s, ρ.symm_apply_apply]
    rw [add_sub_cancel] at hθ'
    have him : (ν q).im = if q.1 then -(Real.pi / 2) else 3 * Real.pi / 2 := by
      simp only [ν, Complex.add_im, Complex.neg_im, Complex.ofReal_im, Complex.im_ofReal_mul,
        Complex.I_im, mul_one, neg_zero, zero_add]
    rw [him, abs_lt] at hθ'
    by_cases hb : q.1 = true
    · rw [if_pos hb] at hθ' hab ⊢
      exact hab.isThrough_right ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    · rw [if_neg hb] at hθ' hab ⊢
      exact hab.isThrough_left ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩

/-- **Standard positions exist.** -/
theorem exists_isStandardPosition (h : IsEquator d left right back)
    {τ : d.sphere.Space ≃ₜ d.surface.surface.carrier} (hτ : IsMarkedBy d τ) :
    ∃ F, IsStandardPosition h τ F := by
  by_cases hN : 0 < size d.marks
  · exact exists_isStandardPosition_of_pos h hN hτ
  obtain ⟨c⟩ := nonempty_homeomorph_onePoint (isDefectSphere_sphere h.toEquatorialSphere)
  obtain ⟨g, hg⟩ := exists_diffeomorph_sphere (c.symm.trans τ)
  obtain ⟨m, hm, -⟩ := hτ.exists_marks
  obtain ⟨F, -⟩ := exists_placedSurfaceIso hg hm fun q => absurd (place q).pos hN
  exact ⟨F, fun h => absurd h hN⟩

end DefectTQFT.RTDefect

end
