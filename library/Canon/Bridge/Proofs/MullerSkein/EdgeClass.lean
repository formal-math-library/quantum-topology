import Canon.Bridge.Proofs.MullerSkein.CornerSide
import Canon.Bridge.Proofs.MullerSkein.Gluing
import Canon.Bridge.Proofs.MullerSkein.SideArcPush
import Canon.Bridge.Proofs.MullerSkein.Triangulation
import Canon.Lemmas.Skein.MullerTransport.BraceletClass
import Canon.Lemmas.Surface.IdealRealization.FaceEmbedding
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.EdgeLink
import Canon.Skein.Muller.EdgeClass

/-!
# The class of an edge is the class of a link on the edge

An arc along a side of a face of a smooth triangulation of a marked surface is isotopic to the
lift of a link on the edge of that side, and the power of `v` of the edge class is that of the
lift. So, given the exchange law, each class of an edge is the class of a link on this edge.

## Main results

* `Surface.IdealTriangulation.exists_isEdgeLink_isotopicB`: the link of an arc along a side;
* `Surface.IdealTriangulation.exists_isEdgeLink_of_isEdgeClass`: the link of an edge class.
-/

noncomputable section

open Set Filter Topology Relation
open scoped Manifold ContDiff

namespace Surface.IdealTriangulation

open Canon.MarkedSurface Skein.MullerSkein

variable {M : Canon.MarkedSurface} {F E : Type*} (T : IdealTriangulation M.punctured F E)

/-- Two corners that follow one another are at one vertex. -/
theorem vertex_eq_of_transGen {p q : F × Fin 3}
    (h : TransGen (fun a b => CornerGlued T.side b a) p q) :
    T.vertex p.1 p.2 = T.vertex q.1 q.2 := by
  induction h with
  | single h => exact (Quot.sound h).symm
  | tail _ h ih => exact ih.trans (Quot.sound h).symm

/-- A smooth triangulation has no face on which another orientation for which it is smooth is
opposite to one that agrees with the surface. -/
theorem not_preservesAt_neg {U : TopologicalSpace.Opens M.carrier} (T : IdealTriangulation U F E)
    {o : Manifold.Orientation (𝓡∂ 2) M.carrier}
    {o' o'' : Manifold.Orientation (𝓡∂ 2) U} (ho : o'.Preserves o Subtype.val)
    (hs : T.IsSmooth (𝓡∂ 2) o') (hs' : T.IsSmooth (𝓡∂ 2) o'') (f : F) :
    ¬∀ p ∈ T.faceSet f, o''.PreservesAt (-o) Subtype.val p := by
  intro hneg
  obtain ⟨_, hg⟩ := hs
  obtain ⟨_, hg'⟩ := hs'
  obtain ⟨g, hge, -, hgb⟩ := hg f
  obtain ⟨g', hge', -, hgb'⟩ := hg' f
  let p : EuclideanSpace ℝ (Fin 2) := !₂[1 / 3, 1 / 3]
  have hp : planeToTriangle p ∈ idealTriangle :=
    planeToTriangle_mem_of_pos fun i => by fin_cases i <;> norm_num [p, planeToTriangle]
  have hEq : EqOn g' g (planeToTriangle ⁻¹' idealTriangle) := fun y hy =>
    (hge' y hy).trans (hge y hy).symm
  obtain ⟨b, hb, hbo⟩ := hgb p hp
  obtain ⟨b', hb', hbo'⟩ := hgb' p hp
  have hpe : g' p = g p := hEq hp
  have hbb : ∀ i, b i = b' i := fun i => by
    rw [hb, hb', mfderivWithin_congr_of_mem hEq hp]
    rfl
  have hor : o''.toFun (g p) = o'.toFun (g p) := by
    have key : ∀ (x y : U) (_ : y = x)
        (c : Module.Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) x))
        (c' : Module.Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) y)) (e : Fin 2 ≃ Fin (Module.finrank ℝ
          (EuclideanSpace ℝ (Fin 2)))),
        (∀ i, c i = c' i) → (c.reindex e).orientation = o'.toFun x →
          (c'.reindex e).orientation = o''.toFun y → o''.toFun x = o'.toFun x := by
      rintro x _ rfl c c' e hcc h h'
      rw [← h, ← h', show c = c' from Module.Basis.eq_of_apply_eq hcc]
    exact key (g p) (g' p) hpe b b' _ hbb hbo hbo'
  obtain ⟨A, hA, hAo⟩ := ho (g p)
  obtain ⟨A', hA', hAo'⟩ := hneg (g p) ⟨⟨planeToTriangle p, hp⟩, (hge p hp).symm⟩
  obtain rfl : A' = A := LinearEquiv.ext fun v => (hA' v).trans (hA v).symm
  rw [hor, hAo] at hAo'
  exact Module.Ray.ne_neg_self _ hAo'

/-- An arc along a side of a face is isotopic to the lift of a link on the edge of that side,
with the power of `v` of the edge class. -/
theorem exists_isEdgeLink_isotopicB (hS : M.BoundaryMarked)
    {o' : Manifold.Orientation (𝓡∂ 2) M.punctured}
    (ho : o'.Preserves (Manifold.Orientation.ofOther M.orientation) Subtype.val)
    (hs : T.IsSmooth (𝓡∂ 2) o') {T' : Canon.IdealTriangulation M}
    (eE : Fin T'.numEdges ≃ E) (eF : Fin T'.numFaces ≃ F)
    (hside : ∀ f k, eE (T'.side f k) = T.side (eF f) k)
    (hface : ∀ f, T'.face f = T.markedFace (eF f)) {f : F} {k : Fin 3}
    {a : ℝ × ℝ → M.carrier × ℝ}
    (A : Skein.MarkedTangle (𝓡∂ 2) (M.marked : Set M.carrier))
    (hpar : Skein.IsTangleParam (𝓡∂ 2) (M.marked : Set M.carrier)
      (fun i : Fin 0 => i.elim0) fun _ : Fin 1 => a)
    (hA : A.1.1 = Skein.bandSystemSet (fun i : Fin 0 => i.elim0) fun _ : Fin 1 => a)
    {c : ℝ → idealTriangle}
    (hc : ∀ t ∈ Ioo (0 : ℝ) 1, (∀ i, 0 < (c t : Fin 3 → ℝ) i) ∧
      ∀ s ∈ Icc (-1 : ℝ) 1, (a (t, s)).1 = (T.faceMap f (c t) : M.carrier))
    (hci : InjOn c (Ioo 0 1))
    (hc₀ : Tendsto (fun t => (c t : Fin 3 → ℝ) k) (𝓝[>] 0) (𝓝 1))
    (hc₁ : Tendsto (fun t => (c t : Fin 3 → ℝ) (k + 1)) (𝓝[<] 1) (𝓝 1)) :
    ∃ (L : Link M) (h : Fin L.numCurves → ℝ → ℝ) (r : ℝ) (H : IsLiftHeight L h r),
      T'.IsEdgeLink (eE.symm (T.side f k)) L ∧ A.IsotopicB (liftTangle hS H) ∧
      ∀ n, IsEdgeClass.IsSimultaneousExponent (Manifold.Orientation.ofOther M.orientation)
        T f k (a (0, 0)).2 (a (1, 0)).2 n → liftExponent L h = n := by
  classical
  set γ : ℝ → M.carrier := fun t => (a (t, 0)).1 with hγdef
  obtain ⟨G, rfl⟩ := eF.surjective f
  -- the arc in the plane of the face
  set z : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => !₂[(c t : Fin 3 → ℝ) 1, (c t : Fin 3 → ℝ) 2]
  have hplane : ∀ t, planeToTriangle (z t) = c t := fun t => by
    funext i
    have := idealTriangle_sum (c t).2 0
    fin_cases i <;> simp [z, planeToTriangle] at this ⊢
    linarith
  have hcoord : ∀ (j : Fin 3) (p : EuclideanSpace ℝ (Fin 2)),
      Canon.stdTriangleCoord j p = planeToTriangle p j := fun j p => by
    fin_cases j <;> simp [Canon.stdTriangleCoord, planeToTriangle]
  have hzint : ∀ t ∈ Ioo (0 : ℝ) 1, z t ∈ Canon.stdTriangleInterior := fun t ht =>
    mem_stdTriangleInterior_iff.2 (hplane t ▸ (hc t ht).1)
  have hzstd : ∀ t, z t ∈ Canon.stdTriangle := fun t =>
    mem_stdTriangle_of_mem ((hplane t).symm ▸ (c t).2)
  have hγz : ∀ t ∈ Ioo (0 : ℝ) 1, γ t = T'.face G (z t) := fun t ht => by
    have hm : planeToTriangle (z t) ∈ idealTriangle := (hplane t).symm ▸ (c t).2
    rw [hface, T.markedFace_of_mem _ hm,
      show (⟨planeToTriangle (z t), hm⟩ : idealTriangle) = c t from Subtype.ext (hplane t)]
    exact (hc t ht).2 0 (by simp)
  have hrect0 : ∀ t ∈ Icc (0 : ℝ) 1, (t, (0 : ℝ)) ∈ Skein.bandRect := fun t ht => ⟨ht, by simp⟩
  have hv : ∀ q ∈ Skein.bandRect, (a q).1 = γ q.1 := by
    rintro ⟨t, s⟩ ⟨ht, hs⟩
    by_cases ht' : t ∈ Ioo (0 : ℝ) 1
    · exact ((hc t ht').2 s hs).trans ((hc t ht').2 0 (by simp)).symm
    · refine (hpar.2.1 0 t ?_ s hs).2
      rcases ht.1.eq_or_lt with e | e
      · exact .inl e.symm
      · exact .inr (ht.2.eq_or_lt.resolve_right fun e' => ht' ⟨e, e'⟩)
  obtain ⟨hγ, hv₀, -, -, -⟩ := hpar.curve_height fun q hq =>
    (hv q hq).trans (hv (q.1, 0) (hrect0 _ hq.1)).symm
  have hmk : ∀ b, γ (endParam b) ∈ M.marked := fun b =>
    (hpar.2.1 0 (endParam b) (by cases b <;> simp [endParam]) 0 (by simp)).1
  have hinj : InjOn γ (Ioo 0 1) := fun s hs t ht e => hci hs ht <| by
    have h : T.faceMap (eF G) (c s) = T.faceMap (eF G) (c t) := Subtype.val_injective <|
      ((hc s hs).2 0 (by simp)).symm.trans (e.trans ((hc t ht).2 0 (by simp)))
    exact (T.eq_of_faceMap_eq_of_pos (hc s hs).1 h).2
  -- the ends
  let kv : Bool → Fin 3 := fun b => bif b then k + 1 else k
  have hlim : ∀ b, Tendsto (fun τ => planeToTriangle (z (fromEndTime b τ)) (kv b)) (𝓝[>] 0)
      (𝓝 1) := fun b => by
    simp only [hplane]
    cases b
    · exact hc₀
    · refine hc₁.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · rw [show fromEndTime true = fun τ => 1 - τ from funext fromEndTime_true]
        simpa using ((continuous_sub_left (1 : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
        simpa using hτ
  have hzv : ∀ b, Tendsto (fun τ => z (fromEndTime b τ)) (𝓝[>] 0)
      (𝓝[Canon.stdTriangle] Canon.stdTriangleVertex (kv b)) := fun b => by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun τ => hzstd _⟩
    have hcoords : ∀ j, Tendsto (fun τ => planeToTriangle (z (fromEndTime b τ)) j) (𝓝[>] 0)
        (𝓝 (if j = kv b then 1 else 0)) := fun j => by
      by_cases hj : j = kv b
      · rw [if_pos hj, hj]
        exact hlim b
      · rw [if_neg hj]
        refine squeeze_zero (fun τ => mem_stdTriangle_iff.1 (hzstd _) j) (fun τ => ?_)
          (by simpa using (hlim b).const_sub 1)
        have hsum := planeToTriangle_sum (z (fromEndTime b τ))
        have hnn := mem_stdTriangle_iff.1 (hzstd (fromEndTime b τ))
        have := hnn 0; have := hnn 1; have := hnn 2
        revert hj
        generalize kv b = n
        fin_cases j <;> fin_cases n <;> simp <;> linarith
    have key : Tendsto (fun τ => !₂[planeToTriangle (z (fromEndTime b τ)) 1,
        planeToTriangle (z (fromEndTime b τ)) 2]) (𝓝[>] 0)
        (𝓝 (Canon.stdTriangleVertex (kv b))) := by
      have hv' : Canon.stdTriangleVertex (kv b) =
          !₂[if 1 = kv b then (1 : ℝ) else 0, if 2 = kv b then 1 else 0] := by
        generalize kv b = n
        ext i
        fin_cases n <;> fin_cases i <;> simp [Canon.stdTriangleVertex]
      rw [hv']
      exact ((PiLp.continuous_toLp 2 _).tendsto _).comp (tendsto_pi_nhds.2 fun i => by
        fin_cases i
        exacts [hcoords 1, hcoords 2])
    simpa [planeToTriangle_apply_one, planeToTriangle_apply_two, z] using key
  have hI : ∀ b, ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ ∈ Ioo (0 : ℝ) 1 ∧ fromEndTime b τ ∈ Ioo (0 : ℝ) 1 :=
    fun b => by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with τ hτ
    exact ⟨hτ, by cases b <;> simp [hτ.1, hτ.2]⟩
  have hvert : ∀ b, T'.face G (Canon.stdTriangleVertex (kv b)) = γ (endParam b) := fun b => by
    refine tendsto_nhds_unique ((T'.face_continuousOn G _
      (Canon.stdTriangleVertex_mem _)).tendsto.comp (hzv b)) ?_
    have hcont : ContinuousOn (fun τ => γ (fromEndTime b τ)) (Icc 0 1) :=
      hγ.continuousOn.comp (contDiff_fromEndTime b).continuous.continuousOn
        fun _ => fromEndTime_mem
    have h := ((hcont 0 (left_mem_Icc.2 zero_le_one)).mono Ioo_subset_Icc_self).tendsto
    rw [fromEndTime_zero, nhdsWithin_Ioo_eq_nhdsGT zero_lt_one] at h
    exact h.congr' ((hI b).mono fun τ hτ => hγz _ hτ.2)
  -- boxes and germs
  obtain ⟨B, hB, hBm⟩ := exists_boundaryBoxes (P := M.marked) hS
  have hgerm : ∀ b, Nonempty
      ((B ⟨_, hmk b⟩).EndGerm fun τ => γ (fromEndTime b τ)) := fun b => by
    refine (B ⟨_, hmk b⟩).exists_endGerm (hγ.comp
      (contMDiff_iff_contDiff.2 (contDiff_fromEndTime b)).contMDiffOn fun _ => fromEndTime_mem)
      ?_ (congrArg γ (fromEndTime_zero b))
    have hne : ∀ t ∈ Icc (0 : ℝ) 1, curveVelocityWithin M true γ t ≠ 0 := fun t ht h0 =>
      hv₀ t ht (ContinuousLinearMap.ext_ring h0)
    cases b
    · exact hne 0 (left_mem_Icc.2 zero_le_one)
    · show curveVelocityWithin M true (fun τ => γ (1 - τ)) 0 ≠ 0
      rw [curveVelocityWithin_reverse ⟨le_rfl, zero_le_one⟩
        ((hγ (1 - 0) (by simp)).mdifferentiableWithinAt (by simp))]
      simpa using hne (1 - 0) (by simp)
  let g := fun b => (hgerm b).some
  -- the corner which follows is above
  let cn : Bool → Fin T'.numFaces × Fin 3 := fun b => (G, kv b + 2)
  have hcn : ∀ b, (cn b).2 + 1 = kv b := fun b => by
    simp [cn, add_assoc, show (2 : Fin 3) + 1 = 0 from rfl]
  have habove : γ 0 = γ 1 → ∀ b, TransGen T'.gluing.NextCorner (cn b) (cn (!b)) →
      ∀ᶠ r in 𝓝[>] 0, (g b).G r < (g (!b)).G r := by
    intro hloop b hb
    have hp : γ (endParam (!b)) = γ (endParam b) := by cases b <;> simp [endParam, hloop]
    have hcn0 : T'.face (cn b).1 (Canon.stdTriangleVertex ((cn b).2 + 1)) = γ (endParam b) := by
      rw [hcn]; exact hvert b
    -- a window in which the arc stays near the corner
    have hwin : ∀ (b : Bool) (η : ℝ), 0 < η → ∃ τ₀ ∈ Ioc 0 (g b).width, ∀ τ ∈ Ioc 0 τ₀,
        fromEndTime b τ ∈ Ioo (0 : ℝ) 1 ∧
        1 - η < planeToTriangle (z (fromEndTime b τ)) (kv b) := fun b η hη => by
      have h := ((hI b).and ((hlim b).eventually (lt_mem_nhds (show 1 - η < 1 by linarith))))
      obtain ⟨τ₀, hτ₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 h
      refine ⟨min τ₀ (g b).width, ⟨lt_min hτ₀ (g b).width_pos, min_le_right _ _⟩,
        fun τ hτ => ?_⟩
      obtain ⟨h1, h2⟩ := hsub ⟨hτ.1, hτ.2.trans (min_le_left _ _)⟩
      exact ⟨h1.2, h2⟩
    have hback : ∀ (b : Bool) {τ₀ r : ℝ}, τ₀ ∈ Ioc 0 (g b).width →
        r ∈ Ioc 0 ‖(B ⟨_, hmk b⟩).coord (γ (fromEndTime b τ₀))‖ → ∃ τ ∈ Ioc 0 τ₀,
          ‖(B ⟨_, hmk b⟩).coord (γ (fromEndTime b τ))‖ = r ∧
          HalfPolar.slope ((B ⟨_, hmk b⟩).coord (γ (fromEndTime b τ))) = (g b).G r := by
      intro b τ₀ r hτ₀ hr
      have hmono := (g b).strictMono.monotoneOn (Ioc_subset_Icc_self hτ₀)
        (right_mem_Icc.2 (g b).width_pos.le) hτ₀.2
      obtain ⟨τ, hτ, hτr⟩ := (g b).surj r ⟨hr.1, hr.2.trans hmono⟩
      refine ⟨τ, ⟨hτ.1, ?_⟩, hτr, by rw [(g b).slope_eq τ hτ, hτr]⟩
      exact ((g b).strictMono.le_iff_le (Ioc_subset_Icc_self hτ) (Ioc_subset_Icc_self hτ₀)).1
        (hτr.le.trans hr.2)
    have hpos : ∀ (b : Bool) {τ₀ : ℝ}, τ₀ ∈ Ioc 0 (g b).width →
        0 < ‖(B ⟨_, hmk b⟩).coord (γ (fromEndTime b τ₀))‖ := fun b τ₀ hτ₀ => by
      have := (g b).strictMono (left_mem_Icc.2 (g b).width_pos.le) (Ioc_subset_Icc_self hτ₀) hτ₀.1
      simp only [(g b).coord_zero, norm_zero] at this
      exact this
    obtain ⟨τ₀, hτ₀, hwin₀⟩ := hwin b (1 / 2) one_half_pos
    set ρ := ‖(B ⟨_, hmk b⟩).coord (γ (fromEndTime b τ₀))‖
    have hρ : 0 < ρ := hpos b hτ₀
    obtain ⟨η, hη, hslope⟩ := T'.exists_slope_gt_of_transGen (hmk b) (B ⟨_, hmk b⟩)
      (fun x hx hxm => hBm ⟨_, hmk b⟩ x hxm hx) hcn0 hb hρ
      ((g b).continuousOn_G.mono (Ioc_subset_Ioc_right ((g b).strictMono.monotoneOn
        (Ioc_subset_Icc_self hτ₀) (right_mem_Icc.2 (g b).width_pos.le) hτ₀.2)))
      (fun r hr => by
        obtain ⟨τ, hτ, hτr, hτs⟩ := hback b hτ₀ hr
        obtain ⟨ht, hhalf⟩ := hwin₀ τ hτ
        have hτw : τ ∈ Ioc 0 (g b).width := ⟨hτ.1, hτ.2.trans hτ₀.2⟩
        refine ⟨z (fromEndTime b τ), hzint _ ht, ?_, ?_, ?_⟩
        · rw [hcn, hcoord]; linarith
        · show T'.face G _ ∈ _
          rw [← hγz _ ht]
          exact (g b).mem τ (Ioc_subset_Icc_self hτw)
        · show (B ⟨_, hmk b⟩).coord (T'.face G _) = _
          rw [← hγz _ ht, ← hτs, ← hτr, HalfPolar.point_norm_slope ((g b).coord_mem_domain hτw)])
    obtain ⟨τ₁, hτ₁, hwin₁⟩ := hwin (!b) η hη
    have hBeq : ∀ (p q : M.marked), p = q → ∀ x, (B p).coord x = (B q).coord x := by
      rintro p _ rfl x; rfl
    have hB' := hBeq ⟨_, hmk (!b)⟩ ⟨_, hmk b⟩ (Subtype.ext hp)
    filter_upwards [Ioo_mem_nhdsGT (hpos (!b) hτ₁)] with r hr
    obtain ⟨τ, hτ, hτr, hτs⟩ := hback (!b) hτ₁ (Ioo_subset_Ioc_self hr)
    obtain ⟨ht, hnear⟩ := hwin₁ τ hτ
    have hlt1 : planeToTriangle (z (fromEndTime (!b) τ)) (kv (!b)) < 1 := by
      have hpos' := mem_stdTriangleInterior_iff.1 (hzint _ ht)
      have hsum := planeToTriangle_sum (z (fromEndTime (!b) τ))
      have := hpos' 0; have := hpos' 1; have := hpos' 2
      generalize kv (!b) = n
      fin_cases n <;> simp <;> linarith
    obtain ⟨-, -, -, hgt⟩ := hslope (z (fromEndTime (!b) τ)) (hzstd _)
      (by rw [hcn, hcoord]; exact hnear) (by rw [hcn, hcoord]; exact hlt1)
    have hγ' : T'.face (cn (!b)).1 (z (fromEndTime (!b) τ)) = γ (fromEndTime (!b) τ) :=
      (hγz _ ht).symm
    rw [hγ', ← hB', hτs, hτr] at hgt
    exact hgt
  have hloop' : γ 0 = γ 1 → TransGen T'.gluing.NextCorner (cn false) (cn true) ∨
      TransGen T'.gluing.NextCorner (cn true) (cn false) := fun hloop => by
    refine T'.transGen_or_transGen_of_vertex_eq (hmk false) (B ⟨_, hmk false⟩)
      (fun x hx hxm => hBm ⟨_, hmk false⟩ x hxm hx)
      (by rw [hcn]; exact hvert false)
      (by rw [hcn, show T'.face (cn true).1 _ = γ 1 from hvert true]; exact hloop.symm) ?_
    intro e
    have : kv false + 2 = kv true + 2 := congrArg Prod.snd e
    simp [kv] at this
  set lo : Bool := if TransGen T'.gluing.NextCorner (cn false) (cn true) then false else true
    with hlo
  obtain ⟨L, h, r, H, hiso, hn, hcl, harc, hhom, hexp₀, hexp₁⟩ :=
    exists_link_isotopicB hS B hB A hpar hA hv hinj hmk g lo fun hloop => by
      refine habove hloop lo ?_
      rw [hlo]
      split_ifs with hcase
      exacts [hcase, (hloop' hloop).resolve_left hcase]
  -- the corners of the two parts of the library
  have hR : ∀ b b' : Bool, TransGen T'.gluing.NextCorner (cn b) (cn b') →
      TransGen (fun p q => CornerGlued T.side q p) (eF G, kv b) (eF G, kv b') := fun b b' hb => by
    have := hb.lift (p := fun p q => CornerGlued T.side q p)
      (fun e : Fin T'.numFaces × Fin 3 => (eF e.1, e.2 + 1))
      fun x y hxy => (T'.gluing.nextCorner_iff_cornerGlued eE eF hside x y).1 hxy
    simpa only [Function.onFun, hcn] using this
  have hR' : ∀ b b' : Bool,
      TransGen (fun p q => CornerGlued T.side q p) (eF G, kv b) (eF G, kv b') →
      TransGen T'.gluing.NextCorner (cn b) (cn b') := fun b b' hb => by
    have := hb.lift (p := T'.gluing.NextCorner) (fun e : F × Fin 3 => (eF.symm e.1, e.2 + 2))
      fun x y hxy => (T'.gluing.nextCorner_iff_cornerGlued eE eF hside _ _).2 (by
        simpa [add_assoc, show (2 : Fin 3) + 1 = 0 from rfl] using hxy)
    simpa [Function.onFun, cn] using this
  have hsame : ∀ b b' : Bool, TransGen (fun p q => CornerGlued T.side q p) (eF G, kv b)
      (eF G, kv b') → γ (endParam b) = γ (endParam b') := fun b b' hb => by
    have := T'.face_vertex_eq_of_reflTransGen (hR' b b' hb).to_reflTransGen
    rw [hcn, hcn] at this
    exact (hvert b).symm.trans (this.trans (hvert b'))
  refine ⟨L, h, r, H, T'.isEdgeLink_of_isArcHomotopic hn hcl harc fun j => ?_, hiso,
    fun n hn' => ?_⟩
  · -- the arc in the face is homotopic to the side
    set σ : ℝ → M.carrier := fun t => T'.face G (Canon.sidePath k t)
    set zbar : ℝ → EuclideanSpace ℝ (Fin 2) := fun t =>
      if t = 0 then Canon.stdTriangleVertex k else if t = 1 then Canon.stdTriangleVertex (k + 1)
        else z t
    have hzbar : ∀ t ∈ Ioo (0 : ℝ) 1, zbar t = z t := fun t ht => by
      simp [zbar, ht.1.ne', ht.2.ne]
    have hzmem : ∀ t, zbar t ∈ Canon.stdTriangle := fun t => by
      simp only [zbar]
      split_ifs
      exacts [Canon.stdTriangleVertex_mem _, Canon.stdTriangleVertex_mem _, hzstd t]
    have hzI : ContinuousOn z (Ioo 0 1) := by
      have hemb := (T.isEmbedding_faceMap_interior (eF G))
      rw [continuousOn_iff_continuous_domRestrict]
      have hcu : Continuous fun t : Ioo (0 : ℝ) 1 =>
          (⟨c t, (hc t t.2).1⟩ : {x : idealTriangle // ∀ i, 0 < (x : Fin 3 → ℝ) i}) := by
        refine hemb.continuous_iff.2 (IsEmbedding.subtypeVal.continuous_iff.2 ?_)
        refine (continuousOn_iff_continuous_domRestrict.1
          (hγ.continuousOn.mono Ioo_subset_Icc_self)).congr fun t => ?_
        exact (hc t t.2).2 0 (by simp)
      have hc' : Continuous fun t : Ioo (0 : ℝ) 1 => ((c t : idealTriangle) : Fin 3 → ℝ) :=
        continuous_subtype_val.comp (continuous_subtype_val.comp hcu)
      show Continuous fun t : Ioo (0 : ℝ) 1 => z t
      exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
        fin_cases i
        exacts [(continuous_apply 1).comp hc', (continuous_apply 2).comp hc'])
    have hzc : ContinuousOn zbar (Icc 0 1) := by
      intro t ht
      by_cases ht' : t ∈ Ioo (0 : ℝ) 1
      · refine ((hzI.congr hzbar).continuousAt (Ioo_mem_nhds ht'.1 ht'.2)).continuousWithinAt
      · rcases ht.1.eq_or_lt with rfl | h0
        · rw [continuousWithinAt_Icc_iff_Ici zero_lt_one, ← continuousWithinAt_Ioi_iff_Ici]
          show Tendsto zbar (𝓝[>] 0) (𝓝 (zbar 0))
          rw [show zbar 0 = Canon.stdTriangleVertex k from if_pos rfl]
          exact ((hzv false).mono_right nhdsWithin_le_nhds).congr'
            ((hI false).mono fun τ hτ => (hzbar τ hτ.1).symm)
        · obtain rfl : t = 1 := ht.2.eq_or_lt.resolve_right fun e => ht' ⟨h0, e⟩
          rw [continuousWithinAt_Icc_iff_Iic zero_lt_one, ← continuousWithinAt_Iio_iff_Iic]
          show Tendsto zbar (𝓝[<] 1) (𝓝 (zbar 1))
          rw [show zbar 1 = Canon.stdTriangleVertex (k + 1) by simp [zbar]]
          have hflip : Tendsto (fun t : ℝ => 1 - t) (𝓝[<] 1) (𝓝[>] 0) :=
            tendsto_nhdsWithin_iff.2 ⟨by
                simpa using ((continuous_sub_left (1 : ℝ)).tendsto 1).mono_left nhdsWithin_le_nhds,
              by
                filter_upwards [self_mem_nhdsWithin] with t (ht : t < 1)
                exact sub_pos.2 ht⟩
          refine (((hzv true).mono_right nhdsWithin_le_nhds).comp hflip).congr' ?_
          filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
          simp [hzbar t ht]
    have hsp : ∀ t ∈ Icc (0 : ℝ) 1, Canon.sidePath k t ∈ Canon.stdTriangle := fun t ht =>
      Canon.sidePath_mem_stdTriangle k ht
    obtain ⟨b, hb⟩ := (T'.edge (T'.side G k)).exists_isArcHomotopic (σ := σ)
      ((T'.face_continuousOn G).comp (Canon.continuous_sidePath k).continuousOn hsp)
      ((T'.face_side G k).injOn.comp (Canon.sidePath_injective k).injOn
        fun t ht => Canon.sidePath_image k ▸ mem_image_of_mem _ ht)
      (by rw [← image_image (T'.face G), Canon.sidePath_image]; exact (T'.face_side G k).image_eq)
    rw [show eE.symm (T.side (eF G) k) = T'.side G k by rw [← hside, eE.symm_apply_apply]]
    refine ⟨b, (hhom j).trans (IsArcHomotopic.trans ?_ hb)⟩
    have hmem : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
        (1 - q.1) • zbar q.2 + q.1 • Canon.sidePath k q.2 ∈ Canon.stdTriangle := fun q hq =>
      Canon.convex_stdTriangle (hzmem _) (hsp _ hq.2) (sub_nonneg.2 hq.1.2) hq.1.1
        (sub_add_cancel _ _)
    refine ⟨fun q => T'.face G ((1 - q.1) • zbar q.2 + q.1 • Canon.sidePath k q.2),
      (T'.face_continuousOn G).comp (((continuous_const.sub continuous_fst).continuousOn.smul
        (hzc.comp continuousOn_snd fun q hq => hq.2)).add
        (continuous_fst.continuousOn.smul
          ((Canon.continuous_sidePath k).comp continuous_snd).continuousOn)) hmem,
      fun t ht => ?_, fun t _ => by simp [σ], fun s _ => ?_, fun s hs t ht => ?_⟩
    · have h0 : T'.face G (zbar t) = γ t := by
        by_cases ht' : t ∈ Ioo (0 : ℝ) 1
        · rw [hzbar t ht', hγz t ht']
        · rcases ht.1.eq_or_lt with rfl | h0
          · simpa [zbar, kv, endParam] using hvert false
          · obtain rfl : t = 1 := ht.2.eq_or_lt.resolve_right fun e => ht' ⟨h0, e⟩
            simpa [zbar, kv, endParam] using hvert true
      simpa using h0
    · constructor
      · have : (1 - s) • zbar 0 + s • Canon.sidePath k 0 = Canon.stdTriangleVertex k := by
          rw [show zbar 0 = Canon.stdTriangleVertex k from if_pos rfl]
          simp [Canon.sidePath, ← add_smul]
        show T'.face G _ = γ 0
        rw [this]
        exact hvert false
      · have : (1 - s) • zbar 1 + s • Canon.sidePath k 1 = Canon.stdTriangleVertex (k + 1) := by
          rw [show zbar 1 = Canon.stdTriangleVertex (k + 1) by simp [zbar]]
          simp [Canon.sidePath, ← add_smul]
        show T'.face G _ = γ 1
        rw [this]
        exact hvert true
    · simp only [hzbar t ht]
      rcases hs.2.eq_or_lt with rfl | hs1
      · rw [sub_self, zero_smul, zero_add, one_smul]
        intro hm
        obtain ⟨u, hu, e⟩ := (T'.face_side G k).mapsTo
          (Canon.sidePath_image k ▸ mem_image_of_mem _ ht)
        exact (T'.edge (T'.side G k)).notMem_marked u hu (e ▸ hm)
      · refine T'.notMem_marked G _ (mem_stdTriangleInterior_iff.2 fun i => ?_)
        have h1 := mem_stdTriangleInterior_iff.1 (hzint t ht) i
        have h2 := mem_stdTriangle_iff.1 (hsp t (Ioo_subset_Icc_self ht)) i
        have e : planeToTriangle ((1 - s) • z t + s • Canon.sidePath k t) i =
            (1 - s) * planeToTriangle (z t) i + s * planeToTriangle (Canon.sidePath k t) i := by
          fin_cases i <;> simp [planeToTriangle]
          ring
        rw [e]
        exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) h1) (mul_nonneg hs.1 h2)
  · -- the power of `v`
    by_cases hloop : γ 0 = γ 1
    · obtain ⟨hne, hval⟩ := hexp₁ hloop
      rcases hn' with ⟨hv' | hv', -⟩ | ⟨-, o'', hs'', hor⟩
      · refine absurd ?_ hv'
        rcases hloop' hloop with h' | h'
        · exact T.vertex_eq_of_transGen (hR false true h')
        · exact (T.vertex_eq_of_transGen (hR true false h')).symm
      · exact absurd hv' hne
      · rcases hor with ⟨-, hend⟩ | ⟨hneg, -⟩
        · rw [hval]
          by_cases hcase : TransGen T'.gluing.NextCorner (cn false) (cn true)
          · rw [hlo, if_pos hcase]
            obtain ⟨hgt, hlt⟩ := hend.1 (hR false true hcase)
            rcases lt_or_gt_of_ne hne with h' | h'
            · rw [if_pos (by simpa [endParam] using h'), hlt h']
            · rw [if_neg (by simpa [endParam] using h'.le), hgt h']
          · rw [hlo, if_neg hcase]
            obtain ⟨hgt, hlt⟩ := hend.2.1 (hR true false ((hloop' hloop).resolve_left hcase))
            rcases lt_or_gt_of_ne hne with h' | h'
            · rw [if_neg (by simpa [endParam] using h'.le), hgt h']
            · rw [if_pos (by simpa [endParam] using h'), hlt h']
        · exact absurd hneg (T.not_preservesAt_neg ho hs hs'' _)
    · rw [hexp₀ hloop]
      rcases hn' with ⟨-, rfl⟩ | ⟨-, o'', hs'', hor⟩
      · rfl
      · rcases hor with ⟨-, hend⟩ | ⟨hneg, -⟩
        · exact (hend.2.2 (fun h' => hloop (hsame false true h'))
            fun h' => hloop (hsame true false h').symm).symm
        · exact absurd hneg (T.not_preservesAt_neg ho hs hs'' _)

/-- Given the exchange law, a class of an edge is the class of a link on this edge, read along
the identity between the two descriptions of the marked points. -/
theorem exists_isEdgeLink_of_isEdgeClass (hS : M.BoundaryMarked)
    {o' : Manifold.Orientation (𝓡∂ 2) M.punctured}
    (ho : o'.Preserves (Manifold.Orientation.ofOther M.orientation) Subtype.val)
    (hs : T.IsSmooth (𝓡∂ 2) o') {T' : Canon.IdealTriangulation M}
    (eE : Fin T'.numEdges ≃ E) (eF : Fin T'.numFaces ≃ F)
    (hside : ∀ f k, eE (T'.side f k) = T.side (eF f) k)
    (hface : ∀ f, T'.face f = T.markedFace (eF f)) {R : Type*} [CommRing R] {v : Rˣ}
    (hex : HasLiftExchange hS (Manifold.Orientation.ofOther M.orientation) v)
    {j : M.carrier → M.carrier}
    (hj : Skein.IsMarkedInclusion (Manifold.Orientation.ofOther M.orientation)
      (Manifold.Orientation.ofOther M.orientation) (M.marked : Set M.carrier)
      ((M.punctured : Set M.carrier)ᶜ) j) (hjid : ∀ x, j x = x)
    {i : Fin T'.numEdges}
    {x : Skein.MullerSkein (Manifold.Orientation.ofOther M.orientation)
      ((M.punctured : Set M.carrier)ᶜ) R (v ^ 2)}
    (hx : IsEdgeClass (Manifold.Orientation.ofOther M.orientation) v T (eE i) x) :
    ∃ L, T'.IsEdgeLink i L ∧
      x = Skein.MullerSkein.map hj R (v ^ 2)
          (liftValue hS (Manifold.Orientation.ofOther M.orientation) v L) := by
  obtain ⟨-, f, k, A, a, n, hfk, ⟨c, hpar, hc, hci, hc₀, hc₁⟩, hA, rfl, hn⟩ := hx
  have e : ((M.punctured : Set M.carrier)ᶜ) = (M.marked : Set M.carrier) := compl_compl _
  revert A hpar hj
  rw [e]
  intro hj A hpar hA
  obtain ⟨L, h, r, H, hL, hiso, hexp⟩ := T.exists_isEdgeLink_isotopicB hS ho hs eE eF hside hface
    A hpar hA hc hci hc₀ hc₁
  rw [hfk, eE.symm_apply_apply] at hL
  have him : (liftTangle hS H).image hj = liftTangle hS H := Skein.StatedTangle.ext_of_fst_eq <| by
    show Prod.map j id '' _ = _
    rw [show j = id from funext hjid, Prod.map_id]
    exact image_id _
  refine ⟨L, hL, ?_⟩
  rw [hex.liftValue_eq_smul_mk H, hexp n hn, map_smul, liftClass, Skein.MullerSkein.map_apply_mk,
      him]
  exact congrArg _ (Skein.MullerSkein.mk_eq_of_isotopic _ _ _ _ hiso)

end Surface.IdealTriangulation

end
