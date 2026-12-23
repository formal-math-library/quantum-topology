/-
Examples of knotted trivalent graphs in the 3-sphere.
-/
import Canon.Lemmas.Knot.TrivalentGraph.OfAmbient
import Canon.Lemmas.Knot.TrivalentGraph.SphereCharts
import Canon.Knot.TrivalentGraph.Witnesses.SquareSweep
import Canon.Knot.TrivalentGraph.Witnesses.Planar
import Canon.Lemmas.Knot.Stereographic
import Canon.QT.Witnesses.Topology.Knot.KnottedTrivalentGraph
import Canon.Topology.Knot.KnottedTrivalentGraph.Sanity
import Canon.Topology.Knot.KnottedTrivalentGraph.Widening.AmbientRThree

/-!
# Examples of knotted trivalent graphs

The library has ribbon graphs in several spaces: a theta graph in space whose ribbon runs along a
prism, a flat annulus in space and a Möbius band in space.  Here they are carried into the
3-sphere by the inverse stereographic projection and become knotted trivalent graphs
(`Knot.KnottedTrivalentGraph`): `prismTheta`, `flatUnknot` and `exists_moebius`.

The ribbons of the examples are locally planar and their pieces are piecewise smoothly immersed,
as the definition asks.  They also have a
collar, `Knot.KnottedTrivalentGraph.HasCollar`, as the graphs carried over from the library's
ribbon graphs have (`Knot.KTG.hasCollar_ofAmbient`).
-/

namespace Knot.KnottedTrivalentGraph

open Set Metric

/-- A knotted trivalent graph **has a collar** when it is the middle slice of a thickened
ribbon.  There are thickened discs `D v`, thickened bands `B i` and thickened
closed bands `R j`, maps of the pieces times the interval `[-1, 1]` of heights, which give the
pieces back at the height `0`; a thickened closed band closes up after one turn with the sign
of the band on the side and on the height; and the thickened pieces are embedded and pairwise
disjoint, the thickened bands away from their two ends. -/
def HasCollar (Γ : KnottedTrivalentGraph) : Prop :=
  ∃ (D : Fin Γ.nV → (ℝ × ℝ) × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (B : Fin Γ.nE → (ℝ × ℝ) × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (R : Fin Γ.nC → (ℝ × ℝ) × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
    (∀ v, ContinuousOn (D v) (closedBall 0 1 ×ˢ Icc (-1) 1)) ∧
    (∀ i, ContinuousOn (B i) ((Icc 0 1 ×ˢ Icc (-1) 1) ×ˢ Icc (-1) 1)) ∧
    (∀ j, Continuous (R j)) ∧
    (∀ j t s u, R j ((t + 1, s), u) =
      R j ((t, ((Γ.twist j : ℤ) : ℝ) * s), ((Γ.twist j : ℤ) : ℝ) * u)) ∧
    (∀ v (p : closedBall (0 : ℝ × ℝ) 1), D v ((p : ℝ × ℝ), 0) = Γ.disc v p) ∧
    (∀ i (q : unitInterval × Icc (-1 : ℝ) 1), B i (((q.1 : ℝ), (q.2 : ℝ)), 0) = Γ.band i q) ∧
    (∀ j (q : ℝ × Icc (-1 : ℝ) 1), R j ((q.1, (q.2 : ℝ)), 0) = Γ.ring j q) ∧
    InjOn (fun q : (Fin Γ.nV ⊕ Fin Γ.nE ⊕ Fin Γ.nC) × ((ℝ × ℝ) × ℝ) =>
        Sum.elim D (Sum.elim B R) q.1 q.2)
      {q | q.2 ∈ Sum.elim (fun _ => closedBall 0 1) (Sum.elim (fun _ => Ioo 0 1 ×ˢ Icc (-1) 1)
        (fun _ => Ico 0 1 ×ˢ Icc (-1) 1)) q.1 ×ˢ Icc (-1) 1}

end Knot.KnottedTrivalentGraph

namespace Knot.KTG

open Set Metric
open scoped ContDiff

/-- A ribbon graph of the library carried into the 3-sphere has a collar: its thickening is
carried along. -/
theorem hasCollar_ofAmbient {X : Type*} [TopologicalSpace X] (Γ : RibbonTrivalentGraph X)
    (f : X → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (hf : Continuous f)
    (hi : Function.Injective f) (hp : IsLocallyPlanar (f '' Γ.ribbon)) (hs : PiecesImmersed Γ f) :
    (ofAmbient Γ f hf hi hp hs).HasCollar := by
  obtain ⟨D, B, R, hD, hB, hR, hper, hd, hb, hr, hinj⟩ := Γ.tame
  refine ⟨fun v q => f (D v q), fun i q => f (B i q), fun j q => f (R j q),
    fun v => hf.comp_continuousOn (hD v), fun i => hf.comp_continuousOn (hB i),
    fun j => hf.comp (hR j), fun j t s u => congrArg f (hper j t s u),
    fun v p => congrArg f (hd v p), fun i q => congrArg f (hb i _),
    fun j q => congrArg f (hr j _), ?_⟩
  rintro ⟨c, q⟩ hq ⟨c', q'⟩ hq' h
  refine hinj hq hq' (hi ?_)
  rcases c with v | i | j <;> rcases c' with v' | i' | j' <;> exact h

/-- Space `ℝ³` inside the 3-sphere: the inverse stereographic projection, on triples. -/
noncomputable def spaceToSphere (p : (ℝ × ℝ) × ℝ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  stereoInv !₂[p.1.1, p.1.2, p.2]

/-- The inclusion of space into the 3-sphere is continuous. -/
theorem continuous_spaceToSphere : Continuous spaceToSphere := by
  unfold spaceToSphere
  refine continuous_stereoInv.comp ?_
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

/-- The inclusion of space into the 3-sphere is injective. -/
theorem injective_spaceToSphere : Function.Injective spaceToSphere := by
  intro p q h
  have h' := stereoInv_injective h
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h'
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h'
  have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h'
  simp at h0 h1 h2
  exact Prod.ext (Prod.ext h0 h1) h2

/-- The plane `z = 0` of space lies on the great 2-sphere `x₂ = 0` of the 3-sphere. -/
theorem spaceToSphere_apply_two {p : (ℝ × ℝ) × ℝ} (hp : p.2 = 0) :
    (spaceToSphere p : EuclideanSpace ℝ (Fin 4)) 2 = 0 := by
  rw [spaceToSphere, stereoInv_apply]
  simp [hp]

/-- The inclusion of space into the 3-sphere is an open embedding. -/
theorem isOpenEmbedding_spaceToSphere : Topology.IsOpenEmbedding spaceToSphere :=
  isOpenEmbedding_stereoInv_triple

/-- The inclusion of space into the 3-sphere is smooth as a map into `ℝ⁴`. -/
theorem contDiff_spaceToSphere :
    ContDiff ℝ ∞ fun p => (spaceToSphere p : EuclideanSpace ℝ (Fin 4)) :=
  contDiff_stereoInv_triple

/-- The inclusion of space into the 3-sphere is an immersion. -/
theorem injective_fderiv_spaceToSphere (p : (ℝ × ℝ) × ℝ) :
    Function.Injective
      (fderiv ℝ (fun p => (spaceToSphere p : EuclideanSpace ℝ (Fin 4))) p) :=
  injective_fderiv_stereoInv_triple p

/-- The complex line times the real line as space. -/
def complexToSpace (p : ℂ × ℝ) : (ℝ × ℝ) × ℝ :=
  ((p.1.re, p.1.im), p.2)

/-- The identification of `ℂ × ℝ` with space is continuous. -/
theorem continuous_complexToSpace : Continuous complexToSpace := by
  unfold complexToSpace
  fun_prop

/-- The identification of `ℂ × ℝ` with space is injective. -/
theorem injective_complexToSpace : Function.Injective complexToSpace := by
  rintro ⟨w, z⟩ ⟨w', z'⟩ h
  simp only [complexToSpace, Prod.mk.injEq] at h
  exact Prod.ext (Complex.ext h.1.1 h.1.2) h.2

/-- The identification of `ℂ × ℝ` with space is an open embedding. -/
theorem isOpenEmbedding_complexToSpace : Topology.IsOpenEmbedding complexToSpace :=
  (Complex.equivRealProdCLM.toHomeomorph.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding

open QT.Witnesses.Topology.Knot.KnottedTrivalentGraph in
/-- The ribbon of the prism theta graph lies on the surface of a box and is locally planar. -/
theorem isLocallyPlanar_thetaRibbon : IsLocallyPlanar thetaRibbon.ribbon := by
  let g : (ℝ × ℝ) × ℝ ≃ₜ (ℝ × ℝ) × ℝ :=
    (Homeomorph.refl (ℝ × ℝ)).prodCongr
      ((Homeomorph.mulLeft₀ (2 : ℝ) two_ne_zero).trans (Homeomorph.addRight (2 : ℝ)))
  refine (isLocallyPlanar_sphere_norm.image g.isOpenEmbedding).mono ?_
  rintro x ((hx | hx) | hx)
  · obtain ⟨v, p, hp, rfl⟩ := mem_iUnion.1 hx
    refine ⟨(p, if (v : ℕ) = 0 then -1 else 1), ?_, ?_⟩
    · show max ‖p‖ _ = (1 : ℝ)
      rw [max_eq_right]
      · split_ifs <;> simp
      · exact (mem_closedBall_zero_iff.1 hp).trans (by split_ifs <;> simp)
    · rw [show thetaRibbon.disc v p = (p, 4 * ((v : ℕ) : ℝ)) from thetaDisc_apply v p]
      refine Prod.ext rfl ?_
      have hv : (v : ℕ) < 2 := v.2
      show 2 * (if (v : ℕ) = 0 then (-1 : ℝ) else 1) + 2 = 4 * ((v : ℕ) : ℝ)
      rcases Nat.lt_or_ge (v : ℕ) 1 with h | h
      · rw [show (v : ℕ) = 0 by omega]; norm_num
      · rw [show (v : ℕ) = 1 by omega]; norm_num
  · obtain ⟨i, ⟨t, s⟩, ⟨ht, hs⟩, rfl⟩ := mem_iUnion.1 hx
    have hn := mem_sphere_zero_iff_norm.1 (thetaSide_mem_sphere i (σ := s / 2)
      (by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]))
    refine ⟨(thetaSide i (s / 2) 0, 2 * t - 1), ?_, ?_⟩
    · show max ‖_‖ ‖2 * t - 1‖ = (1 : ℝ)
      rw [hn, max_eq_left]
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [ht.1, ht.2]
    · rw [show thetaRibbon.band i (t, s) = (thetaSide i (s / 2) 0, 4 * t) from thetaBand_apply i (t, s)]
      refine Prod.ext rfl ?_
      show 2 * (2 * t - 1) + 2 = 4 * t
      ring
  · obtain ⟨j, -⟩ := mem_iUnion.1 hx
    exact j.elim0

/-- The ribbon of the flat unknot lies in a plane. -/
theorem isLocallyPlanar_unknot : IsLocallyPlanar KTGAmbientRThree.unknot.ribbon := by
  refine isLocallyPlanar_plane.mono ?_
  rintro x ((hx | hx) | hx)
  · obtain ⟨v, -⟩ := mem_iUnion.1 hx
    exact v.elim0
  · obtain ⟨i, -⟩ := mem_iUnion.1 hx
    exact i.elim0
  · obtain ⟨j, p, -, rfl⟩ := mem_iUnion.1 hx
    rfl

open QT.Witnesses.Topology.Knot.KnottedTrivalentGraph in
/-- The squares and the sides of the prism are affine, so the pieces of the prism theta graph are
smoothly immersed. -/
theorem piecesImmersed_thetaRibbon : PiecesImmersed thetaRibbon spaceToSphere := by
  refine piecesImmersed_of_immersion contDiff_spaceToSphere injective_fderiv_spaceToSphere
    (fun v => .of_leftInverse (fun q => (q, 4 * ((v : ℕ) : ℝ))) Prod.fst
      (fun p => (thetaDisc_apply v p).symm) (by fun_prop) differentiable_fst fun _ => rfl)
    (fun i => ?_) fun j => j.elim0
  refine .of_leftInverse (fun q => (thetaSide i (q.2 / 2) 0, 4 * q.1))
    (fun z => (z.2 / 4, 2 * if (i : ℕ) = 1 then z.1.1 else z.1.2))
    (fun q => (thetaBand_apply i (q.1, q.2)).symm) ?_ ?_ fun q => ?_
  all_goals fin_cases i <;> simp [thetaSide] <;> first | fun_prop | ring_nf

/-- The flat unknot is swept by a square loop, smooth between its corners. -/
theorem piecesImmersed_unknot : PiecesImmersed KTGAmbientRThree.unknot spaceToSphere := by
  refine piecesImmersed_of_immersion contDiff_spaceToSphere injective_fderiv_spaceToSphere
    (fun v => v.elim0) (fun i => i.elim0) fun _ => ?_
  refine (isPiecewiseImmersed_sweep (1 / 2, 1 / 2) (m := 5 / 16) (w := 1 / 16) (by norm_num)
    (by norm_num)).comp (G := ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ)
    (ContinuousLinearMap.contDiff _) (injective_fderiv_clm _ fun a b h => (Prod.mk.inj h).1)
    fun q => ?_
  refine Prod.ext ?_ rfl
  show SquareLoop.sweep (1 / 2, 1 / 2) (5 / 16) (1 / 16) (q.1, q.2) =
    ((1 / 2 : ℝ), (1 / 2 : ℝ)) + (5 / 16 + (q.2 : ℝ) / 16) • KTGAmbientRThree.squarePt q.1
  rw [SquareLoop.sweep]
  simp only [one_div, inv_mul_eq_div]
  rfl

/-- The Möbius band is a smooth immersion: the chart round a turn gives a left inverse. -/
theorem piecesImmersed_moebiusGraph :
    PiecesImmersed moebiusGraph (spaceToSphere ∘ complexToSpace) := by
  let L : ℂ × ℝ →L[ℝ] (ℝ × ℝ) × ℝ :=
    (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).prodMap (ContinuousLinearMap.id ℝ ℝ)
  refine piecesImmersed_of_immersion (f := spaceToSphere ∘ complexToSpace)
    (contDiff_spaceToSphere.comp L.contDiff) (fun p => injective_fderiv_comp
      (g := fun p => (spaceToSphere p : EuclideanSpace ℝ (Fin 4))) (h := L)
      (contDiff_spaceToSphere.differentiable (by simp) _) L.differentiableAt
      (injective_fderiv_spaceToSphere _)
      (injective_fderiv_clm L (Complex.equivRealProdCLM.injective.prodMap Function.injective_id) p))
    (fun v => v.elim0) (fun i => i.elim0) fun _ => ?_
  have hd : ContDiff ℝ ∞ fun q : ℝ × ℝ => RibbonTrivalentGraph.mobius (q, 0) := by
    unfold RibbonTrivalentGraph.mobius
    refine ((Complex.ofRealCLM.contDiff.comp (?_ : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      3 + q.2 * Real.cos (Real.pi * q.1) - 0 * Real.sin (Real.pi * q.1))).mul
      (Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
        (?_ : ContDiff ℝ ∞ fun q : ℝ × ℝ => 2 * Real.pi * q.1)).mul contDiff_const))).prodMk ?_ <;>
      fun_prop
  refine .of_immersion _ (fun q => rfl) (fun _ => hd.contDiffAt) fun q => ?_
  obtain ⟨t₀, s₀, hs₀⟩ := q
  have hmem : ((t₀, s₀), 0) ∈ (moebiusChart t₀).target :=
    ⟨by norm_num, moebiusRadius_pos hs₀ (by norm_num)⟩
  refine injective_fderiv_of_leftInverse (g := fun p => ((moebiusChart t₀) p).1) ?_
    (hd.differentiable (by simp) _) ?_
  · set x := RibbonTrivalentGraph.mobius ((t₀, s₀), 0) with hx
    have hw : x.1 * Complex.exp (((-(2 * Real.pi * t₀) : ℝ) : ℂ) * Complex.I) ∈
        Complex.slitPlane := (moebiusChart t₀).map_target hmem
    have h0 : x.1 ≠ 0 := fun e => Complex.slitPlane_ne_zero hw (by simp [e])
    have hlin : DifferentiableAt ℝ (fun p : ℂ × ℝ =>
        p.1 * Complex.exp (((-(2 * Real.pi * t₀) : ℝ) : ℂ) * Complex.I)) x := by fun_prop
    have hlog : DifferentiableAt ℝ (fun p : ℂ × ℝ => (Complex.log
        (p.1 * Complex.exp (((-(2 * Real.pi * t₀) : ℝ) : ℂ) * Complex.I))).im) x :=
      DifferentiableAt.comp x (g := Complex.im) (f := fun p : ℂ × ℝ => Complex.log
        (p.1 * Complex.exp (((-(2 * Real.pi * t₀) : ℝ) : ℂ) * Complex.I)))
        Complex.imCLM.differentiableAt
        (DifferentiableAt.comp x (g := Complex.log)
          ((Complex.differentiableAt_log hw).restrictScalars ℝ) hlin)
    simp only [Complex.log_im] at hlog
    have hturn : DifferentiableAt ℝ (fun p : ℂ × ℝ => moebiusTurn t₀ p.1) x := by
      simpa only [moebiusTurn, div_eq_mul_inv] using
        (hlog.mul_const (2 * Real.pi)⁻¹).const_add t₀
    have hn : DifferentiableAt ℝ (fun p : ℂ × ℝ => ‖p.1‖) x :=
      differentiableAt_fst.norm ℝ h0
    exact hturn.prodMk (((hn.sub_const 3).fun_mul (hturn.const_mul _).cos).fun_add
      (differentiableAt_snd.fun_mul (hturn.const_mul _).sin))
  · have hc : Filter.Tendsto (fun q : ℝ × ℝ => (q, (0 : ℝ))) (nhds (t₀, s₀)) (nhds ((t₀, s₀), 0)) :=
      (Continuous.prodMk continuous_id continuous_const).tendsto _
    filter_upwards [hc.eventually ((moebiusChart t₀).open_target.mem_nhds hmem)] with q hq
    exact congrArg Prod.fst ((moebiusChart t₀).right_inv hq)

open QT.Witnesses.Topology.Knot.KnottedTrivalentGraph in
/-- The theta graph with its prism ribbon, in the 3-sphere: the two vertex discs are the squares
`[-1, 1]²` at the heights `0` and `4` of space, and the three bands run straight up along three
sides of the prism over the square. -/
noncomputable def prismTheta : Knot.KnottedTrivalentGraph :=
  ofAmbient thetaRibbon spaceToSphere continuous_spaceToSphere injective_spaceToSphere
    (isLocallyPlanar_thetaRibbon.image isOpenEmbedding_spaceToSphere) piecesImmersed_thetaRibbon

open QT.Witnesses.Topology.Knot.KnottedTrivalentGraph in
/-- The prism theta graph has a collar. -/
theorem hasCollar_prismTheta : prismTheta.HasCollar :=
  hasCollar_ofAmbient thetaRibbon _ _ _ _ _

/-- Every edge of the prism theta graph runs from the lower vertex to the upper vertex. -/
theorem prismTheta_ends (i : Fin prismTheta.nE) (b : Bool) :
    (prismTheta.ends (i, b) : ℕ) = if b then 1 else 0 := by
  cases b <;> rfl

open QT.Witnesses.Topology.Knot.KnottedTrivalentGraph in
/-- The disc of the vertex `v` of the prism theta graph is the square at the height `4 v`. -/
theorem prismTheta_disc (v : Fin prismTheta.nV) (p : closedBall (0 : ℝ × ℝ) 1) :
    prismTheta.disc v p = stereoInv !₂[(p : ℝ × ℝ).1, (p : ℝ × ℝ).2, 4 * ((v : ℕ) : ℝ)] := by
  have h : prismTheta.disc v p = spaceToSphere (thetaDisc v p) := rfl
  have h' : thetaDisc v p = ((p : ℝ × ℝ), 4 * ((v : ℕ) : ℝ)) := thetaDisc_apply v p
  rw [h, h']
  rfl

open QT.Witnesses.Topology.Knot.KnottedTrivalentGraph in
/-- The bands of the prism theta graph are vertical, over the boundary of the square: the point
`(t, s)` of a band lies at the height `4 t`. -/
theorem prismTheta_band (i : Fin prismTheta.nE) (q : unitInterval × Icc (-1 : ℝ) 1) :
    ∃ x y : ℝ, max |x| |y| = 1 ∧ prismTheta.band i q = stereoInv !₂[x, y, 4 * (q.1 : ℝ)] := by
  have hs : |(q.2 : ℝ) / 2| ≤ 1 / 2 := by
    rw [abs_le]
    constructor <;> linarith [q.2.2.1, q.2.2.2]
  have hmem := thetaSide_mem_sphere i hs
  rw [mem_sphere_zero_iff_norm, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hmem
  refine ⟨(thetaSide i ((q.2 : ℝ) / 2) 0).1, (thetaSide i ((q.2 : ℝ) / 2) 0).2, hmem, ?_⟩
  have h : prismTheta.band i q = spaceToSphere (thetaBand i ((q.1 : ℝ), (q.2 : ℝ))) := rfl
  have h' : thetaBand i ((q.1 : ℝ), (q.2 : ℝ)) =
      (thetaSide i ((q.2 : ℝ) / 2) 0, 4 * (q.1 : ℝ)) := thetaBand_apply i _
  rw [h, h']
  rfl

/-- The flat unknot in the 3-sphere: one closed band, an annulus on a great 2-sphere. -/
noncomputable def flatUnknot : Knot.KnottedTrivalentGraph :=
  ofAmbient KTGAmbientRThree.unknot spaceToSphere continuous_spaceToSphere
    injective_spaceToSphere (isLocallyPlanar_unknot.image isOpenEmbedding_spaceToSphere)
    piecesImmersed_unknot

/-- The flat unknot has a collar. -/
theorem hasCollar_flatUnknot : flatUnknot.HasCollar :=
  hasCollar_ofAmbient KTGAmbientRThree.unknot _ _ _ _ _

/-- The band of the flat unknot closes up without a half turn. -/
theorem flatUnknot_twist (j : Fin flatUnknot.nC) : flatUnknot.twist j = 1 :=
  rfl

/-- The band of the flat unknot lies on the great 2-sphere `x₂ = 0`. -/
theorem flatUnknot_ring_apply_two (j : Fin flatUnknot.nC) (q : ℝ × Icc (-1 : ℝ) 1) :
    (flatUnknot.ring j q : EuclideanSpace ℝ (Fin 4)) 2 = 0 :=
  spaceToSphere_apply_two rfl

/-- A Möbius band in the 3-sphere: a knotted trivalent graph with a collar, without vertices,
whose one closed band closes up with a half turn. -/
theorem exists_moebius :
    ∃ Γ : Knot.KnottedTrivalentGraph, Γ.HasCollar ∧ Γ.nV = 0 ∧ Γ.nE = 0 ∧ Γ.nC = 1 ∧
      ∀ j, Γ.twist j = -1 :=
  have h := isOpenEmbedding_spaceToSphere.comp isOpenEmbedding_complexToSpace
  ⟨ofAmbient moebiusGraph _ h.continuous h.injective (isLocallyPlanar_moebiusGraph.image h)
      piecesImmersed_moebiusGraph,
    hasCollar_ofAmbient _ _ _ _ _ _, rfl, rfl, rfl, fun _ => rfl⟩

end Knot.KTG
