/-
A finger in a stage.
-/
import Canon.Bridge.Proofs.Sutured.Nice.FingerMarks
import Canon.Bridge.Proofs.Sutured.Nice.LinePoke
import Canon.Bridge.Proofs.Sutured.Nice.ShrinkChart
import Canon.Bridge.Proofs.Sutured.Nice.StageSystem
import Canon.Bridge.Proofs.Sutured.Nice.Polygonal.Pushed
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.FingerChart
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.FingerFrame

/-!
# A finger in a stage

A finger of the map of a polygonal stage is made by an isotopy of the circles of one family: its
support is a compact set of the surface off the completed edges of that family.  If such
isotopies lead from stage to stage, the stage after it is polygonal and has the fingered map.

## Main results

* `Sutured.Nice.Stage.exists_finger`.
-/

noncomputable section

open Set Filter Topology Function Metric Canon.Floer.Heegaard Canon.Floer.Heegaard.Nice
open HeegaardFloer HeegaardFloer.CurveFamily
open Canon.Floer.Heegaard.CurveSystem.CurveFrame (tendsto_sgn_mul eventually_sgn_mul_pos)
open Canon.Floer.Heegaard.Examples (E2)
open Canon.Floer.Heegaard.CurveSystem (dartRegion)
open scoped Manifold ContDiff ComplexConjugate

namespace Sutured.Nice

/-- The unit disc in the complex numbers and in the plane. -/
theorem nonempty_ball_homeomorph_ball :
    Nonempty (ball (0 : ℂ) 1 ≃ₜ ball (0 : E2) 1) :=
  ⟨(Complex.orthonormalBasisOneI.repr.toHomeomorph.image _).trans (Homeomorph.setCongr (by
    simp [LinearIsometryEquiv.image_ball]))⟩

namespace Stage

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {F : Frame M} {Q : DecomposingSurface γ → Prop} (s : Stage F Q)

/-- A circle of the diagram is in the surface. -/
theorem range_castAdd_subset (c : Bool) (i : Fin s.diagram.size) :
    range (s.fine.curve c (Fin.castAdd F.num i)) ⊆ F.surface := by
  rintro _ ⟨t, rfl⟩
  rw [← s.range_inclusion]
  cases c
  exacts [⟨_, (s.fine_lower i t).symm⟩, ⟨_, (s.fine_upper i t).symm⟩]

/-- A point of a fine curve is on no other curve of its family. -/
theorem eq_of_mem_range {c : Bool} {i j : Fin (s.diagram.size + F.num)} {q : F.Closed}
    (hi : q ∈ range (s.fine.curve c i)) (hj : q ∈ range (s.fine.curve c j)) : i = j :=
  by_contra fun hne => Set.disjoint_left.1 ((s.fine.isCurveFamily c).disjoint hne) hi hj

/-- Membership in a completed edge is constant along a fine curve. -/
theorem mem_addedUnion_iff {c : Bool} {i : Fin (s.diagram.size + F.num)} {p q : F.Closed}
    (hp : p ∈ range (s.fine.curve c i)) (hq : q ∈ range (s.fine.curve c i)) :
    p ∈ s.addedUnion c ↔ q ∈ s.addedUnion c := by
  suffices key : ∀ p q : F.Closed, p ∈ range (s.fine.curve c i) → q ∈ range (s.fine.curve c i) →
      p ∈ s.addedUnion c → q ∈ s.addedUnion c from ⟨key p q hp hq, key q p hq hp⟩
  intro p q hp hq h
  obtain ⟨l, hl⟩ := mem_iUnion.1 h
  rw [← s.range_natAdd c l] at hl
  obtain rfl := s.eq_of_mem_range hp hl
  exact mem_iUnion.2 ⟨l, s.range_natAdd c l ▸ hq⟩

/-- A fine curve with a point off the completed edges of its family is a circle of the diagram. -/
theorem exists_eq_castAdd {c : Bool} {i : Fin (s.diagram.size + F.num)} {p : F.Closed}
    (hp : p ∈ range (s.fine.curve c i)) (h : p ∉ s.addedUnion c) :
    ∃ i₀, i = Fin.castAdd F.num i₀ := by
  induction i using Fin.addCases with
  | left i => exact ⟨i, rfl⟩
  | right l => exact absurd (mem_iUnion.2 ⟨l, s.range_natAdd c l ▸ hp⟩) h

variable {s}

/-- A finger of the map of a polygonal stage leads to a polygonal stage with the fingered map,
if isotopies off the completed edges of a family lead from stage to stage. -/
theorem exists_finger
    (move : HasIsotopies F Q)
    (c : Bool) {L L' : LineMap} (hs : s.IsPolygonal) (hiso : Nonempty ((s.lineMapOf c).Iso L))
    (hb : BetaFinger L L') :
    ∃ s' : Stage F Q, s'.IsPolygonal ∧ Nonempty ((s'.lineMapOf c).Iso L') := by
  obtain ⟨k, H, G, hcirc, hw0, hoff, hmk⟩ := s.exists_system c
  obtain ⟨g0⟩ := s.nonempty_systemIso c G rfl (fun a i => hcirc a i) hmk
  obtain ⟨g⟩ := hiso
  obtain ⟨L1, hb1, ⟨g1⟩⟩ := (g0.symm.trans g).exists_betaFinger hb
  rcases hb1 with ⟨h, hsf, free, -⟩
  rename_i t a
  -- the edges of the finger and the chart
  have key : ∀ b d, ∃ i u v, G.OnEdge b i u v d := fun b d => by
    obtain ⟨i, t₀, σ, v, hd⟩ := G.exists_dartAt b d
    obtain ⟨w, hw', hpos⟩ :=
      (((tendsto_sgn_mul σ).eventually hd.eventually_onEdge).and
        (eventually_sgn_mul_pos σ)).exists
    exact ⟨i, _, v, hw' hpos⟩
  obtain ⟨i, u, v, ht⟩ := key false t
  obtain ⟨j, u', v', ha⟩ := key true a
  have hreg : dartRegion G.isTransverse a = dartRegion G.isTransverse t :=
    dartRegion_eq_of_sameFace G hsf
  obtain ⟨c₀, u₁, u₂, hstrip₀, hu₁, hu₂, h0, h1, hv, hv'⟩ :=
    G.exists_fingerChart ht.1 ha.1 ht.dartRegion (hreg ▸ ha.dartRegion) hw0
  have hbase : ∀ l, H.base l ∉ H.regionSet c₀.stripRegion := fun l hl =>
    h.not_marked ⟨l, hstrip₀ ▸ hl⟩
  have hclos : closure (H.regionSet c₀.stripRegion) ⊆ F.surface := by
    by_contra hn
    obtain ⟨l, hl⟩ := (hmk t).2 (hstrip₀ ▸ hn)
    exact hbase l (hstrip₀ ▸ hl)
  have hit : (t.1 : F.Closed) ∈ range (s.fine.curve c i) := by
    obtain ⟨-, x, σ, -, -, hd⟩ := ht
    rw [hd.1]
    simpa [hcirc] using G.core_mem_circle false i x
  obtain ⟨i₀, rfl⟩ := s.exists_eq_castAdd hit free
  have hiu : G.core false (Fin.castAdd F.num i₀) u₁ ∈
      range (s.fine.curve c (Fin.castAdd F.num i₀)) := by
    simpa [hcirc] using G.core_mem_circle false (Fin.castAdd F.num i₀) u₁
  set U := F.surface \ s.addedUnion c
  have hseg : ∀ y ∈ Icc (0 : ℝ) 1, c₀.chart.symm !₂[0, y] ∈ U := by
    intro y hy
    rcases eq_or_lt_of_le hy.1 with rfl | hy0
    · rw [h0]
      exact ⟨s.range_castAdd_subset c i₀ hiu, fun hmem =>
        free ((s.mem_addedUnion_iff hit hiu).2 hmem)⟩
    refine ⟨hclos ?_, fun hmem => ?_⟩
    · rcases eq_or_lt_of_le hy.2 with rfl | hy1
      · have hcont : Continuous fun z : ℝ => c₀.chart.symm !₂[0, z] :=
          c₀.continuous_symm.comp (by fun_prop)
        refine map_mem_closure (f := fun z : ℝ => c₀.chart.symm !₂[0, z]) (s := Ioo (0 : ℝ) 1)
          hcont ?_ fun z hz => c₀.symm_mem_stripRegion (by simpa using hz)
        rw [closure_Ioo zero_ne_one]
        exact ⟨zero_le_one, le_rfl⟩
      · exact subset_closure (c₀.symm_mem_stripRegion (by simpa using ⟨hy0, hy1⟩))
    · obtain ⟨l, hl⟩ := mem_iUnion.1 hmem
      have hbu : c₀.chart.symm !₂[0, y] ∈ H.betaUnion := mem_iUnion.2 ⟨Fin.natAdd _ l, by
        show _ ∈ H.circle false _
        rw [hcirc, Bool.false_xor, s.range_natAdd c l]
        exact hl⟩
      rw [c₀.beta_iff _ (c₀.symm_mem_source _), c₀.apply_symm] at hbu
      exact hy0.ne' (by simpa using hbu)
  obtain ⟨ch, hchU, hends, hstrip, hP0, hP1⟩ :=
    exists_shrink c₀ (F.isOpen_surface.sdiff (s.isClosed_addedUnion c)) hseg
  have htend : ∀ (b : Bool) (l : Fin (s.diagram.size + F.num)) (x : ℝ) (w : Bool),
      Tendsto (fun z : ℝ => G.band b l (x, sgn w * z)) (𝓝[>] 0) (𝓝 (G.core b l x)) :=
    fun b l x w => tendsto_nhdsWithin_of_tendsto_nhds (((G.continuous_band b l).comp
      (continuous_const.prodMk (continuous_const.mul continuous_id))).tendsto' 0 _ (by simp))
  have hv₁ := hP0 _ _ (h0 ▸ htend false _ u₁ v) hv
  have hv₂ := hP1 _ _ (h1 ▸ htend true j u₂ v') hv'
  have hchS : ch.chart.source ⊆ F.surface := hchU.trans sdiff_subset
  -- the push
  obtain ⟨Φ, K, hK, hKc, hΦ, hΦ0, hout, himg⟩ := ch.exists_push
  set φ := Φ 1
  let H' : CurveSystem F.Closed (s.diagram.size + F.num) k :=
    ⟨H.alpha, fun l => φ '' H.beta l, H.base⟩
  have hbu : H'.betaUnion = φ '' H.betaUnion := by
    simp [H', CurveSystem.betaUnion, CurveSystem.beta, image_iUnion]
  have hf : ch.IsFingered H' :=
    { alpha_eq := rfl
      base_eq := rfl
      beta_iff := fun z hz => hbu ▸ himg z hz
      eventually_beta_iff := fun z hz => by
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun h => hz (hKc h)] with y hy l
        show y ∈ φ '' H.beta l ↔ _
        conv_lhs => rw [← hout 1 y hy]
        exact φ.injective.mem_set_image }
  have hT := hf.isTransverse G.isTransverse
  let Ψ : FloerAnalysis.Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) Kᶜ :=
    { map := fun x => F.toComplexDiffeomorph (Φ x)
      contMDiff_map := F.contMDiff_dom_complex hΦ
      contMDiff_symm := F.contMDiff_dom_complex (Canon.contMDiff_symm_family Φ hΦ)
      map_zero := hΦ0
      map_eq_self := fun x z hz => hout x z hz }
  have hKA : ∀ l, Disjoint K (range (F.added c l)) := fun l =>
    Set.disjoint_left.2 fun z hz hl => (hchU (hKc hz)).2 (mem_iUnion.2 ⟨l, hl⟩)
  have hα : ∀ l, H'.circle true l = range (s.fine.curve (!c) l) := fun l => by
    show H.circle true l = _
    rw [hcirc, Bool.true_xor]
  have hβ : ∀ l, H'.circle false l = φ '' range (s.fine.curve c l) := fun l => by
    show φ '' H.circle false l = _
    rw [hcirc, Bool.false_xor]
  have hcr : Crosses (fun l => Ψ.map 1 ∘ s.fine.curve c l) (s.fine.curve (!c)) := by
    intro l l' x y hxy
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective x
    obtain ⟨η, rfl⟩ := Circle.exp_surjective y
    have hA : ∀ u : ℝ, s.fine.curve (!c) l' (Circle.exp u) ∈ H'.alphaUnion := fun u =>
      mem_iUnion.2 ⟨l', ((hα l').symm.subset (mem_range_self _) :)⟩
    have hB : ∀ u : ℝ, φ (s.fine.curve c l (Circle.exp u)) ∈ H'.betaUnion := fun u =>
      mem_iUnion.2 ⟨l, ((hβ l).symm.subset ⟨_, mem_range_self _, rfl⟩ :)⟩
    have hp : φ (s.fine.curve c l (Circle.exp θ)) ∈ H'.crossings :=
      ⟨(show φ (s.fine.curve c l (Circle.exp θ)) = _ from hxy) ▸ hA η, hB θ⟩
    obtain ⟨⟨cc, hpos, hsrc, -, -, hax, hbx⟩⟩ := hT _ hp
    have hca := (s.fine.isCurveFamily c).contMDiff l
    have hcb := (s.fine.isCurveFamily (!c)).contMDiff l'
    have hca' : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1
        fun u : ℝ => (Ψ.map 1 ∘ s.fine.curve c l) (Circle.exp u) :=
      ((Ψ.map 1).contMDiff.of_le (by simp)).comp hca
    have hsrc' : s.fine.curve (!c) l' (Circle.exp η) ∈ cc.source :=
      (show φ (s.fine.curve c l (Circle.exp θ)) = _ from hxy) ▸ hsrc
    have hne := velocity_independent_of_axes hcb hca' hxy.symm
      ((s.fine.isCurveFamily (!c)).velocity_ne_zero l' _)
      (velocity_comp_ne_zero hca ((s.fine.isCurveFamily c).velocity_ne_zero l _) (Ψ.map 1))
      hpos.1 hsrc'
      ((hcb.continuous.continuousAt.eventually_mem (cc.open_source.mem_nhds hsrc')).mono
        fun u hu => (hax _ hu).1 (hA u))
      ((hca'.continuous.continuousAt.eventually_mem (cc.open_source.mem_nhds hsrc)).mono
        fun u hu => (hbx _ hu).1 (hB u))
    intro him
    refine hne ?_
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at him ⊢
    linarith
  obtain ⟨s', hsize, hother, hmoved⟩ :=
    move s c K hK (hKc.trans hchS) hKA Ψ hcr
  -- the new stage has the circles of the pushed system
  have hn : s.diagram.size + F.num = s'.diagram.size + F.num := by omega
  have hcast : ∀ l, Fin.cast hn (Fin.castAdd F.num l) =
      Fin.castAdd F.num (Fin.cast hsize.symm l) := fun l => Fin.ext rfl
  have hcastn : ∀ l, Fin.cast hn (Fin.natAdd s.diagram.size l) =
      Fin.natAdd s'.diagram.size l := fun l => Fin.ext (by simp [hsize])
  have hfix : ∀ l, φ '' range (F.added c l) = range (F.added c l) := fun l =>
    (Set.image_congr fun z hz => hout 1 z (Set.disjoint_right.1 (hKA l) hz)).trans (image_id _)
  have hcirc' : ∀ b l, H'.circle b l =
      range (s'.fine.curve (Bool.xor b c) (Fin.cast hn l)) := by
    intro b l
    induction l using Fin.addCases with
    | left l =>
      rw [hcast]
      cases b
      · rw [Bool.false_xor, hmoved, hβ]
        rfl
      · rw [Bool.true_xor, hother, hα]
        rfl
    | right l =>
      rw [hcastn, s'.range_natAdd]
      cases b
      · rw [Bool.false_xor, hβ, s.range_natAdd, hfix]
      · rw [Bool.true_xor, hα, s.range_natAdd]
  obtain ⟨k', H₁, G₁, hcirc₁, -⟩ := s'.exists_system c
  obtain ⟨F₀⟩ := nonempty_curveFrame_of_circles G₁ hn
    (fun b l => (hcirc' b l).trans (hcirc₁ b _).symm) hT
  obtain ⟨FF⟩ := hf.nonempty_fingerFrame G F₀ ((hends 0 (Or.inl rfl)).trans h0)
    ((hends 1 (Or.inr rfl)).trans h1) hv₁ hv₂
  have ht' := ht.congr hu₁
  have ha' := ha.congr hu₂
  have hbase' : ∀ l, H.base l ∉ H.regionSet ch.stripRegion := hstrip.symm ▸ hbase
  have hclos' : closure (H.regionSet ch.stripRegion) ⊆ F.surface := hstrip.symm ▸ hclos
  obtain ⟨P⟩ := nonempty_pokeIso FF h hf hw0 hbase' ht' ha' (· ∈ s.addedUnion (!c))
    (· ∈ s.addedUnion c)
    (fun z hz z' hz' => by
      rw [hcirc, Bool.true_xor] at hz hz'
      exact s.mem_addedUnion_iff hz hz')
    (fun z hz hmem => by
      rw [hβ] at hz
      obtain ⟨x, hx, rfl⟩ := hz
      obtain ⟨l, hl⟩ := mem_iUnion.1 hmem
      rw [← hfix l] at hl
      exact free ((s.mem_addedUnion_iff hit hx).2
        (mem_iUnion.2 ⟨l, φ.injective.mem_set_image.1 hl⟩)))
  obtain ⟨g'⟩ := s'.nonempty_systemIso c FF.frame hn hcirc'
    (base_iff_not_subset_of_fingered FF hchS hclos' hf hw0 hbase' h ht' ha' hmk)
  refine ⟨s', ⟨?_, ?_⟩, ⟨(g'.trans P.symm).trans g1⟩⟩
  -- every circle is crossed
  · have hcross : ∀ b l, ∃ p ∈ H'.crossings, p ∈ H'.circle b l := by
      intro b l
      obtain ⟨θ, hθ⟩ := hs.exists_crossing (Bool.xor b c) l
      set p := s.fine.path (Bool.xor b c) l θ
      have hp : p ∈ H.circle b l := by
        rw [hcirc]
        exact ⟨_, rfl⟩
      have hpoff : p ∈ H.crossings := by
        have hin : ∀ d, p ∈ H.circleUnion d := fun d => by
          have hu : p ∈ s.fine.union (Bool.xor d c) := by
            cases Bool.xor d c
            exacts [hθ.1, hθ.2]
          obtain ⟨l', hl'⟩ := mem_iUnion.1 hu
          exact mem_iUnion.2 ⟨l', by rw [hcirc]; exact hl'⟩
        exact ⟨hin true, hin false⟩
      have hnc : p ∉ ch.chart.source := fun hin => by
        linarith [(ch.alpha_iff p hin).1 hpoff.1, (ch.beta_iff p hin).1 hpoff.2]
      refine ⟨p, hf.crossings_eq ▸ Or.inl hpoff, ?_⟩
      cases b
      · exact ((hf.eventually_beta_iff p hnc).self_of_nhds l).2 hp
      · exact hp
    intro b l
    obtain ⟨l₀, rfl⟩ : ∃ l₀, Fin.cast hn l₀ = l := ⟨Fin.cast hn.symm l, Fin.ext rfl⟩
    obtain ⟨p, hp, hpl⟩ := hcross (Bool.xor b c) l₀
    have hin : ∀ d, p ∈ s'.fine.union (Bool.xor d c) := fun d => by
      have hu : p ∈ H'.circleUnion d := by
        cases d
        exacts [hp.2, hp.1]
      obtain ⟨l', hl'⟩ := mem_iUnion.1 hu
      exact mem_iUnion.2 ⟨_, hcirc' d l' ▸ hl'⟩
    rw [hcirc', Bool.xor_assoc, Bool.xor_self, Bool.xor_false] at hpl
    obtain ⟨z, rfl⟩ := hpl
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    exact ⟨θ, by simpa [FloerAnalysis.Cells.CurvePair.path] using hin c,
      by simpa [FloerAnalysis.Cells.CurvePair.path] using hin (!c)⟩
  -- the regions in the surface are discs
  · have hoff' : s'.fine.off = H'.complement := by
      ext q
      rw [s'.fine.mem_off_iff]
      have hu : ∀ d, H'.circleUnion d = s'.fine.union (Bool.xor d c) := fun d => by
        ext z
        refine ⟨fun hz => ?_, fun hz => ?_⟩
        · obtain ⟨l, hl⟩ := mem_iUnion.1 hz
          exact mem_iUnion.2 ⟨_, hcirc' d l ▸ hl⟩
        · obtain ⟨l, hl⟩ := mem_iUnion.1 hz
          refine mem_iUnion.2 ⟨Fin.cast hn.symm l, ?_⟩
          rw [hcirc']
          exact hl
      show _ ↔ q ∉ H'.circleUnion true ∪ H'.circleUnion false
      rw [hu, hu, Bool.forall_bool]
      cases c <;> simp [and_comm]
    intro q hq hcl
    obtain ⟨e⟩ := nonempty_ball_homeomorph_ball
    have hdisc : ∀ R : H.Region, closure (H.regionSet R) ⊆ F.surface →
        Nonempty (H.regionSet R ≃ₜ ball (0 : E2) 1) := by
      intro R hR
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe R
      have hmem : (x : F.Closed) ∈ H.regionSet (ConnectedComponents.mk x) :=
        CurveSystem.mem_regionSet.2 ⟨x.2, rfl⟩
      have hreg : H.regionSet (ConnectedComponents.mk x) = s.fine.regionOf x :=
        (CurveSystem.regionSet_eq_connectedComponentIn hmem).trans
          (congrArg (connectedComponentIn · (x : F.Closed)) hoff)
      obtain ⟨d⟩ := hs.disc x (hoff.subset x.2) (hreg ▸ hR)
      exact ⟨(Homeomorph.setCongr hreg).trans (d.trans e)⟩
    rw [hoff'] at hq
    have hmem : q ∈ H'.regionSet (ConnectedComponents.mk ⟨q, hq⟩) :=
      CurveSystem.mem_regionSet.2 ⟨hq, rfl⟩
    have heq : H'.regionSet (ConnectedComponents.mk ⟨q, hq⟩) = s'.fine.regionOf q := by
      rw [CurveSystem.regionSet_eq_connectedComponentIn hmem, ← hoff']
      rfl
    obtain ⟨d⟩ := nonempty_homeomorph_ball_of_fingered hchS hclos' hf G FF.frame hdisc
      (R' := ConnectedComponents.mk ⟨q, hq⟩) (heq ▸ hcl)
    exact ⟨((Homeomorph.setCongr heq).symm.trans d).trans e.symm⟩

end Stage

end Sutured.Nice
