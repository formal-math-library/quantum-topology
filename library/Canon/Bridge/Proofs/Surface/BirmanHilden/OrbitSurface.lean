/-
The orbit space of an involution of an orientable surface with isolated fixed points.
-/
import Canon.Bridge.Proofs.Surface.BirmanHilden.HalfTurnChart
import Canon.Lemmas.BranchedCover.Models
import Canon.Other.Proofs.Lemmas.Manifold.Surface.OrientationChart
import Canon.Other.Proofs.Lemmas.Manifold.Surface.OrientationConj
import Canon.Other.Proofs.Lemmas.Manifold.Surface.OrientationDichotomy
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.StateMapInverse.PositiveConnected

/-!
# The orbit surface of an involution

An involution of a closed orientable surface with finitely many fixed points, and at least one,
preserves orientation, as it is a half turn round a fixed point.  So the surface of its orbits is
orientable: off the fixed points its charts are those of the surface, and round the image of a
fixed point the square of a positive half-turn chart is one.

## Main result

* `Canon.PlaneInvolution.exists_orbit_surface`: the orbit surface with its charts.
-/

noncomputable section

open Set Filter Function Topology Metric
open scoped ComplexConjugate

namespace Canon

/-- A surface with an orientation by complex charts is orientable. -/
theorem SurfaceOrientation.isOrientableManifold {S : Type*} [TopologicalSpace S] [T2Space S]
    [SecondCountableTopology S] (o : SurfaceOrientation S) (h : manifoldInterior 2 S = univ) :
    IsOrientableManifold 2 S := by
  set r := Complex.orthonormalBasisOneI.repr.toHomeomorph
  refine ⟨isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ h,
    (·.trans r.toOpenPartialHomeomorph) '' o.charts, fun x hx => ?_, ?_⟩
  · obtain ⟨e, he, hxe⟩ := o.exists_chart x hx
    exact ⟨_, mem_image_of_mem _ he, hxe, mem_univ _⟩
  rintro _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩ x hx
  exact o.compatible e he e' he' x ⟨hx.1.1, hx.2.1⟩

/-- A space with plane charts has no boundary. -/
theorem HasPlaneCharts.manifoldInterior_eq_univ {S : Type*} [TopologicalSpace S]
    (hS : HasPlaneCharts S) : manifoldInterior 2 S = univ :=
  eq_univ_of_forall fun x => by
    obtain ⟨e, he⟩ := hS x
    exact ⟨e.trans Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph,
      he, mem_univ _⟩

namespace PlaneInvolution

variable {S : Type*} [TopologicalSpace S] {o : SurfaceOrientation S}

/-- Composites of partial homeomorphisms of the plane that preserve orientation do so. -/
private theorem preserves_comp {F : OpenPartialHomeomorph ℂ ℂ} {f : ℂ → ℂ} {p : ℂ}
    (hF : IsPlaneOrientationPreservingAt F (f p)) (hf : IsPlaneOrientationPreservingAt f p)
    (hfc : ContinuousAt f p) (hp : f p ∈ F.source) :
    IsPlaneOrientationPreservingAt (F ∘ f) p :=
  ((SurfaceOrientation.isPositiveAt_plane (F.continuousAt hp) hF).comp hf hfc
    (F.open_source.mem_nhds hp) F.continuousOn F.injOn).preserves

/-- An embedded plane odd for the involution, round a fixed point. -/
private theorem exists_odd_plane {σ : S → S} {c : OpenPartialHomeomorph S ℂ} {x : S}
    (hx : x ∈ c.source) (hc0 : c x = 0) (hct : c.target = ball 0 1)
    (hcσ : ∀ y ∈ c.source, σ y ∈ c.source ∧ c (σ y) = -c y) :
    ∃ f : ℂ → S, IsOpenEmbedding f ∧ f 0 = x ∧ ∀ z, σ (f z) = f (-z) := by
  set F := (OpenPartialHomeomorph.univUnitBall : OpenPartialHomeomorph ℂ ℂ).trans c.symm
  have hsrc : F.source = univ := eq_univ_of_forall fun z => ⟨mem_univ z, by
    rw [mem_preimage, c.symm_source, hct]
    exact OpenPartialHomeomorph.univUnitBall.map_source (mem_univ z)⟩
  refine ⟨F, F.isOpenEmbedding hsrc, ?_, fun z => ?_⟩
  · have h0 : c.symm 0 = x := by rw [← hc0, c.left_inv hx]
    simp [F, h0]
  set w := OpenPartialHomeomorph.univUnitBall z with hw
  have hwt : w ∈ c.target := by
    rw [hct]
    exact OpenPartialHomeomorph.univUnitBall.map_source (mem_univ z)
  obtain ⟨h1, h2⟩ := hcσ _ (c.map_target hwt)
  rw [c.right_inv hwt] at h2
  show σ (c.symm w) = c.symm (OpenPartialHomeomorph.univUnitBall (-z))
  rw [show OpenPartialHomeomorph.univUnitBall (-z) = -w by
    simp [hw, OpenPartialHomeomorph.univUnitBall_apply], ← h2, c.left_inv h1]

/-- **An involution with an isolated fixed point preserves orientation**: it carries positive maps
to positive maps. -/
theorem isPositiveAt_comp_involution [ConnectedSpace S] (hS : HasPlaneCharts S)
    (o : SurfaceOrientation S) (σ : S ≃ₜ S) {x : S} {c : OpenPartialHomeomorph S ℂ}
    (hx : x ∈ c.source) (hc0 : c x = 0) (hct : c.target = ball 0 1)
    (hcσ : ∀ y ∈ c.source, σ y ∈ c.source ∧ c (σ y) = -c y) {h : ℂ → S} {p : ℂ}
    (hh : o.IsPositiveAt h p) : o.IsPositiveAt (σ ∘ h) p := by
  have hpos : ∀ f : ℂ → S, IsOpenEmbedding f →
      ∃ g : ℂ → S, IsOpenEmbedding g ∧ range g = range f ∧ ∀ z, o.IsPositiveAt g z := fun f hf => by
    rcases o.isPositiveAt_or_conj hf with h | h
    · exact ⟨f, hf, rfl, h⟩
    · refine ⟨f ∘ conj, hf.comp Complex.conjLIE.toHomeomorph.isOpenEmbedding, ?_, h⟩
      exact Complex.conjLIE.toHomeomorph.surjective.range_comp f
  -- the points near which the involution preserves, and those near which it reverses, orientation
  set T : Bool → Set S := fun b => {y | ∃ f : ℂ → S, IsOpenEmbedding f ∧ y ∈ range f ∧
    (∀ z, o.IsPositiveAt f z) ∧ ∀ z, o.IsPositiveAt (σ ∘ f ∘ cond b id conj) z}
  have hTo : ∀ b, IsOpen (T b) := fun b => isOpen_iff_mem_nhds.2 fun y ⟨f, hf, hy, h1, h2⟩ =>
    mem_of_superset (hf.isOpen_range.mem_nhds hy) fun y' hy' => ⟨f, hf, hy', h1, h2⟩
  have hcover : ∀ y, y ∈ T true ∪ T false := fun y => by
    obtain ⟨e, he⟩ := hS y
    obtain ⟨r, hr, hrt⟩ := Metric.mem_nhds_iff.1 (e.open_target.mem_nhds (e.map_source he))
    set F := (OpenPartialHomeomorph.univBall (e y) r).trans e.symm
    have hsrc : F.source = univ := eq_univ_of_forall fun v => ⟨by simp, hrt (by
      rw [← OpenPartialHomeomorph.univBall_target _ hr]
      exact (OpenPartialHomeomorph.univBall (e y) r).map_source (by simp))⟩
    obtain ⟨g, hg, hgr, hgp⟩ := hpos F (F.isOpenEmbedding hsrc)
    have hy : y ∈ range g := by
      rw [hgr]
      exact ⟨0, by simp [F, e.left_inv he]⟩
    rcases o.isPositiveAt_or_conj (σ.isOpenEmbedding.comp hg) with h | h
    · exact .inl ⟨g, hg, hy, hgp, h⟩
    · exact .inr ⟨g, hg, hy, hgp, h⟩
  have hdis : ∀ y, y ∈ T true → y ∉ T false := by
    rintro _ ⟨f, hf, ⟨a, rfl⟩, hfp, hfσ⟩ ⟨k, hk, ⟨b, hb⟩, hkp, hkσ⟩
    set e := (hf.toOpenPartialHomeomorph f).symm
    have hfe : ∀ z, z ∈ range f → f (e z) = z := fun z hz =>
      (hf.toOpenPartialHomeomorph f).right_inv (by simpa using hz)
    have hef : ∀ z, e (f z) = z := fun z =>
      (hf.toOpenPartialHomeomorph f).left_inv (by simp)
    have hu : IsPlaneOrientationPreservingAt (e ∘ k) b :=
      SurfaceOrientation.isPlaneOrientationPreservingAt_chart_comp
        (by simpa [e] using hfp (e (k b))) (hkp b) (by simp [e, hb])
    have hσf := (show o.IsPositiveAt (σ ∘ f) ((e ∘ k) b) from hfσ _).comp hu
      ((e.continuousAt (by simp [e, hb])).comp hk.continuous.continuousAt) univ_mem
      (σ.continuous.comp hf.continuous).continuousOn (σ.injective.comp hf.injective).injOn
    have hev : ∀ᶠ z in 𝓝 b, (σ ∘ f) ((e ∘ k) z) = σ (k z) := by
      filter_upwards [hk.continuous.continuousAt.preimage_mem_nhds
        (hf.isOpen_range.mem_nhds ⟨a, hb.symm⟩)] with z hz
      exact congrArg σ (hfe _ hz)
    have hpos' : o.IsPositiveAt (σ ∘ k) b := hσf.congr hev
    have hneg : o.IsPositiveAt (σ ∘ k ∘ conj) (conj b) := hkσ _
    -- so conjugation would preserve the orientation of the plane
    have hK := σ.isOpenEmbedding.comp hk
    set e' := (hK.toOpenPartialHomeomorph (σ ∘ k)).symm
    have hK' : ∀ z, e' (σ (k z)) = z := fun z =>
      (hK.toOpenPartialHomeomorph (σ ∘ k)).left_inv (by simp)
    refine not_isPlaneOrientationPreservingAt_conj (conj b) ?_
    refine (SurfaceOrientation.isPlaneOrientationPreservingAt_chart_comp (e := e') ?_ hneg
      (by simp [e'])).congr (Eventually.of_forall fun z => ?_)
    · simpa [e', hK'] using hpos'
    · exact hK' (conj z)
  obtain ⟨f, hf, hf0, hfodd⟩ := exists_odd_plane hx hc0 hct hcσ
  have hodd : ∃ g : ℂ → S, IsOpenEmbedding g ∧ g 0 = x ∧ (∀ z, σ (g z) = g (-z)) ∧
      ∀ z, o.IsPositiveAt g z := by
    rcases o.isPositiveAt_or_conj hf with h | h
    · exact ⟨f, hf, hf0, hfodd, h⟩
    · exact ⟨f ∘ conj, hf.comp Complex.conjLIE.toHomeomorph.isOpenEmbedding, by simp [hf0],
        fun z => by simp [hfodd], h⟩
  obtain ⟨g, hg, hg0, hgodd, hgp⟩ := hodd
  have hxT : x ∈ T true := ⟨g, hg, ⟨0, hg0⟩, hgp, fun z =>
    (((hgp (-z)).comp (f := fun z => -z)
      ((isPlaneOrientationPreservingAt_affine (neg_ne_zero.2 one_ne_zero) 0 z).congr
        (Eventually.of_forall fun w => by simp))
      continuous_neg.continuousAt univ_mem hg.continuous.continuousOn hg.injective.injOn).congr
      (Eventually.of_forall fun w => (hgodd w).symm) : o.IsPositiveAt (σ ∘ g) z)⟩
  have hall : ∀ y, y ∈ T true := fun y => by
    have hc : T true = univ := IsClopen.eq_univ ⟨by
      rw [show T true = (T false)ᶜ from ext fun z =>
        ⟨hdis z, fun hz => (hcover z).resolve_right hz⟩]
      exact (hTo false).isClosed_compl, hTo true⟩ ⟨x, hxT⟩
    exact hc ▸ mem_univ y
  obtain ⟨k, hk, ⟨a, ha⟩, hkp, hkσ⟩ := hall (h p)
  set e := (hk.toOpenPartialHomeomorph k).symm
  have hmem : h p ∈ e.source := by simp [e, ← ha]
  have hu : IsPlaneOrientationPreservingAt (e ∘ h) p :=
    SurfaceOrientation.isPlaneOrientationPreservingAt_chart_comp
      (by simpa [e] using hkp (e (h p))) hh hmem
  refine ((show o.IsPositiveAt (σ ∘ k) ((e ∘ h) p) from hkσ _).comp hu
    ((e.continuousAt hmem).comp hh.2.1) univ_mem (σ.continuous.comp hk.continuous).continuousOn
    (σ.injective.comp hk.injective).injOn).congr ?_
  filter_upwards [hh.2.1.preimage_mem_nhds (e.open_source.mem_nhds hmem)] with z hz
  exact congrArg σ ((hk.toOpenPartialHomeomorph k).right_inv hz)

/-- **The orbit surface** of an involution of a closed connected orientable surface with finitely
many fixed points, and at least one: off their images the orbit map is a covering, and round each
of them it is the squaring of the unit disc. -/
theorem exists_orbit_surface.{u} {S : Type u} [TopologicalSpace S] [CompactSpace S]
    [ConnectedSpace S] (hS : IsOrientableManifold 2 S) (hint : manifoldInterior 2 S = univ)
    (σ : S ≃ₜ S) (hinv : Involutive σ) (hfin : (fixedPoints σ).Finite)
    (hne : (fixedPoints σ).Nonempty) :
    ∃ (Q : Type u) (_ : TopologicalSpace Q) (π : S → Q), IsOrientableManifold 2 Q ∧
      manifoldInterior 2 Q = univ ∧ IsOpenQuotientMap π ∧
      (∀ a b, π a = π b ↔ b = a ∨ b = σ a) ∧ IsCoveringMapOn π (π '' fixedPoints σ)ᶜ ∧
      ∀ x ∈ fixedPoints σ, ∃ (c : OpenPartialHomeomorph S ℂ) (e : OpenPartialHomeomorph Q ℂ),
        π x ∈ e.source ∧ c.source = π ⁻¹' e.source ∧ c.target = ball 0 1 ∧ e.target = ball 0 1 ∧
        (∀ y ∈ c.source, e (π y) = c y ^ 2) ∧ ∀ y ∈ c.source, σ y = y ↔ c y = 0 := by
  classical
  have := hS.1.t2Space
  have := hS.1.secondCountable
  have hSc : HasPlaneCharts S := hasPlaneCharts_of_manifoldInterior_eq_univ hint
  obtain ⟨o⟩ := SurfaceOrientation.nonempty_of_orientable hS
  let R : Setoid S := ⟨fun a b => b = a ∨ b = σ a, ⟨fun _ => .inl rfl,
    fun {a b} h => by rcases h with rfl | rfl; exacts [.inl rfl, .inr (hinv a).symm],
    fun {a b c} h h' => by
      rcases h with rfl | rfl
      · exact h'
      · rcases h' with rfl | rfl; exacts [.inr rfl, .inl (hinv a)]⟩⟩
  set π : S → Quotient R := Quotient.mk R with hπ
  have hπc : Continuous π := continuous_quotient_mk'
  have hπs : Surjective π := Quotient.mk_surjective
  have hπeq : ∀ a b, π a = π b ↔ b = a ∨ b = σ a := fun a b => Quotient.eq
  have hπσ : ∀ a, π (σ a) = π a := fun a => ((hπeq a _).2 (.inr rfl)).symm
  have hpre : ∀ A : Set S, π ⁻¹' (π '' A) = A ∪ σ ⁻¹' A := fun A => by
    ext z
    simp only [mem_preimage, mem_image, mem_union]
    constructor
    · rintro ⟨a, ha, h⟩
      rcases (hπeq a z).1 h with rfl | rfl
      · exact .inl ha
      · exact .inr (show σ (σ a) ∈ A by rwa [hinv a])
    · rintro (h | h)
      · exact ⟨z, h, rfl⟩
      · exact ⟨σ z, h, hπσ z⟩
  have hπo : IsOpenMap π := fun U hU => by
    show IsOpen (π ⁻¹' (π '' U))
    rw [hpre]
    exact hU.union (hU.preimage σ.continuous)
  have hπcl : IsClosedMap π := fun U hU => by
    refine isOpen_compl_iff.1 ?_
    show IsOpen (π ⁻¹' (π '' U)ᶜ)
    rw [preimage_compl, hpre]
    exact (hU.union (hU.preimage σ.continuous)).isOpen_compl
  have hπq : IsOpenQuotientMap π := ⟨hπs, hπc, hπo⟩
  have : T2Space (Quotient R) := by
    refine ⟨fun y y' hne => ?_⟩
    obtain ⟨a, rfl⟩ := hπs y
    obtain ⟨b, rfl⟩ := hπs y'
    have haσb : a ≠ σ b := fun h => hne (by rw [h, hπσ])
    obtain ⟨U, U', hU, hU', haU, hbU', hd⟩ := t2_separation (fun h => hne (by rw [h]) : a ≠ b)
    obtain ⟨V, W, hV, hW, haV, hbW, hd'⟩ := t2_separation haσb
    refine ⟨π '' (U ∩ V), π '' (U' ∩ σ ⁻¹' W), hπo _ (hU.inter hV),
      hπo _ (hU'.inter (hW.preimage σ.continuous)), ⟨a, ⟨haU, haV⟩, rfl⟩, ⟨b, ⟨hbU', hbW⟩, rfl⟩,
      disjoint_left.2 ?_⟩
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, huv⟩
    rcases (hπeq v u).1 huv with rfl | rfl
    · exact disjoint_left.1 hd hu.1 hv.1
    · exact disjoint_left.1 hd' hu.2 hv.2
  have : SecondCountableTopology (Quotient R) :=
    hπq.isQuotientMap.secondCountableTopology hπo
  -- round the fixed points the involution is a half turn, so it preserves orientation
  have hiso : ∀ x ∈ fixedPoints σ, ∀ᶠ y in 𝓝 x, σ y = y → y = x := fun x _ => by
    filter_upwards [(hfin.subset (sdiff_subset (t := {x}))).isClosed.isOpen_compl.mem_nhds
      (by simp)] with y hy hfy
    exact not_not.1 fun hne => hy ⟨hfy, hne⟩
  have hhalf : ∀ x : fixedPoints σ, ∃ c : OpenPartialHomeomorph S ℂ, (x : S) ∈ c.source ∧
      c x = 0 ∧ c.target = ball 0 1 ∧ (∀ y ∈ c.source, σ y ∈ c.source ∧ c (σ y) = -c y) ∧
      ∀ w ∈ ball (0 : ℂ) 1, o.IsPositiveAt c.symm w := fun x => by
    obtain ⟨c, hxc, hc0, hct, hcσ⟩ :=
      exists_halfTurn_chart hSc σ.continuous hinv x.2 (hiso x x.2)
    have hpos : ∀ d : OpenPartialHomeomorph S ℂ, d.target = ball 0 1 →
        o.IsPositiveAt d.symm 0 → ∀ w ∈ ball (0 : ℂ) 1, o.IsPositiveAt d.symm w :=
      fun d hd h w hw => SurfaceOrientation.IsPositiveAt.of_isPreconnected isOpen_ball
        (convex_ball _ _).isPreconnected (hd ▸ d.continuousOn_symm) (hd ▸ d.symm.injOn)
        (fun z _ => hint ▸ mem_univ _) (mem_ball_self one_pos) hw h
    rcases SurfaceOrientation.isPositiveAt_or_comp_conj (o := o) hint
      (ball_mem_nhds (0 : ℂ) one_pos) (hct ▸ c.continuousOn_symm) (hct ▸ c.symm.injOn) with h | h
    · exact ⟨c, hxc, hc0, hct, hcσ, hpos c hct h⟩
    · set d := c.trans Complex.conjLIE.toHomeomorph.toOpenPartialHomeomorph
      have hdt : d.target = ball 0 1 := by
        ext w
        simp [d, hct]
      refine ⟨d, ⟨hxc, mem_univ _⟩, by simp [d, hc0], hdt, fun y hy => ?_, hpos d hdt ?_⟩
      · obtain ⟨h1, h2⟩ := hcσ y hy.1
        exact ⟨⟨h1, mem_univ _⟩, by simp [d, h2]⟩
      · simpa [d, Function.comp_def] using h
  choose c hxc hc0 hct hcσ hcp using hhalf
  obtain ⟨x₀, hx₀⟩ := hne
  have hσp : ∀ {h : ℂ → S} {p : ℂ}, o.IsPositiveAt h p → o.IsPositiveAt (σ ∘ h) p :=
    fun hh => isPositiveAt_comp_involution hSc o σ (hxc ⟨x₀, hx₀⟩) (hc0 _) (hct _) (hcσ _) hh
  have hcfix : ∀ x, ∀ y ∈ (c x).source, σ y = y ↔ c x y = 0 := fun x y hy => by
    obtain ⟨h1, h2⟩ := hcσ x y hy
    refine ⟨fun h => CharZero.eq_neg_self_iff.1 (by rw [← h2, h]), fun h => ?_⟩
    exact (c x).injOn h1 hy (by rw [h2, h, neg_zero])
  -- the charts at the images of free points
  have hfree : ∀ a, σ a ≠ a → ∃ V : Set S, IsOpen V ∧ a ∈ V ∧ InjOn π V ∧
      ∀ v ∈ V, σ v ≠ v := fun a ha => by
    obtain ⟨U, W, hU, hW, haU, haW, hd⟩ := t2_separation (Ne.symm ha)
    refine ⟨U ∩ σ ⁻¹' W, hU.inter (hW.preimage σ.continuous), ⟨haU, haW⟩, fun u hu v hv h => ?_,
      fun v hv h => disjoint_left.1 hd hv.1 (h ▸ hv.2)⟩
    rcases (hπeq u v).1 h with rfl | rfl
    · rfl
    · exact absurd hu.2 (disjoint_left.1 hd hv.1)
  let P : ∀ V : Set S, IsOpen V → InjOn π V → OpenPartialHomeomorph S (Quotient R) :=
    fun V hV hi =>
      OpenPartialHomeomorph.ofContinuousOpen hi.toPartialEquiv hπc.continuousOn hπo hV
  -- the charts at the images of fixed points
  have hbranch : ∀ x : fixedPoints σ, ∃ e : OpenPartialHomeomorph (Quotient R) ℂ,
      π x ∈ e.source ∧ (c x).source = π ⁻¹' e.source ∧ e.target = ball 0 1 ∧
        ∀ y ∈ (c x).source, e (π y) = c x y ^ 2 := fun x => by
    choose out hout using hπs
    set F : Quotient R → ℂ := fun q => c x (out q) ^ 2
    have hFπ : ∀ y ∈ (c x).source, F (π y) = c x y ^ 2 := fun y hy => by
      rcases (hπeq y (out (π y))).1 (hout (π y)).symm with h | h
      · simp [F, h]
      · simp [F, h, (hcσ x y hy).2]
    have hroot : ∀ w ∈ ball (0 : ℂ) 1, w ^ ((2 : ℕ) : ℂ)⁻¹ ∈ (c x).target := fun w hw => by
      rw [hct x, mem_ball_zero_iff, ← pow_lt_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
        ← norm_pow, Complex.cpow_nat_inv_pow w two_ne_zero]
      exact mem_ball_zero_iff.1 hw
    let e : PartialEquiv (Quotient R) ℂ :=
      { toFun := F
        invFun := fun w => π ((c x).symm (w ^ ((2 : ℕ) : ℂ)⁻¹))
        source := π '' (c x).source
        target := ball 0 1
        map_source' := by
          rintro _ ⟨y, hy, rfl⟩
          rw [hFπ y hy, mem_ball_zero_iff, norm_pow]
          have h1 := (c x).map_source hy
          rw [hct x, mem_ball_zero_iff] at h1
          exact pow_lt_one₀ (norm_nonneg _) h1 two_ne_zero
        map_target' := fun w hw => ⟨_, (c x).map_target (hroot w hw), rfl⟩
        left_inv' := by
          rintro _ ⟨y, hy, rfl⟩
          rw [hFπ y hy]
          rcases sq_eq_sq_iff_eq_or_eq_neg.1
            (Complex.cpow_nat_inv_pow (c x y ^ 2) two_ne_zero) with h | h
          · rw [h, (c x).left_inv hy]
          · rw [h, ← (hcσ x y hy).2, (c x).left_inv (hcσ x y hy).1, hπσ]
        right_inv' := fun w hw => by
          show F (π _) = w
          rw [hFπ _ ((c x).map_target (hroot w hw)), (c x).right_inv (hroot w hw),
            Complex.cpow_nat_inv_pow w two_ne_zero] }
    have hso : IsOpen e.source := hπo _ (c x).open_source
    have hec : ContinuousOn e e.source := by
      rw [continuousOn_open_iff hso]
      intro O hO
      convert hπo _ (((c x).continuousOn.pow 2).isOpen_inter_preimage (c x).open_source hO) using 1
      ext q
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, h⟩
        exact ⟨y, ⟨hy, by rwa [mem_preimage, show e (π y) = c x y ^ 2 from hFπ y hy] at h⟩, rfl⟩
      · rintro ⟨y, ⟨hy, h⟩, rfl⟩
        exact ⟨⟨y, hy, rfl⟩, by rwa [mem_preimage, show e (π y) = c x y ^ 2 from hFπ y hy]⟩
    have heo : IsOpenMap (e.source.domRestrict e) := by
      rintro O ⟨U, hU, rfl⟩
      convert BranchedCover.isOpenMap_sq _ ((c x).isOpen_image_of_subset_source
        ((c x).open_source.inter (hU.preimage hπc)) inter_subset_left) using 1
      ext w
      constructor
      · rintro ⟨⟨_, y, hy, rfl⟩, hyU, rfl⟩
        exact ⟨_, ⟨y, ⟨hy, hyU⟩, rfl⟩, (hFπ y hy).symm⟩
      · rintro ⟨_, ⟨y, ⟨hy, hyU⟩, rfl⟩, rfl⟩
        exact ⟨⟨π y, y, hy, rfl⟩, hyU, hFπ y hy⟩
    refine ⟨.ofContinuousOpenRestrict e hec heo hso, ⟨x, hxc x, rfl⟩, ?_, rfl, hFπ⟩
    show (c x).source = π ⁻¹' (π '' (c x).source)
    rw [hpre, union_eq_left.2 fun y hy => ?_]
    have := (hcσ x _ hy).1
    rwa [hinv y] at this
  choose eB heB hcB heBt heBπ using hbranch
  set B : Set (Quotient R) := π '' fixedPoints σ
  have hBfree : ∀ y, π y ∉ B → σ y ≠ y := fun y hy h => hy ⟨y, h, rfl⟩
  have hBpre : ∀ x y, π y = π x → σ x = x → y = x := fun x y h hx => by
    rcases (hπeq x y).1 h.symm with rfl | rfl
    · rfl
    · exact hx
  -- the oriented atlas
  let Good : OpenPartialHomeomorph (Quotient R) ℂ → Prop := fun e => ∀ y, π y ∈ e.source →
    σ y ≠ y → ∀ d ∈ o.charts, y ∈ d.source →
      IsPlaneOrientationPreservingAt (e ∘ π ∘ d.symm) (d y)
  have hgoodB : ∀ x, Good (eB x) := fun x y hy hyf d hd hyd => by
    have hyc : y ∈ (c x).source := (hcB x).ge hy
    have ha : c x y ≠ 0 := fun h => hyf ((hcfix x y hyc).2 h)
    have h1 : IsPlaneOrientationPreservingAt (c x ∘ d.symm) (d y) :=
      SurfaceOrientation.isPlaneOrientationPreservingAt_chart_comp
        (hcp x _ (by
          rw [d.left_inv hyd, ← hct x]
          exact (c x).map_source hyc))
        (SurfaceOrientation.isPositiveAt_symm hd (d.map_source hyd) (hint ▸ mem_univ _))
        (by rwa [d.left_inv hyd])
    have h2 : IsPlaneOrientationPreservingAt (fun z : ℂ => z ^ 2) ((c x ∘ d.symm) (d y)) := by
      rw [comp_apply, d.left_inv hyd]
      exact isPlaneOrientationPreservingAt_of_hasDerivAt (hasDerivAt_pow 2 _)
        (by simpa using ha) (Eventually.of_forall fun _ => (continuous_pow 2).continuousAt)
    have hd' : ContinuousAt d.symm (d y) := d.continuousAt_symm (d.map_source hyd)
    have h3 := ((SurfaceOrientation.isPositiveAt_plane (continuous_pow 2).continuousAt h2).comp h1
      (((c x).continuousAt (by rwa [d.left_inv hyd])).comp hd')
      (ball_mem_nhds _ (norm_pos_iff.2 ha : 0 < ‖c x y‖))
      (continuous_pow 2).continuousOn ?_).preserves
    · refine h3.congr ?_
      filter_upwards [hd'.preimage_mem_nhds ((c x).open_source.mem_nhds
        (by rwa [d.left_inv hyd]))] with z hz
      exact (heBπ x _ hz).symm
    · simp only [comp_apply, d.left_inv hyd]
      intro u hu v hv huv
      refine (sq_eq_sq_iff_eq_or_eq_neg.1 huv).resolve_right fun h => ?_
      subst h
      rw [mem_ball_iff_norm] at hu hv
      have h4 := norm_add_le (-v - c x y) (v - c x y)
      rw [show -v - c x y + (v - c x y) = -(2 * c x y) by ring, norm_neg, norm_mul,
        Complex.norm_two] at h4
      linarith
  have hgoodV : ∀ (V : Set S) (hV : IsOpen V) (hi : InjOn π V), ∀ d₀ ∈ o.charts,
      Good ((P V hV hi).symm.trans d₀) := fun V hV hi d₀ hd₀ y hy hyf d hd hyd => by
    obtain ⟨⟨v, hv, hvy⟩, hvd⟩ := hy
    have hsym : ∀ w ∈ V, (P V hV hi).symm (π w) = w := fun w hw => (P V hV hi).left_inv hw
    replace hvd : v ∈ d₀.source := by
      rw [← hsym v hv, hvy]
      exact hvd
    have hd' : ContinuousAt d.symm (d y) := d.continuousAt_symm (d.map_source hyd)
    have hp := SurfaceOrientation.isPositiveAt_symm hd (d.map_source hyd) (hint ▸ mem_univ _)
    -- the preimage of `π y` in `V` is `y` or `σ y`
    obtain ⟨k, hkc, hkπ, hky, hkp⟩ : ∃ k : S → S, Continuous k ∧ (∀ z, π (k z) = π z) ∧
        k y = v ∧ o.IsPositiveAt (k ∘ d.symm) (d y) := by
      rcases (hπeq v y).1 hvy with h | h
      · exact ⟨id, continuous_id, fun _ => rfl, h, hp⟩
      · exact ⟨σ, σ.continuous, hπσ, by rw [h, hinv v], hσp hp⟩
    have hky' : (k ∘ d.symm) (d y) = v := by rw [comp_apply, d.left_inv hyd, hky]
    refine ((hkp.2.2 d₀ hd₀ (hky'.symm ▸ hvd))).congr ?_
    filter_upwards [(hkc.continuousAt.comp hd').preimage_mem_nhds
      (hV.mem_nhds (hky'.symm ▸ hv))] with z hz
    show d₀ (k (d.symm z)) = d₀ ((P V hV hi).symm (π (d.symm z)))
    rw [← hkπ (d.symm z), hsym (k (d.symm z)) hz]
  have hcompat : ∀ e e', Good e → Good e' → ∀ q ∈ e.source ∩ e'.source, q ∉ B →
      IsPlaneOrientationPreservingAt (e' ∘ e.symm) (e q) := fun e e' he he' q hq hqB => by
    obtain ⟨y, rfl⟩ := hπs q
    have hyf := hBfree y hqB
    obtain ⟨d, hd, hyd⟩ := o.exists_chart y (hint ▸ mem_univ y)
    obtain ⟨V, hV, hyV, hi, -⟩ := hfree y hyf
    have hdV : d.symm (d y) ∈ V := by rwa [d.left_inv hyd]
    set u := (d.symm.trans (P V hV hi)).trans e
    set u' := (d.symm.trans (P V hV hi)).trans e'
    have hu : d y ∈ u.source := ⟨⟨d.map_source hyd, hdV⟩, by
      show π (d.symm (d y)) ∈ e.source
      rw [d.left_inv hyd]
      exact hq.1⟩
    have hu' : d y ∈ u'.source := ⟨⟨d.map_source hyd, hdV⟩, by
      show π (d.symm (d y)) ∈ e'.source
      rw [d.left_inv hyd]
      exact hq.2⟩
    have huy : u (d y) = e (π y) := congrArg (fun z => e (π z)) (d.left_inv hyd)
    have hs := isPlaneOrientationPreservingAt_symm u hu (he y hq.1 hyf d hd hyd)
    rw [huy] at hs
    have hut : e (π y) ∈ u.target := huy ▸ u.map_source hu
    have he0 : u.symm (e (π y)) = d y := huy ▸ u.left_inv hu
    refine (preserves_comp (F := u') (he0.symm ▸ he' y hq.2 hyf d hd hyd) hs
      (u.continuousAt_symm hut) (he0.symm ▸ hu')).congr ?_
    filter_upwards [u.open_target.mem_nhds hut] with w hw
    have h1 : (e (π (d.symm (u.symm w))) : ℂ) = w := u.right_inv hw
    have h2 : π (d.symm (u.symm w)) ∈ e.source := (u.map_target hw).2
    show e' (π (d.symm (u.symm w))) = e' (e.symm w)
    conv_rhs => rw [← h1, e.left_inv h2]
  have hcov : ∀ y, σ y ≠ y → ∃ e, Good e ∧ (∀ q ∈ B, q ∉ e.source) ∧ π y ∈ e.source :=
      fun y hy => by
    obtain ⟨d₀, hd₀, hyd⟩ := o.exists_chart y (hint ▸ mem_univ y)
    obtain ⟨V, hV, hyV, hi, hVf⟩ := hfree y hy
    refine ⟨_, hgoodV V hV hi d₀ hd₀, ?_, ⟨⟨y, hyV, rfl⟩, ?_⟩⟩
    · rintro _ ⟨x, hx, rfl⟩ ⟨⟨v, hv, hvx⟩, -⟩
      exact hVf v hv (by rw [hBpre x v hvx hx]; exact hx)
    · show (P V hV hi).symm (π y) ∈ d₀.source
      rwa [show (P V hV hi).symm (π y) = y from (P V hV hi).left_inv hyV]
  let oQ : SurfaceOrientation (Quotient R) :=
    { charts := {e | Good e ∧ ∀ q ∈ B, q ∉ e.source} ∪ range eB
      exists_chart := fun q _ => by
        obtain ⟨y, rfl⟩ := hπs q
        by_cases hy : σ y = y
        · exact ⟨_, .inr ⟨⟨y, hy⟩, rfl⟩, heB ⟨y, hy⟩⟩
        · obtain ⟨e, he, heb, hye⟩ := hcov y hy
          exact ⟨e, .inl ⟨he, heb⟩, hye⟩
      compatible := fun e he e' he' q hq => by
        have hG : ∀ f ∈ {e | Good e ∧ ∀ q ∈ B, q ∉ e.source} ∪ range eB, Good f := by
          rintro f (hf | ⟨x, rfl⟩)
          exacts [hf.1, hgoodB x]
        by_cases hqB : q ∈ B
        · obtain ⟨x, hx, rfl⟩ := hqB
          have huniq : ∀ f ∈ {e | Good e ∧ ∀ q ∈ B, q ∉ e.source} ∪ range eB,
              π x ∈ f.source → f = eB ⟨x, hx⟩ := by
            rintro f (hf | ⟨x', rfl⟩) hxf
            · exact absurd hxf (hf.2 _ ⟨x, hx, rfl⟩)
            · have hxc' : x ∈ (c x').source := (hcB x').ge hxf
              have h1 : x = (x' : S) := (c x').injOn hxc' (hxc x')
                (((hcfix x' x hxc').1 hx).trans (hc0 x').symm)
              exact congrArg eB (Subtype.ext h1.symm)
          have heq : e' = e := (huniq e' he' hq.2).trans (huniq e he hq.1).symm
          subst heq
          refine (isPlaneOrientationPreservingAt_id _).congr ?_
          filter_upwards [e'.open_target.mem_nhds (e'.map_source hq.1)] with z hz
          exact (e'.right_inv hz).symm
        · exact hcompat e e' (hG e he) (hG e' he') q hq hqB }
  have hQc : HasPlaneCharts (Quotient R) := fun q => by
    obtain ⟨y, rfl⟩ := hπs q
    by_cases hy : σ y = y
    · exact ⟨_, heB ⟨y, hy⟩⟩
    · obtain ⟨e, -, -, hye⟩ := hcov y hy
      exact ⟨e, hye⟩
  refine ⟨Quotient R, inferInstance, π, oQ.isOrientableManifold hQc.manifoldInterior_eq_univ,
    hQc.manifoldInterior_eq_univ, hπq, hπeq, ?_, fun x hx => ⟨c ⟨x, hx⟩, eB ⟨x, hx⟩, heB _, hcB _,
      hct _, heBt _, heBπ _, hcfix _⟩⟩
  refine hπcl.isCoveringMapOn_of_isLocalHomeomorphOn (fun q _ => ?_) fun a ha => ?_
  · obtain ⟨a, rfl⟩ := hπs q
    exact (toFinite {a, σ a}).subset fun b hb => by simpa using (hπeq a b).1 (Eq.symm hb)
  · obtain ⟨V, hV, haV, hi, -⟩ := hfree a (hBfree a ha)
    exact ⟨P V hV hi, haV, rfl⟩

end PlaneInvolution

end Canon
