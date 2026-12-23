/-
The bundle on the four-torus that is turned by a one-parameter loop.
-/
import Canon.Geometry.Manifold.ChernSimons.Connection
import Canon.Lemmas.ChernSimons.CircleLevel.TorusLattice
import Canon.Lemmas.ChernSimons.FormUnique.Loop
import Canon.Lemmas.Gauge.MaurerCartanSmooth
import Canon.Lemmas.Gauge.TrivializationForm
import Canon.Lemmas.Manifold.QuotientManifold

/-!
# The bundle of a loop on the four-torus

For a one-parameter loop `σ` in a Lie group `G`, the product `ℝ⁴ × G` divided by the translations
by integral vectors `n`, which multiply the fibre over `x` on the left by `σ (n₀ x₁ + n₂ x₃)`, is a
smooth principal `G`-bundle on the flat torus, the extension of the twisted circle bundle along
`σ`. Its connection restricts on the section `x ↦ [x, 1]` to `- (x₀ dx₁ + x₂ dx₃)` times the
velocity of the loop. The group is not asked to be commutative.

## Main definitions

* `ChernSimons.FormUnique.Loop.bundle`, `ChernSimons.FormUnique.Loop.connection`.

## Main results

* `ChernSimons.FormUnique.Loop.isSmooth`, `ChernSimons.FormUnique.Loop.isConnection`.
* `ChernSimons.FormUnique.Loop.connection_section`: the connection on the section at one.
-/

open Set Filter Manifold Bundle MulOpposite
open CircleLevel.TorusBundle (Space IsIntegral twistAngle localSection proj_add_integral
  isIntegral_sub contDiff_twistAngle)
open scoped ContDiff Topology

noncomputable section

namespace ChernSimons.FormUnique.Loop

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  (σ : Loop I G)

/-- The covering space of the total space. -/
abbrev Cover (G : Type) : Type := Space × G

/-- The model of the total space. -/
abbrev model (I : ModelWithCorners ℝ E H) : ModelWithCorners ℝ (Space × E) (ModelProd Space H) :=
  (𝓡 4).prod I

/-- A loop has period one. -/
theorem map_add_int (t : ℝ) (k : ℤ) : σ (t + k) = σ t := by
  rw [σ.map_add, σ.map_int, mul_one]

/-- A loop carries negatives to inverses. -/
theorem map_neg (t : ℝ) : σ (-t) = (σ t)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← σ.map_add, neg_add_cancel, σ.map_zero])

/-- The twists form a cocycle. -/
theorem twist_mul {n m : Space} (hn : IsIntegral n) (hm : IsIntegral m) (x : Space) :
    σ (twistAngle m (x + n)) * σ (twistAngle n x) = σ (twistAngle (n + m) x) := by
  obtain ⟨a, ha⟩ := hm 0
  obtain ⟨b, hb⟩ := hn 1
  obtain ⟨c, hc⟩ := hm 2
  obtain ⟨d, hd⟩ := hn 3
  rw [← σ.map_add, ← σ.map_add_int (twistAngle (n + m) x) (a * b + c * d)]
  congr 1
  simp only [twistAngle, PiLp.add_apply, ha, hb, hc, hd]
  push_cast
  ring

/-- The deck transformation of an integral vector. -/
def deck (n : Space) (z : Cover G) : Cover G :=
  (z.1 + n, σ (twistAngle n z.1) * z.2)

/-- Deck transformations compose. -/
theorem deck_deck {n m : Space} (hn : IsIntegral n) (hm : IsIntegral m) (z : Cover G) :
    σ.deck m (σ.deck n z) = σ.deck (n + m) z := by
  simp only [deck, ← mul_assoc, σ.twist_mul hn hm, add_assoc]

/-- The zero vector does nothing. -/
theorem deck_zero (z : Cover G) : σ.deck 0 z = z := by
  simp [deck, twistAngle, σ.map_zero]

/-- The relation of the deck transformations. -/
def setoid : Setoid (Cover G) where
  r z w := ∃ n, IsIntegral n ∧ σ.deck n z = w
  iseqv :=
    ⟨fun z => ⟨0, fun _ => ⟨0, by simp⟩, σ.deck_zero z⟩,
      fun ⟨n, hn, h⟩ => ⟨-n, hn.neg, by
        rw [← h, σ.deck_deck hn hn.neg, add_neg_cancel, σ.deck_zero]⟩,
      fun ⟨n, hn, h⟩ ⟨m, hm, h'⟩ => ⟨n + m, hn.add hm, by rw [← σ.deck_deck hn hm, h, h']⟩⟩

/-- The total space. -/
def Total : Type :=
  Quotient σ.setoid

instance : TopologicalSpace σ.Total :=
  inferInstanceAs (TopologicalSpace (Quotient σ.setoid))

/-- The projection of the covering space on the total space. -/
def toTotal (z : Cover G) : σ.Total :=
  Quotient.mk σ.setoid z

/-- Two points have one image exactly when a deck transformation carries one to the other. -/
theorem toTotal_eq_toTotal_iff {z w : Cover G} :
  σ.toTotal z = σ.toTotal w ↔ ∃ n, IsIntegral n ∧ σ.deck n z = w :=
  @Quotient.eq _ σ.setoid z w

/-- A deck transformation commutes with the projection. -/
theorem toTotal_deck {n : Space} (hn : IsIntegral n) (z : Cover G) :
  σ.toTotal (σ.deck n z) = σ.toTotal z :=
  (σ.toTotal_eq_toTotal_iff.2 ⟨n, hn, rfl⟩).symm

/-- The projection is surjective. -/
theorem toTotal_surjective : Function.Surjective σ.toTotal :=
  fun p => Quotient.inductionOn p fun z => ⟨z, rfl⟩

/-- The projection is continuous. -/
theorem continuous_toTotal : Continuous σ.toTotal :=
  continuous_quotient_mk'

/-- The projection of the total space on the torus. -/
def toTorus : σ.Total → FlatTorus 4 :=
  Quotient.lift (fun z : Cover G => FlatTorus.proj z.1) fun z w ⟨n, hn, h⟩ => by
    rw [← h]
    exact (proj_add_integral hn z.1).symm

/-- The right multiplication of the fibres. -/
def turnBy (a : G) : σ.Total → σ.Total :=
  Quotient.map (fun z : Cover G => (z.1, z.2 * a)) fun z w ⟨n, hn, h⟩ =>
    ⟨n, hn, by rw [← h]; exact Prod.ext rfl (mul_assoc _ _ _).symm⟩

/-- The right action of the group. -/
instance : MulAction Gᵐᵒᵖ σ.Total where
  smul a p := σ.turnBy a.unop p
  one_smul p := by
    obtain ⟨z, rfl⟩ := σ.toTotal_surjective p
    exact congrArg σ.toTotal (Prod.ext rfl (mul_one z.2))
  mul_smul c d p := by
    obtain ⟨z, rfl⟩ := σ.toTotal_surjective p
    exact congrArg σ.toTotal (Prod.ext rfl (mul_assoc z.2 d.unop c.unop).symm)

/-- The coordinate of the fibre for a section of the torus. -/
def fibreCoord {w : FlatTorus 4 → Space} (hw : ∀ b, FlatTorus.proj (w b) = b) : σ.Total → G :=
  Quotient.lift (fun z : Cover G => σ (twistAngle (w (FlatTorus.proj z.1) - z.1) z.1) * z.2)
    fun z v ⟨n, hn, h⟩ => by
      subst h
      show _ = σ (twistAngle (w (FlatTorus.proj (z.1 + n)) - (z.1 + n)) (z.1 + n)) *
        (σ (twistAngle n z.1) * z.2)
      rw [proj_add_integral hn, ← mul_assoc,
        σ.twist_mul hn (isIntegral_sub (by rw [proj_add_integral hn, hw]))]
      congr 3
      abel

/-- The map whose differential at `z` is the connection on the covering space. -/
def frame (z y : Cover G) : G :=
  z.2⁻¹ * σ (-twistAngle z.1 (y.1 - z.1)) * y.2

/-- The map is one at the centre. -/
theorem frame_self (z : Cover G) : σ.frame z z = 1 := by
  simp [frame, twistAngle, σ.map_zero]

/-- Deck transformations keep the map. -/
theorem frame_deck (n : Space) (z y : Cover G) :
    σ.frame (σ.deck n z) (σ.deck n y) = σ.frame z y := by
  simp only [frame, deck, mul_inv_rev, add_sub_add_right_eq_sub, ← σ.map_neg, mul_assoc]
  rw [← mul_assoc (σ _) (σ _) _, ← σ.map_add, ← mul_assoc (σ _) (σ _) _, ← σ.map_add]
  congr 3
  simp only [twistAngle, PiLp.add_apply, PiLp.sub_apply]
  ring

variable [LieGroup I ∞ G]

/-- A deck transformation is smooth. -/
theorem contMDiff_deck (n : Space) : ContMDiff (model I) (model I) ∞ (σ.deck n) :=
  ((contDiff_id.add contDiff_const : ContDiff ℝ ∞ fun x : Space => x + n).contMDiff.comp
    contMDiff_fst).prodMk ((σ.contMDiff.comp ((contDiff_twistAngle.comp
      (contDiff_const.prodMk contDiff_id)).contMDiff.comp contMDiff_fst)).mul contMDiff_snd)

/-- The projection is an open map. -/
theorem isOpenMap_toTotal : IsOpenMap σ.toTotal := by
  intro U hU
  refine isOpen_coinduced.2 ?_
  have h : σ.toTotal ⁻¹' (σ.toTotal '' U) = ⋃ n ∈ {n | IsIntegral n}, σ.deck n ⁻¹' U := by
    ext w
    simp only [mem_preimage, mem_image, mem_iUnion, mem_ofPred_eq, exists_prop]
    exact ⟨fun ⟨u, hu, he⟩ => let ⟨n, hn, hnw⟩ := σ.toTotal_eq_toTotal_iff.1 he.symm;
        ⟨n, hn, hnw ▸ hu⟩,
      fun ⟨n, hn, hu⟩ => ⟨_, hu, σ.toTotal_deck hn w⟩⟩
  show IsOpen (σ.toTotal ⁻¹' (σ.toTotal '' U))
  rw [h]
  exact isOpen_biUnion fun n _ => hU.preimage (σ.contMDiff_deck n).continuous

/-- The projection is a local homeomorphism. -/
theorem isLocalHomeomorph_toTotal : IsLocalHomeomorph σ.toTotal := by
  refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun z =>
    ⟨Metric.ball z.1 (1 / 2) ×ˢ univ,
      (Metric.isOpen_ball.prod isOpen_univ).mem_nhds
        ⟨Metric.mem_ball_self (by norm_num), mem_univ _⟩,
      .of_continuous_injective_isOpenMap (σ.continuous_toTotal.comp continuous_subtype_val) ?_
        (σ.isOpenMap_toTotal.comp (Metric.isOpen_ball.prod isOpen_univ).isOpenMap_subtype_val)⟩
  intro ⟨a, ha, ha'⟩ ⟨b, hb, hb'⟩ h
  obtain ⟨n, hn, (hab : σ.deck n a = b)⟩ := σ.toTotal_eq_toTotal_iff.1 h
  have hb1 : b.1 = a.1 + n := by rw [← hab]; rfl
  have h1 : ‖n‖ < 1 := by
    have : dist b.1 a.1 < 1 :=
      lt_of_le_of_lt (dist_triangle_right b.1 a.1 z.1)
        (by rw [Metric.mem_ball] at ha hb; linarith)
    rwa [hb1, dist_eq_norm, add_sub_cancel_left] at this
  have h0 : n = 0 := by
    refine PiLp.ext fun i => ?_
    obtain ⟨k, hk⟩ := hn i
    have hki : |(k : ℝ)| < 1 := by
      rw [← hk, ← Real.norm_eq_abs]
      exact lt_of_le_of_lt (PiLp.norm_apply_le n i) h1
    have hk0 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hki)
    simp [hk, hk0]
  refine Subtype.ext ?_
  show a = b
  rw [← hab, h0, σ.deck_zero]

/-- The charts of the total space. -/
instance : ChartedSpace (ModelProd Space H) σ.Total :=
  σ.isLocalHomeomorph_toTotal.chartedSpaceOfRightInverse (g := Quotient.out) Quotient.out_eq

/-- Two points of one fibre differ by a smooth deck transformation. -/
theorem exists_deck_near (z w : Cover G) (h : σ.toTotal z = σ.toTotal w) :
    ∃ φ : Cover G → Cover G, ContMDiffAt (model I) (model I) ∞ φ z ∧ φ z = w ∧
      ∀ᶠ y in 𝓝 z, σ.toTotal (φ y) = σ.toTotal y :=
  let ⟨n, hn, hnw⟩ := σ.toTotal_eq_toTotal_iff.1 h
  ⟨σ.deck n, (σ.contMDiff_deck n) z, hnw, Eventually.of_forall (σ.toTotal_deck hn)⟩

instance : IsManifold (model I) ∞ σ.Total :=
  σ.isLocalHomeomorph_toTotal.isManifold_chartedSpaceOfRightInverse Quotient.out_eq
    σ.exists_deck_near

/-- The projection is a local diffeomorphism. -/
theorem isLocalDiffeomorph_toTotal : IsLocalDiffeomorph (model I) (model I) ∞ σ.toTotal :=
  σ.isLocalHomeomorph_toTotal.isLocalDiffeomorph_of_chartedSpaceOfRightInverse Quotient.out_eq rfl
    σ.exists_deck_near

/-- A map of the total space is smooth where its composite with the projection is. -/
theorem contMDiffAt_of_comp_toTotal {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    {F : σ.Total → N} {z : Cover G} (h : ContMDiffAt (model I) J ∞ (F ∘ σ.toTotal) z) :
    ContMDiffAt (model I) J ∞ F (σ.toTotal z) := by
  have hd := σ.isLocalDiffeomorph_toTotal z
  have h' : ContMDiffAt (model I) J ∞ (F ∘ σ.toTotal) (hd.localInverse (σ.toTotal z)) := by
    rwa [hd.localInverse_left_inv hd.localInverse_mem_target]
  refine (h'.comp (σ.toTotal z) (hd.contmdiffOn_localInverse.contMDiffAt
    (hd.localInverse_open_source.mem_nhds hd.localInverse_mem_source))).congr_of_eventuallyEq ?_
  filter_upwards [hd.localInverse_eventuallyEq_right] with p hp
  exact congrArg F hp.symm

/-- The section at one is smooth. -/
theorem contMDiff_section :
    ContMDiff (𝓡 4) (model I) ∞ fun x : Space => σ.toTotal (x, (1 : G)) :=
  σ.isLocalDiffeomorph_toTotal.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)

/-- A local trivialisation over the domain of a local inverse. -/
theorem exists_trivialization (b₀ : FlatTorus 4) :
    ∃ e : Trivialization G σ.toTorus, b₀ ∈ e.baseSet ∧
      (∀ p ∈ e.source, ∀ a : G, (e (σ.turnBy a p)).2 = (e p).2 * a) ∧
      ContMDiffOn (model I) ((𝓡 4).prod I) ∞ e e.source ∧
      ContMDiffOn ((𝓡 4).prod I) (model I) ∞ e.toOpenPartialHomeomorph.symm e.target := by
  obtain ⟨Φ, hΦ, heq⟩ := FlatTorus.isLocalDiffeomorph_proj ∞ (FlatTorus.lift b₀)
  set U : Set (FlatTorus 4) := Φ.target
  set w := localSection U Φ.symm with hwdef
  have hw : ∀ b, FlatTorus.proj (w b) = b := fun b => by
    by_cases hb : b ∈ U
    · simp only [hwdef, localSection, if_pos hb]
      exact (heq (Φ.map_target hb)).trans (Φ.right_inv hb)
    · simp only [hwdef, localSection, if_neg hb, FlatTorus.proj_lift]
  have hws : ContMDiffOn (𝓡 4) (𝓡 4) ∞ w U :=
    Φ.contMDiffOn_invFun.congr fun b hb => if_pos hb
  let fwd : σ.Total → FlatTorus 4 × G := fun p => (σ.toTorus p, σ.fibreCoord hw p)
  let bwd : FlatTorus 4 × G → σ.Total := fun y => σ.toTotal (w y.1, y.2)
  have hfwd : ContMDiffOn (model I) ((𝓡 4).prod I) ∞ fwd (σ.toTorus ⁻¹' U) := by
    intro p hp
    obtain ⟨z, rfl⟩ := σ.toTotal_surjective p
    refine (σ.contMDiffAt_of_comp_toTotal ?_).contMDiffWithinAt
    have hx : ContMDiffAt (model I) (𝓡 4) ∞ (fun y : Cover G => w (FlatTorus.proj y.1)) z :=
      (hws.contMDiffAt (Φ.open_target.mem_nhds hp)).comp z
        ((FlatTorus.contMDiff_proj ∞).comp contMDiff_fst z)
    have ha : ContMDiffAt (model I) 𝓘(ℝ, ℝ) ∞
        (fun y : Cover G => twistAngle (w (FlatTorus.proj y.1) - y.1) y.1) z :=
      contDiff_twistAngle.contDiffAt.comp_contMDiffAt
        ((hx.sub contMDiffAt_fst).prodMk_space contMDiffAt_fst)
    exact ((FlatTorus.contMDiff_proj ∞).comp contMDiff_fst z).prodMk
      (((σ.contMDiff _).comp z ha).mul contMDiffAt_snd)
  have hbwd : ContMDiffOn ((𝓡 4).prod I) (model I) ∞ bwd (U ×ˢ univ) :=
    σ.isLocalDiffeomorph_toTotal.contMDiff.comp_contMDiffOn
      ((hws.comp contMDiff_fst.contMDiffOn fun y hy => hy.1).prodMk contMDiff_snd.contMDiffOn)
  have hcont : Continuous σ.toTorus :=
    continuous_quot_lift _ (FlatTorus.continuous_proj.comp continuous_fst)
  refine ⟨
    { toFun := fwd
      invFun := bwd
      source := σ.toTorus ⁻¹' U
      target := U ×ˢ univ
      map_source' := fun p hp => ⟨hp, mem_univ _⟩
      map_target' := fun y hy => by
        show FlatTorus.proj (w y.1) ∈ U
        rw [hw]; exact hy.1
      left_inv' := fun p hp => by
        obtain ⟨z, rfl⟩ := σ.toTotal_surjective p
        refine σ.toTotal_eq_toTotal_iff.2 ?_ |>.symm
        exact ⟨w (FlatTorus.proj z.1) - z.1, isIntegral_sub (hw _).symm,
          Prod.ext (add_sub_cancel _ _) rfl⟩
      right_inv' := fun y hy => by
        refine Prod.ext (hw y.1) ?_
        show σ (twistAngle (w (FlatTorus.proj (w y.1)) - w y.1) (w y.1)) * y.2 = y.2
        rw [hw, sub_self]
        simp [twistAngle, σ.map_zero]
      open_source := Φ.open_target.preimage hcont
      open_target := Φ.open_target.prod isOpen_univ
      continuousOn_toFun := hfwd.continuousOn
      continuousOn_invFun := hbwd.continuousOn
      baseSet := U
      open_baseSet := Φ.open_target
      source_eq := rfl
      target_eq := rfl
      proj_toFun := fun _ _ => rfl }, ?_, fun p _ a => ?_, hfwd, hbwd⟩
  · show b₀ ∈ U
    rw [← FlatTorus.proj_lift b₀, heq hΦ]
    exact Φ.map_source hΦ
  · obtain ⟨z, rfl⟩ := σ.toTotal_surjective p
    exact (mul_assoc _ _ _).symm

/-- The map of the frames is smooth in both variables. -/
theorem contMDiff_frame : ContMDiff ((model I).prod (model I)) I ∞
    fun p : Cover G × Cover G => σ.frame p.1 p.2 := by
  have h1 : ContMDiff ((model I).prod (model I)) (𝓡 4) ∞ fun p : Cover G × Cover G => p.1.1 :=
    contMDiff_fst.comp contMDiff_fst
  have h2 : ContMDiff ((model I).prod (model I)) (𝓡 4) ∞ fun p : Cover G × Cover G => p.2.1 :=
    contMDiff_fst.comp contMDiff_snd
  exact ((contMDiff_snd.comp contMDiff_fst).inv.mul (σ.contMDiff.comp
    (contDiff_twistAngle.neg.comp_contMDiff (h1.prodMk_space (h2.sub h1))))).mul
      (contMDiff_snd.comp contMDiff_snd)

/-- The map of a fixed centre is smooth. -/
theorem contMDiff_frame_right (z : Cover G) : ContMDiff (model I) I ∞ (σ.frame z) :=
  ContMDiff.comp (g := fun p : Cover G × Cover G => σ.frame p.1 p.2)
    (f := fun y : Cover G => (z, y)) σ.contMDiff_frame (contMDiff_const.prodMk contMDiff_id)

/-- The connection on the covering space. -/
def coverForm (z : Cover G) : TangentSpace (model I) z →L[ℝ] GroupLieAlgebra I G :=
  mfderiv (model I) I (σ.frame z) z

/-- The connection under a map of the covering space that composes the frames with a map `c`
of the group. -/
theorem coverForm_comp {φ : Cover G → Cover G} {c : G → G} {z : Cover G}
    (hφ : MDifferentiableAt (model I) (model I) φ z) (hc : MDifferentiableAt I I c 1)
    (h : ∀ y, σ.frame (φ z) (φ y) = c (σ.frame z y)) (v : TangentSpace (model I) z) :
    σ.coverForm (φ z) (mfderiv (model I) (model I) φ z v) =
      mfderiv I I c 1 (σ.coverForm z v) := by
  refine (mfderiv_comp_apply (g := σ.frame (φ z)) z
    ((σ.contMDiff_frame_right _).mdifferentiableAt (by simp)) hφ v).symm.trans ?_
  rw [show σ.frame (φ z) ∘ φ = c ∘ σ.frame z from funext h]
  exact mfderiv_comp_apply_of_eq (g := c) z hc
    ((σ.contMDiff_frame_right z).mdifferentiableAt (by simp)) (σ.frame_self z) v

/-- The connection. -/
def connection (p : σ.Total) : TangentSpace (model I) p →L[ℝ] GroupLieAlgebra I G :=
  (σ.coverForm (Quotient.out p)).comp
    ((σ.isLocalDiffeomorph_toTotal (Quotient.out p)).mfderivToContinuousLinearEquiv
      (by simp)).symm.toContinuousLinearMap

/-- The connection pulls back to that of the covering space. -/
theorem connection_toTotal (z : Cover G) (v : TangentSpace (model I) z) :
    σ.connection (σ.toTotal z) (mfderiv (model I) (model I) σ.toTotal z v) = σ.coverForm z v := by
  have key : ∀ o, σ.toTotal z = σ.toTotal o →
      σ.coverForm o (((σ.isLocalDiffeomorph_toTotal o).mfderivToContinuousLinearEquiv
        (by simp)).symm
        (mfderiv (model I) (model I) σ.toTotal z v)) = σ.coverForm z v := by
    intro o ho
    obtain ⟨n, hn, rfl⟩ := σ.toTotal_eq_toTotal_iff.1 ho
    have hdeck : MDifferentiableAt (model I) (model I) (σ.deck n) z :=
      (σ.contMDiff_deck n).mdifferentiableAt (by simp)
    have hv : mfderiv (model I) (model I) σ.toTotal z v =
        mfderiv (model I) (model I) σ.toTotal (σ.deck n z)
          (mfderiv (model I) (model I) (σ.deck n) z v) := by
      refine Eq.trans ?_ (mfderiv_comp_apply (g := σ.toTotal) z
        (σ.isLocalDiffeomorph_toTotal.contMDiff.mdifferentiableAt (by simp)) hdeck v)
      rw [show σ.toTotal ∘ σ.deck n = σ.toTotal from funext (σ.toTotal_deck hn)]
    have he : ((σ.isLocalDiffeomorph_toTotal (σ.deck n z)).mfderivToContinuousLinearEquiv
        (by simp)).symm (mfderiv (model I) (model I) σ.toTotal z v) =
          mfderiv (model I) (model I) (σ.deck n) z v :=
      ((σ.isLocalDiffeomorph_toTotal (σ.deck n z)).mfderivToContinuousLinearEquiv
        (by simp)).symm_apply_eq.2 hv
    rw [he]
    refine (σ.coverForm_comp hdeck mdifferentiableAt_id (σ.frame_deck n z) v).trans ?_
    rw [mfderiv_id]
    rfl
  exact key (Quotient.out (σ.toTotal z)) (Quotient.out_eq _).symm

/-- The connection on the covering space depends smoothly on the vector. -/
theorem contMDiff_coverForm : ContMDiff (model I).tangent 𝓘(ℝ, E) ∞
    fun w : TangentBundle (model I) (Cover G) => @id E (σ.coverForm w.1 w.2) := by
  have S₁ : ContMDiff (model I).tangent ((model I).tangent.prod (model I).tangent) ∞
      fun w : TangentBundle (model I) (Cover G) =>
        ((⟨w.1, 0⟩ : TangentBundle (model I) (Cover G)), w) :=
    ((contMDiff_zeroSection ℝ (TangentSpace (model I) (M := Cover G))).comp
      (contMDiff_proj (TangentSpace (model I) (M := Cover G)))).prodMk contMDiff_id
  have S := ((σ.contMDiff_frame.contMDiff_tangentMap le_rfl).comp
    contMDiff_equivTangentBundleProd_symm).comp S₁
  refine (S.snd_of_proj_eq 1 fun w => σ.frame_self w.1).congr fun w => ?_
  have h := mfderiv_prod_eq_add_apply (I := model I) (I' := model I) (I'' := I)
    (f := fun p : Cover G × Cover G => σ.frame p.1 p.2) (p := (w.1, w.1))
    (v := ((0 : Space × E), (w.2 : Space × E)))
    (σ.contMDiff_frame.mdifferentiableAt (by simp))
  show @id E (σ.coverForm w.1 w.2) =
    mfderiv ((model I).prod (model I)) I (fun p : Cover G × Cover G => σ.frame p.1 p.2) (w.1, w.1)
      ((0 : Space × E), (w.2 : Space × E))
  rw [h]
  exact ((congrArg (· + _) (_root_.map_zero _)).trans (zero_add _)).symm

/-- Every vector of the total space comes from the covering space. -/
theorem exists_mfderiv_toTotal_eq (z : Cover G) (v : TangentSpace (model I) (σ.toTotal z)) :
    ∃ u, mfderiv (model I) (model I) σ.toTotal z u = v :=
  ((σ.isLocalDiffeomorph_toTotal z).mfderivToContinuousLinearEquiv (by simp)).surjective v

/-- On the section at one, the connection is the negative of the twist times the velocity. -/
theorem connection_section (x w : Space) :
    σ.connection (σ.toTotal (x, 1))
        (mfderiv (𝓡 4) (model I) (fun y : Space => σ.toTotal (y, 1)) x w) =
      -(twistAngle x w) • σ.velocity := by
  set L : Space →L[ℝ] ℝ := -(x 0 • EuclideanSpace.proj 1 + x 2 • EuclideanSpace.proj 3)
  have hL : ∀ v, L v = -twistAngle x v := fun v => rfl
  have hi : MDifferentiableAt (𝓡 4) (model I) (fun y : Space => ((y, 1) : Cover G)) x :=
    (contMDiff_id.prodMk contMDiff_const).mdifferentiableAt one_ne_zero
  refine (congrArg (σ.connection _) (mfderiv_comp_apply (g := σ.toTotal) x
    (σ.isLocalDiffeomorph_toTotal.contMDiff.mdifferentiableAt (by simp)) hi w)).trans ?_
  refine (σ.connection_toTotal (x, 1) _).trans ?_
  refine (mfderiv_comp_apply (g := σ.frame (x, 1)) x
    ((σ.contMDiff_frame_right _).mdifferentiableAt (by simp)) hi w).symm.trans ?_
  rw [show σ.frame (x, 1) ∘ (fun y : Space => ((y, 1) : Cover G)) =
    σ.toFun ∘ fun y => L (y - x) from funext fun y => by simp [frame, hL]]
  have hφ : HasFDerivAt (fun y : Space => L (y - x)) L x :=
    (L.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x)).congr_fderiv L.comp_id
  refine (mfderiv_comp_apply_of_eq (g := σ.toFun) x
    (σ.contMDiff.mdifferentiableAt (by simp)) hφ.differentiableAt.mdifferentiableAt
    (show L (x - x) = 0 by simp) w).trans ?_
  rw [mfderiv_eq_fderiv, hφ.fderiv]
  show mfderiv 𝓘(ℝ, ℝ) I σ.toFun 0 (L w) = _
  have e : L w = (-twistAngle x w) • (1 : ℝ) := by rw [hL, smul_eq_mul, mul_one]
  exact (congrArg (mfderiv 𝓘(ℝ, ℝ) I σ.toFun 0) e).trans (map_smul _ _ _)

variable [IsTopologicalGroup G]

/-- The action is continuous. -/
theorem continuous_turnBy : Continuous fun y : G × σ.Total => σ.turnBy y.1 y.2 := by
  refine ((IsOpenQuotientMap.id.prodMap ⟨σ.toTotal_surjective, σ.continuous_toTotal,
    σ.isOpenMap_toTotal⟩).isQuotientMap.continuous_iff).2
      ?_
  exact σ.continuous_toTotal.comp ((continuous_fst.comp continuous_snd).prodMk
    ((continuous_snd.comp continuous_snd).mul continuous_fst))

/-- The bundle of a loop on the four-torus. -/
abbrev bundle : PrincipalBundle.{0} G (FlatTorus 4) where
  E := σ.Total
  continuousSMul := ⟨σ.continuous_turnBy.comp
    ((continuous_unop.comp continuous_fst).prodMk continuous_snd)⟩
  proj := σ.toTorus
  proj_smul a p := by
    obtain ⟨z, rfl⟩ := σ.toTotal_surjective p
    rfl
  exists_trivialization b := by
    obtain ⟨e, hb, he, -⟩ := σ.exists_trivialization b
    exact ⟨e, hb, he⟩

/-- The bundle is smooth. -/
theorem isSmooth : σ.bundle.IsSmooth (𝓡 4) I (model I) where
  contMDiff_proj p := by
    obtain ⟨z, rfl⟩ := σ.toTotal_surjective p
    exact σ.contMDiffAt_of_comp_toTotal ((FlatTorus.contMDiff_proj ∞).comp contMDiff_fst z)
  exists_trivialization := σ.exists_trivialization
  contMDiff_smul := by
    rintro ⟨p, a⟩
    obtain ⟨z, rfl⟩ := σ.toTotal_surjective p
    have hd := σ.isLocalDiffeomorph_toTotal z
    have hinv : ContMDiffAt ((model I).prod I) (model I) ∞
        (fun x : σ.Total × G => hd.localInverse x.1) (σ.toTotal z, a) :=
      ContMDiffAt.comp (f := fun x : σ.Total × G => x.1) (σ.toTotal z, a)
        (hd.contmdiffOn_localInverse.contMDiffAt
          (hd.localInverse_open_source.mem_nhds hd.localInverse_mem_source)) contMDiffAt_fst
    refine ((σ.isLocalDiffeomorph_toTotal.contMDiff _).comp (σ.toTotal z, a)
      ((contMDiffAt_fst.comp (σ.toTotal z, a) hinv).prodMk
        ((contMDiffAt_snd.comp (σ.toTotal z, a) hinv).mul contMDiffAt_snd))).congr_of_eventuallyEq
          ?_
    filter_upwards [continuousAt_fst.eventually hd.localInverse_eventuallyEq_right] with x hx
    exact congrArg (σ.turnBy x.2) hx.symm

/-- The connection is one. -/
theorem isConnection : σ.bundle.IsConnection I (model I) σ.isSmooth σ.connection where
  contMDiff := by
    rintro ⟨p, v⟩
    obtain ⟨z, rfl⟩ := σ.toTotal_surjective p
    have hd := σ.isLocalDiffeomorph_toTotal z
    have hT := (hd.contmdiffOn_localInverse.contMDiffOn_tangentMapWithin (m := ∞) le_rfl
      hd.localInverse_open_source.uniqueMDiffOn)
    have hsrc : hd.localInverse.source ∈ 𝓝 (σ.toTotal z) :=
      hd.localInverse_open_source.mem_nhds hd.localInverse_mem_source
    have hpre : TotalSpace.proj ⁻¹' hd.localInverse.source ∈
        𝓝 (⟨σ.toTotal z, v⟩ : TangentBundle (model I) σ.Total) :=
      (FiberBundle.continuous_proj _ _).continuousAt.preimage_mem_nhds hsrc
    refine ((σ.contMDiff_coverForm _).comp (⟨σ.toTotal z, v⟩ : TangentBundle (model I) σ.Total)
      (hT.contMDiffAt hpre)).congr_of_eventuallyEq ?_
    filter_upwards [hpre, (FiberBundle.continuous_proj _ _).continuousAt.eventually
      (hd.localInverse_eventuallyEq_right.eventually_nhds)] with w hw hw'
    show @id E (σ.connection w.1 w.2) =
      @id E (σ.coverForm (hd.localInverse w.1)
        (mfderivWithin (model I) (model I) hd.localInverse hd.localInverse.source w.1 w.2))
    rw [mfderivWithin_of_mem_nhds (hd.localInverse_open_source.mem_nhds hw),
      ← σ.connection_toTotal (hd.localInverse w.1)]
    have hm : MDifferentiableAt (model I) (model I) hd.localInverse w.1 :=
      (hd.contmdiffOn_localInverse.contMDiffAt
        (hd.localInverse_open_source.mem_nhds hw)).mdifferentiableAt (by simp)
    have hc : mfderiv (model I) (model I) σ.toTotal (hd.localInverse w.1)
        (mfderiv (model I) (model I) hd.localInverse w.1 w.2) = w.2 := by
      refine (mfderiv_comp_apply (g := σ.toTotal) w.1
        (σ.isLocalDiffeomorph_toTotal.contMDiff.mdifferentiableAt (by simp)) hm w.2).symm.trans ?_
      rw [Filter.EventuallyEq.mfderiv_eq (I := model I) (I' := model I) hw', mfderiv_id]
      rfl
    exact congrArg (@id E) (PrincipalBundle.form_apply_congr
      (Q := σ.bundle) σ.connection hw'.self_of_nhds.symm w.2 |>.trans (congrArg _ hc.symm))
  equivariant g p v := by
    obtain ⟨z, rfl⟩ := σ.toTotal_surjective p
    obtain ⟨u, rfl⟩ := σ.exists_mfderiv_toTotal_eq z v
    set R : Cover G → Cover G := fun y => (y.1, y.2 * g)
    have hR : MDifferentiableAt (model I) (model I) R z :=
      (contMDiff_fst.prodMk (contMDiff_snd.mul contMDiff_const)).mdifferentiableAt one_ne_zero
    have hc : MDifferentiableAt I I (fun a : G => g⁻¹ * a * g⁻¹⁻¹) 1 :=
      ((contMDiff_const.mul contMDiff_id).mul contMDiff_const).mdifferentiableAt
        (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have hT : MDifferentiableAt (model I) (model I) (fun q : σ.Total => op g • q) (σ.toTotal z) :=
      ((σ.isSmooth.contMDiff_smul _).comp (σ.toTotal z)
        (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt (by simp)
    have h : mfderiv (model I) (model I) (fun q : σ.Total => op g • q) (σ.toTotal z)
          (mfderiv (model I) (model I) σ.toTotal z u) =
        mfderiv (model I) (model I) σ.toTotal (R z) (mfderiv (model I) (model I) R z u) :=
      (mfderiv_comp_apply (g := fun q : σ.Total => op g • q) z hT
        (σ.isLocalDiffeomorph_toTotal.contMDiff.mdifferentiableAt (by simp)) u).symm.trans
        (mfderiv_comp_apply (g := σ.toTotal) z
          (σ.isLocalDiffeomorph_toTotal.contMDiff.mdifferentiableAt (by simp)) hR u)
    refine (congrArg (σ.connection (σ.toTotal (R z))) h).trans ?_
    rw [connection_toTotal, connection_toTotal]
    exact σ.coverForm_comp hR hc (fun y => by simp [frame, R, mul_assoc]) u
  vertical p ξ := by
    obtain ⟨z, rfl⟩ := σ.toTotal_surjective p
    set o : G → Cover G := fun a => (z.1, z.2 * a)
    have ho : MDifferentiableAt I (model I) o 1 :=
      (contMDiff_const.prodMk (contMDiff_const.mul contMDiff_id)).mdifferentiableAt one_ne_zero
    have h1 : mfderiv I (model I) (fun a : G => op a • σ.toTotal z) 1 ξ =
        mfderiv (model I) (model I) σ.toTotal (o 1) (mfderiv I (model I) o 1 ξ) :=
      mfderiv_comp_apply (g := σ.toTotal) 1
        (σ.isLocalDiffeomorph_toTotal.contMDiff.mdifferentiableAt (by simp)) ho ξ
    have hz : o 1 = z := Prod.ext rfl (mul_one z.2)
    refine (congrArg (σ.connection (σ.toTotal z)) h1).trans ?_
    rw [hz, connection_toTotal]
    refine (mfderiv_comp_apply_of_eq (g := σ.frame z) 1
      ((σ.contMDiff_frame_right z).mdifferentiableAt (by simp)) ho hz ξ).symm.trans ?_
    rw [show σ.frame z ∘ o = id from funext fun a => by simp [frame, o, twistAngle, σ.map_zero],
      mfderiv_id]
    rfl

end ChernSimons.FormUnique.Loop
