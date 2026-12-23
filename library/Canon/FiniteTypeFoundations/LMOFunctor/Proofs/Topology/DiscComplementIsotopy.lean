/-
Homeomorphisms of a disc complement that fix the fundamental group are isotopic to the identity.
-/
import Canon.Bridge.Proofs.Surface.DehnNielsenBaer.Inner
import Canon.Bridge.Proofs.Surface.ToHomeoMod
import Canon.Bridge.Proofs.Surface.HomeoComparison
import Canon.Lemmas.FiniteTypeFoundations.MoritaCore.BasePointTrack
import Canon.Casson.Morita.Proofs.Core.Dnb.DiscFamilies
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.DiscSqueeze
import Canon.Lemmas.Manifold.StructuredTorus
import Canon.Lemmas.Surface.DiscFilling
import Canon.Lemmas.Surface.OneBoundaryType
import Canon.Lemmas.Surface.PointPush.CentreTrivial
import Canon.Lemmas.Surface.PointPush.Torus
import Canon.Lemmas.Surface.SurfaceGroupCentre
import Canon.Lemmas.Surface.TorusType

/-!
# Dehn–Nielsen–Baer rel a disc

A homeomorphism of a closed surface of positive genus that fixes a disc pointwise and acts
trivially on the fundamental group of the complement of the disc is isotopic to the identity rel
the disc.

Route: it is smoothed rel the disc, is isotopic to the identity by Baer's theorem, the track of
the centre is removed, and the isotopy is straightened about the centre up to whole turns, which
would act as powers of the conjugation by the boundary word.

## Main results

* `FiniteTypeFoundations.exists_isotopy_rel_disc`
-/

open Set Function Metric Filter Topology
open scoped Manifold ContDiff Real unitInterval
open FundamentalGroup

noncomputable section

namespace FiniteTypeFoundations

section General

variable {Y : Type*} [TopologicalSpace Y]

/-- A homotopy fixing the base point does not change the induced map. -/
theorem mapOfEq_eq_of_homotopy_fixing {x : Y} {k₀ k : C(Y, Y)} (H : k₀.Homotopy k)
    (hH : ∀ t, H (t, x) = x) (hk₀ : k₀ x = x) (hk : k x = x) (a : FundamentalGroup Y x) :
    mapOfEq k₀ hk₀ a = mapOfEq k hk a := by
  have key : ∀ (z : Y) (h : k₀ x = z), fundamentalGroupMulEquivOfPath ((Path.refl z).cast h rfl)
      (FundamentalGroup.map k₀ x a) = mapOfEq k₀ h a := by
    rintro z rfl
    rw [mapOfEq_rfl_apply]
    exact fundamentalGroupMulEquivOfPath_refl _
  rw [MoritaCore.mapOfEq_eq_track H hk ((Path.refl x).cast hk₀ rfl) (fun t => (hH t).symm), key]

/-- A change of base point along a fixed path carries trivial actions to trivial actions. -/
theorem mapOfEq_eq_id_of_fixed_path {x y : Y} (k : C(Y, Y)) (hx : k x = x) (hy : k y = y)
    (p : Path x y) (hp : ∀ t, k (p t) = p t) (h : ∀ a, mapOfEq k hx a = a)
    (a : FundamentalGroup Y y) : mapOfEq k hy a = a := by
  obtain ⟨b, rfl⟩ := (fundamentalGroupMulEquivOfPath p).surjective a
  rw [← MoritaCore.mapOfEq_mulEquivOfPath k hx hy p hp, h]

omit [TopologicalSpace Y] in
/-- A bijection fixing a set keeps its complement. -/
theorem apply_notMem_of_fixed {f : Y → Y} (hf : Injective f) {D : Set Y} (hfix : ∀ y ∈ D, f y = y)
    {y : Y} (hy : y ∉ D) : f y ∉ D := fun h => hy (by rwa [hf (hfix _ h)] at h)

end General

section Family

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]

omit [T2Space X] [CompactSpace X] in
/-- A diffeomorphism isotopic to the identity preserves the orientation. -/
theorem mem_diffeoGroup_of_homeoGroup (o : Manifold.Orientation (𝓡 2) X) (Φ : X ≃ₘ⟮𝓡 2, 𝓡 2⟯ X)
    (h : Φ.toHomeomorph ∈ Surface.homeoGroup o (∅ : Set X)) :
    Φ.toHomeomorph ∈ Surface.diffeoGroup o (∅ : Set X) :=
  have ht := (o.homeomorphPreserves_toOther_iff o Φ.toHomeomorph).2 h.1
  have hp : o.Preserves o Φ := (o.preserves_toOther_iff o Φ).1 fun x =>
    ht.preservesOrientation (Φ.mdifferentiable (by simp) x)
      (Φ.mfderivToContinuousLinearEquiv (by simp) x).bijective
  ⟨⟨⟨Φ.contMDiff, Φ.symm.contMDiff, hp⟩, h.2.1⟩, h.2.2⟩

omit [CompactSpace X] in
/-- The stages of a smooth family of diffeomorphisms starting at the identity preserve the
orientation. -/
theorem mem_diffeoGroup_of_family (o : Manifold.Orientation (𝓡 2) X) {F : ℝ → X ≃ₜ X}
    (hF : ∀ t, ContMDiff (𝓡 2) (𝓡 2) ∞ (F t) ∧ ContMDiff (𝓡 2) (𝓡 2) ∞ (F t).symm)
    (hFc : Continuous fun q : ℝ × X => F q.1 q.2) (hF0 : F 0 = 1) (t : ℝ) :
    F t ∈ Surface.diffeoGroup o (∅ : Set X) := by
  have h := Manifold.Orientation.homeomorphPreserves_of_family (o := o)
    (F := fun s : I => F ((s : ℝ) * t))
    (hFc.comp (((continuous_subtype_val.comp continuous_fst).mul continuous_const).prodMk
      continuous_snd)) (by simpa using hF0)
  simp only [Icc.coe_one, one_mul] at h
  exact mem_diffeoGroup_of_homeoGroup o
    { toEquiv := (F t).toEquiv, contMDiff_toFun := (hF t).1, contMDiff_invFun := (hF t).2 }
    (Surface.mem_homeoGroup_empty h)

omit [CompactSpace X] in
/-- A homeomorphism isotopic to the identity which is a diffeomorphism is smoothly isotopic to
it, on a closed oriented surface of positive genus. -/
theorem exists_smooth_isotopy {g : ℕ} (Sg : Surface.ClosedOriented X g) (hg : 1 ≤ g)
    (Φ : X ≃ₘ⟮𝓡 2, 𝓡 2⟯ X) (h : Homeomorph.IsotopicThrough ⊤ Φ.toHomeomorph 1) :
    ∃ G : ℝ → X ≃ₜ X, (∀ t, G t ∈ Surface.diffeoGroup Sg.orientation (∅ : Set X)) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun q : ℝ × X => G q.1 q.2) ∧ G 0 = 1 ∧
      G 1 = Φ.toHomeomorph := by
  have hh := Surface.isotopicThrough_homeoGroup_of_top (o := Sg.orientation) h
  have hmem : Φ.toHomeomorph ∈ Surface.homeoGroup Sg.orientation (∅ : Set X) := by
    obtain ⟨K, hK0, -, hK⟩ := Homeomorph.isotopicThrough_iff.1 hh
    obtain ⟨k, hk, hk0⟩ := hK 0
    rwa [show k = Φ.toHomeomorph from Homeomorph.ext fun y => (hk0 y).trans (hK0 y)] at hk
  have hd := mem_diffeoGroup_of_homeoGroup Sg.orientation Φ hmem
  have hmk : (QuotientGroup.mk ⟨Φ.toHomeomorph, hd⟩ :
      Surface.Mod Sg.orientation (∅ : Set X)) = 1 := by
    refine (Sg.bijective_toHomeoMod hg).1 ?_
    rw [map_one, ← QuotientGroup.mk_one]
    exact Surface.HomeoMod.mk_eq_mk_iff.2 hh
  exact (Surface.Mod.mk_eq_mk_iff.1 hmk).symm

/-- **The track of a point is removed**: a diffeomorphism fixing `p`, smoothly isotopic to the
identity and acting trivially on the fundamental group at `p`, is isotopic to the identity through
diffeomorphisms fixing `p`. -/
theorem exists_isotopy_fixing_point {g : ℕ} (Sg : Surface.ClosedOriented X g) (hg : 1 ≤ g)
    {G : ℝ → X ≃ₜ X} (hG : ∀ t, G t ∈ Surface.diffeoGroup Sg.orientation (∅ : Set X))
    (hGs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun q : ℝ × X => G q.1 q.2) (hG0 : G 0 = 1)
    {p : X} (hp : G 1 p = p) (hπ : ∀ a, mapOfEq (G 1 : C(X, X)) hp a = a) :
    ∃ M : ℝ → X ≃ₜ X, (∀ t, M t ∈ Surface.diffeoGroup Sg.orientation (∅ : Set X)) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun q : ℝ × X => M q.1 q.2) ∧ M 0 = 1 ∧
      (∀ t, M t p = p) ∧ M 1 = G 1 := by
  have := Sg.isOfType.connectedSpace
  rcases Nat.lt_or_ge 1 g with h2 | h1
  · let H : (ContinuousMap.id X).Homotopy (G 1 : C(X, X)) :=
      { toFun := fun z => G z.1 z.2
        continuous_toFun := hGs.continuous.comp
          ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
        map_zero_left := fun x => by simp [hG0]
        map_one_left := fun x => by simp }
    let τ : Path p p :=
      { toFun := fun t => H (t, p)
        continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
        source' := by simp
        target' := by simpa using hp }
    have hτ : fromPath (Path.Homotopic.Quotient.mk τ) = 1 := by
      rw [← Subgroup.mem_bot, ← Sg.isOfType.center_fundamentalGroup_eq_bot (by omega) p,
        Subgroup.mem_center_iff]
      intro a
      have h := (MoritaCore.mapOfEq_eq_conj_track H hp τ (fun _ => rfl) a).symm.trans (hπ a)
      rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul] at h
      exact h.symm
    obtain ⟨M, hM, hMs, hM0, hM1⟩ := (Surface.smoothIsotopicThrough_of_homotopic_tracks
      Sg.orientation p BoundarylessManifold.isInteriorPoint hG hGs hG0
      (F' := fun _ => 1) (fun _ => one_mem _) contMDiff_snd rfl
      (p := τ) (p' := Path.refl p) (fun _ => rfl) (fun _ => rfl)
      (Path.Homotopic.Quotient.exact hτ)).symm
    exact ⟨M, fun t => Surface.mem_diffeoGroup_empty_of_mem_singleton (hM t), hMs, hM0,
      fun t => (Surface.mem_diffeoGroup_singleton_iff.1 (hM t)).2, hM1⟩
  · obtain rfl : g = 1 := le_antisymm h1 hg
    obtain ⟨e₁⟩ := Sg.isOfType.nonempty_homeomorph_closedModel
    obtain ⟨e₂⟩ := Surface.isOfType_torus.nonempty_homeomorph_closedModel
    obtain ⟨Φ, -⟩ := Canon.exists_diffeomorph_areIsotopic
      ((e₁.trans e₂.symm).trans StructuredManifoldSite.Sanity.torusDiffeo.toHomeomorph.symm)
    set Ψ := Φ.trans StructuredManifoldSite.Sanity.torusDiffeo with hΨ
    -- the translation bringing the track back
    let c : ℝ → Circle × Circle := fun t => Ψ p * (Ψ (G t p))⁻¹
    let L : ℝ → X ≃ₜ X := fun t =>
      (Ψ.toHomeomorph.trans (Homeomorph.mulLeft (c t))).trans Ψ.toHomeomorph.symm
    have hLapp : ∀ t y, L t y = Ψ.symm (c t * Ψ y) := fun _ _ => rfl
    let M : ℝ → X ≃ₜ X := fun t => L t * G t
    have hcs : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) ∞ c :=
      contMDiff_const.mul ((Ψ.contMDiff.comp
        (hGs.comp (contMDiff_id.prodMk contMDiff_const))).inv)
    have hMs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun q : ℝ × X => M q.1 q.2 :=
      Ψ.symm.contMDiff.comp ((hcs.comp contMDiff_fst).mul (Ψ.contMDiff.comp hGs))
    have hc0 : c 0 = 1 := by simp [c, hG0]
    have hM0 : M 0 = 1 := Homeomorph.ext fun y => by
      show L 0 (G 0 y) = y
      rw [hLapp, hc0, one_mul, Ψ.symm_apply_apply, hG0]; rfl
    refine ⟨M, fun t => mem_diffeoGroup_of_family Sg.orientation (fun s => ⟨?_, ?_⟩)
      hMs.continuous hM0 t, hMs, hM0, fun t => ?_, Homeomorph.ext fun y => ?_⟩
    · exact Ψ.symm.contMDiff.comp ((contMDiff_mul_left).comp (Ψ.contMDiff.comp
        (Surface.contMDiff_of_mem_diffeoGroup (hG s))))
    · have h : ∀ y, (M s).symm y = (G s).symm (Ψ.symm ((c s)⁻¹ * Ψ y)) := fun y => by
        rw [Homeomorph.symm_apply_eq]
        show y = L s (G s ((G s).symm _))
        rw [(G s).apply_symm_apply, hLapp, Ψ.apply_symm_apply, mul_inv_cancel_left,
          Ψ.symm_apply_apply]
      rw [show ((M s).symm : X → X) = _ from funext h]
      exact (Surface.contMDiff_symm_of_mem_diffeoGroup (hG s)).comp
        (Ψ.symm.contMDiff.comp (contMDiff_mul_left.comp Ψ.contMDiff))
    · show L t (G t p) = p
      rw [hLapp]
      simp [c]
    · show L 1 (G 1 y) = G 1 y
      rw [hLapp]
      simp [c, hp]

end Family

open Canon.HandlebodyProfile (Surface)

variable {g : ℕ} {e : ℂ → Surface g}

/-- **Dehn–Nielsen–Baer rel a disc.**  A homeomorphism of the closed surface of positive genus
fixing a smooth closed disc pointwise and acting trivially on the fundamental group of the
complement of the open disc is isotopic to the identity by an isotopy fixing the closed disc. -/
theorem exists_isotopy_rel_disc (hg : 1 ≤ g) (he : Injective e)
    (hsm : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ e)
    (hbij : ∀ z, Bijective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) e z)) (heo : IsOpenEmbedding e)
    (φ : Surface g ≃ₜ Surface g) (hφ : ∀ z ∈ closedBall (0 : ℂ) 1, φ (e z) = e z)
    (x₀ : ↥(e '' ball 0 1)ᶜ) (hx₀ : (x₀ : Surface g) = e 1)
    (k : C(↥(e '' ball 0 1)ᶜ, ↥(e '' ball 0 1)ᶜ)) (hk : ∀ y, (k y : Surface g) = φ y)
    (hkx : k x₀ = x₀) (hπ : ∀ a, mapOfEq k hkx a = a) :
    ∃ W : C(I × Surface g, Surface g), (∀ y, W (0, y) = y) ∧ (∀ y, W (1, y) = φ y) ∧
      (∀ s, Bijective fun y => W (s, y)) ∧
      ∀ s, ∀ z ∈ closedBall (0 : ℂ) 1, W (s, e z) = e z := by
  let Sg : Surface.ClosedOriented (Surface g) g :=
    ⟨Manifold.Orientation.ofOther (Canon.StandardCollar.orientation g),
      Surface.isOfType_of_homeomorph_standard
        (Surface.nonempty_homeomorph_closedModel_standard g).some⟩
  have := Sg.isOfType.t2Space
  have := Sg.isOfType.compactSpace
  have := Sg.isOfType.connectedSpace
  obtain ⟨F, W₁, hF, hW0, hW1, hWb, hWfix⟩ := exists_diffeomorph_fixing_disc heo φ hφ
  have h1 : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have hWK : ∀ s, ∀ y : ↥(e '' ball 0 1)ᶜ, W₁ (s, y) ∈ (e '' ball 0 1)ᶜ := fun s y =>
    apply_notMem_of_fixed (f := fun x => W₁ (s, x)) (hWb s).1
      (fun x hx => by obtain ⟨z, hz, rfl⟩ := hx; exact hWfix s z (ball_subset_closedBall hz)) y.2
  let WK : C(I × ↥(e '' ball 0 1)ᶜ, ↥(e '' ball 0 1)ᶜ) := ⟨fun q => ⟨W₁ (q.1, q.2), hWK q.1 q.2⟩, by fun_prop⟩
  let FK : C(↥(e '' ball 0 1)ᶜ, ↥(e '' ball 0 1)ᶜ) := ⟨fun y => WK (1, y), by fun_prop⟩
  have hWx : ∀ s, WK (s, x₀) = x₀ := fun s => Subtype.ext <| by
    show W₁ (s, (x₀ : Surface g)) = x₀
    rw [hx₀, hWfix s 1 h1]
  let HK : k.Homotopy FK :=
    { toContinuousMap := WK
      map_zero_left := fun y => Subtype.ext ((hW0 _).trans (hk y).symm)
      map_one_left := fun y => rfl }
  have hπF : ∀ a, mapOfEq FK (hWx 1) a = a := fun a =>
    (mapOfEq_eq_of_homotopy_fixing HK hWx hkx (hWx 1) a).symm.trans (hπ a)
  have hFK : ∀ y : ↥(e '' ball 0 1)ᶜ, (FK y : Surface g) = F y := fun y => hW1 _
  -- the complement is a surface of type `(g, 1, 0)` with circle `c`
  let eD : EuclideanSpace ℝ (Fin 2) → Surface g := fun v =>
    e (Complex.orthonormalBasisOneI.repr.symm v)
  obtain ⟨d⟩ := Surface.nonempty_homeomorph_closedModel_standard g
  have heD : IsOpenEmbedding eD :=
    heo.comp Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.isOpenEmbedding
  have hball : eD '' ball 0 1 = e '' ball 0 1 := by
    rw [show eD = e ∘ Complex.orthonormalBasisOneI.repr.symm from rfl, image_comp,
      LinearIsometryEquiv.image_ball, map_zero]
  have hcompl : ((⋃ _j : Fin 1, eD '' ball 0 1) ∪ (∅ : Set (Surface g)))ᶜ = (e '' ball 0 1)ᶜ := by
    rw [iUnion_const, union_empty, hball]
  have hK : Surface.IsOfType ↥(e '' ball 0 1)ᶜ g 1 0 := by
    refine ⟨fun _ => d ∘ eD, ∅, fun _ => d.isOpenEmbedding.comp heD,
      fun i j hij => absurd (Subsingleton.elim i j) hij, fun _ => by simp, rfl, ⟨?_⟩⟩
    refine (d.image (e '' ball 0 1)ᶜ).trans (Homeomorph.setCongr ?_)
    rw [Finset.coe_empty, iUnion_const, union_empty, image_compl_eq d.bijective, image_comp, hball]
  have := hK.pathConnectedSpace
  let c : C(Circle, ↥(e '' ball 0 1)ᶜ) := ⟨fun u => ⟨e u, fun ⟨z, hz, h⟩ => by
    rw [he h, mem_ball_zero_iff, Circle.norm_coe] at hz; exact lt_irrefl _ hz⟩,
    (hsm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hc1 : c 1 = x₀ := Subtype.ext <| by
    show e ((1 : Circle) : ℂ) = (x₀ : Surface g)
    rw [hx₀, Circle.coe_one]
  subst hc1
  have hci : Injective c := fun u v h => Subtype.ext (he (congrArg Subtype.val h))
  obtain ⟨E, hE⟩ := hK.exists_mulEquiv_circleClass c hci fun u => by
    have hM : ∀ x : Surface g, Surface.IsPlanarAt x := fun x =>
      (Surface.isPlanarAt_homeomorph_iff d).1 (Surface.StandardModel.exists_chart g (d x))
    have h := Surface.not_isPlanarAt_compl_discs_iff (fun _ : Fin 1 => eD) (∅ : Set (Surface g)) hM
      (fun _ => heD.continuous) finite_empty (Homeomorph.setCongr hcompl.symm (c u))
    refine fun hpl => h.2 ?_ ((Surface.isPlanarAt_homeomorph_iff _).2 hpl)
    exact mem_iUnion.2 ⟨0, Complex.orthonormalBasisOneI.repr (u : ℂ),
      mem_sphere_zero_iff_norm.2 ((LinearIsometryEquiv.norm_map _ _).trans u.norm_coe),
      congrArg e (Complex.orthonormalBasisOneI.repr.symm_apply_apply _)⟩
  -- trivial action at the centre
  set ι : C(↥(e '' ball 0 1)ᶜ, Surface g) := ⟨Subtype.val, continuous_subtype_val⟩
  have hsurj : Surjective (FundamentalGroup.map ι (c 1)) := by
    have hrange : range ι = (eD '' ball 0 1)ᶜ := by
      rw [hball]
      exact Subtype.range_coe
    obtain ⟨hkill, hfill⟩ := Surface.existsUnique_monoidHom_of_compl_disc eD heD ι
      IsEmbedding.subtypeVal hrange c (fun u => by
        show e (u : ℂ) = e _
        rw [MoritaCore.circlePlane_eq_repr, LinearIsometryEquiv.symm_apply_apply])
      (circleLoop c) (fun _ => rfl)
    set f := FundamentalGroup.map ι (c 1)
    obtain ⟨Ψ, hΨ, -⟩ := hfill f.rangeRestrict (Subtype.ext hkill)
    obtain ⟨Φ, -, huniq⟩ := hfill f hkill
    intro a
    have h := (huniq (f.range.subtype.comp Ψ) (MonoidHom.ext fun z => by
      have := congrArg (f.range.subtype) (DFunLike.congr_fun hΨ z)
      simpa using this)).trans (huniq (MonoidHom.id _) (MonoidHom.id_comp _)).symm
    obtain ⟨w, hw⟩ := (Ψ a).2
    exact ⟨w, hw.trans (DFunLike.congr_fun h a)⟩
  have hFe : ∀ z ∈ closedBall (0 : ℂ) (9 / 8), F (e z) = e z := hF
  have hF1 : (F.toHomeomorph : C(Surface g, Surface g)) (ι (c 1)) = ι (c 1) := by
    show F (e ((1 : Circle) : ℂ)) = e ((1 : Circle) : ℂ)
    exact hFe _ (by simp; norm_num)
  have hfix : ∀ a, mapOfEq (F.toHomeomorph : C(Surface g, Surface g)) hF1 a = a := fun a => by
    obtain ⟨w, rfl⟩ := hsurj a
    rw [← mapOfEq_rfl_apply, ← MonoidHom.comp_apply,
      mapOfEq_comp ι (F.toHomeomorph : C(Surface g, Surface g)) rfl hF1 hF1,
      MoritaCore.mapOfEq_congr (ha := hF1) (hb := congrArg ι (hWx 1))
        (show (F.toHomeomorph : C(Surface g, Surface g)).comp ι = ι.comp FK from
          ContinuousMap.ext fun y => (hFK y).symm),
      ← mapOfEq_comp FK ι (hWx 1) rfl, MonoidHom.comp_apply, hπF]
  have hFp : (F.toHomeomorph : C(Surface g, Surface g)) (e 0) = e 0 := hFe 0 (by simp; norm_num)
  let q : Path (ι (c 1)) (e 0) :=
    { toFun := fun t => e ((1 - (t : ℝ) : ℝ) : ℂ)
      continuous_toFun := hsm.continuous.comp (by fun_prop)
      source' := by
        show e _ = e ((1 : Circle) : ℂ)
        simp
      target' := by simp }
  have hπp : ∀ a, mapOfEq (F.toHomeomorph : C(Surface g, Surface g)) hFp a = a := fun a =>
    mapOfEq_eq_id_of_fixed_path _ hF1 hFp q (fun t => hFe _ (by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith [t.2.2])]
      linarith [t.2.1])) hfix a
  have htop : Homeomorph.IsotopicThrough ⊤ F.toHomeomorph 1 :=
    Sg.isOfType.isotopicThrough_one_of_conj hg F.toHomeomorph ((Path.refl (e 0)).cast hFp rfl) 1
      fun a => by
        rw [map_one, MulAut.one_apply]
        refine Eq.trans ?_ (hπp a)
        have key : ∀ (z : Surface g) (h : (F.toHomeomorph : C(Surface g, Surface g)) (e 0) = z),
            fundamentalGroupMulEquivOfPath ((Path.refl z).cast h rfl)
              (FundamentalGroup.map (F.toHomeomorph : C(Surface g, Surface g)) (e 0) a) =
              mapOfEq (F.toHomeomorph : C(Surface g, Surface g)) h a := by
          rintro z rfl
          rw [mapOfEq_rfl_apply]
          exact fundamentalGroupMulEquivOfPath_refl _
        exact key _ hFp
  obtain ⟨G, hG, hGs, hG0, hG1⟩ := exists_smooth_isotopy Sg hg F htop
  have hGp : G 1 (e 0) = e 0 := by rw [hG1]; exact hFp
  obtain ⟨M₀, hM₀, hM₀s, hM₀0, hM₀p, hM₀1⟩ := exists_isotopy_fixing_point Sg hg hG hGs hG0 hGp
    fun a => (MoritaCore.mapOfEq_congr (by rw [hG1]) hGp hFp a).trans (hπp a)
  -- straightened about the centre
  obtain ⟨M, hM, hMs, hM0, ⟨ε, hε, hMε⟩, m, hMT⟩ := MoritaCore.exists_turned_isotopy
    (o' := Sg.orientation) he hsm hbij hM₀ hM₀s hM₀0 hM₀p (r := 9 / 8) (by norm_num)
    fun z hz => by rw [hM₀1, hG1]; exact hFe z (ball_subset_closedBall hz)
  obtain ⟨Ψf, hΨf, hΨs, -, -, hΨo, r, a, hr, -, hΨe⟩ := MoritaCore.exists_discScale Sg.orientation
    he hsm hbij (lt_min hε (show (0 : ℝ) < 1 / 3 by norm_num)) (show (1 : ℝ) < 9 / 8 by norm_num)
  set Ψ := Ψf 1
  obtain ⟨R, hR, hRs, hRe, hRo, hR0⟩ := MoritaCore.exists_turns Sg.orientation he hsm hbij
    (φ := fun t : ℝ => 2 * π * m * t) (contDiff_const.mul contDiff_id)
  have hT : M 1 = R 1 * G 1 := hM₀1 ▸ hMT (R 1) (fun z => by rw [hRe]; simp) (hRo 1)
  have hΨF : F.toHomeomorph * Ψ = Ψ * F.toHomeomorph := Homeomorph.ext fun y => by
    show F (Ψ y) = Ψ (F y)
    by_cases hy : y ∈ e '' ball 0 (9 / 8)
    · have hΨy : Ψ y ∈ e '' ball 0 (9 / 8) := by
        by_contra h
        exact h ((Ψ.injective (hΨo 1 _ h)).symm ▸ hy)
      obtain ⟨z, hz, hzy⟩ := hy
      obtain ⟨w, hw, hwy⟩ := hΨy
      rw [← hwy, hFe w (ball_subset_closedBall hw), hwy, ← hzy,
        hFe z (ball_subset_closedBall hz)]
    · have hFy : F y ∉ e '' ball 0 (9 / 8) := apply_notMem_of_fixed F.injective
        (fun x hx => by obtain ⟨z, hz, rfl⟩ := hx; exact hFe z (ball_subset_closedBall hz)) hy
      rw [hΨo 1 y hy, hΨo 1 _ hFy]
  -- the two conjugated families
  let N : ℝ → Surface g ≃ₜ Surface g := fun t => Ψ⁻¹ * M t * Ψ
  let R' : ℝ → Surface g ≃ₜ Surface g := fun t => Ψ⁻¹ * R t * Ψ
  have hΨsc : Continuous (Ψ.symm : Surface g → Surface g) := Ψ.symm.continuous
  have hNc : Continuous fun q : ℝ × Surface g => N q.1 q.2 :=
    hΨsc.comp (hMs.continuous.comp (continuous_fst.prodMk (Ψ.continuous.comp continuous_snd)))
  have hR'c : Continuous fun q : ℝ × Surface g => R' q.1 q.2 :=
    hΨsc.comp (hRs.continuous.comp (continuous_fst.prodMk (Ψ.continuous.comp continuous_snd)))
  have hNe : ∀ t, ∀ z ∈ closedBall (0 : ℂ) 1, N t (e z) = e z := fun t z hz => by
    have hz' : z ∈ ball (0 : ℂ) r := closedBall_subset_ball hr hz
    show Ψ.symm (M t (Ψ (e z))) = e z
    rw [(hΨe z hz').1, hMε t _ (ball_subset_ball (min_le_left _ _) (hΨe z hz').2),
      ← (hΨe z hz').1, Ψ.symm_apply_apply]
  have hrot : ∀ t : ℝ, ∀ z ∈ closedBall (0 : ℂ) 1,
      R' t (e z) = e ((Circle.exp (2 * π * m * t) : ℂ) * z) := fun t z hz => by
    have hz' : z ∈ ball (0 : ℂ) r := closedBall_subset_ball hr hz
    have hz'' : (Circle.exp (2 * π * m * t) : ℂ) * z ∈ ball (0 : ℂ) r := by
      rwa [mem_ball_zero_iff, norm_mul, Circle.norm_coe, one_mul, ← mem_ball_zero_iff]
    show Ψ.symm (R t (Ψ (e z))) = _
    rw [(hΨe z hz').1, hRe, MoritaCore.radialTurn_turnCutoff _
      (lt_of_lt_of_le (mem_ball_zero_iff.1 (hΨe z hz').2) (min_le_right _ _)),
      Homeomorph.symm_apply_eq, (hΨe _ hz'').1, Circle.coe_exp]
    simp only [Complex.real_smul]
    exact congrArg _ (by ring)
  have hN1 : N 1 = R' 1 * F.toHomeomorph := by
    show Ψ⁻¹ * M 1 * Ψ = Ψ⁻¹ * R 1 * Ψ * F.toHomeomorph
    rw [hT, hG1, mul_assoc, mul_assoc, hΨF]
    simp only [mul_assoc]
  -- restricted to the complement
  have hmapsN : ∀ t, ∀ y : ↥(e '' ball 0 1)ᶜ, N t y ∈ (e '' ball 0 1)ᶜ := fun t y =>
    apply_notMem_of_fixed (f := N t) (N t).injective
      (fun x hx => by obtain ⟨z, hz, rfl⟩ := hx; exact hNe t z (ball_subset_closedBall hz)) y.2
  have hmapsR : ∀ t, ∀ y : ↥(e '' ball 0 1)ᶜ, R' t y ∈ (e '' ball 0 1)ᶜ := fun t y => by
    rintro ⟨z, hz, hzy⟩
    refine y.2 ⟨(Circle.exp (-(2 * π * m * t)) : ℂ) * z, ?_, ?_⟩
    · rwa [mem_ball_zero_iff, norm_mul, Circle.norm_coe, one_mul, ← mem_ball_zero_iff]
    · refine (R' t).injective ?_
      rw [hrot t _ (ball_subset_closedBall (by
        rwa [mem_ball_zero_iff, norm_mul, Circle.norm_coe, one_mul, ← mem_ball_zero_iff])),
        ← hzy, ← mul_assoc, ← Circle.coe_mul, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero,
        Circle.coe_one, one_mul]
  let NK : C(I × ↥(e '' ball 0 1)ᶜ, ↥(e '' ball 0 1)ᶜ) := ⟨fun p => ⟨N p.1 p.2, hmapsN p.1 p.2⟩,
    (hNc.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  let RK : C(I × ↥(e '' ball 0 1)ᶜ, ↥(e '' ball 0 1)ᶜ) := ⟨fun p => ⟨R' p.1 p.2, hmapsR p.1 p.2⟩,
    (hR'c.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  have hN0 : N 0 = 1 := by
    show Ψ⁻¹ * M 0 * Ψ = 1
    rw [hM0, mul_one, inv_mul_cancel]
  have hR'0 : R' 0 = 1 := by
    show Ψ⁻¹ * R 0 * Ψ = 1
    rw [hR0 0 (by simp), mul_one, inv_mul_cancel]
  have hNx : ∀ s, NK (s, c 1) = c 1 := fun s => Subtype.ext (hNe _ _ (by simp))
  have hRx : ∀ s : I, RK (s, c 1) = c (Circle.exp (2 * π * m * s)) := fun s =>
    Subtype.ext (show R' s (e ((1 : Circle) : ℂ)) = e _ by
      rw [hrot _ _ (by simp), Circle.coe_one, mul_one])
  let HN : (ContinuousMap.id ↥(e '' ball 0 1)ᶜ).Homotopy (NK.comp ⟨fun y => ((1 : I), y), by fun_prop⟩) :=
    { toContinuousMap := NK
      map_zero_left := fun y => Subtype.ext (show N 0 y = y by rw [hN0]; rfl)
      map_one_left := fun y => rfl }
  let T' : C(↥(e '' ball 0 1)ᶜ, ↥(e '' ball 0 1)ᶜ) := RK.comp ⟨fun y => ((1 : I), y), by fun_prop⟩
  let HR : (ContinuousMap.id ↥(e '' ball 0 1)ᶜ).Homotopy T' :=
    { toContinuousMap := RK
      map_zero_left := fun y => Subtype.ext (show R' 0 y = y by rw [hR'0]; rfl)
      map_one_left := fun y => rfl }
  have hT'x : T' (c 1) = c 1 := by
    show RK (1, c 1) = c 1
    rw [hRx, Icc.coe_one, mul_one, mul_comm _ (m : ℝ), Circle.exp_int_mul_two_pi]
  let τ : Path (c 1) (c 1) :=
    { toFun := fun t => RK (t, c 1)
      continuous_toFun := RK.continuous.comp (continuous_id.prodMk continuous_const)
      source' := by rw [hRx]; simp
      target' := hT'x }
  have hzero : m = 0 := by
    have hN' : (NK.comp ⟨fun y => ((1 : I), y), by fun_prop⟩) = T'.comp FK :=
      ContinuousMap.ext fun y => Subtype.ext (show N 1 y = R' 1 (FK y : Surface g) by
        rw [hN1, hFK]; rfl)
    have hid : ∀ a, mapOfEq T' hT'x a = a := fun a => by
      have h1 : (T'.comp FK) (c 1) = c 1 := (congrArg T' (hWx 1)).trans hT'x
      have h0 : (ContinuousMap.id ↥(e '' ball 0 1)ᶜ) (c 1) = c 1 := rfl
      have h2 := mapOfEq_eq_of_homotopy_fixing HN hNx h0 (by rw [hN']; exact h1) a
      rw [MoritaCore.mapOfEq_congr hN' _ h1, ← mapOfEq_comp FK T' (hWx 1) hT'x,
        MonoidHom.comp_apply, hπF] at h2
      exact h2.symm.trans ((mapOfEq_rfl_apply _ a).trans (map_id_apply _ a))
    have hτ : fromPath (Path.Homotopic.Quotient.mk τ) ∈ Subgroup.center _ :=
      Subgroup.mem_center_iff.2 fun a => by
        have h := (MoritaCore.mapOfEq_eq_conj_track HR hT'x τ (fun _ => rfl) a).symm.trans (hid a)
        rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul] at h
        exact h.symm
    rw [MoritaCore.fromPath_eq_zpow c rfl m τ (fun t => hRx t)] at hτ
    have hmem : Surface.surfaceRelator g ^ m ∈ Subgroup.center (FreeGroup (Fin g ⊕ Fin g)) :=
      Subgroup.mem_center_iff.2 fun x => by
        have h := congrArg E (Subgroup.mem_center_iff.1 hτ (E.symm x))
        rw [map_mul, map_mul, E.apply_symm_apply, map_zpow] at h
        convert h using 3 <;> exact hE.symm
    have : Nontrivial (Fin g ⊕ Fin g) := ⟨.inl ⟨0, hg⟩, .inr ⟨0, hg⟩, Sum.inl_ne_inr⟩
    rw [FreeGroup.center_eq_bot, Subgroup.mem_bot] at hmem
    exact (IsMulTorsionFree.zpow_eq_one_iff_right
      (Surface.surfaceRelator_ne_one (by omega))).1 hmem
  subst hzero
  have hR1 : R 1 = 1 := hR0 1 (by simp)
  have hN1' : ∀ y, N 1 y = F y := fun y => by
    rw [hN1]; simp [R', hR1]
  -- the isotopy
  let W₂ : (ContinuousMap.id (Surface g)).Homotopy (F.toHomeomorph : C(Surface g, Surface g)) :=
    { toFun := fun p => N p.1 p.2
      continuous_toFun := hNc.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        continuous_snd)
      map_zero_left := fun y => by simp [hN0]
      map_one_left := fun y => by simpa using hN1' y }
  let W₃ : (φ : C(Surface g, Surface g)).Homotopy (F.toHomeomorph : C(Surface g, Surface g)) :=
    { toContinuousMap := W₁, map_zero_left := hW0, map_one_left := hW1 }
  refine ⟨(W₂.trans W₃.symm).toContinuousMap, fun y => (W₂.trans W₃.symm).apply_zero y,
    fun y => (W₂.trans W₃.symm).apply_one y, fun s => ?_, fun s z hz => ?_⟩
  · show Bijective fun y => (W₂.trans W₃.symm) (s, y)
    simp only [ContinuousMap.Homotopy.trans_apply]
    split_ifs with hs
    · exact (N (2 * (s : ℝ))).bijective
    · exact hWb (σ ⟨2 * (s : ℝ) - 1, by constructor <;> linarith [s.2.2]⟩)
  · show (W₂.trans W₃.symm) (s, e z) = e z
    simp only [ContinuousMap.Homotopy.trans_apply]
    split_ifs with hs
    · exact hNe _ z hz
    · exact hWfix _ z hz

end FiniteTypeFoundations
