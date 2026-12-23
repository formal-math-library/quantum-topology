/-
The frames of two radial systems of annuli about a common tube are moved to cross essentially.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.Manifold3.Irreducible
import Canon.Bridge.Proofs.Manifold3.SeifertIsotopy.Large.EssentialCrossing
import Canon.Bridge.Proofs.Manifold3.SeifertIsotopy.Large.FrameSurface
import Canon.Bridge.Proofs.Manifold3.SeifertIsotopy.Large.PositionSide
import Canon.Lemmas.Manifold3.IrreducibleComplement
import Canon.Lemmas.Surface.Circle
import Canon.Lemmas.TopManifold.Basic
import Canon.Manifold3.Irreducible
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.IsotopicGluing
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.SideModel
import Canon.Other.Proofs.Lemmas.Topology.CircleMapLoop

/-!
# Position of the frames of two systems

Let two fibrations have a common tube such that the complement of its core is irreducible and
the fibre on its edge is injective on groups there, and let two systems of bands be radial next to
the tube with rims on different fibres. Both frames become
smooth surfaces of the outside of the tube, injective on groups, and an isotopy that is still on
the tube makes them cross in circles that are essential in both.

## Main results

* `Manifold3.SeifertIsotopy.isIrreducible_outside`
* `Manifold3.SeifertIsotopy.exists_isEssentialPosition`
-/

open Set Function Topology Metric
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {M : Type} [TopologicalSpace M] {S S' : SeifertFibration M} {φ : ℂ × Circle → M} {p : ℤ}

/-- **Outside a tube.** If the complement of the core of an open solid torus is irreducible, so
is the outside of its closed unit tube: a ball in the complement of the core cannot contain the
tube. -/
theorem isIrreducible_outside [T2Space M] (hφ : IsOpenEmbedding φ)
    (hirr : Manifold3.IsIrreducible ↥(range fun z => φ (0, z))ᶜ) :
    Manifold3.IsIrreducible ↥(φ '' (closedBall 0 1 ×ˢ univ))ᶜ := by
  intro c hc
  have : PreconnectedSpace Circle :=
    (Circle.exp_surjective.connectedSpace Circle.exp.continuous).toPreconnectedSpace
  have hc0 : Continuous fun z => φ (0, z) := hφ.continuous.comp (by fun_prop)
  have hC : IsOpen (range fun z => φ (0, z))ᶜ := (isCompact_range hc0).isClosed.isOpen_compl
  have hop : IsOpen (φ '' (closedBall 0 1 ×ˢ univ))ᶜ :=
    (((isCompact_closedBall (0 : ℂ) 1).prod isCompact_univ).image
      hφ.continuous).isClosed.isOpen_compl
  have hsub : (φ '' (closedBall 0 1 ×ˢ univ))ᶜ ⊆ (range fun z => φ (0, z))ᶜ :=
    compl_subset_compl.2 <| by
      rintro _ ⟨z, rfl⟩
      exact ⟨(0, z), ⟨mem_closedBall_self zero_le_one, trivial⟩, rfl⟩
  have hi : IsOpenEmbedding (inclusion hsub) :=
    IsOpenEmbedding.of_comp _ hC.isOpenEmbedding_subtypeVal hop.isOpenEmbedding_subtypeVal
  obtain ⟨f, hf, hopen, hfS⟩ := hirr (inclusion hsub ∘ c) (hi.comp hc)
  have hf' : IsEmbedding (Subtype.val ∘ f) := IsEmbedding.subtypeVal.comp hf
  have hopen' := hC.isOpenMap_subtype_val _ hopen
  rw [← image_comp] at hopen'
  have hfS' : (Subtype.val ∘ f) '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} =
      Subtype.val '' (range fun s => c (s, 0)) := by
    rw [image_comp, hfS, ← range_comp, ← range_comp]
    rfl
  refine exists_ball_subtype_of_range_subset hf' hopen' hfS' fun y hy hyZ => ?_
  rcases subset_image_or_disjoint_range hf' hopen'
      ((((convex_closedBall (0 : ℂ) 1).isPreconnected).prod isPreconnected_univ).image φ
        hφ.continuous.continuousOn)
      (disjoint_right.2 (by rw [hfS']; rintro _ ⟨q, -, rfl⟩; exact q.2)) with hD | hD
  · obtain ⟨x, -, hx⟩ := hD ⟨(0, 1), ⟨mem_closedBall_self zero_le_one, trivial⟩, rfl⟩
    exact (f x).2 ⟨1, hx.symm⟩
  · exact disjoint_left.1 hD hyZ hy

/-- A fibre through a point over a radius is the circle over the radius and the direction. -/
theorem eq_range_radialPoint (hφ : S.IsTube p 1 φ) {L : Set M} (hL : L ∈ S.fibres.classes)
    {x : M} (hx : x ∈ L) {ρ : ℝ} {a : Circle} (hr : S.fibres (φ ((ρ : ℂ) * (a : ℂ), 1)) x) :
    L = range fun w => φ (radialPoint p ρ a w) := by
  obtain ⟨y, rfl⟩ := hL
  have hkey : ∀ θ, φ (tubeAct p 1 θ ((ρ : ℂ) * (a : ℂ), 1)) = φ (radialPoint p ρ a θ) := fun θ => by
    refine congrArg φ (Prod.ext ?_ (by simp [tubeAct, radialPoint]))
    show ((θ ^ p : Circle) : ℂ) * ((ρ : ℂ) * (a : ℂ)) = (ρ : ℂ) * ((a * θ ^ p : Circle) : ℂ)
    rw [Circle.coe_mul]
    ring
  ext z
  refine ⟨fun hz => ?_, fun ⟨θ, hθ⟩ => ?_⟩
  · obtain ⟨θ, hθ⟩ := (hφ.rel_iff _ z).1
      (S.fibres.trans hr (S.fibres.trans hx (S.fibres.symm hz)))
    exact ⟨θ, ((hθ.trans (hkey θ))).symm⟩
  · refine S.fibres.trans (S.fibres.symm ((hφ.rel_iff _ z).2 ⟨θ, hθ.symm.trans (hkey θ).symm⟩))
      (S.fibres.trans hr hx)

variable [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- **A smooth frame.** After the regularising homeomorphism `T₀` of the tube, an isotopy that is
still on the closed tube makes the frame of a radial system a smooth π₁-injective surface of the
side, all of whose components meet the edge. -/
theorem exists_smooth_frame {T : S.FibredTube} (hφ : S.IsTube p 1 φ)
    (hT : ∀ a, T.toFun a = φ ((a.1 : ℂ), a.2)) (A : TorusSystem S T) (hA : IsRadialSystem φ A)
    (T₀ : M ≃ₜ M)
    (hreg : ∀ x : ℂ × Circle, ‖x.1‖ ≤ 2 →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℂ).prod (𝓡 1)) (𝓡 3) ∞ (T₀ ∘ φ) x)
    {h : M → ℝ} [ChartedSpace (EuclideanHalfSpace 3) {x // 0 ≤ h x}]
    [IsManifold (𝓡∂ 3) ∞ {x // 0 ≤ h x}]
    (hnn : ∀ x, 0 ≤ h x ↔ x ∉ T₀ ∘ φ '' (ball 0 1 ×ˢ univ))
    (hpos : ∀ x, 0 < h x ↔ x ∉ T₀ ∘ φ '' (closedBall 0 1 ×ˢ univ))
    (hval : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ (Subtype.val : {x // 0 ≤ h x} → M))
    (hbd : Canon.manifoldBoundary 3 {x // 0 ≤ h x} = {x : {x // 0 ≤ h x} | h x = 0})
    (hinv : ∀ r : M → {x // 0 ≤ h x}, (∀ x : {x // 0 ≤ h x}, r x = x) →
      ContMDiffOn (𝓡 3) (𝓡∂ 3) ∞ r {x | 0 ≤ h x})
    (hloop : Injective (FundamentalGroup.map
      (rimLoop (T₀.isOpenEmbedding.comp hφ.isOpenEmbedding) p) 1)) :
    ∃ (G : M ≃ₜ M) (F : Set {x // 0 ≤ h x}),
      Canon.IsIsotopicToIdRel (T₀ ∘ φ '' (closedBall 0 1 ×ˢ univ)) G ∧
      Canon.IsSmoothTwoSidedSurface F ∧ Canon.IsPi1Injective F ∧
      (∀ x ∈ F, (connectedComponentIn F x ∩
        Canon.manifoldBoundary 3 {x // 0 ≤ h x}).Nonempty) ∧
      Subtype.val '' F = G '' (T₀ '' A.frame) := by
  have hopen : T.openPart = φ '' (ball 0 1 ×ˢ univ) := by
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨((a.1 : ℂ), a.2), ⟨mem_ball_zero_iff.2 ha, trivial⟩, (hT a).symm⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨(⟨a.1, ball_subset_closedBall ha.1⟩, a.2), mem_ball_zero_iff.1 ha.1, hT _⟩
  have hiff : ∀ x, x ∈ T.openPartᶜ ↔ 0 ≤ h (T₀ x) := fun x => by
    rw [hnn, image_comp, T₀.injective.mem_set_image, hopen, mem_compl_iff]
  let E : (T.openPartᶜ : Set M) ≃ₜ {x // 0 ≤ h x} := T₀.subtype hiff
  let c : Fin A.annuli → (Circle × I) × ℝ → M := fun i q => T₀ (A.band i q)
  have hout : ∀ i z (t : I) s, 0 < (t : ℝ) → (t : ℝ) < 1 →
      c i ((z, t), s) ∉ T₀ ∘ φ '' (closedBall 0 1 ×ˢ univ) := fun i z t s h0 h1 => by
    rw [← hpos]
    refine lt_of_le_of_ne ((hiff _).1 (A.band i ((z, t), s)).2) fun he => ?_
    have hb : E (A.band i ((z, t), s)) ∈ Canon.manifoldBoundary 3 {x // 0 ≤ h x} :=
      hbd.ge he.symm
    rcases ((A.isBand_band i).mem_boundary _).1
      ((Canon.OpenPartialHomeomorph.mem_manifoldBoundary_iff E.toOpenPartialHomeomorph
        (mem_univ _)).2 hb) with ht | ht
    · exact h0.ne' (congrArg Subtype.val ht)
    · exact h1.ne (congrArg Subtype.val ht)
  have hrad : ∀ i, ∃ ε > 0, ∃ a b : ℝ → Circle, IsOpenEmbedding a ∧ IsOpenEmbedding b ∧
      (∀ (t : I) s, (t : ℝ) ≤ ε → (range fun z => c i ((z, t), s)) =
        range fun w => (T₀ ∘ φ) (radialPoint p (1 + t) (a s) w)) ∧
      ∀ (t : I) s, 1 - ε ≤ (t : ℝ) → (range fun z => c i ((z, t), s)) =
        range fun w => (T₀ ∘ φ) (radialPoint p (2 - t) (b s) w) := fun i => by
    obtain ⟨ε, hε, a, b, ha, hb, hab⟩ := hA i
    refine ⟨ε, hε, a, b, ha, hb, fun t s ht => ?_, fun t s ht => ?_⟩
    · exact (range_comp T₀ _).trans ((congrArg (T₀ '' ·) (eq_range_radialPoint hφ
        (A.fibre_band i t s) (mem_range_self 1) ((hab 1 t s).1 ht))).trans (range_comp T₀ _).symm)
    · exact (range_comp T₀ _).trans ((congrArg (T₀ '' ·) (eq_range_radialPoint hφ
        (A.fibre_band i t s) (mem_range_self 1) ((hab 1 t s).2 ht))).trans (range_comp T₀ _).symm)
  have hφ₁ : IsOpenEmbedding (T₀ ∘ φ) := T₀.isOpenEmbedding.comp hφ.isOpenEmbedding
  have hdis : Pairwise fun i j => Disjoint (range (c i)) (range (c j)) := fun i j hij => by
    refine disjoint_left.2 ?_
    rintro _ ⟨q, rfl⟩ ⟨q', hq'⟩
    exact disjoint_left.1 (A.disjoint_band hij) (mem_range_self q)
      ⟨q', Subtype.ext (T₀.injective hq')⟩
  obtain ⟨G, hG, e, he, hmid, hran⟩ := exists_standard_products hφ₁ hreg
    (c := c) (fun i => T₀.continuous.comp
      (continuous_subtype_val.comp (A.isBand_band i).isOpenEmbedding.continuous))
    (fun i => T₀.injective.comp
      (Subtype.val_injective.comp (A.isBand_band i).isOpenEmbedding.injective))
    hdis hout hrad
  obtain ⟨F, hF, hFinj, hFmeet, hFeq⟩ := exists_surface_of_products hφ₁ hnn hpos hval hbd hinv
    hloop he fun i j q q' hq hq' heq => by
      by_contra hij
      obtain ⟨x, hx, hx'⟩ := hran i q.1.1 q.1.2 q.2 hq.1 hq.2
      obtain ⟨y, hy, hy'⟩ := hran j q'.1.1 q'.1.2 q'.2 hq'.1 hq'.2
      exact disjoint_left.1 (hdis hij) hx (G.injective ((hx'.trans heq).trans hy'.symm) ▸ hy)
  refine ⟨G, F, hG, hF, hFinj, hFmeet, hFeq.trans ?_⟩
  rw [TorusSystem.frame, image_iUnion, image_iUnion]
  refine iUnion_congr fun i => ?_
  rw [hmid i, ← range_comp (g := T₀)]
  rfl

/-- **Position of the frames.** If off the core of a common tube the manifold is irreducible and
the fibre on the edge is injective on groups, the frames of two radial systems about the tube
with rims on different fibres cross essentially after an isotopy that is still on the tube. -/
theorem exists_isEssentialPosition [CompactSpace M] (o : Manifold.Orientation (𝓡 3) M)
    {T : S.FibredTube} {T' : S'.FibredTube} (hc : IsCommonTube T T') (hφ : S.IsTube T.p 1 φ)
    (hφ' : S'.IsTube T.p 1 φ) (hT : ∀ a, T.toFun a = φ ((a.1 : ℂ), a.2))
    (hirr : Manifold3.IsIrreducible ↥(range fun z => φ (0, z))ᶜ)
    (hinj : Injective (FundamentalGroup.map (rimLoop hφ.isOpenEmbedding T.p) 1))
    (A : TorusSystem S' T') (B : TorusSystem S T) (hA : IsRadialSystem φ A)
    (hB : IsRadialSystem φ B) (hd : Disjoint (A.frame ∩ range T.toFun) B.frame) :
    ∃ h, Canon.IsIsotopicToIdRel (range T.toFun) h ∧ IsEssentialPosition A B h := by
  obtain ⟨T₀, -, hφ₁, hreg⟩ := exists_isIsotopicToIdRel_regular_tube hφ.isOpenEmbedding
  obtain ⟨h, hh, hnn, hpos⟩ := exists_tubeSide hφ₁ hreg
  obtain ⟨cs, hM, hval, hbd, hinv⟩ := hh.exists_sideManifold
  have hrange : range T.toFun = φ '' (closedBall 0 1 ×ˢ univ) := by
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨_, ⟨a.1.2, trivial⟩, (hT a).symm⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨(⟨a.1, ha.1⟩, a.2), hT _⟩
  set Z : Set M := T₀ ∘ φ '' (closedBall 0 1 ×ˢ univ) with hZ
  have hZr : Z = T₀ '' range T.toFun := by rw [hZ, image_comp, hrange]
  have hsub : ∀ x, x ∈ (range fun z => φ (0, z))ᶜ ↔ T₀ x ∈ (range fun z => T₀ (φ (0, z)))ᶜ :=
    fun x => not_congr ⟨fun ⟨z, hz⟩ => ⟨z, congrArg T₀ hz⟩, fun ⟨z, hz⟩ => ⟨z, T₀.injective hz⟩⟩
  let E : ↥(range fun z => φ (0, z))ᶜ ≃ₜ ↥(range fun z => T₀ (φ (0, z)))ᶜ := T₀.subtype hsub
  have hcore : Injective (FundamentalGroup.map (rimLoop hφ₁ T.p) 1) := by
    intro u v huv
    rw [show rimLoop hφ₁ T.p = ContinuousMap.comp ⟨E, E.continuous⟩
        (rimLoop hφ.isOpenEmbedding T.p) from ContinuousMap.ext fun z => rfl,
      Canon.fundamentalGroup_map_comp_apply,
      Canon.fundamentalGroup_map_comp_apply] at huv
    exact hinj ((Canon.fundamentalGroup_map_bijective_of_homeomorph E _).injective huv)
  have hirr₁ : Manifold3.IsIrreducible ↥(range fun z => T₀ (φ (0, z)))ᶜ := fun c hc =>
    forall_bicollar_exists_ball_of_homeomorph E hirr c hc
  obtain ⟨GB, FB, hGB, hFB, hFBinj, hFBmeet, hFBeq⟩ :=
    exists_smooth_frame hφ hT B hB T₀ hreg hnn hpos hval hbd hinv hcore
  obtain ⟨GA, FA, hGA, hFA, hFAinj, hFAmeet, hFAeq⟩ :=
    exists_smooth_frame hφ' (T := T') (fun a => hc.toFun_eq ▸ hT a) A hA T₀ hreg hnn hpos hval hbd
      hinv hcore
  have hfixA : ∀ x ∈ Z, GA x = x := fun x hx => apply_of_isIsotopicToIdRel hGA hx
  have hfixB : ∀ x ∈ Z, GB x = x := fun x hx => apply_of_isIsotopicToIdRel hGB hx
  have hzero : ∀ x, h x = 0 → x ∈ Z := fun x hx => by_contra fun hc' => ((hpos x).2 hc').ne' hx
  -- the rims do not meet
  have hrims : ∀ x ∈ FB ∩ FA, h x.1 ≠ 0 := by
    rintro x ⟨hxB, hxA⟩ hx0
    obtain ⟨_, ⟨a, ha, rfl⟩, hax⟩ := hFAeq.subset (mem_image_of_mem _ hxA)
    obtain ⟨_, ⟨b, hb, rfl⟩, hbx⟩ := hFBeq.subset (mem_image_of_mem _ hxB)
    have ha' : T₀ a = x.1 := GA.injective (hax.trans (hfixA _ (hzero _ hx0)).symm)
    have hb' : T₀ b = x.1 := GB.injective (hbx.trans (hfixB _ (hzero _ hx0)).symm)
    obtain rfl := T₀.injective (ha'.trans hb'.symm)
    refine disjoint_left.1 hd ⟨ha, ?_⟩ hb
    obtain ⟨r, hr, hrx⟩ := hZr.subset (hzero _ hx0)
    rwa [← T₀.injective (hrx.trans ha'.symm)]
  have hball : Canon.Chartwise.SpheresBoundBalls {x | 0 < h x} := by
    rw [show {x | 0 < h x} = Zᶜ from Set.ext hpos]
    have hman : TopManifold.IsTopologicalManifold 3 M :=
      ⟨ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M, inferInstance,
        fun x => .inl ⟨chartAt _ x, mem_chart_source _ x⟩⟩
    exact Canon.Chartwise.spheresBoundBalls_of_isIrreducible o.toOther
      ⟨Zᶜ, (((isCompact_closedBall (0 : ℂ) 1).prod isCompact_univ).image
        hφ₁.continuous).isClosed.isOpen_compl⟩ ((isIrreducible_outside hφ₁ hirr₁).toOther
        (hman.of_isOpen (((isCompact_closedBall (0 : ℂ) 1).prod isCompact_univ).image
          hφ₁.continuous).isClosed.isOpen_compl))
  obtain ⟨ψ, hψ, hoff, ⟨C⟩, hcirc, -, hess⟩ := exists_position_side o.toOther hh hbd hball
    hFB hFBinj hFBmeet hFA hFAinj (fun x hx => .inl (hFAmeet x hx)) hrims
  -- over the tube the motion extends as the identity
  obtain ⟨Ψ, hΨ, hΨψ⟩ := exists_isIsotopicToIdRel_extend_side hh.contMDiff.continuous hψ
  -- back to the tube
  rw [show {x | h x ≤ 0} = Z from Set.ext fun x => by
    rw [mem_ofPred_eq, ← not_lt, hpos, not_not]] at hΨ
  set k := (GA.trans Ψ).trans GB.symm with hk
  have hk' : Canon.IsIsotopicToIdRel Z k := (hGA.trans hΨ).trans hGB.symm
  set F := (T₀.trans GB).symm with hF
  have hTinv : T₀.symm '' Z = range T.toFun := by
    rw [hZr, ← image_comp, Homeomorph.symm_comp_self, image_id]
  have hkT : Canon.IsIsotopicToIdRel (range T.toFun) (T₀.trans (k.trans T₀.symm)) := by
    have := hk'.conj T₀.symm
    rwa [hTinv] at this
  refine ⟨_, hkT, ?_⟩
  set O := (range T.toFun)ᶜ with hO
  have hFimg : F '' {x | 0 < h x} = O := by
    rw [show {x | 0 < h x} = Zᶜ from Set.ext hpos, image_compl_eq F.bijective, hO, ← hTinv, hF,
      show ((T₀.trans GB).symm : M → M) = T₀.symm ∘ GB.symm from rfl, image_comp,
      Set.EqOn.image_eq (fun x hx => GB.symm_apply_eq.2 (hfixB x hx).symm : EqOn GB.symm id Z),
      image_id]
  have hBF : B.frame = F '' (Subtype.val '' FB) := by
    rw [hFBeq, show GB '' (T₀ '' B.frame) = T₀.trans GB '' B.frame from (image_comp GB T₀ _).symm,
      hF, ← image_comp, Homeomorph.symm_comp_self, image_id]
  have hAF : (T₀.trans (k.trans T₀.symm)) '' A.frame = F '' (Subtype.val '' (ψ '' FA)) := by
    have h1 : Subtype.val '' (ψ '' FA) = Ψ '' (Subtype.val '' FA) := by
      rw [image_image, image_image]
      exact image_congr fun x _ => (hΨψ x).symm
    rw [h1, hFAeq, ← image_comp, ← image_comp, ← image_comp]
    rfl
  rw [IsEssentialPosition, hBF, hAF]
  exact isEssentialCrossing_image hh.isOpen_pos F hFimg hbd hoff C hcirc hess

end Manifold3.SeifertIsotopy
