/-
The boundary tori of a non-split link with at least two components.
-/
import Canon.Bridge.Proofs.Knot.Menasco.SeparatedComponents
import Canon.Other.Proofs.Lemmas.Manifold.SolidTorusRecognition
import Canon.Other.Proofs.Lemmas.Manifold.SufficientlyLarge.Disc
import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.TorusCurve
import Canon.Other.Proofs.Lemmas.Manifold.ProductLine

/-!
# Incompressibility of the boundary tori of a link

A disc of the exterior with essential rim in the torus about one component makes the outside of
that component a solid torus of which it is a meridian disc.  All other components then lie in
an open ball that misses the disc, so a sphere separates them from the first one, which an
irreducible complement does not allow.  Hence in the complement of a non-split link with at least
two components every boundary torus is π₁-injective.

## Main results

* `Knot.Tube.isPi1Injective_boundary_exterior`;
* `Knot.Tube.isPi1Injective_boundaryTorus_complement`.
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff Real

namespace Knot

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {n : ℕ} {L : Link (𝓡 3) S3 n}

/-- An open solid torus minus a meridian disc is a three-space. -/
private theorem exists_isOpenEmbedding_cutTorus :
    ∃ ψ : E3 → Circle × ℂ, IsOpenEmbedding ψ ∧ range ψ = {p | p.1 ≠ 1 ∧ ‖p.2‖ < 1} := by
  let D : OpenPartialHomeomorph ℂ ℂ := OpenPartialHomeomorph.univUnitBall
  let ι : ℝ → ℝ := fun x => π * (1 + (orderIsoIooNegOneOne ℝ x : ℝ))
  have hι : IsOpenEmbedding ι :=
    ((Homeomorph.addLeft (1 : ℝ)).trans (Homeomorph.mulLeft₀ π Real.pi_ne_zero)).isOpenEmbedding
      |>.comp (isOpen_Ioo.isOpenEmbedding_subtypeVal.comp
        (orderIsoIooNegOneOne ℝ).toHomeomorph.isOpenEmbedding)
  have hιr : range ι = Ioo 0 (2 * π) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      have h := (orderIsoIooNegOneOne ℝ x).2
      constructor <;> nlinarith [Real.pi_pos, h.1, h.2]
    · intro hy
      refine ⟨(orderIsoIooNegOneOne ℝ).symm ⟨y / π - 1, ?_, ?_⟩, ?_⟩
      · linarith [div_pos hy.1 Real.pi_pos]
      · linarith [(div_lt_iff₀ Real.pi_pos).2 hy.2]
      · simp only [ι, OrderIso.apply_symm_apply]
        field_simp
        ring
  have hinj : InjOn Circle.exp (Ioo 0 (2 * π)) := fun x hx y hy h => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    have h0 : |(m : ℝ)| < 1 := by
      rw [abs_lt]; constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2, Real.pi_pos]
    rw [Int.abs_lt_one_iff.1 (by exact_mod_cast h0 : |m| < 1)] at hm
    simpa using hm
  have harc : IsOpenEmbedding fun x => Circle.exp (ι x) :=
    .of_continuous_injective_isOpenMap (Circle.exp.continuous.comp hι.continuous)
      (fun x y h => hι.injective (hinj (hιr ▸ mem_range_self x) (hιr ▸ mem_range_self y) h))
      (Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.comp hι.isOpenMap)
  have hD : IsOpenEmbedding D :=
    D.isOpenEmbedding OpenPartialHomeomorph.univUnitBall_source
  let e : E3 ≃L[ℝ] ℝ × ℂ := ContinuousLinearEquiv.ofFinrankEq
    (by simp [Complex.finrank_real_complex])
  refine ⟨fun x => (Circle.exp (ι (e x).1), D (e x).2),
    (harc.prodMap hD).comp e.toHomeomorph.isOpenEmbedding, ?_⟩
  have hDr : range D = ball 0 1 := by
    rw [← image_univ, ← OpenPartialHomeomorph.univUnitBall_source (E := ℂ),
      D.image_source_eq_target, OpenPartialHomeomorph.univUnitBall_target]
  ext ⟨z, w⟩
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj hx
    refine ⟨fun hz => ?_, mem_ball_zero_iff.1 (hDr ▸ h2 ▸ mem_range_self _)⟩
    obtain ⟨hy1, hy2⟩ : ι (e x).1 ∈ Ioo 0 (2 * π) := hιr ▸ mem_range_self _
    obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 (h1.trans hz)
    have hm1 : (0 : ℝ) < m := by nlinarith [Real.pi_pos]
    have hm2 : (m : ℝ) < 1 := by nlinarith [Real.pi_pos]
    have : (0 : ℤ) < m ∧ m < 1 := ⟨by exact_mod_cast hm1, by exact_mod_cast hm2⟩
    omega
  · rintro ⟨hz, hw⟩
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    obtain ⟨k, r, hr, rfl⟩ : ∃ (k : ℤ) (r : ℝ), r ∈ Ico 0 (2 * π) ∧ s = r + k * (2 * π) :=
      ⟨toIcoDiv Real.two_pi_pos 0 s, toIcoMod Real.two_pi_pos 0 s,
        by simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 s,
        by rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]; ring⟩
    have hr' : Circle.exp (r + k * (2 * π)) = Circle.exp r :=
      Circle.exp_eq_exp.2 ⟨k, rfl⟩
    obtain ⟨x, hx⟩ : r ∈ range ι := hιr ▸ ⟨hr.1.lt_of_ne fun h => hz (by simp [← h]), hr.2⟩
    obtain ⟨v, hv⟩ : w ∈ range D := hDr ▸ mem_ball_zero_iff.2 hw
    exact ⟨e.symm (x, v), by simp [hx, hv, hr']⟩

/-- The image of a boundary torus in the circle form of the tube. -/
theorem Tube.boundaryTorus_eq_circleTube_image (T : Tube L) (i : Fin n) :
    T.boundaryTorus i = T.circleTube i '' (univ ×ˢ sphere 0 1) := by
  ext y
  constructor
  · rintro ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
    exact ⟨(Circle.exp t, w), ⟨trivial, hw⟩, T.circleTube_exp i t w⟩
  · rintro ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩
    exact ⟨(Complex.arg (z : ℂ), w), ⟨trivial, hw⟩, rfl⟩

/-- A disc of the exterior with essential rim in a boundary torus shows that the complement of a
link with at least two components is reducible. -/
theorem Tube.not_isIrreducible_of_disc (T : Tube L) {i k : Fin n} (hik : k ≠ i)
    {c₁ : closedBall (0 : ℂ) 1 × ℝ → S3} (hc₁ : IsEmbedding c₁)
    (hsub : ∀ q, c₁ q ∈ T.exterior)
    (hrim : ∀ q, c₁ q ∈ T.boundaryTorus i ↔ ‖(q.1 : ℂ)‖ = 1)
    (hrimo : ∀ U : Set (closedBall (0 : ℂ) 1 × ℝ), IsOpen U → ∃ O, IsOpen O ∧
      c₁ '' U = O ∩ T.exterior)
    (hess : ∀ (γ : C(Circle, Canon.Torus)), (∀ z, T.circleTube i ((γ z).1, ((γ z).2 : ℂ)) =
      c₁ (⟨z, sphere_subset_closedBall z.2⟩, 0)) → ¬ γ.Nullhomotopic) :
    ¬ Canon.IsIrreducible ↥L.complement := by
  classical
  let ι : Canon.Torus → S3 := fun x => T.circleTube i (x.1, (x.2 : ℂ))
  have hF := T.isOpenEmbedding_circleTube i
  have hι : IsEmbedding ι := hF.isEmbedding.comp (IsEmbedding.id.prodMap IsEmbedding.subtypeVal)
  have hιr : range ι = T.boundaryTorus i := by
    rw [T.boundaryTorus_eq_circleTube_image]
    ext y
    exact ⟨fun ⟨x, hx⟩ => ⟨(x.1, (x.2 : ℂ)), ⟨trivial, x.2.2⟩, hx⟩,
      fun ⟨p, ⟨_, hp⟩, he⟩ => ⟨(p.1, ⟨p.2, hp⟩), he⟩⟩
  let mid : Canon.Torus ≃ₜ range ι := hι.toHomeomorph
  -- the rim
  let rimPt : Circle → closedBall (0 : ℂ) 1 := fun z => ⟨z, sphere_subset_closedBall z.2⟩
  have hrimPt : ∀ z, ‖(rimPt z : ℂ)‖ = 1 := Circle.norm_coe
  let j₀ : Circle × ℝ → Canon.Torus := fun q =>
    mid.symm ⟨c₁ (rimPt q.1, q.2), hιr ▸ (hrim _).2 (hrimPt _)⟩
  have hj₀ : ∀ q, ι (j₀ q) = c₁ (rimPt q.1, q.2) := fun q =>
    congrArg Subtype.val (mid.apply_symm_apply _)
  have hj₀c : Continuous j₀ := by fun_prop
  let γ : C(Circle, Canon.Torus) := ⟨fun z => j₀ (z, 0), by fun_prop⟩
  have hγ : ¬ γ.Nullhomotopic := hess γ fun z => hj₀ (z, 0)
  have hγe : IsEmbedding γ := (γ.continuous.isClosedEmbedding fun a b h => by
    have h' := hc₁.injective ((hj₀ (a, 0)).symm.trans ((congrArg ι h).trans (hj₀ (b, 0))))
    exact Subtype.ext (congrArg (fun q : closedBall (0 : ℂ) 1 × ℝ => (q.1 : ℂ)) h')).isEmbedding
  -- new coordinates, the rim becoming the meridian
  obtain ⟨p, q, hpq, φ, -, hφ⟩ :=
    Canon.exists_areAmbientIsotopic_torusCurve ⟨γ, hγe, rfl, hγ⟩
  obtain ⟨β, α, hαβ⟩ := id hpq
  let sw : Canon.Torus ≃ₜ Canon.Torus := Homeomorph.prodComm Circle Circle
  let g : Canon.Torus ≃ₜ Canon.Torus := (φ.trans ((Canon.linearGluing q β α p
    (by linear_combination hαβ)).trans sw)).symm
  have hgγ : g.symm '' range γ = range (Canon.torusCurve 1 0) := by
    show (sw ∘ Canon.linearGluing q β α p _ ∘ φ) '' range γ = _
    rw [image_comp, image_comp, hφ, Canon.linearGluing_image_range_torusCurve, ← range_comp]
    exact congrArg range (funext fun z => by simp [sw, Canon.torusCurve])
  let pol : Circle × ℝ → ℂ := fun q => Real.exp q.2 • (q.1 : ℂ)
  have hpol : IsOpenEmbedding pol := isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp
    ((homeomorphUnitSphereProd ℂ).symm.isOpenEmbedding.comp
      (IsOpenEmbedding.id.prodMap Real.expOrderIso.toHomeomorph.isOpenEmbedding))
  have hpoln : ∀ q, ‖pol q‖ = Real.exp q.2 := fun q => by
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]
  let e : Canon.Torus × ℝ → S3 := fun x =>
    T.circleTube i ((g x.1).1, pol ((g x.1).2, x.2))
  have he : IsOpenEmbedding e := hF.comp ((IsOpenEmbedding.id.prodMap hpol).comp
    ((Homeomorph.prodAssoc Circle Circle ℝ).isOpenEmbedding.comp
      (g.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding))
  have he0 : ∀ x, e (x, 0) = ι (g x) := fun x => by simp [e, pol, ι]
  have hmid : range (fun x => e (x, 0)) = T.boundaryTorus i := by
    rw [← hιr, ← g.surjective.range_comp ι]
    exact congrArg range (funext he0)
  -- the outside of the component
  set O₁ := T.circleTube i '' (univ ×ˢ ball 0 1)
  set V := O₁ᶜ
  have hO₁ : IsOpen O₁ := hF.isOpenMap _ (isOpen_univ.prod isOpen_ball)
  have hside : ∀ x, e x ∈ V ↔ 0 ≤ x.2 := fun x => by
    show e x ∉ O₁ ↔ _
    rw [hF.injective.mem_set_image]
    simp only [mem_prod, mem_univ, true_and, mem_ball_zero_iff, hpoln, Real.exp_lt_one_iff,
      not_lt]
  have hfr : frontier V = range fun x => e (x, 0) := by
    rw [hmid, T.boundaryTorus_eq_circleTube_image, frontier_compl, hO₁.frontier_eq]
    have hcl : closure O₁ = T.circleTube i '' (univ ×ˢ closedBall 0 1) := by
      refine Subset.antisymm (closure_minimal (image_mono (prod_mono le_rfl ball_subset_closedBall))
        ((isCompact_univ.prod (isCompact_closedBall _ _)).image hF.continuous).isClosed) ?_
      rw [← closure_ball (0 : ℂ) one_ne_zero, ← closure_univ (X := Circle), ← closure_prod_eq]
      exact image_closure_subset_closure_image hF.continuous
    rw [hcl, ← image_sdiff hF.injective]
    congr 1
    ext ⟨z, w⟩
    simp only [Set.mem_sdiff, mem_prod, mem_univ, true_and, mem_closedBall_zero_iff,
      mem_ball_zero_iff, mem_sphere_zero_iff_norm, not_lt]
    exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩
  have hEV : T.exterior ⊆ V := fun y hy ⟨x, hx, hxy⟩ => hy (hxy ▸ by
    rw [show T.circleTube i x = T i (Complex.arg (x.1 : ℂ), x.2) from rfl,
      T.apply_mem_openTube_iff]
    exact mem_ball_zero_iff.1 hx.2)
  -- the disc, thickened across the torus
  let j : Circle × ℝ → Canon.Torus := fun q => g.symm (j₀ q)
  have hje : ∀ q, e (j q, 0) = c₁ (rimPt q.1, q.2) := fun q => by
    rw [he0, g.apply_symm_apply, hj₀]
  let ν : ℂ → Circle := Canon.Manifold.CollaredDisc.direction
  have hν : ∀ w : ℂ, ‖w‖ • (ν w : ℂ) = w := Canon.SolidTorus.norm_smul_direction
  let inner : ℂ × ℝ → S3 := fun x =>
    if h : ‖x.1‖ ≤ 1 then c₁ (⟨x.1, mem_closedBall_zero_iff.2 h⟩, x.2) else e (j (1, 0), 0)
  let outer : ℂ × ℝ → S3 := fun x => e (j (ν x.1, x.2), -(‖x.1‖ - 1))
  let d₀ : ℂ × ℝ → S3 := fun x => if ‖x.1‖ ≤ 1 then inner x else outer x
  have hdi : ∀ x : ℂ × ℝ, ∀ h : ‖x.1‖ ≤ 1,
      d₀ x = c₁ (⟨x.1, mem_closedBall_zero_iff.2 h⟩, x.2) := fun x h => by
    simp only [d₀, inner, if_pos h, dif_pos h]
  have hdo : ∀ x : ℂ × ℝ, 1 ≤ ‖x.1‖ → d₀ x = outer x := fun x h => by
    rcases h.lt_or_eq with h' | h'
    · exact if_neg (not_le.2 h')
    · rw [hdi x h'.ge]
      show _ = e (j (ν x.1, x.2), -(‖x.1‖ - 1))
      rw [show -(‖x.1‖ - 1) = (0 : ℝ) by linarith, hje]
      refine congrArg (fun a => c₁ (a, x.2)) (Subtype.ext ?_)
      exact (by simpa [← h'] using hν x.1 : (ν x.1 : ℂ) = x.1).symm
  have hjc : Continuous j := g.symm.continuous.comp hj₀c
  have hd₀c : Continuous d₀ := by
    rw [← continuousOn_univ, show (univ : Set (ℂ × ℝ)) =
      {x | ‖x.1‖ ≤ 1} ∪ {x | 1 ≤ ‖x.1‖} from
        (eq_univ_of_forall fun x : ℂ × ℝ => show ‖x.1‖ ≤ 1 ∨ 1 ≤ ‖x.1‖ from le_total _ _).symm]
    have hcl1 : IsClosed {x : ℂ × ℝ | ‖x.1‖ ≤ 1} := isClosed_le (by fun_prop) continuous_const
    have hcl2 : IsClosed {x : ℂ × ℝ | 1 ≤ ‖x.1‖} := isClosed_le continuous_const (by fun_prop)
    refine ContinuousOn.union_of_isClosed ?_ ?_ hcl1 hcl2
    · rw [continuousOn_iff_continuous_domRestrict]
      refine (hc₁.continuous.comp (f := fun x : {x : ℂ × ℝ | ‖x.1‖ ≤ 1} =>
        ((⟨x.1.1, mem_closedBall_zero_iff.2 x.2⟩ : closedBall (0 : ℂ) 1), x.1.2))
          (by fun_prop)).congr fun x => (hdi x x.2).symm
    · refine ContinuousOn.congr ?_ hdo
      refine he.continuous.comp_continuousOn ((hjc.comp_continuousOn
        (ContinuousOn.prodMk ?_ continuousOn_snd)).prodMk (Continuous.continuousOn (by fun_prop)))
      refine Canon.SolidTorus.continuousOn_direction.comp continuousOn_fst fun x hx h0 => ?_
      have h1 : (1 : ℝ) ≤ ‖x.1‖ := hx
      rw [h0, norm_zero] at h1
      linarith
  have hd₀V : ∀ x, d₀ x ∈ V ↔ ‖x.1‖ ≤ 1 := fun x => by
    refine ⟨fun h => not_lt.1 fun hlt => ?_, fun h => hdi x h ▸ hEV (hsub _)⟩
    rw [hdo x hlt.le] at h
    linarith [(hside _).1 h]
  have hd₀i : Injective d₀ := by
    intro x y h
    by_cases hx : ‖x.1‖ ≤ 1
    · have hy : ‖y.1‖ ≤ 1 := (hd₀V y).1 (h ▸ (hd₀V x).2 hx)
      rw [hdi x hx, hdi y hy] at h
      have := hc₁.injective h
      exact Prod.ext (congrArg (fun q : closedBall (0 : ℂ) 1 × ℝ => (q.1 : ℂ)) this)
        (congrArg (fun q : closedBall (0 : ℂ) 1 × ℝ => q.2) this :)
    · have hy : ¬ ‖y.1‖ ≤ 1 := fun hy => hx ((hd₀V x).1 (h.symm ▸ (hd₀V y).2 hy))
      rw [hdo x (not_le.1 hx).le, hdo y (not_le.1 hy).le] at h
      obtain ⟨h1, h2⟩ := Prod.mk.inj (he.injective h)
      have h3 : c₁ (rimPt (ν x.1), x.2) = c₁ (rimPt (ν y.1), y.2) := by
        rw [← hje (ν x.1, x.2), ← hje (ν y.1, y.2), h1]
      obtain ⟨h4, h5⟩ := Prod.mk.inj (hc₁.injective h3)
      refine Prod.ext ?_ h5
      rw [← hν x.1, ← hν y.1,
        show ‖x.1‖ = ‖y.1‖ by linarith]
      exact congrArg (fun w : closedBall (0 : ℂ) 1 => ‖y.1‖ • (w : ℂ)) h4
  have hd₀ : IsOpenEmbedding d₀ := by
    refine .of_continuous_injective_isOpenMap hd₀c hd₀i fun U hU => ?_
    let A : E3 ≃L[ℝ] ℂ × ℝ := ContinuousLinearEquiv.ofFinrankEq
      (by simp [Complex.finrank_real_complex])
    have h := (Canon.isOpen_image_and_subset_manifoldInterior
      (Canon.isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
        (M := S3) (Canon.manifoldInterior_eq_univ_of_chartedSpace)) (U := A ⁻¹' U)
      (hU.preimage A.continuous) (f := d₀ ∘ A) (hd₀c.comp A.continuous).continuousOn
      (hd₀i.comp A.injective).injOn).1
    rwa [image_comp, image_preimage_eq _ A.surjective] at h
  have hd₀m : ∀ x, d₀ x ∈ range (fun x => e (x, 0)) ↔ ‖x.1‖ = 1 := fun x => by
    rw [hmid]
    refine ⟨fun h => ?_, fun h => hdi x h.le ▸ (hrim _).2 h⟩
    by_cases hx : ‖x.1‖ ≤ 1
    · rw [hdi x hx] at h
      exact (hrim _).1 h
    · obtain ⟨y, hy⟩ := hmid.superset h
      rw [hdo x (not_le.1 hx).le] at hy
      have := congrArg Prod.snd (he.injective hy)
      linarith [not_le.1 hx, show (0 : ℝ) = -(‖x.1‖ - 1) from this]
  -- the band
  have hj : IsOpenEmbedding j := by
    refine g.symm.isOpenEmbedding.comp (.of_continuous_injective_isOpenMap hj₀c
      (fun a b h => ?_) fun U hU => ?_)
    · have h' := hc₁.injective ((hj₀ a).symm.trans ((congrArg ι h).trans (hj₀ b)))
      exact Prod.ext (Subtype.ext (congrArg (fun q : closedBall (0 : ℂ) 1 × ℝ => (q.1 : ℂ)) h'))
        (congrArg (fun q : closedBall (0 : ℂ) 1 × ℝ => q.2) h' :)
    · have hrp : IsInducing rimPt :=
        .of_comp (by fun_prop) continuous_subtype_val IsInducing.subtypeVal
      obtain ⟨U', hU', rfl⟩ := ((hrp.prodMap IsInducing.id).isOpen_iff (s := U)).1 hU
      obtain ⟨O, hO, hOU⟩ := hrimo U' hU'
      convert hO.preimage hι.continuous using 1
      ext x
      constructor
      · rintro ⟨q, hq, rfl⟩
        rw [mem_preimage, hj₀]
        exact (hOU.subset (mem_image_of_mem c₁ hq)).1
      · intro hx
        have hxE : ι x ∈ T.exterior :=
          T.boundaryTorus_subset_exterior i (hιr ▸ mem_range_self x)
        obtain ⟨⟨w, s⟩, hws, hwe⟩ := hOU.superset ⟨hx, hxE⟩
        have hw : ‖(w : ℂ)‖ = 1 := (hrim (w, s)).1 (hwe ▸ hιr ▸ mem_range_self x)
        refine ⟨(⟨w, mem_sphere_zero_iff_norm.2 hw⟩, s), hws, hι.injective ?_⟩
        rw [hj₀]
        exact hwe
  have hslope : Canon.Slope.meridian.IsRepresentedBy (range fun z => j (z, 0)) := by
    have h : (range fun z => j (z, 0)) = range (Canon.torusCurve 1 0) := by
      rw [← hgγ, ← range_comp]
      rfl
    rw [h]
    exact ⟨Canon.isNontrivialSimpleClosedCurve_range_torusCurve isCoprime_one_left, rfl⟩
  obtain ⟨gb, hgb⟩ := Canon.exists_homeomorph_meridianBand hj hslope
  let cst : ℝ := 1 / (2 * π)
  have hcst : 0 < cst := by positivity
  let d : ℂ × ℝ → S3 := fun x => d₀ (x.1, cst * x.2)
  have hd : IsOpenEmbedding d := hd₀.comp
    ((Homeomorph.refl ℂ).prodCongr (Homeomorph.mulLeft₀ cst hcst.ne')).isOpenEmbedding
  obtain ⟨σ, hσ, hσb, hσd⟩ := Canon.exists_tube_of_band he hd (fun x => hd₀m _) gb
    (a := π / 2) (by positivity) fun z s hs => by
      show d₀ ((z : ℂ), cst * s) = _
      rw [hdi _ (Circle.norm_coe z).le, ← hgb z s hs, hje]
  -- the solid torus is the whole outside
  have hint : σ (Canon.SolidTorus.core 1) ∈ interior V := by
    rw [show σ (Canon.SolidTorus.core 1) = d ((0 : ℂ), 0) from hσd ⟨0, by simp⟩]
    refine interior_maximal (t := d₀ '' {x | ‖x.1‖ < 1}) ?_
      (hd₀.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)) ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact (hd₀V x).2 (le_of_lt hx)
    · exact ⟨((0 : ℂ), cst * 0), by simp, rfl⟩
  have hVc : IsPreconnected V := by
    have := T.connectedSpace_exterior_link
    have hE : IsPreconnected T.exterior :=
      isPreconnected_iff_preconnectedSpace.2 inferInstance
    let K : Fin n → Set S3 := fun a => T a '' (univ ×ˢ Metric.closedBall (0 : ℂ) 1)
    have hV : V = ⋃₀ (insert T.exterior ((fun a => T.exterior ∪ K a) '' {a | a ≠ i})) := by
      refine Subset.antisymm (fun y hy => ?_) (sUnion_subset ?_)
      · by_cases hyE : y ∈ T.exterior
        · exact ⟨_, mem_insert _ _, hyE⟩
        · obtain ⟨a, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 (not_not.1 hyE)
          have hai : a ≠ i := by
            rintro rfl
            exact hy ⟨(Circle.exp t, w), ⟨trivial, hw⟩, T.circleTube_exp a t w⟩
          exact ⟨_, Or.inr ⟨a, hai, rfl⟩,
            Or.inr ⟨(t, w), ⟨trivial, ball_subset_closedBall hw⟩, rfl⟩⟩
      · rintro A (rfl | ⟨a, ha, rfl⟩)
        · exact hEV
        · refine union_subset hEV ?_
          rintro _ ⟨p, hp, rfl⟩ ⟨x, hx, hxp⟩
          exact ha (T.injective (hxp.symm.trans rfl)).1
    obtain ⟨x₀, hx₀⟩ : T.exterior.Nonempty := ⟨_, hsub (rimPt 1, 0)⟩
    rw [hV]
    refine isPreconnected_sUnion x₀ _ ?_ ?_
    · rintro A (rfl | ⟨a, -, rfl⟩)
      exacts [hx₀, Or.inl hx₀]
    · rintro A (rfl | ⟨a, -, rfl⟩)
      · exact hE
      · refine hE.union' ⟨T a (0, 1), ?_, ⟨(0, 1), ⟨trivial, by simp⟩, rfl⟩⟩
          ((isPreconnected_univ.prod (convex_closedBall (0 : ℂ) 1).isPreconnected).image _
            (T.continuous a).continuousOn)
        show T a (0, 1) ∉ T.openTube
        rw [T.apply_mem_openTube_iff]
        simp
  have hσV : range σ = V := by
    refine hσ.range_eq_side he hVc hside hfr ?_ (p₀ := Canon.SolidTorus.core 1)
      (by simp [Canon.SolidTorus.openPart, Canon.SolidTorus.core]) hint
    rw [← range_comp, show σ ∘ Canon.SolidTorus.boundaryMap = (fun x => e (x, 0)) ∘ gb from
      funext hσb, gb.surjective.range_comp]
  obtain ⟨F, hFo, hFσ⟩ := id hσ
  obtain ⟨ψ₀, hψ₀, hψ₀r⟩ := exists_isOpenEmbedding_cutTorus
  have hψV : range (F ∘ ψ₀) ⊆ V := by
    rintro _ ⟨x, rfl⟩
    have hx : ψ₀ x ∈ range ψ₀ := mem_range_self x
    rw [hψ₀r] at hx
    rw [← hσV]
    exact ⟨((ψ₀ x).1, ⟨(ψ₀ x).2, mem_closedBall_zero_iff.2 hx.2.le⟩), hFσ _⟩
  have hLV : ∀ a, a ≠ i → range (L a) ⊆ V := by
    rintro a ha _ ⟨t, rfl⟩ ⟨x, hx, hxe⟩
    rw [← T.core a t] at hxe
    exact ha (T.injective hxe).1.symm
  have hLE : ∀ y ∈ L.carrier, y ∉ T.exterior := fun y hy h =>
    T.exterior_subset_coe_complement h hy
  have hothers : ∀ a, a ≠ i → range (L a) ⊆ range (F ∘ ψ₀) := by
    rintro a ha _ ⟨t, rfl⟩
    obtain ⟨x, hx⟩ := hσV.superset (hLV a ha (mem_range_self t))
    have hcar : L a t ∈ L.carrier := mem_iUnion.2 ⟨a, mem_range_self t⟩
    have hlt : ‖(x.2 : ℂ)‖ < 1 := by
      refine (mem_closedBall_zero_iff.1 x.2.2).lt_of_ne fun h1 => hLE _ hcar ?_
      have hxb : x = Canon.SolidTorus.boundaryMap (x.1, ⟨x.2, mem_sphere_zero_iff_norm.2 h1⟩) :=
        rfl
      rw [← hx, hxb, hσb]
      exact T.boundaryTorus_subset_exterior i (hmid ▸ mem_range_self _)
    have h1 : x.1 ≠ 1 := fun h1 => hLE _ hcar (by
      rw [← hx, show x = (1, x.2) from Prod.ext h1 rfl, hσd]
      show d₀ ((x.2 : ℂ), cst * 0) ∈ T.exterior
      rw [hdi _ (mem_closedBall_zero_iff.1 x.2.2)]
      exact hsub _)
    obtain ⟨v, hv⟩ : (x.1, (x.2 : ℂ)) ∈ range ψ₀ := hψ₀r ▸ ⟨h1, hlt⟩
    exact ⟨v, by rw [comp_apply, hv, ← hFσ, hx]⟩
  have hni : Disjoint (range (L i)) (range (F ∘ ψ₀)) := disjoint_left.2 <| by
    rintro _ ⟨t, rfl⟩ h
    refine hψV h ⟨(Circle.exp t, 0), ⟨trivial, mem_ball_self one_pos⟩, ?_⟩
    rw [T.circleTube_exp, T.core]
  exact Link.not_isIrreducible_complement_of_isOpenEmbedding (hFo.comp hψ₀)
    (disjoint_left.1 hni (mem_range_self 0)) (hothers k hik) fun a =>
      (eq_or_ne a i).elim (fun h => h ▸ Or.inr hni) fun h => Or.inl (hothers a h)

/-- In the exterior of a link with at least two components and irreducible complement the
boundary is π₁-injective. -/
theorem Tube.isPi1Injective_boundary_exterior (T : Tube L) (hn : 2 ≤ n)
    (hirr : Canon.IsIrreducible ↥L.complement) :
    Canon.IsPi1Injective (Canon.manifoldBoundary 3 ↥T.exterior) := by
  by_contra hnot
  obtain ⟨cs, hsm, -⟩ := T.exists_linkExteriorAtlas
  let _ : ChartedSpace (EuclideanHalfSpace 3) ↥T.exterior := cs
  have : IsManifold (𝓡∂ 3) ∞ ↥T.exterior := hsm
  have : CompactSpace ↥T.exterior := isCompact_iff_compactSpace.1 T.isCompact_exterior
  obtain ⟨φ, hφ, ⟨c, hc, hc0⟩, R, hR, hRn⟩ :=
    Canon.exists_disc_of_not_isPi1Injective_boundary hnot
  let rep : ℂ ≃ₗᵢ[ℝ] E2 := Complex.orthonormalBasisOneI.repr
  let eD : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : E2) 1 :=
    rep.toHomeomorph.subtype fun w => by simp
  let β := (orderIsoIooNegOneOne ℝ).toHomeomorph
  have hβ0 : β 0 = (⟨0, by simp⟩ : Ioo (-1 : ℝ) 1) := Subtype.ext (by
    simp [β, orderIsoIooNegOneOne, Set.codRestrict])
  let c' : closedBall (0 : ℂ) 1 × ℝ → ↥T.exterior := c ∘ (eD.trans hφ.toHomeomorph).prodCongr β
  have hc' : IsOpenEmbedding c' :=
    hc.comp ((eD.trans hφ.toHomeomorph).prodCongr β).isOpenEmbedding
  have hc'0 : ∀ w, c' (w, 0) = φ (eD w) := fun w => by
    show c (hφ.toHomeomorph (eD w), β 0) = _
    rw [hβ0, hc0]
    rfl
  -- where the disc meets the boundary
  have hbd : ∀ q, c' q ∈ Canon.manifoldBoundary 3 ↥T.exterior ↔ ‖(q.1 : ℂ)‖ = 1 := by
    intro q
    let W : closedBall (0 : ℂ) 1 × ℝ ≃ₜ closedBall (0 : E2) 1 × ℝ :=
      eD.prodCongr (Homeomorph.refl ℝ)
    have hW : IsOpenEmbedding (c' ∘ W.symm) := hc'.comp W.symm.isOpenEmbedding
    have : Nonempty (closedBall (0 : E2) 1 × ℝ) := ⟨W q⟩
    have h1 := Canon.OpenPartialHomeomorph.mem_manifoldBoundary_iff (n := 3)
      (hW.toOpenPartialHomeomorph _) (x := W q) (by simp)
    simp only [IsOpenEmbedding.toOpenPartialHomeomorph_apply, comp_apply,
      W.symm_apply_apply] at h1
    rw [← h1, (Canon.isTopologicalManifoldWithBoundary_closedBall
      (n := 2)).mem_manifoldBoundary_prod_real_iff, Canon.mem_manifoldBoundary_closedBall_iff]
    simp [W, eD]
  have hbdE : ∀ x : ↥T.exterior, x ∈ Canon.manifoldBoundary 3 ↥T.exterior ↔
      ∃ a, (x : S3) ∈ T.boundaryTorus a := fun x => by
    rw [← T.isTopologicalManifold_exterior.boundary_eq_other, T.boundary_exterior]
    simp
  -- the rim lies in one torus
  have hconn : IsPreconnected {q : closedBall (0 : ℂ) 1 × ℝ | ‖(q.1 : ℂ)‖ = 1} := by
    have : ConnectedSpace Circle :=
      Circle.exp_surjective.connectedSpace Circle.exp.continuous
    convert isPreconnected_range (f := fun q : Circle × ℝ =>
      ((⟨q.1, sphere_subset_closedBall q.1.2⟩ : closedBall (0 : ℂ) 1), q.2)) (by fun_prop) using 1
    ext q
    exact ⟨fun h => ⟨(⟨q.1, mem_sphere_zero_iff_norm.2 h⟩, q.2), rfl⟩,
      fun ⟨p, hp⟩ => hp ▸ Circle.norm_coe p.1⟩
  let p₁ : closedBall (0 : ℂ) 1 × ℝ := (⟨1, by simp⟩, 0)
  obtain ⟨i, hi⟩ := (hbdE _).1 ((hbd p₁).2 (by simp [p₁]))
  have hclosed : ∀ a, IsClosed (T.boundaryTorus a) := fun a => by
    rw [T.boundaryTorus_eq_circleTube_image]
    exact ((isCompact_univ.prod (isCompact_sphere (0 : ℂ) 1)).image
      (T.isOpenEmbedding_circleTube a).continuous).isClosed
  have hone : ∀ q, ‖(q.1 : ℂ)‖ = 1 → (c' q : S3) ∈ T.boundaryTorus i := by
    have hsub := isPreconnected_closed_iff.1 (hconn.image (fun q => (c' q : S3))
      (continuous_subtype_val.comp hc'.continuous).continuousOn) (T.boundaryTorus i)
      (⋃ a ∈ {a | a ≠ i}, T.boundaryTorus a) (hclosed i)
      ((toFinite _).isClosed_biUnion fun a _ => hclosed a) (by
        rintro _ ⟨q, hq, rfl⟩
        obtain ⟨a, ha⟩ := (hbdE _).1 ((hbd q).2 hq)
        rcases eq_or_ne a i with rfl | h
        · exact Or.inl ha
        · exact Or.inr (mem_biUnion (show a ∈ {a | a ≠ i} from h) ha))
      ⟨_, mem_image_of_mem _ (show ‖(p₁.1 : ℂ)‖ = 1 by simp [p₁]), hi⟩
    intro q hq
    by_contra hqi
    obtain ⟨a, ha⟩ := (hbdE _).1 ((hbd q).2 hq)
    have hai : a ≠ i := fun h => hqi (h ▸ ha)
    obtain ⟨y, -, hy, hy'⟩ := hsub ⟨_, mem_image_of_mem _ hq, mem_biUnion hai ha⟩
    obtain ⟨b, hb, hyb⟩ := mem_iUnion₂.1 hy'
    obtain ⟨x, -, rfl⟩ := hy
    obtain ⟨z, -, hz⟩ := hyb
    exact hb (T.injective hz).1
  obtain ⟨k, hk⟩ : ∃ k : Fin n, k ≠ i :=
    Fintype.exists_ne_of_one_lt_card (by rw [Fintype.card_fin]; omega) i
  refine T.not_isIrreducible_of_disc hk (c₁ := fun q => (c' q : S3))
    (IsEmbedding.subtypeVal.comp hc'.isEmbedding) (fun q => (c' q).2) (fun q => ⟨fun h =>
      (hbd q).1 ((hbdE _).2 ⟨i, h⟩), hone q⟩) (fun U hU => ?_) (fun γ hγ hnull => hRn ?_) hirr
  · obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1 (hc'.isOpenMap U hU)
    refine ⟨O, hO, ?_⟩
    show (fun q => (c' q : S3)) '' U = _
    rw [← image_image (Subtype.val : ↥T.exterior → S3), ← hOe, Subtype.image_preimage_coe,
      inter_comm]
  -- the rim is null-homotopic in the boundary if it is in its torus
  · have hjT : ∀ x : Canon.Torus, T.circleTube i (x.1, (x.2 : ℂ)) ∈ T.boundaryTorus i :=
      fun x => by
        rw [T.boundaryTorus_eq_circleTube_image]
        exact ⟨_, ⟨trivial, mem_sphere_zero_iff_norm.2 (Circle.norm_coe x.2)⟩, rfl⟩
    let jT : C(Canon.Torus, Canon.manifoldBoundary 3 ↥T.exterior) :=
      ⟨fun x => ⟨⟨T.circleTube i (x.1, (x.2 : ℂ)), T.boundaryTorus_subset_exterior i (hjT x)⟩,
        (hbdE _).2 ⟨i, hjT x⟩⟩,
        (((T.isOpenEmbedding_circleTube i).continuous.comp (by fun_prop)).subtype_mk _).subtype_mk
          _⟩
    let toC : C(sphere (0 : E2) 1, Circle) := ⟨fun u => ⟨rep.symm u,
      mem_sphere_zero_iff_norm.2 ((rep.symm.norm_map _).trans (mem_sphere_zero_iff_norm.1 u.2))⟩,
      by fun_prop⟩
    convert (hnull.comp_right jT).comp_left toC using 1
    refine ContinuousMap.ext fun u => Subtype.ext (Subtype.ext ?_)
    show ((R u : ↥T.exterior) : S3) = T.circleTube i ((γ (toC u)).1, ((γ (toC u)).2 : ℂ))
    rw [hγ, hc'0, hR]
    refine congrArg (fun w => (φ w : S3)) (Subtype.ext ?_)
    exact (rep.apply_symm_apply _).symm

/-- In the complement of a link with at least two components and irreducible complement every
boundary torus of a tube is π₁-injective. -/
theorem Tube.isPi1Injective_boundaryTorus_complement (T : Tube L) (hn : 2 ≤ n)
    (hirr : Canon.IsIrreducible ↥L.complement) (i : Fin n) :
    Canon.IsPi1Injective (Subtype.val ⁻¹' T.boundaryTorus i : Set ↥L.complement) := by
  classical
  intro x
  let S : Set ↥L.complement := Subtype.val ⁻¹' T.boundaryTorus i
  let bd : Set ↥T.exterior := Canon.manifoldBoundary 3 ↥T.exterior
  have hbd : bd = Subtype.val ⁻¹' ⋃ a, T.boundaryTorus a := by
    show Canon.manifoldBoundary 3 _ = _
    rw [← T.isTopologicalManifold_exterior.boundary_eq_other, T.boundary_exterior]
  let a : C(S, bd) := ⟨fun y => ⟨⟨y.1.1, T.boundaryTorus_subset_exterior i y.2⟩,
    hbd ▸ mem_iUnion.2 ⟨i, y.2⟩⟩, by fun_prop⟩
  -- the torus is a retract of the boundary
  have hclosed : ∀ b, IsClosed (T.boundaryTorus b) := fun b => by
    rw [T.boundaryTorus_eq_circleTube_image]
    exact ((isCompact_univ.prod (isCompact_sphere (0 : ℂ) 1)).image
      (T.isOpenEmbedding_circleTube b).continuous).isClosed
  have hin : ∀ y : bd, ((y : ↥T.exterior) : S3) ∈ T.boundaryTorus i →
      (⟨((y : ↥T.exterior) : S3), T.exterior_subset_coe_complement (y : ↥T.exterior).2⟩ :
        ↥L.complement) ∈ S := fun y hy => hy
  let r : bd → S := fun y => if hy : _ then ⟨_, hin y hy⟩ else x
  have hr : ∀ y hy, r y = ⟨_, hin y hy⟩ := fun y hy => dif_pos hy
  have hrc : Continuous r := by
    set A : Set bd := (fun y : bd => ((y : ↥T.exterior) : S3)) ⁻¹' T.boundaryTorus i
    have hA : IsClosed A := (hclosed i).preimage (by fun_prop)
    have hAo : IsOpen A := by
      refine isClosed_compl_iff.1 ?_
      have : Aᶜ = (fun y : bd => ((y : ↥T.exterior) : S3)) ⁻¹'
          ⋃ b ∈ {b | b ≠ i}, T.boundaryTorus b := by
        ext y
        constructor
        · intro hy
          obtain ⟨b, hb⟩ := mem_iUnion.1 (hbd.subset y.2)
          exact mem_biUnion (show b ∈ {b | b ≠ i} from fun h => hy (by subst h; exact hb)) hb
        · intro hy hyi
          obtain ⟨b, hb, hyb⟩ := mem_iUnion₂.1 hy
          obtain ⟨z, -, hz⟩ := hyb
          obtain ⟨z', -, hz'⟩ := hyi
          exact hb (T.injective (hz.trans hz'.symm)).1
      rw [this]
      exact ((toFinite _).isClosed_biUnion fun b _ => hclosed b).preimage (by fun_prop)
    have h1 : ContinuousOn r A := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine Continuous.congr ?_ fun y => (hr y.1 y.2).symm
      fun_prop
    have h2 : ContinuousOn r Aᶜ :=
      (continuousOn_const (c := x)).congr fun y hy => dif_neg hy
    rw [← continuousOn_univ, ← union_compl_self A]
    exact h1.union_of_isClosed h2 hA (isClosed_compl_iff.2 hAo)
  have ha : Injective (FundamentalGroup.map a x) :=
    Canon.fundamentalGroup_map_injective_of_comp (g := ⟨r, hrc⟩) (by
      rw [show (⟨r, hrc⟩ : C(bd, S)).comp a = ContinuousMap.id S from
        ContinuousMap.ext fun y => hr (a y) y.2]
      exact Canon.fundamentalGroup_map_id_injective x)
  have hE : Injective (FundamentalGroup.map
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(bd, ↥T.exterior)).comp a) x) := fun p q h => by
    rw [Canon.fundamentalGroup_map_comp_apply, Canon.fundamentalGroup_map_comp_apply] at h
    exact ha (T.isPi1Injective_boundary_exterior hn hirr (a x) h)
  refine Canon.fundamentalGroup_map_injective_of_comp (g := T.exteriorRetraction) ?_
  rwa [show T.exteriorRetraction.comp (⟨Subtype.val, continuous_subtype_val⟩ : C(S, ↥L.complement))
    = (⟨Subtype.val, continuous_subtype_val⟩ : C(bd, ↥T.exterior)).comp a from
    ContinuousMap.ext fun y => T.exteriorRetraction_exteriorInclusion
      ⟨y.1.1, T.boundaryTorus_subset_exterior i y.2⟩]

end Knot

end
