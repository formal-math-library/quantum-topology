/-
The double of a surface has twice as many boundary circles on a torus.
-/
import Canon.Bridge.Proofs.Knot.SlopeCurve
import Canon.Bridge.Proofs.Manifold3.DoubleCircles
import Canon.Surface.BoundaryComponents
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Counting the boundary circles of the double of a surface

Let `D` be the boundary of a tubular neighbourhood of a surface `S` in a 3-manifold whose boundary
is a torus, on which `S` and `D` have circles of one slope.  The foot of a circle of `D` runs
around a circle of `S` with degree one up to sign, so each circle of `S` lies under two circles of
`D`.

## Main results

* `Circle.bijective_of_isLocallyInjective_of_natAbs_degree`
* `Manifold3.natCard_connectedComponents_of_sheets`
* `Manifold3.numBoundaryComponents_eq_natCard`
* `Manifold3.TubularBoundary.natCard_boundaryCircles`
-/

open Set Function Topology

noncomputable section

namespace Circle

/-- A locally injective map of the circle to itself of degree one up to sign is bijective. -/
theorem bijective_of_isLocallyInjective_of_natAbs_degree {f : C(Circle, Circle)}
    (hf : IsLocallyInjective f) (hd : (degree f).natAbs = 1) : Bijective f := by
  obtain ⟨F, hF⟩ := exists_lift f
  -- a lift is injective, having no interior extremum
  have hloc : ∀ t : ℝ, ∃ δ > 0, InjOn F (Ioo (t - δ) (t + δ)) := fun t => by
    obtain ⟨U, hU, htU, hinj⟩ := hf (Circle.exp t)
    obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 (hU.preimage Circle.exp.continuous) t htU
    rw [Real.ball_eq_Ioo] at hδU
    refine ⟨min δ Real.pi, lt_min hδ Real.pi_pos, fun a ha b hb hab => ?_⟩
    have hmem : ∀ u ∈ Ioo (t - min δ Real.pi) (t + min δ Real.pi), Circle.exp u ∈ U := fun u hu =>
      hδU ⟨by linarith [hu.1, min_le_left δ Real.pi], by linarith [hu.2, min_le_left δ Real.pi]⟩
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1
      (hinj (hmem a ha) (hmem b hb) (by rw [← hF, ← hF, hab]))
    have hm0 : m = 0 := by
      have hπ := min_le_right δ Real.pi
      have h1 : (m : ℝ) < 1 := by nlinarith [ha.2, hb.1, Real.pi_pos]
      have h2 : (-1 : ℝ) < m := by nlinarith [ha.1, hb.2, Real.pi_pos]
      have h3 : m < 1 := by exact_mod_cast h1
      have h4 : (-1 : ℤ) < m := by exact_mod_cast h2
      omega
    simpa [hm0] using hm
  have hFi : Injective F := by
    refine Injective.of_eq_imp_le fun {a b} hab => ?_
    by_contra! hlt
    obtain ⟨c, hc, hext⟩ := exists_Ioo_extr_on_Icc hlt F.continuous.continuousOn hab.symm
    obtain ⟨δ, hδ, hi⟩ := hloc c
    set r := min δ (min (c - b) (a - c)) with hr
    have hr0 : 0 < r := lt_min hδ (lt_min (by linarith [hc.1]) (by linarith [hc.2]))
    have hr1 : r ≤ δ := min_le_left _ _
    have hr2 : r ≤ c - b := (min_le_right _ _).trans (min_le_left _ _)
    have hr3 : r ≤ a - c := (min_le_right _ _).trans (min_le_right _ _)
    have hsub : ∀ u ∈ Ioo (c - r) (c + r), u ∈ Icc b a := fun u hu =>
      ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hmid : c ∈ Ioo (c - r) (c + r) := ⟨by linarith, by linarith⟩
    have hup : c + r / 2 ∈ Ioo (c - r) (c + r) := ⟨by linarith, by linarith⟩
    have hdown : c - r / 2 ∈ Ioo (c - r) (c + r) := ⟨by linarith, by linarith⟩
    have hcont : ContinuousOn F (Ioo (c - r) (c + r)) := F.continuous.continuousOn
    rcases hcont.strictMonoOn_of_injOn_Ioo (by linarith)
        (hi.mono (Ioo_subset_Ioo (by linarith) (by linarith))) with hm | hm <;>
      rcases hext with hx | hx
    · exact (hm hdown hmid (by linarith)).not_ge (hx (hsub _ hdown))
    · exact (hm hmid hup (by linarith)).not_ge (hx (hsub _ hup))
    · exact (hm hmid hup (by linarith)).not_ge (hx (hsub _ hup))
    · exact (hm hdown hmid (by linarith)).not_ge (hx (hsub _ hdown))
  have hshift : ∀ (t : ℝ) (k : ℤ), F (t + k * degree f * (2 * Real.pi)) =
      F t + k * (2 * Real.pi) := fun t k => by
    have h1 := lift_add_int_mul F.continuous hF t (k * degree f)
    have h2 : degree f * degree f = 1 := by
      rw [← Int.natAbs_mul_self' (degree f), hd]
      rfl
    have h3 : (degree f : ℝ) * degree f = 1 := by exact_mod_cast h2
    push_cast at h1
    rw [h1]
    linear_combination (k : ℝ) * (2 * Real.pi) * h3
  refine ⟨fun z w hzw => ?_, fun z => ?_⟩
  · obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    obtain ⟨t, rfl⟩ := Circle.exp_surjective w
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((hF s).trans (hzw.trans (hF t).symm))
    rw [← hshift] at hm
    exact Circle.exp_eq_exp.2 ⟨m * degree f, by rw [hFi hm]; push_cast; ring⟩
  · obtain ⟨u, rfl⟩ := Circle.exp_surjective z
    obtain ⟨k, hk⟩ := exists_int_gt ((|u - F 0|) / (2 * Real.pi))
    rw [div_lt_iff₀ (by positivity)] at hk
    have hlo := hshift 0 (-k)
    have hhi := hshift 0 k
    push_cast at hlo
    have hu : u ∈ Icc (F 0 - k * (2 * Real.pi)) (F 0 + k * (2 * Real.pi)) :=
      ⟨by linarith [neg_abs_le (u - F 0)], by linarith [le_abs_self (u - F 0)]⟩
    obtain ⟨v, rfl⟩ : u ∈ range F := by
      refine intermediate_value_univ (0 + -(k : ℝ) * degree f * (2 * Real.pi))
        (0 + (k : ℝ) * degree f * (2 * Real.pi)) F.continuous ?_
      rw [hlo, hhi]
      exact ⟨by linarith [hu.1], hu.2⟩
    exact ⟨Circle.exp v, (hF v).symm⟩

end Circle

namespace Manifold3

/-- A surjection whose fibres are the pairs of a fixed point free map, one-to-one on each
component and taking it onto a component, doubles the number of components. -/
theorem natCard_connectedComponents_of_sheets {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] {p : A → B} (hp : Continuous p) (hps : Surjective p) {σ : A → A}
    (hσ : Continuous σ) (hfix : ∀ a, σ a ≠ a) (hfib : ∀ a b, p a = p b ↔ b = a ∨ b = σ a)
    (hinj : ∀ a, InjOn p (connectedComponent a))
    (hsurj : ∀ a, connectedComponent (p a) ⊆ p '' connectedComponent a) :
    Nat.card (ConnectedComponents A) = 2 * Nat.card (ConnectedComponents B) := by
  classical
  choose s hs using hps
  have hpσ : ∀ a, p (σ a) = p a := fun a => ((hfib a (σ a)).2 (Or.inr rfl)).symm
  let P := hp.connectedComponentsMap
  let Sw := hσ.connectedComponentsMap
  have hPs : ∀ b : B, P (ConnectedComponents.mk (s b)) = ConnectedComponents.mk b := fun b =>
    congrArg ConnectedComponents.mk (hs b)
  let sec : ConnectedComponents B → ConnectedComponents A := fun c =>
    ConnectedComponents.mk (s (surjInv ConnectedComponents.surjective_coe c))
  have hsec : ∀ c, P (sec c) = c := fun c =>
    (hPs _).trans (surjInv_eq ConnectedComponents.surjective_coe c)
  have hPσ : ∀ c, P (Sw c) = P c := fun c => by
    obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe c
    exact congrArg ConnectedComponents.mk (hpσ a)
  have hfree : ∀ c, Sw c ≠ c := fun c e => by
    obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe c
    exact hfix a (hinj a (ConnectedComponents.coe_eq_coe'.1 e) mem_connectedComponent (hpσ a))
  have hfibre : ∀ c d, P c = P d → d = c ∨ d = Sw c := fun c d e => by
    obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨b, rfl⟩ := ConnectedComponents.surjective_coe d
    obtain ⟨a', ha', e'⟩ := hsurj a (ConnectedComponents.coe_eq_coe'.1
      (show ConnectedComponents.mk (p b) = ConnectedComponents.mk (p a) from e.symm))
    have hca : ConnectedComponents.mk a' = ConnectedComponents.mk a :=
      ConnectedComponents.coe_eq_coe'.2 ha'
    rcases (hfib a' b).1 e' with rfl | rfl
    · exact Or.inl hca
    · exact Or.inr (congrArg Sw hca)
  let φ : ConnectedComponents B × Bool → ConnectedComponents A := fun q =>
    if q.2 then sec q.1 else Sw (sec q.1)
  have hPφ : ∀ q, P (φ q) = q.1 := fun q => by
    by_cases h : q.2 <;> simp [φ, h, hsec, hPσ]
  have hφ : Bijective φ := by
    refine ⟨fun q q' e => ?_, fun c => ?_⟩
    · have h1 : q.1 = q'.1 := by rw [← hPφ q, ← hPφ q', e]
      obtain ⟨c, b⟩ := q
      obtain ⟨c', b'⟩ := q'
      obtain rfl : c = c' := h1
      cases b <;> cases b' <;> simp [φ] at e
      · rfl
      · exact absurd e (hfree _)
      · exact absurd e.symm (hfree _)
      · rfl
    · rcases hfibre (sec (P c)) c (hsec _) with h | h
      · exact ⟨(P c, true), h.symm⟩
      · exact ⟨(P c, false), h.symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective φ hφ), Nat.card_prod,
    Nat.card_eq_fintype_card (α := Bool),
    Fintype.card_bool, mul_comm]

variable {M : Type*} [TopologicalSpace M] {S D : Set M}

/-- The boundary components of a proper surface are the components in which it meets a torus
that is the boundary of the manifold. -/
theorem numBoundaryComponents_eq_natCard [T2Space M] [CompactSpace M]
    (hS : TopManifold.IsProperSubmanifold 3 2 S) {T : Canon.Torus → M} (hT : IsEmbedding T)
    (hTr : range T = TopManifold.boundary 3 M) :
    Surface.numBoundaryComponents ↥S = Nat.card (ConnectedComponents (T ⁻¹' S)) := by
  let f : ↥(T ⁻¹' S) → TopManifold.boundary 2 ↥S := fun t =>
    ⟨⟨T t, t.2⟩, (hS.mem_boundary_subtype_iff _).2 (hTr ▸ mem_range_self t.1)⟩
  have hf : Continuous f :=
    ((hT.continuous.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  have hinj : Injective f := fun a b e =>
    Subtype.ext (hT.injective (congrArg (fun z => (z.1 : M)) e))
  have hsurj : Surjective f := by
    rintro ⟨⟨x, hx⟩, hxb⟩
    obtain ⟨t, rfl⟩ : x ∈ range T := hTr ▸ (hS.mem_boundary_subtype_iff _).1 hxb
    exact ⟨⟨t, hx⟩, rfl⟩
  have : CompactSpace ↥(T ⁻¹' S) :=
    isCompact_iff_compactSpace.1 (hS.2.1.preimage hT.continuous).isCompact
  let e := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩) hf
  refine Nat.card_congr
    { toFun := e.symm.continuous.connectedComponentsMap
      invFun := e.continuous.connectedComponentsMap
      left_inv := fun c => by
        obtain ⟨t, rfl⟩ := ConnectedComponents.surjective_coe c
        exact congrArg _ (e.apply_symm_apply t)
      right_inv := fun c => by
        obtain ⟨t, rfl⟩ := ConnectedComponents.surjective_coe c
        exact congrArg _ (e.symm_apply_apply t) }

namespace TubularBoundary

variable {τ : D → D} {h : D × unitInterval → M}

/-- On a boundary torus the double meets twice as many circles as the surface. -/
theorem natCard_boundaryCircles [T2Space M] (_hM : TopManifold.IsTopologicalManifold 3 M)
    (hSp : TopManifold.IsProperSubmanifold 3 2 S) (hDp : TopManifold.IsProperSubmanifold 3 2 D)
    (hτ : Continuous τ) (hfix : ∀ x, τ x ≠ x) (hh : Continuous h) (hcl : IsClosedMap h)
    (h1 : ∀ x, h (x, 1) = x)
    (hinj : ∀ x y s t, h (x, s) = h (y, t) ↔ s = t ∧ (x = y ∨ (s = 0 ∧ y = τ x)))
    (hS : range (fun x => h (x, 0)) = S) (hfr : frontier (range h) = D)
    {T : Canon.Torus → M} (hT : IsEmbedding T) (hTr : range T = TopManifold.boundary 3 M)
    {r : ℚ} (hrepS : ∀ a ∈ T ⁻¹' S, (Canon.Slope.ofRat (r : OnePoint ℚ)).IsRepresentedBy
      (connectedComponentIn (T ⁻¹' S) a))
    (hrepD : ∀ a ∈ T ⁻¹' D, (Canon.Slope.ofRat (r : OnePoint ℚ)).IsRepresentedBy
      (connectedComponentIn (T ⁻¹' D) a)) :
    Nat.card (ConnectedComponents (T ⁻¹' D)) = 2 * Nat.card (ConnectedComponents (T ⁻¹' S)) := by
  have hbd : ∀ x : D, (x : M) ∈ TopManifold.boundary 3 M ↔ h (x, 0) ∈ TopManifold.boundary 3 M :=
    coe_mem_boundary_iff hSp hDp hτ hfix hh hcl hinj hS
  have hfoot : ∀ x, h (τ x, 0) = h (x, 0) := fun x =>
    ((hinj x (τ x) 0 0).2 ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩).symm
  -- segments and exchange on the torus
  have hseg : ∀ (a : T ⁻¹' D) (s : unitInterval), h (⟨T a, a.2⟩, s) ∈ range T := fun a s => by
    rw [hTr]
    exact segment_mem_boundary hSp hDp hτ hfix hh hcl h1 hinj hS hfr
      (hTr ▸ mem_range_self a.1) s
  choose H hH using hseg
  have hτT : ∀ a : T ⁻¹' D, (τ ⟨T a, a.2⟩ : M) ∈ range T := fun a => by
    rw [hTr, hbd, hfoot, ← hbd, ← hTr]
    exact mem_range_self a.1
  choose σ₀ hσ₀ using hτT
  have hHc : Continuous fun p : unitInterval × (T ⁻¹' D) => H p.2 p.1 := by
    rw [hT.continuous_iff]
    simp only [comp_def, hH]
    exact hh.comp ((((hT.continuous.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk
      _)).prodMk continuous_fst)
  let π : T ⁻¹' D → T ⁻¹' S := fun a => ⟨H a 0, by
    rw [mem_preimage, hH, ← hS]
    exact mem_range_self _⟩
  have hπc : Continuous π := (hHc.comp (Continuous.prodMk_right 0)).subtype_mk _
  let σ : T ⁻¹' D → T ⁻¹' D := fun a => ⟨σ₀ a, by rw [mem_preimage, hσ₀]; exact Subtype.coe_prop _⟩
  have hσc : Continuous σ := by
    refine Continuous.subtype_mk ?_ _
    rw [hT.continuous_iff]
    simp only [comp_def, hσ₀]
    exact continuous_subtype_val.comp
      (hτ.comp ((hT.continuous.comp continuous_subtype_val).subtype_mk _))
  have hσx : ∀ a, (⟨T (σ a).1, (σ a).2⟩ : D) = τ ⟨T a, a.2⟩ := fun a => Subtype.ext (hσ₀ a)
  have hinjD : ∀ a b : T ⁻¹' D, (⟨T a, a.2⟩ : D) = ⟨T b, b.2⟩ → a = b := fun a b e =>
    Subtype.ext (hT.injective (congrArg Subtype.val e))
  have hfib : ∀ a b, π a = π b ↔ b = a ∨ b = σ a := fun a b => by
    have hiff : π a = π b ↔ h (⟨T a, a.2⟩, 0) = h (⟨T b, b.2⟩, 0) := by
      rw [← hH, ← hH]
      exact ⟨fun e => congrArg (fun z => T z.1) e, fun e => Subtype.ext (hT.injective e)⟩
    rw [hiff, hinj]
    constructor
    · rintro ⟨-, e | ⟨-, e⟩⟩
      · exact Or.inl (hinjD _ _ e.symm)
      · exact Or.inr (hinjD _ _ (e.trans (hσx a).symm))
    · rintro (rfl | rfl)
      · exact ⟨rfl, Or.inl rfl⟩
      · exact ⟨rfl, Or.inr ⟨rfl, hσx a⟩⟩
  have hσfix : ∀ a, σ a ≠ a := fun a e =>
    hfix ⟨T a, a.2⟩ ((hσx a).symm.trans (Subtype.ext (congrArg (fun z => T z.1) e)))
  have hπs : Surjective π := fun b => by
    obtain ⟨x, hx⟩ := hS.superset b.2
    obtain ⟨t, ht⟩ : (x : M) ∈ range T := by
      rw [hTr, hbd]
      show (fun y => h (y, 0)) x ∈ _
      rw [hx, ← hTr]
      exact mem_range_self b.1
    refine ⟨⟨t, by rw [mem_preimage, ht]; exact x.2⟩, Subtype.ext (hT.injective ?_)⟩
    show T (H _ 0) = _
    rw [hH]
    exact (congrArg (fun y => h (y, 0)) (Subtype.ext ht)).trans hx
  -- the foot of a circle runs once around a circle
  have hkey : ∀ a, InjOn π (connectedComponent a) ∧
      connectedComponent (π a) ⊆ π '' connectedComponent a := fun a => by
    obtain ⟨k, hk, hkr, hk1, hk2⟩ := Knot.exists_parametrisation_of_isRepresentedBy
      (h := Rat.isCoprime_num_den r) (hrepD a.1 a.2)
    obtain ⟨c, hc, hcr, hc1, hc2⟩ :=
      Knot.exists_parametrisation_of_isRepresentedBy (h := Rat.isCoprime_num_den r)
        (hrepS (π a).1 (π a).2)
    rw [connectedComponentIn_eq_image a.2] at hkr
    rw [connectedComponentIn_eq_image (π a).2] at hcr
    have hkA : ∀ z, ∃ a' ∈ connectedComponent a, a'.1 = k z := fun z =>
      hkr.subset (mem_range_self z)
    choose kA hkAC hkA using hkA
    have hkAc : Continuous kA := by
      rw [IsEmbedding.subtypeVal.continuous_iff, show Subtype.val ∘ kA = k from funext hkA]
      exact k.continuous
    have hce := (c.continuous.isClosedEmbedding hc).isEmbedding
    have hmem : ∀ z, (π (kA z)).1 ∈ range c := fun z => by
      rw [hcr]
      exact ⟨_, hπc.image_connectedComponent_subset a ⟨_, hkAC z, rfl⟩, rfl⟩
    choose g hg using hmem
    have hgc : Continuous g := by
      rw [hce.continuous_iff, show c ∘ g = fun z => (π (kA z)).1 from funext hg]
      exact continuous_subtype_val.comp (hπc.comp hkAc)
    have hgli : IsLocallyInjective g := fun z => by
      obtain ⟨V, hV, hxV, hVi⟩ := (isLocalHomeomorph_proj hτ hfix hh hcl hinj hS).isLocallyInjective
        ⟨T (kA z).1, (kA z).2⟩
      refine ⟨(fun u => (⟨T (kA u).1, (kA u).2⟩ : D)) ⁻¹' V, hV.preimage
        ((hT.continuous.comp (continuous_subtype_val.comp hkAc)).subtype_mk _), hxV,
        fun u hu v hv e => hk ?_⟩
      have e2 : π (kA u) = π (kA v) := Subtype.ext (by rw [← hg, ← hg, e])
      have e3 := hVi hu hv (Subtype.ext ((hH _ 0).symm.trans
        ((congrArg (fun w => T w.1) e2).trans (hH _ 0))))
      rw [← hkA, ← hkA]
      exact congrArg Subtype.val (hinjD _ _ e3)
    -- the degree of `g`
    have hhom : (c.comp ⟨g, hgc⟩).Homotopic k :=
      ⟨⟨⟨fun p => H (kA p.2) p.1, hHc.comp (continuous_fst.prodMk (hkAc.comp continuous_snd))⟩,
        fun z => (hg z).symm,
        fun z => hT.injective ((hH (kA z) 1).trans ((h1 _).trans (congrArg T (hkA z))))⟩⟩
    have hdeg : ∀ (π' : C(Canon.Torus, Circle)) (m : ℤ),
        (⟨fun z => z ^ m, by fun_prop⟩ : C(Circle, Circle)).Homotopic (π'.comp k) →
        (⟨fun z => z ^ m, by fun_prop⟩ : C(Circle, Circle)).Homotopic (π'.comp c) →
        m * Circle.degree ⟨g, hgc⟩ = m := fun π' m hk' hc' => by
      have e1 := Circle.degree_eq_of_homotopic ((ContinuousMap.Homotopic.refl π').comp hhom)
      rw [← ContinuousMap.comp_assoc, Circle.degree_comp, ← Circle.degree_eq_of_homotopic hk',
        ← Circle.degree_eq_of_homotopic hc', Circle.degree_zpow] at e1
      exact e1
    have hd : Circle.degree ⟨g, hgc⟩ = 1 := by
      have := hdeg ContinuousMap.fst _ hk1 hc1
      exact mul_left_cancel₀ (by exact_mod_cast r.den_nz : (r.den : ℤ) ≠ 0)
        (by rw [this, mul_one])
    have hb := Circle.bijective_of_isLocallyInjective_of_natAbs_degree (f := ⟨g, hgc⟩) hgli
      (by rw [hd]; rfl)
    have himg : ∀ b ∈ connectedComponent a, ∃ z, kA z = b := fun b hb' => by
      obtain ⟨z, hz⟩ := hkr.superset (mem_image_of_mem Subtype.val hb')
      exact ⟨z, Subtype.ext ((hkA z).trans hz)⟩
    refine ⟨fun b hb' b' hb'' e => ?_, fun b hb' => ?_⟩
    · obtain ⟨z, rfl⟩ := himg b hb'
      obtain ⟨z', rfl⟩ := himg b' hb''
      rw [hb.1 (hc ((hg z).trans ((congrArg Subtype.val e).trans (hg z').symm)))]
    · obtain ⟨u, hu⟩ := hcr.superset (mem_image_of_mem Subtype.val hb')
      obtain ⟨z, rfl⟩ := hb.2 u
      exact ⟨kA z, hkAC z, Subtype.ext ((hg z).symm.trans hu)⟩
  exact natCard_connectedComponents_of_sheets hπc hπs hσc hσfix hfib (fun a => (hkey a).1)
    fun a => (hkey a).2

end TubularBoundary

end Manifold3

end
