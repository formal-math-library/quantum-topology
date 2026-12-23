/-
Isomorphisms onto product bordisms of dimension one have one class of mapping cylinders.
-/
import Canon.Bridge.Proofs.Bord2.Geometry.CollarChart
import Canon.Lemmas.Analysis.InterpolationInverse
import Canon.Lemmas.Bordism.Oriented.TwoClassForget
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# Isomorphisms onto products

A bordism of dimension one which is diffeomorphic to the product of the interval with finitely many
points has no mapping classes relative to its boundary: an isomorphism of it moves every interval
within itself and is isotopic to the identity along the intervals.  Hence all isomorphisms onto it
have the same class of mapping cylinders.

## Main results

* `Bridge.Bord2.ofDiffeo_eq_of_product`, `Bridge.Bord2.ofDiffeo_eq_of_product_oriented`.
-/

open Set Filter Topology Manifold Function
open scoped Manifold ContDiff

noncomputable section

namespace Bridge.Bord2

variable {A : Type} [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) A]

/-- A manifold of dimension `0` is discrete. -/
theorem discreteTopology_points : DiscreteTopology A := by
  have : Subsingleton (EuclideanSpace ℝ (Fin 0)) := ⟨fun a b => by ext i; exact i.elim0⟩
  exact ChartedSpace.discreteTopology (EuclideanSpace ℝ (Fin 0)) A

/-- A family of maps indexed by the points of a discrete manifold is smooth as soon as each of
them is. -/
theorem contMDiff_of_slices [DiscreteTopology A] {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {Q : Type}
    [TopologicalSpace Q] [ChartedSpace H Q] {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {W : Type}
    [TopologicalSpace W] [ChartedSpace H' W] {f : Q × A → W}
    (h : ∀ x, ContMDiff I J ∞ fun q => f (q, x)) : ContMDiff (I.prod (𝓡 0)) J ∞ f := by
  rintro ⟨q, x⟩
  refine ((h x q).comp (q, x) contMDiffAt_fst).congr_of_eventuallyEq ?_
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
    ((isOpen_discrete {x}).mem_nhds rfl)] with z hz
  show f z = f (z.1, x)
  rw [← show z.2 = x from hz]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 0)) A] in
/-- A self-map of the product of the interval with discrete points which fixes a neighbourhood
of the ends keeps the point. -/
theorem snd_eq_of_fix [DiscreteTopology A] {θ : Icc (0 : ℝ) 1 × A → Icc (0 : ℝ) 1 × A}
    (hθ : Continuous θ) {x : A}
    (h : θ (⟨0, left_mem_Icc.2 zero_le_one⟩, x) = (⟨0, left_mem_Icc.2 zero_le_one⟩, x))
    (u : Icc (0 : ℝ) 1) : (θ (u, x)).2 = x := by
  have hc : Continuous fun u : Icc (0 : ℝ) 1 => (θ (u, x)).2 :=
    continuous_snd.comp (hθ.comp (by fun_prop))
  exact (PreconnectedSpace.constant inferInstance hc : (θ (u, x)).2 =
    (θ (⟨0, left_mem_Icc.2 zero_le_one⟩, x)).2).trans (congrArg Prod.snd h)

/-- The function on the line by which a self-map of the product moves one interval, continued by
the identity. -/
def lineFunction (θ : Icc (0 : ℝ) 1 × A → Icc (0 : ℝ) 1 × A) (x : A) (t : ℝ) : ℝ :=
  if h : t ∈ Icc (0 : ℝ) 1 then ((θ (⟨t, h⟩, x)).1 : ℝ) else t

omit [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) A] in
/-- On the interval the function of a line is the self-map. -/
theorem lineFunction_coe (θ : Icc (0 : ℝ) 1 × A → Icc (0 : ℝ) 1 × A) (x : A)
    (u : Icc (0 : ℝ) 1) : lineFunction θ x u = ((θ (u, x)).1 : ℝ) :=
  dif_pos u.2

/-- The function of a line is smooth. -/
theorem contDiff_lineFunction {θ : Icc (0 : ℝ) 1 × A → Icc (0 : ℝ) 1 × A}
    (hθ : ContMDiff ((𝓡∂ 1).prod (𝓡 0)) ((𝓡∂ 1).prod (𝓡 0)) ∞ θ) {x : A}
    (h₀ : ∀ᶠ u in 𝓝 (⟨0, left_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1), θ (u, x) = (u, x))
    (h₁ : ∀ᶠ u in 𝓝 (⟨1, right_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1), θ (u, x) = (u, x)) :
    ContDiff ℝ ∞ (lineFunction θ x) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : t ∈ Ioo (0 : ℝ) 1
  · have h : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) ∞
        (fun t => ((θ (projIcc 0 1 zero_le_one t, x)).1 : ℝ)) (Icc 0 1) :=
      (contMDiff_subtypeVal_Icc.comp (contMDiff_fst.comp
        (hθ.comp (contMDiff_id.prodMk contMDiff_const)))).comp_contMDiffOn
          (contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1))
    refine (contMDiffAt_iff_contDiffAt.1 (h.contMDiffAt (Icc_mem_nhds ht.1 ht.2))
      ).congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    rw [lineFunction, dif_pos hs, projIcc_of_mem _ hs]
  · refine contDiffAt_id.congr_of_eventuallyEq ?_
    have key : ∀ z : Icc (0 : ℝ) 1, (∀ᶠ u in 𝓝 z, θ (u, x) = (u, x)) →
        ∀ᶠ s in 𝓝 (z : ℝ), ∀ hs : s ∈ Icc (0 : ℝ) 1, θ (⟨s, hs⟩, x) = (⟨s, hs⟩, x) :=
      fun z hz => by
        obtain ⟨V, hV, hVs⟩ := (nhds_subtype (s := Icc (0 : ℝ) 1) z ▸ hz : _)
        exact Filter.mem_of_superset hV fun s hs hs' => hVs (show ((⟨s, hs'⟩ : Icc (0 : ℝ) 1) : ℝ) ∈ V from hs)
    rcases lt_trichotomy t 0 with h | rfl | h
    · filter_upwards [eventually_lt_nhds h] with s hs
      exact dif_neg fun h => absurd h.1 (not_le.2 hs)
    · filter_upwards [key _ h₀] with s hs
      by_cases h : s ∈ Icc (0 : ℝ) 1
      · rw [lineFunction, dif_pos h, hs h, id]
      · exact dif_neg h
    rcases lt_trichotomy t 1 with h' | rfl | h'
    · exact absurd ⟨h, h'⟩ ht
    · filter_upwards [key _ h₁] with s hs
      by_cases h : s ∈ Icc (0 : ℝ) 1
      · rw [lineFunction, dif_pos h, hs h, id]
      · exact dif_neg h
    · filter_upwards [eventually_gt_nhds h'] with s hs
      exact dif_neg fun h => absurd h.2 (not_le.2 hs)

omit [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) A] in
/-- Left inverse self-maps which keep the point give left inverse functions of the lines. -/
theorem lineFunction_leftInverse {θ θ' : Icc (0 : ℝ) 1 × A → Icc (0 : ℝ) 1 × A} {x : A}
    (h : LeftInverse θ' θ) (hsnd : ∀ u, (θ (u, x)).2 = x) :
    LeftInverse (lineFunction θ' x) (lineFunction θ x) := by
  intro t
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · rw [lineFunction_coe θ x ⟨t, ht⟩, lineFunction_coe θ' x]
    have e : ((θ (⟨t, ht⟩, x)).1, x) = θ (⟨t, ht⟩, x) := Prod.ext rfl (hsnd _).symm
    rw [e]
    exact congrArg (fun z : Icc (0 : ℝ) 1 × A => (z.1 : ℝ)) (h (⟨t, ht⟩, x))
  · rw [show lineFunction θ x t = t from dif_neg ht]
    exact dif_neg ht

variable {M N : Unoriented.BordismB.ClosedManifold 0}

/-- An isomorphism of a product bordism moves each interval by an increasing diffeomorphism of
the line which is the identity outside the interval. -/
theorem exists_lineMaps {T : Unoriented.BordismB M N} [DiscreteTopology A]
    (c : (Icc (0 : ℝ) 1 × A) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 0), 𝓡∂ 1⟯ T.carrier)
    (q : Unoriented.BordismB.CollarDiffeo T T) : ∃ L : A → ℝ → ℝ,
      (∀ x, ContDiff ℝ ∞ (L x)) ∧ (∀ x t, 0 < deriv (L x) t) ∧
      (∀ x t, t ≤ 0 → L x t = t) ∧ (∀ x t, 1 ≤ t → L x t = t) ∧
      ∀ x (u : Icc (0 : ℝ) 1), ∃ v : Icc (0 : ℝ) 1, (v : ℝ) = L x u ∧ q (c (u, x)) = c (v, x) := by
  set θ : Icc (0 : ℝ) 1 × A → Icc (0 : ℝ) 1 × A := fun p => c.symm (q (c p))
  set θ' : Icc (0 : ℝ) 1 × A → Icc (0 : ℝ) 1 × A := fun p => c.symm (q.toDiffeomorph.symm (c p))
  have hθ : ContMDiff ((𝓡∂ 1).prod (𝓡 0)) ((𝓡∂ 1).prod (𝓡 0)) ∞ θ :=
    c.symm.contMDiff.comp (q.toDiffeomorph.contMDiff.comp c.contMDiff)
  have hθ' : ContMDiff ((𝓡∂ 1).prod (𝓡 0)) ((𝓡∂ 1).prod (𝓡 0)) ∞ θ' :=
    c.symm.contMDiff.comp (q.toDiffeomorph.symm.contMDiff.comp c.contMDiff)
  have hl : LeftInverse θ' θ := fun p => by simp [θ, θ']
  obtain ⟨ε₁, hε₁, hin⟩ := q.inCollar
  obtain ⟨ε₂, hε₂, hout⟩ := q.outCollar
  set U : Set T.carrier :=
    T.inCollar '' {p | p.1.1 0 < ε₁} ∪ T.outCollar '' {p | p.1.1 0 < ε₂}
  have hUo : IsOpen U :=
    (T.isLocalDiffeomorph_inCollar.isOpenMap _ (isOpen_lt
      (continuous_halfLineCoord.comp continuous_fst) continuous_const)).union
    (T.isLocalDiffeomorph_outCollar.isOpenMap _ (isOpen_lt
      (continuous_halfLineCoord.comp continuous_fst) continuous_const))
  have hfix : ∀ z ∈ U, q z = z := by
    rintro z (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact hin p hp
    · exact hout p hp
  have hend : ∀ (e : Icc (0 : ℝ) 1) (x : A), (e : ℝ) = 0 ∨ (e : ℝ) = 1 →
      ∀ᶠ u in 𝓝 e, θ (u, x) = (u, x) ∧ θ' (u, x) = (u, x) := by
    intro e x he
    have hb : c (e, x) ∈ U := by
      have h : c (e, x) ∈ (𝓡∂ 1).boundary T.carrier := by
        have h : (e, x) ∈ ((𝓡∂ 1).prod (𝓡 0)).boundary (Icc (0 : ℝ) 1 × A) := by
          rw [ModelWithCorners.boundary_prod, boundary_Icc]
          exact Or.inr ⟨he.imp (fun h => Subtype.ext h) fun h => Subtype.ext h, mem_univ _⟩
        rwa [← c.isLocalDiffeomorph.preimage_boundary (by simp)] at h
      rw [T.boundary_eq] at h
      rcases h with ⟨p, hp, hp'⟩ | ⟨p, hp, hp'⟩
      · exact Or.inl ⟨p, show p.1.1 0 < ε₁ by rw [show p.1.1 0 = 0 from hp]; exact hε₁, hp'⟩
      · exact Or.inr ⟨p, show p.1.1 0 < ε₂ by rw [show p.1.1 0 = 0 from hp]; exact hε₂, hp'⟩
    have hc : Continuous fun u : Icc (0 : ℝ) 1 => c (u, x) :=
      c.continuous.comp (continuous_id.prodMk continuous_const)
    filter_upwards [hc.continuousAt.preimage_mem_nhds (hUo.mem_nhds hb)] with u hu
    have hq : q (c (u, x)) = c (u, x) := hfix _ hu
    refine ⟨(congrArg c.symm hq).trans (c.symm_apply_apply _), ?_⟩
    exact (congrArg c.symm ((congrArg q.toDiffeomorph.symm hq.symm).trans
      (q.toDiffeomorph.symm_apply_apply _))).trans (c.symm_apply_apply _)
  have hsnd : ∀ u x, (θ (u, x)).2 = x := fun u x =>
    snd_eq_of_fix hθ.continuous (hend _ x (Or.inl rfl)).self_of_nhds.1 u
  refine ⟨lineFunction θ, fun x => contDiff_lineFunction hθ ((hend _ x (Or.inl rfl)).mono
    fun _ h => h.1) ((hend _ x (Or.inr rfl)).mono fun _ h => h.1), fun x t => ?_,
    fun x t ht => ?_, fun x t ht => ?_, fun x u => ?_⟩
  · have hL := contDiff_lineFunction hθ (x := x) ((hend _ x (Or.inl rfl)).mono fun _ h => h.1)
      ((hend _ x (Or.inr rfl)).mono fun _ h => h.1)
    have hK := contDiff_lineFunction hθ' (x := x) ((hend _ x (Or.inl rfl)).mono fun _ h => h.2)
      ((hend _ x (Or.inr rfl)).mono fun _ h => h.2)
    have hKL : lineFunction θ' x ∘ lineFunction θ x = id :=
      funext (lineFunction_leftInverse hl fun u => hsnd u x)
    have hne : ∀ t, deriv (lineFunction θ x) t ≠ 0 := by
      intro t h0
      have h1 := ((hK.differentiable (by simp)) (lineFunction θ x t)).hasDerivAt.comp t
        ((hL.differentiable (by simp)) t).hasDerivAt
      rw [hKL, h0, mul_zero] at h1
      exact one_ne_zero ((hasDerivAt_id t).unique h1)
    have h1 : deriv (lineFunction θ x) (-1) = 1 := by
      have h : lineFunction θ x =ᶠ[𝓝 (-1)] id := by
        filter_upwards [Iio_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with s hs
        exact dif_neg fun h => absurd h.1 (not_le.2 hs)
      rw [h.deriv_eq, deriv_id]
    by_contra hr
    obtain ⟨t₀, ht₀⟩ := mem_range_of_exists_le_of_exists_ge (hL.continuous_deriv (by simp))
      ⟨t, not_lt.1 hr⟩ ⟨-1, h1.symm ▸ zero_le_one⟩
    exact hne t₀ ht₀
  · rcases ht.lt_or_eq with ht | rfl
    · exact dif_neg fun h => absurd h.1 (not_le.2 ht)
    · rw [lineFunction_coe θ x ⟨0, left_mem_Icc.2 zero_le_one⟩,
        (hend _ x (Or.inl rfl)).self_of_nhds.1]
  · rcases ht.lt_or_eq with ht | rfl
    · exact dif_neg fun h => absurd h.2 (not_le.2 ht)
    · rw [lineFunction_coe θ x ⟨1, right_mem_Icc.2 zero_le_one⟩,
        (hend _ x (Or.inr rfl)).self_of_nhds.1]
  · refine ⟨(θ (u, x)).1, (lineFunction_coe θ x u).symm, ?_⟩
    have h : ((θ (u, x)).1, x) = θ (u, x) := Prod.ext rfl (hsnd u x).symm
    rw [h]
    exact (c.apply_symm_apply _).symm

/-- The cylinder over a product bordism is equivalent to the mapping cylinder of any of its
isomorphisms. -/
theorem cylinder_equiv_mappingCylinder_of_product {T : Unoriented.BordismB M N}
    [DiscreteTopology A]
    (c : (Icc (0 : ℝ) 1 × A) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 0), 𝓡∂ 1⟯ T.carrier)
    (q : Unoriented.BordismB.CollarDiffeo T T) :
    (Unoriented.BordismB.TwoBordism.cylinder T).Equiv
      (Unoriented.BordismB.TwoBordism.mappingCylinder q.toDiffeomorph q.inCollar q.outCollar) := by
  obtain ⟨L, hL, hL', hLa, hLb, hqL⟩ := exists_lineMaps c q
  set ρ : ℝ → ℝ := fun v => Real.smoothTransition (3 * v - 1) with hρdef
  have hρ : ContDiff ℝ ∞ ρ :=
    Real.smoothTransition.contDiff.comp (show ContDiff ℝ ∞ fun v : ℝ => 3 * v - 1 by fun_prop)
  have hρ0 : ∀ v, 0 ≤ ρ v := fun v => Real.smoothTransition.nonneg _
  have hρ1 : ∀ v, ρ v ≤ 1 := fun v => Real.smoothTransition.le_one _
  choose Γ hΓ hΓΦ hΦΓ using fun x => Real.exists_contDiff_inverse_interpolation (hL x) hρ
    (hL' x) hρ0 hρ1 (hLa x) (hLb x)
  set Φ : A → ℝ × ℝ → ℝ := fun x p => p.2 + ρ p.1 * (L x p.2 - p.2)
  have hΦ : ∀ x, ContDiff ℝ ∞ (Φ x) := fun x => by
    have := hL x
    fun_prop
  have hΦfix : ∀ x v r, L x r = r → Φ x (v, r) = r := fun x v r h => by simp [Φ, h]
  have hΓfix : ∀ x v r, L x r = r → Γ x (v, r) = r := fun x v r h => by
    have h1 := hΓΦ x v r
    rwa [h, sub_self, mul_zero, add_zero] at h1
  have hΦI : ∀ x v (r : Icc (0 : ℝ) 1), Φ x (v, r) ∈ Icc (0 : ℝ) 1 := fun x v r => by
    have hm := (Real.strictMono_interpolation (hL x) (hL' x) (hρ0 v) (hρ1 v)).monotone
    refine ⟨?_, ?_⟩
    · exact (hΦfix x v 0 (hLa x 0 le_rfl)).ge.trans (hm r.2.1)
    · exact (hm r.2.2).trans (hΦfix x v 1 (hLb x 1 le_rfl)).le
  have hΓI : ∀ x v (r : Icc (0 : ℝ) 1), Γ x (v, r) ∈ Icc (0 : ℝ) 1 := fun x v r => by
    have hm := Real.strictMono_interpolation (hL x) (hL' x) (hρ0 v) (hρ1 v)
    refine ⟨hm.le_iff_le.1 ?_, hm.le_iff_le.1 ?_⟩
    · exact (hΦfix x v 0 (hLa x 0 le_rfl)).le.trans (r.2.1.trans (hΦΓ x v r).ge)
    · exact (hΦΓ x v r).le.trans (r.2.2.trans (hΦfix x v 1 (hLb x 1 le_rfl)).ge)
  let move : (A → ℝ × ℝ → ℝ) → Icc (0 : ℝ) 1 × (Icc (0 : ℝ) 1 × A) →
      Icc (0 : ℝ) 1 × (Icc (0 : ℝ) 1 × A) := fun F p =>
    (p.1, (projIcc 0 1 zero_le_one (F p.2.2 (p.1, p.2.1)), p.2.2))
  have hmove : ∀ {F : A → ℝ × ℝ → ℝ}, (∀ x, ContDiff ℝ ∞ (F x)) →
      (∀ x v (r : Icc (0 : ℝ) 1), F x (v, r) ∈ Icc (0 : ℝ) 1) →
      ContMDiff ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡 0))) ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡 0))) ∞
        (move F) := by
    intro F hF hFI
    have h : ContMDiff (((𝓡∂ 1).prod (𝓡∂ 1)).prod (𝓡 0)) (𝓡∂ 1) ∞
        (fun p : (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) × A =>
          projIcc 0 1 zero_le_one (F p.2 (p.1.1, p.1.2))) :=
      contMDiff_of_slices fun x => (contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1)).comp_contMDiff
        ((hF x).comp_contMDiff ((contMDiff_subtypeVal_Icc.comp contMDiff_fst).prodMk_space
          (contMDiff_subtypeVal_Icc.comp contMDiff_snd))) fun p => hFI x _ p.2
    exact contMDiff_fst.prodMk ((h.comp ((contMDiff_fst.prodMk (contMDiff_fst.comp
      contMDiff_snd)).prodMk (contMDiff_snd.comp contMDiff_snd))).prodMk
        (contMDiff_snd.comp contMDiff_snd))
  have hΘ : ∀ p, move Φ (move Γ p) = p := fun p => by
    simp only [move]
    rw [projIcc_of_mem zero_le_one (hΓI p.2.2 p.1 p.2.1)]
    simp [Φ, hΦΓ]
  have hΘ' : ∀ p, move Γ (move Φ p) = p := fun p => by
    simp only [move]
    rw [projIcc_of_mem zero_le_one (hΦI p.2.2 p.1 p.2.1)]
    simp [Φ, hΓΦ]
  let C : (Icc (0 : ℝ) 1 × T.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ 1),
      (𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡 0))⟯ (Icc (0 : ℝ) 1 × (Icc (0 : ℝ) 1 × A)) :=
    { toEquiv := (Equiv.refl (Icc (0 : ℝ) 1)).prodCongr c.symm.toEquiv
      contMDiff_toFun := contMDiff_fst.prodMk (c.symm.contMDiff.comp contMDiff_snd)
      contMDiff_invFun := contMDiff_fst.prodMk (c.contMDiff.comp contMDiff_snd) }
  let Θ : (Icc (0 : ℝ) 1 × (Icc (0 : ℝ) 1 × A)) ≃ₘ^∞⟮(𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡 0)),
      (𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡 0))⟯ (Icc (0 : ℝ) 1 × (Icc (0 : ℝ) 1 × A)) :=
    { toFun := move Γ
      invFun := move Φ
      left_inv := hΘ
      right_inv := hΘ'
      contMDiff_toFun := hmove hΓ hΓI
      contMDiff_invFun := hmove hΦ hΦI }
  have hval : ∀ (v u : Icc (0 : ℝ) 1) (x : A), (C.trans (Θ.trans C.symm)) (v, c (u, x)) =
      (v, c (projIcc 0 1 zero_le_one (Γ x (v, u)), x)) := fun v u x => by
    show (v, c (projIcc 0 1 zero_le_one (Γ (c.symm (c (u, x))).2 (v, (c.symm (c (u, x))).1)),
      (c.symm (c (u, x))).2)) = _
    rw [c.symm_apply_apply]
  have hzero : ∀ (v : Icc (0 : ℝ) 1) (z : T.carrier), (v : ℝ) ≤ 1 / 3 ∨ q z = z →
      (C.trans (Θ.trans C.symm)) (v, z) = (v, z) := fun v z h => by
    obtain ⟨⟨u, x⟩, rfl⟩ := c.toEquiv.surjective z
    change (C.trans (Θ.trans C.symm)) (v, c (u, x)) = (v, c (u, x))
    rw [hval]
    suffices e : Γ x ((v : ℝ), (u : ℝ)) = u by rw [e, projIcc_val]
    rcases h with h | h
    · have h1 := hΓΦ x v u
      rwa [show ρ v = 0 from Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul,
        add_zero] at h1
    · obtain ⟨w, hw, hqw⟩ := hqL x u
      have e : w = u := congrArg Prod.fst (c.injective (hqw.symm.trans h))
      exact hΓfix x v u (by rw [← hw, e])
  have hone : ∀ (v : Icc (0 : ℝ) 1) (z : T.carrier), 2 / 3 ≤ (v : ℝ) →
      (C.trans (Θ.trans C.symm)) (v, z) = (v, q.toDiffeomorph.symm z) := fun v z h => by
    obtain ⟨⟨u, x⟩, rfl⟩ := c.toEquiv.surjective z
    change (C.trans (Θ.trans C.symm)) (v, c (u, x)) = (v, q.toDiffeomorph.symm (c (u, x)))
    rw [hval]
    have h1 := hΦΓ x v u
    rw [show ρ v = 1 from Real.smoothTransition.one_of_one_le (by linarith), one_mul,
      add_sub_cancel] at h1
    obtain ⟨w, hw, hqw⟩ := hqL x (projIcc 0 1 zero_le_one (Γ x (v, u)))
    rw [projIcc_of_mem _ (hΓI x v u)] at hw
    rw [h1] at hw
    have e : q (c (projIcc 0 1 zero_le_one (Γ x ((v : ℝ), (u : ℝ))), x)) = c (u, x) := by
      rw [hqw, Subtype.ext hw]
    exact Prod.ext rfl ((q.toDiffeomorph.symm_apply_apply _).symm.trans
      (congrArg q.toDiffeomorph.symm e))
  obtain ⟨ε₁, hε₁, hin⟩ := q.inCollar
  obtain ⟨ε₂, hε₂, hout⟩ := q.outCollar
  have hprofile : ∀ t : EuclideanHalfSpace 1, t.1 0 < min 1 (min ε₁ ε₂) →
      BordismB.collarProfile (halfLineCoord t) ≤ 1 / 3 := by
    intro t ht
    have h0 : 0 ≤ halfLineCoord t := halfLineCoord_nonneg t
    have h1 : halfLineCoord t < 1 := lt_of_lt_of_le ht (min_le_left _ _)
    unfold BordismB.collarProfile
    rw [div_le_iff₀ (by linarith)]
    linarith
  refine ⟨C.trans (Θ.trans C.symm), min 1 (min ε₁ ε₂), lt_min one_pos (lt_min hε₁ hε₂),
    fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · exact hzero _ _ (Or.inl ((BordismB.cylinderInCollar_fst (X := T.carrier) p).le.trans
      (hprofile p.1 hp)))
  · refine hone _ _ ?_
    refine le_trans ?_ (BordismB.cylinderOutCollar_fst (X := T.carrier) p).ge
    linarith [hprofile p.1 hp]
  · exact hzero _ _ (Or.inr (hin _
      (lt_of_lt_of_le hp ((min_le_right _ _).trans (min_le_left _ _)))))
  · exact hzero _ _ (Or.inr (hout _
      (lt_of_lt_of_le hp ((min_le_right _ _).trans (min_le_right _ _)))))

/-- All isomorphisms onto a product bordism of dimension one have the same class of mapping
cylinders. -/
theorem ofDiffeo_eq_of_product {S T : Unoriented.BordismB M N}
    (c : (Icc (0 : ℝ) 1 × A) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 0), 𝓡∂ 1⟯ T.carrier)
    (p p' : Unoriented.BordismB.CollarDiffeo S T) :
    Unoriented.BordismB.TwoBordism.Class.ofDiffeo p =
      Unoriented.BordismB.TwoBordism.Class.ofDiffeo p' := by
  have := discreteTopology_points (A := A)
  exact (Unoriented.BordismB.TwoBordism.Class.ofDiffeo_eq_of_symm_trans
    (Unoriented.BordismB.TwoBordism.Class.mk_eq_mk_iff.2
      (cylinder_equiv_mappingCylinder_of_product c (p.symm.trans p'))).symm).symm

/-- All isomorphisms onto an oriented product bordism of dimension one have the same class of
mapping cylinders. -/
theorem ofDiffeo_eq_of_product_oriented {M N : BordismB.ClosedOrientedManifold 0}
    {S T : BordismB M N}
    (c : (Icc (0 : ℝ) 1 × A) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 0), 𝓡∂ 1⟯ T.carrier)
    (p p' : BordismB.CollarDiffeo S T) :
    BordismB.TwoBordism.Class.ofDiffeo p =
      BordismB.TwoBordism.Class.ofDiffeo p' :=
  BordismB.TwoBordism.Class.ofDiffeo_eq_of_forget
    (ofDiffeo_eq_of_product (T := T.forget) c p.forget p'.forget)

end Bridge.Bord2
