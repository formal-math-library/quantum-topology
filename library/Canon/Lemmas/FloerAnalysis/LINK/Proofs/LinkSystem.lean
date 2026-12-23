/-
The circles of a diagram of a link on the surface of its tubes with tunnels.
-/
import Canon.Bridge.Proofs.Heegaard.CurveSystem
import Canon.Bridge.Proofs.Kuperberg.MiddleSurfaceCode
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.SystemDiagram
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.LowerCircles
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.SurfaceDiscs
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.TorusDiscs
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.UpperCores
import Canon.Other.Proofs.Lemmas.Manifold.LevelEmbedding
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CircleCurve
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.TransverseSystem

/-!
# The system of circles of a link

The tubes of a link with tunnels and the exterior carry a smooth diagram with one basepoint for
every component: the lower circles are the meridians and the middle circles of the tunnels; the
upper circles are upper cores, transverse to the lower circles, and, for every component but one,
the boundary of a disc which holds a short piece of a parallel of that component and reaches to
the torus of the remaining one.  The short pieces miss the upper circles and the long ones the
lower circles, and the diagram is admissible when all maps to the circle have logarithms.

## Main results

* `FloerAnalysis.Link.exists_linkSystem`.
-/

noncomputable section

open Set Function Filter Metric
open scoped Manifold ContDiff Topology Real

namespace FloerAnalysis.Link

open Canon Manifold3 Manifold3.TunnelFilling
open FloerAnalysis.Surgery (closedFeet isCompact_closedFeet
  exists_lift_of_range_subset_level)

attribute [local instance] Floer.Heegaard.PointedHeegaardDiagram.topologicalSpace
  Floer.Heegaard.PointedHeegaardDiagram.compactSpace Floer.Heegaard.PointedHeegaardDiagram.t2Space
  Floer.Heegaard.PointedHeegaardDiagram.chartedSpace
  Floer.Heegaard.PointedHeegaardDiagram.isManifold

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

variable {M : Canon.ClosedOrientedManifold 3} {n : ℕ} {L : Knot.Link (𝓡 3) M.carrier n}

open Classical in
/-- **The circles of a link**: tunnels off bands about a meridian and a parallel of every torus, a
smooth diagram on their surface with the lower circles the meridians and middle circles and the
upper circles off squares about the short pieces of the parallels, and admissibility. -/
theorem exists_linkSystem [ConnectedSpace M.carrier] (o : Manifold.Orientation (𝓡 3) M.carrier)
    (T : Knot.Tube L) (hn : 0 < n) :
    ∃ (g t : ℕ) (φ : Fin t → E3 → M.carrier) (a θ : Fin n → ℝ) (ε : ℝ) (P : Set M.carrier)
      (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace E2 X) (_ : IsManifold (𝓡 2) ∞ X)
      (oX : Manifold.Orientation (𝓡 2) X) (C : X × ℝ → M.carrier)
      (α β : Fin (g + n - 1) → Circle → X) (w : Fin n → X),
      IsTunnelCharts T.closedTube φ ∧ 0 < ε ∧ 2 * ε < 1 ∧ IsCompact P ∧
      linkBody T φ ⊆ T.closedTube ∪ P ∧
      (∀ i s, |s - a i| ≤ ε → T i (s, (Circle.exp (θ i) : ℂ)) ∉ P) ∧
      (∀ i s u, |s - a i| ≤ 2 * ε ∨ |u| ≤ 2 * ε →
        T i (s, (Circle.exp (θ i + u) : ℂ)) ∉ ⋃ j, φ j '' closedFeet) ∧
      Diag.IsSmoothDiagram o g n oX C (linkBody T φ) (closure (linkBody T φ)ᶜ) α β w ∧
      (∀ i, Diag.level C (w i) = T i (a i - ε, (Circle.exp (θ i) : ℂ))) ∧
      circleSet (fun k => Diag.level C ∘ α k) = lowerCuts T φ a ∧
      (∀ i, ∃ k, range (Diag.level C ∘ α k) = (range fun u : Circle => T i (a i, (u : ℂ))) ∧
        ∀ k', k' ≠ k → Disjoint (range (Diag.level C ∘ α k')) (T.boundaryTorus i)) ∧
      (∀ i s u, |s - a i| ≤ 2 * ε → |u| ≤ 2 * ε →
        T i (s, (Circle.exp (θ i + u) : ℂ)) ∉ circleSet (fun k => Diag.level C ∘ β k)) ∧
      ((∀ u : C(M.carrier, Circle), Bruschlinsky.IsNull u) →
        IsAdmissibleDiagram (linkBody T φ ∩ closure (linkBody T φ)ᶜ)
          (fun k => Diag.level C ∘ α k) (fun k => Diag.level C ∘ β k)
          (range (Diag.level C ∘ w))) := by
  obtain ⟨t, φ, a, θ, δ, P, H, m, Φ, hφ, hδ, hδ1, hPc, hbody, hZP, hZφ, hcard, hlow, hhigh⟩ :=
    exists_linkTunnels T hn
  set N := linkBody T φ with hNdef
  set N' := closure Nᶜ with hN'def
  have hNc : IsClosed N := (isCompact_linkBody hφ).isClosed
  have hfr : frontier N = N ∩ N' := by
    rw [frontier_eq_closure_inter_closure, hNc.closure_eq]
  have hband : ∀ {i s} (v : Circle), |s - a i| ≤ δ → T i (s, (v : ℂ)) ∈ markZone T a θ δ :=
    fun {i s} v hs => mem_iUnion.2 ⟨i, _, Or.inl ⟨⟨by linarith [(abs_le.1 hs).1],
      by linarith [(abs_le.1 hs).2]⟩, mem_sphere_zero_iff_norm.2 v.norm_coe⟩, rfl⟩
  have hm : ∀ i j, Disjoint (range fun u : Circle => T i (a i, (u : ℂ))) (range (φ j)) :=
    fun i j => (hZφ j).mono_left (range_subset_iff.2 fun u => hband u (by simp [hδ.le]))
  have := m.connectedSpace
  -- the surface and the lower circles
  set C₀ : m.surface.carrier × ℝ → M.carrier := Φ ∘ m.collar
  have hC₀ : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ C₀ :=
    Φ.isLocalDiffeomorph_diffeomorph_comp_iff.2 m.isLocalDiffeomorph
  have hinj₀ : Injective C₀ := Φ.injective.comp m.injective
  have hmid : m.sideBelow 0 ∩ m.reverse.sideBelow 0 = m.collar '' (univ ×ˢ {0}) := by
    simpa using m.sideBelow_inter_reverse 0
  have hr₀ : range (Diag.level C₀) = frontier N := by
    rw [hfr, ← hlow, ← hhigh, ← image_inter (f := ⇑Φ) Φ.injective, hmid, prod_singleton,
      image_image, image_image, image_univ]
    rfl
  choose α₀ hα₀ hα₀l using fun k => exists_lift_of_range_subset_level hC₀ hinj₀
    (isSmoothEmbedding_lowerCircle (a := a) hφ k)
    (hr₀ ▸ lowerCircle_subset hφ hm k)
  set cα := fun k => SimpleClosedCurve.ofCircle (α₀ k) (hα₀ k)
  -- the upper cores and the collar
  obtain ⟨C₁, y, hC₁, hinj₁, hC₁0, hC₁low, hC₁up, hyd, hyc, hyt, hyB⟩ :=
    exists_transverseUpperCores m cα
  set C : m.surface.carrier × ℝ → M.carrier := Φ ∘ C₁
  have hC : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ C :=
    Φ.isLocalDiffeomorph_diffeomorph_comp_iff.2 hC₁
  have hinj : Injective C := Φ.injective.comp hinj₁
  have hlev : Diag.level C = Diag.level C₀ := funext fun p => congrArg Φ (hC₁0 p)
  have hr : range (Diag.level C) = frontier N := hlev ▸ hr₀
  have hι : Topology.IsEmbedding (Diag.level C) := (Continuous.isClosedEmbedding
    (Surgery.contMDiff_level hC).continuous
    fun _ _ e => congrArg Prod.fst (hinj e)).isEmbedding
  have h₁ : ∀ p s, C (p, s) ∈ N ↔ s ≤ 0 := fun p s => by
    rw [← hlow]
    exact Φ.injective.mem_set_image.trans (hC₁low p s)
  have h₂ : ∀ p s, C (p, s) ∈ N' ↔ 0 ≤ s := fun p s => by
    rw [← hhigh]
    exact Φ.injective.mem_set_image.trans (hC₁up p s)
  have hαlev : ∀ k, Diag.level C '' range (α₀ k) = range (lowerCircle T φ a k) := fun k => by
    rw [← range_comp, hlev]
    exact congrArg range (funext (hα₀l k))
  set K : Set m.surface.carrier := ⋃ i, (y i).range
  have hK : IsClosed K := (isCompact_iUnion fun i => (y i).isCompact_range).isClosed
  -- the angles
  have hgood : ∀ i, IsOpen {s : ℝ | ∀ b, T i (b, (Circle.exp s : ℂ)) ∉ ⋃ j, φ j '' closedFeet} := by
    intro i
    have hcl : IsClosed (⋃ j, φ j '' closedFeet) :=
      (isCompact_iUnion fun j => isCompact_closedFeet.image
        (isOpenEmbedding_tunnel hφ j).continuous).isClosed
    refine isOpen_iff_mem_nhds.2 fun s hs => ?_
    have h := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).eventually_forall_of_forall_eventually
      (x₀ := s) (P := fun s b => T i (b, (Circle.exp s : ℂ)) ∉ ⋃ j, φ j '' closedFeet) fun b _ =>
      Tendsto.eventually (p := fun y => y ∉ ⋃ j, φ j '' closedFeet)
        ((show Continuous fun z : ℝ × ℝ => T i (z.2, (Circle.exp z.1 : ℂ)) from
          (T.continuous i).comp (continuous_snd.prodMk (continuous_subtype_val.comp
            (Circle.exp.continuous.comp continuous_fst)))).tendsto (s, b))
        (hcl.isOpen_compl.mem_nhds (hs b))
    filter_upwards [h] with s' hs' b
    rw [← T.apply_add_int_mul i b (-⌊b / (2 * π)⌋)]
    have h1 := Int.floor_le (b / (2 * π))
    have h2 := Int.lt_floor_add_one (b / (2 * π))
    have e : b / (2 * π) * (2 * π) = b := div_mul_cancel₀ _ Real.two_pi_pos.ne'
    refine hs' _ ⟨?_, ?_⟩ <;> push_cast <;> nlinarith [Real.two_pi_pos]
  have hgood0 : ∀ i b, T i (b, (Circle.exp (θ i) : ℂ)) ∉ ⋃ j, φ j '' closedFeet := by
    intro i b h
    obtain ⟨j, q, -, hq⟩ := mem_iUnion.1 h
    rw [← T.apply_add_int_mul i b (-⌊b / (2 * π)⌋)] at hq
    refine disjoint_left.1 (hZφ j) (mem_iUnion.2 ⟨i, _, Or.inr ⟨?_, mem_singleton _⟩, rfl⟩) ⟨q, hq⟩
    have h1 := Int.floor_le (b / (2 * π))
    have h2 := Int.lt_floor_add_one (b / (2 * π))
    have e : b / (2 * π) * (2 * π) = b := div_mul_cancel₀ _ Real.two_pi_pos.ne'
    constructor <;> push_cast <;> nlinarith [Real.two_pi_pos]
  have hfin : ∀ i, ({s : ℝ | T i (a i, (Circle.exp s : ℂ)) ∈ Diag.level C '' K}).Countable := by
    intro i
    have hsub : {s : ℝ | T i (a i, (Circle.exp s : ℂ)) ∈ Diag.level C '' K} ⊆
        ⋃ k : ℤ, ⋃ l, (fun r : ℝ => 2 * π * (r + k)) ''
          (Icc (0 : ℝ) 1 ∩ (cα (Sum.inl i)).toFun ⁻¹' (y l).range) := by
      rintro s ⟨p, hp, hps⟩
      obtain ⟨l, hl⟩ := mem_iUnion.1 hp
      have hp' : α₀ (Sum.inl i) (Circle.exp s) = p := by
        apply hι.injective
        rw [hps, hlev]
        exact hα₀l (Sum.inl i) _
      refine mem_iUnion.2 ⟨⌊s / (2 * π)⌋, mem_iUnion.2 ⟨l, s / (2 * π) - ⌊s / (2 * π)⌋,
        ⟨⟨sub_nonneg.2 (Int.floor_le _), by linarith [Int.lt_floor_add_one (s / (2 * π))]⟩, ?_⟩,
        by field_simp; ring⟩⟩
      show α₀ (Sum.inl i) (Circle.exp (2 * π * (s / (2 * π) - ⌊s / (2 * π)⌋))) ∈ (y l).range
      rw [show 2 * π * (s / (2 * π) - ⌊s / (2 * π)⌋) = s - ⌊s / (2 * π)⌋ * (2 * π) by
        field_simp, Circle.exp_sub, Circle.exp_int_mul_two_pi, div_one, hp']
      exact hl
    exact (countable_iUnion fun k => countable_iUnion fun l =>
      ((finite_crossings m.surface.orientation (hyt (Sum.inl i) l).symm 0 1).image
        _).countable).mono hsub
  choose θ' hθ' using fun i => ((hfin i).dense_compl ℝ).inter_open_nonempty _ (hgood i)
    ⟨θ i, hgood0 i⟩
  -- the points
  have hpt : ∀ i b, T i (b, (Circle.exp (θ' i) : ℂ)) ∈ range (Diag.level C) := fun i b =>
    hr ▸ apply_mem_frontier_linkBody hφ ((hθ' i).1 b)
  have hx0 : ∀ i, T i (a i, (Circle.exp (θ' i) : ℂ)) ∉ Diag.level C '' K := fun i => (hθ' i).2
  have hKM : IsClosed (Diag.level C '' K) :=
    ((isCompact_iUnion fun i => (y i).isCompact_range).image
      (Surgery.contMDiff_level hC).continuous).isClosed
  obtain ⟨d, hd0, hd1, hdK⟩ : ∃ d : ℝ, 0 < d ∧ d < 1 ∧
      ∀ i, T i (a i + d, (Circle.exp (θ' i) : ℂ)) ∉ Diag.level C '' K := by
    have h : ∀ᶠ d in 𝓝[>] (0 : ℝ), d < 1 ∧
        ∀ i, T i (a i + d, (Circle.exp (θ' i) : ℂ)) ∉ Diag.level C '' K := by
      refine Filter.Eventually.and (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))
        (eventually_all.2 fun i => ?_)
      refine nhdsWithin_le_nhds ?_
      exact (show Continuous fun d : ℝ => T i (a i + d, (Circle.exp (θ' i) : ℂ)) from
        (T.continuous i).comp ((continuous_const.add continuous_id).prodMk continuous_const)
        ).continuousAt.preimage_mem_nhds (hKM.isOpen_compl.mem_nhds (by simpa using hx0 i))
    obtain ⟨d, hd, hd'⟩ := (h.and eventually_mem_nhdsWithin).exists
    exact ⟨d, hd', hd.1, hd.2⟩
  -- the discs about the points
  set ctr : Fin n × Bool → ℝ := fun x => a x.1 + if x.2 then d else 0 with hctr
  choose x hx using fun p : Fin n × Bool => hpt p.1 (ctr p)
  have hxK : ∀ p, x p ∉ K := fun p h => by
    have h' := hx p ▸ mem_image_of_mem (Diag.level C) h
    rcases p with ⟨i, b⟩
    cases b
    exacts [hx0 i (by simpa [hctr] using h'), hdK i (by simpa [hctr] using h')]
  have hxi : Injective x := fun p q h => by
    have e := (hx p).symm.trans ((congrArg (Diag.level C) h).trans (hx q))
    obtain ⟨h1, -, k, hk⟩ := T.injective e
    rcases p with ⟨i, b⟩
    rcases q with ⟨i', b'⟩
    obtain rfl : i = i' := h1
    have hk' : (k : ℝ) * (2 * π) ∈ Ioo (-1 : ℝ) 1 := by
      rw [← hk]
      cases b <;> cases b' <;> simp [hctr] <;> constructor <;> linarith
    have hk1 : (k : ℝ) < 1 := by nlinarith [hk'.2, Real.pi_gt_three]
    have hk2 : (-1 : ℝ) < k := by nlinarith [hk'.1, Real.pi_gt_three]
    have hk1' : k < 1 := by exact_mod_cast hk1
    have hk2' : (-1 : ℤ) < k := by exact_mod_cast hk2
    obtain rfl : k = 0 := by omega
    cases b <;> cases b' <;> simp [hctr, hd0.ne'] at hk ⊢
  obtain ⟨V, hV, hVd⟩ := (finite_range x).t2_separation
  set cutX : Set m.surface.carrier := Diag.level C ⁻¹' lowerCuts T φ a
  have hcutc : IsClosed cutX := by
    refine IsClosed.preimage (Surgery.contMDiff_level hC).continuous ?_
    rw [← iUnion_range_lowerCircle]
    exact (isCompact_iUnion fun k =>
      isCompact_range (isSmoothEmbedding_lowerCircle hφ k).isEmbedding.continuous).isClosed
  have hxcut : ∀ i, x (i, true) ∉ cutX := fun i h => by
    change Diag.level C (x (i, true)) ∈ lowerCuts T φ a at h
    rw [hx] at h
    rcases h with h | h
    · obtain ⟨k, u, hu⟩ := mem_iUnion.1 h
      obtain ⟨rfl, -, l, hl⟩ := T.injective hu
      simp only [hctr, if_true] at hl
      have hl1 : (l : ℝ) < 0 := by nlinarith [Real.two_pi_pos]
      have hl2 : (-1 : ℝ) < l := by nlinarith [Real.pi_gt_three]
      have hl1' : l < 0 := by exact_mod_cast hl1
      have hl2' : (-1 : ℤ) < l := by exact_mod_cast hl2
      omega
    · obtain ⟨j, u, hu⟩ := mem_iUnion.1 h
      have h1 := (Set.ext_iff.1 (preimage_tori hφ j) (Surgery.sidePoint 0 u)).1
        (by rw [mem_preimage, show φ j (Surgery.sidePoint 0 u) = _ from hu]
            exact mem_iUnion.2 ⟨i, _, ⟨mem_univ _, by simp⟩, rfl⟩)
      simp [Surgery.sidePoint_two] at h1
  set U : Fin n × Bool → Set m.surface.carrier := fun p =>
    V (x p) ∩ Kᶜ ∩ if p.2 then cutXᶜ else univ
  have hUo : ∀ p, IsOpen (U p) := fun p => ((hV _).2.inter hK.isOpen_compl).inter (by
    split
    exacts [hcutc.isOpen_compl, isOpen_univ])
  have hxU : ∀ p, x p ∈ U p := fun p => ⟨⟨(hV _).1, hxK p⟩, by
    rcases p with ⟨i, b⟩
    cases b
    exacts [mem_univ _, hxcut i]⟩
  choose r hr0 hr1 e he hel heU helev hcover using fun p =>
    exists_torusDisc hφ hC hinj hr (a := ctr p) (θ := θ' p.1) (hUo p) (hxU p) (hx p)
      ((hθ' p.1).1 _)
  have hed : Pairwise fun p q => Disjoint (range (e p)) (range (e q)) := fun p q hpq =>
    (hVd (mem_range_self p) (mem_range_self q) (hxi.ne hpq)).mono
      ((heU p).trans (inter_subset_left.trans inter_subset_left))
      ((heU q).trans (inter_subset_left.trans inter_subset_left))
  have heK : ∀ p, Disjoint (range (e p)) K := fun p =>
    disjoint_left.2 fun z hz hzK => (heU p hz).1.2 hzK
  choose η hη0 hη using fun i => Metric.isOpen_iff.1 (hgood i) _ (hθ' i).1
  obtain ⟨ε, hε0, hεδ, hεi⟩ : ∃ ε, 0 < ε ∧ 2 * ε ≤ δ ∧
      ∀ i, 2 * ε < η i ∧ 4 * ε ≤ r (i, false) / 2 := by
    have h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < δ / 2 ∧ ∀ i, ε < η i / 2 ∧ ε < r (i, false) / 8 :=
      nhdsWithin_le_nhds (Filter.Eventually.and (Iio_mem_nhds (half_pos hδ))
        (eventually_all.2 fun i => Filter.Eventually.and (Iio_mem_nhds (half_pos (hη0 i)))
          (Iio_mem_nhds (div_pos (hr0 (i, false)) (by norm_num)))))
    obtain ⟨ε, hε, hε'⟩ := (h.and eventually_mem_nhdsWithin).exists
    exact ⟨ε, hε', by linarith [hε.1], fun i => ⟨by linarith [(hε.2 i).1],
      by linarith [(hε.2 i).2]⟩⟩
  -- the pulled discs
  set i₀ : Fin n := ⟨0, hn⟩
  set S : Set (Fin n × Bool) := {p | p.1 ≠ i₀ ∧ p.2 = false}
  set q : Fin n × Bool → m.surface.carrier := fun p => e (i₀, true)
    (EuclideanSpace.single 0 (2 + (Fintype.equivFin (Fin n × Bool) p : ℝ))) with hqdef
  have hqi : Injective q := fun p p' h => by
    have := congrArg (fun v : E2 => v 0) ((he _).injective h)
    simp at this
    exact (Fintype.equivFin _).injective (Fin.ext this)
  have hconn : IsConnected Kᶜ := hyc
  obtain ⟨G, γ, hGfix, hγ, hGq, hγt⟩ := exists_pulledDiscs m.surface.orientation cα hK hconn he hel
    hed heK S (i₀, true) hqi fun p => ⟨_, by
      simp only [mem_compl_iff, mem_closedBall_zero_iff, PiLp.norm_single, Real.norm_eq_abs,
        not_le]
      rw [abs_of_nonneg (by positivity)]
      linarith [(Nat.cast_nonneg (Fintype.equivFin (Fin n × Bool) p : ℕ) : (0 : ℝ) ≤ _)], rfl⟩
  set idx : Fin n → Fin n × Bool := fun i => (i, false)
  set O : Fin n → Set m.surface.carrier := fun i =>
    if i = i₀ then G '' (Kᶜ \ ⋃ p ∈ S, e p '' closedBall 0 4)
    else G '' (e (idx i) '' ball 0 4)
  have hO0 : O i₀ = G '' (Kᶜ \ ⋃ p ∈ S, e p '' closedBall 0 4) := if_pos rfl
  have hO1 : ∀ {i}, i ≠ i₀ → O i = G '' (e (idx i) '' ball 0 4) := fun hi => if_neg hi
  set Bset : Set m.surface.carrier := K ∪ ⋃ s : S, (γ s).range
  have hGK : G '' K = K := subset_antisymm
    (by rintro _ ⟨z, hz, rfl⟩; rw [hGfix z (Or.inl hz)]; exact hz)
    fun z hz => ⟨z, hz, hGfix z (Or.inl hz)⟩
  have hB : Bset = G '' (K ∪ ⋃ s : S, e s.1 '' sphere 0 4) := by
    rw [image_union, hGK, image_iUnion]
    exact congrArg (K ∪ ·) (iUnion_congr hγ)
  have hcov : Bsetᶜ = ⋃ i, O i := by
    rw [hB, ← image_compl_eq (f := ⇑G) G.bijective]
    refine subset_antisymm ?_ (iUnion_subset fun i => ?_)
    · rintro _ ⟨z, hz, rfl⟩
      rw [mem_compl_iff, mem_union, not_or] at hz
      by_cases h : z ∈ ⋃ p ∈ S, e p '' closedBall 0 4
      · obtain ⟨⟨i, b⟩, ⟨hi, rfl : b = false⟩, v, hv, rfl⟩ := mem_iUnion₂.1 h
        refine mem_iUnion.2 ⟨i, ?_⟩
        rw [hO1 hi]
        refine mem_image_of_mem _ (mem_image_of_mem _ ?_)
        rcases (mem_closedBall_zero_iff.1 hv).lt_or_eq with h4 | h4
        · exact mem_ball_zero_iff.2 h4
        · exact (hz.2 (mem_iUnion.2 ⟨⟨(i, false), hi, rfl⟩, v, mem_sphere_zero_iff_norm.2 h4,
            rfl⟩)).elim
      · refine mem_iUnion.2 ⟨i₀, ?_⟩
        rw [hO0]
        exact mem_image_of_mem _ ⟨hz.1, h⟩
    · rcases eq_or_ne i i₀ with rfl | hi
      · rw [hO0]
        refine image_mono fun z hz h => ?_
        rcases h with h | h
        · exact hz.1 h
        · obtain ⟨s, v, hv, rfl⟩ := mem_iUnion.1 h
          exact hz.2 (mem_iUnion₂.2 ⟨s.1, s.2, v, mem_closedBall_zero_iff.2
            (mem_sphere_zero_iff_norm.1 hv).le, rfl⟩)
      · rw [hO1 hi]
        refine image_mono ?_
        rintro _ ⟨v, hv, rfl⟩ (h | h)
        · exact disjoint_left.1 (heK _) (mem_range_self v) h
        · obtain ⟨s, v', hv', hvv⟩ := mem_iUnion.1 h
          obtain hs : s.1 = idx i := by
            by_contra hne
            exact disjoint_left.1 (hed hne) ⟨v', hvv⟩ ⟨v, rfl⟩
          rw [hs] at hvv
          rw [(he _).injective hvv, mem_sphere_zero_iff_norm] at hv'
          exact absurd (mem_ball_zero_iff.1 hv) (by rw [hv']; exact lt_irrefl _)
  have hOo : ∀ i, IsOpen (O i) := fun i => by
    simp only [O]
    split
    · refine G.toHomeomorph.isOpenMap _ (hK.isOpen_compl.sdiff ?_)
      exact S.toFinite.isClosed_biUnion fun p _ =>
        ((isCompact_closedBall 0 4).image (he p).continuous).isClosed
    · exact G.toHomeomorph.isOpenMap _ ((he _).isOpenMap _ isOpen_ball)
  have hOd : Pairwise fun i j => Disjoint (O i) (O j) := by
    have h0 : ∀ i, i ≠ i₀ → Disjoint (O i₀) (O i) := fun i hi => by
      rw [hO0, hO1 hi]
      refine disjoint_image_of_injective G.injective (disjoint_left.2 ?_)
      rintro _ hz ⟨v, hv, rfl⟩
      exact hz.2 (mem_iUnion₂.2 ⟨idx i, ⟨hi, rfl⟩, v, ball_subset_closedBall hv, rfl⟩)
    intro i j hij
    by_cases hi : i = i₀
    · exact hi ▸ h0 j fun e => hij (hi.trans e.symm)
    by_cases hj : j = i₀
    · exact hj ▸ (h0 i hi).symm
    show Disjoint (O i) (O j)
    rw [hO1 hi, hO1 hj]
    exact disjoint_image_of_injective G.injective ((hed fun e => hij (congrArg Prod.fst e)).mono
      (image_subset_range _ _) (image_subset_range _ _))
  have hOc : ∀ i, IsPreconnected (O i) := fun i => by
    simp only [O]
    split
    · exact ((isConnected_compl_diff_discs hconn he hed heK (by norm_num) S).image _
        G.continuous.continuousOn).isPreconnected
    · exact ((convex_ball (0 : E2) 4).isPreconnected.image _ (he _).continuous.continuousOn).image
        _ G.continuous.continuousOn
  have hrest : ∀ {p}, p ∉ S → ∀ {v : E2}, ‖v‖ ≤ 1 → e p v ∈ O i₀ := fun {p} hp {v} hv => by
    rw [hO0]
    refine ⟨e p v, ⟨fun h => disjoint_left.1 (heK p) (mem_range_self v) h, fun h => ?_⟩,
      hGfix _ (Or.inr (mem_iUnion.2 ⟨p, v, mem_closedBall_zero_iff.2 hv, rfl⟩))⟩
    obtain ⟨p', hp', v', -, hvv⟩ := mem_iUnion₂.1 h
    exact disjoint_left.1 (hed fun h : p' = p => hp (h ▸ hp')) ⟨v', hvv⟩ ⟨v, rfl⟩
  have hseg : ∀ i {s u}, |s - a i| ≤ 2 * ε → |u| ≤ 2 * ε → ∃ z ∈ O i,
      Diag.level C z = T i (s, (Circle.exp (θ' i + u) : ℂ)) := fun i {s u} hs hu => by
    obtain ⟨v, hv, hvl⟩ := hcover (idx i) (EuclideanSpace.single 0 (s - a i) +
      EuclideanSpace.single 1 u) ((norm_add_le _ _).trans (by
        rw [PiLp.norm_single, PiLp.norm_single, Real.norm_eq_abs, Real.norm_eq_abs]
        linarith [(hεi i).2]))
    refine ⟨e (idx i) v, ?_, ?_⟩
    · by_cases hi : i = i₀
      · have := hrest (p := idx i) (fun h => h.1 hi) hv
        rwa [← hi] at this
      · rw [hO1 hi]
        exact ⟨e (idx i) v, mem_image_of_mem _ (mem_ball_zero_iff.2 (hv.trans_lt (by norm_num))),
          hGfix _ (Or.inr (mem_iUnion.2 ⟨idx i, v, mem_closedBall_zero_iff.2 hv, rfl⟩))⟩
    · rw [hvl]
      simp [torusMap, idx, hctr]
  -- the basepoints and the pieces of the lower circles
  choose w hwO hwl using fun i => hseg i (s := a i - ε) (u := 0)
    (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hε0]; linarith) (by simp [hε0.le])
  simp only [add_zero] at hwl
  obtain ⟨c, hc⟩ := exists_endTorus hφ
  set Aset : Set m.surface.carrier := ⋃ k, range (α₀ k)
  have hA : Diag.level C '' Aset = lowerCuts T φ a := by
    rw [image_iUnion, ← iUnion_range_lowerCircle]
    exact iUnion_congr hαlev
  have hcutA : cutX = Aset :=
    (congrArg (preimage (Diag.level C)) hA).symm.trans (hι.injective.preimage_image Aset)
  let Γ : Fin n → Set M.carrier := fun i => range fun u : Circle => T i (a i, (u : ℂ))
  set Q : Fin n → Set m.surface.carrier := fun i => Diag.level C ⁻¹' linkPiece T φ Γ c i
  have hpiece : ∀ {i z}, Diag.level C z ∈ T.boundaryTorus i → z ∉ cutX → z ∈ Q i :=
    fun {i z} hz hn => ⟨⟨hr ▸ mem_range_self z, Or.inl hz⟩, hn⟩
  have hwQ : ∀ i, w i ∈ Q i := fun i => hpiece
    (by rw [hwl]; exact ⟨_, ⟨mem_univ _, by simp⟩, rfl⟩) fun h => by
      change Diag.level C (w i) ∈ lowerCuts T φ a at h
      rw [hwl] at h
      rcases h with h | h
      · obtain ⟨k, u, hu⟩ := mem_iUnion.1 h
        obtain ⟨rfl, -, l, hl⟩ := T.injective hu
        have hl2 : 0 < (l : ℝ) := by nlinarith [Real.two_pi_pos]
        have hl1 : (l : ℝ) < 1 := by nlinarith [Real.pi_gt_three]
        have hl1' : l < 1 := by exact_mod_cast hl1
        have hl2' : 0 < l := by exact_mod_cast hl2
        omega
      · obtain ⟨j, u, hu⟩ := mem_iUnion.1 h
        exact disjoint_left.1 (hZφ j) (hband _ (by
          rw [sub_sub_cancel_left, abs_neg, abs_of_pos hε0]; linarith))
          ⟨_, hu⟩
  choose KQ hKQc hKQ using fun i => exists_isClosed_linkPiece (Γ := Γ) (c := c) hφ i
  have hQA : Asetᶜ = ⋃ i, Q i := by
    rw [← hcutA, ← preimage_iUnion, ← frontier_sdiff_surfaceCuts (Γ := Γ) hφ, ← hr,
      preimage_sdiff, preimage_range, compl_eq_univ_sdiff]
    rfl
  have hQu := existsUnique_mem_component (U := Q) (K := fun i => Diag.level C ⁻¹' KQ i) (w := w)
    hQA (fun i => (hKQc i).preimage (Surgery.contMDiff_level hC).continuous)
    (fun i => by
      rw [show Q i = Diag.level C ⁻¹' linkPiece T φ Γ c i from rfl, hKQ, preimage_sdiff,
        ← hcutA, Set.sdiff_eq, inter_comm]
      rfl)
    (fun i j hij => (disjoint_linkPiece hφ hc hij).preimage _)
    (fun i => by
      refine hι.toIsInducing.isPreconnected_image.1 ?_
      rw [image_preimage_eq_of_subset fun z hz => hr.symm ▸ hz.1.1]
      refine isPreconnected_linkPiece hφ hc (fun i => ?_) hm (isConnected_torus_diff_meridian i)
      rintro _ ⟨u, rfl⟩
      exact ⟨(a i, (u : ℂ)), ⟨mem_univ _, u.2⟩, rfl⟩)
    hwQ
  have hOu := existsUnique_mem_component (U := O)
    (K := fun i => (⋃ j : {j // j ≠ i}, O j)ᶜ) (w := w) hcov
    (fun i => (isOpen_iUnion fun j : {j // j ≠ i} => hOo j).isClosed_compl)
    (fun i => by
      rw [hcov]
      refine subset_antisymm (fun z hz => ⟨mem_iUnion.2 ⟨i, hz⟩, fun h => ?_⟩) ?_
      swap
      · obtain ⟨j, hj⟩ := mem_iUnion.1 h
        exact disjoint_left.1 (hOd j.2) hj hz
      · rintro z ⟨hz, hn⟩
        obtain ⟨j, hj⟩ := mem_iUnion.1 hz
        by_cases e : j = i
        exacts [e ▸ hj, absurd (mem_iUnion.2 ⟨⟨j, e⟩, hj⟩) hn])
    hOd hOc hwO
  -- the system
  let g := (H.zeros 1).card
  have hg : g = t + 1 := hcard
  have hS : Fintype.card S = n - 1 := by
    let σ : {i : Fin n // i ≠ i₀} ≃ S :=
      { toFun := fun i => ⟨(i.1, false), i.2, rfl⟩
        invFun := fun p => ⟨p.1.1, p.2.1⟩
        left_inv := fun i => rfl
        right_inv := fun p => Subtype.ext (Prod.ext rfl p.2.2.symm) }
    rw [← Fintype.card_congr σ]
    simp
  let eA : Fin (g + n - 1) ≃ Fin n ⊕ Fin t :=
    (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega)).symm
  let eB : Fin (g + n - 1) ≃ Fin g ⊕ S :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_sum, Fintype.card_fin, hS]; omega)).symm
  set cβ : Fin g ⊕ S → SimpleClosedCurve (𝓡 2) m.surface.carrier := Sum.elim y γ
  have hαd : Pairwise fun k k' => Disjoint (range (α₀ k)) (range (α₀ k')) := fun k k' h => by
    refine (disjoint_image_iff hι.injective).1 ?_
    rw [hαlev, hαlev]
    exact disjoint_lowerCircle hφ hm h
  have hyγ : ∀ l s, Disjoint (y l).range (γ s).range := fun l s => by
    rw [hγ]
    refine disjoint_left.2 fun z hz => ?_
    rintro ⟨_, ⟨v, -, rfl⟩, hv⟩
    rw [← hGfix z (Or.inl (mem_iUnion.2 ⟨l, hz⟩))] at hv
    exact disjoint_left.1 (heK s.1) (mem_range_self v)
      (G.injective hv ▸ mem_iUnion.2 ⟨l, hz⟩)
  have hβd : Pairwise fun k k' => Disjoint (cβ k).range (cβ k').range := by
    rintro (l | s) (l' | s') hne
    · exact hyd fun h => hne (congrArg Sum.inl h)
    · exact hyγ l s'
    · exact (hyγ l' s).symm
    · show Disjoint (γ s).range (γ s').range
      rw [hγ, hγ]
      exact disjoint_image_of_injective G.injective ((hed fun h => hne (congrArg Sum.inr
        (Subtype.ext h))).mono (image_subset_range _ _) (image_subset_range _ _))
  set cs : Floer.Heegaard.CurveSystem m.surface.carrier (g + n - 1) n :=
    ⟨fun k => range (α₀ (eA k)), fun k => (cβ (eB k)).range, w⟩
  have hAu : cs.alphaUnion = Aset := eA.surjective.iUnion_comp fun k => range (α₀ k)
  have hBu : cs.betaUnion = Bset := by
    refine (eB.surjective.iUnion_comp fun k => (cβ k).range).trans ?_
    rw [iUnion_sum]
    rfl
  have htr : cs.IsTransverse m.surface.orientation :=
    Floer.Heegaard.CurveSystem.isTransverse_of_curves _ (a := fun k => cα (eA k))
      (b := fun k => cβ (eB k))
      (fun k k' h => by
        simp only [cα, SimpleClosedCurve.range_ofCircle]
        exact hαd (eA.injective.ne h))
      (fun k k' h => hβd (eB.injective.ne h))
      (fun k => (SimpleClosedCurve.range_ofCircle _).symm) (fun k => rfl)
      fun k k' => by
        rcases eB k' with l | s
        exacts [hyt _ l, hγt _ s]
  have hbase : ∀ i, w i ∈ cs.complement := fun i h => by
    rcases h with h | h
    · exact (show w i ∈ Asetᶜ from hQA ▸ mem_iUnion.2 ⟨i, hwQ i⟩) (hAu ▸ h)
    · exact (show w i ∈ Bsetᶜ from hcov ▸ mem_iUnion.2 ⟨i, hwO i⟩) (hBu ▸ h)
  let D : Floer.Heegaard.PointedHeegaardDiagram :=
    { surface := m.surface.carrier
      orientation := m.surface.orientation
      genus := g
      numBasepoints := n
      isSurfaceOfGenus := m.isSurfaceOfType
      numBasepoints_pos := hn
      curves := cs
      alpha_circle := fun k => ⟨α₀ (eA k), hα₀ _, rfl⟩
      beta_circle := fun k => by
        obtain ⟨f, hf, hfe⟩ :=
          SimpleClosedCurve.exists_isSmoothEmbedding_circle m.surface.orientation (cβ (eB k))
        refine ⟨f, hf, subset_antisymm ?_ ?_⟩
        · rintro _ ⟨u, rfl⟩
          obtain ⟨s, rfl⟩ := Circle.exp_surjective u
          refine ⟨s / (2 * π), ?_⟩
          rw [← hfe]
          congr 1
          congr 1
          field_simp
        · rintro _ ⟨s, rfl⟩
          exact ⟨_, hfe s⟩
      alpha_disjoint := fun k k' h => hαd (eA.injective.ne h)
      beta_disjoint := fun k k' h => hβd (eB.injective.ne h)
      isTransverse := htr
      base_mem_complement := hbase
      existsUnique_base_alpha := fun z hz => by rw [hAu] at hz ⊢; exact hQu.1 z hz
      existsUnique_base_beta := fun z hz => by rw [hBu] at hz ⊢; exact hOu.1 z hz }
  have hH : Manifold3.IsHeegaardSplitting g N N' := by
    have h := m.isHeegaardSplitting 0
    rw [neg_zero] at h
    have h' := (Bridge.isHeegaardSplitting_ofOther h).image Φ.toHomeomorph
    rw [show Φ.toHomeomorph '' m.sideBelow 0 = N from hlow,
      show Φ.toHomeomorph '' m.reverse.sideBelow 0 = N' from hhigh] at h'
    exact h'
  have : ConnectedSpace D.surface := m.connectedSpace
  obtain ⟨oX, α, β, hsys, hαr, hβr⟩ := Diag.exists_isSmoothDiagram_of_system o D hC hinj hH h₁ h₂
    (hr.trans hfr) (fun k γ' hγe hγr => by
      obtain ⟨F, hFc, hFi, hFN, hFn, hFb⟩ := exists_lowerDisc hφ hm (eA k)
      exact exists_disc_reparam hFc hFi hFN hFn hγe (hγr.trans ((hαlev _).trans hFb)))
    (fun k γ' hγe hγr => by
      rcases hk : eB k with l | s
      · have hr' : range γ' = Φ '' ((fun p => m.collar (p, 0)) '' (y l).range) := by
          rw [hγr, image_image]
          refine Eq.trans ?_ (image_congr' fun p => congrFun hlev p)
          rw [show cs.beta k = (cβ (eB k)).range from rfl, hk]
          rfl
        obtain ⟨F, hF, hFV, hFn, hFb⟩ := Manifold3.exists_disc_of_boundsDiscSystem hyB l
          (α := Φ.symm ∘ γ') (Φ.symm.toHomeomorph.isEmbedding.comp hγe) (by
            rw [range_comp, hr', image_image]
            simp only [Φ.symm_apply_apply, image_id'])
        refine ⟨Φ ∘ F, Φ.toHomeomorph.isEmbedding.comp hF, ?_, fun z => ?_, fun z u hz => ?_⟩
        · rw [range_comp, ← hhigh]
          exact image_mono hFV
        · rw [← hlow, comp_apply]
          refine Φ.injective.mem_set_image.trans ?_
          exact ⟨fun h => (hFn z).1 ⟨h, hFV (mem_range_self z)⟩, fun h => ((hFn z).2 h).1⟩
        · rw [comp_apply, hFb z u hz, comp_apply, Φ.apply_symm_apply]
      · set f : ℂ → m.surface.carrier := fun z =>
          G (e s.1 ((4 : ℝ) • Complex.orthonormalBasisOneI.repr z))
        have hfi : Injective f := fun z z' h => by
          have := (he _).injective (G.injective h)
          exact Complex.orthonormalBasisOneI.repr.injective
            (smul_right_injective E2 (by norm_num : (4 : ℝ) ≠ 0) this)
        have hfc : Continuous f := G.continuous.comp ((he _).continuous.comp
          (Complex.orthonormalBasisOneI.repr.continuous.const_smul (4 : ℝ)))
        refine exists_disc_reparam (D := fun z : closedBall (0 : ℂ) 1 => C (f z, 1 - ‖(z : ℂ)‖))
          (hC.contMDiff.continuous.comp ((hfc.comp continuous_subtype_val).prodMk
            (continuous_const.sub continuous_subtype_val.norm)))
          (fun z z' h => Subtype.ext (hfi (congrArg Prod.fst (hinj h)))) ?_ (fun z => ?_) hγe ?_
        · rintro _ ⟨z, rfl⟩
          exact (h₂ _ _).2 (sub_nonneg.2 (mem_closedBall_zero_iff.1 z.2))
        · rw [h₁, sub_nonpos]
          exact ⟨fun h => le_antisymm (mem_closedBall_zero_iff.1 z.2) h, fun h => h.ge⟩
        · rw [hγr, show cs.beta k = (cβ (eB k)).range from rfl, hk,
            show (cβ (Sum.inr s)).range = (γ s).range from rfl, hγ]
          ext p
          constructor
          · rintro ⟨_, ⟨_, ⟨v, hv, rfl⟩, rfl⟩, rfl⟩
            rw [mem_sphere_zero_iff_norm] at hv
            set z₀ : ℂ := Complex.orthonormalBasisOneI.repr.symm ((4 : ℝ)⁻¹ • v)
            have hz₀ : ‖z₀‖ = 1 := by
              rw [LinearIsometryEquiv.norm_map, norm_smul, hv]
              norm_num
            refine ⟨⟨z₀, mem_closedBall_zero_iff.2 hz₀.le⟩, hz₀, ?_⟩
            show C (f z₀, 1 - ‖z₀‖) = C (G (e s.1 v), 0)
            rw [hz₀, sub_self]
            show C (G (e s.1 ((4 : ℝ) • Complex.orthonormalBasisOneI.repr z₀)), 0) = _
            rw [LinearIsometryEquiv.apply_symm_apply, smul_smul]
            norm_num
          · rintro ⟨z, hz, rfl⟩
            refine ⟨f z, ⟨_, ⟨_, ?_, rfl⟩, rfl⟩, ?_⟩
            · rw [mem_sphere_zero_iff_norm, norm_smul, LinearIsometryEquiv.norm_map,
                show ‖(z : ℂ)‖ = 1 from hz]
              norm_num
            · show C (f z, 0) = C (f z, 1 - ‖(z : ℂ)‖)
              rw [show ‖(z : ℂ)‖ = 1 from hz, sub_self])
  have hα : circleSet (fun k => Diag.level C ∘ α k) = lowerCuts T φ a := by
    rw [← hA, ← hAu, circleSet, Floer.Heegaard.CurveSystem.alphaUnion, image_iUnion]
    exact iUnion_congr fun k => by rw [range_comp, hαr]
  have hαk : ∀ k, range (Diag.level C ∘ α k) = range (lowerCircle T φ a (eA k)) := fun k =>
    (range_comp _ _).trans ((congrArg _ (hαr k)).trans (hαlev (eA k)))
  have hβ : circleSet (fun k => Diag.level C ∘ β k) = Diag.level C '' Bset := by
    rw [← hBu, circleSet, Floer.Heegaard.CurveSystem.betaUnion, image_iUnion]
    exact iUnion_congr fun k => by rw [range_comp, hβr]
  refine ⟨g, t, φ, a, θ', ε, P, m.surface.carrier, inferInstance, inferInstance, inferInstance,
    oX, C, α, β, w, hφ, hε0, by linarith, hPc, hbody, fun i s hs h =>
      disjoint_left.1 hZP (hband _ (by linarith)) h,
    fun i s u hsu => ?_, hsys, hwl, hα,
    fun i => ⟨eA.symm (Sum.inl i), ?_, fun k hk => ?_⟩,
    fun i s u hs hu h => ?_, fun hM => ?_⟩
  · rcases hsu with hs | hu
    · refine fun h => disjoint_left.1 (hZφ (mem_iUnion.1 h).choose) (hband _ (hs.trans hεδ))
        (image_subset_range _ _ (mem_iUnion.1 h).choose_spec)
    · exact hη i (by rw [mem_ball_iff_norm, add_sub_cancel_left, Real.norm_eq_abs]
                     exact hu.trans_lt (hεi i).1) s
  · rw [hαk, eA.apply_symm_apply]
    rfl
  · rw [hαk]
    exact disjoint_lowerCircle_boundaryTorus hφ fun h => hk ((eA.symm_apply_eq.2 h.symm).symm)
  · obtain ⟨z, hz, hzl⟩ := hseg i hs hu
    rw [hβ, ← hzl, hι.injective.mem_set_image] at h
    exact (show z ∈ Bsetᶜ from hcov ▸ mem_iUnion.2 ⟨i, hz⟩) h
  · have hset : N ∩ N' = range (Diag.level C) := (hr.trans hfr).symm
    have hoff : ∀ {i j z}, z ∈ Q i → z ∈ O j →
        Diag.level C z ∈ (N ∩ N') \ (circleSet (fun k => Diag.level C ∘ α k) ∪
          circleSet fun k => Diag.level C ∘ β k) ∧
        Diag.level C z ∈ connectedComponentIn
          ((N ∩ N') \ circleSet fun k => Diag.level C ∘ α k) (Diag.level C (w i)) ∧
        Diag.level C z ∈ connectedComponentIn
          ((N ∩ N') \ circleSet fun k => Diag.level C ∘ β k) (Diag.level C (w j)) := by
      intro i j z hi hj
      have hzA : z ∈ Asetᶜ := hQA ▸ mem_iUnion.2 ⟨i, hi⟩
      have hzB : z ∈ Bsetᶜ := hcov ▸ mem_iUnion.2 ⟨j, hj⟩
      rw [hα, hβ, ← hA, hset]
      refine ⟨⟨mem_range_self z, ?_⟩, ?_, ?_⟩
      · rw [mem_union, hι.injective.mem_set_image, hι.injective.mem_set_image, not_or]
        exact ⟨hzA, hzB⟩
      · rw [Floer.Heegaard.CurveSystem.connectedComponentIn_range_sdiff hι _
          (hQA ▸ mem_iUnion.2 ⟨i, hwQ i⟩ : w i ∈ Asetᶜ), hι.injective.mem_set_image,
          hQu.2 i _ (hwQ i)]
        exact hi
      · rw [Floer.Heegaard.CurveSystem.connectedComponentIn_range_sdiff hι _
          (hcov ▸ mem_iUnion.2 ⟨j, hwO j⟩ : w j ∈ Bsetᶜ), hι.injective.mem_set_image,
          hOu.2 j _ (hwO j)]
        exact hj
    refine isAdmissibleDiagram_of_linked hM hsys.isPointed i₀ fun i => ?_
    have hQe : ∀ {i} v, e (i, true) v ∈ Q i := fun {i} v => hpiece
      (by
        obtain ⟨v', -, hv'⟩ := helev (i, true) v
        rw [hv']
        exact ⟨_, ⟨mem_univ _, by simp⟩, rfl⟩) (heU (i, true) (mem_range_self v)).2
    have hpO : e (i, true) 0 ∈ O i₀ :=
      hrest (fun h => Bool.noConfusion h.2) (by simp)
    obtain ⟨hp1, hp2, hp3⟩ := hoff (hQe 0) hpO
    rcases eq_or_ne i i₀ with rfl | hi
    · exact ⟨_, _, hp1, hp1, hp2, hp3, hp2, hp3⟩
    · obtain ⟨hq1, hq2, hq3⟩ := hoff (z := q (idx i)) (j := i) (hQe _) (by
        rw [hO1 hi]
        exact hGq ⟨idx i, hi, rfl⟩)
      exact ⟨_, _, hp1, hq1, hp2, hp3, hq2, hq3⟩

end FloerAnalysis.Link

end
