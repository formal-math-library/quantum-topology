/-
Periodic domains of a stabilised diagram.
-/
import Canon.FloerAnalysis.HatComplex
import Canon.FloerAnalysis.Moves
import Canon.Lemmas.FloerAnalysis.MOV.SplitDomain
import Canon.Lemmas.FloerAnalysis.Stab.CrossingCharts
import Canon.Lemmas.Topology.UnitDiscPieces

/-!
# Periodic domains under stabilisation

Periodic domains of a diagram and of a stabilisation of it correspond: off the point of the
connected sum they are carried by the diffeomorphism, and near that point, as near the two new
circles, they are constant.  So a stabilisation of an admissible diagram is admissible, and a set
of further points filters the one diagram exactly when its image filters the other.

## Main results

* `FloerAnalysis.Stab.exists_isSplit_pullback`, `exists_isSplit_pushforward`: split functions on
  the two sides of a homeomorphism of a punctured space.
* `FloerAnalysis.PointedDiagram.IsStabilisation.isAdmissible`.
* `FloerAnalysis.PointedDiagram.IsStabilisation.vanishesOnPeriodic_iff`.
-/

open Set Topology Metric
open scoped Manifold ContDiff

namespace FloerAnalysis

namespace Stab

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  (e : OpenPartialHomeomorph X Y) {A B : Set X} {A' B' : Set Y}

/-- At the points of its domain a partial homeomorphism pulls a local splitting back. -/
theorem exists_split_at (hA : ∀ x ∈ e.source, e x ∈ A' → x ∈ A)
    (hB : ∀ x ∈ e.source, e x ∈ B' → x ∈ B) {φ : X → ℤ} {ψ : Y → ℤ} (hψ : IsSplit A' B' ψ)
    (hφ : ∀ x ∈ e.source, φ x = ψ (e x)) {p : X} (hp : p ∈ e.source) :
    ∃ U, IsOpen U ∧ p ∈ U ∧ ∃ f g : X → ℤ, ContinuousOn f (U \ A) ∧ ContinuousOn g (U \ B) ∧
      ∀ x ∈ U \ (A ∪ B), φ x = f x + g x := by
  obtain ⟨U, hU, hpU, f, g, hf, hg, hfg⟩ := hψ (e p)
  refine ⟨e.source ∩ e ⁻¹' U, e.isOpen_inter_preimage hU, ⟨hp, hpU⟩, f ∘ e, g ∘ e,
    hf.comp (e.continuousOn.mono fun x hx => hx.1.1) fun x hx => ⟨hx.1.2, fun h => hx.2 ?_⟩,
    hg.comp (e.continuousOn.mono fun x hx => hx.1.1) fun x hx => ⟨hx.1.2, fun h => hx.2 ?_⟩,
    fun x hx => ?_⟩
  · exact hA x hx.1.1 h
  · exact hB x hx.1.1 h
  · rw [hφ x hx.1.1]
    exact hfg (e x) ⟨hx.1.2, fun h => hx.2 (h.imp (hA x hx.1.1) (hB x hx.1.1))⟩

/-- A split function on the target of a homeomorphism off a point `p` gives one on the whole
space, if `p` lies off both sets and has neighbourhoods that stay preconnected without it.  Its
value at `p` is a value of it nearby. -/
theorem exists_isSplit_pullback {p : X} (hsrc : e.source = {p}ᶜ)
    (hA : ∀ x ∈ e.source, e x ∈ A' → x ∈ A) (hB : ∀ x ∈ e.source, e x ∈ B' → x ∈ B)
    (hN : ∃ N, IsOpen N ∧ p ∈ N ∧ Disjoint N (A ∪ B) ∧ IsPreconnected (N \ {p}) ∧
      (N \ {p}).Nonempty)
    {ψ : Y → ℤ} (hψ : IsSplit A' B' ψ) :
    ∃ φ : X → ℤ, IsSplit A B φ ∧ (∀ x ∈ e.source, φ x = ψ (e x)) ∧
      ∃ x ∈ e.source, x ∉ A ∪ B ∧ φ p = φ x := by
  classical
  obtain ⟨N, hNo, hpN, hNAB, hNc, x₀, hx₀⟩ := hN
  have hmem : ∀ x ∈ N \ {p}, x ∈ e.source ∧ x ∉ A ∪ B := fun x hx =>
    ⟨hsrc ▸ hx.2, Set.disjoint_left.1 hNAB hx.1⟩
  have hcont : ContinuousOn (ψ ∘ e) (N \ {p}) :=
    hψ.continuousOn.comp (e.continuousOn.mono fun x hx => (hmem x hx).1) fun x hx h =>
      (hmem x hx).2 (h.imp (hA x (hmem x hx).1) (hB x (hmem x hx).1))
  set φ : X → ℤ := Function.update (ψ ∘ e) p (ψ (e x₀)) with hφdef
  have hφ : ∀ x ∈ e.source, φ x = ψ (e x) := fun x hx =>
    Function.update_of_ne (by rw [hsrc] at hx; exact hx) _ _
  have hconst : ∀ x ∈ N, φ x = ψ (e x₀) := by
    intro x hx
    rcases eq_or_ne x p with rfl | hne
    · simp [hφdef]
    · rw [hφ x (hmem x ⟨hx, hne⟩).1]
      exact eq_of_continuousOn_of_isPreconnected hcont hNc Subset.rfl ⟨hx, hne⟩ hx₀
  refine ⟨φ, fun q => ?_, hφ, x₀, (hmem x₀ hx₀).1, (hmem x₀ hx₀).2,
    (hconst p hpN).trans (hconst x₀ hx₀.1).symm⟩
  rcases eq_or_ne q p with rfl | hne
  · exact ⟨N, hNo, hpN, fun _ => ψ (e x₀), 0, continuousOn_const, continuousOn_const,
      fun x hx => by simp [hconst x hx.1]⟩
  · exact exists_split_at e hA hB hψ hφ (hsrc ▸ hne)

/-- A split function on a compact space gives one beyond a homeomorphism of it without a point
`p` off both sets: it is constant off the target and near it. -/
theorem exists_isSplit_pushforward [CompactSpace X] [T2Space Y] {p : X} (hsrc : e.source = {p}ᶜ)
    (hA : ∀ x ∈ e.source, x ∈ A → e x ∈ A') (hB : ∀ x ∈ e.source, x ∈ B → e x ∈ B')
    (hAc : IsClosed A) (hBc : IsClosed B) (hpA : p ∉ A) (hpB : p ∉ B)
    {φ : X → ℤ} (hφ : IsSplit A B φ) :
    ∃ ψ : Y → ℤ, IsSplit A' B' ψ ∧ ∀ x ∈ e.source, ψ (e x) = φ x := by
  classical
  have hO : IsOpen (A ∪ B)ᶜ := (hAc.union hBc).isOpen_compl
  have hpO : p ∈ (A ∪ B)ᶜ := fun h => h.elim hpA hpB
  obtain ⟨N, hN, hNo, hpN⟩ : ∃ N, N ⊆ {x | φ x = φ p} ∧ IsOpen N ∧ p ∈ N := by
    refine _root_.mem_nhds_iff.1 ?_
    exact (hφ.continuousOn.continuousAt (hO.mem_nhds hpO)).preimage_mem_nhds
      (isOpen_discrete {φ p} |>.mem_nhds rfl)
  have hcs : Nᶜ ⊆ e.source := fun x hx => hsrc ▸ fun h => hx (h ▸ hpN)
  have hK : IsClosed (e '' Nᶜ) :=
    ((hNo.isClosed_compl.isCompact).image_of_continuousOn (e.continuousOn.mono hcs)).isClosed
  set ψ : Y → ℤ := fun y => if y ∈ e.target then φ (e.symm y) else φ p with hψdef
  refine ⟨ψ, fun q => ?_, fun x hx => by simp [hψdef, e.map_source hx, e.left_inv hx]⟩
  by_cases hq : q ∈ e.target
  · exact exists_split_at e.symm
      (fun y hy h => e.right_inv hy ▸ hA _ (e.map_target hy) h)
      (fun y hy h => e.right_inv hy ▸ hB _ (e.map_target hy) h) hφ
      (fun y hy => if_pos hy) hq
  · refine ⟨(e '' Nᶜ)ᶜ, hK.isOpen_compl, ?_, fun _ => φ p, 0, continuousOn_const,
      continuousOn_const, fun y hy => ?_⟩
    · rintro ⟨x, hx, rfl⟩
      exact hq (e.map_source (hcs hx))
    · simp only [hψdef, Pi.zero_apply, add_zero]
      split_ifs with hyt
      · by_contra hne
        exact hy.1 ⟨e.symm y, fun h => hne (hN h), e.right_inv hyt⟩
      · rfl

/-- A point of a surface has arbitrarily small neighbourhoods preconnected without it. -/
theorem exists_punctured_preconnected {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {p : S}
    {O : Set S} (hO : O ∈ 𝓝 p) :
    ∃ N, IsOpen N ∧ p ∈ N ∧ N ⊆ O ∧ IsPreconnected (N \ {p}) ∧ (N \ {p}).Nonempty := by
  set φ := chartAt ℂ p
  have hp : p ∈ φ.source := mem_chart_source ℂ p
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem
    (φ.open_target.mem_nhds (φ.map_source hp))
    ((φ.continuousAt_symm (φ.map_source hp)).preimage_mem_nhds (by rwa [φ.left_inv hp])))
  refine ⟨φ.symm '' ball (φ p) r, φ.symm.isOpen_image_of_subset_source isOpen_ball
    (fun x hx => (hsub hx).1), ⟨φ p, mem_ball_self hr, φ.left_inv hp⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (hsub hx).2
  · have heq : φ.symm '' ball (φ p) r \ {p} = φ.symm '' (ball (φ p) r \ {φ p}) := by
      ext x
      constructor
      · rintro ⟨⟨z, hz, rfl⟩, hne⟩
        exact ⟨z, ⟨hz, fun h => hne (show φ.symm z = p by rw [h, φ.left_inv hp])⟩, rfl⟩
      · rintro ⟨z, ⟨hz, hne⟩, rfl⟩
        exact ⟨⟨z, hz, rfl⟩, fun h => hne (show z = φ p by rw [← h, φ.right_inv (hsub hz).1])⟩
    rw [heq]
    refine IsPreconnected.image ?_ _ (φ.continuousOn_symm.mono fun x hx => (hsub hx.1).1)
    have : (fun w : ℂ => φ p + r • w) '' (ball 0 1 \ {0}) = ball (φ p) r \ {φ p} := by
      ext z
      constructor
      · rintro ⟨w, ⟨hw, hw0⟩, rfl⟩
        refine ⟨?_, fun h => hw0 ?_⟩
        · rw [mem_ball_zero_iff] at hw
          simpa [mem_ball, dist_eq_norm, norm_smul, abs_of_pos hr] using
            mul_lt_of_lt_one_right hr hw
        · simpa [hr.ne'] using h
      · rintro ⟨hz, hne⟩
        refine ⟨r⁻¹ • (z - φ p), ⟨?_, ?_⟩, by simp [hr.ne']⟩
        · rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr,
            inv_mul_lt_iff₀ hr, mul_one]
          simpa [mem_ball, dist_eq_norm] using hz
        · simpa [hr.ne', sub_eq_zero] using hne
    rw [← this]
    exact Complex.isPreconnected_ball_diff_zero.image _ (by fun_prop)
  · refine ⟨φ.symm (φ p + (r / 2 : ℝ)), ⟨φ p + (r / 2 : ℝ), ?_, rfl⟩, ?_⟩
    · simp [mem_ball, dist_eq_norm, abs_of_pos hr, hr]
    · intro h
      have hm : φ p + ((r / 2 : ℝ) : ℂ) ∈ φ.target :=
        (hsub (by simp [mem_ball, dist_eq_norm, abs_of_pos hr, hr])).1
      have := congrArg φ (show φ.symm (φ p + ((r / 2 : ℝ) : ℂ)) = p from h)
      rw [φ.right_inv hm] at this
      simp [hr.ne'] at this

end Stab

namespace PointedDiagram.IsStabilisation

variable {D D' : PointedDiagram} {z : Set D.Surface} {z' : Set D'.Surface}

open Manifold3 in
/-- The data of a stabilisation as periodic domains see them. -/
theorem exists_punctured_homeomorph (h : IsStabilisation D z D' z') :
    ∃ (p : D.Surface) (f : OpenPartialHomeomorph D.Surface D'.Surface),
      p ∉ circleSet D.lower ∧ p ∉ circleSet D.upper ∧ p ∉ range D.w ∧ p ∉ z ∧
      f.source = {p}ᶜ ∧ f.targetᶜ ⊆ circleSet D'.lower ∪ circleSet D'.upper ∧
      (∀ x ∈ f.source, x ∈ circleSet D.lower ↔ f x ∈ circleSet D'.lower) ∧
      (∀ x ∈ f.source, x ∈ circleSet D.upper ↔ f x ∈ circleSet D'.upper) ∧
      f '' range D.w = range D'.w ∧ f '' z = z' := by
  obtain ⟨p, a, b, -, f, hp, -, hsrc, htgt, -, -, -, hlow, hup, hw, hz⟩ := h
  simp only [mem_union, not_or] at hp
  obtain ⟨⟨⟨hpl, hpu⟩, hpw⟩, hpz⟩ := hp
  have key : ∀ (γ : Fin D.d → Circle → D.Surface) (γ' : Fin D'.d → Circle → D'.Surface)
      (a : Fin D'.d), Disjoint f.target (range (γ' a)) → (p ∉ ⋃ i, range (γ i)) →
      range (range ∘ γ') = insert (range (γ' a)) (range fun i => range (f ∘ γ i)) →
      ∀ x ∈ f.source, x ∈ circleSet γ ↔ f x ∈ circleSet γ' := by
    intro γ γ' a hdis hpγ heq x hx
    have hset : circleSet γ' = range (γ' a) ∪ f '' circleSet γ := by
      rw [circleSet, circleSet, ← sUnion_range, show (fun i => range (γ' i)) = range ∘ γ' from rfl,
        heq, sUnion_insert, sUnion_range, image_iUnion]
      simp only [range_comp]
    rw [hset]
    refine ⟨fun h => Or.inr (mem_image_of_mem f h), ?_⟩
    rintro (h | ⟨y, hy, he⟩)
    · exact absurd h (Set.disjoint_left.1 hdis (f.map_source hx))
    · have hys : y ∈ f.source := hsrc ▸ fun h => hpγ (h ▸ hy)
      exact f.injOn hys hx he ▸ hy
  have hta : Disjoint f.target (range (D'.lower a)) :=
    Set.disjoint_left.2 fun x hx hxa => by rw [htgt] at hx; exact hx (Or.inl hxa)
  have htb : Disjoint f.target (range (D'.upper b)) :=
    Set.disjoint_left.2 fun x hx hxb => by rw [htgt] at hx; exact hx (Or.inr hxb)
  refine ⟨p, f, hpl, hpu, hpw, hpz, hsrc, ?_, key D.lower D'.lower a hta hpl hlow,
    key D.upper D'.upper b htb hpu hup, hw, hz⟩
  rw [htgt, compl_compl]
  exact union_subset_union (subset_iUnion (fun i => range (D'.lower i)) a)
    (subset_iUnion (fun i => range (D'.upper i)) b)

/-- A periodic domain of the stabilisation comes from one of the diagram. -/
theorem exists_isPeriodicDomain_pullback {p : D.Surface}
    {f : OpenPartialHomeomorph D.Surface D'.Surface} (hsrc : f.source = {p}ᶜ)
    (hpA : p ∉ Manifold3.circleSet D.lower) (hpB : p ∉ Manifold3.circleSet D.upper)
    (hpw : p ∉ range D.w) (hw : f '' range D.w = range D'.w)
    (hA : ∀ x ∈ f.source, x ∈ Manifold3.circleSet D.lower ↔ f x ∈ Manifold3.circleSet D'.lower)
    (hB : ∀ x ∈ f.source, x ∈ Manifold3.circleSet D.upper ↔ f x ∈ Manifold3.circleSet D'.upper)
    {ψ : D'.Surface → ℤ}
    (hψ : Manifold3.IsPeriodicDomain univ (Manifold3.circleSet D'.lower)
      (Manifold3.circleSet D'.upper) (range D'.w) ψ) :
    ∃ φ, Manifold3.IsPeriodicDomain univ (Manifold3.circleSet D.lower)
        (Manifold3.circleSet D.upper) (range D.w) φ ∧
      (∀ x ∈ f.source, φ x = ψ (f x)) ∧
      ∃ x ∈ f.source, x ∉ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∧
        φ p = φ x := by
  have : LocallyConnectedSpace D'.Surface := ChartedSpace.locallyConnectedSpace ℂ D'.Surface
  have hclA := isClosed_iUnion_of_finite fun i => (D.isClosed_circles i).1
  have hclB := isClosed_iUnion_of_finite fun i => (D.isClosed_circles i).2
  obtain ⟨N, hNo, hpN, hNO, hNc, hNn⟩ := Stab.exists_punctured_preconnected
    ((hclA.union hclB).isOpen_compl.mem_nhds (x := p) fun h => h.elim hpA hpB)
  obtain ⟨φ, hφ, hval, hx⟩ := Stab.exists_isSplit_pullback f hsrc (fun x hx => (hA x hx).2)
    (fun x hx => (hB x hx).2)
    ⟨N, hNo, hpN, Set.disjoint_left.2 fun x hx => hNO hx, hNc, hNn⟩
    (isSplit_of_isPeriodicDomain (isClosed_iUnion_of_finite fun i => (D'.isClosed_circles i).1)
      (isClosed_iUnion_of_finite fun i => (D'.isClosed_circles i).2)
      (fun _ => D'.exists_isCrossingChart) hψ)
  refine ⟨φ, isPeriodicDomain_of_isSplit hφ fun y hy => ?_, hval, hx⟩
  rw [hval y (hsrc ▸ fun h => hpw (h ▸ hy))]
  exact hψ.2.1 _ (hw ▸ mem_image_of_mem f hy)

/-- A stabilisation of an admissible diagram is admissible. -/
theorem isAdmissible (h : IsStabilisation D z D' z') (hD : D.IsAdmissible) : D'.IsAdmissible := by
  obtain ⟨p, f, hpA, hpB, hpw, -, hsrc, htgt, hA, hB, hw, -⟩ := h.exists_punctured_homeomorph
  intro ψ hψ hpos y hy
  obtain ⟨φ, hφ, hval, x₀, hx₀, hx₀AB, hp₀⟩ :=
    exists_isPeriodicDomain_pullback hsrc hpA hpB hpw hw hA hB hψ
  have hnn : ∀ x, x ∈ f.source →
      x ∉ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper → 0 ≤ φ x := fun x hxs hx => by
    rw [hval x hxs]
    exact hpos _ ⟨mem_univ _, fun h' => hx (h'.imp (hA x hxs).2 (hB x hxs).2)⟩
  have hzero := hD φ hφ fun x hx => by
    rcases eq_or_ne x p with rfl | hne
    · exact hp₀ ▸ hnn x₀ hx₀ hx₀AB
    · exact hnn x (hsrc ▸ hne) hx.2
  have hyt : y ∈ f.target := not_not.1 fun hn => hy.2 (htgt hn)
  have hys := f.map_target hyt
  have := hzero (f.symm y) ⟨mem_univ _, fun h' => hy.2 (by
    have := h'.imp (hA _ hys).1 (hB _ hys).1
    rwa [f.right_inv hyt] at this)⟩
  rwa [hval _ hys, f.right_inv hyt] at this

/-- The further points filter a diagram exactly when their images filter its stabilisation. -/
theorem vanishesOnPeriodic_iff {z : Finset D.Surface} {z' : Finset D'.Surface}
    (h : IsStabilisation D (z : Set D.Surface) D' (z' : Set D'.Surface)) :
    D.VanishesOnPeriodic z ↔ D'.VanishesOnPeriodic z' := by
  classical
  obtain ⟨p, f, hpA, hpB, hpw, hpz, hsrc, -, hA, hB, hw, hz⟩ := h.exists_punctured_homeomorph
  have hzs : ∀ x ∈ z, x ∈ f.source := fun x hx => hsrc ▸ fun h => hpz (h ▸ hx)
  have himg : z' = z.image f := by
    rw [← Finset.coe_inj, Finset.coe_image, hz]
  have hsum : ∀ (φ : D.Surface → ℤ) (ψ : D'.Surface → ℤ), (∀ x ∈ f.source, φ x = ψ (f x)) →
      ∑ x ∈ z', ψ x = ∑ x ∈ z, φ x := fun φ ψ hval => by
    rw [himg, Finset.sum_image (f.injOn.mono hzs)]
    exact Finset.sum_congr rfl fun x hx => (hval x (hzs x hx)).symm
  constructor
  · intro hv ψ hψ
    obtain ⟨φ, hφ, hval, -⟩ := exists_isPeriodicDomain_pullback hsrc hpA hpB hpw hw hA hB hψ
    rw [hsum φ ψ hval]
    exact hv φ hφ
  · intro hv φ hφ
    have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
    have hclA := isClosed_iUnion_of_finite fun i => (D.isClosed_circles i).1
    have hclB := isClosed_iUnion_of_finite fun i => (D.isClosed_circles i).2
    obtain ⟨ψ, hψ, hval⟩ := Stab.exists_isSplit_pushforward f hsrc (fun x hx => (hA x hx).1)
      (fun x hx => (hB x hx).1) hclA hclB hpA hpB
      (isSplit_of_isPeriodicDomain hclA hclB (fun _ => D.exists_isCrossingChart) hφ)
    rw [← hsum φ ψ fun x hx => (hval x hx).symm]
    refine hv ψ (isPeriodicDomain_of_isSplit hψ ?_)
    rw [← hw]
    rintro _ ⟨y, hy, rfl⟩
    rw [hval y (hsrc ▸ fun h => hpw (h ▸ hy))]
    exact hφ.2.1 y hy

end PointedDiagram.IsStabilisation

end FloerAnalysis
