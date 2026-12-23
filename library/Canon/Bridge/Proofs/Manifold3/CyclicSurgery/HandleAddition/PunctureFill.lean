/-
Filling punctures whose small loops a map kills.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.CutInjective
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DiscNeighbourhood
import Canon.Other.Proofs.Lemmas.Manifold.Surface.NullhomotopicCurve

/-!
# Filling punctures

When a map of a surface without finitely many points kills the small loops at some of them, it
kills every loop that dies when these points are put back.

## Main results

* `CyclicSurgery.map_eq_one_of_fill`
-/

noncomputable section

open Set Metric Function Topology Canon
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk

namespace CyclicSurgery

variable {S X : Type} [TopologicalSpace S] [T2Space S] [TopologicalSpace X]

omit [T2Space S] in
/-- A neighbourhood of a point has in it an embedded plane centred at the point. -/
theorem exists_plane_subset (hS : HasPlaneCharts S) {p : S} {W : Set S} (hW : W ∈ 𝓝 p) :
    ∃ d : ℂ → S, IsOpenEmbedding d ∧ d 0 = p ∧ range d ⊆ W := by
  obtain ⟨e, he⟩ := hS p
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 ((e.isOpen_inter_preimage_symm
    isOpen_interior).mem_nhds ⟨e.map_source he, show e.symm (e p) ∈ interior W by
      rw [e.left_inv he]; exact mem_interior_iff_mem_nhds.2 hW⟩)
  let u := OpenPartialHomeomorph.univBall (e p) r
  have hut : ∀ z, u z ∈ ball (e p) r := fun z =>
    (OpenPartialHomeomorph.univBall_target (e p) hr).subset
      (u.map_source (by simp [u]))
  let q := u.trans e.symm
  have hq : q.source = univ := eq_univ_of_forall fun z => ⟨by simp [u], (hsub (hut z)).1⟩
  refine ⟨q, q.isOpenEmbedding hq, ?_, ?_⟩
  · show e.symm (u 0) = p
    rw [OpenPartialHomeomorph.univBall_apply_zero, e.left_inv he]
  · rintro _ ⟨z, rfl⟩
    exact interior_subset (hsub (hut z)).2

variable [PathConnectedSpace X] (hS : HasPlaneCharts S) {P R : Set S} (hP : P.Finite)
  (hRP : R ⊆ P) (f : C((Pᶜ : Set S), X))
  (hsmall : ∀ p ∈ P, p ∉ R → ∃ W ∈ 𝓝 p, ∀ (x : (Pᶜ : Set S)) (l : Path x x),
    (∀ t, (l t : S) ∈ W) → (l.map f.continuous).Homotopic (Path.refl (f x)))
include hS hP hRP hsmall

/-- **Filling.**  A map kills the loops that die when points with killed small loops are put
back. -/
theorem map_eq_one_of_fill {x₀ : (Pᶜ : Set S)} {g : FundamentalGroup (Pᶜ : Set S) x₀}
    (hg : FundamentalGroup.map (ContinuousMap.inclusion (compl_subset_compl.2 hRP)) x₀ g = 1) :
    FundamentalGroup.map f x₀ g = 1 := by
  classical
  -- the discs
  obtain ⟨U, hU, hUd⟩ := hP.t2_separation
  let Δ := {p // p ∈ P ∧ p ∉ R}
  have hdisc : ∀ p : Δ, ∃ (W : Set S) (d : ℂ → S), IsOpenEmbedding d ∧ d 0 = p ∧
      range d ⊆ U p ∧ range d ∩ P ⊆ {(p : S)} ∧
      ∀ (x : (Pᶜ : Set S)) (l : Path x x), (∀ t, (l t : S) ∈ range d) →
        (l.map f.continuous).Homotopic (Path.refl (f x)) := fun p => by
    obtain ⟨W, hW, hl⟩ := hsmall p p.2.1 p.2.2
    obtain ⟨d, hd, hd0, hdW⟩ := exists_plane_subset hS
      (Filter.inter_mem hW (Filter.inter_mem ((hU p).2.mem_nhds (hU p).1)
        ((hP.sdiff (t := {(p : S)})).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)))
    exact ⟨W, d, hd, hd0, fun y hy => (hdW hy).2.1,
      fun y hy => not_not.1 fun hne => (hdW hy.1).2.2 ⟨hy.2, hne⟩,
      fun x l h => hl x l fun t => (hdW (h t)).1⟩
  choose W d hd hd0 hdU hdP hkill using hdisc
  have hdR : ∀ p y, y ∈ range (d p) → y ∈ Rᶜ := fun p y hy hyR =>
    p.2.2 ((hdP p ⟨hy, hRP hyR⟩ : y = (p : S)) ▸ hyR)
  -- values of paths
  let s : ∀ x : X, Quotient (f x₀) x := fun x => qmk (PathConnectedSpace.somePath _ x)
  let val : ∀ {x y : X}, Quotient x y → FundamentalGroup X (f x₀) := fun {x y} q =>
    (FundamentalGroup.fromPath (((s x).trans q).trans (s y).symm))⁻¹
  have hval : ∀ {x y z : X} (q : Quotient x y) (r : Quotient y z),
      val (q.trans r) = val q * val r := by
    intro x y z q r
    show _ = _⁻¹ * _⁻¹
    rw [← mul_inv_rev]
    refine congrArg (·⁻¹) ?_
    show ((s x).trans (q.trans r)).trans (s z).symm =
      (((s x).trans q).trans (s y).symm).trans (((s y).trans r).trans (s z).symm)
    simp only [Path.Homotopic.Quotient.trans_assoc]
    rw [← Path.Homotopic.Quotient.trans_assoc (s y).symm, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans]
  have hrefl : ∀ x : X, val (Quotient.refl x) = 1 := fun x => by
    have h := hval (Quotient.refl x) (Quotient.refl x)
    rwa [Path.Homotopic.Quotient.refl_trans, left_eq_mul] at h
  have hloop : ∀ {x : X} {l : Path x x}, l.Homotopic (Path.refl x) → val (qmk l) = 1 := by
    intro x l h
    rw [Path.Homotopic.Quotient.eq.2 h, Path.Homotopic.Quotient.mk_refl, hrefl]
  -- points of a punctured disc are joined there to a base point
  let D : Δ → Set (Pᶜ : Set S) := fun p => Subtype.val ⁻¹' range (d p)
  have hDc : ∀ p, IsPathConnected (D p) := fun p => by
    have : PathConnectedSpace {z : ℂ // z ≠ 0} := isPathConnected_iff_pathConnectedSpace.1
      (isPathConnected_compl_singleton_of_one_lt_rank (by simp [Complex.rank_real_complex]) 0)
    have hmem : ∀ z : {z : ℂ // z ≠ 0}, d p z ∈ (Pᶜ : Set S) := fun z h =>
      z.2 ((hd p).injective ((hdP p ⟨mem_range_self _, h⟩ : d p z = (p : S)).trans (hd0 p).symm))
    convert isPathConnected_range
      (f := fun z : {z : ℂ // z ≠ 0} => (⟨d p z, hmem z⟩ : (Pᶜ : Set S)))
      (((hd p).continuous.comp continuous_subtype_val).subtype_mk _)
    refine Subset.antisymm (fun y ⟨z, hz⟩ => ⟨⟨z, fun h0 => y.2 ?_⟩, Subtype.ext hz⟩) ?_
    · rw [← hz, h0, hd0]
      exact p.2.1
    · rintro _ ⟨z, rfl⟩
      exact mem_range_self _
  choose b hb using fun p => (hDc p).nonempty
  let a : ∀ p : Δ, S → FundamentalGroup X (f x₀) := fun p y =>
    if h : ∃ hy : y ∈ (Pᶜ : Set S), (⟨y, hy⟩ : (Pᶜ : Set S)) ∈ D p then
      val (qmk (((hDc p).joinedIn _ (hb p) _ h.choose_spec).somePath.map f.continuous))
    else 1
  have ha : ∀ p {x y : (Pᶜ : Set S)} (γ : Path x y), (∀ t, γ t ∈ D p) →
      val (qmk (γ.map f.continuous)) = (a p x)⁻¹ * a p y := by
    intro p x y γ hγ
    have hx : ∃ hx : (x : S) ∈ (Pᶜ : Set S), (⟨x, hx⟩ : (Pᶜ : Set S)) ∈ D p :=
      ⟨x.2, by simpa using hγ 0⟩
    have hy : ∃ hy : (y : S) ∈ (Pᶜ : Set S), (⟨y, hy⟩ : (Pᶜ : Set S)) ∈ D p :=
      ⟨y.2, by simpa using hγ 1⟩
    simp only [a, dif_pos hx, dif_pos hy]
    let η₁ : Path (b p) x := ((hDc p).joinedIn _ (hb p) _ hx.choose_spec).somePath
    let η₂ : Path (b p) y := ((hDc p).joinedIn _ (hb p) _ hy.choose_spec).somePath
    show _ = (val (qmk (η₁.map f.continuous)))⁻¹ * val (qmk (η₂.map f.continuous))
    let L : Path (b p) (b p) := (η₁.trans γ).trans η₂.symm
    have hL : ∀ t, (L t : S) ∈ range (d p) := fun t => by
      have ht : L t ∈ range η₁ ∪ range γ ∪ range η₂ := by
        have h := mem_range_self (f := L) t
        simp only [L, Path.trans_range, Path.symm_range] at h
        exact h
      rcases ht with (⟨u, hu⟩ | ⟨u, hu⟩) | ⟨u, hu⟩ <;> rw [← hu]
      · exact ((hDc p).joinedIn _ (hb p) _ hx.choose_spec).somePath_mem u
      · exact hγ u
      · exact ((hDc p).joinedIn _ (hb p) _ hy.choose_spec).somePath_mem u
    have h := hloop (hkill p _ L hL)
    simp only [L, Path.map_trans, ← Path.map_symm, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm] at h
    have h2 : val ((qmk (η₂.map f.continuous)).symm) = (val (qmk (η₂.map f.continuous)))⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← hval, Path.Homotopic.Quotient.symm_trans, hrefl]
    rw [hval, hval, h2, mul_inv_eq_one] at h
    rw [← h, inv_mul_cancel_left]
  -- the cover of the filled surface
  let A : Option Δ → Set (Rᶜ : Set S) := fun k =>
    Subtype.val ⁻¹' k.elim Pᶜ fun p => range (d p)
  let toP : C(A none, (Pᶜ : Set S)) :=
    ⟨fun y => ⟨y.1.1, y.2⟩, (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let θ : ∀ k ⦃x y : A k⦄, Quotient x y → FundamentalGroup X (f x₀) := fun k =>
    match k with
    | none => fun x y q => val (q.map (f.comp toP))
    | some p => fun x y _ => (a p x.1.1)⁻¹ * a p y.1.1
  have hRo : IsOpen (Rᶜ : Set S) := (hP.subset hRP).isClosed.isOpen_compl
  have hA : ∀ k, IsOpen (A k) := fun k => IsOpen.preimage continuous_subtype_val <| by
    cases k with
    | none => exact hP.isClosed.isOpen_compl
    | some p => exact (hd p).isOpen_range
  have hcov : ∀ y : (Rᶜ : Set S), ∃ k, y ∈ A k := fun y => by
    by_cases hy : (y : S) ∈ P
    · exact ⟨some ⟨y, hy, y.2⟩, 0, hd0 _⟩
    · exact ⟨none, hy⟩
  have hnice : ∀ y : (Rᶜ : Set S), ∀ O ∈ 𝓝 y,
      ∃ N : Set (Rᶜ : Set S), IsOpen N ∧ y ∈ N ∧ N ⊆ O ∧ SimplyConnectedSpace N := fun y O hO => by
    obtain ⟨c, hc, hc0, hcO⟩ := exists_plane_subset (hS.subtype hRo) hO
    refine ⟨range c, hc.isOpen_range, ⟨0, hc0⟩, hcO, ?_⟩
    exact hc.isEmbedding.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace
  have hmix : ∀ {p : Δ} {x y : A none} {x' y' : A (some p)} (γ : Path x y) (δ : Path x' y'),
      (∀ t, (γ t : (Rᶜ : Set S)) = δ t) → θ none (qmk γ) = θ (some p) (qmk δ) := by
    intro p x y x' y' γ δ h
    have hmem : ∀ t, toP (γ t) ∈ D p := fun t => by
      show (γ t).1.1 ∈ range (d p)
      rw [h t]
      exact (δ t).2
    show val ((qmk γ).map (f.comp toP)) = (a p x'.1.1)⁻¹ * a p y'.1.1
    rw [show (x'.1 : S) = (toP x : S) by
        simpa [toP] using congrArg Subtype.val (h 0).symm,
      show (y'.1 : S) = (toP y : S) by
        simpa [toP] using congrArg Subtype.val (h 1).symm,
      ← ha p (γ.map toP.continuous) hmem]
    rfl
  let i : A none := ⟨ContinuousMap.inclusion (compl_subset_compl.2 hRP) x₀, x₀.2⟩
  induction g using Path.Homotopic.Quotient.ind with | mk l => ?_
  let l' : Path i i := ⟨⟨fun t => ⟨ContinuousMap.inclusion (compl_subset_compl.2 hRP) (l t),
    (l t).2⟩, (((ContinuousMap.inclusion _).continuous.comp l.continuous).subtype_mk _)⟩,
    Subtype.ext (congrArg (ContinuousMap.inclusion (compl_subset_compl.2 hRP)) l.source),
    Subtype.ext (congrArg (ContinuousMap.inclusion (compl_subset_compl.2 hRP)) l.target)⟩
  have key : θ none (qmk l') = 1 := by
    refine eq_one_of_transports hA hcov hnice θ ?_ ?_ l' ?_
    · intro k x y z q r
      cases k with
      | none =>
        show val ((q.trans r).map (f.comp toP)) = _
        rw [quotient_map_trans]
        exact hval _ _
      | some p =>
        show (a p x.1.1)⁻¹ * a p z.1.1 = (a p x.1.1)⁻¹ * a p y.1.1 * ((a p y.1.1)⁻¹ * a p z.1.1)
        group
    · intro k m x y x' y' γ δ h
      cases k with
      | none =>
        cases m with
        | none =>
          obtain rfl : x = x' := Subtype.ext (by simpa using h 0)
          obtain rfl : y = y' := Subtype.ext (by simpa using h 1)
          obtain rfl : γ = δ := Path.ext (funext fun t => Subtype.ext (h t))
          rfl
        | some p => exact hmix γ δ h
      | some p =>
        cases m with
        | none => exact (hmix δ γ fun t => (h t).symm).symm
        | some q =>
          obtain rfl : p = q := by
            by_contra hne
            exact disjoint_left.1 (hUd p.2.1 q.2.1 fun e => hne (Subtype.ext e))
              (hdU p (γ 0).2) ((congrArg Subtype.val (h 0)).symm ▸ hdU q (δ 0).2)
          have h0 : x = x' := Subtype.ext (by simpa using h 0)
          have h1 : y = y' := Subtype.ext (by simpa using h 1)
          show (a p x.1.1)⁻¹ * a p y.1.1 = (a p x'.1.1)⁻¹ * a p y'.1.1
          rw [h0, h1]
    · exact Path.Homotopic.Quotient.eq.1 hg
  change val (qmk (l.map f.continuous)) = 1 at key
  rw [inv_eq_one] at key
  have h := congrArg (fun r : Quotient (f x₀) (f x₀) => ((s (f x₀)).symm.trans r).trans (s (f x₀)))
    (show ((s (f x₀)).trans (qmk (l.map f.continuous))).trans (s (f x₀)).symm = Quotient.refl _
      from key)
  simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl] at h
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans] at h
  exact h

end CyclicSurgery

end
