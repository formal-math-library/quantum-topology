/-
Images of homotopic paths under a retraction that is only partly defined.
-/
import Canon.Lemmas.Sutured.Slides.PotentialExtension
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# Homotopies through a partly defined retraction

Let a map to a space with small null-homotopic loops be given on an open set, such that the images
of points near the complement lie near a finite set.  Then two paths in the open set which are
homotopic in the whole space have homotopic images.  Indeed, short paths closed up to a base point
form a local cocycle with values in the fundamental group which a potential makes trivial near the
finite set, so its pullback extends by the trivial value to the whole space.

## Main results

* `Path.Homotopic.of_partial_retraction`.
-/

open Set Filter Topology FloerAnalysis
open scoped unitInterval

noncomputable section

namespace Path.Homotopic

variable {X F : Type*} [TopologicalSpace X] [TopologicalSpace F] [RegularSpace F] [T1Space F]
  [LocallyPathConnectedSpace F]

omit [RegularSpace F] [T1Space F] in
/-- Short paths closed up to a base point give a local cocycle, and along a path its values
follow the classes of the closed up initial pieces. -/
theorem exists_universal_cocycle
    (hloop : ∀ x : F, ∃ N ∈ 𝓝 x, ∀ (a : F) (l : Path a a), range l ⊆ N →
      l.Homotopic (Path.refl a)) (z : F) :
    ∃ φ : F → F → FundamentalGroup F z, IsLocalCocycle φ ∧ ∀ {w : F} (γ : Path z w),
      ∃ h : I → FundamentalGroup F z, h 0 = 1 ∧
        (∀ t, ∀ᶠ s in 𝓝 t, h s = h t * φ (γ t) (γ s)) ∧
        ∀ (γ' : Path z w) (h' : I → FundamentalGroup F z), h' 0 = 1 →
          (∀ t, ∀ᶠ s in 𝓝 t, h' s = h' t * φ (γ' t) (γ' s)) → h' 1 = h 1 → γ'.Homotopic γ := by
  classical
  choose N hN hnull using hloop
  set W : F → Set F := fun x => pathComponentIn (N x) x
  have hWn : ∀ x, W x ∈ 𝓝 x := fun x => pathComponentIn_mem_nhds (hN x)
  -- paths inside one small set are homotopic
  have huniq : ∀ (x : F) {a b : F} (p q : Path a b), range p ⊆ N x → range q ⊆ N x →
      Quotient.mk p = Quotient.mk q := fun x a b p q hp hq => by
    have h1 := Quotient.eq.2 (hnull x a (p.trans q.symm)
      (by rw [Path.trans_range, Path.symm_range]; exact union_subset hp hq))
    have h2 := congrArg (fun r => Quotient.trans r (Quotient.mk q)) h1
    simpa [Quotient.trans_assoc, Quotient.symm_trans, Quotient.trans_refl,
      Quotient.refl_trans] using h2
  have hsmall : ∀ x y, y ∈ W x → ∃ p : Path x y, range p ⊆ N x := fun x y hy => by
    obtain ⟨p, hp⟩ := hy
    exact ⟨p, range_subset_iff.2 hp⟩
  choose s hs using hsmall
  -- the path from the base point, and a path closed up by it
  let P : ∀ {x : F}, Joined z x → Path.Homotopic.Quotient z x := fun h => Quotient.mk h.somePath
  let close : ∀ {x y : F}, Joined z x → Joined z y → Path.Homotopic.Quotient x y →
      FundamentalGroup F z := fun hx hy r => ((P hy).trans r.symm).trans (P hx).symm
  have hclose : ∀ {x y w : F} (hx : Joined z x) (hy : Joined z y) (hw : Joined z w)
      (r : Path.Homotopic.Quotient x y) (r' : Path.Homotopic.Quotient y w),
      close hx hy r * close hy hw r' = close hx hw (r.trans r') := by
    intro x y w hx hy hw r r'
    show (((P hw).trans r'.symm).trans (P hy).symm).trans
      (((P hy).trans r.symm).trans (P hx).symm) = _
    have he : (r.trans r').symm = r'.symm.trans r.symm := by
      induction r using Quotient.ind
      induction r' using Quotient.ind
      simp only [← Quotient.mk_trans, ← Quotient.mk_symm, Path.trans_symm]
    simp only [close, he, Quotient.trans_assoc]
    rw [← Quotient.trans_assoc (P hy).symm (P hy), Quotient.symm_trans, Quotient.refl_trans]
  have hclose1 : ∀ {x : F} (hx : Joined z x), close hx hx (Quotient.refl x) = 1 := fun {x} hx => by
    show ((P hx).trans (Quotient.refl x).symm).trans (P hx).symm = Quotient.refl z
    rw [← Quotient.mk_refl, ← Quotient.mk_symm, Path.refl_symm, Quotient.mk_refl,
      Quotient.trans_refl, Quotient.trans_symm]
  have hcast : ∀ {x y x' y' : F} (hx : Joined z x) (hy : Joined z y) (hx' : Joined z x')
      (hy' : Joined z y') (ex : x' = x) (ey : y' = y) (r : Path x y),
      close hx hy (Quotient.mk r) = close hx' hy' (Quotient.mk (r.cast ex ey)) := by
    intro x y x' y' hx hy hx' hy' ex ey r
    subst ex ey
    rw [Path.cast_rfl_rfl]
  have hinj : ∀ {x y : F} (hx : Joined z x) (hy : Joined z y) {r r' : Path.Homotopic.Quotient x y},
      close hx hy r = close hx hy r' → r = r' := fun {x y} hx hy {r r'} h => by
    have h1 := congrArg (fun k => ((P hy).symm.trans k).trans (P hx))
      (show ((P hy).trans r.symm).trans (P hx).symm = ((P hy).trans r'.symm).trans (P hx).symm
        from h)
    simp only [Quotient.trans_assoc, Quotient.symm_trans, Quotient.trans_refl,
      ← Quotient.trans_assoc (P hy).symm (P hy), Quotient.refl_trans] at h1
    induction r using Quotient.ind
    induction r' using Quotient.ind
    simp only [← Quotient.mk_symm] at h1
    have h2 := (Quotient.eq.1 h1).symm₂
    simp only [Path.symm_symm] at h2
    exact Quotient.eq.2 h2
  let φ : F → F → FundamentalGroup F z := fun x y =>
    if h : y ∈ W x ∧ Joined z x ∧ Joined z y then close h.2.1 h.2.2 (Quotient.mk (s x y h.1)) else 1
  have hφ : ∀ {x y : F}, y ∈ W x → ∀ (hx : Joined z x) (hy : Joined z y) (p : Path x y),
      range p ⊆ N x → φ x y = close hx hy (Quotient.mk p) := fun {x y} hy hx hzy p hp => by
    simp only [φ, dif_pos (show y ∈ W x ∧ Joined z x ∧ Joined z y from ⟨hy, hx, hzy⟩)]
    rw [huniq x (s x y hy) p (hs x y hy) hp]
  have hφ1 : ∀ {x y : F}, ¬ Joined z x → φ x y = 1 := fun h => dif_neg fun h' => h h'.2.1
  have hloc : IsLocalCocycle φ := by
    refine ⟨fun x => ?_, fun x => ?_⟩
    · by_cases hx : Joined z x
      · rw [hφ (mem_of_mem_nhds (hWn x)) hx hx (Path.refl x)
          (by simpa [Path.refl_range] using mem_of_mem_nhds (hN x)), Quotient.mk_refl, hclose1]
      · exact hφ1 hx
    · filter_upwards [hWn x, eventually_eventually_nhds.2 (hWn x)] with y hy hyev
      filter_upwards [pathComponentIn_mem_nhds (x := y) (inter_mem hyev (hWn y))] with c hc
      have hcW : c ∈ W x ∩ W y := pathComponentIn_subset hc
      by_cases hx : Joined z x
      · obtain ⟨r, hr⟩ := hc
        have hrW : range r ⊆ W x ∩ W y := range_subset_iff.2 hr
        have hzy : Joined z y := hx.trans ⟨s x y hy⟩
        rw [hφ hcW.1 hx (hzy.trans ⟨r⟩) ((s x y hy).trans r) (by
            rw [Path.trans_range]
            exact union_subset (hs x y hy)
              ((hrW.trans inter_subset_left).trans pathComponentIn_subset)),
          hφ hy hx hzy (s x y hy) (hs x y hy),
          hφ hcW.2 hzy (hzy.trans ⟨r⟩) r
          ((hrW.trans inter_subset_right).trans pathComponentIn_subset),
          hclose, Quotient.mk_trans]
      · rw [hφ1 hx, hφ1 hx, hφ1 fun h => hx (h.trans (Joined.symm ⟨s x y hy⟩)), one_mul]
  -- the classes of the initial pieces
  have hpiece : ∀ {w : F} (γ : Path z w), ∃ h : I → FundamentalGroup F z, h 0 = 1 ∧
      (∀ t, ∀ᶠ s in 𝓝 t, h s = h t * φ (γ t) (γ s)) ∧
      h 1 = close (Joined.refl z) ⟨γ⟩ (Quotient.mk γ) := by
    intro w γ
    set f : ℝ → F := fun t => γ.extend t
    have hf : Continuous f := γ.extend.continuous
    have hfγ : ∀ t : I, f t = γ t := fun t => γ.extend_apply t.2
    let seg : ∀ a b : ℝ, Path (f a) (f b) := fun a b => (Path.segment a b).map hf
    have hseg : ∀ {a b : ℝ} (p : Path a b), Quotient.mk (seg a b) = Quotient.mk (p.map hf) :=
      fun p => Quotient.eq.2 ((SimplyConnectedSpace.paths_homotopic _ p).map ⟨f, hf⟩)
    have hj0 : Joined z (f 0) := by rw [show f 0 = z from γ.extend_zero]
    have hj : ∀ t, Joined z (f t) := fun t => hj0.trans ⟨seg 0 t⟩
    refine ⟨fun t => close (hj 0) (hj t) (Quotient.mk (seg 0 t)), ?_, fun t => ?_, ?_⟩
    · show close (hj 0) (hj (0 : ℝ)) (Quotient.mk (seg 0 0)) = 1
      rw [hseg (Path.refl 0), show (Path.refl (0 : ℝ)).map hf = Path.refl (f 0) from rfl,
        Quotient.mk_refl, hclose1]
    · obtain ⟨ε, hε, hball⟩ :=
        Metric.mem_nhds_iff.1 (hf.continuousAt.preimage_mem_nhds (hWn (f t)))
      filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
        (Metric.ball_mem_nhds (t : ℝ) hε)] with u hu
      have hr : range (seg t u) ⊆ N (f t) := by
        rintro _ ⟨r, rfl⟩
        exact pathComponentIn_subset (hball ((convex_ball (t : ℝ) ε).segment_subset
          (Metric.mem_ball_self hε) hu (Path.range_segment (t : ℝ) u ▸ mem_range_self r)))
      rw [← hfγ, ← hfγ, hφ (hball hu) (hj t) (hj u) (seg t u) hr, hclose, ← Quotient.mk_trans,
        hseg ((Path.segment (0 : ℝ) t).trans (Path.segment (t : ℝ) u)), Path.map_trans]
    · show close (hj 0) (hj (1 : ℝ)) (Quotient.mk (seg 0 1)) = _
      rw [hcast _ _ (Joined.refl z) ⟨γ⟩ γ.extend_zero.symm γ.extend_one.symm]
      congr 2
      ext t
      show f (Path.segment (0 : ℝ) 1 t) = γ t
      simp [Path.segment_apply, AffineMap.lineMap_apply, hfγ]
  refine ⟨φ, hloc, fun {w} γ => ?_⟩
  obtain ⟨h, h0, hh, h1⟩ := hpiece γ
  refine ⟨h, h0, hh, fun γ' h' h0' hh' heq => ?_⟩
  obtain ⟨k, k0, hk, k1⟩ := hpiece γ'
  have e1 := hloc.monodromy_mk γ' h' hh'
  have e2 := hloc.monodromy_mk γ' k hk
  simp only [h0'] at e1
  simp only [k0] at e2
  have e3 : h' 1 = k 1 := congrArg IsLocalCocycle.Total.value (e1.symm.trans e2)
  rw [heq, h1, k1] at e3
  exact (Quotient.eq.1 (hinj _ _ e3)).symm

/-- **Homotopic paths have homotopic images.** -/
theorem of_partial_retraction
    (hloop : ∀ x : F, ∃ N ∈ 𝓝 x, ∀ (a : F) (l : Path a a), range l ⊆ N →
      l.Homotopic (Path.refl a))
    {π : X → F} {W : Set X} (hW : IsOpen W) (hπ : ContinuousOn π W) {P : Set F} (hP : P.Finite)
    (hnear : ∀ x ∉ W, ∀ O, IsOpen O → P ⊆ O → ∀ᶠ y in 𝓝 x, y ∈ W → π y ∈ O)
    {a b : X} {p q : Path a b} (hp : ∀ t, p t ∈ W) (hq : ∀ t, q t ∈ W) (hpq : p.Homotopic q)
    {a' b' : F} (p' q' : Path a' b') (hp' : ∀ t, p' t = π (p t)) (hq' : ∀ t, q' t = π (q t)) :
    p'.Homotopic q' := by
  classical
  obtain ⟨φ, hφ, hfollow⟩ := exists_universal_cocycle hloop a'
  have hkill : Killed φ P := ⟨fun _ => 1, fun x hx => by
    have : P ∩ ((P \ {x})ᶜ) ∈ 𝓝[P] x :=
      inter_mem_nhdsWithin _ ((hP.sdiff.isClosed).isOpen_compl.mem_nhds fun h => h.2 rfl)
    filter_upwards [this] with y ⟨hy, hy'⟩
    obtain rfl : y = x := by_contra fun hne => hy' ⟨hy, hne⟩
    simp [hφ.self]⟩
  obtain ⟨N, hN, hPN, u, hu⟩ := hkill.exists_isOpen hφ hP.isCompact
  -- the cocycle of the whole space
  let ψ : X → X → FundamentalGroup F a' := fun x y =>
    if x ∈ W ∧ y ∈ W then (u (π x))⁻¹ * φ (π x) (π y) * u (π y) else 1
  have hπc : ∀ {x}, x ∈ W → ContinuousAt π x := fun hx => hπ.continuousAt (hW.mem_nhds hx)
  have hψ : IsLocalCocycle ψ := by
    refine ⟨fun x => ?_, fun x => ?_⟩
    · by_cases hx : x ∈ W
      · simp only [ψ, hx, and_self, if_true, hφ.self, mul_one, inv_mul_cancel]
      · simp only [ψ, hx, false_and, if_false]
    by_cases hx : x ∈ W
    · filter_upwards [hW.mem_nhds hx, (hπc hx).eventually (hφ.trans (π x))] with y hy htr
      filter_upwards [hW.mem_nhds hy, (hπc hy).eventually htr] with z hz htr'
      simp only [ψ, hx, hy, hz, and_self, if_true, htr']
      group
    · filter_upwards [hnear x hx N hN hPN] with y hyN
      by_cases hy : y ∈ W
      · filter_upwards [hW.mem_nhds hy, (hπc hy).eventually (hu _ (hyN hy))] with z hz hz'
        simp only [ψ, hx, hy, hz, and_self, false_and, if_true, if_false, one_mul, hz']
        group
      · exact Eventually.of_forall fun z => by
          simp only [ψ, hx, hy, false_and, if_false, mul_one]
  obtain ⟨hp0, hp1, hpf, hpuniq⟩ := hfollow p'
  obtain ⟨hq0, hq1, hqf, -⟩ := hfollow q'
  have key : ∀ (r : Path a b), (∀ t, r t ∈ W) → ∀ (r' : Path a' b'), (∀ t, r' t = π (r t)) →
      ∀ h : I → FundamentalGroup F a', h 0 = 1 →
        (∀ t, ∀ᶠ s in 𝓝 t, h s = h t * φ (r' t) (r' s)) →
        (hψ.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk r) ⟨⟨a, 1⟩, rfl⟩).1.value =
          (u a')⁻¹ * h 1 * u b' := by
    intro r hr r' hr' h h0 hh
    have hm := hψ.monodromy_mk r (fun t => (u a')⁻¹ * h t * u (r' t)) fun t => by
      filter_upwards [hh t] with s hs
      simp only [ψ, if_pos (And.intro (hr t) (hr s)), ← hr', hs]
      group
    simp only [h0, mul_one, r'.source, inv_mul_cancel, r'.target] at hm
    exact congrArg IsLocalCocycle.Total.value hm
  have h1 := key p hp p' hp' hp0 hp1 hpf
  rw [Path.Homotopic.Quotient.eq.2 hpq, key q hq q' hq' hq0 hq1 hqf] at h1
  exact (hpuniq q' hq0 hq1 hqf (mul_left_cancel (mul_right_cancel h1))).symm

end Path.Homotopic

end
