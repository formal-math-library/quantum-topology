/-
Every loop is a push when the twists along a chain and about a band through the point are there.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.BandPush
import Canon.Bridge.Proofs.Surface.DehnLickorish.ChainLoops
import Canon.Bridge.Proofs.Surface.DehnLickorish.CrossingStep
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.OnePoint
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.SameRange

/-!
# All loops at a point are pushes

Let a band through `p` off `q` have a parallel which is the first curve of a chain of `2 g` curves
on a surface of genus `g`. If the group holds the twists along both parallels and about the curves
of the chain, every loop at `p` of the surface without `q` is a push: the core is one, and along
the chain each tied curve gives the next.

## Main results

* `Surface.DehnLickorish.pushes_punctureGroup_eq_top`.
-/

open scoped Manifold ContDiff Topology unitInterval
open Set Function Canon
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient (mk)
open FundamentalGroup (fromPath)

noncomputable section

namespace Surface.DehnLickorish

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]

/-- A curve missing `q`, as a map to the surface without `q`. -/
def curveMap (γ : SimpleClosedCurve (𝓡 2) M) [T2Space M] {q : M} (h : q ∉ γ.range) :
    C(ℝ, puncturedAt q) :=
  ⟨fun t => ⟨γ t, fun hc => h ⟨t, hc⟩⟩, γ.contMDiff_toFun.continuous.subtype_mk _⟩

variable [T2Space M] [IsManifold (𝓡 2) ∞ M] {q : M} {y : puncturedAt q}

/-- The invariant carried along the chain: a tied loop round `c k`, based off the curves after it
and tied by a path missing them, is a push. -/
def ChainState (c : ℕ → SimpleClosedCurve (𝓡 2) M) (n : ℕ) (Γ : Subgroup (M ≃ₜ M)) (k : ℕ)
    (d : Σ w : puncturedAt q, Path y w × ℝ) : Prop :=
  (d.1 : M) = c k d.2.2 ∧ (∀ t, ∀ j, k + 1 ≤ j → j ≤ n → (d.2.1 t : M) ∉ (c j).range) ∧
    ∀ ℓ : Path d.1 d.1, (∀ t : I, (ℓ t : M) = c k (d.2.2 + t)) →
      tied (mk d.2.1) (mk ℓ) ∈ pushes (punctureGroup q Γ) y

/-- One crossing carries the invariant to the next curve, with the tie prolonged along the first
curve. -/
theorem exists_chainState_succ (o : ManifoldOrientation (𝓡 2) M) {Γ : Subgroup (M ≃ₜ M)}
    {c : ℕ → SimpleClosedCurve (𝓡 2) M} {n : ℕ} (hc : IsTransverseChain c n) {U : Set M}
    (hU : IsOpen U) (hqU : q ∉ U) (hcU : ∀ i, 1 ≤ i → i ≤ n → (c i).range ⊆ U)
    (hΓ : ∀ i, 1 ≤ i → i ≤ n → ∀ (b : ℝ × ℝ → M) (hb : IsAnnularBand (𝓡 2) b),
      range b ⊆ U → (range fun u : ℝ => b (u, 0)) = (c i).range →
        Band.twistHomeomorph hb 1 ∈ Γ)
    {k : ℕ} (hk : 1 ≤ k) (hkn : k + 1 ≤ n) (d : Σ w : puncturedAt q, Path y w × ℝ)
    (hd : ChainState c n Γ k d) :
    ∃ d' : Σ w : puncturedAt q, Path y w × ℝ, ChainState c n Γ (k + 1) d' ∧
      ∃ α : Path d.1 d'.1, (∀ t, (α t : M) ∈ (c k).range) ∧
        mk d'.2.1 = (mk d.2.1).trans (mk α) := by
  obtain ⟨w, τ, σw⟩ := d
  obtain ⟨hw, hτ, hloop⟩ := hd
  dsimp only at hw hτ hloop ⊢
  obtain ⟨s₀, hs₀, hs₀u⟩ :=
    SimpleClosedCurve.exists_param_of_ncard_eq_one (hc.ncard_inter k hk hkn)
  obtain ⟨t₀, ht₀⟩ := hs₀
  replace ht₀ : c (k + 1) t₀ = c k s₀ := ht₀
  obtain ⟨a, ha, hra, -⟩ := (c k).exists_shift s₀
  obtain ⟨b, hb, hrb, -⟩ := (c (k + 1)).exists_shift t₀
  have haq : q ∉ a.range := fun h => hqU (hcU k hk (by omega) (hra ▸ h))
  have h0 : a 0 = b 0 := by rw [ha, hb, zero_add, zero_add, ht₀]
  set ρ := Int.fract (σw - s₀)
  have hρ : ρ ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne (Int.fract_nonneg _) fun h => ?_, Int.fract_lt_one _⟩
    obtain ⟨m, hm⟩ := Int.fract_eq_zero_iff.1 (h : (0 : ℝ) = Int.fract (σw - s₀)).symm
    refine hτ 1 (k + 1) le_rfl hkn ?_
    rw [τ.target, hw, show σw = s₀ + m by linarith]
    exact ⟨t₀, ht₀.trans (by simpa using ((c k).periodic.int_mul m s₀).symm)⟩
  have hper : ∀ t, a (ρ - 1 + t) = c k (σw + t) := fun t => by
    rw [ha, show ρ - 1 + t + s₀ = σw + t + ((-⌊σw - s₀⌋ - 1 : ℤ) : ℝ) * 1 by
      simp only [ρ, ← Int.self_sub_floor]; push_cast; ring]
    exact (c k).periodic.int_mul _ _
  let A := curveMap a haq
  let z : puncturedAt q := A 0
  have hAw : A (ρ - 1) = w := Subtype.ext <| by
    show a (ρ - 1) = (w : M)
    rw [hw]
    simpa using hper 0
  let α : Path w z := arc A (ρ - 1) 0 hAw rfl
  have hα : ∀ t : I, (α t : M) = a ((ρ - 1) * (1 - t)) := fun t => by
    simp [α, A, curveMap, arc_apply, AffineMap.lineMap_apply_module]
    ring_nf
  refine ⟨⟨z, τ.trans α, t₀⟩, ⟨?_, ?_, fun δ hδ => ?_⟩, α,
    fun t => hra ▸ (hα t).symm ▸ mem_range_self _, Quotient.mk_trans _ _⟩
  · show a 0 = c (k + 1) t₀
    rw [ha, zero_add, ht₀]
  · intro t j hj hjn
    dsimp only
    rw [Path.trans_apply]
    split_ifs
    · exact hτ _ j (by omega) hjn
    · rw [hα]
      exact fun h => Set.disjoint_left.1 (hc.disjoint k j hk (by omega) hjn)
        (hra ▸ mem_range_self _) h
  · dsimp only at hδ ⊢
    rw [Quotient.mk_trans]
    let ℓ : Path w w := arc A (ρ - 1) ρ hAw (Subtype.ext (by
      show a ρ = (w : M)
      rw [← congrArg Subtype.val hAw]
      show a ρ = a (ρ - 1)
      rw [← a.periodic (ρ - 1), sub_add_cancel]))
    have hℓ : ∀ t : I, (ℓ t : M) = a (ρ - 1 + t) := fun t => by
      simp [ℓ, A, curveMap, arc_apply, AffineMap.lineMap_apply_module]
      ring_nf
    refine next_mem_pushes o hU hqU (hrb ▸ hcU (k + 1) (by omega) hkn) haq h0
      ((hc.isTransverse k hk hkn).of_range_eq hra hrb) (fun s t hst => ?_)
      (fun f hf _ hfU hfr => hΓ (k + 1) (by omega) hkn f hf hfU (hfr.trans hrb))
      hρ τ (fun t => hrb ▸ hτ t (k + 1) le_rfl hkn) rfl ℓ hℓ α hα δ
      (fun t => by rw [hδ, hb, add_comm t₀]) (hloop ℓ fun t => by rw [hℓ, hper])
    obtain ⟨m, hm⟩ := hs₀u (s + s₀) ⟨t + t₀, by rw [← hb, ← hst, ha]⟩
    exact ⟨m, by linarith⟩

variable {S : ClosedOrientedManifold 2} [ConnectedSpace S.carrier]

/-- **All loops are pushes.** On a surface of genus `g` let a band through `p = e (0, 0)` off `q`
have a chain of `2 g` curves whose first is the parallel at height one, and let a path in the
plane from `(0, 0)` to that height be carried by the band off the other curves. If the group holds
the twists along the two parallels and those along the bands about the curves in `{p, q}ᶜ`, the
loops at `p` off `q` are all pushes. -/
theorem pushes_punctureGroup_eq_top {g : ℕ} {c : ℕ → SimpleClosedCurve (𝓡 2) S.carrier}
    (hc : IsTransverseChain c (2 * g)) (hg : 1 ≤ g) (hS : homTwoCard S.carrier = 2 ^ (2 * g))
    {p q : S.carrier} (hq : q ∉ chainSupport c (2 * g)) (hp : p ∉ chainSupport c (2 * g))
    {e : ℝ × ℝ → S.carrier} (he : IsAnnularBand (𝓡 2) e) (hep : e (0, 0) = p)
    (heq : q ∉ range e) (hc₁ : (range fun t : ℝ => e (t, 1)) = (c 1).range)
    {r : ℝ} (v : Path ((0 : ℝ), (0 : ℝ)) (r, 1))
    (hv : ∀ t, ∀ j, 2 ≤ j → j ≤ 2 * g → e (v t) ∉ (c j).range)
    {Γ : Subgroup (S.carrier ≃ₜ S.carrier)}
    (h₁ : Band.twistHomeomorph (isAnnularBand_parallel he 1) 1 ∈ Γ)
    (h₂ : Band.twistHomeomorph (isAnnularBand_parallel he (-1)) 1 ∈ Γ)
    (hΓ : ∀ i, 1 ≤ i → i ≤ 2 * g → ∀ (b : ℝ × ℝ → S.carrier) (hb : IsAnnularBand (𝓡 2) b),
      range b ⊆ {p, q}ᶜ → (range fun u : ℝ => b (u, 0)) = (c i).range →
        Band.twistHomeomorph hb 1 ∈ Γ)
    {y : puncturedAt q} (hy : (y : S.carrier) = p) : pushes (punctureGroup q Γ) y = ⊤ := by
  classical
  set c' := update c 1 (he.parallel 1) with hc'def
  have hc'1 : c' 1 = he.parallel 1 := update_self _ _ _
  have hr : ∀ i, (c' i).range = (c i).range := fun i => by
    rcases eq_or_ne i 1 with rfl | hi
    · rw [hc'1]
      exact hc₁
    · simp only [c', update_of_ne hi]
  have hc' : IsTransverseChain c' (2 * g) :=
    ⟨fun i h1 h2 => (hc.isTransverse i h1 h2).of_range_eq (hr i) (hr (i + 1)),
      fun i h1 h2 => by rw [hr, hr]; exact hc.ncard_inter i h1 h2,
      fun i j h1 h2 h3 => by rw [hr, hr]; exact hc.disjoint i j h1 h2 h3⟩
  have hsupp : chainSupport c' (2 * g) = chainSupport c (2 * g) := by simp only [chainSupport, hr]
  -- the band as a map to the surface without `q`
  let E : C(ℝ × ℝ, puncturedAt q) :=
    ⟨fun u => ⟨e u, fun hu => heq (hu ▸ mem_range_self u)⟩, he.contMDiff.continuous.subtype_mk _⟩
  have hEy : E (0, 0) = y := Subtype.ext (hep.trans hy.symm)
  have hEper : ∀ x s, E (x + 1, s) = E (x, s) := fun x s => Subtype.ext (he.periodic x s)
  let τ₀ : Path y (E (r, 1)) := (v.map E.continuous).cast hEy.symm rfl
  let d₀ : Σ w : puncturedAt q, Path y w × ℝ := ⟨E (r, 1), τ₀, r⟩
  have hd₀ : ChainState c' (2 * g) Γ 1 d₀ := by
    refine ⟨by rw [hc'1]; rfl, fun t j hj hjn => ?_, fun ℓ hℓ => ?_⟩
    · rw [hr]
      exact hv t j hj hjn
    · let core : Path y y := arc E (0, 0) (1, 0) hEy
        ((by simpa using hEper 0 0 : E (1, 0) = E (0, 0)).trans hEy)
      have hcore := core_mem_pushes_puncture he heq h₁ h₂ (y := y) (q := core)
        (hy.trans hep.symm) fun t => by
          simp [core, E, arc_apply, AffineMap.lineMap_apply_module]
      convert hcore using 1
      rw [tied, ← Quotient.mk_symm, ← Quotient.mk_trans, ← Quotient.mk_trans]
      refine congrArg fromPath (mk_eq_of_lift E
        ((v.trans (Path.segment ((r : ℝ), (1 : ℝ)) (r + 1, 1))).trans
          (((v.map (f := fun u : ℝ × ℝ => (u.1 + 1, u.2)) (by fun_prop)).symm).cast rfl
            (by simp)))
        (Path.segment ((0 : ℝ), (0 : ℝ)) (1, 0))
        (trans_apply_of_lift E (trans_apply_of_lift E (fun t => rfl) fun t => ?_) fun t => ?_)
        fun t => rfl)
      · refine Subtype.ext ((hℓ t).trans ?_)
        rw [hc'1]
        show e (r + t, 1) = e (Path.segment ((r : ℝ), (1 : ℝ)) (r + 1, 1) t)
        congr 1
        ext <;> simp [AffineMap.lineMap_apply_module]; ring
      · exact (hEper _ _).symm
  -- follow the chain
  have hU : IsOpen ({p, q}ᶜ : Set S.carrier) := (toFinite _).isClosed.isOpen_compl
  have hcU : ∀ i, 1 ≤ i → i ≤ 2 * g → (c' i).range ⊆ ({p, q}ᶜ : Set S.carrier) := by
    rintro i h1 h2 x hx (rfl | rfl)
    · exact hp (mem_chainSupport.2 ⟨i, h1, h2, hr i ▸ hx⟩)
    · exact hq (mem_chainSupport.2 ⟨i, h1, h2, hr i ▸ hx⟩)
  have step : ∀ k (d : Σ w : puncturedAt q, Path y w × ℝ), ∃ d' : Σ w : puncturedAt q, Path y w × ℝ,
      1 ≤ k → k + 1 ≤ 2 * g → ChainState c' (2 * g) Γ k d →
        ChainState c' (2 * g) Γ (k + 1) d' ∧ ∃ α : Path d.1 d'.1,
          (∀ t, (α t : S.carrier) ∈ (c' k).range) ∧ mk d'.2.1 = (mk d.2.1).trans (mk α) := by
    intro k d
    by_cases hcon : 1 ≤ k ∧ k + 1 ≤ 2 * g ∧ ChainState c' (2 * g) Γ k d
    · obtain ⟨d', hd'⟩ := exists_chainState_succ S.orientation hc' hU (fun h => h (Or.inr rfl)) hcU
        (fun i h1 h2 b hb hbU hbr => hΓ i h1 h2 b hb hbU (hbr.trans (hr i))) hcon.1 hcon.2.1 d
        hcon.2.2
      exact ⟨d', fun _ _ _ => hd'⟩
    · exact ⟨d, fun a b c => (hcon ⟨a, b, c⟩).elim⟩
  choose f hf using step
  let D : ℕ → Σ w : puncturedAt q, Path y w × ℝ := fun n =>
    Nat.rec (motive := fun _ => Σ w : puncturedAt q, Path y w × ℝ) d₀
      (fun m d => if m = 0 then d₀ else f m d) n
  have hD1 : D 1 = d₀ := rfl
  have hD : ∀ m, 1 ≤ m → D (m + 1) = f m (D m) := fun m hm =>
    if_neg (Nat.one_le_iff_ne_zero.1 hm)
  have hall : ∀ k, 1 ≤ k → k ≤ 2 * g → ChainState c' (2 * g) Γ k (D k) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact fun _ => hD1 ▸ hd₀
    | succ m hm ih =>
      intro hle
      rw [hD m hm]
      exact (hf m _ hm hle (ih (by omega))).1
  refine IsTransverseChain.eq_top_of_ties hc' hg hS (by rwa [hsupp]) (x := y)
    (pushes (punctureGroup q Γ) y) (fun i => (D i).1) (fun i => (D i).2.1) (fun i => (D i).2.2)
    (fun i h1 h2 => (hall i h1 h2).1) (fun i h1 h2 ℓ hℓ => (hall i h1 h2).2.2 ℓ hℓ) ?_
  intro i h1 h2
  have key := (hf i _ h1 h2 (hall i h1 (by omega))).2
  rw [← hD i h1] at key
  obtain ⟨α, hα, hαe⟩ := key
  refine ⟨(D (i + 1)).1, α, Path.refl _, hα, fun t => ?_, ?_⟩
  · change ((D (i + 1)).1 : S.carrier) ∈ _
    exact ⟨(D (i + 1)).2.2, ((hall (i + 1) (by omega) h2).1).symm⟩
  · have e : fromPath ((((mk (D i).2.1).trans (mk α)).trans (mk (Path.refl _)).symm).trans
        (mk (D (i + 1)).2.1).symm) = 1 := by
      rw [← hαe, ← Quotient.mk_symm, Path.refl_symm, Quotient.mk_refl, Quotient.trans_refl,
        Quotient.trans_symm]
      rfl
    exact (congrArg (· ∈ pushes (punctureGroup q Γ) y) e).mpr (one_mem _)

end Surface.DehnLickorish
