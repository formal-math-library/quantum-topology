/-
A finite regular covering against copies of its base.
-/
import Canon.Lemmas.Bordism.OpenSurgery.PlaneSurgery
import Canon.Lemmas.Bordism.SingularBordism
import Canon.Lemmas.CassonGordon.Bordism.Sheets
import Canon.Lemmas.CassonGordon.Filling.RootFilling
import Canon.Lemmas.Manifold.FundamentalCycleSum
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Surface.TorusOrientation

/-!
# The transfer of a finite regular covering

Let `p : E → N` be a quotient covering of closed oriented 3-manifolds for a finite commutative
group `G`, with disjoint circle tubes in `N`.  In the bordism group of `N` the class
`|G| • [id] - [p]` is that of a map which misses the cores of the tubes.

## Main results

* `Knot.CassonGordon.exists_copies`: the disjoint union of copies of a manifold.
* `Knot.CassonGordon.exists_transfer_avoiding`: the map.
-/

open scoped Manifold ContDiff Topology
open Set Function Module BordismB AlgebraicTopology CategoryTheory Simplicial

noncomputable section

attribute [local instance] finrank_real_complex_fact'

namespace Knot.CassonGordon

/-- The disjoint union of copies of a manifold, and its fundamental cycles. -/
theorem exists_copies {k : ℕ} (N : ClosedOrientedManifold k) : ∀ r : ℕ,
    ∃ (P : ClosedOrientedManifold k) (ι : Fin r → C(N.carrier, P.carrier))
      (h : C(P.carrier, N.carrier)),
      (∀ z, Manifold.IsFundamentalCycle P.orientation z → ∃ zs : Fin r → singularChain N.carrier k,
        (∀ i, Manifold.IsFundamentalCycle N.orientation (zs i)) ∧
          z = ∑ i, singularChainPush k (ι i) (zs i)) ∧
      (∀ i i' x x', ι i x = ι i' x' → i = i' ∧ x = x') ∧ (∀ y, ∃ i x, ι i x = y) ∧
      (∀ i x, IsLocalDiffeomorphAt (𝓡 k) (𝓡 k) ∞ (ι i) x) ∧
      (∀ i, N.orientation.Preserves P.orientation (ι i)) ∧ (∀ i x, h (ι i x) = x) ∧
      SingularBordismGroup.mk h = r • SingularBordismGroup.mk (ContinuousMap.id N.carrier) := by
  intro r
  induction r with
  | zero =>
    refine ⟨ClosedOrientedManifold.empty k, fun i => i.elim0, emptyMap N.carrier k,
      fun z _ => ⟨fun i => i.elim0, fun i => i.elim0, ?_⟩,
      fun i => i.elim0, fun y => isEmptyElim y, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, by rw [zero_smul, SingularBordismGroup.mk_emptyMap]⟩
    ext σ
    exact isEmptyElim (SingularSimplex.toMap σ (stdSimplex.vertex 0))
  | succ r ih =>
    obtain ⟨P, ι, h, hz, hi, hs, hd, ho, hh, hmk⟩ := ih
    refine ⟨N.sum P, Fin.cases ⟨Sum.inl, continuous_inl⟩ fun i =>
        (⟨Sum.inr, continuous_inr⟩ : C(P.carrier, (N.sum P).carrier)).comp (ι i),
      sumMap (ContinuousMap.id N.carrier) h, fun z hfz => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨z₁, z₂, hz₁, hz₂, rfl⟩ := Manifold.IsFundamentalCycle.exists_sum hfz
      obtain ⟨zs, hzs, rfl⟩ := hz z₂ hz₂
      refine ⟨Fin.cases z₁ zs, fun i => by induction i using Fin.cases <;> simp [hz₁, hzs], ?_⟩
      rw [Fin.sum_univ_succ, map_sum]
      exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ =>
        (singularChainPush_comp k _ _ (zs i)).symm)
    · intro i i' x x' he
      induction i using Fin.cases <;> induction i' using Fin.cases
      · exact ⟨rfl, Sum.inl_injective he⟩
      · exact absurd he Sum.inl_ne_inr
      · exact absurd he Sum.inr_ne_inl
      · obtain ⟨h1, rfl⟩ := hi _ _ _ _ (Sum.inr_injective he)
        exact ⟨congrArg Fin.succ h1, rfl⟩
    · rintro (x | y)
      · exact ⟨0, x, rfl⟩
      · obtain ⟨i, x, rfl⟩ := hs y
        exact ⟨i.succ, x, rfl⟩
    · intro i x
      induction i using Fin.cases with
      | zero =>
      exact isLocalDiffeomorphAt_inl x
      | succ i => exact isLocalDiffeomorphAt_inr_comp_iff.2 (hd i x)
    · intro i
      induction i using Fin.cases with
      | zero => exact Manifold.Orientation.preserves_inl N.orientation P.orientation
      | succ i =>
        exact (Manifold.Orientation.preserves_inr_comp_iff N.orientation P.orientation
          N.orientation (ι i)).2 (ho i)
    · intro i x
      induction i using Fin.cases with
      | zero => rfl
      | succ i => exact hh i x
    · rw [SingularBordismGroup.mk_sumMap, hmk, succ_nsmul']

/-- The powers of the circle are local diffeomorphisms. -/
theorem isLocalDiffeomorphAt_pow {d : ℕ} (hd : 0 < d) (z : Circle) :
    IsLocalDiffeomorphAt (𝓡 1) (𝓡 1) ∞ (fun z : Circle => z ^ d) z := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  refine Manifold.isLocalDiffeomorphAt_of_comp_right
    (Manifold.isLocalDiffeomorph_circleExp (n := ∞) t) ?_
  have he : ((fun z : Circle => z ^ d) ∘ Circle.exp) = fun s : ℝ => Circle.exp ((d : ℝ) * s) :=
    funext fun s => (Circle.exp_natCast_mul s d).symm
  rw [he]
  exact Manifold.isLocalDiffeomorph_circleExp_mul (Nat.cast_ne_zero.2 hd.ne') t

/-- The power of the angle of a tube is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_prod_pow {d : ℕ} (hd : 0 < d)
    (q : EuclideanSpace ℝ (Fin 2) × Circle) :
    IsLocalDiffeomorphAt ((𝓡 2).prod (𝓡 1)) ((𝓡 2).prod (𝓡 1)) ∞
      (Prod.map id fun z : Circle => z ^ d) q :=
  ((Diffeomorph.refl (𝓡 2) _ ∞).isLocalDiffeomorph q.1).prodMap (isLocalDiffeomorphAt_pow hd q.2)

/-- **The transfer.** -/
theorem exists_transfer_avoiding (N E : ClosedOrientedManifold 3) {G : Type} [CommGroup G]
    [Finite G] [MulAction G E.carrier] (p : C(E.carrier, N.carrier))
    (hp : IsQuotientCoveringMap p G) (hpd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ p)
    (hpo : E.orientation.Preserves N.orientation p) {nc : ℕ}
    (oV : Manifold.Orientation (𝓡 2) (EuclideanSpace ℝ (Fin 2)))
    (τ : Fin nc → EuclideanSpace ℝ (Fin 2) × Circle → N.carrier)
    (hτi : ∀ k k' q q', τ k q = τ k' q' → k = k' ∧ q = q')
    (hτd : ∀ k q, IsLocalDiffeomorphAt ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ (τ k) q)
    (hτo : ∀ k q, (oV.prod Surface.circleOrientation).PreservesAt N.orientation (τ k) q) :
    ∃ (L : ClosedOrientedManifold 3) (f₁ : C(L.carrier, N.carrier)),
      SingularBordismGroup.mk f₁ = Nat.card G •
        SingularBordismGroup.mk (ContinuousMap.id N.carrier) - SingularBordismGroup.mk p ∧
      ∀ l k θ, f₁ l ≠ τ k (0, θ) := by
  have : IsManifold (𝓡 3) 1 N.carrier := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold (𝓡 3) 1 E.carrier := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold (𝓡 1) 1 Circle := IsManifold.of_le (n := ∞) (by simp)
  let τc : Fin nc → C(EuclideanSpace ℝ (Fin 2) × Circle, N.carrier) := fun k =>
    ⟨τ k, continuous_iff_continuousAt.2 fun q => (hτd k q).contMDiffAt.continuousAt⟩
  choose d ι hι ρ e hd hρp hρi hρs using fun k =>
    exists_sheets hp (τc k) fun q q' h => (hτi k k q q' h).2
  obtain ⟨r, ⟨eG⟩⟩ := Finite.exists_equiv_fin G
  obtain ⟨P, cp, h, -, hcpi, hcps, hcpd, hcpo, hh, hhmk⟩ := exists_copies N r
  obtain ⟨n, ⟨eI⟩⟩ := Finite.exists_equiv_fin (Σ k, ι k)
  let c : Fin n → Σ k, ι k := eI.symm
  let N' : ClosedOrientedManifold 3 := P.sum E.reverse
  let f : C(N'.carrier, N.carrier) := sumMap (N := E.reverse) h p
  let τ' : (Σ i : Fin n, Fin (d (c i).1 + 1)) →
      EuclideanSpace ℝ (Fin 2) × Circle → N'.carrier := fun x =>
    Fin.cases (motive := fun _ => EuclideanSpace ℝ (Fin 2) × Circle → N'.carrier)
      (fun q => Sum.inr (ρ (c x.1).1 (c x.1).2 (q.1, q.2⁻¹)))
      (fun j q => Sum.inl (cp (eG (e (c x.1).1 ((c x.1).2, j))) (τ (c x.1).1 q))) x.2
  have hρd : ∀ k a q, IsLocalDiffeomorphAt ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ (ρ k a) q := fun k a q => by
    refine isLocalDiffeomorphAt_of_continuousAt_comp_left (ρ k a).continuous.continuousAt
      (hpd _) ?_
    rw [show p ∘ ρ k a = τ k ∘ Prod.map id (fun z : Circle => z ^ d k) from
      funext fun q => hρp k a q]
    exact IsLocalDiffeomorphAt.comp (𝓡 3) N.carrier (isLocalDiffeomorphAt_prod_pow (hd k) q)
      (hτd k _)
  have hρo : ∀ k a q, (oV.prod Surface.circleOrientation).PreservesAt E.orientation (ρ k a) q :=
    fun k a q => by
      refine Manifold.Orientation.PreservesAt.of_comp_left (g := p) (hpo _) ?_
        ((hpd _).mdifferentiableAt (by simp)) ((hρd k a q).mdifferentiableAt (by simp))
      rw [show p ∘ ρ k a = τ k ∘ Prod.map id (fun z : Circle => z ^ d k) from
        funext fun q => hρp k a q]
      refine Manifold.Orientation.PreservesAt.comp (g := τ k)
        (f := Prod.map id fun z : Circle => z ^ d k) (hτo k _) ?_
        ((hτd k _).mdifferentiableAt (by simp))
        ((isLocalDiffeomorphAt_prod_pow (hd k) q).mdifferentiableAt (by simp))
      have hz := Surface.preserves_circleOrientation_zpow
        (n := (d k : ℤ)) (Int.natCast_pos.2 (hd k)) q.2
      simp only [zpow_natCast] at hz
      exact (Manifold.Orientation.preservesAt_id oV q.1).prodMap hz mdifferentiableAt_id
        ((isLocalDiffeomorphAt_pow (hd k) q.2).mdifferentiableAt (by simp))
  let inv : Circle → Circle := fun z => z⁻¹
  have hinv : ∀ z, IsLocalDiffeomorphAt (𝓡 1) (𝓡 1) ∞ inv z :=
    (Diffeomorph.mk (Equiv.inv Circle) (contMDiff_inv (𝓡 1) ∞) (contMDiff_inv (𝓡 1) ∞) :
      Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle).isLocalDiffeomorph
  have hflip : ∀ q : EuclideanSpace ℝ (Fin 2) × Circle,
      IsLocalDiffeomorphAt ((𝓡 2).prod (𝓡 1)) ((𝓡 2).prod (𝓡 1)) ∞ (Prod.map id inv) q :=
    fun q => ((Diffeomorph.refl (𝓡 2) _ ∞).isLocalDiffeomorph q.1).prodMap (hinv q.2)
  have hsame : ∀ k k' a a' q q', ρ k a q = ρ k' a' q' →
      (⟨k, a⟩ : Σ k, ι k) = ⟨k', a'⟩ ∧ q = q' := fun k k' a a' q q' he => by
    have h1 := congrArg p he
    rw [hρp, hρp] at h1
    obtain rfl := (hτi _ _ _ _ h1).1
    obtain ⟨rfl, rfl⟩ := hρi k a a' q q' he
    exact ⟨rfl, rfl⟩
  -- the surgery
  have hτ'i : ∀ x x' q q', τ' x q = τ' x' q' → x = x' ∧ q = q' := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ q q' he
    induction j using Fin.cases with
    | zero =>
      induction j' using Fin.cases with
      | zero =>
        obtain ⟨h1, h2⟩ := hsame _ _ _ _ _ _ (Sum.inr_injective he)
        obtain rfl := eI.symm.injective h1
        exact ⟨rfl, Prod.ext (Prod.mk.inj h2).1 (inv_injective (Prod.mk.inj h2).2)⟩
      | succ j' => exact absurd he Sum.inr_ne_inl
    | succ j =>
      induction j' using Fin.cases with
      | zero => exact absurd he Sum.inl_ne_inr
      | succ j' =>
        obtain ⟨h1, h2⟩ := hcpi _ _ _ _ (Sum.inl_injective he)
        obtain ⟨h3, rfl⟩ := hτi _ _ _ _ h2
        have key : ∀ (x x' : Σ k, ι k) (j : Fin (d x.1)) (j' : Fin (d x'.1)), x.1 = x'.1 →
            e x.1 (x.2, j) = e x'.1 (x'.2, j') → x = x' ∧ (j : ℕ) = j' := by
          rintro ⟨k, a⟩ ⟨k', a'⟩ j j' hk he
          obtain rfl : k = k' := hk
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((e k).injective he)
          exact ⟨rfl, rfl⟩
        obtain ⟨h4, h5⟩ := key (c i) (c i') j j' h3 (eG.injective h1)
        obtain rfl := eI.symm.injective h4
        exact ⟨by rw [Fin.ext h5], rfl⟩
  have hτ'd : ∀ x q, IsLocalDiffeomorphAt ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ (τ' x) q := by
    rintro ⟨i, j⟩ q
    induction j using Fin.cases with
    | zero =>
      exact isLocalDiffeomorphAt_inr_comp_iff.2
        (IsLocalDiffeomorphAt.comp (𝓡 3) E.carrier (hflip q) (hρd _ _ _))
    | succ j =>
      exact isLocalDiffeomorphAt_inl_comp_iff.2
        (IsLocalDiffeomorphAt.comp (𝓡 3) P.carrier (hτd _ q) (hcpd _ _))
  have hτ'o : ∀ x q, (oV.prod Surface.circleOrientation).PreservesAt N'.orientation (τ' x) q := by
    rintro ⟨i, j⟩ q
    induction j using Fin.cases with
    | zero =>
      refine (Manifold.Orientation.preservesAt_inr_comp_iff P.orientation (-E.orientation) _ _ _).2 ?_
      have h1 : (oV.prod (-Surface.circleOrientation)).PreservesAt (-E.orientation)
          (ρ (c i).1 (c i).2) (q.1, inv q.2) := by
        rw [Manifold.Orientation.prod_neg, Manifold.Orientation.preservesAt_neg_neg_iff]
        exact hρo _ _ _
      exact Manifold.Orientation.PreservesAt.comp (g := ρ (c i).1 (c i).2)
        (f := Prod.map id inv) h1
        ((Manifold.Orientation.preservesAt_id oV q.1).prodMap
          (Surface.reverses_circleOrientation_inv q.2) mdifferentiableAt_id
          ((hinv q.2).mdifferentiableAt (by simp)))
        ((hρd _ _ _).mdifferentiableAt (by simp)) ((hflip q).mdifferentiableAt (by simp))
    | succ j =>
      refine (Manifold.Orientation.preservesAt_inl_comp_iff P.orientation (-E.orientation) _ _ _).2 ?_
      exact Manifold.Orientation.PreservesAt.comp (g := cp _) (hcpo _ _) (hτo _ q)
        ((hcpd _ _).mdifferentiableAt (by simp)) ((hτd _ q).mdifferentiableAt (by simp))
  let o : _root_.Orientation ℝ ℂ (Fin (finrank ℝ ℂ)) := (finBasis ℝ ℂ).orientation
  obtain ⟨o', ho'⟩ : ∃ o' : _root_.Orientation ℝ ℂ (Fin (finrank ℝ ℂ)), ∀ q,
      (Manifold.lineOrientation.prod Surface.circleOrientation).PreservesAt
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) o') polarMap q := by
    rcases Manifold.Orientation.forall_preservesAt_or_forall_neg
      (Manifold.lineOrientation.prod Surface.circleOrientation)
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) o) (n := ∞) (by simp) isPreconnected_univ
      (fun q _ => isLocalDiffeomorph_polarMap q) with h | h
    · exact ⟨o, fun q => h q (mem_univ _)⟩
    · exact ⟨-o, fun q => by
        rw [← Manifold.Orientation.neg_ofModel]
        exact h q (mem_univ _)⟩
  have hf : ∀ i j q, f (τ' ⟨i, j⟩ q) =
      τc (c i).1 (q.1, q.2 ^ punctureExponent (d (c i).1) j) := fun i j q => by
    induction j using Fin.cases with
    | zero =>
      refine (hρp _ _ _).trans (congrArg (τ (c i).1) (Prod.ext rfl ?_))
      show q.2⁻¹ ^ d (c i).1 = q.2 ^ punctureExponent (d (c i).1) 0
      rw [punctureExponent, Fin.cases_zero, zpow_neg, zpow_natCast, inv_pow]
    | succ j =>
      refine (hh _ _).trans (congrArg (τ (c i).1) (Prod.ext rfl ?_))
      rw [punctureExponent, Fin.cases_succ, zpow_one]
  obtain ⟨L, f₁, hf₁, hr⟩ := exists_isBordantMap_planeSurgery (fun i => d (c i).1) N'
    (fun i => hd _) oV o' Surface.circleOrientation ho' τ' hτ'i hτ'd hτ'o f
    (fun i => τc (c i).1) hf
  refine ⟨L, f₁, ?_, fun l k θ hl => ?_⟩
  · have h1 : SingularBordismGroup.mk f =
        SingularBordismGroup.mk h + SingularBordismGroup.mk (M := E.reverse) p :=
      SingularBordismGroup.mk_sumMap (N := E.reverse) h p
    rw [← SingularBordismGroup.mk_eq_mk hf₁, h1, hhmk,
      SingularBordismGroup.mk_reverse, ← sub_eq_add_neg, Nat.card_congr eG, Nat.card_fin]
  rcases hr ⟨l, rfl⟩ with ⟨x, hx, hxl⟩ | hl'
  · refine hx (mem_iUnion.2 ?_)
    rw [← hxl] at hl
    rcases x with x | y
    · obtain ⟨g, y, rfl⟩ := hcps x
      obtain rfl : y = τ k (0, θ) := (hh g y).symm.trans hl
      obtain ⟨i, hi⟩ : ∃ i, c i = ⟨k, ((e k).symm (eG.symm g)).1⟩ :=
        ⟨eI _, eI.symm_apply_apply _⟩
      have key : ∀ (z : Σ k, ι k), z = ⟨k, ((e k).symm (eG.symm g)).1⟩ →
          ∃ j, Sum.inl (cp g (τ k (0, θ))) = (Sum.inl (cp (eG (e z.1 (z.2, j))) (τ z.1 (0, θ))) :
            N'.carrier) := by
        rintro _ rfl
        exact ⟨((e k).symm (eG.symm g)).2, by simp⟩
      obtain ⟨j, hj⟩ := key (c i) hi
      exact ⟨⟨i, j.succ⟩, (0, θ), by simp, hj.symm⟩
    · obtain ⟨a, q, rfl⟩ := hρs k y (0, θ) hl
      have h1 : q.1 = 0 := (Prod.mk.inj (hτi k k _ _ ((hρp k a q).symm.trans hl)).2).1
      obtain ⟨i, hi⟩ : ∃ i, c i = ⟨k, a⟩ := ⟨eI _, eI.symm_apply_apply _⟩
      have key : ∀ (z : Σ k, ι k), z = ⟨k, a⟩ →
          (Sum.inr (ρ k a q) : N'.carrier) = Sum.inr (ρ z.1 z.2 (q.1, q.2⁻¹⁻¹)) := by
        rintro _ rfl
        simp
      exact ⟨⟨i, 0⟩, (q.1, q.2⁻¹), by simp [h1], (key (c i) hi).symm⟩
  · obtain ⟨i, q, hq, hq'⟩ := mem_iUnion.1 hl'
    have h1 : q = (0, θ) := (hτi _ _ _ _ (hq'.trans hl)).2
    rw [h1] at hq
    norm_num at hq

end Knot.CassonGordon
