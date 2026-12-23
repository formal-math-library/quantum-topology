/-
Lemmas only: the value of a curve with boundary on a threefold at an elliptic node.
-/
import Canon.Lemmas.BareCurves.HoleHits
import Canon.Lemmas.BareCurves.HoleLink
import Canon.Lemmas.BareCurves.Node.Change
import Canon.Lemmas.BareCurves.Node.Euler
import Canon.Lemmas.BareCurves.NodeValue
import Canon.Lemmas.BareCurves.ValueField

/-!
# The value at an elliptic node

While an interior point of a curve passes the threefold, the number of hits with the chain jumps by
two.  The curves with a hole have a small circle more in their boundary, whose value in the skein is
the change.

## Main results

* `BareCurves.ChainSystem.exists_isSkew_hole`: directions in general position at the node.
* `BareCurves.ChainSystem.exists_value_hole`: the change of the value.
-/

open AlgebraicTopology Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The vectors of a frame are linearly independent. -/
theorem HasFrameSign.linearIndependent {M : Type} [TopologicalSpace M] [ChartedSpace R3 M]
    [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {m : M} {x y z : R3} {c : ℤˣ}
    (h : HasFrameSign o m x y z c) : LinearIndependent ℝ ![x, y, z] := by
  obtain ⟨b, -, hb⟩ := h
  have h1 := (Module.Basis.is_basis_iff_det b).2
    (isUnit_iff_ne_zero.2 (right_ne_zero_of_mul hb.ne'))
  exact (linearIndependent_equiv (finCongr finrank_euclideanSpace_fin)).1 h1.1

variable {ι : Type} [Fintype ι]

/-- A product of powers, one of which changes. -/
private theorem prod_zpow_eq {R : Type*} [CommRing R] (a : ι → Rˣ) {n n' : ι → ℤ} {j : ι} {d : ℤ}
    (hj : n' j = n j + d) (hk : ∀ k, k ≠ j → n' k = n k) :
    ∏ k, a k ^ n' k = (∏ k, a k ^ n k) * a j ^ d := by
  classical
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase _ (fun k => a k ^ n k) (Finset.mem_univ j), hj, zpow_add,
    mul_right_comm]
  exact congrArg (_ * · * _) (Finset.prod_congr rfl fun k hk' => by
    rw [hk k (Finset.ne_of_mem_erase hk')])

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {F : Set ℂ} {part : R3 → ι} {J : ℝ → EndoField E X} {i : thickening F → X}
  (hi : Manifold.IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i) (C : ChainSystem part J i) {t₀ : ℝ}
  {u : BareMap (range i)} {w : ℝ → u.carrier → X} {c : ℤˣ}

namespace ChainSystem

include hi

omit [Fintype ι] in
/-- The numbers of hits of parts of a curve add up. -/
theorem hits_union {t : ℝ} {v : BareMap (range i)} (hv : IsClean E v)
    (hv' : IsEdgeHolomorphic (J t) v.toFun) {η : R3} (hη : η ∈ ball 0 1) (h : C.IsSkew (t, η) v)
    (k : ι) {K K' : Set v.carrier} (hK : IsClopen K) (hK' : IsClopen K') (hd : Disjoint K K') :
    C.hits k (t, η) v (K ∪ K') = C.hits k (t, η) v K + C.hits k (t, η) v K' :=
  C.hits_eq hη (hK.union hK').isOpen ((C.hasHits hi hv' hv hη h k hK).add hd
    (C.hasHits hi hv' hv hη h k hK'))

variable [IsManifold 𝓘(ℝ, E) ∞ X]

omit [Fintype ι] in
/-- Some direction is in general position at an elliptic node. -/
theorem exists_isSkew_hole (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun)
    (hu' : ∀ p, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p)) (h : IsElliptic E t₀ u w)
    (hc : HasHoleSign (J t₀) i (thickeningOrientation F) t₀ u w c) (B : Hole J i t₀ u) :
    ∃ η ∈ ball (0 : R3) 1, C.IsSkew (t₀, η) u ∧ ∃ (m : thickening F) (α β : R3),
      i m = u.toFun (B.disc 0) ∧ (show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun (B.disc 0)
        (EuclideanSpace.single 1 (1 : ℝ))) = (show E from mfderiv (𝓡 3) 𝓘(ℝ, E) i m α) +
          (show E from J t₀ (i m) (mfderiv (𝓡 3) 𝓘(ℝ, E) i m β)) ∧
      LinearIndependent ℝ ![α, β, C.direction (t₀, η) m] := by
  obtain ⟨-, p', -, hp', -⟩ := h
  obtain ⟨p, hp, m, x, y, -, z, hm, hxy, -, hf⟩ := hc
  have h0 : (0 : ℂ) ∈ ball 0 B.radius := by simpa using B.radius_pos
  have h1 : B.disc 0 = p := by
    have h2 := B.path_disc 0 (by simpa using pow_pos B.radius_pos 2) 0 h0 (by simp)
    have h3 := (B.isFlatChart.mem_range_iff _ h2.1).2 fun j => by
      rw [h2.2]
      fin_cases j <;> simp
    rw [B.path_zero] at h3
    exact ((hp' _ (B.disc_mem_interior 0 h0)).1 h3).trans
      ((hp' p hp).1 (hm ▸ mem_range_self m)).symm
  subst h1
  have h2 : LinearIndependent ℝ ![x, y] := by
    have h3 : ![x, y, z] ∘ ![0, 1] = ![x, y] := funext fun j => by fin_cases j <;> rfl
    exact h3 ▸ hf.linearIndependent.comp ![0, 1] (by decide)
  obtain ⟨η, hη, hs, h3⟩ := C.exists_isSkew hi hu hu' t₀ (m := m) h2 isOpen_univ
    ⟨0, trivial, by simp⟩
  exact ⟨η, hη.2, hs, m, x, y, hm, hxy, h3⟩

variable [FiniteDimensional ℝ E] [T2Space X] {R V : Type*} [CommRing R] [AddCommGroup V]
  [Module R V] {a : ι → Rˣ} {z : Rˣ} {b : BareMap (∅ : Set X) → R} {Φ : Homfly.ClosedLink F → V}

/-- **The value at an elliptic node**: when an interior point passes the threefold with the sign
`c`, the value of the curve grows by `c` times the value of the curves with a hole. -/
theorem exists_value_hole (hpart : ∀ p ∈ Homfly.thickening F, ∀ᶠ q in 𝓝 p, part q = part p)
    (hΦ : IsSkeinValue part a (z : R) Φ) (hb : IsHomotopyInvariant b) (hw : IsEdgeMotion J t₀ u w)
    (h : IsElliptic E t₀ u w) (hc : HasHoleSign (J t₀) i (thickeningOrientation F) t₀ u w c)
    (B : Hole J i t₀ u) :
    ∃ y x, (∀ᶠ r in 𝓝[>] 0, C.value a z b Φ (B.time r, B.curve r) = x) ∧
      ∀ᶠ t in 𝓝[≠] t₀, ∀ (v : BareMap (range i)) (e : u.carrier → v.carrier),
        IsEdgeHolomorphic (J t) v.toFun → IsOrientedDiffeo e → v.toFun ∘ e = w t →
          C.value a z b Φ (t, v) = if t < t₀ then y else y + c • x := by
  obtain ⟨η, hη, hη', m, α, β, hm, hαβ, hm'⟩ := C.exists_isSkew_hole hi (hw.2.1 ▸ hw.1.comp
    (contMDiff_const.prodMk contMDiff_id)) hw.2.2.1 h hc B
  obtain ⟨x₀, y₀, hxy, hx₀, hy₀⟩ :=
    C.exists_boundaryClass_hole hi hpart hΦ B hw h hη' hm hαβ hm'
  have hits := fun k {K} => C.exists_hits_hole hi B hw h hc hη hη' hm hαβ hm' k (K := K)
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) u.carrier
  have : Finite (ConnectedComponents u.carrier) := finite_of_compact_of_discrete
  set N : Set u.carrier := B.disc '' ball 0 B.radius
  have hN : ∀ p ∈ closedPart N, p ∉ N := fun p hp hp' =>
    disjoint_left.1 (disjoint_closedPart _) hp (.inr hp')
  have h0 : B.disc 0 ∈ N := ⟨0, by simpa using B.radius_pos, rfl⟩
  have hch (r : ℝ) (hr : r ∈ Ioo 0 (B.radius ^ 2)) :
      IsChange (B.disc '' {a | ‖a‖ ^ 2 < r}) N (B.map r) := B.isChange hr
  -- the numbers of hits
  choose n hn hn' using fun k => hits k (isClopen_closedPart N).compl
  have hcl (k : ι) (c : ConnectedComponents u.carrier) :
      ∃ n, c ∈ closedComponents N → (∀ᶠ r in 𝓝[>] 0,
        C.hits k (B.time r, η) (B.curve r) (B.map r '' connectedComponent (Quotient.out c)) = n) ∧
      ∀ᶠ t in 𝓝[≠] t₀, ∀ (v : BareMap (range i)) (e : u.carrier → v.carrier),
        IsEdgeHolomorphic (J t) v.toFun → IsOrientedDiffeo e → v.toFun ∘ e = w t →
          C.hits k (t, η) v (e '' connectedComponent (Quotient.out c)) = n := by
    by_cases hc' : c ∈ closedComponents N
    · have hK := connectedComponent_subset_closedPart hc'
      obtain ⟨n, h1, h2⟩ := hits k (K := connectedComponent (Quotient.out c))
        ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
      refine ⟨n, fun _ => ⟨?_, ?_⟩⟩
      · filter_upwards [h1, Ioo_mem_nhdsGT (pow_pos B.radius_pos 2)] with r h3 hr
        rwa [sdiff_eq_left.2 (disjoint_left.2 fun p hp hp' =>
          hN p (hK hp) ((hch r hr).subset hp'))] at h3
      · filter_upwards [h2] with t h3 v e hv he hve
        exact (h3 v e hv he hve).2 fun h4 => absurd h0 (hN _ (hK h4))
    · exact ⟨0, fun h => absurd h hc'⟩
  choose n' hn'' using hcl
  let A : R := ∏ᶠ c ∈ closedComponents N, closedFactor a b u (fun k => n' k c) (Quotient.out c)
  let P : Rˣ := ∏ k, a k ^ n k
  suffices ∃ y, ∀ᶠ t in 𝓝[≠] t₀, ∀ (v : BareMap (range i)) (e : u.carrier → v.carrier),
      IsEdgeHolomorphic (J t) v.toFun → IsOrientedDiffeo e → v.toFun ∘ e = w t →
        C.value a z b Φ (t, v) = if t < t₀ then y else
          y + c • A • (z ^ (-(eulerCharacteristic u.carrier - 1)) * P) • x₀ by
    obtain ⟨y, hy⟩ := this
    refine ⟨y, A • (z ^ (-(eulerCharacteristic u.carrier - 1)) * P) • x₀, ?_, hy⟩
    have hIoo := Ioo_mem_nhdsGT (pow_pos B.radius_pos 2)
    have h1 : ∀ r ∈ Ioo 0 (B.radius ^ 2), ∀ p ∈ closedPart N, p ∉ B.disc '' {a | ‖a‖ ^ 2 ≤ r} :=
      fun r hr p hp hp' => hN p hp (image_mono (fun a ha => mem_ball_zero_iff.2
        (lt_of_pow_lt_pow_left₀ 2 B.radius_pos.le (lt_of_le_of_lt ha hr.2))) hp')
    filter_upwards [C.eventually_valueAt_eq (a := a) (z := z) (Φ := Φ) hb
      (τ := fun r => (B.time r, η)) (v := B.curve) (φ := B.map) (N := N) (f := B.path)
      (by
        filter_upwards [hIoo] with r hr using ⟨hch r hr,
          (B.contMDiffOn_map r hr).mono fun p hp hp' => hN p hp ((hch r hr).subset hp'),
          fun p hp => ⟨B.preservesAt_map r hr p (h1 r hr p hp),
            B.curve_map r hr p fun hp' => hN p hp ((hch r hr).subset hp')⟩⟩)
      (fun x hx => B.contMDiffAt_path x fun h => hN x hx (h ▸ h0)) B.path_zero
      (by filter_upwards [hIoo] with r hr using B.eulerCharacteristic_curve hr)
      (fun k => by filter_upwards [hn k, hIoo] with r h1 hr using (hch r hr).openPart_eq ▸ h1)
      (fun k c hc => (hn'' k c hc).1) (hx₀.mono fun r h => h.2), hx₀, hIoo] with r h1 h2 hr
    rw [C.value_eq_valueAt hi hpart hΦ (B.isClean r hr) (B.isEdgeHolomorphic r hr) hη h2.1, h1]
  have h1 : ∀ᶠ t in 𝓝[≠] t₀, ∀ k, ∀ c ∈ closedComponents N, ∀ (v : BareMap (range i))
      (e : u.carrier → v.carrier), IsEdgeHolomorphic (J t) v.toFun → IsOrientedDiffeo e →
        v.toFun ∘ e = w t →
          C.hits k (t, η) v (e '' connectedComponent (Quotient.out c)) = n' k c :=
    eventually_all.2 fun k => eventually_all.2 fun c => eventually_all.2 fun hc' =>
      (hn'' k c hc').2
  let g : Rˣ := a (part m)
  let d : ℤˣ := closedSign (B.disc 0) * c
  have hd : ((g ^ (d : ℤ) : Rˣ) : R) =
      (g ^ (-(d : ℤ)) : Rˣ) + ((d : ℤ) : R) * (g - (g⁻¹ : Rˣ)) := by
    rcases Int.units_eq_one_or d with h | h <;> simp [h]
  -- the number of hits of a part that contains the point
  have hpow {K : Set u.carrier} (hK : B.disc 0 ∈ K) {n : ι → ℤ} {t : ℝ} {v : BareMap (range i)}
      {e : u.carrier → v.carrier} (h : ∀ k, (B.disc 0 ∈ K → k = part m →
        C.hits k (t, η) v (e '' K) = if t < t₀ then n k - closedSign (B.disc 0) * c else
          n k + closedSign (B.disc 0) * c) ∧
        ((B.disc 0 ∈ K → k ≠ part m) → C.hits k (t, η) v (e '' K) = n k)) :
      ∏ k, a k ^ C.hits k (t, η) v (e '' K) =
        (∏ k, a k ^ n k) * g ^ (if t < t₀ then -(d : ℤ) else d) := by
    refine prod_zpow_eq a ?_ fun k hk => (h k).2 fun _ => hk
    rw [(h _).1 hK rfl]
    split_ifs <;> simp [d, sub_eq_add_neg]
  have hX : c • A • (z ^ (-(eulerCharacteristic u.carrier - 1)) * P) • x₀ =
      (((c : ℤ) : R) * A * (z ^ (-eulerCharacteristic u.carrier) : Rˣ) * P * (g - (g⁻¹ : Rˣ))) •
        y₀ := by
    have h2 : z ^ (-(eulerCharacteristic u.carrier - 1)) * P =
        z ^ (-eulerCharacteristic u.carrier) * P * z := by
      rw [neg_sub', sub_neg_eq_add, zpow_add_one, mul_right_comm]
    rw [h2, mul_smul _ z, Units.smul_def z, hxy, Units.smul_def, Units.smul_def,
      ← Int.cast_smul_eq_zsmul R, smul_smul, smul_smul, smul_smul, Units.val_mul]
    congr 1
    ring
  by_cases hp : B.disc 0 ∈ openPart u.carrier
  -- the point lies in a component with boundary
  · have hcp : closedPart N = closedPart ∅ := Set.ext fun p => B.mem_closedPart_iff.trans
      (and_iff_left_of_imp fun hp' h => notMem_openPart (connectedComponent_subset_closedPart hp' h)
        hp)
    have hdc : d = c := by
      rw [← one_mul c]
      exact congrArg (· * c) (if_pos hp)
    refine ⟨A • (z ^ (-eulerCharacteristic u.carrier) * (P * g ^ (-(d : ℤ)))) • y₀, ?_⟩
    filter_upwards [h1, eventually_all.2 hn', hy₀] with t h1 h2 h3 v e hv he hve
    obtain ⟨h4, h5, h6⟩ := h3 v e he hve
    rw [C.value_eq_valueAt hi hpart hΦ h4 hv hη h5, C.valueAt_eq_of_isEdgeMotion hb hw he hve, h6,
      closedComponents, ← hcp,
      hpow (K := (closedPart N)ᶜ) (fun h => hN _ h h0) fun k => h2 k v e hv he hve,
      finprod_mem_congr rfl fun c hc => by rw [funext fun k => h1 k c hc v e hv he hve]]
    split_ifs
    · rfl
    · rw [hX]
      simp only [Units.smul_def, smul_smul, ← add_smul, Units.val_mul, hd]
      congr 1
      rw [hdc]
      unfold A closedComponents
      ring
  -- the point lies in a component without boundary
  · have hp₀ : B.disc 0 ∈ closedPart ∅ := disjoint_left.2 fun q hq hq' =>
      hp ⟨q, hq, hq'.resolve_right (notMem_empty q)⟩
    let c₀ : ConnectedComponents u.carrier := ConnectedComponents.mk (B.disc 0)
    have hc₀ : connectedComponent (Quotient.out c₀) = connectedComponent (B.disc 0) :=
      ConnectedComponents.coe_eq_coe.1 (Quotient.out_eq c₀)
    have hq : B.disc 0 ∈ connectedComponent (Quotient.out c₀) := hc₀ ▸ mem_connectedComponent
    have hq' : Quotient.out c₀ ∈ closedPart ∅ :=
      connectedComponent_subset_closedPart hp₀ (hc₀ ▸ mem_connectedComponent)
    have hcc : closedComponents ∅ = insert c₀ (closedComponents N) := by
      ext c
      refine ⟨fun hc => ?_, ?_⟩
      · by_cases h : B.disc 0 ∈ connectedComponent (Quotient.out c)
        · exact .inl ((Quotient.out_eq c).symm.trans (ConnectedComponents.coe_eq_coe'.2 h).symm)
        · exact .inr (B.mem_closedPart_iff.2 ⟨hc, h⟩)
      · rintro (rfl | hc)
        · exact hq'
        · exact (B.mem_closedPart_iff.1 hc).1
    have hc₀N : c₀ ∉ closedComponents N := fun h => (B.mem_closedPart_iff.1 h).2 hq
    choose n₁ _ hn₁ using fun k => hits k (K := connectedComponent (Quotient.out c₀))
      ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
    choose n₂ _ hn₂ using fun k => hits k (isClopen_closedPart ∅).compl
    have hadd : ∀ k, n k = n₁ k + n₂ k := by
      intro k
      obtain ⟨t, ⟨⟨⟨h2, h3⟩, h4⟩, h5⟩, v, e, hv, he, hve⟩ := (((((hn' k).and (hn₁ k)).and
        (hn₂ k)).and hy₀).and (hw.2.2.2.filter_mono nhdsWithin_le_nhds)).exists
      obtain ⟨h6, h7, -⟩ := h5 v e he hve
      have h8 : (closedPart N)ᶜ = connectedComponent (Quotient.out c₀) ∪ (closedPart ∅)ᶜ := by
        ext p
        have h9 : B.disc 0 ∈ connectedComponent p ↔ p ∈ connectedComponent (Quotient.out c₀) := by
          rw [hc₀, ← connectedComponent_eq_iff_mem, ← connectedComponent_eq_iff_mem, eq_comm]
        rw [mem_compl_iff, B.mem_closedPart_iff, h9, not_and_or, not_not, or_comm]
        rfl
      have h9 {K : Set u.carrier} (hK : IsClopen K) : IsClopen (e '' K) :=
        he.isChange.isClopen_image hK (disjoint_empty K)
      have h10 := C.hits_union hi h6 hv hη h7 k (h9 ⟨isClosed_connectedComponent,
        isOpen_connectedComponent⟩) (h9 (isClopen_closedPart ∅).compl) <|
          (disjoint_image_iff fun p q => he.isChange.eq_of_eq p (notMem_empty p) q
            (notMem_empty q)).2 <| disjoint_left.2 fun p hp hp' =>
              hp' (connectedComponent_subset_closedPart hq' hp)
      rw [← image_union, ← h8, (h4 v e hv he hve).2 fun h => absurd hp₀ h] at h10
      by_cases hk : k = part m
      · rw [(h2 v e hv he hve).1 (fun h => hN _ h h0) hk, (h3 v e hv he hve).1 hq hk] at h10
        split_ifs at h10 <;> linarith
      · rw [(h2 v e hv he hve).2 fun _ => hk, (h3 v e hv he hve).2 fun _ => hk] at h10
        exact h10
    have hP : P = (∏ k, a k ^ n₁ k) * ∏ k, a k ^ n₂ k := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun k _ => by rw [hadd, zpow_add]
    let σ : ℤˣ := closedSign (B.disc 0)
    have hσ : ((σ : ℤ) : R) * (σ : ℤ) = 1 := by
      rcases Int.units_eq_one_or σ with h | h <;> simp [h]
    have hfac (n : ι → ℤ) : closedFactor a b u n (Quotient.out c₀) = (σ : ℤ) *
        (((∏ k, a k ^ n k : Rˣ) : R) - b (closedComponent u _ (notMem_openPart hq'))) := by
      rw [closedFactor, dif_neg (notMem_openPart hq'), closedSign, hc₀]
      rfl
    refine ⟨(((σ : ℤ) : R) * ((((∏ k, a k ^ n₁ k) * g ^ (-(d : ℤ)) : Rˣ) : R) -
      b (closedComponent u _ (notMem_openPart hq'))) * A) •
        (z ^ (-eulerCharacteristic u.carrier) * ∏ k, a k ^ n₂ k) • y₀, ?_⟩
    filter_upwards [h1, eventually_all.2 hn₁, eventually_all.2 hn₂, hy₀]
      with t h1 h2 h3 h4 v e hv he hve
    obtain ⟨h5, h6, h7⟩ := h4 v e he hve
    rw [C.value_eq_valueAt hi hpart hΦ h5 hv hη h6, C.valueAt_eq_of_isEdgeMotion hb hw he hve, h7,
      hcc, finprod_mem_insert _ hc₀N (toFinite _), hfac, hpow hq fun k => h2 k v e hv he hve,
      finprod_mem_congr rfl fun c hc => by rw [funext fun k => h1 k c hc v e hv he hve]]
    simp only [fun k => (h3 k v e hv he hve).2 fun h => absurd hp₀ h]
    split_ifs
    · rfl
    · rw [hX, hP]
      simp only [Units.smul_def, smul_smul, ← add_smul, Units.val_mul, hd]
      congr 1
      rw [show ((d : ℤ) : R) = (σ : ℤ) * (c : ℤ) by simp [d, σ]]
      linear_combination ((c : ℤ) : R) * A * (z ^ (-eulerCharacteristic u.carrier) : Rˣ) *
        (∏ k, a k ^ n₁ k : Rˣ) * (∏ k, a k ^ n₂ k : Rˣ) * (g - (g⁻¹ : Rˣ)) * hσ

end ChainSystem

end BareCurves
