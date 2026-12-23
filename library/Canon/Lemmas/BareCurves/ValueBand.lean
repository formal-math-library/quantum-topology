/-
The value of a curve with boundary on a threefold at a hyperbolic node.
-/
import Canon.Lemmas.BareCurves.BandHits
import Canon.Lemmas.BareCurves.BandLink
import Canon.Lemmas.BareCurves.Node.Change
import Canon.Lemmas.BareCurves.Node.Euler
import Canon.Lemmas.BareCurves.NodeValue
import Canon.Lemmas.BareCurves.ValueField

/-!
# The value at a hyperbolic node

While two boundary points of a curve pass each other, the boundary changes by a crossing, and the
curves with a band are bounded by the smoothing of this crossing.  So the skein relation gives the
change of the value.

## Main results

* `BareCurves.ChainSystem.exists_isSkew_band`: directions in general position at the node.
* `BareCurves.ChainSystem.exists_value_band`: the change of the value.
-/

open AlgebraicTopology Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Set ℂ} {ι : Type} {part : R3 → ι} {J : ℝ → EndoField E X} {i : thickening F → X}
  (hi : Manifold.IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i) (C : ChainSystem part J i) {t₀ : ℝ}
  {u : BareMap (range i)} {w : ℝ → u.carrier → X} {c : ℤˣ}

namespace ChainSystem

include hi

omit [FiniteDimensional ℝ E] [T2Space X] in
/-- Some direction is in general position at a hyperbolic node. -/
theorem exists_isSkew_band (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun)
    (hu' : ∀ p, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p)) (h : IsHyperbolic E t₀ u w)
    (hc : HasBandSign E i (thickeningOrientation F) t₀ u w c) (B : Band J i t₀ u) :
    ∃ η ∈ ball (0 : R3) 1, C.IsSkew (t₀, η) u ∧
      ∀ m : thickening F, i m = u.toFun (B.left 0) → LinearIndependent ℝ ![
        (show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun (B.left 0) (EuclideanSpace.single 1 (1 : ℝ))),
        (show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun (B.right 0) (EuclideanSpace.single 1 (1 : ℝ))),
        (show E from mfderiv (𝓡 3) 𝓘(ℝ, E) i m (C.direction (t₀, η) m))] := by
  obtain ⟨-, p', -, q', -, -, hinj, hli⟩ := h
  obtain ⟨p, -, q, -, hpq, m, x, y, -, hmp, hmq, hx, hy, -, -⟩ := hc
  -- the ends of the band are the double point
  have h0 : (0 : ℝ) ∈ ball 0 (B.radius ^ 2) := by simpa using pow_pos B.radius_pos 2
  have h0' : (0 : ℂ) ∈ halfDisc B.radius := ⟨le_rfl, by simpa using B.radius_pos⟩
  have hlr : B.left 0 ≠ B.right 0 := fun h =>
    disjoint_left.1 B.disjoint ⟨0, h0', rfl⟩ ⟨0, h0', h.symm⟩
  have h1 := (hinj (B.left 0) (B.right 0)).1 (by
    have h2 := B.path_left 0 h0 0 h0' (by simp)
    have h3 := B.path_right 0 h0 0 h0' (by simp)
    rw [← B.path_zero]
    exact B.isFlatChart.injOn 0 h2.1 h3.1 (h2.2.trans (by simp [h3.2])))
  have h2 : s(B.left 0, B.right 0) = s(p', q') := h1.resolve_left hlr
  have h3 : s(p, q) = s(p', q') := ((hinj p q).1 (hmp.symm.trans hmq)).resolve_left hpq
  -- the tangent vectors of the boundary
  let D : R3 →ₗ[ℝ] E := (mfderiv (𝓡 3) 𝓘(ℝ, E) i m).toLinearMap
  let d : u.carrier → E := fun p =>
    mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p (EuclideanSpace.single 1 (1 : ℝ))
  have h4 : LinearIndependent ℝ ![d (B.left 0), d (B.right 0)] := by
    have h5 : ![d p', d q', velocity E (fun t => w t p') t₀ - velocity E (fun t => w t q') t₀] ∘
        ![0, 1] = ![d p', d q'] := funext fun j => by fin_cases j <;> rfl
    have h6 := h5 ▸ hli.comp ![0, 1] (by decide)
    rcases Sym2.eq_iff.1 h2 with ⟨h7, h8⟩ | ⟨h7, h8⟩ <;> rw [h7, h8]
    exacts [h6, LinearIndependent.pair_symm_iff.1 h6]
  obtain ⟨x, y, hm, hx, hy⟩ : ∃ x y : R3, i m = u.toFun (B.left 0) ∧ D x = d (B.left 0) ∧
      D y = d (B.right 0) := by
    rcases Sym2.eq_iff.1 (h2.trans h3.symm) with ⟨h7, h8⟩ | ⟨h7, h8⟩ <;> rw [h7, h8]
    exacts [⟨x, y, hmp, hx, hy⟩, ⟨y, x, hmq, hy, hx⟩]
  rw [← hx, ← hy] at h4
  have h6 : LinearIndependent ℝ ![x, y] := by
    have h7 : D ∘ ![x, y] = ![D x, D y] := funext fun j => by fin_cases j <;> rfl
    exact .of_comp D (h7 ▸ h4)
  obtain ⟨η, hη, hs, h7⟩ := C.exists_isSkew hi hu hu' t₀ h6 isOpen_univ ⟨0, trivial, by simp⟩
  refine ⟨η, hη.2, hs, fun m' hm' => ?_⟩
  obtain rfl := hi.isEmbedding.injective (hm'.trans hm.symm)
  have h8 : D ∘ ![x, y, C.direction (t₀, η) m'] =
      ![d (B.left 0), d (B.right 0), D (C.direction (t₀, η) m')] := by
    rw [← hx, ← hy]
    exact funext fun j => by fin_cases j <;> rfl
  exact h8 ▸ h7.map' D (LinearMap.ker_eq_bot.2 (hi.isImmersion.injective_mfderiv (by simp) m'))

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] [Fintype ι] {a : ι → Rˣ} {z : Rˣ}
  {b : BareMap (∅ : Set X) → R} {Φ : Homfly.ClosedLink F → V}

/-- **The value at a hyperbolic node**: when two boundary points pass each other with the sign `c`,
the value of the curve grows by `c` times the value of the curves with a band. -/
theorem exists_value_band (hpart : ∀ p ∈ Homfly.thickening F, ∀ᶠ q in 𝓝 p, part q = part p)
    (hΦ : IsSkeinValue part a (z : R) Φ) (hb : IsHomotopyInvariant b) (hw : IsEdgeMotion J t₀ u w)
    (h : IsHyperbolic E t₀ u w) (hc : HasBandSign E i (thickeningOrientation F) t₀ u w c)
    (B : Band J i t₀ u) :
    ∃ y x, (∀ᶠ r in 𝓝[>] 0, C.value a z b Φ (B.time r, B.curve r) = x) ∧
      ∀ᶠ t in 𝓝[≠] t₀, ∀ (v : BareMap (range i)) (e : u.carrier → v.carrier),
        IsEdgeHolomorphic (J t) v.toFun → IsOrientedDiffeo e → v.toFun ∘ e = w t →
          C.value a z b Φ (t, v) = if t < t₀ then y else y + c • x := by
  obtain ⟨η, hη, hη', hm⟩ := C.exists_isSkew_band hi (hw.2.1 ▸ hw.1.comp
    (contMDiff_const.prodMk contMDiff_id)) hw.2.2.1 h hc B
  obtain ⟨x₀, y₀, hx₀, hy₀⟩ := C.exists_boundaryClass_band hi hΦ B hw h hc hη' hm
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) u.carrier
  have hN : ∀ p ∈ closedPart B.ends, p ∉ B.ends := fun p hp hp' =>
    disjoint_left.1 (disjoint_closedPart _) hp (.inr hp')
  have h0 : (0 : ℂ) ∈ halfDisc B.radius := ⟨le_rfl, by simpa using B.radius_pos⟩
  have hl : B.left 0 ∈ B.ends := .inl ⟨0, h0, rfl⟩
  have hr : B.right 0 ∈ B.ends := .inr ⟨0, h0, rfl⟩
  have hD (r : ℝ) (hr : r ∈ Ioo 0 (B.radius ^ 2)) :
      closedPart B.ends ⊆ offDiscs B.radius r B.left B.right := fun p hp =>
    B.compl_removed_subset hr fun hp' => hN p hp ((B.isChange hr).subset hp')
  -- the numbers of hits
  choose n hn hn' using fun k => C.exists_hits_band hi B hw h hη hη' hm k
    (isClopen_closedPart B.ends).compl (iff_of_true (fun h => hN _ h hl) fun h => hN _ h hr)
  have hcl (k : ι) (c : ConnectedComponents u.carrier) :
      ∃ n, c ∈ closedComponents B.ends → (∀ᶠ r in 𝓝[>] 0,
        C.hits k (B.time r, η) (B.curve r) (B.map r '' connectedComponent (Quotient.out c)) = n) ∧
      ∀ᶠ t in 𝓝[≠] t₀, ∀ (v : BareMap (range i)) (e : u.carrier → v.carrier),
        IsEdgeHolomorphic (J t) v.toFun → IsOrientedDiffeo e → v.toFun ∘ e = w t →
          C.hits k (t, η) v (e '' connectedComponent (Quotient.out c)) = n := by
    by_cases hc' : c ∈ closedComponents B.ends
    · have hK := connectedComponent_subset_closedPart hc'
      obtain ⟨n, h1, h2⟩ := C.exists_hits_band hi B hw h hη hη' hm k
        (K := connectedComponent (Quotient.out c))
        ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
        (iff_of_false (fun h => hN _ (hK h) hl) fun h => hN _ (hK h) hr)
      refine ⟨n, fun _ => ⟨?_, h2⟩⟩
      filter_upwards [h1, Ioo_mem_nhdsGT (pow_pos B.radius_pos 2)] with r h3 hr
      rwa [inter_eq_left.2 (hK.trans (hD r hr))] at h3
    · exact ⟨0, fun h => absurd h hc'⟩
  choose n' hn'' using hcl
  let A : R := ∏ᶠ c ∈ closedComponents B.ends, closedFactor a b u (fun k => n' k c) (Quotient.out c)
  let P : Rˣ := ∏ k, a k ^ n k
  refine ⟨A • (z ^ (-eulerCharacteristic u.carrier) * P) • y₀,
    A • (z ^ (-(eulerCharacteristic u.carrier - 1)) * P) • x₀, ?_, ?_⟩
  · have hIoo := Ioo_mem_nhdsGT (pow_pos B.radius_pos 2)
    filter_upwards [C.eventually_valueAt_eq (a := a) (z := z) (Φ := Φ) hb
      (τ := fun r => (B.time r, η)) (v := B.curve) (φ := B.map) (D := B.removed) (f := B.path)
      (by
        filter_upwards [hIoo] with r hr
        exact ⟨B.isChange hr, (B.contMDiffOn_map r hr).mono (hD r hr),
          fun p hp => ⟨B.preservesAt_map r hr p (hD r hr hp), B.curve_map r hr p (hD r hr hp)⟩⟩)
      (fun x hx => B.contMDiffAt_path x (fun h => hN x hx (h ▸ hl)) fun h => hN x hx (h ▸ hr))
      B.path_zero (by filter_upwards [hIoo] with r hr using B.eulerCharacteristic_curve hr)
      (fun k => by filter_upwards [hn k, hIoo] with r h1 hr using B.image_map_eq hr ▸ h1)
      (fun k c hc => (hn'' k c hc).1) (hx₀.mono fun r h => h.2), hx₀, hIoo] with r h1 h2 hr
    rw [C.value_eq_valueAt hi hpart hΦ (B.isClean r hr) (B.isEdgeHolomorphic r hr) hη h2.1, h1]
  · have : Finite (ConnectedComponents u.carrier) := finite_of_compact_of_discrete
    have h1 : ∀ᶠ t in 𝓝[≠] t₀, ∀ k, ∀ c ∈ closedComponents B.ends, ∀ (v : BareMap (range i))
          (e : u.carrier → v.carrier), IsEdgeHolomorphic (J t) v.toFun → IsOrientedDiffeo e →
            v.toFun ∘ e = w t →
              C.hits k (t, η) v (e '' connectedComponent (Quotient.out c)) = n' k c :=
      eventually_all.2 fun k => eventually_all.2 fun c => eventually_all.2 fun hc' =>
        (hn'' k c hc').2
    filter_upwards [h1, eventually_all.2 hn', hy₀] with t h1 h2 h3 v e hv he hve
    obtain ⟨h4, h5, h6⟩ := h3 v e he hve
    have h7 : z ^ (-(eulerCharacteristic u.carrier - 1)) * P =
        z ^ (-eulerCharacteristic u.carrier) * P * z := by
      rw [neg_sub', sub_neg_eq_add, zpow_add_one, mul_right_comm]
    rw [C.value_eq_valueAt hi hpart hΦ h4 hv hη h5, C.valueAt_eq_of_isEdgeMotion hb hw he hve, h6,
      closedComponents, ← B.closedPart_ends]
    simp only [fun k => h2 k v e hv he hve]
    rw [finprod_mem_congr rfl fun c hc => by rw [funext fun k => h1 k c hc v e hv he hve]]
    split_ifs
    · rfl
    · rw [smul_add, smul_add, h7, mul_smul _ z, Units.smul_def z, smul_comm _ c, smul_comm _ c]
      rfl

end ChainSystem

end BareCurves
