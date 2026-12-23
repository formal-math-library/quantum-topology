/-
Labels across a step between two winding families one turn apart.
-/
import Canon.Lemmas.FloerAnalysis.HS.TriangleInjective
import Canon.Lemmas.FloerAnalysis.SURG.EndClassFamilies
import Canon.Lemmas.FloerAnalysis.SURG.SurgeryLabel
import Canon.Lemmas.FloerAnalysis.SURG.WindingLevels
import Canon.Lemmas.FloerAnalysis.TRI.TriangleMapLevels

/-!
# Labels across one step of the winding

A triangle with two of its families labelled changes the label by the turns by which the two
lifts differ at its vertex on both.  Lifts on the planes of the bands about a winding family give
lifts along all graphs in them.  At a common point of graphs over two winding families with as
many turns the lifts differ as the levels do, and a point of a graph near a crossing of the core
has the label of the crossing.

## Main definitions

* `FloerAnalysis.Surgery.WindingFrame.IsWindingBandLifts`: lifts on the planes of the bands.

## Main results

* `FloerAnalysis.Surgery.surgeryLabel_eq_add_of_triangleClass`: triangles shift the label.
* `FloerAnalysis.Surgery.surgeryLabel_eq_add_of_slot_ne_zero`: so does a slot of a triangle map.
* `FloerAnalysis.Surgery.exists_translate_label_nhds`: translates keep the label.
* `FloerAnalysis.Surgery.WindingFrame.IsWindingBandLifts.sub_eq_graphLevel_sub`: the difference at a
  common point.
-/

open Set Function Filter Metric HeegaardFloer
open scoped Manifold ContDiff Topology Real TensorProduct

noncomputable section

namespace FloerAnalysis.Surgery

open Isotopy (IsBand)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d N : ℕ}

section Triangle

variable [T2Space S] {a b c : Fin d → Circle → S} {f : C(S, Circle)} {Hb Hc : Fin d → ℝ → ℝ}
  {nb nc m : Fin d → ℤ} {s r : Fin d → ℝ} {x y v : SymmetricProductSpace S d}

/-- **Triangles shift the label** by the turns by which the lifts along the last two families
differ at their common vertex, whose parameters `r` and `s` on the two families may differ. -/
theorem surgeryLabel_eq_add_of_triangleClass (ha : CurveFamily.IsCurveFamily a)
    (hb : CurveFamily.IsCurveFamily b) (hc : CurveFamily.IsCurveFamily c)
    (hfa : ∀ i u, f (a i u) = 1) (hHb : ∀ k, IsCircleLift f (b k) (Hb k))
    (hHc : ∀ k, IsCircleLift f (c k) (Hc k))
    (hnb : ∀ k θ, Hb k (θ + 2 * π) = Hb k θ + nb k * (2 * π))
    (hnc : ∀ k θ, Hc k (θ + 2 * π) = Hc k θ + nc k * (2 * π))
    (hNb : ∀ k, (nb k : ZMod N) = 0) (hNc : ∀ k, (nc k : ZMod N) = 0)
    (hyb : SymmetricProductSpace.mk (fun k => b k (Circle.exp (r k))) = y)
    (hyc : SymmetricProductSpace.mk (fun k => c k (Circle.exp (s k))) = y)
    (hm : ∀ k, Hc k (s k) - Hb k (r k) = m k * (2 * π))
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v) :
    surgeryLabel N c Hc v = surgeryLabel N b Hb x + ∑ k, (m k : ZMod N) := by
  obtain ⟨⟨u, hu⟩, -⟩ := Quot.exists_rep ψ
  have hu' := hu
  obtain ⟨hvert, hedge⟩ := Polygon.isPolygonMap_of_isWhitneyTriangle
    (a := a) (b := b) (c := c) hu'
  obtain ⟨hx, -, hv, hra, -⟩ := hu
  set C := Polygon.triangleFamilies a b c with hC
  have hfam : ∀ i < 3, CurveFamily.IsCurveFamily (C i) := fun i hi => by
    match i, hi with
    | 0, _ => exact ha
    | 1, _ => exact hc
    | 2, _ => exact hb
  choose V hV using fun i (hi : i < 3) =>
    exists_isBoundaryLift (hfam i hi) (t₀ := Polygon.triangleTimes i)
      (t₁ := Polygon.triangleTimes (i + 1)) fun t ht => hedge i hi t ht
  set v' : ℕ → Fin d → ℝ → ℝ := fun i => if h : i < 3 then V i h else fun _ _ => 0 with hv'
  have hlift : ∀ i < 3, IsBoundaryLift (C i) u (Polygon.triangleTimes i)
      (Polygon.triangleTimes (i + 1)) (v' i) := fun i hi => by
    simp only [hv', dif_pos hi]
    exact hV i hi
  let H : ℕ → Fin d → ℝ → ℝ := fun i => match i with | 0 => 0 | 1 => Hc | _ => Hb
  have key := sum_circleLift_increase_eq_zero f u (m := 3) Polygon.triangleTimes_le
    Polygon.triangleTimes_three hlift (H := H) fun i hi k => by
      match i, hi with
      | 0, _ => exact isCircleLift_zero (hfa k)
      | 1, _ => exact hHc k
      | 2, _ => exact hHb k
  have hends : ∀ i < 3,
      SymmetricProductSpace.mk (fun k => C i k (Circle.exp (v' i k (Polygon.triangleTimes i)))) =
          Polygon.triangleVertices x y v i ∧
        SymmetricProductSpace.mk
            (fun k => C i k (Circle.exp (v' i k (Polygon.triangleTimes (i + 1))))) =
          Polygon.triangleVertices x y v (i + 1) := fun i hi =>
    ⟨((hlift i hi).2 _ (left_mem_Icc.2 (Polygon.triangleTimes_le i hi))).trans (hvert i hi.le),
      ((hlift i hi).2 _ (right_mem_Icc.2 (Polygon.triangleTimes_le i hi))).trans
        (hvert (i + 1) hi)⟩
  -- the parameters of the middle vertex
  have hpar : ∀ {e : Fin d → Circle → S}, CurveFamily.IsCurveFamily e → ∀ {θ p : Fin d → ℝ},
      SymmetricProductSpace.mk (fun k => e k (Circle.exp (θ k))) = y →
      SymmetricProductSpace.mk (fun k => e k (Circle.exp (p k))) = y →
      ∀ k, ∃ l : ℤ, θ k = p k + l * (2 * π) := fun he θ p h h' k => by
    have := congrFun ((torusParam_mk he _).symm.trans
      ((congrArg (torusParam _) (h.trans h'.symm)).trans (torusParam_mk he _))) k
    exact Circle.exp_eq_exp.1 this
  choose lc hlc using hpar hc (hends 1 (by omega)).2 hyc
  choose lb hlb using hpar hb (hends 2 (by omega)).1 hyb
  -- the turns at the other vertices
  have hone : ∀ {z : SymmetricProductSpace S d}, z ∈ torus (range ∘ a) →
      ∀ {e : Fin d → Circle → S} {E : Fin d → ℝ → ℝ}, (∀ k, IsCircleLift f (e k) (E k)) →
      ∀ {θ : Fin d → ℝ}, SymmetricProductSpace.mk (fun k => e k (Circle.exp (θ k))) = z →
      ∀ k, ∃ l : ℤ, E k (θ k) = l * (2 * π) := fun hz _ _ hE θ hθ k => by
    subst hθ
    obtain ⟨σ, hσ⟩ := mk_mem_torus_iff.1 hz
    obtain ⟨r, hr⟩ := hσ k
    exact (hE k).exists_eq_int_mul (hr ▸ hfa (σ k) r)
  have hxa : x ∈ torus (range ∘ a) := hx ⟨-Complex.I, by simp⟩ rfl ▸ hra _ (by simp) (by simp)
  have hva : v ∈ torus (range ∘ a) := hv ⟨Complex.I, by simp⟩ rfl ▸ hra _ (by simp) (by simp)
  choose kv hkv using hone hva hHc (hends 1 (by omega)).1
  choose kx hkx using hone hxa hHb (hends 2 (by omega)).2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at key
  simp only [H, Pi.zero_apply, sub_zero, Finset.sum_const_zero, zero_add,
    Finset.sum_sub_distrib] at key
  have hR : (∑ k, (kv k : ℝ)) * (2 * π) =
      (∑ k, ((kx k : ℝ) + m k + (lc k * nc k : ℤ) - (lb k * nb k : ℤ))) * (2 * π) := by
    have e1 : ∀ k,
        Hc k (v' 1 k (Polygon.triangleTimes 2)) - Hb k (v' 2 k (Polygon.triangleTimes 2)) =
        ((m k : ℝ) + (lc k * nc k : ℤ) - (lb k * nb k : ℤ)) * (2 * π) := fun k => by
      rw [hlc k, hlb k, IsCircleLift.add_int_mul (hnc k), IsCircleLift.add_int_mul (hnb k)]
      linarith [hm k]
    have e2 := Finset.sum_congr rfl fun k (_ : k ∈ (Finset.univ : Finset (Fin d))) => e1 k
    simp only [hkv, hkx, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_add_distrib]
      at key e2 ⊢
    linarith
  have hZ : ∑ k, kv k = ∑ k, (kx k + m k + lc k * nc k - lb k * nb k) := by
    exact_mod_cast mul_right_cancel₀ Real.two_pi_pos.ne' hR
  have e3 := congrArg (Int.cast (R := ZMod N)) hZ
  push_cast at e3
  simp only [hNb, hNc, mul_zero, add_zero, sub_zero, Finset.sum_add_distrib] at e3
  have ev : surgeryLabel N c Hc v = ∑ k, (kv k : ZMod N) := by
    rw [← show _ = v from (hends 1 (by omega)).1]
    exact surgeryLabel_eq_sum hc hnc hNc hkv
  have ex : surgeryLabel N b Hb x = ∑ k, (kx k : ZMod N) := by
    rw [← show _ = x from (hends 2 (by omega)).2]
    exact surgeryLabel_eq_sum hb hnb hNb hkx
  rw [ev, ex, e3]

omit [T2Space S] in
/-- **A triangle map with a fixed vertex shifts the label.** -/
theorem surgeryLabel_eq_add_of_slot_ne_zero [RiemannSurface S] [Nonempty S] {n : ℕ}
    {w : Fin n → S}
    {J : ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    [Finite ↥(torus (range ∘ a) ∩ torus (range ∘ c))]
    (ha : CurveFamily.IsCurveFamily a) (hb : CurveFamily.IsCurveFamily b)
    (hc : CurveFamily.IsCurveFamily c) (hfa : ∀ i u, f (a i u) = 1)
    (hHb : ∀ k, IsCircleLift f (b k) (Hb k)) (hHc : ∀ k, IsCircleLift f (c k) (Hc k))
    (hnb : ∀ k θ, Hb k (θ + 2 * π) = Hb k θ + nb k * (2 * π))
    (hnc : ∀ k θ, Hc k (θ + 2 * π) = Hc k θ + nc k * (2 * π))
    (hNb : ∀ k, (nb k : ZMod N) = 0) (hNc : ∀ k, (nc k : ZMod N) = 0)
    {θ : ↥(torus (range ∘ b) ∩ torus (range ∘ c))}
    (hyb : SymmetricProductSpace.mk (fun k => b k (Circle.exp (s k))) = θ)
    (hyc : SymmetricProductSpace.mk (fun k => c k (Circle.exp (s k))) = θ)
    (hm : ∀ k, Hc k (s k) - Hb k (s k) = m k * (2 * π))
    {x : ↥(torus (range ∘ a) ∩ torus (range ∘ b))} {v : ↥(torus (range ∘ a) ∩ torus (range ∘ c))}
    (h : HS.slot (triangleMap (range ∘ a) (range ∘ b) (range ∘ c) w J) θ (Finsupp.single x 1) v ≠
      0) :
    surgeryLabel N c Hc v = surgeryLabel N b Hb x + ∑ k, (m k : ZMod N) := by
  rw [HS.slot_apply, triangleMap_single_tmul_single_apply] at h
  obtain ⟨-, ψ, -⟩ := Set.nonempty_of_ncard_ne_zero fun h0 => h (by rw [h0, Nat.cast_zero])
  exact surgeryLabel_eq_add_of_triangleClass ha hb hc hfa hHb hHc hnb hnc hNb hNc hyb hyc hm ψ

end Triangle

/-- **Translates keep the label.**  Every point has a neighbourhood such that a graph in bands
about a family has, at a tuple in the neighbourhoods of the points of a generator, the label of
that generator. -/
theorem exists_translate_label_nhds [RiemannSurface S] {f : C(S, Circle)} {b : Fin d → Circle → S}
    (hb : CurveFamily.IsCurveFamily b) {G : Fin d → ℝ × ℝ → S} (hG : ∀ j, IsBand (G j))
    (hbG : ∀ j s, b j (Circle.exp s) = G j (s, 0)) {P : Fin d → ℝ × ℝ → ℝ}
    (hP : ∀ j, Continuous (P j)) (hPG : ∀ j p, Circle.exp (P j p) = f (G j p)) {n : Fin d → ℤ}
    (hn : ∀ j s r, P j (s + 2 * π, r) = P j (s, r) + n j * (2 * π))
    (hN : ∀ j, (n j : ZMod N) = 0) :
    ∃ U : S → Set S, (∀ p, U p ∈ 𝓝 p) ∧ ∀ h : Fin d → ℝ → ℝ, (∀ j, Periodic (h j) (2 * π)) →
      (∀ j s, |h j s| < 1) → ∀ c : Fin d → Circle → S, CurveFamily.IsCurveFamily c →
      (∀ j s, c j (Circle.exp s) = G j (s, h j s)) → ∀ p q : Fin d → S,
      (∀ j, p j ∈ range (b j)) → (∀ j, q j ∈ range (c j)) → (∀ j, q j ∈ U (p j)) →
      (∀ j, f (p j) = 1) → (∀ j, f (q j) = 1) →
      surgeryLabel N c (fun j s => P j (s, h j s)) (SymmetricProductSpace.mk q) =
        surgeryLabel N b (fun j s => P j (s, 0)) (SymmetricProductSpace.mk p) := by
  have hV : ∀ j p, ∃ V ∈ 𝓝 p, p ∈ range (b j) → ∃ s, p = b j (Circle.exp s) ∧
      ∀ x ∈ V, ∃ z : ℝ × ℝ, |z.2| < 1 ∧ G j z = x ∧ |P j z - P j (s, 0)| < π := by
    intro j p
    by_cases hp : p ∈ range (b j)
    swap
    · exact ⟨univ, univ_mem, fun h => absurd h hp⟩
    obtain ⟨u, rfl⟩ := hp
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    obtain ⟨Φ, hΦs, hΦ⟩ := (hG j).isLocalDiffeomorphAt (s, 0) (by simp)
    set O : Set (ℝ × ℝ) := Φ.source ∩ ({z | |z.2| < 1} ∩ {z | |P j z - P j (s, 0)| < π})
    have hO : IsOpen O := Φ.open_source.inter
      ((isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).inter
        (isOpen_lt (continuous_abs.comp ((hP j).sub continuous_const)) continuous_const))
    refine ⟨Φ '' O, ?_, fun _ => ⟨s, rfl, ?_⟩⟩
    · rw [hbG, hΦ hΦs]
      exact Φ.toOpenPartialHomeomorph.image_mem_nhds hΦs
        (hO.mem_nhds ⟨hΦs, by simp, by simp [Real.pi_pos]⟩)
    · rintro _ ⟨z, ⟨hzΦ, hz1, hz2⟩, rfl⟩
      exact ⟨z, hz1, hΦ hzΦ, hz2⟩
  choose V hV hVs using hV
  refine ⟨fun p => ⋂ j, V j p, fun p => iInter_mem.2 fun j => hV j p,
    fun h hper hsmall c hc hcG p q hp hq hqU hfp hfq => ?_⟩
  have key : ∀ j, ∃ σ s : ℝ, ∃ k : ℤ, c j (Circle.exp σ) = q j ∧ b j (Circle.exp s) = p j ∧
      P j (σ, h j σ) = k * (2 * π) ∧ P j (s, 0) = k * (2 * π) := by
    intro j
    obtain ⟨s, hs, hbox⟩ := hVs j (p j) (hp j)
    obtain ⟨z, hz, hzq, hzP⟩ := hbox (q j) (mem_iInter.1 (hqU j) j)
    obtain ⟨u, hu⟩ := hq j
    obtain ⟨r, rfl⟩ := Circle.exp_surjective u
    rw [hcG, ← hzq] at hu
    obtain ⟨h2, k, hk⟩ := (hG j).injective (r, h j r) z (hsmall j r) hz hu
    simp only at h2 hk
    have hz2 : h j z.1 = z.2 := by
      rw [← h2, show r = z.1 + k * (2 * π) by linarith, (hper j).int_mul k z.1]
    have hzσ : z = (z.1, h j z.1) := Prod.ext rfl hz2.symm
    obtain ⟨k₁, hk₁⟩ := Circle.exp_eq_one.1 ((hPG j z).trans (by rw [hzq]; exact hfq j))
    obtain ⟨k₂, hk₂⟩ := Circle.exp_eq_one.1 ((hPG j (s, 0)).trans
      (by rw [← hbG, ← hs]; exact hfp j))
    have h12 : k₁ = k₂ := by
      rw [hk₁, hk₂, ← sub_mul, abs_mul, abs_of_pos Real.two_pi_pos] at hzP
      have : |((k₁ - k₂ : ℤ) : ℝ)| < 1 := by push_cast; nlinarith [Real.pi_pos]
      exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 (by exact_mod_cast this))
    exact ⟨z.1, s, k₁, by rw [hcG, ← hzσ, hzq], hs.symm, hzσ ▸ hk₁, h12 ▸ hk₂⟩
  choose σ s k hσ hs hk hk' using key
  rw [← funext hσ, ← funext hs,
    surgeryLabel_eq_sum hc (fun j θ => by simp only [hper j θ]; exact hn j θ _) hN hk,
    surgeryLabel_eq_sum hb (fun j θ => hn j θ 0) hN hk']

namespace WindingFrame

variable (F : WindingFrame S d)

/-- The functions `P j` are lifts of the map on the planes of the bands about a winding family
that extend the lifts `Hw` along it. -/
structure IsWindingBandLifts (L : ℝ × ℝ → S) (a b : ℕ) (Hw : Fin d → ℝ → ℝ)
    (P : Fin d → ℝ × ℝ → ℝ) : Prop where
  /-- They are continuous. -/
  continuous : ∀ j, Continuous (P j)
  /-- They lift the map. -/
  exp_eq : ∀ j p, Circle.exp (P j p) = F.map (F.windingBand L a b j p)
  /-- They extend the lifts. -/
  apply_zero : ∀ j s, P j (s, 0) = Hw j s
  /-- Their degrees. -/
  add_two_pi : ∀ j s r, P j (s + 2 * π, r) = P j (s, r) + F.windingDegree a b j * (2 * π)

variable {F} [RiemannSurface S] {κ : ℝ} {L : ℝ × ℝ → S} {a b a' b' : ℕ}
  {M : Fin d → ℝ × ℝ → ℝ} {Hb Hw Hw' : Fin d → ℝ → ℝ} {P P' : Fin d → ℝ × ℝ → ℝ}
  {f f' : Fin d → ℝ → ℝ}

/-- Lifts along a winding family extend to the planes of the bands about it. -/
theorem exists_windingBandLifts (hL : F.IsLongitudeBand κ L) (hHw : F.IsWindingLifts a b M Hw) :
    ∃ P, F.IsWindingBandLifts L a b Hw P := by
  choose P hPc hPG hP0 hPp using fun j =>
    exists_bandLift F.map (hL.isBand_windingBand (a := a) (b := b) j).contMDiff.continuous
      (hL.isBand_windingBand j).periodic (hHw.isLift j).1
      (fun s => by rw [(hHw.isLift j).2, hL.winding_exp]) (hHw.add_two_pi j)
  exact ⟨P, hPc, hPG, hP0, hPp⟩

namespace IsWindingBandLifts

variable (hP : F.IsWindingBandLifts L a b Hw P) (hP' : F.IsWindingBandLifts L a' b' Hw' P')

include hP

/-- The lifts along the graphs. -/
theorem isLift_graphFamily (hL : F.IsLongitudeBand κ L) (hf : ∀ j, Continuous (f j))
    (hper : ∀ j, Periodic (f j) (2 * π)) (j : Fin d) :
    IsCircleLift F.map (F.graphFamily L a b f j) fun s => P j (s, f j s) :=
  ⟨(hP.continuous j).comp (continuous_id.prodMk (hf j)),
    fun s => by rw [hP.exp_eq, hL.graphFamily_exp hper]⟩

omit [RiemannSurface S] in
/-- Their degrees. -/
theorem add_two_pi_graph (hper : ∀ j, Periodic (f j) (2 * π)) (j : Fin d) (s : ℝ) :
    P j (s + 2 * π, f j (s + 2 * π)) = P j (s, f j s) + F.windingDegree a b j * (2 * π) := by
  rw [hper j s, hP.add_two_pi]

omit [RiemannSurface S] in
/-- On graphs of small heights they stay within half a turn of the lifts along the cores. -/
theorem exists_pos_abs_sub_lt :
    ∃ ζ > 0, ∀ j s r, |r| < ζ → |P j (s, r) - Hw j s| < π := by
  have h : ∀ᶠ r : ℝ in 𝓝 0, ∀ x ∈ (univ : Set (Fin d)) ×ˢ Icc (-π) π,
      |P x.1 (x.2, r) - P x.1 (x.2, 0)| < π := by
    refine ((finite_univ.isCompact).prod isCompact_Icc).eventually_forall_of_forall_eventually
      fun x _ => ?_
    have hP' : Continuous fun z : Fin d × (ℝ × ℝ) => P z.1 z.2 :=
      continuous_prod_of_discrete_left.2 hP.continuous
    have h1 : Continuous fun z : ℝ × Fin d × ℝ => P z.2.1 (z.2.2, z.1) :=
      hP'.comp (g := fun z : Fin d × (ℝ × ℝ) => P z.1 z.2)
        (f := fun z : ℝ × Fin d × ℝ => (z.2.1, z.2.2, z.1)) (by fun_prop)
    have h0 : Continuous fun z : ℝ × Fin d × ℝ => P z.2.1 (z.2.2, 0) :=
      hP'.comp (g := fun z : Fin d × (ℝ × ℝ) => P z.1 z.2)
        (f := fun z : ℝ × Fin d × ℝ => (z.2.1, z.2.2, (0 : ℝ))) (by fun_prop)
    exact (continuous_abs.comp (h1.sub h0)).continuousAt.eventually_lt continuousAt_const
      (by simp [Real.pi_pos])
  obtain ⟨ζ, hζ, hh⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨ζ, hζ, fun j s r hr => ?_⟩
  obtain ⟨m, hm⟩ := exists_int_abs_le_pi s
  have := hh (y := r) (by simpa [Real.dist_eq] using hr) (j, s + m * (2 * π))
    ⟨trivial, abs_le.1 hm⟩
  rw [IsCircleLift.add_int_mul (H := fun u => P j (u, r)) (fun u => hP.add_two_pi j u r) s m,
    IsCircleLift.add_int_mul (H := fun u => P j (u, 0)) (fun u => hP.add_two_pi j u 0) s m] at this
  rwa [add_sub_add_right_eq_sub, hP.apply_zero] at this

omit [RiemannSurface S] in
/-- On the band of the meridian they are the lift on its plane at the level. -/
theorem apply_self (hL : F.IsLongitudeBand κ L) (hM : F.IsBandLifts Hb M)
    (hHw : F.IsWindingLifts a b M Hw) {θ r : ℝ} (hθ : |θ| < 3 / 4) (hr : |r| < 1) :
    P F.μ (θ, r) = M F.μ (F.s₀ - κ * r + windingShift (1 / 2) (1 / 4) a b θ, θ) := by
  have h := sub_eq_sub_of_exp_eq isPreconnected_Ioo (s := Ioo (-1 : ℝ) 1) (a := 0) (b := r)
    (P := fun u => P F.μ (θ, u))
    (Q := fun u => M F.μ (F.s₀ - κ * u + windingShift (1 / 2) (1 / 4) a b θ, θ))
    ((hP.continuous _).comp (continuous_const.prodMk continuous_id)).continuousOn
    ((hM.continuous _).comp (by fun_prop)).continuousOn
    (fun u hu => by
      rw [hP.exp_eq, hM.exp_eq, windingBand_self, comp_apply, hL.apply_eq θ u hθ (abs_lt.2 hu),
        (F.isBand F.μ).bandShift_apply _ (p := (F.s₀ - κ * u, θ)) (hθ.trans (by norm_num))])
    (by norm_num) (abs_lt.1 hr)
  rw [hP.apply_zero, hHw.apply_band θ (hθ.trans (by norm_num)), mul_zero, sub_zero, sub_self] at h
  linarith

omit [RiemannSurface S] hP in
/-- Away from the middle of the band of the meridian the bands about two wound longitudes agree. -/
theorem windingBand_self_eq (hL : F.IsLongitudeBand κ L) {θ r : ℝ} (hθ : 1 / 2 ≤ |θ|)
    (hθ' : |θ| ≤ π) (hr : |r| < 1) : F.windingBand L a b F.μ (θ, r) = L (θ, r) := by
  rw [windingBand_self, comp_apply]
  refine (F.isBand F.μ).bandShift_eq_self (isMiddle.isShift (by norm_num) a b) fun p hp he => ?_
  rw [hL.eq_height hp.le hθ' hr (F.isBand _) he.symm] at hθ
  linarith

include hP'

omit [RiemannSurface S] in
/-- The lifts in the bands about a translate do not depend on the turns. -/
theorem eq_of_ne (hHw : F.IsWindingLifts a b M Hw)
    (hHw' : F.IsWindingLifts a' b' M Hw') {j : Fin d} (hj : j ≠ F.μ) (s r : ℝ) :
    P' j (s, r) = P j (s, r) := by
  have h := sub_eq_sub_of_exp_eq isPreconnected_univ (a := 0) (b := r)
    (P := fun u => P' j (s, u)) (Q := fun u => P j (s, u))
    ((hP'.continuous _).comp (continuous_const.prodMk continuous_id)).continuousOn
    ((hP.continuous _).comp (continuous_const.prodMk continuous_id)).continuousOn
    (fun u _ => by rw [hP'.exp_eq, hP.exp_eq, F.windingBand_of_ne L a b hj,
      F.windingBand_of_ne L a' b' hj]) trivial trivial
  rw [hP'.apply_zero, hP.apply_zero, hHw.apply_translate j hj, hHw'.apply_translate j hj,
    sub_self] at h
  linarith

/-- **The difference at a common point** of graphs over two winding families with as many turns
is that of the levels. -/
theorem sub_eq_graphLevel_sub (hL : F.IsLongitudeBand κ L) (hM : F.IsBandLifts Hb M)
    (hHw : F.IsWindingLifts a b M Hw) (hHw' : F.IsWindingLifts a' b' M Hw')
    (hab : a + b = a' + b') (hper : ∀ j, Periodic (f j) (2 * π))
    (hper' : ∀ j, Periodic (f' j) (2 * π)) (hsmall : ∀ j s, |f j s| < 1)
    (hsmall' : ∀ j s, |f' j s| < 1) {θ : ℝ} (hθ : |θ| ≤ π)
    (he : F.graphFamily L a b f F.μ (Circle.exp θ) = F.graphFamily L a' b' f' F.μ (Circle.exp θ)) :
    P' F.μ (θ, f' F.μ θ) - P F.μ (θ, f F.μ θ) =
      graphLevel F.s₀ κ a' b' (f' F.μ) θ - graphLevel F.s₀ κ a b (f F.μ) θ := by
  rcases lt_or_ge |θ| (3 / 4) with h1 | h1
  · rw [graphFamily_self, graphFamily_self] at he
    obtain ⟨k, hk⟩ := (hL.windingGraph_eq_iff (F.isBand _) (hper _) (hper' _) (hsmall _)
      (hsmall' _) hθ).1 he
    rw [hP.apply_self hL hM hHw h1 (hsmall _ _), hP'.apply_self hL hM hHw' h1 (hsmall' _ _)]
    have e : graphLevel F.s₀ κ a' b' (f' F.μ) θ =
        graphLevel F.s₀ κ a b (f F.μ) θ + ((-k : ℤ) : ℝ) * (2 * π) := by push_cast; linarith
    change M F.μ (graphLevel F.s₀ κ a' b' (f' F.μ) θ, θ) -
      M F.μ (graphLevel F.s₀ κ a b (f F.μ) θ, θ) = _
    rw [e, hM.add_int_mul, coreDegree, if_pos rfl, mul_one]
    ring
  have h2 : 1 / 2 ≤ |θ| := le_trans (by norm_num) h1
  have hr : f' F.μ θ = f F.μ θ := by
    rw [hL.graphFamily_exp hper, hL.graphFamily_exp hper',
      windingBand_self_eq hL h2 hθ (hsmall _ _),
      windingBand_self_eq hL h2 hθ (hsmall' _ _)] at he
    exact ((hL.isBand.injective (θ, _) (θ, _) (hsmall _ _) (hsmall' _ _) he).1).symm
  -- both lifts along the winding curves start at the band
  obtain ⟨δ, hδ, hθI, hshift⟩ : ∃ δ : ℝ, |δ| = 1 / 2 ∧ θ ∈ uIcc δ (2 * π * δ) ∧
      windingShift (1 / 2) (1 / 4) a b δ = windingShift (1 / 2) (1 / 4) a' b' δ := by
    rcases le_abs'.1 h2 with h | h
    · refine ⟨-(1 / 2), by norm_num, ?_, ?_⟩
      · rw [uIcc_of_ge (by nlinarith [Real.pi_gt_three])]
        exact ⟨by linarith [(abs_le.1 hθ).1], h⟩
      · simp only [windingShift, isMiddle.windingTurns_of_le _ _ le_rfl]
    · refine ⟨1 / 2, by norm_num, ?_, ?_⟩
      · rw [uIcc_of_le (by nlinarith [Real.pi_gt_three])]
        exact ⟨h, by linarith [(abs_le.1 hθ).2]⟩
      · simp only [windingShift, isMiddle.windingTurns_of_ge _ _ le_rfl]
        rw [show (a : ℝ) + b = a' + b' by exact_mod_cast hab]
  have hI : ∀ u ∈ uIcc δ (2 * π * δ), 1 / 2 ≤ |u| ∧ |u| ≤ π := fun u hu => by
    have hπ := Real.pi_gt_three
    rcases eq_or_eq_neg_of_abs_eq hδ with rfl | rfl
    · rw [uIcc_of_le (by nlinarith)] at hu
      rw [abs_of_nonneg (by linarith [hu.1])]
      exact ⟨hu.1, by linarith [hu.2]⟩
    · rw [uIcc_of_ge (by nlinarith)] at hu
      rw [abs_of_nonpos (by linarith [hu.2])]
      exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hcore := sub_eq_sub_of_exp_eq isPreconnected_uIcc (a := δ) (b := θ)
    (P := Hw' F.μ) (Q := Hw F.μ) (hHw'.isLift _).1.continuousOn (hHw.isLift _).1.continuousOn
    (fun u hu => by
      obtain ⟨hu1, hu2⟩ := hI u hu
      rw [← hP'.apply_zero, ← hP.apply_zero, hP'.exp_eq, hP.exp_eq,
        windingBand_self_eq hL hu1 hu2 (by simp), windingBand_self_eq hL hu1 hu2 (by simp)])
    left_mem_uIcc hθI
  rw [hHw'.apply_band δ (hδ.trans_lt (by norm_num)), hHw.apply_band δ (hδ.trans_lt (by norm_num)),
    hshift, sub_self] at hcore
  have hline := sub_eq_sub_of_exp_eq isPreconnected_Ioo (s := Ioo (-1 : ℝ) 1) (a := 0)
    (b := f F.μ θ) (P := fun u => P' F.μ (θ, u)) (Q := fun u => P F.μ (θ, u))
    ((hP'.continuous _).comp (continuous_const.prodMk continuous_id)).continuousOn
    ((hP.continuous _).comp (continuous_const.prodMk continuous_id)).continuousOn
    (fun u hu => by rw [hP'.exp_eq, hP.exp_eq, windingBand_self_eq hL h2 hθ (abs_lt.2 hu),
      windingBand_self_eq hL h2 hθ (abs_lt.2 hu)]) (by norm_num) (abs_lt.1 (hsmall _ _))
  simp only [hP'.apply_zero, hP.apply_zero, hcore] at hline
  have hsh : windingShift (1 / 2) (1 / 4) a b θ = windingShift (1 / 2) (1 / 4) a' b' θ := by
    rcases le_abs'.1 h2 with h | h
    · simp only [windingShift, isMiddle.windingTurns_of_le _ _ h]
    · simp only [windingShift, isMiddle.windingTurns_of_ge _ _ h]
      rw [show (a : ℝ) + b = a' + b' by exact_mod_cast hab]
  rw [hr, hline, graphLevel, graphLevel, hr, hsh, sub_self]

end IsWindingBandLifts

end WindingFrame

end FloerAnalysis.Surgery
