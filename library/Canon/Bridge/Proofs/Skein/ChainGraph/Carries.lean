/-
The band graph of a chain carries the loops of the surface without a point.
-/
import Canon.Bridge.Proofs.Skein.ChainGraph.Exists
import Canon.Bridge.Proofs.Surface.DehnLickorish.ChainLoops
import Canon.Other.Proofs.Lemmas.Skein.BandModel.NetworkGraph
import Canon.Other.Proofs.Lemmas.Skein.Layers.AvoidingGraph
import Canon.Other.Proofs.Lemmas.Skein.Layers.BesideChart

/-!
# Loops along the band graph of a chain

On a closed surface of genus `g` the band graph of a plumbed chain of `2 g` curves carries the
loops of the surface without a point beside the first edge.

## Main results

* `Canon.Skein.ChainGraph.Plumbing.carriesLoops_avoiding`: the graph carries the loops.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff unitInterval
open Path.Homotopic.Quotient renaming mk → pathClass

namespace Canon.Skein.ChainGraph.Plumbing

open BandModel BandData

section Edge

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {o : ManifoldOrientation (𝓡 2) F} {n : ℕ} (P : Plumbing o n)

/-- The points of an edge continued to the middle points of its squares. -/
lemma edgePoint_eq (e : Fin P.graph.numEdges) {t : ℝ}
    (ht : t ∈ Icc (-1) (P.graph.length e + 1)) :
    P.graph.edgePoint e t = P.band (curveOf e) (P.startTime e + P.scale * (1 + t), 0) := by
  have hband : P.band (curveOf e) (P.startTime e + P.scale * (1 + t), 0) =
      P.graph.band e !₂[t, 0] := by
    show _ = P.band _ (stretch _ _ _ _)
    congr 1
    simp [stretch]
    ring
  have hL := P.isBandGraph.one_le_length e
  rw [hband, edgePoint]
  split_ifs with h0 h1
  · rw [P.band_start e (p := !₂[t, 0]) (by simpa using ht.1) (by simp; linarith) (by simp)]
    simp [outPort]
  · rfl
  · rw [P.band_end e (p := !₂[t, 0]) (by simp; linarith) (by simpa using ht.2) (by simp)]
    simp [inPort]

/-- The parameter at the time `s` of an edge run through at affine speed. -/
lemma edgePoint_affine (e : Fin P.graph.numEdges) (s : I) :
    P.graph.edgePoint e (-1 + (P.graph.length e + 2) * s) =
      P.band (curveOf e) (P.startTime e + s * (P.stopTime e - P.startTime e), 0) := by
  have hL := P.isBandGraph.one_le_length e
  rw [P.edgePoint_eq e ⟨by nlinarith [s.2.1], by nlinarith [s.2.2]⟩]
  congr 2
  show _ + P.scale * (1 + (-1 + ((P.stopTime e - P.startTime e) / P.scale - 2 + 2) * _)) = _
  have := P.scale_pos.ne'
  field_simp
  ring

/-- The first edge, along the first curve. -/
def firstEdge : Fin P.graph.numEdges := ⟨0, show 0 < 2 * n by have := P.one_le; omega⟩

/-- The point beside the first edge is on none of the middle lines. -/
lemma core_ne_sidePoint {i : ℕ} (hi : i ≤ n) (x : ℝ) :
    P.band i (x, 0) ≠ P.graph.sidePoint P.firstEdge (1 / 2) true := by
  set z : ℝ × ℝ := (P.time 0 + 3 / 2 * P.scale, P.scale / 8) with hz
  have hr : P.graph.sidePoint P.firstEdge (1 / 2) true = P.band 0 z := by
    show P.band (curveOf 0) (stretch _ _ _ _) = _
    simp [curveOf, stretch, startTime, firstEdge, hz, sideHeight]
    congr 2 <;> ring
  have hδ := P.scale_pos
  have hδ1 := P.scale_lt
  have hzs : z ∈ strip P.radius := by
    show |P.scale / 8| < _
    rw [abs_of_pos (by linarith)]
    have := P.radius_pos
    unfold scale
    linarith
  have hxs := mk_zero_mem_strip P.radius_pos x
  rw [hr]
  intro h
  rcases i with - | _ | i
  · have h2 := ((P.isBandOn 0 hi).injective_mod _ hxs _ hzs h).1
    simp only [hz] at h2
    linarith
  · obtain ⟨m, m', -, hp⟩ := P.overlap 0 hi _ hzs _ hxs h.symm
    have h1 := congrArg Prod.fst hp
    simp only [hz, sub_zero] at h1
    obtain rfl : m = 0 := int_eq_zero_of_abs_lt (abs_lt.2 ⟨by linarith, by linarith⟩)
    push_cast at h1
    linarith
  · exact disjoint_left.1 (P.apart 0 (i + 2) (by omega) hi) ⟨z, hzs, h.symm⟩ ⟨_, hxs, rfl⟩

end Edge

section Real

variable {X : Type*} [TopologicalSpace X]

/-- Two paths through one map of the line with the same ends are homotopic. -/
private lemma homotopic_of_real (f : C(ℝ, X)) {a b : X} {γ δ : Path a b} {x y : ℝ}
    (p q : Path x y) (hγ : ∀ t, γ t = f (p t)) (hδ : ∀ t, δ t = f (q t)) :
    γ.Homotopic δ := by
  obtain rfl : a = f x := by rw [← γ.source, hγ, p.source]
  obtain rfl : b = f y := by rw [← γ.target, hγ, p.target]
  rw [show γ = p.map f.continuous from Path.ext (funext hγ),
    show δ = q.map f.continuous from Path.ext (funext hδ)]
  exact ⟨⟨⟨⟨fun z => f ((1 - (z.1 : ℝ)) * p z.2 + (z.1 : ℝ) * q z.2), by fun_prop⟩,
    fun t => by simp, fun t => by simp⟩, fun s t ht => by
      rcases ht with rfl | rfl <;> simp <;> ring_nf⟩⟩

end Real

variable {S : ClosedOrientedManifold 2} [ConnectedSpace S.carrier] {g n : ℕ}
  (P : Plumbing S.orientation n)

/-- **The band graph of a chain carries the loops** of the closed surface without a point beside
its first edge. -/
theorem carriesLoops_avoiding (hn : n + 1 = 2 * g) (hS : homTwoCard S.carrier = 2 ^ (2 * g))
    {c : ℕ → SimpleClosedCurve (𝓡 2) S.carrier} (hc : IsTransverseChain c (2 * g))
    (hcore : ∀ i : Fin (n + 1), (P.core i).range = (c (i + 1)).range)
    (a : ({P.graph.sidePoint P.firstEdge (1 / 2) true}ᶜ : Set S.carrier)) :
    CarriesLoops (P.graph.avoiding a) (P.graph.src P.firstEdge) := by
  classical
  -- the chain of middle lines
  let c' : ℕ → SimpleClosedCurve (𝓡 2) S.carrier := fun i => P.core ⟨min (i - 1) n, by omega⟩
  have hr' : ∀ i, 1 ≤ i → i ≤ 2 * g → (c' i).range = (c i).range := fun i h1 h2 => by
    rw [hcore]
    congr 2
    show min (i - 1) n + 1 = i
    omega
  have hc' : IsTransverseChain c' (2 * g) :=
    ⟨fun i h1 h2 => (hc.isTransverse i h1 h2).of_range_eq (hr' i h1 (by omega))
      (hr' (i + 1) (by omega) h2),
    fun i h1 h2 => by rw [hr' i h1 (by omega), hr' _ (by omega) h2]; exact hc.ncard_inter i h1 h2,
    fun i j h1 h2 h3 => by
      rw [hr' i h1 (by omega), hr' j (by omega) h3]; exact hc.disjoint i j h1 h2 h3⟩
  have hq : P.graph.sidePoint P.firstEdge (1 / 2) true ∉ chainSupport c' (2 * g) := fun h => by
    obtain ⟨i, -, -, x, hx⟩ := mem_chainSupport.1 h
    exact P.core_ne_sidePoint (show min (i - 1) n ≤ n from min_le_right _ _) x hx
  -- the middle lines in the surface without the point
  let f : Fin (n + 1) → C(ℝ, ({P.graph.sidePoint P.firstEdge (1 / 2) true}ᶜ : Set S.carrier)) := fun i =>
    ⟨fun x => ⟨P.band i (x, 0), P.core_ne_sidePoint i.is_le x⟩,
      (P.core i).contMDiff_toFun.continuous.subtype_mk _⟩
  have hcv : ∀ v : Fin n, ((P.graph.avoiding a).center v : S.carrier) = P.band ((v : ℕ) + 1) (0, 0) := fun v => by
    have hv : P.graph.center v = P.band ((v : ℕ) + 1) (0, 0) := by
      show P.band _ (stretch _ _ _ _) = _
      simp [stretch]
    rw [val_avoiding_center, hv]
    rw [hv]
    exact P.core_ne_sidePoint (show (v : ℕ) + 1 ≤ n by omega) 0
  have hcv' : ∀ v : Fin n, ((P.graph.avoiding a).center v : S.carrier) = P.band v (P.time v, 0) := fun v => by
    rw [hcv, P.cross v v.isLt 0 0 (by simpa using P.radius_pos) (by simpa using P.radius_pos),
      sub_zero]
  have hedge : ∀ (e : Fin P.graph.numEdges) {v w : Fin n}, P.graph.src e = v →
      P.graph.tgt e = w → ∀ γ : Path ((P.graph.avoiding a).center v) ((P.graph.avoiding a).center w),
        (∀ s : I, (γ s : S.carrier) =
          P.band (curveOf e) (P.startTime e + s * (P.stopTime e - P.startTime e), 0)) →
        (P.graph.avoiding a).Follows γ := by
    rintro e v w rfl rfl γ hγ
    refine BandData.Follows.edge (G := P.graph.avoiding a) e γ fun s => Subtype.ext ?_
    have h := P.edgePoint_affine e s
    rw [hγ, val_avoiding_edgePoint, h]
    rw [h]
    exact P.core_ne_sidePoint (P.curveOf_le e) _
  have hconst : ∀ {v w : Fin n}, v = w → ∃ γ : Path ((P.graph.avoiding a).center v) ((P.graph.avoiding a).center w),
      (P.graph.avoiding a).Follows γ ∧ ∀ s, γ s = (P.graph.avoiding a).center v := by
    rintro v _ rfl
    exact ⟨Path.refl _, .refl _ (Path.Homotopic.refl _), fun _ => rfl⟩
  -- the pieces of the curves between the middle points of the squares
  have hA : ∀ k (hk : k + 1 < n), ∃ γ : Path ((P.graph.avoiding a).center ⟨k, show k < n by omega⟩) ((P.graph.avoiding a).center ⟨k + 1, hk⟩),
      (P.graph.avoiding a).Follows γ ∧ ∀ s : I, (γ s : S.carrier) = P.band (k + 1) (s * P.time (k + 1), 0) := by
    intro k hk
    let γ : Path ((P.graph.avoiding a).center ⟨k, show k < n by omega⟩) ((P.graph.avoiding a).center ⟨k + 1, hk⟩) :=
      { toFun := fun s => f ⟨k + 1, by omega⟩ (s * P.time (k + 1))
        continuous_toFun := (f ⟨k + 1, by omega⟩).continuous.comp (by fun_prop)
        source' := Subtype.ext (by
          rw [hcv]
          show P.band (k + 1) (((0 : I) : ℝ) * _, 0) = _
          simp)
        target' := Subtype.ext (by
          rw [hcv']
          show P.band (k + 1) (((1 : I) : ℝ) * _, 0) = _
          simp) }
    refine ⟨γ, hedge ⟨2 * k + 1, show 2 * k + 1 < 2 * n by omega⟩ (Fin.ext ?_) (Fin.ext ?_) γ
      fun s => ?_, fun s => rfl⟩
    · show (2 * k + 1) / 2 = k
      omega
    · show (if (2 * k + 1) % 2 = 1 then min ((2 * k + 1 + 1) / 2) (n - 1) else (2 * k + 1) / 2 - 1) =
        k + 1
      rw [if_pos (by omega)]
      omega
    · show P.band (k + 1) _ = P.band (curveOf (2 * k + 1)) (P.startTime (2 * k + 1) +
        s * (P.stopTime (2 * k + 1) - P.startTime (2 * k + 1)), 0)
      simp only [curveOf, startTime, stopTime]
      rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega, if_pos (by omega), if_pos (by omega),
        if_pos hk]
      ring_nf
  have hB : ∀ k (hk : k + 1 < n), ∃ γ : Path ((P.graph.avoiding a).center ⟨k + 1, hk⟩) ((P.graph.avoiding a).center ⟨k, show k < n by omega⟩),
      (P.graph.avoiding a).Follows γ ∧ ∀ s : I, (γ s : S.carrier) =
        P.band (k + 1) (P.time (k + 1) + s * (1 - P.time (k + 1)), 0) := by
    intro k hk
    let γ : Path ((P.graph.avoiding a).center ⟨k + 1, hk⟩) ((P.graph.avoiding a).center ⟨k, show k < n by omega⟩) :=
      { toFun := fun s => f ⟨k + 1, by omega⟩ (P.time (k + 1) + s * (1 - P.time (k + 1)))
        continuous_toFun := (f ⟨k + 1, by omega⟩).continuous.comp (by fun_prop)
        source' := Subtype.ext (by
          rw [hcv']
          show P.band (k + 1) (_ + ((0 : I) : ℝ) * _, 0) = _
          simp)
        target' := Subtype.ext (by
          rw [hcv]
          show P.band (k + 1) (_ + ((1 : I) : ℝ) * _, 0) = _
          simpa using (P.isBandOn (k + 1) hk.le).periodic 0 0) }
    refine ⟨γ, hedge ⟨2 * k + 2, show 2 * k + 2 < 2 * n by omega⟩ (Fin.ext ?_) (Fin.ext ?_) γ
      fun s => ?_, fun s => rfl⟩
    · show (2 * k + 2) / 2 = k + 1
      omega
    · show (if (2 * k + 2) % 2 = 1 then min ((2 * k + 2 + 1) / 2) (n - 1) else (2 * k + 2) / 2 - 1) = k
      rw [if_neg (by omega)]
      omega
    · show P.band (k + 1) _ = P.band (curveOf (2 * k + 2)) (P.startTime (2 * k + 2) +
        s * (P.stopTime (2 * k + 2) - P.startTime (2 * k + 2)), 0)
      simp only [curveOf, startTime, stopTime]
      rw [show (2 * k + 2 + 1) / 2 = k + 1 by omega, if_neg (by omega), if_neg (by omega),
        if_neg (by omega), show (2 * k + 2) / 2 = k + 1 by omega]
  -- ties from the first square
  set v₀ : Fin n := P.graph.src P.firstEdge
  have hties : ∀ v : Fin n, ∃ γ : Path ((P.graph.avoiding a).center v₀) ((P.graph.avoiding a).center v), (P.graph.avoiding a).Follows γ := by
    rintro ⟨k, hk⟩
    induction k with
    | zero => exact let ⟨γ, hγ, _⟩ := hconst (Fin.ext (Nat.zero_div 2) : v₀ = ⟨0, hk⟩); ⟨γ, hγ⟩
    | succ k ih =>
      obtain ⟨γ, hγ⟩ := ih (by omega)
      obtain ⟨δ, hδ, -⟩ := hA k hk
      exact ⟨γ.trans δ, .trans hγ hδ (Path.Homotopic.refl _)⟩
  choose τ hτ using hties
  -- the subgroup of the loops that follow the edges
  let H : Subgroup (FundamentalGroup ({P.graph.sidePoint P.firstEdge (1 / 2) true}ᶜ : Set S.carrier) ((P.graph.avoiding a).center v₀)) :=
    { carrier := {x | ∃ γ : Path ((P.graph.avoiding a).center v₀) ((P.graph.avoiding a).center v₀),
        (P.graph.avoiding a).Follows γ ∧ FundamentalGroup.fromPath (pathClass γ) = x}
      mul_mem' := by
        rintro _ _ ⟨γ, hγ, rfl⟩ ⟨δ, hδ, rfl⟩
        exact ⟨δ.trans γ, .trans hδ hγ (Path.Homotopic.refl _), rfl⟩
      one_mem' := ⟨Path.refl _, .refl _ (Path.Homotopic.refl _), rfl⟩
      inv_mem' := by
        rintro _ ⟨γ, hγ, rfl⟩
        exact ⟨γ.symm, .symm hγ, rfl⟩ }
  let vtx : ℕ → Fin n := fun i => ⟨min (i - 2) (n - 1), by omega⟩
  let base : ℕ → ℝ := fun i => if i = 1 then P.time 0 else 0
  have hloop : ∀ i, 1 ≤ i → i ≤ 2 * g → ∀ ℓ : Path ((P.graph.avoiding a).center (vtx i)) ((P.graph.avoiding a).center (vtx i)),
      (∀ t : I, (ℓ t : S.carrier) = P.band (i - 1) (base i + t, 0)) → (P.graph.avoiding a).Follows ℓ := by
    intro i h1 h2 ℓ hℓ
    rcases i with - | _ | k
    · omega
    · refine hedge P.firstEdge (Fin.ext ?_) (Fin.ext ?_) ℓ fun s => ?_
      · simp [graph, firstEdge, vtx]
      · simp [graph, firstEdge, vtx]
      · refine (hℓ s).trans ?_
        simp [base, curveOf, startTime, stopTime, firstEdge]
    · by_cases hk : k + 1 < n
      · obtain ⟨α, hα, hαv⟩ := hA k hk
        obtain ⟨β, hβ, hβv⟩ := hB k hk
        have hv : vtx (k + 1 + 1) = ⟨k, by omega⟩ := Fin.ext (by simp [vtx]; omega)
        revert ℓ
        rw [hv]
        intro ℓ hℓ
        refine .trans hα hβ (homotopic_of_real (f ⟨k + 1, by omega⟩)
          (⟨⟨fun t => (t : ℝ), by fun_prop⟩, rfl, rfl⟩ : Path (0 : ℝ) 1)
          ((⟨⟨fun s => (s : ℝ) * P.time (k + 1), by fun_prop⟩, by simp, by simp⟩ :
              Path (0 : ℝ) (P.time (k + 1))).trans
            (⟨⟨fun s => P.time (k + 1) + (s : ℝ) * (1 - P.time (k + 1)), by fun_prop⟩, by simp,
              by simp⟩ : Path (P.time (k + 1)) (1 : ℝ)))
          (fun t => Subtype.ext (by
            show (ℓ t : S.carrier) = P.band (k + 1) ((t : ℝ), 0)
            simp [hℓ, base])) fun t => Subtype.ext ?_)
        rw [Path.trans_apply, Path.trans_apply]
        split_ifs
        · exact hαv _
        · exact hβv _
      · refine hedge ⟨2 * k + 1, show 2 * k + 1 < 2 * n by omega⟩ (Fin.ext ?_) (Fin.ext ?_) ℓ
          fun s => ?_
        · show (2 * k + 1) / 2 = min (k + 1 + 1 - 2) (n - 1)
          omega
        · show (if (2 * k + 1) % 2 = 1 then min ((2 * k + 1 + 1) / 2) (n - 1)
            else (2 * k + 1) / 2 - 1) = min (k + 1 + 1 - 2) (n - 1)
          rw [if_pos (by omega)]
          omega
        · show _ = P.band (curveOf (2 * k + 1)) (P.startTime (2 * k + 1) +
            s * (P.stopTime (2 * k + 1) - P.startTime (2 * k + 1)), 0)
          simp only [hℓ, base, curveOf, startTime, stopTime]
          rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega, if_neg (show ¬k + 1 + 1 = 1 by omega),
            if_pos (show (2 * k + 1) % 2 = 1 by omega), if_pos (show (2 * k + 1) % 2 = 1 by omega),
            if_neg hk, show k + 1 + 1 - 1 = k + 1 by omega]
          ring_nf
  have htop : H = ⊤ := by
    refine hc'.eq_top_of_ties (by omega) hS hq H (fun i => (P.graph.avoiding a).center (vtx i)) (fun i => τ (vtx i)) base
      (fun i h1 h2 => ?_) (fun i h1 h2 ℓ hℓ => ?_) fun i h1 h2 => ?_
    · show ((P.graph.avoiding a).center (vtx i) : S.carrier) = P.band (min (i - 1) n) (base i, 0)
      rw [show min (i - 1) n = i - 1 by omega]
      rcases i with - | _ | k
      · omega
      · rw [hcv']; simp [vtx, base]
      · rw [hcv]
        simp only [base, vtx]
        rw [if_neg (by omega)]
        congr 1
        omega
    · refine ⟨((τ (vtx i)).trans ℓ).trans (τ (vtx i)).symm,
        .trans (.trans (hτ _) (hloop i h1 h2 ℓ fun t => ?_) (Path.Homotopic.refl _))
          (.symm (hτ _)) (Path.Homotopic.refl _), rfl⟩
      rw [hℓ]
      show P.band (min (i - 1) n) _ = _
      rw [show min (i - 1) n = i - 1 by omega]
    · have hz : ((P.graph.avoiding a).center (vtx (i + 1)) : S.carrier) ∈ (c' (i + 1)).range := by
        refine ⟨0, ?_⟩
        show P.band (min (i + 1 - 1) n) (0, 0) = _
        rw [hcv]
        congr 1
        simp [vtx]
        omega
      obtain ⟨α, hαF, hα⟩ : ∃ α : Path ((P.graph.avoiding a).center (vtx i)) ((P.graph.avoiding a).center (vtx (i + 1))),
          (P.graph.avoiding a).Follows α ∧ ∀ t, (α t : S.carrier) ∈ (c' i).range := by
        rcases i with - | _ | k
        · omega
        · obtain ⟨α, hαF, hαc⟩ := hconst (Fin.ext rfl : vtx 1 = vtx 2)
          refine ⟨α, hαF, fun t => ⟨P.time 0, ?_⟩⟩
          show P.band (min (1 - 1) n) (P.time 0, 0) = _
          rw [hαc, hcv']
          simp [vtx]
        · have hk : k + 1 < n := by omega
          rw [show vtx (k + 1 + 1) = ⟨k, by omega⟩ from Fin.ext (by simp [vtx]; omega),
            show vtx (k + 1 + 1 + 1) = ⟨k + 1, hk⟩ from Fin.ext (by simp [vtx]; omega)]
          obtain ⟨α, hαF, hαv⟩ := hA k hk
          refine ⟨α, hαF, fun t => ⟨(t : ℝ) * P.time (k + 1), ?_⟩⟩
          show P.band (min (k + 1 + 1 - 1) n) _ = _
          rw [show min (k + 1 + 1 - 1) n = k + 1 by omega, hαv]
      refine ⟨_, α, Path.refl _, hα, fun _ => hz, ⟨(((τ (vtx i)).trans α).trans
        (Path.refl _).symm).trans (τ (vtx (i + 1))).symm,
          .trans (.trans (.trans (hτ _) hαF (Path.Homotopic.refl _))
            (.symm (.refl _ (Path.Homotopic.refl _))) (Path.Homotopic.refl _))
            (.symm (hτ _)) (Path.Homotopic.refl _), rfl⟩⟩
  intro γ
  obtain ⟨δ, hδ, hδγ⟩ : FundamentalGroup.fromPath (pathClass γ) ∈ H := htop ▸ Subgroup.mem_top _
  exact hδ.of_homotopic (Path.Homotopic.Quotient.exact hδγ.symm)

end Canon.Skein.ChainGraph.Plumbing
