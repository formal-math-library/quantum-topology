/-
Representatives that agree on the triangle.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.DeterminantSigns
import Canon.Lemmas.FloerApplications.Signs.Triangle.Corner.CornerStill

/-!
# Representatives that agree on the triangle

The operators, classes and orientations see only the triangle: representatives that agree there
have one operator, lie over the same classes and give a border without unknowns that sees only
the triangle one sign.  What is flat or stands still at the middle vertex is so for every
representative that agrees near that vertex.

## Main results

* `FarFloer.Signs.isCornerFlat_congr`, `FarFloer.Signs.cornerStill_congr`: the middle vertex.
* `FarFloer.Signs.isOverTriangle_congr_triangle`: classes.
* `FarFloer.Signs.sign_congr_triangle`: orientations.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer FloerAnalysis
open FarFloer.ContactIndependence (frameStructure triangleOperator cornerRep cornerPoint
  IsOverTriangle TriangleDeterminantOrientation triangleSections triangleTargets triangleForms)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {r r' : StripRep d X} {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {y : X} {N : ℝ} {p : ℝ × ℝ}

/-- Flatness at the middle vertex passes to a representative that agrees there. -/
theorem isCornerFlat_congr (h : IsCornerFlat r K y N)
    (ha : ∀ q ∈ cornerZone N, AgreeAt r' r q q) : IsCornerFlat r' K y N := by
  have hL : ∀ q ∈ cornerZone N, levelPoint N (cornerCoord q).1 ∈ cornerZone N := fun q hq =>
    (levelPoint_mem h.one_le (cornerCoord_fst_mem hq.1)).1
  refine ⟨h.one_le, fun q hq => (ha q hq).1.trans (h.map_eq q hq), fun q hq => ?_,
    fun q hq w => ?_, fun q hq w => ?_, h.contDiffOn_lead.congr fun q hq => ?_⟩
  · rw [(ha q hq).2.1, (ha _ (hL q hq)).2.1, h.frame_eq q hq]
  · have hev : r'.frame =ᶠ[𝓝[HeegaardFloer.strip] q] r.frame :=
      mem_of_superset (cornerZone_mem_nhdsWithin hq) fun a ha' => (ha a ha').2.1
    rw [hev.fderivWithin_eq (ha q hq).2.1, (ha q hq).2.1, (ha q hq).2.2.2]
    exact h.potential_eq q hq w
  · rw [frameStructure_eq_of_agreeAt (ha q hq)]
    exact h.sq q hq w
  · exact frameStructure_eq_of_agreeAt (ha q hq)

/-- The representative that stands still sees only the point and the zone. -/
theorem cornerStill_congr (hN : 1 ≤ N) (ha : ∀ q ∈ cornerZone N, AgreeAt r' r q q)
    (hp : AgreeAt r' r p p) : AgreeAt (cornerStill r' K N) (cornerStill r K N) p p := by
  by_cases hz : p ∈ cornerZone N
  · have hL : ∀ a ∈ cornerZone N, levelPoint N (mixedAbscissa N a) ∈ cornerZone N := fun a ha' =>
      (levelPoint_mem hN (mixedAbscissa_mem hN ha')).1
    obtain ⟨-, hF, hC, -⟩ := ha _ (hL p hz)
    refine ⟨hp.1, by rw [frame_cornerStill hz, frame_cornerStill hz, hF],
      ((if_pos hz).trans hC).trans (if_pos hz).symm, ?_⟩
    rw [show (cornerStill r' K N).potential p = _ from if_pos hz,
      show (cornerStill r K N).potential p = _ from if_pos hz, hC]
    have hev : (fun a => r'.frame (levelPoint N (mixedAbscissa N a)))
        =ᶠ[𝓝[HeegaardFloer.strip] p] fun a => r.frame (levelPoint N (mixedAbscissa N a)) :=
      mem_of_superset (cornerZone_mem_nhdsWithin hz) fun a ha' => (ha _ (hL a ha')).2.1
    rw [hev.fderivWithin_eq hF]
    have key : ∀ a b : X, a = b → ∀ F G : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
        G + (show (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) from K (stripPoint p) a).comp F =
          G + (show (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) from K (stripPoint p) b).comp F := by
      rintro a _ rfl F G
      rfl
    exact congrArg _ (key _ _ hp.1 _ _)
  · obtain ⟨a₁, a₂, a₃, a₄⟩ := cornerStill_of_notMem (r := r') (K := K) hz
    obtain ⟨b₁, b₂, b₃, b₄⟩ := cornerStill_of_notMem (r := r) (K := K) hz
    exact ⟨hp.1, (a₂.trans hp.2.1).trans b₂.symm, (a₃.trans hp.2.2.1).trans b₃.symm,
      (a₄.trans hp.2.2.2).trans b₄.symm⟩

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- Representatives that agree on the triangle have one operator. -/
theorem triangleOperator_congr_rep
    (ha : ∀ q ∈ ContactIndependence.triangleStrip, AgreeAt r' r q q) :
    triangleOperator r' K = triangleOperator r K := by
  funext ξ p
  by_cases hp : p ∈ ContactIndependence.triangleStrip
  · simp only [triangleOperator, if_pos hp, frameStructure_eq_of_agreeAt (ha p hp),
      (ha p hp).2.2.2]
  · simp only [triangleOperator, if_neg hp]

/-- A representative that agrees on the triangle with one over a class lies over that class. -/
theorem isOverTriangle_congr_triangle {x v : X} {ψ : TriangleClass Tα Tβ Tγ x y v}
    (hr : IsOverTriangle r K ψ) (ha : ∀ q ∈ ContactIndependence.triangleStrip, AgreeAt r' r q q) :
    IsOverTriangle r' K ψ := by
  obtain ⟨⟨u, hu, hψ, hmap⟩, hinv, hsm, hpot, hedge, hx, hv, hy⟩ := hr
  have hmem : ∀ (σ : ℤˣ) (q : ℝ × ℝ), q ∈ HeegaardFloer.strip → 1 ≤ ((σ : ℤ) : ℝ) * q.2 →
      q ∈ ContactIndependence.triangleStrip := fun σ q hq h1 => ⟨hq, fun h => by
    rw [mem_singleton_iff.1 h] at h1
    simp at h1
    linarith⟩
  refine ⟨⟨u, hu, hψ, fun p hp => (ha p hp).1.trans (hmap p hp)⟩, fun p hp => ?_,
    hsm.congr fun a hp => ?_, hpot.congr fun p hp => (ha p hp).2.2.2, fun t => ?_,
    Continuation.hasEnd_congr_late hx (T₀ := 1) fun q hq hqT =>
      ⟨(ha q (hmem _ q hq hqT)).1, (ha q (hmem _ q hq hqT)).2.1,
        (ha q (hmem _ q hq hqT)).2.2.2⟩,
    Continuation.hasEnd_congr_late hv (T₀ := 1) fun q hq hqT =>
      ⟨(ha q (hmem _ q hq hqT)).1, (ha q (hmem _ q hq hqT)).2.1,
        (ha q (hmem _ q hq hqT)).2.2.2⟩,
    Continuation.hasEnd_congr_late hy (T₀ := 2) fun q hq hqT => ?_⟩
  · rw [(ha p hp).2.1, (ha p hp).2.2.1]
    exact hinv p hp
  · obtain ⟨h₁, h₂, -, -⟩ := ha a.1 hp.1
    show (⟨_, _⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X) = _
    rw [h₁, h₂]
  · have hm1 : ((1 : ℝ), t) ∈ ContactIndependence.triangleStrip :=
      ⟨⟨right_mem_Icc.2 zero_le_one, mem_univ _⟩, fun e => by simp [Prod.ext_iff] at e⟩
    have hm0 : t ≠ 0 → ((0 : ℝ), t) ∈ ContactIndependence.triangleStrip := fun ht =>
      ⟨⟨left_mem_Icc.2 zero_le_one, mem_univ _⟩, fun e => ht (congrArg Prod.snd e)⟩
    obtain ⟨h1, h0, h0'⟩ := hedge t
    exact ⟨by rw [(ha _ hm1).1, (ha _ hm1).2.1]; exact h1,
      fun ht => by rw [(ha _ (hm0 ht.ne)).1, (ha _ (hm0 ht.ne)).2.1]; exact h0 ht,
      fun ht => by rw [(ha _ (hm0 ht.ne')).1, (ha _ (hm0 ht.ne')).2.1]; exact h0' ht⟩
  · have hp : cornerPoint q ∈ ContactIndependence.triangleStrip :=
      (cornerPoint_mem_of_endRegion ⟨hq,
        show (1 : ℝ) < (((-1 : ℤˣ) : ℤ) : ℝ) * q.2 by linarith⟩).1
    refine ⟨(ha _ hp).1, (ha _ hp).2.1, ?_⟩
    show (ContactIndependence.scaleBy _ (frameStructure r' K (cornerPoint q))).comp
        (r'.potential (cornerPoint q)) =
      (ContactIndependence.scaleBy _ (frameStructure r K (cornerPoint q))).comp
        (r.potential (cornerPoint q))
    rw [frameStructure_eq_of_agreeAt (ha _ hp), (ha _ hp).2.2.2]

/-- **Orientations see only the triangle.** -/
theorem sign_congr_triangle {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)}
    (o : TriangleDeterminantOrientation Tα Tβ Tγ 𝒦) {x : ↥(Tα ∩ Tβ)} {y : ↥(Tβ ∩ Tγ)}
    {v : ↥(Tα ∩ Tγ)} {ψ : TriangleClass Tα Tβ Tγ (x : X) y v} (hK : K ∈ 𝒦)
    (hr : IsOverTriangle r K ψ) (ha : ∀ q ∈ ContactIndependence.triangleStrip, AgreeAt r' r q q)
    {b : StripBorder d} (hm : b.m = 0)
    (hQ : ∀ ξ ξ' : ℝ × ℝ → Fin d → ℂ, EqOn ξ ξ' ContactIndependence.triangleStrip →
      b.Q ξ = b.Q ξ')
    (hb : b.IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d)
      (triangleForms d)) :
    o.sign ψ K r' b = o.sign ψ K r b := by
  have hid : ∀ (ξ : ℝ × ℝ → Fin d → ℂ), ∀ p ∈ ContactIndependence.triangleStrip,
      r.reframe r' 0 ξ p = ξ p ∧ r'.reframe r 0 ξ p = ξ p := fun ξ p hp => by
    simp only [StripRep.reframe, sub_zero, (ha p hp).2.1, (ha p hp).2.2.1, and_self]
    exact DFunLike.congr_fun (hr.2.1 p hp).2 (ξ p)
  have e : b.transport (r.reframe r' 0) (r'.reframe r 0) = b := by
    obtain ⟨m, n, φ, Q, M⟩ := b
    obtain rfl : m = 0 := hm
    show (⟨0, n, _, fun u => Q (r'.reframe r 0 u), M⟩ : StripBorder d) = _
    rw [show (fun j : Fin 0 => r.reframe r' 0 (φ j)) = φ from funext fun j => j.elim0,
      show (fun u => Q (r'.reframe r 0 u)) = Q from
        funext fun u => hQ _ _ fun q hq => (hid u q hq).2]
  have key := o.sign_reframe ψ K r r' b hK hr (isOverTriangle_congr_triangle hr ha)
    (fun p hp => (ha p hp).1) (fun ξ _ p hp => ?_) hb
    (by rwa [e, triangleOperator_congr_rep ha])
  · rwa [e] at key
  · have hT : ∀ᶠ a in 𝓝 p, a ∈ ContactIndependence.triangleStrip :=
      mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hp) fun a ha' =>
        ContactIndependence.mem_triangleStrip_of_mem_interior ha'
    rw [(hid _ p (hT.self_of_nhds)).1, triangleOperator_congr_rep ha]
    exact ContactIndependence.triangleOperator_congr r K (hT.mono fun a ha' => (hid ξ a ha').1)

end FarFloer.Signs

end
