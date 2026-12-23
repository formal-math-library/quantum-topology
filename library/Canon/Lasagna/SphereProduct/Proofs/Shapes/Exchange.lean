/-
The braid that exchanges two new pairs absorbed by the two born annuli.
-/
import Canon.Lasagna.SphereProduct.Proofs.Shapes.BornShift
import Canon.Lasagna.SphereProduct.Proofs.Shapes.LayerDiagrams

/-!
# The exchange of two born annuli

Two annuli are born one after the other along a component, the second around the first.  Shifting
the radius lets the outer one be born first; then the motion of the disc that exchanges the two
arcs, switched off towards the unit sphere, carries the annuli to those in the first order,
followed by a braid that exchanges the two new pairs.  So the map of the two annuli followed by
this braid is their map.

## Main results

* `Lasagna.Theory.exists_exchange`: the absorbed braid.
-/

open scoped Manifold ContDiff Topology
open Metric Set Filter

noncomputable section

namespace Lasagna

universe v w

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {m : ℕ} {k : (Fin m → ℕ) × (Fin m → ℕ)} {i : Fin m} {R : Type w} [CommRing R] {N : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} {T : Knot.Tube L}

/-- Which of two born annuli is born first does not change the map. -/
theorem Theory.totalMap_pairs_shift (A : Theory.{v} R N) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 4)
    (D D' : Diagram (fun _ : Unit => cable T k) (cable T (addPair (addPair k i) i)))
    (hb : ∀ x, (D.ball ()).toFun x = (1 / 8 : ℝ) • x)
    (hb' : ∀ x, (D'.ball ()).toFun x = (1 / 8 : ℝ) • x)
    (hD : D.surface.HasShape T (Shape.pairsShape k i ε (1 / 8) (1 / 2) 1))
    (hD' : D'.surface.HasShape T (Shape.pairsShape k i ε (1 / 8) (1 / 2) (1 / 4))) :
    A.totalMap D' = A.totalMap D := by
  have hC : IsClosed (bornArc k i '' Icc 0 1 ∪ oldPlaces k i) :=
    (isCompact_Icc.image (contDiff_bornArc k i).continuous).isClosed.union
      ((Set.toFinite _).image _).isClosed
  refine A.totalMap_eq_of_bornShift D D' (by norm_num) hε hε' (by norm_num) (by norm_num) hb hb'
    hD hD' hC ?_ ?_ ?_
  · rintro t ht (⟨u, hu, e⟩ | ⟨a, ha, e⟩)
    exacts [bornArc_ne_outer k i hu ht e, (bornArc_ne_point k i ha ht).2 e.symm]
  · rintro p v (⟨a, ρ, -, s, -, e⟩ | ⟨u, -, s, -, e⟩) <;>
      simp only [Prod.mk.injEq] at e <;> obtain ⟨ha, rfl, -⟩ := e
    exacts [.inr ⟨a, ha.symm, rfl⟩, .inl ⟨_, Shape.bornTime_mem hε hε' _, rfl⟩]
  · rintro l p v (h | h)
    · exact Shape.strands_pos_and_re (fun ρ hρ => by linarith [hρ.1]) h
    · exact Shape.bornShape_pos_and_re hε hε' (by norm_num) h

/-- **The exchange of the new pairs is absorbed.**  For two annuli born along a component, the
second around the first, a braid that exchanges the two new pairs of strands, keeping the others,
does not change the map. -/
theorem Theory.exists_exchange (A : Theory.{v} R N) {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) (1 / 4))
    (D : Diagram (fun _ : Unit => cable T k) (cable T (addPair (addPair k i) i)))
    (hb : ∀ x, (D.ball ()).toFun x = (1 / 4 : ℝ) • x)
    (hD : D.surface.HasShape T (Shape.strands k (Shape.constPath k) (Icc (1 / 4) 1) ∪
      Shape.bornShape k i ε (1 / 2) ∪ Shape.bornShape (addPair k i) i ε 1)) :
    ∃ (b : CableBraid (addPair (addPair k i) i))
      (E : Diagram (fun _ : Unit => cable T (addPair (addPair k i) i))
        (cable T (addPair (addPair k i) i))), E.IsBraid T b ∧
      ((b.perm.onStrands (Strand.old i (Strand.newPos k i)) =
          Strand.newPos (addPair k i) i ∧
        b.perm.onStrands (Strand.newPos (addPair k i) i) =
          Strand.old i (Strand.newPos k i)) ∧
      (b.perm.onStrands (Strand.old i (Strand.newNeg k i)) =
          Strand.newNeg (addPair k i) i ∧
        b.perm.onStrands (Strand.newNeg (addPair k i) i) =
          Strand.old i (Strand.newNeg k i)) ∧
      ∀ a : Strand k, b.perm.onStrands (Strand.old i (Strand.old i a)) =
        Strand.old i (Strand.old i a)) ∧
      A.totalMap E ∘ₗ A.totalMap D = A.totalMap D := by
  obtain ⟨hε0, hε'⟩ := hε
  have h8 : (1 / 8 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hh : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  -- the annuli over the ball of radius `1/8`, and in the other order
  obtain ⟨κ, _, comp, curve, hP, hPs⟩ := Shape.exists_pairsProfile (k := k) (i := i) hε0 hε'
    (c := 1 / 2) (c' := 1) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, le_rfl⟩
  obtain ⟨X₀, hX₀b, hX₀⟩ := hP.exists_diagram T h8
  rw [hPs] at hX₀
  obtain ⟨κ', _, comp', curve', hQ, hQs⟩ := Shape.exists_pairsProfile (k := k) (i := i) hε0 hε'
    (c := 1 / 2) (c' := 1 / 4) ⟨by norm_num, by norm_num⟩ ⟨le_rfl, by norm_num⟩
  obtain ⟨Y, hYb, hY⟩ := hQ.exists_diagram T h8
  rw [hQs] at hY
  obtain ⟨L₀, hL₀b, hrad, hL₀⟩ := exists_radial_hasShape T k hh
  have hconst : ∀ {a b c : ℝ}, 0 < c →
      Shape.scale c (Shape.strands k (Shape.constPath k) (Icc a b)) =
        Shape.strands k (Shape.constPath k) (Icc (c * a) (c * b)) := fun {a b c} hc => by
    rw [Shape.scale_strands hc (Shape.constPath k) _ fun _ => differentiable_const _,
      image_mul_left_Icc' hc]
    rfl
  have hXD : A.totalMap X₀ = A.totalMap D := by
    rw [A.totalMap_comp L₀ D X₀ hL₀b hb (fun x => by rw [hX₀b]; norm_num) hL₀ hD hX₀ ?_,
      A.totalMap_of_isRadial L₀ hrad, LinearMap.comp_id]
    rw [hconst (by norm_num), Shape.pairsShape,
      ← Icc_union_Icc_eq_Icc (b := (1 / 4 : ℝ)) (show (1 / 8 : ℝ) ≤ 1 / 4 by norm_num)
        (show (1 / 4 : ℝ) ≤ 1 by norm_num), Shape.strands_union,
      show (1 / 4 : ℝ) * (1 / 2) = 1 / 8 by norm_num, mul_one]
    ext q
    simp only [mem_union]
    tauto
  have hYX : A.totalMap Y = A.totalMap X₀ :=
    A.totalMap_pairs_shift hε0 hε' X₀ Y hX₀b hYb hX₀ hY
  -- the motion and its braid
  obtain ⟨Ψ, hΨ, hΨr, hΨold, hΨswap, hΨball, hΨre⟩ := Shape.exists_braidMotion k i
  let F : Fin m → ℝ → ℝ × ℂ → ℝ × ℂ := fun j => if j = i then Ψ else fun _ p => p
  have hF : ∀ j, Manifold.IsSupportedFamily (Ioo (1 / 8 : ℝ) 1 ×ˢ univ) (F j) := fun j => by
    by_cases hj : j = i
    · simpa [F, hj] using hΨ
    · simpa [F, hj] using Manifold.IsSupportedFamily.refl _
  have hFr : ∀ j τ q, (F j τ q).1 = q.1 := fun j τ q => by
    by_cases hj : j = i <;> simp [F, hj, hΨr]
  have hFd : ∀ j τ, Differentiable ℝ (F j τ) := fun j τ =>
    ((hF j).contDiff τ).differentiable (by simp)
  have hFi : F i 1 = Ψ 1 := by simp [F]
  have hFold : ∀ (a : Strand k) ρ, F a.1 1 =ᶠ[𝓝 (ρ, a.point)] id := fun a ρ => by
    by_cases ha : a.1 = i
    · simpa [F, ha] using hΨold a ha 1 ρ
    · exact Eventually.of_forall fun q => by simp [F, ha]
  obtain ⟨⟨hσP, hσP'⟩, ⟨hσN, hσN'⟩, hσold⟩ := pairExchange_spec k i
  set σ := pairExchange k i
  let γ : Strand (addPair (addPair k i) i) → ℝ → ℂ := fun a ρ =>
    (F a.1 1 (ρ, (σ.onStrands a).point)).2
  have hγ : ∀ a, ContDiff ℝ ∞ (γ a) := fun a =>
    (((hF a.1).contDiff 1).comp (contDiff_id.prodMk contDiff_const)).snd
  have hpair : ∀ a ρ, F a.1 1 (ρ, (σ.onStrands a).point) = (ρ, γ a ρ) := fun a ρ =>
    Prod.ext (hFr _ _ _) rfl
  have hγ1 : ∀ a, γ a 1 = (σ.onStrands a).point := fun a => by
    simp only [γ]
    rw [(hF a.1).eq_of_notMem 1 fun h => lt_irrefl (1 : ℝ) h.1.2]
  have hop : ∀ a : Strand k, (Strand.old i (Strand.old i a)).point = a.point ∧
      (Strand.old i (Strand.old i a)).1 = a.1 := fun a =>
    ⟨((Strand.old_spec _ i _).2.1).trans (Strand.old_spec k i a).2.1,
      ((Strand.old_spec _ i _).1).trans (Strand.old_spec k i a).1⟩
  have hγold : (fun a => γ (Strand.old i (Strand.old i a))) =
      Shape.constPath k := funext fun a => funext fun ρ => by
    show (F _ 1 (ρ, (σ.onStrands _).point)).2 = a.point
    rw [hσold, (hop a).1, (hop a).2, (hFold a ρ).self_of_nhds]
    rfl
  have hswap : ∀ t ∈ Icc (0 : ℝ) 1,
      (F i 1 ((1 / 2 : ℝ), bornArc k i t)).2 = bornArc (addPair k i) i t ∧
      (F i 1 ((1 / 2 : ℝ), bornArc (addPair k i) i t)).2 = bornArc k i t := fun t ht => by
    obtain ⟨h1, h2⟩ := hΨswap t ht (1 / 2) ⟨by norm_num, le_rfl⟩
    exact ⟨by rw [hFi, h1], by rw [hFi, h2]⟩
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨k0, k1⟩ := bornArc_ends k i
  obtain ⟨k0', k1'⟩ := bornArc_ends (addPair k i) i
  have hγ0 : ∀ a, γ a (1 / 2) = a.point := fun a => by
    rcases Strand.old_old_or_new k i a with ⟨b, rfl⟩ | rfl | rfl | rfl | rfl
    · exact (congrFun (congrFun hγold b) (1 / 2)).trans (hop b).1.symm
    · show (F i 1 _).2 = _
      rw [hσP, (Strand.old_spec _ i _).2.1, ← k0', ← k0, (hswap 0 i0).2]
    · show (F i 1 _).2 = _
      rw [hσN, (Strand.old_spec _ i _).2.1, ← k1', ← k1, (hswap 1 i1).2]
    · show (F i 1 _).2 = _
      rw [hσP', (Strand.old_spec _ i _).2.1, ← k0', ← k0, (hswap 0 i0).1]
    · show (F i 1 _).2 = _
      rw [hσN', (Strand.old_spec _ i _).2.1, ← k1', ← k1, (hswap 1 i1).1]
  have hγinj : ∀ a b, ∀ ρ : ℝ, a.1 = b.1 → γ a ρ = γ b ρ → a = b := fun a b ρ hab h => by
    have e : F a.1 1 (ρ, (σ.onStrands a).point) = F a.1 1 (ρ, (σ.onStrands b).point) := by
      rw [hpair a ρ, h, ← hpair b ρ, hab]
    exact σ.onStrands.injective (Strand.point_injective
      (((σ.onStrands_keeps a).1.trans hab).trans (σ.onStrands_keeps b).1.symm)
      (congrArg Prod.snd (((hF a.1).bijective 1).1 e)))
  have hnorm : ∀ a : Strand (addPair (addPair k i) i), ‖a.point‖ < 1 := by
    have hlt : ∀ n : ℕ, copyRadius n < 1 := fun n => by
      rw [copyRadius, div_lt_one (by positivity)]
      linarith
    rintro ⟨j, x | x⟩ <;> simp [Strand.point, abs_of_pos (Strand.copyRadius_pos x), hlt]
  have hγball : ∀ a ρ, ‖γ a ρ‖ < 1 := fun a ρ => by
    by_cases ha : a.1 = i
    · simpa [γ, F, ha] using hΨball 1 ρ _ (hnorm (σ.onStrands a))
    · simpa [γ, F, ha] using hnorm (σ.onStrands a)
  let b : CableBraid (addPair (addPair k i) i) := ⟨σ, γ, hγ,
    fun a => ⟨hγ0 a, hγ1 a⟩, fun a ρ _ => hγball a ρ,
    fun a c ρ _ => hγinj a c ρ⟩
  obtain ⟨E, hEb, hE⟩ := Shape.exists_strandDiagram T hh γ hγ σ.onStrands σ.onStrands_keeps
    hγ0 hγ1 (fun a c ρ _ => hγinj a c ρ)
  have hbraid : E.IsBraid T b := Shape.isBraid_of_hasShape T b hEb hE
  -- the moved shape is the composite
  have hI : ∀ τ j p v, (j, p, v) ∈ Shape.pairsShape k i ε (1 / 8) (1 / 2) (1 / 4) →
      (fderiv ℝ (F j τ) p v).1 = 0 → (fderiv ℝ (F j τ) p v).2.re ≠ 0 := by
    intro τ j p v hS h0
    obtain ⟨h1, h2⟩ := Shape.fderiv_fibre (hFd j τ) (hFr j τ) p v
    rw [h1] at h0
    obtain ⟨rfl, c, hc, hp, s, hs, hv⟩ :=
      Shape.pairsShape_middle hε0 hε' (by norm_num) (by norm_num) hS h0
    rw [show v = ((0 : ℝ), v.2) from Prod.ext h0 rfl, h2, hp, hv, map_smul, Complex.smul_re,
      smul_eq_mul]
    refine mul_ne_zero hs ?_
    simpa [F] using hΨre τ p.1 c hc
  obtain ⟨hX', hX's⟩ := hQ.map hF 1 (fun j p v hS => hI 1 j p v (hQs ▸ hS))
  obtain ⟨X, hXb, hX⟩ := hX'.exists_diagram T h8
  rw [hX's, hQs] at hX
  have hXY : A.totalMap X = A.totalMap Y :=
    A.totalMap_eq_of_shapeMove Y X (by norm_num) hYb hXb hY hX hF rfl
      (fun j p v hS => (hQ.pos_and_re (by norm_num) (hQs ▸ hS)).1)
      fun τ _ j p v hS => hI τ j p v hS
  have hmap : Shape.map (fun j => F j 1) (Shape.pairsShape k i ε (1 / 8) (1 / 2) (1 / 4)) =
      Shape.strands (addPair (addPair k i) i) γ (Icc (1 / 2) 1) ∪ Shape.scale (1 / 2)
        (Shape.strands k (Shape.constPath k) (Icc (1 / 4) 1) ∪ Shape.bornShape k i ε (1 / 2) ∪
          Shape.bornShape (addPair k i) i ε 1) := by
    have hfix : Shape.map (fun j => F j 1) (Shape.strands k (Shape.constPath k) (Icc (1 / 8) 1)) =
        Shape.strands k (Shape.constPath k) (Icc (1 / 8) 1) := by
      refine Shape.map_eq_self ?_
      rintro j p v ⟨a, ρ, -, s, -, e⟩
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, -⟩ := e
      exact hFold a ρ
    have h1 := Shape.map_bornShape_braid (Φ := fun j => F j 1) hε0 hε' k (addPair k i)
      (hFd i 1) (hFr i 1) (fun t ht ρ hρ => by rw [hFi]; exact (hΨswap t ht ρ hρ).1)
      (c := 1 / 2) ⟨by norm_num, le_rfl⟩
    have h2 := Shape.map_bornShape_braid (Φ := fun j => F j 1) hε0 hε' (addPair k i) k
      (hFd i 1) (hFr i 1) (fun t ht ρ hρ => by rw [hFi]; exact (hΨswap t ht ρ hρ).2)
      (c := 1 / 4) ⟨le_rfl, by norm_num⟩
    have gP : γ (Strand.old i (Strand.newPos k i)) =
        fun ρ => (F i 1 (ρ, (Strand.newPos (addPair k i) i).point)).2 :=
      funext fun ρ => by rw [← hσP]; rfl
    have gN : γ (Strand.old i (Strand.newNeg k i)) =
        fun ρ => (F i 1 (ρ, (Strand.newNeg (addPair k i) i).point)).2 :=
      funext fun ρ => by rw [← hσN]; rfl
    have gP' : γ (Strand.newPos (addPair k i) i) =
        fun ρ => (F i 1 (ρ, (Strand.newPos k i).point)).2 := funext fun ρ => by
      rw [← (Strand.old_spec _ i (Strand.newPos k i)).2.1, ← hσP']; rfl
    have gN' : γ (Strand.newNeg (addPair k i) i) =
        fun ρ => (F i 1 (ρ, (Strand.newNeg k i).point)).2 := funext fun ρ => by
      rw [← (Strand.old_spec _ i (Strand.newNeg k i)).2.1, ← hσN']; rfl
    have e1 : Shape.map (fun j => F j 1) (Shape.pairsShape k i ε (1 / 8) (1 / 2) (1 / 4)) =
        Shape.map (fun j => F j 1) (Shape.strands k (Shape.constPath k) (Icc (1 / 8) 1)) ∪
          Shape.map (fun j => F j 1) (Shape.bornShape k i ε (1 / 2)) ∪
          Shape.map (fun j => F j 1) (Shape.bornShape (addPair k i) i ε (1 / 4)) := by
      simp only [Shape.pairsShape, Shape.map, image_union]
    have e2 : ∀ S S' : Shape m, Shape.scale (1 / 2) (S ∪ S') =
        Shape.scale (1 / 2) S ∪ Shape.scale (1 / 2) S' := fun S S' => image_union ..
    rw [e1, hfix, h1, h2, e2, e2, hconst (by norm_num), Shape.scale_bornShape,
      Shape.scale_bornShape, Shape.strands_pairs, hγold, gP, gN, gP', gN',
      ← Icc_union_Icc_eq_Icc (b := (1 / 2 : ℝ)) (show (1 / 8 : ℝ) ≤ 1 / 2 by norm_num)
        (show (1 / 2 : ℝ) ≤ 1 by norm_num), Shape.strands_union]
    norm_num
    ext q
    simp only [mem_union]
    tauto
  refine ⟨b, E, hbraid, ⟨⟨hσP, hσP'⟩, ⟨hσN, hσN'⟩, hσold⟩, ?_⟩
  rw [← A.totalMap_comp D E X hb hEb (fun x => by rw [hXb]; norm_num) hD hE hX hmap,
    hXY, hYX, hXD]

end Lasagna

end
