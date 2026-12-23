/-
The braid maps of gl(2) Khovanov homology of cables factor through symmetric groups.
-/
import Canon.Bridge.Proofs.Lasagna.CableBraid.Assembly.CableRecord
import Canon.Bridge.Proofs.Lasagna.CableBraid.Assembly.TwistSigns
import Canon.Bridge.Proofs.Lasagna.CableBraid.Assembly.TwistValues
import Canon.Bridge.Proofs.Lasagna.CableBraid.Sweep.SlideEvents
import Canon.Lasagna.SphereProduct.Proofs.Shapes.Cup.Main
import Canon.Lemmas.Lasagna.CableBraid.Model.EveryTube
import Canon.Lemmas.Lasagna.CableBraid.Reduction.SymmetricAction
import Canon.Lemmas.Lasagna.CableBraid.Reduction.TwistSigns
import Canon.Lemmas.Lasagna.CableBraid.Slide.HalfTwist
import Canon.Lemmas.Lasagna.CableBraid.Slide.TwistClass

/-!
# The braid maps factor through the symmetric groups

On a narrow model tube the full turn of two neighbours of a cable acts by a sign: its diagram and
that of a twist of trivial class are shells with one formal value.  For strands of one direction it
is a square, so the sign is `1`; for strands of opposite directions it is `1` by a further pair.
So the braid maps of the cable are an action of the symmetric groups, and every tube is carried
to such a model tube.

## Main results

* `Lasagna.Theory.IsKhRTwo.factorsThroughSymmetricGroups`: the theorem.
-/

noncomputable section

open scoped Manifold Topology
open Metric Filter

namespace Lasagna.Theory

open CableBraid

variable {R : Type} [CommRing R] [Module.Flat ℤ R] {A : Theory.{0} R 2} {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {T : Knot.Tube L}
  {W : Winding m} {η σ γ ε : ℝ} {k : (Fin m → ℕ) × (Fin m → ℕ)}

/-- The direction of the strand of a rank. -/
theorem isLeft_atRank (l : Fin m) (i : Fin (k.2 l + k.1 l)) :
    (Strand.atRank l i).2.isLeft = decide (k.2 l ≤ i) := by
  by_cases h : (i : ℕ) < k.2 l
  · rw [Strand.atRank, dif_pos h]
    simp [h]
  · rw [Strand.atRank, dif_neg h]
    simp [not_lt.1 h]

/-- What narrowness gives for the cable with given multiplicities. -/
structure IsNarrow (W : Winding m) (η σ γ ε : ℝ) (k : (Fin m → ℕ) × (Fin m → ℕ)) : Prop where
  /-- There are windows. -/
  windows : W.IsWindows η σ γ
  /-- The width is positive. -/
  pos : 0 < ε
  /-- The tube avoids the axis. -/
  radius : ∀ i τ, |ε| * (Real.pi / 2) < W.radius i τ
  /-- The twists keep to the disc. -/
  small : ∀ b : Strand k, b.point.re ^ 2 + ε ^ 2 < 1
  /-- The parallels are within the windows. -/
  close : ∀ b : Strand k, |ε * Real.arctan b.point.re| < γ / 2 ∧
      |ε * Real.arctan b.point.re| < σ / 2
  /-- The exchanges have fine sweeps. -/
  sweep : ∀ (hε : 0 < ε) (hpos : ∀ i τ, |ε| * (Real.pi / 2) < W.radius i τ) (b₁ b₂ : Strand k)
      (hb : Winding.Neighbours b₁ b₂) (l : ℤˣ), ∃ S : (W.cableExchange hε hpos hb l).Sweep,
      S.width = (W.cableExchange hε hpos hb l).half ∧ S.IsFine η σ γ (η / 4)

/-- **A twist of neighbours acts by a sign**, which is `1` for strands of one direction. -/
theorem IsKhRTwo.exists_sign_neighbourTwist (hA : A.IsKhRTwo) (hT : W.IsModelTube ε T)
    (hW : IsNarrow W η σ γ ε k)
    (hX : ∃ (X : DrawnRecord) (e : Fin (Fintype.card (Strand k)) ≃ Fin X.frame.n),
      (∀ a θ, Knot.mirrorMap ((W.cableParallels k hW.radius).winding.curve a θ) =
        X.link (e a) θ) ∧ IsVerticalMirror (cable T k) X.link)
    (l : Fin m) (i : Fin (k.2 l + k.1 l - 1)) :
    ∃ s : Rˣ, (∀ d, A.classMap T (Path.Homotopic.Quotient.mk (neighbourTwist l i)) d =
        (s : R) • LinearMap.id) ∧
      ((i : ℕ) + 1 ≠ k.2 l → ∀ d, A.classMap T (Path.Homotopic.Quotient.mk (neighbourTwist l i)) d =
        LinearMap.id) := by
  obtain ⟨X, e, hM, hXv⟩ := hX
  have hb := Winding.neighbours_atRank (k := k) l i
  have hfull := Winding.isBraidPath_twistPath (W := W) (hε := hW.pos) (hpos := hW.radius)
    (hb := hb) (l := -1) (l' := -1) hW.small
  have hnull := Winding.isBraidPath_twistPath (W := W) (hε := hW.pos) (hpos := hW.radius)
    (hb := hb) (l := 1) (l' := -1) hW.small
  obtain ⟨E, hE⟩ := hfull.exists_isBraidDiagram T
  obtain ⟨E', hE'⟩ := hnull.exists_isBraidDiagram T
  obtain ⟨S, hSc, hS⟩ := hT.exists_isShellOf_twist hW.windows hW.close hE e hM
  obtain ⟨S', hSc', hS'⟩ := hT.exists_isShellOf_twist hW.windows hW.close hE' e hM
  obtain ⟨R, hR, hfine⟩ := hW.sweep hW.pos hW.radius _ _ hb (-1)
  obtain ⟨D₀, V₀, g, hg, hg'⟩ := Exchange.exists_isFormalValue_twistParallels hW.windows (-1)
    (fun _ => hW.close _) R hR hfine.hasTwinValue X.frame.toDrawing e
    (fun a θ => by
      rw [← hM]
      exact congrArg Knot.mirrorMap (congrFun (congrFun (Parallels.curve_congr
        (P := ((W.cableExchange hW.pos hW.radius hb (-1)).step 0).parallels)
        (Q := W.cableParallels k hW.radius) rfl rfl (funext fun c => funext fun υ =>
          (((W.cableExchange hW.pos hW.radius hb (-1)).step 0).offset_of_turn_eq_neg_one
            (fun _ => rfl) (fun _ => flatTurn_of_le (by norm_num)) c υ).trans
              (Winding.level_cableExchange hW.pos hW.radius hb (-1) c))) a) θ))
    S S' hSc hSc'
  obtain ⟨s, hs, hsign⟩ := hA.classMap_eq_or_eq_neg_id X hXv hfull hnull
    (Winding.mk_twistPath_neg hW.small) hE hE' hS hS' hg hg'
  rw [Winding.mk_twistPath_neg_one hW.small l i] at hsign
  obtain ⟨u, rfl⟩ : IsUnit s := by rcases hs with rfl | rfl <;> simp
  refine ⟨u, hsign, fun hi d => ?_⟩
  obtain ⟨τ, hτ2, hτ⟩ := exists_onStrands_eq_swap (hb.comp_eq.symm)
    (show (Strand.atRank (k := k) l (lineFst i)).2.isLeft =
      (Strand.atRank (k := k) l (lineSnd i)).2.isLeft by
        rw [isLeft_atRank, isLeft_atRank, decide_eq_decide]
        simp only [lineFst, lineSnd]
        omega)
  have hhalf := Winding.isBraidPath_halfTwistPath (W := W) (hε := hW.pos) (hpos := hW.radius)
    (hb := hb) (l := -1) hW.small hτ
  obtain ⟨E₁, hE₁⟩ := hhalf.exists_isBraidDiagram T
  obtain ⟨S₁, hS₁⟩ := hT.exists_isShellOf_halfTwist hW.windows hW.close hτ hE₁ e hM
  refine hA.classMap_eq_id_of_sq X hXv hhalf hE₁ hS₁ hs (fun d => hsign d) (fun d => ?_) d
  rw [← Winding.mk_twistPath_neg_one (W := W) (hε := hW.pos) (hpos := hW.radius) hW.small l i]
  exact Winding.classMap_twistPath_self hτ2 hτ hfull hhalf d

/-- **The twists are trivial** in narrow model tubes. -/
theorem IsKhRTwo.classMap_neighbourTwist_eq_id (hA : A.IsKhRTwo) (hT : W.IsModelTube ε T)
    (l : Fin m) (i : Fin (k.2 l + k.1 l - 1)) (hW : IsNarrow W η σ γ ε k)
    {η' σ' γ' : ℝ} (hW' : IsNarrow W η' σ' γ' ε (addPair k l))
    (hX : ∀ k, ∃ (X : DrawnRecord) (e : Fin (Fintype.card (Strand k)) ≃ Fin X.frame.n),
      (∀ a θ, Knot.mirrorMap ((W.cableParallels k hW.radius).winding.curve a θ) =
        X.link (e a) θ) ∧ IsVerticalMirror (cable T k) X.link)
    (d : ℤ × ℤ) :
    A.classMap T (Path.Homotopic.Quotient.mk (neighbourTwist l i)) d = LinearMap.id := by
  obtain ⟨_, -, hsame⟩ := hA.exists_sign_neighbourTwist hT hW (hX k) l i
  by_cases hi : (i : ℕ) + 1 ≠ k.2 l
  · exact hsame hi d
  have hk := Strand.addPair_self k l
  have hi' : k.2 l < (addPair k l).2 l + (addPair k l).1 l - 1 := by
    rw [hk.1, hk.2]
    omega
  obtain ⟨s, hs, -⟩ := hA.exists_sign_neighbourTwist hT hW' (hX (addPair k l)) l ⟨_, hi'⟩
  obtain ⟨a, ha⟩ : ∃ a : Strand k, a.1 = l := ⟨Strand.atRank l (lineFst i), Strand.fst_atRank l _⟩
  refine classMap_neighbourTwist_eq_id_of_addPair (C := cupArc k l '' Set.Icc 0 Real.pi)
    (isCompact_Icc.image Cup.contDiff_point.continuous) (fun z hz => ?_) (fun z hz him => ?_)
    (fun g g' h h' hold hnew havoid s hs => A.classMap_eq_smul_of_addPair T ha h h' hold
      (fun c r _ => congrFun (hnew c) r) havoid hs)
    (fun j hj => ?_) (fun j hj => ?_) (s := s) (fun j hj => ?_) i (not_not.1 hi) d
  · refine mem_ball_zero_iff.2 ((not_le.1 fun h => cupArc_ne_of_norm k l h hz).trans
      (cupBound_lt_one k l))
  · by_contra! h
    refine cupArc_ne_of_im_nonneg k l him (fun e => h false (e.trans ?_))
      (fun e => h true (e.trans ?_)) hz <;> simp [Strand.born, Strand.point]
  · obtain ⟨_, -, h⟩ := hA.exists_sign_neighbourTwist hT hW (hX k) l j
    exact h hj
  · obtain ⟨_, -, h⟩ := hA.exists_sign_neighbourTwist hT hW' (hX (addPair k l)) l j
    exact h hj
  · obtain rfl : j = ⟨_, hi'⟩ := Fin.ext (show (j : ℕ) = k.2 l by
      have := hk.2
      omega)
    exact hs

/-- **The braid maps of gl(2) Khovanov homology of cables factor through the symmetric groups.** -/
theorem IsKhRTwo.factorsThroughSymmetricGroups (hA : A.IsKhRTwo) (T : Knot.Tube L)
    (k : (Fin m → ℕ) × (Fin m → ℕ)) :
    A.FactorsThroughSymmetricGroups T k := by
  refine A.factorsThroughSymmetricGroups_of_modelTubes (fun W hemb hgen => ?_) T
  obtain ⟨η, σ, γ, hwin, hev⟩ := W.eventually_exists_sweep hgen hemb k
  choose η' σ' γ' hwin' hev' using fun l => W.eventually_exists_sweep hgen hemb (addPair k l)
  obtain ⟨ε₁, hε₁, hpos⟩ := W.exists_width_pos
  obtain ⟨ε₂, hε₂, hrec⟩ := W.exists_record_cable hgen hemb
  filter_upwards [hev, eventually_all.2 hev', Ioo_mem_nhdsGT hε₁, Ioo_mem_nhdsGT hε₂]
    with ε h h' he₁ he₂ L' T' hT
  refine factorsThroughSymmetricGroups_of_neighbourTwist fun l i d =>
    hA.classMap_neighbourTwist_eq_id hT l i ⟨hwin, he₁.1, hpos ε he₁, h.1, h.2.1, h.2.2⟩
      ⟨hwin' l, he₁.1, hpos ε he₁, (h' l).1, (h' l).2.1, (h' l).2.2⟩ (fun k => ?_) d
  obtain ⟨X, e, he, hX⟩ := hrec ε he₂ T' hT k (hpos ε he₁)
  refine ⟨X, e.symm, fun a θ => ?_, hX⟩
  obtain ⟨b, rfl⟩ := e.surjective a
  rw [Equiv.symm_apply_apply, ← he]
  show Knot.mirrorMap (Knot.mirrorMap _) = _
  ext j
  fin_cases j <;> simp [Knot.mirrorMap_apply]

end Lasagna.Theory

end
