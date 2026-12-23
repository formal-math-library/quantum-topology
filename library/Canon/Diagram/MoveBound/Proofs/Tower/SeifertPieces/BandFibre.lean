/-
The fibre of the piece left by cutting a level along a band.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.Band
import Canon.Lemmas.NormalSurfaces.SeifertClass.FibreClass
import Canon.Lemmas.FundamentalGroup.CircleProduct

/-!
# The fibre of a cut piece

The fibre of a level is the class of every turn along a band, so it comes from the cut piece, and
as the cut piece is injective on fundamental groups it is a fibre of it.

## Main results

* `LowDimensionalTopology.Tower.exists_turn`: turns of a product of the circle are carried to turns.
* `LowDimensionalTopology.Tower.IsSeifertBand.exists_turn_band`: every turn along a band has the class of
  the fibre.
* `LowDimensionalTopology.Tower.IsSeifertBand.exists_isFibreClass_seifertCut`

This file contains auxiliary lemmas only.
-/

open Set Real Topology
open Path.Homotopic.Quotient renaming mk → qmk
open FundamentalGroup (fromPath fundamentalGroupMulEquivOfPath)

noncomputable section

namespace LowDimensionalTopology.Tower

/-- Turns of less than one whole are told apart by the circle. -/
theorem eq_of_mul_exp_eq (w : Circle) {a b : unitInterval} (ha : (a : ℝ) < 1) (hb : (b : ℝ) < 1)
    (h : w * Circle.exp (2 * π * (a : ℝ)) = w * Circle.exp (2 * π * (b : ℝ))) : a = b := by
  have hπ := two_pi_pos
  refine Subtype.ext (mul_left_cancel₀ hπ.ne' (Circle.exp_injOn_Ico (a := 0) (b := 2 * π)
    (by linarith) ⟨by positivity [a.2.1], ?_⟩ ⟨by positivity [b.2.1], ?_⟩ (mul_left_cancel h)))
  · nlinarith
  · nlinarith

/-- **Turns of a product of the circle are carried to turns**: if the class of one turn is that of
a class fixed under all changes of base point, so is that of every turn. -/
theorem exists_turn {Y J : Type*} [TopologicalSpace Y] [TopologicalSpace J] [PathConnectedSpace J]
    {h : ∀ y, FundamentalGroup Y y}
    (hnat : ∀ (x y : Y) (p : Path x y), fundamentalGroupMulEquivOfPath p (h x) = h y)
    (F : C(Circle × J, Y)) {q : J} (l₀ : Path (F (1, q)) (F (1, q)))
    (hl₀ : ∀ s : unitInterval, l₀ s = F (Circle.exp (2 * π * s), q))
    (hc₀ : fromPath (qmk l₀) = h _) (z : Circle) (p : J) :
    ∃ l : Path (F (z, p)) (F (z, p)),
      (∀ s : unitInterval, l s = F (z * Circle.exp (2 * π * s), p)) ∧
        fromPath (qmk l) = h _ := by
  let turn : ∀ (w : Circle) (j : J), Path (w, j) (w, j) := fun w j =>
    { toFun := fun s => (w * Circle.exp (2 * π * (s : ℝ)), j)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  obtain ⟨θ, hθ⟩ : ∃ θ, Circle.exp θ = z := ⟨_, Circle.exp_arg z⟩
  have hwind : ∀ (w : Circle) (j : J) (a : ℝ), Circle.exp a = w →
      Circle.fundamentalGroupEquiv w
        (fromPath (qmk ((turn w j).map continuous_fst))) = Multiplicative.ofAdd 1 :=
    fun w j a ha => (Circle.fundamentalGroupEquiv_apply_eq_iff ((turn w j).map continuous_fst)
      ⟨fun s => a + 2 * π * (s : ℝ), by fun_prop⟩
      (fun s => by
        show Circle.exp (a + 2 * π * (s : ℝ)) = w * Circle.exp (2 * π * (s : ℝ))
        rw [Circle.exp_add, ha]) 1).2 (by simp)
  let c : Path ((1 : Circle), q) (z, p) := PathConnectedSpace.somePath _ _
  have hturn : fundamentalGroupMulEquivOfPath c (fromPath (qmk (turn 1 q))) =
      fromPath (qmk (turn z p)) := by
    refine (FundamentalGroup.prodMulEquiv z p).injective (Prod.ext ?_ ?_)
    · rw [FundamentalGroup.prodMulEquiv_fst, FundamentalGroup.prodMulEquiv_fst,
        FundamentalGroup.map_fundamentalGroupMulEquivOfPath]
      refine (Circle.fundamentalGroupEquiv z).injective ?_
      exact (Circle.fundamentalGroupEquiv_mulEquivOfPath _ _).trans
        ((hwind 1 q 0 Circle.exp_zero).trans (hwind z p θ hθ).symm)
    · rw [FundamentalGroup.prodMulEquiv_snd, FundamentalGroup.prodMulEquiv_snd,
        FundamentalGroup.map_fundamentalGroupMulEquivOfPath]
      have hsnd : ∀ w j, (turn w j).map continuous_snd = Path.refl j := fun w j =>
        Path.ext (funext fun s => rfl)
      show fundamentalGroupMulEquivOfPath _ (fromPath (qmk ((turn 1 q).map continuous_snd))) =
        fromPath (qmk ((turn z p).map continuous_snd))
      rw [hsnd, hsnd]
      exact map_one _
  refine ⟨(turn z p).map F.continuous, fun s => rfl, ?_⟩
  have hl : l₀ = (turn 1 q).map F.continuous := Path.ext (funext fun s => (hl₀ s).trans (by
    show _ = F ((1 : Circle) * Circle.exp (2 * π * (s : ℝ)), q)
    rw [one_mul]))
  calc fromPath (qmk ((turn z p).map F.continuous))
      = FundamentalGroup.map F _ (fromPath (qmk (turn z p))) := rfl
    _ = fundamentalGroupMulEquivOfPath (c.map F.continuous)
          (FundamentalGroup.map F _ (fromPath (qmk (turn 1 q)))) := by
        rw [← hturn, FundamentalGroup.map_fundamentalGroupMulEquivOfPath]
    _ = _ := by
        rw [show FundamentalGroup.map F _ (fromPath (qmk (turn 1 q))) = h (F (1, q)) by
          rw [← hc₀, hl]; rfl, hnat]

namespace IsSeifertBand

variable {t : ℕ} {X : Set (EuclideanSpace ℝ (Fin 3))} {h : ∀ x : X, FundamentalGroup X x}
  {β : Circle × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}

/-- The two ends lie in different tori. -/
theorem eq_of_end_mem (hb : IsSeifertBand X h β) {p : Circle × ℝ × ℝ} (hp : p ∈ seifertBandBox 2)
    {e : ℝ} (he : e = 0 ∨ e = 1) (hmem : β p ∈ connectedComponentIn (frontier X) (β (1, e, 0))) :
    p.2.1 = e := by
  have hu := (hb.mem_frontier_iff p hp).1 (connectedComponentIn_subset _ _ hmem)
  have heq := (connectedComponentIn_eq (hb.end_mem_component hu p.1 hp.2.2)).trans
    (connectedComponentIn_eq hmem).symm
  rcases hu with hu | hu <;> rcases he with rfl | rfl <;> rw [hu] at heq ⊢
  · exact absurd heq hb.components_ne
  · exact absurd heq.symm hb.components_ne

/-- A turn along the band has the class of the fibre. -/
theorem exists_turn_band (hb : IsSeifertBand X h β) (hh : IsFibreClass X h) {p : Circle × ℝ × ℝ}
    (hp : p ∈ seifertBandBox 2) : ∃ (l : Path (⟨β p, hb.mapsTo hp⟩ : X) ⟨β p, hb.mapsTo hp⟩),
      (∀ s : unitInterval, (l s : EuclideanSpace ℝ (Fin 3)) =
        β (p.1 * Circle.exp (2 * π * s), p.2)) ∧ fromPath (qmk l) = h _ := by
  let J : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc (-2) 2
  have : PathConnectedSpace J := isPathConnected_iff_pathConnectedSpace.1
    (((convex_Icc _ _).prod (convex_Icc _ _)).isPathConnected
      ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, by norm_num, by norm_num⟩)
  let F : C(Circle × J, X) := ⟨fun w => ⟨β (w.1, w.2.1), hb.mapsTo ⟨trivial, w.2.2⟩⟩,
    (hb.continuousOn.comp_continuous (by fun_prop) fun w => ⟨trivial, w.2.2⟩).subtype_mk _⟩
  obtain ⟨l₀, hl₀, hc₀⟩ := hb.core
    (F (1, ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, by norm_num, by norm_num⟩)) rfl
  obtain ⟨l, hl, hc⟩ := exists_turn hh.natural F l₀ (fun s => Subtype.ext (hl₀ s)) hc₀
    p.1 ⟨p.2, hp.2⟩
  exact ⟨l, fun s => congrArg Subtype.val (hl s), hc⟩

/-- **The fibre of the level is a fibre of the cut piece.** -/
theorem exists_isFibreClass_seifertCut (hX : IsSeifertLevel t X h) (hb : IsSeifertBand X h β)
    (hman : TopManifold.IsTopologicalManifold 3 (seifertCut X β)) :
    ∃ h₁ : ∀ x : seifertCut X β, FundamentalGroup (seifertCut X β) x,
      IsFibreClass (seifertCut X β) h₁ ∧ ∀ x, FundamentalGroup.map
        (⟨inclusion sdiff_subset, continuous_inclusion _⟩ : C(seifertCut X β, X)) x (h₁ x) =
          h ⟨x.1, x.2.1⟩ := by
  classical
  have hXcp : IsCompact X := hX.polyhedron.isCompact
  have hh := hX.isFibreClass
  have hinj := hb.injective_map_seifertCut hX
  have := hman.toOther.locallyPathConnectedSpace
  have hcon := hb.isConnected_seifertCut hXcp hX.isConnected
  have : ConnectedSpace (seifertCut X β) := isConnected_iff_connectedSpace.1 hcon
  have : PathConnectedSpace (seifertCut X β) := .of_locallyPathConnectedSpace
  set ι : C(seifertCut X β, X) := ⟨inclusion sdiff_subset, continuous_inclusion _⟩
  have hfr := hb.frontier_seifertCut hXcp
  -- a loop of the frontier with the class of the fibre
  have hloop : ∀ x : seifertCut X β, (x : EuclideanSpace ℝ (Fin 3)) ∈ frontier (seifertCut X β) →
      ∃ l : Path (ι x) (ι x), (∀ s, (l s : EuclideanSpace ℝ (Fin 3)) ∈
        frontier (seifertCut X β)) ∧ InjOn l {s | (s : ℝ) < 1} ∧ fromPath (qmk l) = h (ι x) := by
    intro x hx
    rw [hfr] at hx
    rcases hx with ⟨hxF, -⟩ | ⟨p, hp, hpx⟩
    swap
    · -- a point of a side
      have hp2 : p ∈ seifertBandBox 2 := ⟨trivial, hp.2.1, by
        rcases hp.2.2 with h3 | h3 <;> rw [h3] <;> norm_num⟩
      have hxp : ι x = ⟨β p, hb.mapsTo hp2⟩ := Subtype.ext hpx.symm
      rw [hxp]
      obtain ⟨l, hl, hc⟩ := hb.exists_turn_band hh hp2
      refine ⟨l, fun s => ?_, fun a ha b hb' hab => eq_of_mul_exp_eq p.1 ha hb' ?_, hc⟩
      · rw [hfr, hl]
        exact Or.inr ⟨(p.1 * Circle.exp (2 * π * s), p.2), ⟨trivial, hp.2.1, hp.2.2⟩, rfl⟩
      · have hab' := congrArg Subtype.val hab
        rw [hl, hl] at hab'
        exact (Prod.ext_iff.1 (hb.injOn (x₁ := (p.1 * Circle.exp (2 * π * a), p.2))
          (x₂ := (p.1 * Circle.exp (2 * π * b), p.2)) ⟨trivial, hp2.2⟩ ⟨trivial, hp2.2⟩ hab')).1
    by_cases he : ∃ e : ℝ, (e = 0 ∨ e = 1) ∧
        (x : EuclideanSpace ℝ (Fin 3)) ∈ connectedComponentIn (frontier X) (β (1, e, 0))
    · -- a torus with an end
      obtain ⟨e, he, hxe⟩ := he
      obtain ⟨τ, hτc, hτi, hrange, hτ⟩ := hb.exists_chart e he
      obtain ⟨⟨z, θ⟩, hzθ⟩ := hrange.superset hxe
      have hτX : ∀ w, τ w ∈ X := fun w => hXcp.isClosed.frontier_subset
        (connectedComponentIn_subset _ _ (hrange.subset (mem_range_self w)))
      let F : C(Circle × Circle, X) := ⟨fun w => ⟨τ w, hτX w⟩, hτc.subtype_mk _⟩
      have he2 : ((1 : Circle), e, (0 : ℝ)) ∈ seifertBandBox 2 :=
        ⟨trivial, by rcases he with rfl | rfl <;> norm_num, by norm_num, by norm_num⟩
      obtain ⟨l', hl', hc'⟩ := hb.exists_turn_band hh he2
      have hbase : F (1, 1) = ⟨β (1, e, 0), hb.mapsTo he2⟩ := Subtype.ext (by
        have := hτ 1 0 ⟨by norm_num, by norm_num⟩
        simpa [F] using this)
      obtain ⟨l₀, hl₀, hc₀⟩ : ∃ l₀ : Path (F (1, 1)) (F (1, 1)),
          (∀ s : unitInterval, l₀ s = F (Circle.exp (2 * π * s), 1)) ∧
            fromPath (qmk l₀) = h _ := by
        rw [hbase]
        refine ⟨l', fun s => Subtype.ext ?_, hc'⟩
        rw [hl', one_mul]
        have := hτ (Circle.exp (2 * π * s)) 0 ⟨by norm_num, by norm_num⟩
        simpa [F] using this.symm
      obtain ⟨l, hl, hc⟩ := exists_turn hh.natural F l₀ hl₀ hc₀ z θ
      have hxF' : ι x = F (z, θ) := Subtype.ext hzθ.symm
      rw [hxF']
      refine ⟨l, fun s => ?_, fun a ha b hb' hab => eq_of_mul_exp_eq z ha hb' ?_, hc⟩
      · rw [hfr, hl]
        refine Or.inl ⟨connectedComponentIn_subset _ _ (hrange.subset (mem_range_self _)),
          hτX _, ?_⟩
        rintro ⟨⟨w, u, r⟩, ⟨-, hu, hr⟩, hwr⟩
        have hr2 : r ∈ Icc (-2 : ℝ) 2 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
        obtain rfl : u = e := hb.eq_of_end_mem (p := (w, u, r)) ⟨trivial, hu, hr2⟩ he
          (hwr ▸ hrange.subset (mem_range_self _))
        rw [← hτ w r hr2] at hwr
        refine x.2.2 ⟨(z, u, r), ⟨trivial, hu, hr⟩, ?_⟩
        have hθ : Circle.exp (r * (π / 3)) = θ := (Prod.ext_iff.1 (hτi hwr)).2
        rw [← hτ z r hr2, ← hzθ, hθ]
      · exact (Prod.ext_iff.1 (hτi (congrArg Subtype.val ((hl a).symm.trans (hab.trans (hl b)))))).1
    · -- a torus off the band
      obtain ⟨l, hl, hsimple, hc⟩ := hh.exists_loop (ι x) hxF
      refine ⟨l, fun s => ?_, hsimple, hc⟩
      have hmem : (l s : EuclideanSpace ℝ (Fin 3)) ∈
          connectedComponentIn (frontier X) (x : EuclideanSpace ℝ (Fin 3)) :=
        (isPreconnected_range
          (continuous_subtype_val.comp l.continuous)).subset_connectedComponentIn
          ⟨0, congrArg Subtype.val l.source⟩ (range_subset_iff.2 hl) (mem_range_self s)
      rw [hfr]
      refine Or.inl ⟨hl s, (l s).2, ?_⟩
      rintro ⟨⟨w, u, r⟩, ⟨-, hu, hr⟩, hwr⟩
      have hr2 : r ∈ Icc (-2 : ℝ) 2 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
      have hu' := (hb.mem_frontier_iff (w, u, r) ⟨trivial, hu, hr2⟩).1 (hwr ▸ hl s)
      refine he ⟨u, hu', ?_⟩
      rw [connectedComponentIn_eq (hb.end_mem_component hu' w hr2), hwr,
        ← connectedComponentIn_eq hmem]
      exact mem_connectedComponentIn hxF
  -- loops of the frontier descend, so the fibre is a class of the cut piece
  have hdescend : ∀ x : seifertCut X β, (x : EuclideanSpace ℝ (Fin 3)) ∈ frontier (seifertCut X β) →
      ∃ l : Path x x, (∀ s, (l s : EuclideanSpace ℝ (Fin 3)) ∈ frontier (seifertCut X β)) ∧
        InjOn l {s | (s : ℝ) < 1} ∧ FundamentalGroup.map ι x (fromPath (qmk l)) = h (ι x) := by
    intro x hx
    obtain ⟨l, hl, hsimple, hc⟩ := hloop x hx
    have hmem : ∀ s, (l s : EuclideanSpace ℝ (Fin 3)) ∈ seifertCut X β := fun s =>
      (hb.isCompact_seifertCut hXcp).isClosed.frontier_subset (hl s)
    let l₁ : Path x x :=
      { toFun := fun s => ⟨(l s).1, hmem s⟩
        continuous_toFun := (continuous_subtype_val.comp l.continuous).subtype_mk _
        source' := Subtype.ext (congrArg Subtype.val l.source :)
        target' := Subtype.ext (congrArg Subtype.val l.target :) }
    refine ⟨l₁, hl, fun a ha b hb' hab => hsimple ha hb'
      (Subtype.ext (congrArg Subtype.val hab :)), ?_⟩
    rw [← hc]
    rfl
  have hp₀ : ((1 : Circle), (0 : ℝ), (1 : ℝ)) ∈ seifertBandBox 2 :=
    ⟨trivial, ⟨le_rfl, zero_le_one⟩, by norm_num, by norm_num⟩
  let x₀ : seifertCut X β := ⟨β (1, 0, 1), (hb.inter_seifertCut.superset
    ⟨((1 : Circle), (0 : ℝ), (1 : ℝ)), ⟨trivial, ⟨le_rfl, zero_le_one⟩, Or.inr rfl⟩, rfl⟩).1⟩
  have hex : ∀ x : seifertCut X β, ∃ a, FundamentalGroup.map ι x a = h (ι x) := by
    intro x
    obtain ⟨l, -, -, hc⟩ := hdescend x₀ (by
      rw [hfr]
      exact Or.inr ⟨((1 : Circle), (0 : ℝ), (1 : ℝ)),
        ⟨trivial, ⟨le_rfl, zero_le_one⟩, Or.inr rfl⟩, rfl⟩)
    let c : Path x₀ x := PathConnectedSpace.somePath _ _
    refine ⟨fundamentalGroupMulEquivOfPath c (fromPath (qmk l)), ?_⟩
    rw [FundamentalGroup.map_fundamentalGroupMulEquivOfPath, hc]
    exact hh.natural _ _ _
  choose h₁ hh₁ using hex
  refine ⟨h₁, ⟨fun x y c => hinj y ?_, fun x hfin => hh.infinite (ι x)
    (hh₁ x ▸ (FundamentalGroup.map ι x).isOfFinOrder hfin), fun x hx => ?_⟩, hh₁⟩
  · rw [FundamentalGroup.map_fundamentalGroupMulEquivOfPath, hh₁, hh₁]
    exact hh.natural _ _ _
  · obtain ⟨l, hl, hsimple, hc⟩ := hdescend x hx
    exact ⟨l, hl, hsimple, hinj x (hc.trans (hh₁ x).symm)⟩

end IsSeifertBand

end LowDimensionalTopology.Tower
