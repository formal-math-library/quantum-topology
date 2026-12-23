/-
Planar arc diagrams with their regions: the radial diagram.
-/
import Canon.BarNatan.PlanarArcDiagram
import Canon.Lemmas.BarNatan.PlanarArcDiagram
import Canon.Lemmas.BarNatan.PlanarCheckerboard
import Canon.Lemmas.BarNatan.RegionTree

/-!
# The radial planar arc diagram

A planar arc diagram without closed arcs whose arcs connect all circles is known from its wiring
diagram.  So any two planar arc diagrams whose wiring diagram is the radial one are records of one
diagram.

## Main results

* `BarNatan.PlanarArcCode.iso_of_radial`: two planar arc diagrams with the radial wiring diagram
  differ by renaming regions.
-/

namespace BarNatan

/-- Two surjections with the same fibres differ by a bijection of their targets. -/
theorem exists_equiv_of_surjective {α β γ : Type*} {f : α → β} {g : α → γ}
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : ∀ x y, f x = f y ↔ g x = g y) : ∃ e : β ≃ γ, ∀ x, e (f x) = g x := by
  have key : ∀ x, g (Function.surjInv hf (f x)) = g x := fun x =>
    (h _ _).1 (Function.surjInv_eq hf (f x))
  refine ⟨Equiv.ofBijective (fun b => g (Function.surjInv hf b))
    ⟨fun b b' hbb => ?_, fun c => ?_⟩, key⟩
  · have h1 := (h _ _).2 hbb
    rwa [Function.surjInv_eq hf, Function.surjInv_eq hf] at h1
  · obtain ⟨x, rfl⟩ := hg c
    exact ⟨f x, key x⟩

namespace PlanarArcCode

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ}

/-- In a planar arc diagram without closed arcs that has a marked point, every region borders a
piece of circle that ends at a marked point. -/
theorem region_surjective_of_loops_eq_zero (D : PlanarArcCode ι ks k)
    (hl : D.toArcDiagram.loops = 0)
    (x₀ : ArcEnd ι ks k) : Function.Surjective D.region := by
  intro r
  by_contra hr
  push Not at hr
  have h1 := D.connected (fun s => decide (s = r)) (fun x => by simp [hr])
    (fun l => absurd l.2 (by omega)) r (D.region x₀)
  simp [hr] at h1

/-- Two planar arc diagrams with the radial wiring diagram are records of one diagram, given
that in each of them two marked points at which the same region lies are on one face. -/
theorem iso_of_radial_of_sameCycle {k : ℕ} (D D' : PlanarArcCode (Fin 1) (fun _ => k) k)
    (h : D.toArcDiagram = ArcDiagram.radial k) (h' : D'.toArcDiagram = ArcDiagram.radial k)
    (hD : ∀ x y, D.region x = D.region y →
      (ArcDiagram.rotPerm (Fin 1) (fun _ => k) k * D.toArcDiagram.pairPerm).SameCycle x y)
    (hD' : ∀ x y, D'.region x = D'.region y →
      (ArcDiagram.rotPerm (Fin 1) (fun _ => k) k * D'.toArcDiagram.pairPerm).SameCycle x y) :
    D.Iso D' := by
  have hl : D.toArcDiagram.loops = 0 := congrArg ArcDiagram.loops h
  have hl' : D'.toArcDiagram.loops = 0 := congrArg ArcDiagram.loops h'
  have hpair : ∀ x, D'.toArcDiagram.pair x = D.toArcDiagram.pair x := fun x => by
    rw [show D'.toArcDiagram.pair = (ArcDiagram.radial k).pair from congrArg ArcDiagram.pair h',
      show D.toArcDiagram.pair = (ArcDiagram.radial k).pair from congrArg ArcDiagram.pair h]
  have hperm : D'.toArcDiagram.pairPerm = D.toArcDiagram.pairPerm := by
    rw [show D'.toArcDiagram.pairPerm = (ArcDiagram.radial k).pairPerm from
        congrArg ArcDiagram.pairPerm h',
      show D.toArcDiagram.pairPerm = (ArcDiagram.radial k).pairPerm from
        congrArg ArcDiagram.pairPerm h]
  have hsides : ∀ (eL : Fin D.toArcDiagram.loops ≃ Fin D'.toArcDiagram.loops)
      (eR : Fin D.regions ≃ Fin D'.regions)
      (l : Fin D.toArcDiagram.loops), D'.sides (eL l) = (D.sides l).map eR :=
    fun _ _ l => absurd l.2 (by omega)
  rcases Nat.eq_zero_or_pos k with hk | hk
  · -- no marked points: there is one region
    subst hk
    have hreg : D.regions = D'.regions := by
      have h1 := D.card_regions
      have h2 := D'.card_regions
      rw [h] at h1
      rw [h'] at h2
      omega
    have hsub : Subsingleton (Fin D'.regions) := by
      refine ⟨fun r r' => ?_⟩
      have h1 := D'.connected (fun s => decide (s = r))
        (fun x => by rcases x with q | ⟨i, p⟩; exacts [q.elim0, p.elim0])
        (fun l => absurd l.2 (by omega)) r r'
      exact (by simpa using h1 : r' = r).symm
    refine ⟨finCongr (hl.trans hl'.symm), finCongr hreg, hpair, fun x => ?_,
      fun c => Subsingleton.elim _ _, hsides _ _⟩
    rcases x with q | ⟨i, p⟩
    exacts [q.elim0, p.elim0]
  · -- the regions are the faces of the radial diagram
    have x₀ : ArcEnd (Fin 1) (fun _ => k) k := Sum.inl ⟨0, hk⟩
    have hfib : ∀ x y, D.region x = D.region y ↔ D'.region x = D'.region y := fun x y =>
      ⟨fun hxy => D'.region_eq_of_sameCycle (hperm ▸ hD x y hxy),
        fun hxy => D.region_eq_of_sameCycle (hperm ▸ hD' x y hxy)⟩
    obtain ⟨eR, heR⟩ := exists_equiv_of_surjective
      (D.region_surjective_of_loops_eq_zero hl x₀)
      (D'.region_surjective_of_loops_eq_zero hl' x₀) hfib
    refine ⟨finCongr (hl.trans hl'.symm), eR, hpair, fun x => (heR x).symm, fun c => ?_,
      hsides _ _⟩
    rcases c with _ | i
    · have hq : ((⟨k - 1, by omega⟩ : Fin k) : ℕ) + 1 = k := by
        change k - 1 + 1 = k
        omega
      rw [← D'.region_base.1 ⟨k - 1, by omega⟩ hq, ← D.region_base.1 ⟨k - 1, by omega⟩ hq, heR]
    · rw [← D'.region_base.2 i ⟨0, hk⟩ rfl, ← D.region_base.2 i ⟨0, hk⟩ rfl, heR]

/-- All marked points of a diagram with the radial wiring diagram lie on one connected piece. -/
theorem ball_eq_of_radial {k : ℕ} (D : ArcDiagram (Fin 1) (fun _ => k) k)
    (h : D = ArcDiagram.radial k) (x y : ArcEnd (Fin 1) (fun _ => k) k) :
    D.ball (ArcDiagram.circle x) (Fintype.card (Fin 1)) =
      D.ball (ArcDiagram.circle y) (Fintype.card (Fin 1)) := by
  subst h
  have key : ∀ q : Fin k, (ArcDiagram.radial k).ball none (Fintype.card (Fin 1)) =
      (ArcDiagram.radial k).ball (some 0) (Fintype.card (Fin 1)) := fun q =>
    (ArcDiagram.radial k).ball_eq_of_adj ⟨Sum.inl q, rfl, rfl⟩
  rcases x with q | ⟨i, p⟩ <;> rcases y with q' | ⟨i', p'⟩
  · rfl
  · obtain rfl : i' = 0 := Subsingleton.elim _ _
    exact key q
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    exact (key q').symm
  · obtain rfl : i = i' := Subsingleton.elim _ _
    rfl

/-- For the radial wiring diagram, following an arc and passing to the next marked point of the
circle, twice, returns to the starting point: every face has two marked points. -/
theorem rotPerm_mul_pairPerm_mul_self_of_radial {k : ℕ}
    (D : PlanarArcCode (Fin 1) (fun _ => k) k) (h : D.toArcDiagram = ArcDiagram.radial k) :
    (ArcDiagram.rotPerm (Fin 1) (fun _ => k) k * D.toArcDiagram.pairPerm) *
      (ArcDiagram.rotPerm (Fin 1) (fun _ => k) k * D.toArcDiagram.pairPerm) = 1 := by
  have hpair : ∀ z, D.toArcDiagram.pair z = (ArcDiagram.radial k).pair z := fun z => by rw [h]
  refine Equiv.ext fun z => ?_
  show ArcDiagram.rotPerm (Fin 1) (fun _ => k) k (D.toArcDiagram.pair
    (ArcDiagram.rotPerm (Fin 1) (fun _ => k) k (D.toArcDiagram.pair z))) = z
  rw [hpair, hpair]
  rcases z with q | ⟨i, p⟩
  · show (Sum.inl ((finRotate k).symm (finRotate k q)) : ArcEnd (Fin 1) (fun _ => k) k) =
      Sum.inl q
    rw [Equiv.symm_apply_apply]
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    show (Sum.inr ⟨0, finRotate k ((finRotate k).symm p)⟩ : ArcEnd (Fin 1) (fun _ => k) k) =
      Sum.inr ⟨0, p⟩
    rw [Equiv.apply_symm_apply]

/-- For the radial wiring diagram, two marked points of the hole that lie on one face are
equal. -/
theorem eq_of_sameCycle_of_radial {k : ℕ} (D : PlanarArcCode (Fin 1) (fun _ => k) k)
    (h : D.toArcDiagram = ArcDiagram.radial k) (u v : Fin k)
    (hc : (ArcDiagram.rotPerm (Fin 1) (fun _ => k) k * D.toArcDiagram.pairPerm).SameCycle
      (Sum.inr ⟨0, u⟩) (Sum.inr ⟨0, v⟩)) : u = v := by
  have hpair : ∀ z, D.toArcDiagram.pair z = (ArcDiagram.radial k).pair z := fun z => by rw [h]
  have hsq := rotPerm_mul_pairPerm_mul_self_of_radial D h
  obtain ⟨n, hn⟩ := hc
  obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' n
  · rw [zpow_mul, zpow_two, hsq, one_zpow] at hn
    simpa using hn
  · rw [zpow_add_one, zpow_mul, zpow_two, hsq, one_zpow, one_mul] at hn
    have h1 : (ArcDiagram.rotPerm (Fin 1) (fun _ => k) k * D.toArcDiagram.pairPerm)
        (Sum.inr ⟨0, u⟩) =
        Sum.inl ((finRotate k).symm u) := by
      show ArcDiagram.rotPerm (Fin 1) (fun _ => k) k (D.toArcDiagram.pair (Sum.inr ⟨0, u⟩)) = _
      rw [hpair]
      rfl
    rw [h1] at hn
    exact (Sum.inl_ne_inr hn).elim

/-- In a diagram with the radial wiring diagram the pieces of the boundary of the hole that end
at different marked points border different regions. -/
theorem eq_of_region_eq_of_radial {k : ℕ} (D : PlanarArcCode (Fin 1) (fun _ => k) k)
    (h : D.toArcDiagram = ArcDiagram.radial k) (u v : Fin k)
    (huv : D.region (Sum.inr ⟨0, u⟩) = D.region (Sum.inr ⟨0, v⟩)) : u = v :=
  eq_of_sameCycle_of_radial D h u v
    (D.sameCycle_of_region_eq (ball_eq_of_radial D.toArcDiagram h _ _) huv)

/-- Two planar arc diagrams with the radial wiring diagram are records of one diagram. -/
theorem iso_of_radial {k : ℕ} (D D' : PlanarArcCode (Fin 1) (fun _ => k) k)
    (h : D.toArcDiagram = ArcDiagram.radial k) (h' : D'.toArcDiagram = ArcDiagram.radial k) :
    D.Iso D' :=
  iso_of_radial_of_sameCycle D D' h h'
    (fun x y hxy => D.sameCycle_of_region_eq (ball_eq_of_radial D.toArcDiagram h x y) hxy)
    (fun x y hxy => D'.sameCycle_of_region_eq (ball_eq_of_radial D'.toArcDiagram h' x y) hxy)

end PlanarArcCode

end BarNatan
