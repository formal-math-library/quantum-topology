/-
Pictures with smoothings of crossings in all holes but one.
-/
import Canon.Lemmas.BarNatan.DiskCob3.DrawingCube
import Canon.Lemmas.BarNatan.DiskCob3.OpenStates
import Canon.Lemmas.BarNatan.DiskCob3.PictureTrace
import Canon.Lemmas.BarNatan.DiskCob3.PictureUnit

/-!
# Pictures with one free hole

Smoothings of crossings are placed into all holes of a collared picture but one.  If no closed curve
arises and the free hole is joined to the outer circle, then the ends of the curves tell the result
up to a homeomorphism of the disc, for all curves in the free hole at once.

## Main definitions and results

* `BarNatan.ArcDiagram.fillEnds`: how the curves join the points of the outer circle and of the free
  hole.
* `BarNatan.ArcPicture.exists_image_actCurve_eq`: results whose curves have the same ends.
-/

open Set Metric CategoryTheory

noncomputable section

namespace BarNatan

variable {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {k : ℕ}

/-- A marked point without the name of its hole. -/
def dropHole {κ : Type} (x : ArcEnd κ (fun _ => 4) k) : Fin k ⊕ Fin 4 := Sum.map id (fun y => y.2) x

theorem dropHole_injective : Function.Injective (dropHole (κ := Fin 1) (k := k)) := by
  rintro (a | ⟨a, x⟩) (b | ⟨b, y⟩) h
  · exact congrArg Sum.inl (Sum.inl_injective h)
  · exact absurd h Sum.inl_ne_inr
  · exact absurd h Sum.inr_ne_inl
  · obtain rfl : x = y := Sum.inr_injective h
    obtain rfl : a = b := Subsingleton.elim _ _
    rfl

theorem circle_eq_none {x : ArcEnd (Fin 1) (fun _ => 4) k} (h : (dropHole x).isLeft) :
    ArcDiagram.circle x = none := by
  rcases x with q | y
  exacts [rfl, nomatch h]

theorem dropHole_relabel {n n' : ℕ} (e : Fin n ≃ Fin n') (r : Fin 4)
    (x : ArcEnd (Fin n) (fun _ => 4) k) :
    dropHole (TangleDiagram.relabel e (fun _ => r) x) = Sum.map id (· + r) (dropHole x) := by
  rcases x with q | y <;> rfl

namespace ArcDiagram

/-- All holes but `i` are filled, the hole `j` with the smoothing `t j` of a crossing.  The curve
that starts at a point of the outer circle or of the hole `i` ends, after at most `m` steps, at
another such point. -/
def fillEnds (W : ArcDiagram ι (fun _ => 4) k) (t : ι → Bool) (i : ι) (m : ℕ) (u : Fin k ⊕ Fin 4) :
    Fin k ⊕ Fin 4 :=
  dropHole ((W.fillStep (fillOthers t i))^[m] (W.pair (Sum.map id (fun p => ⟨i, p⟩) u)))

end ArcDiagram

namespace ArcPicture

/-- What is in a hole: a ring with radial arcs if the hole is free, the smoothing `t` of a crossing
if it is filled. -/
def piece (free t : Bool) : ArcPicture (Fin free.toNat) (fun _ => 4) 4 :=
  match free with
  | true => spokes 4
  | false => DiskCob3.crossingPicture t

theorem isCollared_piece : ∀ free t, (piece free t).IsCollared
  | true, _ => isCollared_spokes 4
  | false, t => DiskCob3.isCollared_crossingPicture t

theorem loops_piece : ∀ {free t : Bool} {e : PlanarArcCode (Fin free.toNat) (fun _ => 4) 4},
    (piece free t).IsRecord e → e.toArcDiagram.loops = 0
  | true, _, _, h => congrArg ArcDiagram.loops (toArcDiagram_eq_radial (strictMono_markAngle 4)
      (strictMono_markAngle 4) markAngle_mem markAngle_mem h)
  | false, _, _, h => DiskCob3.loops_crossingPicture h

omit [Fintype ι] in
theorem isFilling_piece {i : ι} {t : ι → Bool}
    {e : ∀ j, PlanarArcCode (Fin (decide (j = i)).toNat) (fun _ => 4) 4}
    (he : ∀ j, (piece (decide (j = i)) (t j)).IsRecord (e j)) :
    ArcDiagram.IsFilling (ArcDiagram.fillOthers t i) fun j => (e j).toArcDiagram := by
  have h1 {j} (h : ArcDiagram.fillOthers t i j = none) : decide (j = i) = true := by
    refine decide_eq_true (by_contra fun hj => ?_)
    rw [ArcDiagram.fillOthers, Function.update_of_ne hj] at h
    exact Option.some_ne_none _ h
  have h2 {j b} (h : ArcDiagram.fillOthers t i j = some b) : decide (j = i) = false ∧ t j = b := by
    by_cases hj : j = i
    · rw [hj, ArcDiagram.fillOthers, Function.update_self] at h
      exact absurd h.symm (Option.some_ne_none _)
    · rw [ArcDiagram.fillOthers, Function.update_of_ne hj] at h
      exact ⟨decide_eq_false hj, Option.some_injective _ h⟩
  have key : ∀ {free t : Bool} {e : PlanarArcCode (Fin free.toNat) (fun _ => 4) 4},
      (piece free t).IsRecord e → ∀ p,
      (free = false → e.toArcDiagram.pair (Sum.inl p) = Sum.inl (smoothedDart t p)) ∧
      (free = true → ∃ j, e.toArcDiagram.pair (Sum.inl p) = Sum.inr ⟨j, p⟩) := by
    rintro (- | -) t e he p
    · exact ⟨fun _ => DiskCob3.pair_crossingPicture he p, fun h => nomatch h⟩
    · refine ⟨fun h => (nomatch h), fun _ => ⟨(0 : Fin 1), ?_⟩⟩
      rw [toArcDiagram_eq_radial (strictMono_markAngle 4) (strictMono_markAngle 4) markAngle_mem
        markAngle_mem he]
      rfl
  refine ⟨fun j => ?_, fun hj => ?_, fun hj p => ?_, fun hj p => (key (he _) p).2 (h1 hj)⟩
  · cases decide (j = i)
    exacts [inferInstanceAs (Subsingleton (Fin 0)), inferInstanceAs (Subsingleton (Fin 1))]
  · rw [(h2 hj).1]
    exact inferInstanceAs (IsEmpty (Fin 0))
  · rw [(key (he _) p).1 (h2 hj).1, (h2 hj).2]

theorem actCurve_piece {S : Set ℂ} (hS : Fits (fun _ : Fin 1 => 4) fun _ => S) :
    ∀ free t, (piece free t).actCurve (fun _ => S) =
      if free then taper (circlePoints 4) 2⁻¹ S else (DiskCob3.crossing true t).curve
  | true, _ => actCurve_spokes hS
  | false, t => by
      change ⋃₀ (DiskCob3.crossingPicture t).arcs ∪ _ = _
      rw [DiskCob3.sUnion_crossingPicture]
      exact (congrArg _ (iUnion_eq_empty.2 fun i : Fin 0 => i.elim0)).trans (union_empty _)

/-- The free hole. -/
def freeHole (i : ι) : (Σ j, Fin (decide (j = i)).toNat) ≃ Fin 1 where
  toFun _ := 0
  invFun _ := ⟨i, ⟨0, by simp⟩⟩
  left_inv := by
    rintro ⟨j, x⟩
    by_cases h : j = i
    · subst h
      have : (x : ℕ) < 1 := by simpa using x.2
      exact congrArg (Sigma.mk j) (Fin.ext (by simp; omega))
    · have := x.2
      simp [h] at this
  right_inv _ := Subsingleton.elim _ _

/-- The picture `P` with smoothings of crossings in all holes but one. -/
theorem exists_filled {P : ArcPicture ι (fun _ => 4) k} (hP : P.IsCollared)
    {c : PlanarArcCode ι (fun _ => 4) k} (h : P.IsRecord c) (hl : c.toArcDiagram.loops = 0) (i : ι)
    (t : ι → Bool) {m : ℕ} (ho : ∀ x, ArcDiagram.isFreeEnd (ArcDiagram.fillOthers t i)
      ((c.toArcDiagram.fillStep (ArcDiagram.fillOthers t i))^[m] x) = true) :
    ∃ (F : ArcPicture (Fin 1) (fun _ => 4) k) (f : PlanarArcCode (Fin 1) (fun _ => 4) k)
      (g : ℂ ≃ₜ ℂ), F.IsCollared ∧ F.IsRecord f ∧ f.toArcDiagram.loops = 0 ∧
      (∀ x, dropHole (f.toArcDiagram.pair x) = c.toArcDiagram.fillEnds t i m (dropHole x)) ∧
      DiskCob3.IsInner g ∧
      ∀ S : Set ℂ, S ⊆ closedBall 0 1 → (∀ w : ℂ, 3 / 4 < ‖w‖ → ‖w‖ ≤ 1 →
        (w ∈ S ↔ w ∈ rays (circlePoints 4))) →
        g '' P.actCurve (Function.update (fun j => (DiskCob3.crossing true (t j)).curve) i S) =
          F.actCurve fun _ => S := by
  have hE := fun j => isCollared_piece (decide (j = i)) (t j)
  obtain ⟨F, hF⟩ := exists_isPlacing_of_angle_eq (D := P)
    (E := fun j => piece (decide (j = i)) (t j)) (freeHole i) fun j p =>
      ((hE j).angle_eq none p).trans (hP.angle_eq (some j) p).symm
  choose e he using fun j => (piece (decide (j = i)) (t j)).exists_isRecord
  obtain ⟨f, hf⟩ := F.exists_isRecord
  have h1 : (3 / 4 : ℝ) < 1 := by norm_num
  have hg : ∀ j, DiskCob3.IsInner (if j = i then stretch h1 else Homeomorph.refl ℂ) := fun j => by
    split_ifs
    exacts [(isTrack_stretchTrack h1).isInner_right, DiskCob3.IsInner.refl]
  have hK := isFilling_piece he
  refine ⟨F, f, P.fill hg, hF.isCollared hP hE, hf, ?_, fun x => ?_, isInner_fill hg,
    fun S hS hS' => ?_⟩
  · rw [hF.toArcDiagram_eq h he hf]
    exact (hK.subst_loops (fun j => loops_piece (he j)) ho).trans hl
  · have h2 := congrArg dropHole (hK.fillEnd_subst_pair (W := c.toArcDiagram)
      (x := ArcDiagram.reindexEndSymm (freeHole i) x) (ho _))
    rw [hF.toArcDiagram_eq h he hf, ArcDiagram.fillEnds]
    have h3 : ArcDiagram.fillEnd (ArcDiagram.reindexEndSymm (freeHole i) x) =
        Sum.map id (fun p => ⟨i, p⟩) (dropHole x) := by rcases x with q | y <;> rfl
    have h4 (y : ArcEnd (Σ j, Fin (decide (j = i)).toNat) (fun _ => 4) k) :
        dropHole (ArcDiagram.reindexEnd (freeHole i) y : ArcEnd (Fin 1) (fun _ => 4) k) =
          dropHole (ArcDiagram.fillEnd y) := by rcases y with q | y <;> rfl
    exact (h4 _).trans (h3 ▸ h2)
  · rw [image_fill_actCurve, ← hF.actCurve_eq hE fun _ => S]
    · refine congrArg P.actCurve (funext fun j => ?_)
      rw [actCurve_piece (fits_of_radial (fun _ => hS) h1 fun _ => hS')]
      by_cases hj : j = i
      · subst hj
        simp [image_stretch h1 hS hS']
      · simp [hj]
    · intro j
      by_cases hj : j = i
      · subst hj
        simpa using hS
      · simpa [hj] using (DiskCob3.crossing true (t j)).subset_closedBall

section Turned

variable {n n' : ℕ} {P : ArcPicture (Fin n) (fun _ => 4) k} (hP : P.IsCollared) (e : Fin n ≃ Fin n')
  (r : Fin n → Fin 4) {d : PlanarArcCode (Fin n) (fun _ => 4) k}
  {d' : PlanarArcCode (Fin n') (fun _ => 4) k} (hd : P.IsRecord d)
  (hd' : (turned hP e r).IsRecord d')

include hd hd'

/-- The arcs of a picture with turned holes. -/
theorem pair_turned (x : ArcEnd (Fin n) (fun _ => 4) k) :
    d'.toArcDiagram.pair (TangleDiagram.relabel e r x) =
      TangleDiagram.relabel e r (d.toArcDiagram.pair x) := by
  obtain ⟨L, R, h⟩ := hd
  obtain ⟨L', R', h'⟩ := hd'
  obtain ⟨A, hA, hx⟩ := h.pair x
  obtain ⟨A', hA', hx'⟩ := h'.pair (TangleDiagram.relabel e r x)
  refine partner_unique hA' hA hx' ?_
  rwa [mark_turned, mark_turned]

/-- The number of closed arcs of a picture with turned holes. -/
theorem loops_turned : d'.toArcDiagram.loops = d.toArcDiagram.loops := by
  obtain ⟨L, R, h⟩ := hd
  obtain ⟨L', R', h'⟩ := hd'
  simpa using h'.closed_arcs.ncard_eq.trans h.closed_arcs.ncard_eq.symm

end Turned

theorem quarter_mul_mem_rays {r : Fin 4} {w : ℂ} :
    quarter r * w ∈ rays (circlePoints 4) ↔ w ∈ rays (circlePoints 4) := by
  rcases eq_or_ne w 0 with rfl | hw
  · rw [mul_zero]
  · rw [mem_rays_iff hw, mem_rays_iff (mul_ne_zero (Circle.coe_ne_zero _) hw), norm_mul,
      Circle.norm_coe, one_mul, mul_div_assoc, quarter_mul_mem_circlePoints]

/-- **Pictures with one free hole are told by the ends of their curves.**  Let smoothings of
crossings be placed into all holes of the collared pictures `P` and `P'` but one, so that no closed
curve arises and the free hole is joined to the outer circle.  If the curves join the same points,
up to `r` quarter turns of the free hole, then one homeomorphism of the disc carries one result to
the other, whatever curve is in the free hole. -/
theorem exists_image_actCurve_eq {P : ArcPicture ι (fun _ => 4) k}
    {P' : ArcPicture ι' (fun _ => 4) k} (hP : P.IsCollared) (hP' : P'.IsCollared)
    {c : PlanarArcCode ι (fun _ => 4) k} {c' : PlanarArcCode ι' (fun _ => 4) k} (h : P.IsRecord c)
    (h' : P'.IsRecord c') (hl : c.toArcDiagram.loops = 0) (hl' : c'.toArcDiagram.loops = 0)
    {i : ι} {t : ι → Bool} {i' : ι'} {t' : ι' → Bool} {m m' : ℕ}
    (ho : ∀ x, ArcDiagram.isFreeEnd (ArcDiagram.fillOthers t i)
      ((c.toArcDiagram.fillStep (ArcDiagram.fillOthers t i))^[m] x) = true)
    (ho' : ∀ x, ArcDiagram.isFreeEnd (ArcDiagram.fillOthers t' i')
      ((c'.toArcDiagram.fillStep (ArcDiagram.fillOthers t' i'))^[m'] x) = true) (r : Fin 4)
    (hr : ∀ u, c'.toArcDiagram.fillEnds t' i' m' (Sum.map id (· + r) u) =
      Sum.map id (· + r) (c.toArcDiagram.fillEnds t i m u))
    (hi : ∃ p, (c.toArcDiagram.fillEnds t i m (Sum.inr p)).isLeft) :
    ∃ g : ℂ ≃ₜ ℂ, DiskCob3.IsInner g ∧ ∀ S S' : Set ℂ, S ⊆ closedBall 0 1 →
      (∀ w : ℂ, 3 / 4 < ‖w‖ → ‖w‖ ≤ 1 → (w ∈ S ↔ w ∈ rays (circlePoints 4))) →
      (∀ w : ℂ, quarter r * w ∈ S ↔ w ∈ S') →
      g '' P.actCurve (Function.update (fun j => (DiskCob3.crossing true (t j)).curve) i S) =
        P'.actCurve (Function.update (fun j => (DiskCob3.crossing true (t' j)).curve) i' S') := by
  obtain ⟨F, f, g, hF, hf, hfl, hW, hg, hgS⟩ := exists_filled hP h hl i t ho
  obtain ⟨F', f', g', hF', hf', hfl', hW', hg', hgS'⟩ := exists_filled hP' h' hl' i' t' ho'
  have hQ := isCollared_turned hF (Equiv.refl (Fin 1)) fun _ => r
  obtain ⟨q, hq⟩ := (turned hF (Equiv.refl (Fin 1)) fun _ => r).exists_isRecord
  have hpair := pair_turned hF _ _ hf hq
  have hiso : f'.Iso q := by
    have key x : f'.toArcDiagram.pair (TangleDiagram.relabel (Equiv.refl _) (fun _ => r) x) =
        q.toArcDiagram.pair (TangleDiagram.relabel (Equiv.refl _) (fun _ => r) x) := by
      apply dropHole_injective
      rw [hW', hpair, dropHole_relabel, dropHole_relabel, hr, hW]
    have hpq : ∀ y, f'.toArcDiagram.pair y = q.toArcDiagram.pair y := by
      intro y
      obtain ⟨x, rfl⟩ := relabel_surjective (Equiv.refl (Fin 1)) (fun _ => r) y
      exact key x
    have hlq : q.toArcDiagram.loops = 0 := by rw [loops_turned hF _ _ hf hq, hfl]
    have hWq : f'.toArcDiagram = q.toArcDiagram :=
      ArcDiagram.ext (fun y => hpq y) (hfl'.trans hlq.symm)
    obtain ⟨p, hp⟩ := hi
    -- The hole is joined to the outer circle.
    have hjoin : ∀ e : PlanarArcCode (Fin 1) (fun _ => 4) k,
        (∀ x, e.toArcDiagram.pair x = q.toArcDiagram.pair x) →
        ∃ z : ArcEnd (Fin 1) (fun _ => 4) k, ArcDiagram.circle z = some 0 ∧
          ArcDiagram.circle (e.toArcDiagram.pair z) = none := by
      intro e he
      refine ⟨TangleDiagram.relabel (Equiv.refl (Fin 1)) (fun _ => r) (Sum.inr ⟨0, p⟩), rfl, ?_⟩
      rw [he, hpair]
      refine circle_eq_none ?_
      rw [dropHole_relabel, Sum.isLeft_map, hW]
      exact hp
    have hrot : ∀ (e : PlanarArcCode (Fin 1) (fun _ => 4) k) (x),
        e.region (ArcDiagram.rotPerm (Fin 1) (fun _ => 4) k (e.toArcDiagram.pair x)) =
          e.region x := by
      intro e x
      have hd := e.2.2.2
      unfold ArcDiagram.IsRegions at hd
      first
        | exact hd.2.1 x
        | exact (hd.2.1 x).symm
    -- Every region is that of an end.
    have hreg : ∀ e : PlanarArcCode (Fin 1) (fun _ => 4) k, e.toArcDiagram.loops = 0 →
        ∀ s : Fin e.regions, ∃ x, e.region x = s := by
      intro e he s
      have hd := e.2.2.2
      unfold ArcDiagram.IsRegions at hd
      obtain ⟨-, -, -, hconn, -⟩ := hd
      classical
      obtain ⟨u, hu⟩ : ∃ u : Fin e.regions → Bool, ∀ s, u s = true ↔ ∃ x, e.region x = s :=
        ⟨fun s => decide (∃ x, e.region x = s), fun s => decide_eq_true_iff⟩
      have hu' : ∀ x, u (e.region x) = true := fun x => (hu (e.region x)).2 ⟨x, rfl⟩
      exact (hu s).1 ((hconn u (fun x => (hu' (e.toArcDiagram.pair x)).trans (hu' x).symm)
        (fun l => (Fin.cast he l).elim0) s (e.region (Sum.inr ⟨0, p⟩))).trans (hu' _))
    -- Ends in the same region lie on the same face, as there are as many faces as regions.
    have hface : ∀ e : PlanarArcCode (Fin 1) (fun _ => 4) k, e.toArcDiagram.loops = 0 →
        (∀ x, e.toArcDiagram.pair x = q.toArcDiagram.pair x) →
        ∀ (n : ℕ) (u : ArcEnd (Fin 1) (fun _ => 4) k → Fin n),
          (∀ x, u (ArcDiagram.rotPerm (Fin 1) (fun _ => 4) k (e.toArcDiagram.pair x)) = u x) →
            ∀ x y, e.region x = e.region y → u x = u y := by
      intro e he hep n u hu x y hxy
      obtain ⟨z, hz, hz'⟩ := hjoin e hep
      have hinv : ∀ x, e.toArcDiagram.pair (e.toArcDiagram.pair x) = x := by
        intro x
        first
          | exact e.1.pairPerm.symm_apply_apply x
          | exact e.1.pair_pair x
          | exact e.1.pair_involutive x
          | exact e.1.involutive x
          | exact e.1.invol x
      -- Two circles are equal or joined by a curve.
      have hnb : ∀ c d : Option (Fin 1), c = d ∨ ∃ x : ArcEnd (Fin 1) (fun _ => 4) k,
          ArcDiagram.circle x = c ∧ ArcDiagram.circle (e.toArcDiagram.pair x) = d := by
        rintro (- | j) (- | l)
        · exact Or.inl rfl
        · exact Or.inr ⟨e.toArcDiagram.pair z, hz', by rw [hinv, hz, Subsingleton.elim l 0]⟩
        · exact Or.inr ⟨z, by rw [hz, Subsingleton.elim j 0], hz'⟩
        · exact Or.inl (congrArg some (Subsingleton.elim j l))
      have hd := e.2.2.2
      unfold ArcDiagram.IsRegions at hd
      obtain ⟨-, -, -, -, heuler⟩ := hd
      unfold ArcDiagram.numFaces at heuler
      unfold ArcDiagram.numPieces at heuler
      have hN : ∀ N l c r : ℕ, N + l + 1 = c + r → l = 0 → c ≤ 1 → N ≤ r := by
        intro N l c r h1 h2 h3
        omega
      have hle := hN _ _ _ _ heuler he (by
        refine Finset.card_le_one.2 fun a ha b hb => ?_
        obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 ha
        obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hb
        first
          | have hball : ∀ c d : Option (Fin 1), d ∈ e.1.ball c (Fintype.card (Fin 1)) := by
              intro c d
              rw [Fintype.card_fin]
              obtain rfl | ⟨x, h1, h2⟩ := hnb c d
              · simp only [ArcDiagram.ball, Function.iterate_one, Finset.mem_union,
                  Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
                  Finset.mem_image, Finset.mem_biUnion, true_and, exists_eq_left, true_or, or_true]
              · have h3 : ArcDiagram.circle (e.toArcDiagram.pair (e.toArcDiagram.pair x)) = c := by
                  rw [hinv, h1]
                have h1' := h1.symm
                have h2' := h2.symm
                have h3' := h3.symm
                simp only [ArcDiagram.ball, Function.iterate_one, Finset.mem_union,
                  Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
                  Finset.mem_image, Finset.mem_biUnion, true_and, exists_eq_left]
                first
                  | exact Or.inr ⟨x, by assumption, by assumption⟩
                  | exact Or.inr ⟨e.toArcDiagram.pair x, by assumption, by assumption⟩
                  | exact Or.inl ⟨x, by assumption, by assumption⟩
                  | exact Or.inl ⟨e.toArcDiagram.pair x, by assumption, by assumption⟩
                  | exact ⟨x, by assumption, by assumption⟩
                  | exact ⟨e.toArcDiagram.pair x, by assumption, by assumption⟩
            exact Finset.ext fun d => ⟨fun _ => hball _ d, fun _ => hball _ d⟩
          | unfold ArcDiagram.ball)
      have hv := card_image_le_numCycles
        (ArcDiagram.rotPerm (Fin 1) (fun _ => 4) k * e.1.pairPerm)
        (fun z => ((e.region z, u z) : Fin e.regions × Fin n))
        fun z => Prod.ext (hrot e z) (hu z)
      have h1 : (Finset.univ.image fun z => ((e.region z, u z) : Fin e.regions × Fin n)).image
          Prod.fst = Finset.univ := by
        refine Finset.eq_univ_iff_forall.2 fun s => ?_
        obtain ⟨z, hz⟩ := hreg e he s
        exact Finset.mem_image.2 ⟨(e.region z, u z),
          Finset.mem_image.2 ⟨z, Finset.mem_univ _, rfl⟩, hz⟩
      have h2 : ((Finset.univ.image fun z =>
          ((e.region z, u z) : Fin e.regions × Fin n)).image Prod.fst).card =
          (Finset.univ.image fun z => ((e.region z, u z) : Fin e.regions × Fin n)).card := by
        refine le_antisymm Finset.card_image_le ?_
        rw [h1, Finset.card_univ, Fintype.card_fin]
        exact hv.trans hle
      have h3 := Finset.card_image_iff.1 h2
      exact congrArg Prod.snd (h3
        (Finset.mem_coe.2 (Finset.mem_image.2 ⟨x, Finset.mem_univ _, rfl⟩))
        (Finset.mem_coe.2 (Finset.mem_image.2 ⟨y, Finset.mem_univ _, rfl⟩)) hxy)
    -- The base points lie in regions of ends.
    have hbase : ∀ a : Option (Fin 1), ∃ z : ArcEnd (Fin 1) (fun _ => 4) k,
        ∀ e : PlanarArcCode (Fin 1) (fun _ => 4) k, e.region z = e.base a := by
      rintro (- | j)
      · obtain ⟨a, -⟩ := Sum.isLeft_iff.1 hp
        have hk : 0 < k := Nat.zero_lt_of_lt a.2
        have hk' : k - 1 < k := Nat.sub_lt hk Nat.one_pos
        refine ⟨Sum.inl (⟨k - 1, hk'⟩ : Fin k), fun e => ?_⟩
        have hd := e.2.2.2
        unfold ArcDiagram.IsRegions at hd
        obtain ⟨-, -, ⟨hb, -⟩, -⟩ := hd
        exact hb ⟨k - 1, hk'⟩ (Nat.sub_add_cancel hk)
      · first
          | exact ⟨Sum.inr ⟨j, (3 : Fin 4)⟩, fun e => by
              have hd := e.2.2.2
              unfold ArcDiagram.IsRegions at hd
              exact hd.2.2.1.2 j (3 : Fin 4) rfl⟩
          | exact ⟨Sum.inr ⟨j, (0 : Fin 4)⟩, fun e => by
              have hd := e.2.2.2
              unfold ArcDiagram.IsRegions at hd
              exact hd.2.2.1.2 j (0 : Fin 4) rfl⟩
    have hfq := hface f' hfl' hpq _ q.region fun x => by
      rw [hpq x]
      exact hrot q x
    have hqf := hface q hlq (fun _ => rfl) _ f'.region fun x => by
      rw [← hpq x]
      exact hrot f' x
    obtain ⟨E, hE⟩ : ∃ E : Fin f'.regions ≃ Fin q.regions,
        ∀ x, E (f'.region x) = q.region x := by
      choose z hz using hreg f' hfl'
      choose z' hz' using hreg q hlq
      exact ⟨⟨fun s => q.region (z s), fun s => f'.region (z' s),
        fun s => (hqf _ _ (hz' _)).trans (hz s),
        fun s => (hfq _ _ (hz _)).trans (hz' s)⟩, fun x => hfq _ _ (hz _)⟩
    have hB : ∀ a, E (f'.base a) = q.base a := by
      intro a
      obtain ⟨z, hz⟩ := hbase a
      rw [← hz f', ← hz q]
      exact hE z
    try unfold PlanarArcCode.Iso
    repeat' first
      | exact hWq
      | exact hWq.symm
      | exact fun x => (hpq x).symm
      | exact E.bijective
      | exact fun x => E.symm_apply_eq.2 (hE x).symm
      | exact fun a => E.symm_apply_eq.2 (hB a).symm
      | exact fun x => (E.symm_apply_eq.2 (hE x).symm).symm
      | exact fun a => (E.symm_apply_eq.2 (hB a).symm).symm
      | exact fun x y => ⟨hfq x y, hqf x y⟩
      | exact hpq
      | exact funext hpq
      | exact hfl'.trans hlq.symm
      | exact hE
      | exact hB
      | exact fun x => (hE x).symm
      | exact fun a => (hB a).symm
      | exact funext hE
      | exact funext hB
      | exact funext fun x => (hE x).symm
      | exact funext fun a => (hB a).symm
      | exact fun l => (Fin.cast hfl' l).elim0
      | exact fun l => (Fin.cast hlq l).elim0
      | refine Exists.intro E ?_
      | refine Exists.intro E.symm ?_
      | refine Exists.intro (finCongr (hfl'.trans hlq.symm)) ?_
      | refine Exists.intro (finCongr (hlq.trans hfl'.symm)) ?_
      | refine Exists.intro (⇑E) ?_
      | refine Exists.intro hWq ?_
      | apply PlanarArcCode.Iso.mk
      | refine Exists.intro (hfl'.trans hlq.symm) ?_
      | refine And.intro ?_ ?_
  obtain ⟨γ, hγ⟩ := hQ.exists_carries hF' hq (hf'.of_iso hiso)
  refine ⟨(g.trans γ).trans g'.symm, (hg.trans hγ.isInner).trans hg'.symm,
    fun S S' hS hSr hSS' => ?_⟩
  have hn (w : ℂ) : ‖quarter r * w‖ = ‖w‖ := by rw [norm_mul, Circle.norm_coe, one_mul]
  have hS' : S' ⊆ closedBall 0 1 := fun w hw => by
    have := hS ((hSS' w).2 hw)
    rwa [mem_closedBall_zero_iff, hn, ← mem_closedBall_zero_iff] at this
  have hSr' : ∀ w : ℂ, 3 / 4 < ‖w‖ → ‖w‖ ≤ 1 → (w ∈ S' ↔ w ∈ rays (circlePoints 4)) :=
    fun w hw hw' => by
      rw [← hSS', hSr _ (by rwa [hn]) (by rwa [hn]), quarter_mul_mem_rays]
  have e : ⇑((g.trans γ).trans g'.symm) = g'.symm ∘ γ ∘ g := rfl
  rw [e, image_comp, image_comp, hgS S hS hSr, ← actCurve_turned hF (Equiv.refl (Fin 1))
    (fun _ => r) (S' := fun _ => S') (fun _ => hSS'), hγ.image_actCurve fun _ => hS',
    ← hgS' S' hS' hSr']
  exact g'.toEquiv.symm_image_image _

end ArcPicture

end BarNatan
