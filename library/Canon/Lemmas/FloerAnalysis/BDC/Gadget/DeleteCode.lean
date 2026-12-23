/-
The code that is left when some crossings of a nice code are deleted.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.Counts
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.StripDelete

/-!
# The code without deletable crossings

Let `e` number the crossings that are kept when deletable crossings of a nice code are left out.
The corners of the new code are those of the old one at kept crossings, and its basepoint consists
of the regions through the starts of the lines with a corner at the old basepoint.  The new code
is nice, its generators are the old ones at kept crossings, and its domains of index one are the
flat functions of index one of the old code.

## Main definitions

* `FloerAnalysis.Gadget.deleteBase`: the corners of the new basepoint.

## Main results

* `FloerAnalysis.Gadget.mem_deleteBase_iff`: the new basepoint.
* `FloerAnalysis.Gadget.IsDeletable.hasBigonSquareFaces_deleteEdge`: the new code is nice.
* `FloerAnalysis.Gadget.isGenerator_image_iff`: its generators.
* `FloerAnalysis.Gadget.IsDeletable.ncard_indexOne_deleteEdge`: its domains of index one.
* `FloerAnalysis.Gadget.IsDeletable.flatOne_le_one`: flat functions of index one take the values
  zero and one only.
-/

open Finset Function HeegaardFloer

namespace FloerAnalysis.Gadget

open CodeDarts (IsDartCode codeMap endColour)

variable {m m' g : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
  {hc : IsDartCode edge circ} {P : Finset (Fin m × ZMod 4)} {e : Fin m' → Fin m}

/-- A dart of the code without some crossings, in the whole code. -/
def liftDart (e : Fin m' → Fin m) (d : Fin m' × ZMod 4) : Fin m × ZMod 4 :=
  (e d.1, d.2)

open scoped Classical in
/-- The basepoint of the code without the crossings outside the range of `e`: the corners reached
from the start of a line with a corner at the basepoint. -/
noncomputable def deleteBase (hc : IsDartCode edge circ) (e : Fin m' → Fin m)
    (P : Finset (Fin m × ZMod 4)) : Finset (Fin m' × ZMod 4) :=
  univ.filter fun d => ∃ x ∈ P, endColour x = true ∧
    ∃ n : ℕ, (skipNext hc (Set.range e))^[n] (start hc (Set.range e) x) = liftDart e d

theorem liftDart_injective (he : Injective e) : Injective (liftDart e) :=
  fun _ _ h => Prod.ext (he (congrArg Prod.fst h)) (congrArg Prod.snd h :)

@[simp] theorem endColour_liftDart (d : Fin m' × ZMod 4) :
    endColour (liftDart e d) = endColour d :=
  rfl

theorem exists_liftDart_eq {u : Fin m × ZMod 4} (hu : u.1 ∈ Set.range e) :
    ∃ d, liftDart e d = u :=
  let ⟨p, hp⟩ := hu
  ⟨(p, u.2), Prod.ext hp rfl⟩

/-! ### Regions -/

/-- The next corner in the code without some crossings. -/
theorem liftDart_faceNext (hR : MeetsCircles circ (Set.range e)) (d : Fin m' × ZMod 4) :
    liftDart e (faceNext (deleteEdge e hR (hc := hc)) d) =
      skipNext hc (Set.range e) (liftDart e d) := by
  have h := lift_deleteEdge (hc := hc) e hR d
  exact Prod.ext (congrArg Prod.fst h :) (congrArg (fun z => z.2 - 1) h :)

theorem liftDart_faceNext_iterate (hR : MeetsCircles circ (Set.range e)) (n : ℕ)
    (d : Fin m' × ZMod 4) :
    liftDart e ((faceNext (deleteEdge e hR (hc := hc)))^[n] d) =
      (skipNext hc (Set.range e))^[n] (liftDart e d) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', iterate_succ_apply', liftDart_faceNext, ih]

section Base

variable (hR : MeetsCircles circ (Set.range e)) (he : Injective e)
include hR he

/-- The new basepoint consists of the regions through the starts of lines at the old one. -/
theorem mem_deleteBase_iff (d : Fin m' × ZMod 4) :
    d ∈ deleteBase hc e P ↔ ∃ x ∈ P, endColour x = true ∧
      ∃ a, liftDart e a = start hc (Set.range e) x ∧
        d ∈ faceOf (deleteEdge e hR (hc := hc)) a := by
  classical
  have hedge := (isDartCode_deleteEdge (hc := hc) e hR he).edge_edge
  rw [deleteBase, mem_filter]
  simp only [mem_univ, true_and]
  refine exists_congr fun x => and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun ⟨n, hn⟩ => ?_, fun ⟨a, ha, hd⟩ => ?_⟩
  · obtain ⟨a, ha⟩ := exists_liftDart_eq (start_mem (hc := hc) hR x)
    refine ⟨a, ha, (mem_faceOf_iff hedge).2 ⟨n, liftDart_injective he ?_⟩⟩
    rw [liftDart_faceNext_iterate, ha, hn]
  · obtain ⟨n, rfl⟩ := (mem_faceOf_iff hedge).1 hd
    exact ⟨n, by rw [liftDart_faceNext_iterate, ha]⟩

/-- The new basepoint lies in a union of regions. -/
theorem faceNext_mem_deleteBase (d : Fin m' × ZMod 4) :
    faceNext (deleteEdge e hR (hc := hc)) d ∈ deleteBase hc e P ↔ d ∈ deleteBase hc e P := by
  have hedge := (isDartCode_deleteEdge (hc := hc) e hR he).edge_edge
  rw [mem_deleteBase_iff hR he, mem_deleteBase_iff hR he]
  refine exists_congr fun x => and_congr_right fun _ => and_congr_right fun _ =>
    exists_congr fun a => and_congr_right fun _ => ?_
  have hnext : faceNext (deleteEdge e hR (hc := hc)) d ∈ faceOf (deleteEdge e hR (hc := hc)) d :=
    (mem_faceOf_iff hedge).2 ⟨1, rfl⟩
  constructor
  · intro h
    rw [← CodeDarts.faceOf_eq_of_mem hedge h, CodeDarts.faceOf_eq_of_mem hedge hnext]
    exact CodeDarts.mem_faceOf_self hedge d
  · intro h
    rw [← CodeDarts.faceOf_eq_of_mem hedge h]
    exact hnext

end Base

variable (hd : IsDeletable hc (Set.range e) P) (he : Injective e)
include hd he

theorem IsDeletable.faceNext_four {d : Fin m' × ZMod 4} (hcol : endColour d = true)
    (hd' : d ∉ deleteBase hc e P) :
    faceNext (deleteEdge e hd.meets (hc := hc))
      (faceNext (deleteEdge e hd.meets (hc := hc))
        (faceNext (deleteEdge e hd.meets (hc := hc))
          (faceNext (deleteEdge e hd.meets (hc := hc)) d))) = d := by
  classical
  refine liftDart_injective he ?_
  simp only [liftDart_faceNext]
  refine hd.skipNext_four (z := liftDart e d) ⟨d.1, rfl⟩ hcol fun u hu hs huP => hd' ?_
  exact mem_filter.2 ⟨mem_univ _, u, huP, hu, 0, hs⟩

/-- **The code without deletable crossings is nice.** -/
theorem IsDeletable.hasBigonSquareFaces_deleteEdge :
    HasBigonSquareFaces (deleteEdge e hd.meets (hc := hc)) (deleteBase hc e P) := by
  have hc' := isDartCode_deleteEdge (hc := hc) e hd.meets he
  intro d hdP
  set f := faceNext (deleteEdge e hd.meets (hc := hc)) with hf
  have hinj : Injective f := faceNext_injective hc'.edge_edge
  have hper : IsPeriodicPt f 4 d := by
    show f (f (f (f d))) = d
    cases hcol : endColour d
    · refine hinj (hd.faceNext_four he ?_ fun h =>
        hdP ((faceNext_mem_deleteBase hd.meets he d).1 h))
      rw [endColour_faceNext hc', hcol]
      rfl
    · exact hd.faceNext_four he hcol hdP
  rw [CodeDarts.card_faceOf hc'.edge_edge]
  have hdvd := hper.minimalPeriod_dvd
  have hle := Nat.le_of_dvd (by norm_num) hdvd
  have hpos : 0 < minimalPeriod f d := hper.minimalPeriod_pos (by norm_num)
  have hne : minimalPeriod f d ≠ 1 := by
    rw [Ne, minimalPeriod_eq_one_iff_isFixedPt]
    intro h
    have h' := endColour_faceNext hc' d
    rw [show faceNext (deleteEdge e hd.meets (hc := hc)) d = d from h] at h'
    simp at h'
  rw [← hf]
  interval_cases hi : minimalPeriod f d <;> omega

omit hd

/-- The generators at kept crossings are the generators of the code without the others. -/
theorem isGenerator_image_iff (x : Finset (Fin m')) :
    IsGenerator circ (x.image e) ↔ IsGenerator (fun p => circ (e p.1, p.2)) x := by
  refine forall₂_congr fun s i => ?_
  rw [filter_image, card_image_of_injective _ he]

omit he

/-- A generator at kept crossings comes from the code without the others. -/
theorem exists_image_eq {x : Finset (Fin m)} (hx : (x : Set (Fin m)) ⊆ Set.range e) :
    ∃ x' : Finset (Fin m'), x'.image e = x := by
  classical
  exact ⟨univ.filter fun p => e p ∈ x, Finset.ext fun q => ⟨fun hq => by
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hq
      exact (mem_filter.1 hp).2,
    fun hq => by
      obtain ⟨p, rfl⟩ := hx hq
      exact mem_image.2 ⟨p, mem_filter.2 ⟨mem_univ _, hq⟩, rfl⟩⟩⟩

/-! ### Functions on the corners of the new code -/

open scoped Classical in
/-- A function on the corners of the new code, as one on the old corners. -/
noncomputable def liftFun (e : Fin m' → Fin m) (G : Fin m' × ZMod 4 → ℤ) :
    Fin m × ZMod 4 → ℤ :=
  Function.extend (liftDart e) G 0

theorem liftFun_apply (he : Injective e) (G : Fin m' × ZMod 4 → ℤ) (d : Fin m' × ZMod 4) :
    liftFun e G (liftDart e d) = G d := by
  classical
  exact (liftDart_injective he).extend_apply G 0 d

/-- Values at the kept crossings determine the filled function. -/
theorem fill_congr {K : Set (Fin m)} (hK : MeetsCircles circ K) {G G' : Fin m × ZMod 4 → ℤ}
    (h : ∀ u : Fin m × ZMod 4, u.1 ∈ K → G u = G' u) : fill hc K G = fill hc K G' := by
  funext d
  rw [fill, fill]
  split_ifs <;> exact h _ (start_mem hK _)

/-- Without jumps across upper corners, the bigons have equal values at both colours. -/
theorem two_mul_sum_upper_bigons {D : Fin m × ZMod 4 → ℤ}
    (hD : ∀ d, endColour d = true → D (faceNext edge d) = D d)
    (hc : IsDartCode edge circ) :
    (∑ h with faceNext edge (faceNext edge h) = h, D h) =
      2 * ∑ h with endColour h = true ∧ faceNext edge (faceNext edge h) = h, D h := by
  classical
  rw [← sum_filter_add_sum_filter_not
    (univ.filter fun h => faceNext edge (faceNext edge h) = h) (fun h => endColour h = true) D,
    two_mul, filter_filter, filter_filter]
  congr 1
  · exact sum_congr (filter_congr fun h _ => and_comm) fun _ _ => rfl
  · refine (sum_nbij (faceNext edge) ?_ ?_ ?_ ?_).symm
    · intro h hh
      simp only [mem_filter, mem_univ, true_and] at hh ⊢
      refine ⟨congrArg (faceNext edge) hh.2, ?_⟩
      rw [endColour_faceNext hc, hh.1]
      decide
    · exact (faceNext_injective hc.edge_edge).injOn
    · intro h hh
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, Bool.not_eq_true] at hh
      refine ⟨faceNext edge h, ?_, hh.1⟩
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      exact ⟨by rw [endColour_faceNext hc, hh.2]; rfl, congrArg (faceNext edge) hh.1⟩
    · intro h hh
      exact (hD h (mem_filter.1 hh).2.1).symm

include hd he

/-- A function constant on the new regions and zero at the new basepoint is kept invariant. -/
theorem IsDeletable.isKeptInvariant_liftFun {G : Fin m' × ZMod 4 → ℤ}
    (hf : ∀ d, G (faceNext (deleteEdge e hd.meets (hc := hc)) d) = G d)
    (hz : ∀ d ∈ deleteBase hc e P, G d = 0) :
    IsKeptInvariant hc (Set.range e) P (liftFun e G) := by
  classical
  refine ⟨fun u hu => ?_, fun x hx hcol => ?_⟩
  · obtain ⟨d, rfl⟩ := exists_liftDart_eq hu
    rw [← liftDart_faceNext (hc := hc) hd.meets, liftFun_apply he, liftFun_apply he, hf]
  · obtain ⟨d, hd'⟩ := exists_liftDart_eq (start_mem (hc := hc) hd.meets x)
    rw [← hd', liftFun_apply he]
    exact hz d (mem_filter.2 ⟨mem_univ _, x, hx, hcol, 0, hd'.symm⟩)

/-- Filling in and restricting gives the function back. -/
theorem IsDeletable.fill_liftFun_liftDart {G : Fin m' × ZMod 4 → ℤ}
    (hf : ∀ d, G (faceNext (deleteEdge e hd.meets (hc := hc)) d) = G d)
    (hz : ∀ d ∈ deleteBase hc e P, G d = 0) (d : Fin m' × ZMod 4) :
    fill hc (Set.range e) (liftFun e G) (liftDart e d) = G d := by
  rw [hd.fill_of_mem (hd.isKeptInvariant_liftFun he hf hz) ⟨d.1, rfl⟩, liftFun_apply he]

/-- Restricting a flat function and filling in gives it back. -/
theorem IsDeletable.fill_liftFun_comp {D : Fin m × ZMod 4 → ℤ}
    (hD : IsFlat edge (Set.range e) P D) :
    fill hc (Set.range e) (liftFun e (D ∘ liftDart e)) = D := by
  rw [fill_congr (hc := hc) hd.meets (G' := D) fun u hu => ?_, hD.fill_eq hd.meets]
  obtain ⟨d, rfl⟩ := exists_liftDart_eq hu
  exact liftFun_apply he _ d

omit he in
/-- A flat function is constant on the new regions and vanishes at the new basepoint. -/
theorem IsDeletable.comp_liftDart_invariant {D : Fin m × ZMod 4 → ℤ}
    (hD : IsFlat edge (Set.range e) P D) :
    (∀ d, D (liftDart e (faceNext (deleteEdge e hd.meets (hc := hc)) d)) = D (liftDart e d)) ∧
      ∀ d ∈ deleteBase hc e P, D (liftDart e d) = 0 := by
  classical
  have hG := hD.isKeptInvariant hd
  refine ⟨fun d => ?_, fun d hd' => ?_⟩
  · rw [liftDart_faceNext]
    exact hG.next _ ⟨d.1, rfl⟩
  · obtain ⟨x, hx, hcol, n, hn⟩ := (mem_filter.1 hd').2
    rw [← hn]
    have hall : ∀ n, ((skipNext hc (Set.range e))^[n] (start hc (Set.range e) x)).1 ∈ Set.range e ∧
        D ((skipNext hc (Set.range e))^[n] (start hc (Set.range e) x)) = 0 := by
      intro n
      induction n with
      | zero => exact ⟨start_mem hd.meets x, hG.zero x hx hcol⟩
      | succ n ih =>
        rw [iterate_succ_apply']
        exact ⟨edge_last_mem hd.meets _, (hG.next _ ih.1).trans ih.2⟩
    exact (hall n).2

/-- The index sum of a flat function is that of its restriction. -/
theorem IsDeletable.indexSum_comp_liftDart {D : Fin m × ZMod 4 → ℤ}
    (hD : IsFlat edge (Set.range e) P D) (x y : Finset (Fin m')) :
    DartMap.indexSum (codeMap (isDartCode_deleteEdge (hc := hc) e hd.meets he))
        (fun d => d.1 ∈ x) (fun d => d.1 ∈ y) (D ∘ liftDart e) =
      DartMap.indexSum (codeMap hc) (fun d => d.1 ∈ x.image e) (fun d => d.1 ∈ y.image e) D := by
  classical
  have hc' := isDartCode_deleteEdge (hc := hc) e hd.meets he
  have hinj := liftDart_injective he
  have hinv := hd.comp_liftDart_invariant hD
  have hgen : ∀ z : Finset (Fin m'),
      (∑ d with d.1 ∈ z, D (liftDart e d)) = ∑ d with d.1 ∈ z.image e, D d := by
    intro z
    rw [← sum_image (f := D) fun a _ b _ h => hinj h]
    refine sum_congr (Finset.ext fun u => ?_) fun _ _ => rfl
    simp only [mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨d, h, rfl⟩
      exact ⟨d.1, h, rfl⟩
    · rintro ⟨p, h, hp⟩
      exact ⟨(p, u.2), h, Prod.ext hp rfl⟩
  have hsum : (∑ d with endColour d = true ∧ faceNext (deleteEdge e hd.meets (hc := hc))
        (faceNext (deleteEdge e hd.meets (hc := hc)) d) = d, D (liftDart e d)) =
      ∑ h with endColour h = true ∧ faceNext edge (faceNext edge h) = h, D h := by
    have e1 := hd.sum_bigons (hD.isKeptInvariant hd)
    rw [hD.fill_eq hd.meets] at e1
    rw [e1, ← sum_image (f := D) fun a _ b _ h => hinj h]
    refine sum_congr (Finset.ext fun u => ?_) fun _ _ => rfl
    simp only [mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨d, ⟨h1, h2⟩, rfl⟩
      refine ⟨h1, ⟨d.1, rfl⟩, ?_⟩
      rw [← liftDart_faceNext hd.meets, ← liftDart_faceNext hd.meets, h2]
    · rintro ⟨h1, hu, h2⟩
      obtain ⟨d, rfl⟩ := exists_liftDart_eq hu
      refine ⟨d, ⟨h1, hinj ?_⟩, rfl⟩
      rwa [liftDart_faceNext, liftDart_faceNext]
  simp only [DartMap.indexSum, CodeDarts.codeMap_next, Function.comp_apply]
  rw [hgen, hgen, two_mul_sum_upper_bigons (edge := edge) (fun d => hD.upper d) hc,
    two_mul_sum_upper_bigons (edge := deleteEdge e hd.meets (hc := hc))
      (D := fun d => D (liftDart e d)) (fun d _ => hinv.1 d) hc', hsum]

/-- **The domains of index one of the new code are the flat functions of index one.** -/
noncomputable def IsDeletable.indexOneEquiv (x y : Finset (Fin m')) :
    indexOne (isDartCode_deleteEdge (hc := hc) e hd.meets he) (deleteBase hc e P) x y ≃
      flatOne hc (Set.range e) P (x.image e) (y.image e) where
  toFun G := by
    refine ⟨fill hc (Set.range e) (liftFun e G.1), ?_⟩
    have hf := hd.isFlat_fill (hd.isKeptInvariant_liftFun he G.2.1.1 G.2.1.2.1)
    have hl := hd.fill_liftFun_liftDart he G.2.1.1 G.2.1.2.1
    refine ⟨hf, fun p => ?_, fun d => ?_, ?_⟩
    · by_cases hp : p ∈ Set.range e
      · obtain ⟨q, rfl⟩ := hp
        simp only [he.mem_finset_image]
        rw [show ((e q, (1 : ZMod 4))) = liftDart e (q, 1) from rfl,
          show ((e q, (3 : ZMod 4))) = liftDart e (q, 3) from rfl,
          show ((e q, (0 : ZMod 4))) = liftDart e (q, 0) from rfl,
          show ((e q, (2 : ZMod 4))) = liftDart e (q, 2) from rfl, hl, hl, hl, hl]
        exact G.2.1.2.2 q
      · have hx : ∀ z : Finset (Fin m'), p ∉ z.image e := fun z hz =>
          let ⟨q, _, hq⟩ := mem_image.1 hz; hp ⟨q, hq⟩
        rw [if_neg (hx y), if_neg (hx x), hf.balanced hp, sub_self]
    · rw [fill]
      split_ifs <;>
      · obtain ⟨d', h⟩ := exists_liftDart_eq (start_mem (hc := hc) hd.meets _)
        rw [← h, liftFun_apply he]
        exact G.2.2.1 d'
    · rw [← hd.indexSum_comp_liftDart he hf x y,
        show fill hc (Set.range e) (liftFun e G.1) ∘ liftDart e = G.1 from funext hl]
      exact G.2.2.2
  invFun D := ⟨D.1 ∘ liftDart e, ⟨(hd.comp_liftDart_invariant D.2.1).1,
      (hd.comp_liftDart_invariant D.2.1).2, fun p => by
        simpa only [Function.comp_apply, liftDart, he.mem_finset_image] using D.2.2.1 (e p)⟩,
    fun d => D.2.2.2.1 _, by
      rw [hd.indexSum_comp_liftDart he D.2.1]
      exact D.2.2.2.2⟩
  left_inv G := by
    exact Subtype.ext (funext (hd.fill_liftFun_liftDart he G.2.1.1 G.2.1.2.1))
  right_inv D := by
    exact Subtype.ext (hd.fill_liftFun_comp he D.2.1)

/-- **The counts of domains of index one of the new code.** -/
theorem IsDeletable.ncard_indexOne_deleteEdge (x y : Finset (Fin m')) :
    (indexOne (isDartCode_deleteEdge (hc := hc) e hd.meets he) (deleteBase hc e P) x y).ncard =
      (flatOne hc (Set.range e) P (x.image e) (y.image e)).ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (hd.indexOneEquiv he x y)

/-- **Jumps along one family force a domain of the new code to vanish** when they do so in the old
code and filling in keeps functions without such jumps constant on regions. -/
theorem IsDeletable.eq_zero_of_jumps
    (hjump : ∀ (c : Bool) (f : Fin m × ZMod 4 → ℤ), (∀ d, f (faceNext edge d) = f d) →
      (∀ d ∈ P, f d = 0) → (∀ d, endColour d = c → f (edge d) = f d) → f = 0)
    (hface : ∀ (c : Bool) (G : Fin m × ZMod 4 → ℤ), IsKeptInvariant hc (Set.range e) P G →
      (∀ u : Fin m × ZMod 4, u.1 ∈ Set.range e → endColour u = c →
        G (far hc (Set.range e) u) = G u) →
      ∀ d, fill hc (Set.range e) G (faceNext edge d) = fill hc (Set.range e) G d)
    (c : Bool) (G : Fin m' × ZMod 4 → ℤ)
    (hf : ∀ d, G (faceNext (deleteEdge e hd.meets (hc := hc)) d) = G d)
    (hz : ∀ d ∈ deleteBase hc e P, G d = 0)
    (hG : ∀ d, endColour d = c → G (deleteEdge e hd.meets (hc := hc) d) = G d) : G = 0 := by
  have hk := hd.isKeptInvariant_liftFun he hf hz
  have hfar : ∀ u : Fin m × ZMod 4, u.1 ∈ Set.range e → endColour u = c →
      liftFun e G (far hc (Set.range e) u) = liftFun e G u := by
    intro u hu hcol
    obtain ⟨d, rfl⟩ := exists_liftDart_eq hu
    rw [show far hc (Set.range e) (liftDart e d) =
        liftDart e (deleteEdge e hd.meets (hc := hc) d) from (lift_deleteEdge e hd.meets d).symm,
      liftFun_apply he, liftFun_apply he]
    exact hG d hcol
  have h0 := hjump c _ (hface c _ hk hfar)
    (fun d hdP => (hd.isFlat_fill hk).apply_of_mem hd hdP)
    (fun d hcol => hd.fill_edge hk c (hface c _ hk hfar) hfar hcol)
  funext d
  rw [← hd.fill_liftFun_liftDart he hf hz d, h0]
  rfl

/-- **Flat functions of index one take the values zero and one only.** -/
theorem IsDeletable.flatOne_le_one
    (hB : IsBinary (isDartCode_deleteEdge (hc := hc) e hd.meets he) (deleteBase hc e P))
    {x y : Finset (Fin m)} (hxK : (x : Set (Fin m)) ⊆ Set.range e)
    (hyK : (y : Set (Fin m)) ⊆ Set.range e) (hx : IsGenerator circ x) (hy : IsGenerator circ y)
    {D : Fin m × ZMod 4 → ℤ} (hD : D ∈ flatOne hc (Set.range e) P x y) (d : Fin m × ZMod 4) :
    D d ≤ 1 := by
  obtain ⟨x', rfl⟩ := exists_image_eq hxK
  obtain ⟨y', rfl⟩ := exists_image_eq hyK
  have h := hB x' y' ((isGenerator_image_iff he x').1 hx) ((isGenerator_image_iff he y').1 hy)
    _ ((hd.indexOneEquiv he x' y').symm ⟨D, hD⟩).2
  rw [← congrFun (hd.fill_liftFun_comp he hD.1) d, fill]
  split_ifs <;>
  · obtain ⟨d', h'⟩ := exists_liftDart_eq (start_mem (hc := hc) hd.meets _)
    rw [← h', liftFun_apply he]
    exact h d'

end FloerAnalysis.Gadget
