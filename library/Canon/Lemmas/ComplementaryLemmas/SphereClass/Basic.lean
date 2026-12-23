import Canon.Lemmas.ComplementaryLemmas.SphereClass.Suspension

/-!
# Sphere classes

Let `E` be a multiplicative cohomology theory with linear boundary maps. A *sphere class* on a space
`S` with a point `s` is a class `ι` that vanishes at `s` such that, for every space `Y`, the classes
on `Y × S` that vanish on `Y × s` are the products of `ι` with a unique class on `Y`. The suspension
of a sphere class is a sphere class, and the line without the origin has one of degree zero.

## Main definition

* `ComplementaryLemmas.SphereClass.IsSphereClass E s ι`

## Main results

* `ComplementaryLemmas.SphereClass.IsSphereClass.susp`: suspension.
* `ComplementaryLemmas.SphereClass.exists_isSphereClass_line`: the line without the origin.
-/

universe u

open CategoryTheory Opposite TopPair unitInterval

namespace ComplementaryLemmas.SphereClass

variable (E : MultiplicativeCohomologyTheory.{u})

/-- The point. -/
abbrev pt : TopCat.{u} := TopCat.of PUnit

/-- The map to the point. -/
def toPt (Y : TopCat.{u}) : Y ⟶ pt := TopCat.ofHom ⟨fun _ => ⟨⟩, continuous_const⟩

/-- The product of a class on `S` and a class on `Y`. -/
noncomputable def cross {S : Type} [TopologicalSpace S] (Y : TopCat.{u}) {n k m : ℤ} (h : n + k = m)
    (ι : (incl.op ⋙ E.A n).obj (op (times pt S))) :
    (incl.op ⋙ E.A k).obj (op Y) →+ (incl.op ⋙ E.A m).obj (op (times Y S)) :=
  (E.mul _ h (pull E.toCohomologyTheory n (timesMap (toPt Y) S) ι)).comp
    (pull E.toCohomologyTheory k (proj Y S))

/-- The class `ι` of degree `n` on `S` vanishes at the point `s`, and for every space `Y` the
classes on `Y × S` that vanish on `Y × s` are the products of `ι` with a unique class on `Y`. -/
structure IsSphereClass {S : Type} [TopologicalSpace S] (s : S) {n : ℤ}
    (ι : (incl.op ⋙ E.A n).obj (op (times pt S))) : Prop where
  /-- The class vanishes at the point. -/
  pull_slice : pull E.toCohomologyTheory n (slice pt s) ι = 0
  /-- The classes that vanish over the point. -/
  existsUnique (Y : TopCat.{u}) {k m : ℤ} (h : n + k = m)
    (c : (incl.op ⋙ E.A m).obj (op (times Y S)))
    (hc : pull E.toCohomologyTheory m (slice Y s) c = 0) : ∃! x, cross E Y h ι x = c

variable {E}

/-- Products with a sphere class vanish over the point. -/
theorem pull_slice_cross {S : Type} [TopologicalSpace S] {s : S} (Y : TopCat.{u}) {n k m : ℤ}
    (h : n + k = m) {ι : (incl.op ⋙ E.A n).obj (op (times pt S))}
    (hι : pull E.toCohomologyTheory n (slice pt s) ι = 0) (x : (incl.op ⋙ E.A k).obj (op Y)) :
    pull E.toCohomologyTheory m (slice Y s) (cross E Y h ι x) = 0 := by
  refine (E.map_mul (slice Y s) h _ _).trans ?_
  have e : pull E.toCohomologyTheory n (slice Y s)
      (pull E.toCohomologyTheory n (timesMap (toPt Y) S) ι) = 0 := by
    refine (pull_pull E.toCohomologyTheory n _ _ ι).trans ?_
    exact (pull_pull E.toCohomologyTheory n (toPt Y) (slice pt s) ι).symm.trans
      ((congrArg _ hι).trans (map_zero _))
  refine (congrArg (fun q => E.mul Y h q _) e).trans ?_
  rw [map_zero]
  rfl

/-- The suspension of a sphere class is a sphere class. -/
theorem IsSphereClass.susp (hE : IsBoundaryLinear E) {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {e : V} {he : e ≠ 0} {n : ℤ}
    {ι : (incl.op ⋙ E.A n).obj (op (times pt {v : V // v ≠ 0}))} (hι : IsSphereClass E ⟨e, he⟩ ι) :
    IsSphereClass E (equatorPoint e he) (SphereClass.susp V pt E.toCohomologyTheory n ι) where
  pull_slice := pull_slice_susp E.toCohomologyTheory e he n ι
  existsUnique Y k m h c hc := by
    obtain rfl : m = n + k + 1 := by omega
    have key (x : (incl.op ⋙ E.A k).obj (op Y)) :
        cross E Y h (SphereClass.susp V pt E.toCohomologyTheory n ι) x =
          SphereClass.susp V Y E.toCohomologyTheory (n + k) (cross E Y rfl ι x) := by
      refine .trans ?_ (susp_mul hE rfl h _ x).symm
      exact congrArg (fun q => E.mul _ h q _) (pull_timesMap_susp E.toCohomologyTheory (toPt Y) n ι)
    obtain ⟨b, hb, rfl⟩ := exists_susp_eq E.toCohomologyTheory e he (n + k) c hc
    obtain ⟨x, rfl, hx⟩ := hι.existsUnique Y rfl b hb
    refine ⟨x, key x, fun y hy => hx y ?_⟩
    refine sub_eq_zero.1 (eq_zero_of_susp_eq_zero E.toCohomologyTheory e he (n + k) _ ?_ ?_)
    · rw [map_sub, pull_slice_cross Y rfl hι.pull_slice, hb, sub_zero]
    · rw [map_sub, ← key, hy, sub_self]

/-! ### The line without the origin -/

/-- The two points `1` and `-1`. -/
def sign (b : Bool) : {v : ℝ // v ≠ 0} := if b then ⟨-1, by norm_num⟩ else ⟨1, one_ne_zero⟩

/-- Two copies of a space, as a part of the product with the line without the origin. -/
def ofSides (Y : TopCat.{u}) : TopCat.of (Σ _ : ULift.{u} Bool, Y) ⟶ times Y {v : ℝ // v ≠ 0} :=
  TopCat.ofHom ⟨fun q => (q.2, sign q.1.down), continuous_sigma fun b => by fun_prop⟩

/-- The side of a point. -/
noncomputable def sideOf (p : {v : ℝ // v ≠ 0}) : Bool := decide (p.1 < 0)

/-- Near a point all points are on the same side. -/
theorem eventually_sideOf_eq (p : {v : ℝ // v ≠ 0}) : ∀ᶠ q in nhds p, sideOf q = sideOf p := by
  rcases lt_or_gt_of_ne p.2 with h | h
  · filter_upwards [(isOpen_lt continuous_subtype_val continuous_const).mem_nhds h] with q hq
    exact (decide_eq_true hq).trans (decide_eq_true h).symm
  · filter_upwards [(isOpen_lt continuous_const continuous_subtype_val).mem_nhds h] with q hq
    exact (decide_eq_false (not_lt.2 (le_of_lt hq))).trans
      (decide_eq_false (not_lt.2 (le_of_lt h))).symm

/-- The product with the line without the origin has two sides. -/
noncomputable def toSides (Y : TopCat.{u}) :
    times Y {v : ℝ // v ≠ 0} ⟶ TopCat.of (Σ _ : ULift.{u} Bool, Y) :=
  TopCat.ofHom ⟨fun p => ⟨⟨sideOf p.2⟩, p.1⟩, continuous_iff_continuousAt.2 fun p => by
    have h : Continuous fun q : times Y {v : ℝ // v ≠ 0} =>
        (⟨⟨sideOf p.2⟩, q.1⟩ : Σ _ : ULift.{u} Bool, Y) := continuous_sigmaMk.comp continuous_fst
    refine h.continuousAt.congr ?_
    filter_upwards [continuous_snd.continuousAt.eventually (eventually_sideOf_eq p.2)] with q hq
    rw [hq]⟩

/-- The segment from a point to the chosen point on its side does not meet the origin. -/
theorem segment_ne_zero (t : I) (p : {v : ℝ // v ≠ 0}) :
    (1 - t) * (sign (sideOf p)).1 + t * p.1 ≠ 0 := by
  have ht := t.2.1
  have ht' := t.2.2
  rcases lt_or_gt_of_ne p.2 with h | h
  · have hs : (sign (sideOf p)).1 = -1 := by
      rw [sideOf, decide_eq_true h]
      rfl
    rw [hs]
    rcases ht.eq_or_lt with h₀ | h₀
    · rw [← h₀]
      norm_num
    · have := mul_neg_of_pos_of_neg h₀ h
      exact ne_of_lt (by linarith)
  · have hs : (sign (sideOf p)).1 = 1 := by
      rw [sideOf, decide_eq_false (not_lt.2 (le_of_lt h))]
      rfl
    rw [hs]
    rcases ht.eq_or_lt with h₀ | h₀
    · rw [← h₀]
      norm_num
    · have := mul_pos h₀ h
      exact ne_of_gt (by linarith)

/-- The sides contract to the points `1` and `-1`. -/
theorem homotopic_sides (Y : TopCat.{u}) : (toSides Y ≫ ofSides Y).hom.Homotopic
    (𝟙 (times Y {v : ℝ // v ≠ 0}) : _ ⟶ times Y {v : ℝ // v ≠ 0}).hom := by
  have hc : Continuous fun p : times Y {v : ℝ // v ≠ 0} => (sign (sideOf p.2)).1 :=
    continuous_subtype_val.comp
      (continuous_snd.comp (((toSides Y ≫ ofSides Y).hom.continuous)))
  refine ⟨⟨⟨fun q => (q.2.1, ⟨_, segment_ne_zero q.1 q.2.2⟩), ?_⟩, fun p => ?_, fun p => ?_⟩⟩
  · have := hc.comp (continuous_snd : Continuous fun q : I × times Y {v : ℝ // v ≠ 0} => q.2)
    fun_prop
  · refine Prod.ext rfl (Subtype.ext ?_)
    change (1 - 0) * (sign (sideOf p.2)).1 + 0 * p.2.1 = (sign (sideOf p.2)).1
    ring
  · refine Prod.ext rfl (Subtype.ext ?_)
    change (1 - 1) * (sign (sideOf p.2)).1 + 1 * p.2.1 = p.2.1
    ring

/-- A class on the product with the line without the origin is given by its values at `1` and
`-1`. -/
theorem existsUnique_sides (E : CohomologyTheory.{u}) (m : ℤ) (Y : TopCat.{u})
    (a : Bool → (incl.op ⋙ E.A m).obj (op Y)) :
    ∃! c, ∀ b, pull E m (slice Y (sign b)) c = a b := by
  have hadd := E.additive m (ULift.{u} Bool) fun _ => Y
  obtain ⟨d, hd⟩ := hadd.2 fun b => a b.down
  refine ⟨pull E m (toSides Y) d, fun b => ?_, fun c hc => ?_⟩
  · have hb : sideOf (sign b) = b := by
      cases b
      · exact decide_eq_false (by
          change ¬ (1 : ℝ) < 0
          norm_num)
      · exact decide_eq_true (by
          change (-1 : ℝ) < 0
          norm_num)
    have e : slice Y (sign b) ≫ toSides Y =
        TopCat.sigmaι.{u, u} (fun _ : ULift.{u} Bool => Y) ⟨b⟩ :=
      TopCat.hom_ext (ContinuousMap.ext fun y =>
        congrArg (fun b => (Sigma.mk (ULift.up b) y : Σ _ : ULift.{u} Bool, Y)) hb)
    rw [pull_pull, e]
    exact congrFun hd ⟨b⟩
  · have h : pull E m (ofSides Y) c = d := by
      refine hadd.1 ((funext fun b => ?_).trans hd.symm)
      exact (pull_pull E m (TopCat.sigmaι.{u, u} (fun _ : ULift.{u} Bool => Y) b)
        (ofSides Y) c).trans (hc b.down)
    rw [← h, pull_pull, pull_eq_of_homotopic E m (homotopic_sides Y) c]
    exact (pull_id E m c).symm

/-- The class on the line without the origin that vanishes at `1` and is the unit at `-1` is a
sphere class of degree zero. -/
theorem exists_isSphereClass_line :
    ∃ ι : (incl.op ⋙ E.A 0).obj (op (times pt {v : ℝ // v ≠ 0})),
      IsSphereClass E (sign false) ι := by
  obtain ⟨ι, hι, -⟩ := existsUnique_sides E.toCohomologyTheory 0 pt
    fun b => if b then E.one pt else 0
  refine ⟨ι, hι false, fun Y k m h c hc => ?_⟩
  obtain rfl : k = m := by omega
  have key (x : (incl.op ⋙ E.A k).obj (op Y)) :
      pull E.toCohomologyTheory k (slice Y (sign true)) (cross E Y h ι x) = x := by
    refine (E.map_mul (slice Y (sign true)) h _ _).trans ?_
    have h₁ : pull E.toCohomologyTheory 0 (slice Y (sign true))
        (pull E.toCohomologyTheory 0 (timesMap (toPt Y) _) ι) = E.one Y := by
      refine (pull_pull E.toCohomologyTheory 0 _ _ ι).trans ?_
      exact (pull_pull E.toCohomologyTheory 0 (toPt Y) (slice pt (sign true)) ι).symm.trans
        ((congrArg _ (hι true)).trans (E.map_one (toPt Y)))
    have h₂ : pull E.toCohomologyTheory k (slice Y (sign true))
        (pull E.toCohomologyTheory k (proj Y {v : ℝ // v ≠ 0}) x) = x :=
      (pull_pull E.toCohomologyTheory k _ _ x).trans (pull_id E.toCohomologyTheory k x)
    exact (congrArg₂ (fun q q' => E.mul Y h q q') h₁ h₂).trans (E.one_mul Y h x)
  refine ⟨pull E.toCohomologyTheory k (slice Y (sign true)) c, ?_, fun x hx => ?_⟩
  · refine (existsUnique_sides E.toCohomologyTheory k Y fun b =>
      pull E.toCohomologyTheory k (slice Y (sign b)) c).unique (fun b => ?_) fun b => rfl
    cases b
    · exact (pull_slice_cross Y h (hι false) _).trans hc.symm
    · exact key _
  · exact (key x).symm.trans (congrArg _ hx)

end ComplementaryLemmas.SphereClass
