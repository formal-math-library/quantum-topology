import Canon.Lemmas.ComplementaryLemmas.SphereClass.MayerVietoris
import Mathlib.Analysis.Normed.Module.Basic

/-!
# The suspension isomorphism

Let `V` be a normed space. The product of a space `Y` with the complement of the origin in `V × ℝ`
is covered by the parts off the two halves of the axis `0 × ℝ`. Each part contracts to a copy of
`Y`, and their intersection to the product of `Y` with the complement of the origin in `V`. So the
boundary maps of Mayer and Vietoris give an isomorphism between the classes of degree `n` on
`Y × (V - 0)` that vanish over a point and the classes of degree `n + 1` on `Y × (V × ℝ - 0)` that
vanish over this point.

## Main definition

* `ComplementaryLemmas.SphereClass.susp`: the suspension of a class.

## Main results

* `ComplementaryLemmas.SphereClass.eq_zero_of_susp_eq_zero`, `ComplementaryLemmas.SphereClass.exists_susp_eq` and
  `ComplementaryLemmas.SphereClass.pull_slice_susp`: the suspension isomorphism.
* `ComplementaryLemmas.SphereClass.pull_timesMap_susp`: naturality.
* `ComplementaryLemmas.SphereClass.susp_mul`: linearity over the classes of `Y`.
-/

universe u

open CategoryTheory Opposite TopPair GeneralizedCohomologyTheory unitInterval

namespace ComplementaryLemmas.SphereClass

/-- The product of a space with a space in the universe of the real numbers. -/
abbrev times (Y : TopCat.{u}) (S : Type) [TopologicalSpace S] : TopCat.{u} := TopCat.of (Y × S)

/-- The copy of a space over a point of the other factor. -/
def slice (Y : TopCat.{u}) {S : Type} [TopologicalSpace S] (s : S) : Y ⟶ times Y S :=
  TopCat.ofHom ⟨fun y => (y, s), by fun_prop⟩

/-- The first projection. -/
def proj (Y : TopCat.{u}) (S : Type) [TopologicalSpace S] : times Y S ⟶ Y :=
  TopCat.ofHom ⟨fun p => p.1, by fun_prop⟩

/-- The map of products that is induced by a map of the first factors. -/
def timesMap {Y Y' : TopCat.{u}} (t : Y ⟶ Y') (S : Type) [TopologicalSpace S] :
    times Y S ⟶ times Y' S :=
  TopCat.ofHom ⟨fun p => (t p.1, p.2), by fun_prop⟩

variable (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (Y : TopCat.{u})

/-- The lower half of the axis. -/
def lower : Set (times Y {w : V × ℝ // w ≠ 0}) := {p | p.2.1.1 = 0 ∧ p.2.1.2 < 0}

/-- The complement of the upper half of the axis. -/
def offUpper : Set (times Y {w : V × ℝ // w ≠ 0}) := {p | p.2.1.1 = 0 → p.2.1.2 < 0}

omit [NormedSpace ℝ V] in
/-- The two sets satisfy the condition of excision. -/
theorem closure_lower_subset : closure (lower V Y) ⊆ interior (offUpper V Y) := by
  have h₁ : Continuous fun p : times Y {w : V × ℝ // w ≠ 0} => p.2.1.1 := by fun_prop
  have h₂ : Continuous fun p : times Y {w : V × ℝ // w ≠ 0} => p.2.1.2 := by fun_prop
  have ho : IsOpen (offUpper V Y) := by
    have : offUpper V Y = {p | p.2.1.1 ≠ 0} ∪ {p | p.2.1.2 < 0} :=
      Set.ext fun p => imp_iff_not_or
    rw [this]
    exact (isOpen_ne_fun h₁ continuous_const).union (isOpen_lt h₂ continuous_const)
  have hc : lower V Y = {p | p.2.1.1 = 0 ∧ p.2.1.2 ≤ 0} := by
    ext p
    exact and_congr_right fun h => ⟨le_of_lt, fun h' =>
      lt_of_le_of_ne h' fun h'' => p.2.2 (Prod.ext h h'')⟩
  have hcl : IsClosed (lower V Y) := by
    rw [hc]
    exact (isClosed_eq h₁ continuous_const).inter (isClosed_le h₂ continuous_const)
  rw [hcl.closure_eq, ho.interior_eq]
  exact fun p h _ => h.2

/-- A class on a space that contracts to a copy of `Y` is the pull-back of its restriction to any
copy of `Y`. -/
theorem eq_pull_pull (E : CohomologyTheory.{u}) (n : ℤ) {Y Z : TopCat.{u}} {p : Z ⟶ Y} {s t : Y ⟶ Z}
    (hs : (p ≫ s).hom.Homotopic (𝟙 Z : Z ⟶ Z).hom) (ht : t ≫ p = 𝟙 Y)
    (a : (incl.op ⋙ E.A n).obj (op Z)) : pull E n p (pull E n t a) = a := by
  have ha : pull E n p (pull E n s a) = a := (pull_pull E n p s a).trans
    ((pull_eq_of_homotopic E n hs a).trans (congrArg (fun q => q.hom a)
      ((incl.op ⋙ E.A n).map_id (op Z))))
  have h : pull E n t a = pull E n s a := by
    conv_lhs => rw [← ha]
    rw [pull_pull, ht]
    exact congrArg (fun q => q.hom (pull E n s a)) ((incl.op ⋙ E.A n).map_id (op Y))
  rw [h, ha]

/-- Such a class vanishes if it vanishes on some copy of `Y`. -/
theorem eq_zero_of_pull_eq_zero (E : CohomologyTheory.{u}) (n : ℤ) {Y Z : TopCat.{u}} {p : Z ⟶ Y}
    {s t : Y ⟶ Z} (hs : (p ≫ s).hom.Homotopic (𝟙 Z : Z ⟶ Z).hom) (ht : t ≫ p = 𝟙 Y)
    (a : (incl.op ⋙ E.A n).obj (op Z)) (ha : pull E n t a = 0) : a = 0 := by
  rw [← eq_pull_pull E n hs ht a, ha, map_zero]

section Contraction

variable {V}

/-- On the segment from a point off the lower half of the axis to the upper pole. -/
theorem pos_of_smul_eq_zero {v : V} {r : ℝ} (h : v = 0 → 0 < r) (t : I) (ht : (t : ℝ) • v = 0) :
    0 < t * r + (1 - t) := by
  rcases smul_eq_zero.1 ht with h₀ | h₀
  · rw [h₀]
    norm_num
  · rcases t.2.1.eq_or_lt with h₁ | h₁
    · rw [← h₁]
      norm_num
    · have := mul_pos h₁ (h h₀)
      have := t.2.2
      linarith

variable {Y}

omit [NormedSpace ℝ V] in
/-- Off the lower half of the axis, a point on the axis lies above the origin. -/
theorem pos_of_notMem_lower {p : times Y {w : V × ℝ // w ≠ 0}} (hp : p ∉ lower V Y)
    (h : p.2.1.1 = 0) : 0 < p.2.1.2 :=
  lt_of_le_of_ne (not_lt.1 fun h' => hp ⟨h, h'⟩) fun h' => p.2.2 (Prod.ext h h'.symm)

variable (V Y)

/-- The upper pole, off the lower half of the axis. -/
def upperPole : Y ⟶ TopCat.of ↥(lower V Y)ᶜ :=
  TopCat.ofHom ⟨fun y => ⟨(y, ⟨(0, 1), fun h => one_ne_zero (congrArg Prod.snd h)⟩),
    fun h => absurd h.2 (by norm_num)⟩, by fun_prop⟩

/-- The projection to `Y`, off the lower half of the axis. -/
def complProj : TopCat.of ↥(lower V Y)ᶜ ⟶ Y := TopCat.ofHom ⟨fun p => p.1.1, by fun_prop⟩

/-- The complement of the lower half of the axis contracts to the upper pole. -/
theorem homotopic_upperPole :
    (complProj V Y ≫ upperPole V Y).hom.Homotopic (𝟙 (TopCat.of ↥(lower V Y)ᶜ) : _ ⟶ _).hom := by
  have h (q : I × ↥(lower V Y)ᶜ) := pos_of_smul_eq_zero (pos_of_notMem_lower q.2.2) q.1
  refine ⟨⟨⟨fun q => ⟨(q.2.1.1, ⟨((q.1 : ℝ) • q.2.1.2.1.1, q.1 * q.2.1.2.1.2 + (1 - q.1)),
    fun e => (h q (congrArg Prod.fst e)).ne' (congrArg Prod.snd e)⟩),
    fun e => (h q e.1).not_gt e.2⟩, by fun_prop⟩, fun p => ?_, fun p => ?_⟩⟩
  · refine Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext (zero_smul _ _) ?_)))
    change (0 : ℝ) * p.1.2.1.2 + (1 - 0) = 1
    norm_num
  · refine Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext (one_smul _ _) ?_)))
    change (1 : ℝ) * p.1.2.1.2 + (1 - 1) = p.1.2.1.2
    norm_num

/-- The lower pole, off the upper half of the axis. -/
def lowerPole : Y ⟶ TopCat.of ↥(offUpper V Y) :=
  TopCat.ofHom ⟨fun y => ⟨(y, ⟨(0, -1), fun h => by
    have : (-1 : ℝ) = 0 := congrArg Prod.snd h
    norm_num at this⟩), fun _ => by
      change (-1 : ℝ) < 0
      norm_num⟩, by fun_prop⟩

/-- The projection to `Y`, off the upper half of the axis. -/
def offProj : TopCat.of ↥(offUpper V Y) ⟶ Y := TopCat.ofHom ⟨fun p => p.1.1, by fun_prop⟩

/-- The complement of the upper half of the axis contracts to the lower pole. -/
theorem homotopic_lowerPole :
    (offProj V Y ≫ lowerPole V Y).hom.Homotopic (𝟙 (TopCat.of ↥(offUpper V Y)) : _ ⟶ _).hom := by
  have h (q : I × ↥(offUpper V Y)) (e : (q.1 : ℝ) • q.2.1.2.1.1 = 0) :
      q.1 * q.2.1.2.1.2 - (1 - q.1) < 0 := by
    have := pos_of_smul_eq_zero (r := -q.2.1.2.1.2) (fun h => neg_pos.2 (q.2.2 h)) q.1 e
    linarith
  refine ⟨⟨⟨fun q => ⟨(q.2.1.1, ⟨((q.1 : ℝ) • q.2.1.2.1.1, q.1 * q.2.1.2.1.2 - (1 - q.1)),
    fun e => (h q (congrArg Prod.fst e)).ne (congrArg Prod.snd e)⟩), h q⟩, by fun_prop⟩,
      fun p => ?_, fun p => ?_⟩⟩
  · refine Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext (zero_smul _ _) ?_)))
    change (0 : ℝ) * p.1.2.1.2 - (1 - 0) = -1
    norm_num
  · refine Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext (one_smul _ _) ?_)))
    change (1 : ℝ) * p.1.2.1.2 - (1 - 1) = p.1.2.1.2
    norm_num

/-- The part off the axis through the poles. -/
abbrev offPoles : TopCat.{u} := inter (offUpper V Y) (lower V Y)

/-- The part off the axis projects to the product with the complement of the origin in `V`. -/
def toEquator : offPoles V Y ⟶ times Y {v : V // v ≠ 0} :=
  TopCat.ofHom ⟨fun p => (p.1.1.1, ⟨p.1.1.2.1.1, fun h =>
    (pos_of_notMem_lower p.1.2 h).not_gt (p.2 h)⟩), by fun_prop⟩

/-- The product with the complement of the origin in `V`, as a part of the product with the
complement of the origin in `V × ℝ`. -/
def ofEquator : times Y {v : V // v ≠ 0} ⟶ offPoles V Y :=
  TopCat.ofHom ⟨fun p => ⟨⟨(p.1, ⟨(p.2.1, 0), fun h => p.2.2 (congrArg Prod.fst h)⟩),
    fun h => p.2.2 h.1⟩, fun h => absurd h p.2.2⟩, by fun_prop⟩

omit [NormedSpace ℝ V] in
/-- The part off the axis contracts to the equator. -/
theorem homotopic_equator :
    (toEquator V Y ≫ ofEquator V Y).hom.Homotopic
      (𝟙 (offPoles V Y) : offPoles V Y ⟶ offPoles V Y).hom := by
  have h (p : offPoles V Y) : p.1.1.2.1.1 ≠ 0 := fun h =>
    (pos_of_notMem_lower p.1.2 h).not_gt (p.2 h)
  refine ⟨⟨⟨fun q => ⟨⟨(q.2.1.1.1, ⟨(q.2.1.1.2.1.1, q.1 * q.2.1.1.2.1.2),
    fun e => h q.2 (congrArg Prod.fst e)⟩), fun e => h q.2 e.1⟩, fun e => absurd e (h q.2)⟩, ?_⟩,
      fun p => ?_, fun p => ?_⟩⟩
  · fun_prop
  · exact Subtype.ext (Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext rfl (zero_mul _)))))
  · exact Subtype.ext (Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext rfl (one_mul _)))))

end Contraction

section Suspension

variable (E : CohomologyTheory.{u})

/-- Restriction along the identity. -/
theorem pull_id (n : ℤ) {S : TopCat.{u}} (x : (incl.op ⋙ E.A n).obj (op S)) :
    pull E n (𝟙 S) x = x :=
  congrArg (fun q => q.hom x) ((incl.op ⋙ E.A n).map_id (op S))

/-- The suspension of a class: the boundary of its pull-back to the part off the axis. -/
noncomputable def susp (n : ℤ) :
    (incl.op ⋙ E.A n).obj (op (times Y {v : V // v ≠ 0})) →+
      (incl.op ⋙ E.A (n + 1)).obj (op (times Y {w : V × ℝ // w ≠ 0})) :=
  (boundary E (closure_lower_subset V Y) n).comp (pull E n (toEquator V Y))

variable {V Y} (e : V) (he : e ≠ 0)

/-- A point of the equator. -/
abbrev equatorPoint : {w : V × ℝ // w ≠ 0} := ⟨(e, 0), fun h => he (congrArg Prod.fst h)⟩

/-- The copy of `Y` over a point of the equator, off the lower half of the axis. -/
def complSlice : Y ⟶ TopCat.of ↥(lower V Y)ᶜ :=
  TopCat.ofHom ⟨fun y => ⟨(y, equatorPoint e he), fun h => he h.1⟩, by fun_prop⟩

/-- The copy of `Y` over a point of the equator, off the upper half of the axis. -/
def offSlice : Y ⟶ TopCat.of ↥(offUpper V Y) :=
  TopCat.ofHom ⟨fun y => ⟨(y, equatorPoint e he), fun h => absurd h he⟩, by fun_prop⟩

omit [NormedSpace ℝ V] in
/-- Suspensions vanish over the points of the equator. -/
theorem pull_slice_susp (n : ℤ)
    (c : (incl.op ⋙ E.A n).obj (op (times Y {v : V // v ≠ 0}))) :
    pull E (n + 1) (slice Y (equatorPoint e he)) (susp V Y E n c) = 0 := by
  have h := ((exists_boundary_eq_iff E (closure_lower_subset V Y) n _).1
    ⟨pull E n (toEquator V Y) c, rfl⟩).1
  exact (pull_pull E (n + 1) (complSlice e he) (complIncl (lower V Y)) _).symm.trans
    ((congrArg _ h).trans (map_zero _))

/-- The suspension is injective on the classes that vanish over a point. -/
theorem eq_zero_of_susp_eq_zero (n : ℤ) (c : (incl.op ⋙ E.A n).obj (op (times Y {v : V // v ≠ 0})))
    (hc : pull E n (slice Y ⟨e, he⟩) c = 0) (h : susp V Y E n c = 0) : c = 0 := by
  obtain ⟨a, b, hab⟩ := (boundary_eq_zero_iff E (closure_lower_subset V Y) n _).1 h
  obtain ⟨a₀, rfl⟩ : ∃ a₀, pull E n (complProj V Y) a₀ = a :=
    ⟨_, eq_pull_pull E n (homotopic_upperPole V Y) (t := complSlice e he) rfl a⟩
  obtain ⟨b₀, rfl⟩ : ∃ b₀, pull E n (offProj V Y) b₀ = b :=
    ⟨_, eq_pull_pull E n (homotopic_lowerPole V Y) (t := offSlice e he) rfl b⟩
  have hc' : c = pull E n (proj Y _) (a₀ + b₀) := by
    have h₁ : pull E n (ofEquator V Y) (pull E n (toEquator V Y) c) = c :=
      (pull_pull E n _ _ c).trans (pull_id E n c)
    rw [← h₁, hab, map_add, pull_pull, pull_pull, pull_pull, pull_pull, map_add]
    rfl
  have h₀ : a₀ + b₀ = 0 := by
    rw [hc', pull_pull] at hc
    exact (pull_id E n _).symm.trans hc
  rw [hc', h₀, map_zero]

/-- Every class that vanishes over a point of the equator is the suspension of a class that vanishes
over this point. -/
theorem exists_susp_eq (n : ℤ)
    (c : (incl.op ⋙ E.A (n + 1)).obj (op (times Y {w : V × ℝ // w ≠ 0})))
    (hc : pull E (n + 1) (slice Y (equatorPoint e he)) c = 0) :
    ∃ b, pull E n (slice Y ⟨e, he⟩) b = 0 ∧ susp V Y E n b = c := by
  have hU : pull E (n + 1) (complIncl (lower V Y)) c = 0 :=
    eq_zero_of_pull_eq_zero E (n + 1) (homotopic_upperPole V Y) (t := complSlice e he) rfl _
      ((pull_pull E (n + 1) _ _ c).trans hc)
  have hB : pull E (n + 1) (subsetIncl (offUpper V Y)) c = 0 :=
    eq_zero_of_pull_eq_zero E (n + 1) (homotopic_lowerPole V Y) (t := offSlice e he) rfl _
      ((pull_pull E (n + 1) _ _ c).trans hc)
  obtain ⟨u, hu⟩ := (exists_boundary_eq_iff E (closure_lower_subset V Y) n c).2 ⟨hU, hB⟩
  let b := pull E n (ofEquator V Y) u
  have hb : pull E n (toEquator V Y) b = u := (pull_pull E n _ _ u).trans
    ((pull_eq_of_homotopic E n (homotopic_equator V Y) u).trans (pull_id E n u))
  obtain ⟨b₀, hb₀⟩ : ∃ b₀, pull E n (slice Y ⟨e, he⟩) b = b₀ := ⟨_, rfl⟩
  refine ⟨b - pull E n (proj Y _) b₀, ?_, ?_⟩
  · have h₁ : pull E n (slice Y ⟨e, he⟩) (pull E n (proj Y {v : V // v ≠ 0}) b₀) = b₀ :=
      (pull_pull E n _ _ b₀).trans (pull_id E n b₀)
    rw [map_sub, h₁, hb₀, sub_self]
  · have h₀ : susp V Y E n (pull E n (proj Y _) b₀) = 0 :=
      (boundary_eq_zero_iff E (closure_lower_subset V Y) n _).2
        ⟨pull E n (complProj V Y) b₀, 0, by
          rw [map_zero, add_zero, pull_pull, pull_pull]
          rfl⟩
    rw [map_sub, h₀, sub_zero]
    exact (congrArg _ hb).trans hu

omit [NormedSpace ℝ V] in
/-- The suspension is natural. -/
theorem pull_timesMap_susp {Y' : TopCat.{u}} (t : Y ⟶ Y') (n : ℤ)
    (c : (incl.op ⋙ E.A n).obj (op (times Y' {v : V // v ≠ 0}))) :
    pull E (n + 1) (timesMap t _) (susp V Y' E n c) = susp V Y E n (pull E n (timesMap t _) c) := by
  let g : offPoles V Y ⟶ offPoles V Y' :=
    TopCat.ofHom ⟨fun p => ⟨⟨(t p.1.1.1, p.1.1.2), p.1.2⟩, p.2⟩, by fun_prop⟩
  refine (pull_boundary E (closure_lower_subset V Y) (closure_lower_subset V Y') (timesMap t _)
    (fun _ h => h) (fun _ h => h) g (fun _ => rfl) n _).trans (congrArg _ ?_)
  rw [pull_pull, pull_pull]
  rfl

omit [NormedSpace ℝ V] in
/-- The suspension is linear over the classes of `Y`. -/
theorem susp_mul {E : MultiplicativeCohomologyTheory.{u}} (hE : IsBoundaryLinear E) {n m k : ℤ}
    (h : n + m = k) (h' : n + 1 + m = k + 1)
    (c : (incl.op ⋙ E.A n).obj (op (times Y {v : V // v ≠ 0}))) (x : (incl.op ⋙ E.A m).obj (op Y)) :
    susp V Y E.toCohomologyTheory k
        (E.mul _ h c (pull E.toCohomologyTheory m (proj Y {v : V // v ≠ 0}) x)) =
      E.mul _ h' (susp V Y E.toCohomologyTheory n c)
        (pull E.toCohomologyTheory m (proj Y {w : V × ℝ // w ≠ 0}) x) := by
  refine .trans (congrArg (boundary E.toCohomologyTheory (closure_lower_subset V Y) k) ?_)
    (boundary_mul hE (closure_lower_subset V Y) h h' _ _)
  have e : toEquator V Y ≫ proj Y {v : V // v ≠ 0} =
      (interCompl (offUpper V Y) (lower V Y) ≫ complIncl (lower V Y)) ≫ proj Y _ := rfl
  refine (E.map_mul (toEquator V Y) h c _).trans (congrArg _ ?_)
  refine (pull_pull E.toCohomologyTheory m (toEquator V Y) (proj Y _) x).trans ?_
  rw [e, ← pull_pull]

end Suspension

end ComplementaryLemmas.SphereClass
