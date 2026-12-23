/-
Classes of straight motions of configurations on the torus, closed or punctured.
-/
import Canon.Lemmas.BraidGroup.PuncturedTorus.Configuration
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Affine
import Mathlib.Topology.Subpath

/-!
# Classes of straight motions

The torus is punctured if `hole` holds and closed otherwise. Every configuration of its points has
exactly one system of turned coordinates in `[0, 1)²` that increases in the lexicographic order;
the set `sortedSet` of these systems is convex, so the straight motion from the base points to a
configuration is a standard path to it.
A path of configurations then gives an element `conn` of the braid group: the loop that goes out
along the standard path, follows the path and returns along the standard path. For straight
motions between real coordinates this is `cls`. Motions inside one convex set of admissible
coordinates compose (`cls_trans`) and motions inside `sortedSet` are trivial (`cls_sorted`).
-/

open Filter Topology unitInterval

namespace PuncturedTorusBraid

variable {hole : Prop} {m : ℕ}

/-- The coordinates of the points of the torus with given turned coordinates. -/
def unturn (v : Fin (m + 1) → ℝ × ℝ) : Fin (m + 1) → ℝ × ℝ :=
  fun i => (-(v i).2, (v i).1)

/-- Turned coordinates are admissible if they give distinct points, other than the puncture. -/
def Admissible (hole : Prop) (v : Fin (m + 1) → ℝ × ℝ) : Prop :=
  (hole → ∀ i, EllipticBraid.torusPoint (unturn v i) ≠ 0) ∧
    Function.Injective fun i => EllipticBraid.torusPoint (unturn v i)

/-- The configuration with given turned coordinates. -/
def place (v : Fin (m + 1) → ℝ × ℝ) (h : Admissible hole v) : Ordered hole m :=
  ⟨fun i => ⟨EllipticBraid.torusPoint (unturn v i), fun h0 => h.1 h0 i⟩,
    fun _ _ e => h.2 (congrArg Subtype.val e)⟩

/-- Turning the configuration with given turned coordinates gives their classes. -/
theorem turned_place {v : Fin (m + 1) → ℝ × ℝ} (h : Admissible hole v) (i : Fin (m + 1)) :
    turned (place v h) i = (((v i).1 : UnitAddCircle), ((v i).2 : UnitAddCircle)) := by
  simp [turned, place, unturn, EllipticBraid.torusPoint]

/-- Configurations with the same turned points are equal. -/
theorem turned_inj {f g : Ordered hole m} (h : turned f = turned g) : f = g := by
  refine Subtype.ext (funext fun i => Subtype.ext ?_)
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (congrFun h i)
  exact Prod.ext (neg_inj.1 h2) h1

/-- Numbers of absolute value less than one that differ from zero are not integers. -/
theorem coe_ne_zero_of_lt_one {r : ℝ} (h0 : r ≠ 0) (h1 : -1 < r) (h2 : r < 1) :
    (r : UnitAddCircle) ≠ 0 := fun h => by
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h
  rw [zsmul_one] at hn
  subst hn
  have h1' : (-1 : ℤ) < n := by exact_mod_cast h1
  have h2' : n < (1 : ℤ) := by exact_mod_cast h2
  exact h0 (by exact_mod_cast (by omega : n = 0))

/-- Turned coordinates are admissible if each point has a coordinate, and each two points a
difference of a coordinate, strictly between `0` and `1` in absolute value. -/
theorem admissible_of {v : Fin (m + 1) → ℝ × ℝ}
    (h0 : hole → ∀ i, ((v i).1 ≠ 0 ∧ -1 < (v i).1 ∧ (v i).1 < 1) ∨
      ((v i).2 ≠ 0 ∧ -1 < (v i).2 ∧ (v i).2 < 1))
    (h1 : ∀ i j, i < j →
      ((v i).1 ≠ (v j).1 ∧ (v j).1 < (v i).1 + 1 ∧ (v i).1 < (v j).1 + 1) ∨
      ((v i).2 ≠ (v j).2 ∧ (v j).2 < (v i).2 + 1 ∧ (v i).2 < (v j).2 + 1)) :
    Admissible hole v := by
  refine ⟨fun hp i e => ?_, ?_⟩
  · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    simp only [EllipticBraid.torusPoint, unturn, AddCircle.coe_neg, Prod.fst_zero, Prod.snd_zero,
      neg_eq_zero] at e1 e2
    rcases h0 hp i with ⟨a, b, c⟩ | ⟨a, b, c⟩
    · exact coe_ne_zero_of_lt_one a b c e2
    · exact coe_ne_zero_of_lt_one a b c e1
  · have key : ∀ i j, i < j → EllipticBraid.torusPoint (unturn v i) ≠
        EllipticBraid.torusPoint (unturn v j) := by
      intro i j hij e
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      simp only [EllipticBraid.torusPoint, unturn, AddCircle.coe_neg, neg_inj] at e1 e2
      rcases h1 i j hij with ⟨a, b, c⟩ | ⟨a, b, c⟩
      · refine coe_ne_zero_of_lt_one (sub_ne_zero.2 a) (by linarith) (by linarith) ?_
        rw [AddCircle.coe_sub, e2, sub_self]
      · refine coe_ne_zero_of_lt_one (sub_ne_zero.2 a) (by linarith) (by linarith) ?_
        rw [AddCircle.coe_sub, e1, sub_self]
    intro i j e
    rcases lt_trichotomy i j with h | h | h
    · exact absurd e (key i j h)
    · exact h
    · exact absurd e.symm (key j i h)

/-- The configuration with given admissible turned coordinates depends continuously on them. -/
theorem continuous_place {Y : Type*} [TopologicalSpace Y] {v : Y → Fin (m + 1) → ℝ × ℝ}
    (hc : Continuous v) (h : ∀ y, Admissible hole (v y)) :
    Continuous fun y => place (v y) (h y) := by
  refine continuous_induced_rng.2 (continuous_pi fun i => Continuous.subtype_mk ?_ _)
  exact (((AddCircle.continuous_mk' 1).comp
      (((continuous_apply i).comp hc).snd.neg))).prodMk
    ((AddCircle.continuous_mk' 1).comp ((continuous_apply i).comp hc).fst)

/-- The turned coordinates in the square in increasing lexicographic order. -/
def sortedSet (hole : Prop) (m : ℕ) : Set (Fin (m + 1) → ℝ × ℝ) :=
  {v | IsSquare hole v ∧
    ∀ i j, i < j → (v i).1 < (v j).1 ∨ ((v i).1 = (v j).1 ∧ (v i).2 < (v j).2)}

/-- Coordinates in the square are admissible. -/
theorem IsSquare.admissible {v : Fin (m + 1) → ℝ × ℝ} (hv : IsSquare hole v) :
    Admissible hole v := by
  refine admissible_of (fun hp i => ?_) fun i j hij => ?_
  · by_cases h : (v i).1 = 0
    · exact Or.inr
        ⟨fun h' => hv.ne_corner hp i h h', by linarith [(hv.mem_y i).1], (hv.mem_y i).2⟩
    · exact Or.inl ⟨h, by linarith [(hv.mem_x i).1], (hv.mem_x i).2⟩
  · by_cases h : (v i).1 = (v j).1
    · exact Or.inr ⟨fun h' => hij.ne (hv.injective (Prod.ext h h')),
        by linarith [(hv.mem_y j).2, (hv.mem_y i).1], by linarith [(hv.mem_y i).2, (hv.mem_y j).1]⟩
    · exact Or.inl ⟨h,
        by linarith [(hv.mem_x j).2, (hv.mem_x i).1], by linarith [(hv.mem_x i).2, (hv.mem_x j).1]⟩

/-- Sorted coordinates are admissible. -/
theorem admissible_of_mem_sortedSet : ∀ v ∈ sortedSet hole m, Admissible hole v :=
  fun _ hv => hv.1.admissible

/-- The sorted coordinates form a convex set. -/
theorem convex_sortedSet : Convex ℝ (sortedSet hole m) := by
  rintro v ⟨hv, hv'⟩ w ⟨hw, hw'⟩ a b ha hb hab
  have hord : ∀ i j, i < j → ((a • v + b • w) i).1 < ((a • v + b • w) j).1 ∨
      (((a • v + b • w) i).1 = ((a • v + b • w) j).1 ∧
        ((a • v + b • w) i).2 < ((a • v + b • w) j).2) := by
    intro i j hij
    simp only [Pi.add_apply, Pi.smul_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
    rcases hv' i j hij with h1 | ⟨h1, h1'⟩ <;> rcases hw' i j hij with h2 | ⟨h2, h2'⟩
    · rcases ha.lt_or_eq with ha' | ha'
      · exact Or.inl (by nlinarith)
      · exact Or.inl (by nlinarith)
    · rcases ha.lt_or_eq with ha' | ha'
      · exact Or.inl (by rw [h2]; nlinarith)
      · subst ha'
        obtain rfl : b = 1 := by linarith
        exact Or.inr ⟨by simpa using h2, by simpa using h2'⟩
    · rcases hb.lt_or_eq with hb' | hb'
      · exact Or.inl (by rw [h1]; nlinarith)
      · subst hb'
        obtain rfl : a = 1 := by linarith
        exact Or.inr ⟨by simpa using h1, by simpa using h1'⟩
    · exact Or.inr ⟨by rw [h1, h2], by
        rcases ha.lt_or_eq with ha' | ha' <;> nlinarith⟩
  refine ⟨⟨fun i => ?_, fun i => ?_, fun hp i h1 h2 => ?_, fun i j h => ?_⟩, hord⟩
  · obtain ⟨p1, p2⟩ := hv.mem_x i
    obtain ⟨q1, q2⟩ := hw.mem_x i
    simp only [Pi.add_apply, Pi.smul_apply, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    constructor
    · positivity
    · rcases ha.lt_or_eq with ha' | ha' <;> nlinarith
  · obtain ⟨p1, p2⟩ := hv.mem_y i
    obtain ⟨q1, q2⟩ := hw.mem_y i
    simp only [Pi.add_apply, Pi.smul_apply, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    constructor
    · positivity
    · rcases ha.lt_or_eq with ha' | ha' <;> nlinarith
  · simp only [Pi.add_apply, Pi.smul_apply, Prod.fst_add, Prod.smul_fst, Prod.snd_add,
      Prod.smul_snd, smul_eq_mul] at h1 h2
    obtain ⟨p1, -⟩ := hv.mem_x i
    obtain ⟨q1, -⟩ := hw.mem_x i
    obtain ⟨r1, -⟩ := hv.mem_y i
    obtain ⟨s1, -⟩ := hw.mem_y i
    rcases ha.lt_or_eq with ha' | ha'
    · refine hv.ne_corner hp i ?_ ?_ <;> nlinarith
    · refine hw.ne_corner hp i ?_ ?_ <;> nlinarith
  · rcases lt_trichotomy i j with hij | hij | hij
    · rcases hord i j hij with h' | ⟨-, h'⟩ <;> simp [h] at h'
    · exact hij
    · rcases hord j i hij with h' | ⟨-, h'⟩ <;> simp [h] at h'

/-- Sorted coordinates of the same configuration are equal. -/
theorem eq_of_forget_place_eq {v w : Fin (m + 1) → ℝ × ℝ} (hv : v ∈ sortedSet hole m)
    (hw : w ∈ sortedSet hole m)
    (h : forget (place v hv.1.admissible) = forget (place w hw.1.admissible)) : v = w := by
  obtain ⟨τ, hτ⟩ := forget_eq_iff.1 h
  have e : ∀ i, w i = v (τ i) := by
    intro i
    have hi := congrFun (congrArg turned hτ) i
    rw [turned_renumber, Function.comp_apply, turned_place, turned_place] at hi
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hi
    refine Prod.ext ?_ ?_
    · rw [← Int.fract_eq_self.2 (hw.1.mem_x i), ← Int.fract_eq_self.2 (hv.1.mem_x (τ i)),
        ← lift₀_coe, ← lift₀_coe]
      exact congrArg lift₀ h1
    · rw [← Int.fract_eq_self.2 (hw.1.mem_y i), ← Int.fract_eq_self.2 (hv.1.mem_y (τ i)),
        ← lift₀_coe, ← lift₀_coe]
      exact congrArg lift₀ h2
  have hmono : ∀ (u : Fin (m + 1) → ℝ × ℝ), u ∈ sortedSet hole m →
      StrictMono fun i => toLex (u i) := fun u hu i j hij =>
    Prod.Lex.toLex_lt_toLex.2 (hu.2 i j hij)
  have hsm : StrictMono τ := fun i j hij => by
    have h' := hmono w hw hij
    simp only [e] at h'
    exact (hmono v hv).lt_iff_lt.1 h'
  funext i
  rw [e i, congrFun hsm.eq_id i]
  rfl

/-- The sorted coordinates of a configuration. -/
theorem exists_sorted (S : Unordered hole m) :
    ∃ v, ∃ h : v ∈ sortedSet hole m, forget (place v h.1.admissible) = S := by
  let f := numbering S
  have ha := isSquare_coord (turned_injective f) (turned_ne_zero f)
  let τ := Tuple.sort fun i => toLex (coord (turned f) i)
  have hmem : coord (turned f) ∘ τ ∈ sortedSet hole m := by
    refine ⟨⟨fun i => ha.mem_x _, fun i => ha.mem_y _, fun hp i => ha.ne_corner hp _,
      ha.injective.comp τ.injective⟩, fun i j hij => ?_⟩
    have hinj : Function.Injective fun i => toLex (coord (turned f) i) :=
      fun p q h => ha.injective (toLex_inj.1 h)
    exact Prod.Lex.toLex_lt_toLex.1
      ((Tuple.monotone_sort _).strictMono_of_injective (hinj.comp τ.injective) hij)
  refine ⟨_, hmem, ?_⟩
  have e : place (coord (turned f) ∘ τ) hmem.1.admissible = renumber τ f := by
    refine turned_inj (funext fun i => ?_)
    rw [turned_place, turned_renumber]
    simp [coord]
  rw [e, ← forget_numbering S]
  exact (forget_eq_iff.2 ⟨τ, rfl⟩).symm

/-- The sorted coordinates of a configuration. -/
noncomputable def sortedCoord (S : Unordered hole m) : Fin (m + 1) → ℝ × ℝ :=
  (exists_sorted S).choose

/-- They are sorted. -/
theorem sortedCoord_mem (S : Unordered hole m) : sortedCoord S ∈ sortedSet hole m :=
  (exists_sorted S).choose_spec.choose

/-- They give the configuration. -/
theorem forget_place_sortedCoord (S : Unordered hole m) :
    forget (place (sortedCoord S) (sortedCoord_mem S).1.admissible) = S :=
  (exists_sorted S).choose_spec.choose_spec

/-- The turned coordinates of the base points: the diagonal. -/
noncomputable def baseCoord (m : ℕ) : Fin (m + 1) → ℝ × ℝ :=
  fun j => ((2 * (j : ℕ) + 2 : ℝ) * EllipticBraid.step (m + 1),
    (2 * (j : ℕ) + 2 : ℝ) * EllipticBraid.step (m + 1))

/-- The base coordinates lie strictly inside the square. -/
theorem baseCoord_mem_Ioo (j : Fin (m + 1)) :
    0 < (baseCoord m j).1 ∧ (baseCoord m j).1 < 1 :=
  ⟨(EllipticBraid.basePoints_mem j).2.1, (EllipticBraid.basePoints_mem j).2.2⟩

/-- The base coordinates increase. -/
theorem baseCoord_lt {i j : Fin (m + 1)} (h : i < j) :
    (baseCoord m i).1 < (baseCoord m j).1 := by
  have hs := EllipticBraid.step_pos (m + 1)
  have : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast h
  simp only [baseCoord]
  nlinarith

/-- The base coordinates are sorted. -/
theorem baseCoord_mem : baseCoord m ∈ sortedSet hole m := by
  refine ⟨⟨fun i => ⟨(baseCoord_mem_Ioo i).1.le, (baseCoord_mem_Ioo i).2⟩,
    fun i => ⟨(baseCoord_mem_Ioo i).1.le, (baseCoord_mem_Ioo i).2⟩,
    fun _ i h _ => (baseCoord_mem_Ioo i).1.ne' h, fun i j h => ?_⟩,
    fun i j h => Or.inl (baseCoord_lt h)⟩
  rcases lt_trichotomy i j with h' | h' | h'
  · exact absurd (congrArg Prod.fst h) (baseCoord_lt h').ne
  · exact h'
  · exact absurd (congrArg Prod.fst h) (baseCoord_lt h').ne'

/-- The base coordinates give the base configuration. -/
theorem forget_place_baseCoord :
    forget (place (baseCoord m) baseCoord_mem.1.admissible) =
      EllipticBraid.basepoint hole (m + 1) := by
  refine congrArg (Quot.mk _) (turned_inj (funext fun i => ?_))
  rw [turned_place]
  simp [turned, baseCoord, EllipticBraid.basePoints, EllipticBraid.torusPoint, AddCircle.coe_period]

/-- The map from a set of admissible coordinates to configurations. -/
def setMap (E : Set (Fin (m + 1) → ℝ × ℝ)) (hE : ∀ v ∈ E, Admissible hole v) :
    C(E, Unordered hole m) :=
  ⟨fun v => forget (place v.1 (hE v.1 v.2)),
    continuous_forget.comp (continuous_place continuous_subtype_val fun v => hE v.1 v.2)⟩

/-- The standard path from the base configuration to a configuration. -/
noncomputable def standardPath (S : Unordered hole m) :
    Path.Homotopic.Quotient (EllipticBraid.basepoint hole (m + 1)) S :=
  haveI : ContractibleSpace (sortedSet hole m) :=
    convex_sortedSet.contractibleSpace ⟨_, baseCoord_mem⟩
  ((Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath
      (⟨baseCoord m, baseCoord_mem⟩ : sortedSet hole m) ⟨sortedCoord S, sortedCoord_mem S⟩)).map
      (setMap (sortedSet hole m) admissible_of_mem_sortedSet)).cast
    forget_place_baseCoord.symm (forget_place_sortedCoord S).symm

/-- The loop that goes out along a standard path, follows a path and returns along a standard
path. -/
noncomputable def conn {x y : Unordered hole m} (p : Path x y) :
    EllipticBraid.PuncturedTorusBraidGroup hole (m + 1) :=
  FundamentalGroup.fromPath
    ((standardPath x).trans ((Path.Homotopic.Quotient.mk p).trans (standardPath y).symm))

/-- Homotopic paths give the same loop. -/
theorem conn_congr {x y : Unordered hole m} {p q : Path x y}
    (h : Path.Homotopic.Quotient.mk p = Path.Homotopic.Quotient.mk q) : conn p = conn q := by
  rw [conn, conn, h]

/-- Paths with the same points give the same loop. -/
theorem conn_ext {x y x' y' : Unordered hole m} {p : Path x y} {q : Path x' y'}
    (h : ∀ t, p t = q t) : conn p = conn q := by
  obtain rfl : x = x' := by rw [← p.source, ← q.source, h]
  obtain rfl : y = y' := by rw [← p.target, ← q.target, h]
  rw [Path.ext (funext h : (p : I → Unordered hole m) = q)]

/-- A constant path gives the trivial loop. -/
theorem conn_refl (x : Unordered hole m) : conn (Path.refl x) = 1 := by
  show ((standardPath x).trans ((Path.Homotopic.Quotient.refl x).trans (standardPath x).symm)) = _
  rw [Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_symm]
  rfl

/-- The loop of a concatenation, in the product of the braid group (right factor first). -/
theorem conn_trans {x y z : Unordered hole m} (p : Path x y) (q : Path y z) :
    conn (p.trans q) = conn q * conn p := by
  simp only [conn, FundamentalGroup.mul_def, Path.Homotopic.Quotient.mk_trans]
  show _ = Path.Homotopic.Quotient.trans _ _
  simp only [Path.Homotopic.Quotient.trans_assoc]
  congr 2
  rw [← Path.Homotopic.Quotient.trans_assoc (standardPath y).symm,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

/-- A path that is the image of a motion inside a convex set of admissible coordinates is
homotopic to the image of every other one with the same end points. -/
theorem conn_eq_of_mem {E : Set (Fin (m + 1) → ℝ × ℝ)} (hE : ∀ v ∈ E, Admissible hole v)
    (hc : Convex ℝ E) {a b : E} {x y x' y' : Unordered hole m} (p : Path x y) (q : Path x' y')
    (P Q : Path a b) (hp : ∀ t, p t = setMap E hE (P t)) (hq : ∀ t, q t = setMap E hE (Q t)) :
    conn p = conn q := by
  have : ContractibleSpace E := hc.contractibleSpace ⟨a.1, a.2⟩
  rw [conn_ext (q := P.map (setMap E hE).continuous) hp,
    conn_ext (p := q) (q := Q.map (setMap E hE).continuous) hq]
  refine conn_congr ?_
  rw [Path.Homotopic.Quotient.mk_map, Path.Homotopic.Quotient.mk_map,
    Subsingleton.elim (Path.Homotopic.Quotient.mk P) (Path.Homotopic.Quotient.mk Q)]

open scoped Classical in
/-- The loop of the straight motion from the coordinates `a` to the coordinates `b`, when all its
intermediate coordinates are admissible (otherwise `1`). -/
noncomputable def cls (hole : Prop) (a b : Fin (m + 1) → ℝ × ℝ) :
    EllipticBraid.PuncturedTorusBraidGroup hole (m + 1) :=
  if h : ∀ v ∈ segment ℝ a b, Admissible hole v then
    haveI : ContractibleSpace (segment ℝ a b) :=
      (convex_segment a b).contractibleSpace ⟨a, left_mem_segment ℝ a b⟩
    conn ((PathConnectedSpace.somePath (⟨a, left_mem_segment ℝ a b⟩ : segment ℝ a b)
      ⟨b, right_mem_segment ℝ a b⟩).map (setMap _ h).continuous)
  else 1

/-- A path that follows admissible coordinates inside a convex set gives the loop of the straight
motion between the ends. -/
theorem conn_eq_cls {E : Set (Fin (m + 1) → ℝ × ℝ)} (hE : ∀ v ∈ E, Admissible hole v)
    (hc : Convex ℝ E) {x y : Unordered hole m} (p : Path x y) (v : I → Fin (m + 1) → ℝ × ℝ)
    (hv : Continuous v) (hm : ∀ t, v t ∈ E)
    (hp : ∀ t, p t = forget (place (v t) (hE _ (hm t)))) : conn p = cls hole (v 0) (v 1) := by
  classical
  have hseg : segment ℝ (v 0) (v 1) ⊆ E := hc.segment_subset (hm 0) (hm 1)
  rw [cls, dif_pos fun w hw => hE w (hseg hw)]
  have : ContractibleSpace (segment ℝ (v 0) (v 1)) :=
    (convex_segment (v 0) (v 1)).contractibleSpace ⟨_, left_mem_segment ℝ _ _⟩
  exact conn_eq_of_mem hE hc _ _ (a := ⟨v 0, hm 0⟩) (b := ⟨v 1, hm 1⟩)
    ⟨⟨fun t => ⟨v t, hm t⟩, hv.subtype_mk _⟩, rfl, rfl⟩
    ((PathConnectedSpace.somePath
      (⟨v 0, left_mem_segment ℝ _ _⟩ : segment ℝ (v 0) (v 1))
      ⟨v 1, right_mem_segment ℝ _ _⟩).map (continuous_inclusion hseg))
    hp (fun t => rfl)

/-- The straight path between two admissible ends of an admissible segment. -/
def linePath (a b : Fin (m + 1) → ℝ × ℝ) (h : ∀ v ∈ segment ℝ a b, Admissible hole v) :
    Path (forget (place a (h a (left_mem_segment ℝ a b))))
      (forget (place b (h b (right_mem_segment ℝ a b)))) where
  toFun t := forget (place (AffineMap.lineMap a b (t : ℝ))
    (h _ (by rw [segment_eq_image_lineMap]; exact ⟨t, t.2, rfl⟩)))
  continuous_toFun := continuous_forget.comp
    (continuous_place
      ((AffineMap.lineMap_continuous (R := ℝ) (p := a) (q := b)).comp continuous_subtype_val) _)
  source' := by simp
  target' := by simp

/-- The straight path gives the loop of the straight motion. -/
theorem conn_linePath (a b : Fin (m + 1) → ℝ × ℝ) (h : ∀ v ∈ segment ℝ a b, Admissible hole v) :
    conn (linePath a b h) = cls hole a b := by
  have := conn_eq_cls h (convex_segment a b) (linePath a b h)
    (fun t => AffineMap.lineMap a b (t : ℝ))
    ((AffineMap.lineMap_continuous (R := ℝ) (p := a) (q := b)).comp continuous_subtype_val)
    (fun t => by rw [segment_eq_image_lineMap]; exact ⟨t, t.2, rfl⟩) (fun t => rfl)
  simpa using this

/-- Straight motions inside a convex set of admissible coordinates compose. -/
theorem cls_trans {E : Set (Fin (m + 1) → ℝ × ℝ)} (hE : ∀ v ∈ E, Admissible hole v)
    (hc : Convex ℝ E) {a b c : Fin (m + 1) → ℝ × ℝ} (ha : a ∈ E) (hb : b ∈ E) (hcE : c ∈ E) :
    cls hole a c = cls hole b c * cls hole a b := by
  have : ContractibleSpace E := hc.contractibleSpace ⟨a, ha⟩
  have key : ∀ (u w : Fin (m + 1) → ℝ × ℝ) (hu : u ∈ E) (hw : w ∈ E)
      (P : Path (⟨u, hu⟩ : E) ⟨w, hw⟩), conn (P.map (setMap E hE).continuous) = cls hole u w :=
    fun u w hu hw P => by
      have := conn_eq_cls hE hc (P.map (setMap E hE).continuous) (fun t => (P t).1)
        (continuous_subtype_val.comp P.continuous) (fun t => (P t).2) (fun t => rfl)
      simpa using this
  let P := PathConnectedSpace.somePath (⟨a, ha⟩ : E) ⟨b, hb⟩
  let Q := PathConnectedSpace.somePath (⟨b, hb⟩ : E) ⟨c, hcE⟩
  rw [← key a b ha hb P, ← key b c hb hcE Q, ← key a c ha hcE (P.trans Q), ← conn_trans]
  exact conn_ext fun t => by rw [Path.map_trans]

/-- A motion that stays at one place is trivial. -/
theorem cls_self (a : Fin (m + 1) → ℝ × ℝ) : cls hole a a = 1 := by
  classical
  by_cases h : ∀ v ∈ segment ℝ a a, Admissible hole v
  · have := cls_trans h (convex_segment a a) (left_mem_segment ℝ a a) (left_mem_segment ℝ a a)
      (left_mem_segment ℝ a a)
    exact mul_left_cancel (a := cls hole a a) (by rw [mul_one]; exact this.symm)
  · rw [cls, dif_neg h]

/-- The reversed straight motion gives the inverse loop. -/
theorem cls_inv {a b : Fin (m + 1) → ℝ × ℝ} (h : ∀ v ∈ segment ℝ a b, Admissible hole v) :
    cls hole b a = (cls hole a b)⁻¹ := by
  have := cls_trans h (convex_segment a b) (left_mem_segment ℝ a b) (right_mem_segment ℝ a b)
    (left_mem_segment ℝ a b)
  rw [cls_self] at this
  exact eq_inv_of_mul_eq_one_left this.symm

/-- Two straight motions through the same configurations give the same loop. -/
theorem cls_congr {a b a' b' : Fin (m + 1) → ℝ × ℝ} (h : ∀ v ∈ segment ℝ a b, Admissible hole v)
    (h' : ∀ v ∈ segment ℝ a' b', Admissible hole v)
    (he : ∀ (θ : ℝ) (hθ : Admissible hole (AffineMap.lineMap a b θ))
      (hθ' : Admissible hole (AffineMap.lineMap a' b' θ)),
      forget (place _ hθ) = forget (place _ hθ')) :
    cls hole a b = cls hole a' b' := by
  rw [← conn_linePath a b h, ← conn_linePath a' b' h']
  exact conn_ext fun t => he t _ _

/-- The class of an integer in the circle is zero. -/
@[simp] theorem coe_intCast_eq_zero (n : ℤ) : (((n : ℤ) : ℝ) : UnitAddCircle) = 0 :=
  (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨n, by simp⟩

/-- Renumbering the points and moving their coordinates by integers changes no configuration. -/
theorem forget_place_eq {v w : Fin (m + 1) → ℝ × ℝ} (hv : Admissible hole v)
    (hw : Admissible hole w) (τ : Equiv.Perm (Fin (m + 1)))
    (e : ∀ i, ∃ p q : ℤ, w i = ((v (τ i)).1 + p, (v (τ i)).2 + q)) :
    forget (place v hv) = forget (place w hw) := by
  refine forget_eq_iff.2 ⟨τ, turned_inj (funext fun i => ?_)⟩
  obtain ⟨p, q, hi⟩ := e i
  simp [turned_renumber, turned_place, hi]

/-- Straight motions that differ by a renumbering and by translations by integers give the same
loop. -/
theorem cls_eq_of_shift {a b a' b' : Fin (m + 1) → ℝ × ℝ}
    (h : ∀ v ∈ segment ℝ a b, Admissible hole v) (τ : Equiv.Perm (Fin (m + 1)))
    (p q : Fin (m + 1) → ℤ)
    (ha : ∀ i, a' i = ((a (τ i)).1 + p i, (a (τ i)).2 + q i))
    (hb : ∀ i, b' i = ((b (τ i)).1 + p i, (b (τ i)).2 + q i)) :
    cls hole a b = cls hole a' b' := by
  have hline : ∀ (θ : ℝ) i, AffineMap.lineMap a' b' θ i =
      ((AffineMap.lineMap a b θ (τ i)).1 + p i, (AffineMap.lineMap a b θ (τ i)).2 + q i) := by
    intro θ i
    simp only [AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply, ha, hb]
    refine Prod.ext ?_ ?_ <;> simp <;> ring
  have h' : ∀ v ∈ segment ℝ a' b', Admissible hole v := by
    intro v hv
    rw [segment_eq_image_lineMap] at hv
    obtain ⟨θ, hθ, rfl⟩ := hv
    have hmem : AffineMap.lineMap a b θ ∈ segment ℝ a b := by
      rw [segment_eq_image_lineMap]; exact ⟨θ, hθ, rfl⟩
    have hg := h _ hmem
    refine ⟨fun hp i => ?_, fun i j e => τ.injective (hg.2 ?_)⟩
    · have := hg.1 hp (τ i)
      simpa [EllipticBraid.torusPoint, unturn, hline] using this
    · simpa [EllipticBraid.torusPoint, unturn, hline] using e
  exact cls_congr h h' fun θ hθ hθ' =>
    forget_place_eq hθ hθ' τ fun i => ⟨p i, q i, hline θ i⟩

/-- The sorted coordinates of a configuration given by sorted coordinates. -/
theorem sortedCoord_eq {v : Fin (m + 1) → ℝ × ℝ} (hv : v ∈ sortedSet hole m) :
    sortedCoord (forget (place v hv.1.admissible)) = v :=
  eq_of_forget_place_eq (sortedCoord_mem _) hv (forget_place_sortedCoord _)

/-- The standard path to sorted coordinates is the image of a motion inside `sortedSet`. -/
theorem exists_standardPath_rep (S : Unordered hole m) :
    ∃ (p : Path (EllipticBraid.basepoint hole (m + 1)) S)
      (P : Path (⟨baseCoord m, baseCoord_mem⟩ : sortedSet hole m)
        ⟨sortedCoord S, sortedCoord_mem S⟩),
      standardPath S = Path.Homotopic.Quotient.mk p ∧
        ∀ t, p t = setMap (sortedSet hole m) admissible_of_mem_sortedSet (P t) := by
  have : ContractibleSpace (sortedSet hole m) :=
    convex_sortedSet.contractibleSpace ⟨_, baseCoord_mem⟩
  refine ⟨((PathConnectedSpace.somePath (⟨baseCoord m, baseCoord_mem⟩ : sortedSet hole m)
      ⟨sortedCoord S, sortedCoord_mem S⟩).map
      (setMap (sortedSet hole m) admissible_of_mem_sortedSet).continuous).cast
    forget_place_baseCoord.symm (forget_place_sortedCoord S).symm, _, rfl, fun t => rfl⟩

/-- The standard path to the base configuration is trivial. -/
theorem standardPath_basepoint :
    standardPath (EllipticBraid.basepoint hole (m + 1)) =
      Path.Homotopic.Quotient.refl (EllipticBraid.basepoint hole (m + 1)) := by
  obtain ⟨p, P, hp, hP⟩ := exists_standardPath_rep (EllipticBraid.basepoint hole (m + 1))
  have : ContractibleSpace (sortedSet hole m) :=
    convex_sortedSet.contractibleSpace ⟨_, baseCoord_mem⟩
  have hend : sortedCoord (EllipticBraid.basepoint hole (m + 1)) = baseCoord m := by
    rw [← forget_place_baseCoord]; exact sortedCoord_eq baseCoord_mem
  let P' : Path (⟨baseCoord m, baseCoord_mem⟩ : sortedSet hole m) ⟨baseCoord m, baseCoord_mem⟩ :=
    P.cast rfl (Subtype.ext hend.symm)
  have e : p = ((P'.map (setMap (sortedSet hole m) admissible_of_mem_sortedSet).continuous)).cast
      forget_place_baseCoord.symm forget_place_baseCoord.symm :=
    Path.ext (funext fun t => hP t)
  rw [hp, e]
  refine (congrArg (fun q : Path.Homotopic.Quotient
      (⟨baseCoord m, baseCoord_mem⟩ : sortedSet hole m) ⟨baseCoord m, baseCoord_mem⟩ =>
      (q.map (setMap (sortedSet hole m) admissible_of_mem_sortedSet)).cast
        forget_place_baseCoord.symm forget_place_baseCoord.symm)
    (Subsingleton.elim (Path.Homotopic.Quotient.mk P')
      (Path.Homotopic.Quotient.mk (Path.refl _)))).trans ?_
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => forget_place_baseCoord))

/-- The loop of a path from the base configuration to itself is its class. -/
theorem conn_loop
    (p : Path (EllipticBraid.basepoint hole (m + 1)) (EllipticBraid.basepoint hole (m + 1))) :
    conn p = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) := by
  rw [conn, standardPath_basepoint]
  refine congrArg FundamentalGroup.fromPath ?_
  rw [Path.Homotopic.Quotient.refl_trans, ← Path.Homotopic.Quotient.mk_refl,
    ← Path.Homotopic.Quotient.mk_symm, Path.refl_symm, Path.Homotopic.Quotient.mk_refl,
    Path.Homotopic.Quotient.trans_refl]

/-- Straight motions inside `sortedSet` are trivial. -/
theorem cls_sorted {a b : Fin (m + 1) → ℝ × ℝ} (ha : a ∈ sortedSet hole m)
    (hb : b ∈ sortedSet hole m) :
    cls hole a b = 1 := by
  have key : ∀ c (hc : c ∈ sortedSet hole m), cls hole (baseCoord m) c = 1 := by
    intro c hc
    set S := forget (place c hc.1.admissible) with hS
    obtain ⟨p, P, hp, hP⟩ := exists_standardPath_rep S
    have h1 := conn_eq_cls admissible_of_mem_sortedSet convex_sortedSet p (fun t => (P t).1)
      (continuous_subtype_val.comp P.continuous) (fun t => (P t).2) hP
    simp only [P.source, P.target] at h1
    rw [show sortedCoord S = c from sortedCoord_eq hc] at h1
    rw [← h1, conn, standardPath_basepoint, ← hp]
    show ((Path.Homotopic.Quotient.refl _).trans ((standardPath S).trans (standardPath S).symm))
      = _
    rw [Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
    rfl
  have := cls_trans admissible_of_mem_sortedSet convex_sortedSet baseCoord_mem ha hb
  rw [key a ha, key b hb, mul_one] at this
  exact this.symm

end PuncturedTorusBraid
