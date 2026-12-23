import Canon.Lemmas.Bordism.Higher.FramedPoint
import Canon.Lemmas.HigherFusion.GappedBoundary.CurveTimesHalfInterval
import Canon.Lemmas.HigherFusion.GappedBoundary.TorusTimesHalfInterval
import Canon.Lemmas.FurtherNotions.HalfIntervalProduct.Existence
import Canon.Lemmas.FurtherNotions.HalfIntervalProduct.Graph

/-!
# Tests for products with a half-interval

* The source's example, the product with the identity of the point, with the source's numbers.
* A product is Cartesian.  Its framing does not change along the half-interval and consists of the
  vector of the half-interval, at its number, and the frame of the bordism.
* A framed bordism is one again when its framing turns.  Two turns add up, and a quarter turn moves
  the vectors as in the source.
* The half-interval is the product of the point, but of no empty bordism and not of the point with
  its frame reversed.  The circle thickened by a line and the torus have products too.
* A product runs from nothing to the bordism and determines it, along its free end the vector of the
  half-interval points inward, and products commute with the simplicial maps in the other directions.
* Every framed bordism has a product.  For a nonempty `k`-morphism the one in the direction `k` is a
  bordism with coloured boundary exactly when the morphism is a closed manifold, and then it is unique
  up to a path.
* A bordism with free boundary is a product only with the vector of the half-interval last.  For any
  other number the frame makes a quarter turn along the free boundary, as in the source: this takes
  the point to a bordism from nothing to it, and the identity of the point to that of this bordism.
-/

namespace FurtherNotions.HalfIntervalSanity

open CategoryTheory Simplicial Opposite Bundle
open HigherCat HigherBord HigherFusion CobordismProgram FurtherTheory.FreeBoundary HalfInterval

noncomputable section

variable {n : ℕ}

/-- The `n`-framed bordisms of the level `K`. -/
abbrev FramedBordism (K : Fin n → SimplexCategory) : Type :=
  (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌

/-- The `n`-framed bordisms with coloured boundary of the level `K`; no condition ties the frame to
the boundary. -/
abbrev ColouredBordism (K : Fin n → SimplexCategory) : Type :=
  (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
    n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌

/-- The `(n + 1)`-framed bordisms with free boundary of the level `K'`: the last vector of the frame
points inward along the boundary. -/
abbrev FreeBordism (K' : Fin (n + 1) → SimplexCategory) : Type :=
  (((freeBoundaryBord n).obj (1 : ℕ)).obj (op K')) _⦋0⦌

/-- The triples of a point, a tangent vector and the coordinates of this vector in a frame.  The
point and the vector have components in `ℝ^∞` and in the box. -/
abbrev Triple (n : ℕ) : Type :=
  GraphInf (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n 0

/-- The coordinates in the frame of the tangent vector of a triple. -/
def Triple.coord (z : Triple n) : Fin n → ℝ :=
  show EuclideanSpace ℝ (Fin n) from z.2.snd

/-- The identity of an object `q` of the framed bordisms, as an arrow or in more directions. -/
def identity (K : Fin n → SimplexCategory) (q : FramedBordism (zeroIndex n)) : FramedBordism K :=
  (((PBordFrGamma n n).obj (1 : ℕ)).map
    (show K ⟶ zeroIndex n from fun _ => SimplexCategory.const _ ⦋0⦌ 0).op).app (op ⦋0⦌) q

/-- A vector of `ℝ^∞` on the first axis. -/
theorem eq_single_zero_iff {x : ℕ → ℝ} {a : ℝ} :
    x = Pi.single 0 a ↔ x 0 = a ∧ ∀ l, x (l + 1) = 0 := by
  refine ⟨by rintro rfl; simp, fun ⟨h0, h⟩ => funext fun l => ?_⟩
  cases l with
  | zero => simpa using h0
  | succ l => simpa using h l

/-! ### The constant framing of a product -/

section ConstantFraming

variable {k i i' : Fin (n + 1)} {c : ℝ} {J : Fin (n + 1) → ℕ} {I : ∀ i, IntSimplex (J i) 0}
  {M : Set (Triple n)} {z : Triple (n + 1)} {K : Fin n → SimplexCategory} {q : FramedBordism K}

/-- The identity of the point is the unit cube with the coordinate vectors as its frame. -/
theorem mem_identity_point_iff (K : Fin n → SimplexCategory) (w : Triple n) :
    w ∈ (identity K (PBordFrGamma.point n)).1.2 0 ↔
      w.1.1.1 = 0 ∧ (∀ l, w.1.1.2.1 l ∈ Set.Ioo 0 1) ∧ w.1.2.1 = 0 ∧ w.coord = w.1.2.2 := by
  refine Iff.trans (and_congr_left fun hb => StrSimplex.mem_graphInf_box _ _ _ _) ?_
  constructor
  · rintro ⟨⟨hx, -, hv, hf⟩, hb⟩
    refine ⟨hx, fun l => hb l, hv, ?_⟩
    exact congrArg (fun e : TotalSpace (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) =>
        WithLp.ofLp (show EuclideanSpace ℝ (Fin n) from e.snd)) hf
  · rintro ⟨hx, hb, hv, hf⟩
    exact ⟨⟨hx, fun l => hb l, hv, TotalSpace.ext rfl (heq_of_eq (congrArg (WithLp.toLp 2) hf))⟩,
      fun l => hb l⟩

/-- The coordinate that `putLast i` puts last. -/
theorem lastCoord_putLast (i : Fin (n + 1)) (z : Triple (n + 1)) :
    GraphInf.lastCoord (putLast i z) = z.coord i := by
  simp [GraphInf.lastCoord, Triple.coord]

/-- The source's example `I × X` for the identity `X` of the point, with its numbers: `X` has the
directions `0` and `2` and the half-interval the direction `1`.  The frame of the product consists
of the coordinate vectors in their order. -/
theorem mem_timesHalfInterval_identity_iff {J : Fin 3 → ℕ} {I : ∀ i, IntSimplex (J i) 0}
    (K : Fin 2 → SimplexCategory) (z : Triple 3) :
    z ∈ timesHalfInterval 1 1 c I ((identity K (PBordFrGamma.point 2)).1.2 0) ↔
      z.1.1.2 ∈ boxFamily I ∧ z.1.1.2.1 0 ∈ Set.Ioo 0 1 ∧ z.1.1.2.1 2 ∈ Set.Ioo 0 1 ∧
        c ≤ z.1.1.2.1 1 ∧ z.1.1.1 = Pi.single 0 (z.1.1.2.1 1 - c) ∧
          z.1.2.1 = Pi.single 0 (z.1.2.2 1) ∧ z.coord = z.1.2.2 := by
  have hd : dropHalfInterval 1 (putLast 1 z) ∈ (identity K (PBordFrGamma.point 2)).1.2 0 ↔
      (∀ l, z.1.1.1 (l + 1) = 0) ∧ (z.1.1.2.1 0 ∈ Set.Ioo 0 1 ∧ z.1.1.2.1 2 ∈ Set.Ioo 0 1) ∧
        (∀ l, z.1.2.1 (l + 1) = 0) ∧ z.coord 0 = z.1.2.2 0 ∧ z.coord 2 = z.1.2.2 2 := by
    rw [mem_identity_point_iff, funext_iff, funext_iff, funext_iff, Fin.forall_fin_two,
      Fin.forall_fin_two]
    exact Iff.rfl
  have hl := lastCoord_putLast 1 z
  rw [eq_single_zero_iff, eq_single_zero_iff]
  refine ⟨fun ⟨h0, hb, hx, hv, h1, h⟩ => ?_, fun ⟨hb, h0, h2, hc, hx, hv, hf⟩ => ?_⟩
  · obtain ⟨hx', ⟨hb0, hb2⟩, hv', hf0, hf2⟩ := hd.1 h
    refine ⟨hb, hb0, hb2, by linarith, ⟨hx, hx'⟩, ⟨hv, hv'⟩, funext fun l => ?_⟩
    fin_cases l
    exacts [hf0, hl.symm.trans h1, hf2]
  · exact ⟨by rw [hx.1]; linarith, hb, hx.1, hv.1, hl.trans (congrFun hf 1),
      hd.2 ⟨hx.2, ⟨h0, h2⟩, hv.2, congrFun hf 0, congrFun hf 2⟩⟩

/-- The product is Cartesian: over a tangent vector `w` of `M` it has exactly one for each point `s`
of the half-interval and each tangent number `u` of it. -/
theorem existsUnique_mem_timesHalfInterval {w : Triple n} (hw : w ∈ M) {s : ℝ} (hs : c ≤ s)
    (hb : (k.insertNth s w.1.1.2.1, w.1.1.2.2) ∈ boxFamily I) (i : Fin (n + 1)) (u : ℝ) :
    ∃! z : Triple (n + 1), z ∈ timesHalfInterval k i c I M ∧ z.1.1.2.1 k = s ∧ z.1.2.2 k = u ∧
      dropHalfInterval k (putLast i z) = w := by
  let z : Triple (n + 1) := (((fun l => Nat.casesOn l (s - c) w.1.1.1, k.insertNth s w.1.1.2.1,
      w.1.1.2.2), (fun l => Nat.casesOn l u w.1.2.1, k.insertNth u w.1.2.2)),
    ⟨PUnit.unit, WithLp.toLp 2 (i.insertNth (α := fun _ => ℝ) u w.coord)⟩)
  have hd : dropHalfInterval k (putLast i z) = w := by
    refine Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext ?_ rfl)) (Prod.ext rfl ?_))
      (TotalSpace.ext rfl (heq_of_eq ?_))
    · exact Fin.removeNth_insertNth (α := fun _ => ℝ) k s w.1.1.2.1
    · exact Fin.removeNth_insertNth (α := fun _ => ℝ) k u w.1.2.2
    · ext l
      simp [dropHalfInterval, z, Triple.coord]
  refine ⟨z, ⟨⟨?_, hb, ?_, ?_, ?_, hd.symm ▸ hw⟩, ?_, ?_, hd⟩, ?_⟩
  · simpa [z] using hs
  · simp [z]
  · simp [z]
  · rw [lastCoord_putLast]
    simp [z, Triple.coord]
  · simp [z]
  · simp [z]
  · rintro z' ⟨⟨-, -, hx, hv, hl, -⟩, rfl, rfl, rfl⟩
    rw [lastCoord_putLast] at hl
    refine Prod.ext (Prod.ext (Prod.ext ?_ (Prod.ext ?_ rfl)) (Prod.ext ?_ ?_))
      (TotalSpace.ext rfl (heq_of_eq ?_))
    · exact funext fun l => by cases l; exacts [hx, rfl]
    · exact (Fin.insertNth_self_removeNth (α := fun _ => ℝ) k z'.1.1.2.1).symm
    · exact funext fun l => by cases l; exacts [hv, rfl]
    · exact (Fin.insertNth_self_removeNth (α := fun _ => ℝ) k z'.1.2.2).symm
    · ext l
      rcases Fin.eq_self_or_eq_succAbove i l with rfl | ⟨l, rfl⟩
      · simpa [z, Triple.coord] using hl
      · simp [z, Triple.coord, dropHalfInterval, Fin.removeNth]

/-- In the constant framing the vector of the half-interval has the number `i`, and the others are
those of `M` in their order: for `n = 2` and `i = 1` those of `M` have the numbers `0` and `2`. -/
theorem frame_timesHalfInterval (hz : z ∈ timesHalfInterval k i c I M) :
    z.coord i = z.1.2.2 k ∧ ∃ w ∈ M, w.1 = (dropHalfInterval k z).1 ∧
      ∀ l : Fin n, w.coord l = z.coord (i.succAbove l) := by
  obtain ⟨-, -, -, -, hl, hd⟩ := hz
  refine ⟨?_, _, hd, rfl, fun l => ?_⟩
  · rw [← hl]
    simp [GraphInf.lastCoord, Triple.coord]
  · simp [dropHalfInterval, Fin.removeNth, Triple.coord]

/-- The framing is constant: a tangent vector keeps its coordinates in the frame when it is moved
along the half-interval. -/
theorem constant_timesHalfInterval (hz : z ∈ timesHalfInterval k i c I M) {s : ℝ} (hs : c ≤ s)
    (hs₀ : (I k).a 0 z.1.1.2.2 < s) (hs₁ : s < (I k).b (Fin.last _) z.1.1.2.2) :
    ((((Function.update z.1.1.1 0 (s - c), Function.update z.1.1.2.1 k s, z.1.1.2.2), z.1.2), z.2) :
      Triple (n + 1)) ∈ timesHalfInterval k i c I M := by
  obtain ⟨-, hb, -, hv, hl, hd⟩ := hz
  refine ⟨?_, fun l => ?_, ?_, hv, hl, ?_⟩
  · simpa using hs
  · rcases eq_or_ne l k with rfl | h
    · simpa using ⟨hs₀, hs₁⟩
    · simpa [h] using hb l
  · simp
  · refine Set.mem_of_eq_of_mem (y := dropHalfInterval k (putLast i z))
      (Prod.ext (Prod.ext (Prod.ext ?_ (Prod.ext ?_ rfl)) rfl) rfl) hd
    · funext l
      exact Function.update_of_ne (Nat.succ_ne_zero l) (s - c) _
    · exact Fin.removeNth_update (α := fun _ => ℝ) k s z.1.1.2.1

/-- At a point of a framed bordism the zero vector has the coordinates `0` in the frame. -/
theorem zeroVector_mem {w} (hw : w ∈ q.1.2 0) :
    (((w.1.1, 0), ⟨PUnit.unit, (0 : EuclideanSpace ℝ (Fin n))⟩) : GraphInf _ _ _ _) ∈ q.1.2 0 := by
  obtain ⟨⟨r, hr⟩, -⟩ := q.2
  obtain ⟨σ, -, hG⟩ := hr 0
  rw [← hG] at hw ⊢
  obtain ⟨⟨⟨y, w'⟩, hy⟩, rfl⟩ := hw
  refine ⟨⟨(y, 0), hy.1, Submodule.zero_mem _⟩, ?_⟩
  refine Prod.ext (Prod.ext rfl (Prod.ext ?_ rfl)) (TotalSpace.ext rfl (heq_of_eq ?_))
  · exact funext fun i => dite_eq_right_iff.2 fun _ => rfl
  · exact (σ.triv _).map_zero

/-- In the product of a framed bordism the vector number `i` of the frame is the unit vector in the
direction of the half-interval, away from its free end. -/
theorem single_mem_timesHalfInterval (hz : z ∈ timesHalfInterval k i c I (q.1.2 0)) :
    (((z.1.1, (Pi.single 0 1, Pi.single k 1)), ⟨PUnit.unit, EuclideanSpace.single i (1 : ℝ)⟩) :
      Triple (n + 1)) ∈ timesHalfInterval k i c I (q.1.2 0) := by
  obtain ⟨h0, hb, hx, -, -, hd⟩ := hz
  refine ⟨h0, hb, hx, by simp, by simp [GraphInf.lastCoord], ?_⟩
  refine Set.mem_of_eq_of_mem
    (y := (((dropHalfInterval k (putLast i z)).1.1, 0), ⟨PUnit.unit, 0⟩))
    (Prod.ext (Prod.ext rfl (Prod.ext ?_ ?_)) (TotalSpace.ext rfl (heq_of_eq ?_)))
    (zeroVector_mem hd)
  · exact funext fun l => Pi.single_eq_of_ne (Nat.succ_ne_zero l) 1
  · exact funext fun l => Pi.single_eq_of_ne (Fin.succAbove_ne k l) 1
  · ext l
    simp [dropHalfInterval, Fin.removeNth]

/-- Nonempty products in which the vector of the half-interval has different numbers are
different. -/
theorem timesHalfInterval_number_injective (hz : z ∈ timesHalfInterval k i c I (q.1.2 0))
    (h : timesHalfInterval k i c I (q.1.2 0) = timesHalfInterval k i' c I (q.1.2 0)) : i = i' := by
  have h1 := (frame_timesHalfInterval (h ▸ single_mem_timesHalfInterval hz)).1
  by_contra hne
  simp [Triple.coord, Ne.symm hne] at h1

end ConstantFraming

/-! ### Turning a framing -/

section Turned

variable {K : Fin n → SimplexCategory} {K' : Fin (n + 1) → SimplexCategory} {k : Fin (n + 1)}
  {q : FramedBordism K} {N : ColouredBordism K'} {j : Fin n} {θ θ' : C(Fin (n + 1) → ℝ, ℝ)}
  {M : Set (Triple (n + 1))}

/-- A framed bordism with its framing turned is a framed bordism with the same intervals. -/
theorem exists_framedBordism_turned (p : FramedBordism K') (j : Fin n)
    (θ : C(Fin (n + 1) → ℝ, ℝ)) :
    ∃ p' : FramedBordism K', p'.1.1 = p.1.1 ∧ p'.1.2 0 = turnedFraming j θ (p.1.2 0) :=
  exists_turnedFraming j θ p

/-- So is a framed bordism with coloured boundary, such as a product with a half-interval. -/
theorem exists_colouredBordism_turned (N : ColouredBordism K') (j : Fin n)
    (θ : C(Fin (n + 1) → ℝ, ℝ)) :
    ∃ N' : ColouredBordism K', N'.1.1 = N.1.1 ∧ N'.1.2 0 = turnedFraming j θ (N.1.2 0) :=
  exists_turnedFraming_coloured j θ N

/-- Turning a framing keeps the points of the manifold and their tangent vectors. -/
theorem exists_mem_turnedFraming_iff (v) :
    (∃ f, ((v, f) : Triple (n + 1)) ∈ turnedFraming j θ M) ↔ ∃ f, (v, f) ∈ M := by
  refine ⟨fun ⟨_, h⟩ => ⟨_, h⟩, fun ⟨f, h⟩ => ?_⟩
  rw [← image_turnBack]
  exact ⟨_, (v, f), h, rfl⟩

/-- The frame turns at each point through the angle of this point: where the angle is `0` the
framing is the old one. -/
theorem mem_turnedFraming_of_eq_zero {z : Triple (n + 1)} (h : θ z.1.1.2.1 = 0) :
    z ∈ turnedFraming j θ M ↔ z ∈ M := by
  refine iff_of_eq (congrArg (· ∈ M) (Prod.ext rfl (TotalSpace.ext rfl (heq_of_eq ?_))))
  ext i
  simp [h]

/-- Two turns add up, so a turn is undone by the turn through minus the angle. -/
theorem turnedFraming_add :
    turnedFraming j θ (turnedFraming j θ' M) = turnedFraming j (θ' + θ) M :=
  turnedFraming_turnedFraming j θ θ' M

/-- A quarter turn everywhere: the tangent vector that was number `j` of the frame becomes number
`n`, and minus the one that was number `n` becomes number `j`.  For `n = 2` and `j = 1` the source
writes that `f₂` is sent to `f₁` and `f₁` to `-f₂`. -/
theorem turnedFraming_quarter (v : TotalInf (n + 1) 0 × ((ℕ → ℝ) × (Fin (n + 1) → ℝ))) :
    (((v, ⟨PUnit.unit, EuclideanSpace.single (Fin.last n) (1 : ℝ)⟩) : Triple (n + 1)) ∈
        turnedFraming j (.const _ (Real.pi / 2)) M ↔
      ((v, ⟨PUnit.unit, EuclideanSpace.single j.castSucc (1 : ℝ)⟩) : Triple (n + 1)) ∈ M) ∧
    (((v, ⟨PUnit.unit, EuclideanSpace.single j.castSucc (1 : ℝ)⟩) : Triple (n + 1)) ∈
        turnedFraming j (.const _ (Real.pi / 2)) M ↔
      ((v, ⟨PUnit.unit, -EuclideanSpace.single (Fin.last n) (1 : ℝ)⟩) : Triple (n + 1)) ∈ M) := by
  constructor <;>
  · refine iff_of_eq (congrArg (· ∈ M) (Prod.ext rfl (TotalSpace.ext rfl (heq_of_eq ?_))))
    ext i
    cases i using Fin.lastCases with
    | last => simp
    | cast i =>
      rcases eq_or_ne i j with rfl | h
      · simp
      · simp [h]

/-- The quarter turn back, the last step of the source: the tangent vector that was number `n` of the
frame becomes number `j`, and minus the one that was number `j` becomes number `n`. -/
theorem turnedFraming_quarter_back (v : TotalInf (n + 1) 0 × ((ℕ → ℝ) × (Fin (n + 1) → ℝ))) :
    (((v, ⟨PUnit.unit, EuclideanSpace.single j.castSucc (1 : ℝ)⟩) : Triple (n + 1)) ∈
        turnedFraming j (.const _ (-(Real.pi / 2))) M ↔
      ((v, ⟨PUnit.unit, EuclideanSpace.single (Fin.last n) (1 : ℝ)⟩) : Triple (n + 1)) ∈ M) ∧
    (((v, ⟨PUnit.unit, EuclideanSpace.single (Fin.last n) (1 : ℝ)⟩) : Triple (n + 1)) ∈
        turnedFraming j (.const _ (-(Real.pi / 2))) M ↔
      ((v, ⟨PUnit.unit, -EuclideanSpace.single j.castSucc (1 : ℝ)⟩) : Triple (n + 1)) ∈ M) := by
  constructor <;>
  · refine iff_of_eq (congrArg (· ∈ M) (Prod.ext rfl (TotalSpace.ext rfl (heq_of_eq ?_))))
    ext i
    cases i using Fin.lastCases with
    | last => simp
    | cast i =>
      rcases eq_or_ne i j with rfl | h
      · simp
      · simp [h]

/-- The frame of the source's example `I × X` after a quarter turn: the coordinate vector `∂₀`,
minus `∂₂` and `∂₁`, so that the vector of the half-interval comes last. -/
theorem mem_turnedFraming_identity_iff {J : Fin 3 → ℕ} {I : ∀ i, IntSimplex (J i) 0} {c : ℝ}
    (K : Fin 2 → SimplexCategory) (z : Triple 3) :
    z ∈ turnedFraming 1 (.const _ (Real.pi / 2))
        (timesHalfInterval 1 1 c I ((identity K (PBordFrGamma.point 2)).1.2 0)) ↔
      (∃ f, (z.1, f) ∈ timesHalfInterval 1 1 c I ((identity K (PBordFrGamma.point 2)).1.2 0)) ∧
        z.coord = ![z.1.2.2 0, -z.1.2.2 2, z.1.2.2 1] := by
  have hf : Triple.coord (turnHalfIntervalFrame 1 (Real.pi / 2) z) =
      ![z.coord 0, z.coord 2, -z.coord 1] := by
    funext l
    fin_cases l <;> simp [Triple.coord, Function.update]
  constructor
  · intro h
    have hz := hf.symm.trans ((mem_timesHalfInterval_identity_iff K _).1 h).2.2.2.2.2.2
    refine ⟨⟨_, h⟩, funext fun l => ?_⟩
    fin_cases l
    exacts [congrFun hz 0, neg_eq_iff_eq_neg.1 (congrFun hz 2), congrFun hz 1]
  · rintro ⟨⟨f, h⟩, hz⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := (mem_timesHalfInterval_identity_iff K _).1 h
    refine (mem_timesHalfInterval_identity_iff K _).2 ⟨h1, h2, h3, h4, h5, h6, hf.trans ?_⟩
    funext l
    fin_cases l
    exacts [congrFun hz 0, congrFun hz 2, neg_eq_iff_eq_neg.2 (congrFun hz 1)]

/-- The product with the vector of the half-interval number `j` and its frame turned is a bordism
with free boundary exactly when the turn is a quarter turn along the free boundary. -/
theorem exists_freeBordism_turned_iff (h : IsTimesHalfInterval k j.castSucc q N.1.1 (N.1.2 0))
    (θ : C(Fin (n + 1) → ℝ, ℝ)) :
    (∃ p : FreeBordism K', p.1.1.1 = N.1.1 ∧ p.1.1.2 0 = turnedFraming j θ (N.1.2 0)) ↔
      ∀ z ∈ N.1.2 0, z.1.1.1 0 = 0 → Real.sin (θ z.1.1.2.1) = 1 :=
  exists_turned_product_iff h θ

end Turned

/-! ### Bordisms that are products -/

/-- The standard half-interval is the product of the point with a half-interval in the first
direction, whose vector comes last. -/
theorem isTimesHalfInterval_halfInterval (n : ℕ) :
    IsTimesHalfInterval (K := zeroIndex n) 0 (Fin.last n) (PBordFrGamma.point n)
      (halfInterval n).1.1.1 ((halfInterval n).1.1.2 0) := by
  refine toColoured_iff.2 ⟨fun i => rfl, rfl, fun i j j' _ => ?_, 1 / 2,
    show (1 / 4 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 3 / 4 by norm_num, fun z => ?_⟩
  · obtain rfl : j = 0 := Fin.ext (Nat.lt_one_iff.1 j.isLt)
    obtain rfl : j' = 0 := Fin.ext (Nat.lt_one_iff.1 j'.isLt)
    exact ⟨rfl, rfl⟩
  obtain ⟨z, e⟩ := z
  have hbox : z.1.2 ∈ boxFamily (halfInterval n).1.1.1 ↔ ∀ i, 0 < z.1.2.1 i ∧ z.1.2.1 i < 1 :=
    forall_congr' fun i => by cases i using Fin.cases <;> exact Iff.rfl
  rw [mem_halfInterval_iff, PBordFrGamma.mem_point_graph, eq_single_zero_iff, eq_single_zero_iff,
    hbox]
  dsimp only
  constructor
  · rintro ⟨h1, h2, ⟨h3, h3'⟩, ⟨h4, h4'⟩, rfl⟩
    refine ⟨by linarith, h1, h3, h4, ?_, funext h3', fun i => h1 i.succ, funext h4', ?_⟩
    · simp [GraphInf.lastCoord]
    · refine congrArg (TotalSpace.mk PUnit.unit) ?_
      ext i
      simp [dropHalfInterval, Fin.tail]
  · rintro ⟨h1, h2, h3, h4, h5, h3', -, h4', h6⟩
    refine ⟨h2, by linarith, ⟨h3, congrFun h3'⟩, ⟨h4, congrFun h4'⟩, ?_⟩
    refine TotalSpace.ext rfl (heq_of_eq ?_)
    ext i
    cases i using Fin.lastCases with
    | last => simpa [GraphInf.lastCoord] using h5
    | cast i =>
      have h := congrArg (fun e : TotalSpace (EuclideanSpace ℝ (Fin n))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) =>
          (show EuclideanSpace ℝ (Fin n) from e.snd) i) h6
      simpa [dropHalfInterval, Fin.tail, Fin.removeNth] using h

/-- The circle times a line times a half-interval is the product of the thickened circle with a
half-interval in the direction after the circle's. -/
theorem isTimesHalfInterval_thickened_circle :
    IsTimesHalfInterval 1 (Fin.last 2) CurveTimesHalfInterval.curve
      CurveTimesHalfInterval.halfCurve.1.1.1 (CurveTimesHalfInterval.halfCurve.1.1.2 0) := by
  refine toColoured_iff.2 ⟨fun i => by fin_cases i <;> rfl, rfl,
    fun i j j' hj => ?_, 1 / 2, ?_, ?_, CurveTimesHalfInterval.mem_halfCurve_iff⟩
  · rw [CurveTimesHalfInterval.curve_intervals, CurveTimesHalfInterval.halfCurve_intervals]
    revert j j'
    fin_cases i
    all_goals
      intro j j' hj
      fin_cases j <;> fin_cases j' <;>
        first
        | exact ⟨rfl, rfl⟩
        | exact absurd hj (by decide)
  · rw [CurveTimesHalfInterval.halfCurve_intervals]
    exact show (1 / 4 : ℝ) < 1 / 2 by norm_num
  · rw [CurveTimesHalfInterval.halfCurve_intervals]
    exact show (1 / 2 : ℝ) < 3 / 4 by norm_num

/-- The torus has a product with a half-interval in the third direction. -/
theorem isTimesHalfInterval_torus :
    IsTimesHalfInterval 2 (Fin.last 2) TorusTimesHalfInterval.torus
      TorusTimesHalfInterval.halfTorus.1.1.1 (TorusTimesHalfInterval.halfTorus.1.1.2 0) :=
  TorusTimesHalfInterval.isTimesHalfInterval_halfTorus

/-- The point has products with a half-interval in which the vector of the half-interval has any
number, also the number `1` of the source. -/
theorem exists_isTimesHalfInterval_point (n : ℕ) (i : Fin (n + 1)) :
    ∃ p : ColouredBordism (arrowIndex n),
      IsTimesHalfInterval (K := zeroIndex n) 0 i (PBordFrGamma.point n) p.1.1 (p.1.2 0) :=
  ⟨_, (isTimesHalfInterval_changeFrame_iff i _).2 (isTimesHalfInterval_halfInterval n)⟩

/-- So have the circle thickened by a line and the torus. -/
theorem exists_isTimesHalfInterval_examples (i : Fin 3) :
    (∃ p : ColouredBordism CurveTimesHalfInterval.halfCurveLevel,
        IsTimesHalfInterval 1 i CurveTimesHalfInterval.curve p.1.1 (p.1.2 0)) ∧
      ∃ p : ColouredBordism TorusTimesHalfInterval.halfTorusLevel,
        IsTimesHalfInterval 2 i TorusTimesHalfInterval.torus p.1.1 (p.1.2 0) :=
  ⟨⟨_, (isTimesHalfInterval_changeFrame_iff i _).2 isTimesHalfInterval_thickened_circle⟩,
    ⟨_, (isTimesHalfInterval_changeFrame_iff i _).2 isTimesHalfInterval_torus⟩⟩

section Properties

variable {K : Fin n → SimplexCategory} {K' : Fin (n + 1) → SimplexCategory} {k i i' : Fin (n + 1)}
  {q q' : FramedBordism K} {p : ColouredBordism K'} {J : Fin (n + 1) → ℕ}
  {I : ∀ j, IntSimplex (J j) 0} {N : Set (Triple (n + 1))}

/-- Every framed bordism has a product with a half-interval, in every direction and with every number
of the vector of the half-interval: an arc from nothing to two points too. -/
theorem exists_isTimesHalfInterval (q : FramedBordism K) (k i : Fin (n + 1)) :
    ∃ (J : Fin (n + 1) → ℕ) (I : ∀ j, IntSimplex (J j) 0) (N : Set (Triple (n + 1))),
      IsTimesHalfInterval k i q I N := by
  let S : Fin (n + 1) → Σ m : ℕ, IntSimplex m 0 :=
    k.insertNth (α := fun _ => Σ m : ℕ, IntSimplex m 0) ⟨1, (halfInterval n).1.1.1 0⟩
      fun j => ⟨(K j).len, q.1.1 j⟩
  have hk : S k = ⟨1, (halfInterval n).1.1.1 0⟩ := Fin.insertNth_apply_same _ _ _
  have hj (j : Fin n) : S (k.succAbove j) = ⟨(K j).len, q.1.1 j⟩ :=
    Fin.insertNth_apply_succAbove _ _ _ _
  have he {S T : Σ m : ℕ, IntSimplex m 0} (h : S = T) (l : Fin (S.1 + 1)) (l' : Fin (T.1 + 1))
      (hl : (l : ℕ) = l') (s : ExtSimplex 0) : S.2.a l s = T.2.a l' s ∧ S.2.b l s = T.2.b l' s := by
    subst h
    obtain rfl := Fin.ext hl
    exact ⟨rfl, rfl⟩
  refine ⟨fun j => (S j).1, fun j => (S j).2, _, isTimesHalfInterval_iff.2
    ⟨fun j => congrArg Sigma.fst (hj j), congrArg Sigma.fst hk, fun j l l' hl => he (hj j) l l' hl _,
      1 / 2, ?_, ?_, rfl⟩⟩
  · refine ((he hk 0 0 rfl _).2).trans_lt (show (1 / 4 : ℝ) < 1 / 2 by norm_num)
  · refine lt_of_lt_of_eq (show (1 / 2 : ℝ) < 3 / 4 by norm_num)
      (he hk (Fin.last _) (Fin.last _) (congrArg Sigma.fst hk) _).1.symm

/-- The product with a half-interval starts from nothing: no point of it lies over the first
interval of the new direction. -/
theorem lt_of_mem_product (h : IsTimesHalfInterval k i q I N) {z} (hz : z ∈ N) :
    (I k).b 0 (ExtSimplex.vertex 0) < z.1.1.2.1 k := by
  obtain ⟨-, -, -, -, c, hc, -, hp⟩ := h
  rw [hp] at hz
  obtain ⟨h0, -, hx, -, -, -⟩ := hz
  linarith

/-- Every triple of the product lies over one of the bordism. -/
theorem dropHalfInterval_mem (h : IsTimesHalfInterval k i q I N) {z} (hz : z ∈ N) :
    dropHalfInterval k (putLast i z) ∈ q.1.2 0 := by
  obtain ⟨-, -, -, -, c, -, -, hp⟩ := h
  exact (hp.le hz).2.2.2.2.2

/-- Along the free end of a product the vector number `i` of the frame points inward and the others
are tangent: the coordinate number `i` of a tangent vector has the sign of its height. -/
theorem sign_coord_freeEnd (h : IsTimesHalfInterval k i q I N) {z} (hz : z ∈ N)
    (h0 : z.1.1.1 0 = 0) : SignType.sign (Triple.coord z i) = SignType.sign (z.1.2.1 0) := by
  rw [← lastCoord_putLast]
  exact h.1 _ ⟨z, hz, rfl⟩ h0

/-- So a bordism with coloured boundary that is a product in which the vector of the half-interval
comes last is a bordism with free boundary. -/
theorem exists_freeBordism_eq (h : IsTimesHalfInterval k (Fin.last n) q p.1.1 (p.1.2 0)) :
    ∃ r : FreeBordism K', freeBoundaryBord.toColoured r = p :=
  exists_toColoured_eq h

/-- The manifold of a framed bordism lies over the box of its intervals. -/
theorem mem_boxFamily {w} (hw : w ∈ q.1.2 0) : w.1.1.2 ∈ boxFamily q.1.1 := by
  obtain ⟨⟨r, hr⟩, -⟩ := q.2
  obtain ⟨σ, hI, hG⟩ := hr 0
  rw [← hG] at hw
  obtain ⟨⟨⟨y, w'⟩, hy⟩, rfl⟩ := hw
  rw [← hI]
  exact σ.subset_box _ hy.1

/-- Over the free end `x_0 = 0` of the product lies a copy of the bordism: every triple of the
bordism lies under one of the product at the height `0`. -/
theorem exists_mem_freeEnd (h : IsTimesHalfInterval k i q I N) {w} (hw : w ∈ q.1.2 0) :
    ∃ z ∈ N, z.1.1.1 0 = 0 ∧ dropHalfInterval k (putLast i z) = w := by
  obtain ⟨-, hlen, hk, hends, c, hc, hc', hp⟩ := h
  have hb : (k.insertNth c w.1.1.2.1, w.1.1.2.2) ∈ boxFamily I := fun l => by
    rw [show w.1.1.2.2 = ExtSimplex.vertex 0 from Subsingleton.elim _ _]
    rcases Fin.eq_self_or_eq_succAbove k l with rfl | ⟨j, rfl⟩
    · simp only [Fin.insertNth_apply_same]
      exact ⟨((I l).lt 0 _).trans hc, hc'.trans ((I l).lt _ _)⟩
    · simp only [Fin.insertNth_apply_succAbove]
      obtain ⟨ha, hb⟩ := mem_boxFamily hw j
      rw [show w.1.1.2.2 = ExtSimplex.vertex 0 from Subsingleton.elim _ _] at ha hb
      exact ⟨(hends j 0 0 rfl).1 ▸ ha, (hends j (Fin.last _) (Fin.last _) (hlen j)).2 ▸ hb⟩
  obtain ⟨z, ⟨hz, hs, -, hd⟩, -⟩ := existsUnique_mem_timesHalfInterval (k := k) hw le_rfl hb i 0
  exact ⟨z, hp ▸ hz, by rw [hz.2.2.1, hs, sub_self], hd⟩

/-- The product determines the bordism. -/
theorem eq_of_isTimesHalfInterval (h : IsTimesHalfInterval k i q I N)
    (h' : IsTimesHalfInterval k i q' I N) : q = q' := by
  have key : ∀ {q q' : FramedBordism K}, IsTimesHalfInterval k i q I N →
      IsTimesHalfInterval k i q' I N → q.1.2 0 ⊆ q'.1.2 0 := fun h h' w hw => by
    obtain ⟨z, hz, -, rfl⟩ := exists_mem_freeEnd h hw
    exact dropHalfInterval_mem h' hz
  have hI : ∀ (j : Fin n) (l : Fin ((K j).len + 1)) (s : ExtSimplex 0),
      (q.1.1 j).a l s = (q'.1.1 j).a l s ∧ (q.1.1 j).b l s = (q'.1.1 j).b l s := fun j l s => by
    rw [show s = ExtSimplex.vertex 0 from Subsingleton.elim _ _]
    obtain ⟨ha, hb⟩ := h.2.2.2.1 j (l.cast (by rw [h.2.1])) l rfl
    obtain ⟨ha', hb'⟩ := h'.2.2.2.1 j (l.cast (by rw [h.2.1])) l rfl
    exact ⟨ha.symm.trans ha', hb.symm.trans hb'⟩
  refine Subtype.ext (Prod.ext (funext fun j => ?_) (funext fun β => ?_))
  · exact IntSimplex.ext (funext₂ fun l s => (hI j l s).1) (funext₂ fun l s => (hI j l s).2)
  · obtain rfl : β = 0 := Subsingleton.elim _ _
    exact (key h h').antisymm (key h' h)

/-- The half-interval is the product of no bordism with an empty manifold. -/
theorem not_isTimesHalfInterval_of_empty (i : Fin (n + 1)) (q : FramedBordism (zeroIndex n))
    (h : q.1.2 0 = ∅) :
    ¬ IsTimesHalfInterval 0 i q (halfInterval n).1.1.1 ((halfInterval n).1.1.2 0) := by
  intro hp
  obtain ⟨z, hz, -⟩ := exists_mem_freeEnd (isTimesHalfInterval_halfInterval n)
    (w := (((0, fun _ => 1 / 2, ExtSimplex.vertex 0), (0, 0)), ⟨PUnit.unit, 0⟩))
    ((PBordFrGamma.mem_point_graph n _).2 ⟨rfl, fun _ => by norm_num, rfl, rfl⟩)
  have hd := dropHalfInterval_mem hp hz
  rw [h] at hd
  exact hd

/-- The half-interval followed by the identity of its end, a pair of composable arrows. -/
def halfIntervalPair (n : ℕ) : ColouredBordism ((consFunctor n).obj (⦋2⦌, zeroIndex n)) :=
  ((coloured (n + 1) (n + 1)).map ((consFunctor n).map (X := (⦋2⦌, zeroIndex n))
    (Y := (⦋1⦌, zeroIndex n)) (SimplexCategory.σ 1, 𝟙 _)).op).app (op ⦋0⦌)
      (freeBoundaryBord.toColoured (halfInterval n))

/-- A product is one arrow of the new direction: the half-interval followed by the identity of its
end is the product of no bordism. -/
theorem not_isTimesHalfInterval_pair (n : ℕ) (i : Fin (n + 1)) (q : FramedBordism (zeroIndex n)) :
    ¬ IsTimesHalfInterval 0 i q (halfIntervalPair n).1.1 ((halfIntervalPair n).1.2 0) :=
  fun h => absurd h.2.2.1 (show 2 ≠ 1 by decide)

/-- The product of a nonempty bordism determines the number of the vector of the half-interval. -/
theorem number_eq_of_isTimesHalfInterval (h : IsTimesHalfInterval k i q I N)
    (h' : IsTimesHalfInterval k i' q' I N) (hq : (q.1.2 0).Nonempty) : i = i' := by
  obtain ⟨w, hw⟩ := hq
  obtain ⟨z, hz, -⟩ := exists_mem_freeEnd h hw
  obtain ⟨-, -, -, -, c, -, -, hp⟩ := h
  obtain ⟨-, -, -, -, c', -, -, hp'⟩ := h'
  rw [hp] at hz hp'
  have h1 := (frame_timesHalfInterval (hp'.le (single_mem_timesHalfInterval hz))).1
  by_contra hne
  simp [Triple.coord, Ne.symm hne] at h1

/-- A bordism with free boundary is the product of a nonempty bordism only if the vector of the
half-interval is the last one. -/
theorem number_eq_last {p : FreeBordism K'}
    (h : IsTimesHalfInterval k i q p.1.1.1 (p.1.1.2 0)) (hq : (q.1.2 0).Nonempty) :
    i = Fin.last n := by
  obtain ⟨w, hw⟩ := hq
  obtain ⟨z, hz, h0, -⟩ := exists_mem_freeEnd h hw
  obtain ⟨-, -, -, -, c, -, -, hp⟩ := h
  rw [hp] at hz
  have h1 := p.2 0 _ (hp.ge (single_mem_timesHalfInterval hz)) h0
  by_contra hne
  simp [GraphInf.lastCoord, hne] at h1

/-- Products with a half-interval commute with the simplicial maps in the other directions: the
image of the product is the product of the image, so that sources, targets, pieces and identities
of a product are those of the bordism times the half-interval. -/
theorem isTimesHalfInterval_map (h : IsTimesHalfInterval k i q p.1.1 (p.1.2 0))
    {K₁ : Fin n → SimplexCategory} {K₁' : Fin (n + 1) → SimplexCategory} (g : K₁ ⟶ K)
    (g' : K₁' ⟶ K') (hk : (K₁' k).len = 1) (hgk : ∀ l, ((g' k).toOrderHom l : ℕ) = l)
    (hlen : ∀ i, (K₁' (k.succAbove i)).len = (K₁ i).len)
    (hg : ∀ i (l : Fin ((K₁' (k.succAbove i)).len + 1)) (l' : Fin ((K₁ i).len + 1)),
      (l : ℕ) = l' →
      ((g' (k.succAbove i)).toOrderHom l : ℕ) = (g i).toOrderHom l') :
    IsTimesHalfInterval k i ((((PBordFrGamma n n).obj (1 : ℕ)).map g.op).app (op ⦋0⦌) q)
      (((coloured (n + 1) (n + 1)).map g'.op).app (op ⦋0⦌) p).1.1
      ((((coloured (n + 1) (n + 1)).map g'.op).app (op ⦋0⦌) p).1.2 0) := by
  obtain ⟨-, hl, hk', hends, c, hc, hc', hp⟩ := h
  have h0 : (g' k).toOrderHom 0 = 0 := Fin.ext (hgk 0)
  have h1 : (g' k).toOrderHom (Fin.last _) = Fin.last _ :=
    Fin.ext ((hgk _).trans (hk.trans hk'.symm))
  have ha := congrArg (fun l => (p.1.1 k).a l (ExtSimplex.vertex 0)) h1
  refine isTimesHalfInterval_iff.2 ⟨hlen, hk, fun i l l' hl => hends i _ _ (hg i l l' hl), c,
    (congrArg (fun l => (p.1.1 k).b l (ExtSimplex.vertex 0)) h0).le.trans_lt hc,
    hc'.trans_le ha.ge, Set.ext fun z => ?_⟩
  have hq : z.1.1.2 ∈ boxFamily (((coloured (n + 1) (n + 1)).map g'.op).app (op ⦋0⦌) p).1.1 →
      ∀ i, (q.1.1 i).a ((g i).toOrderHom 0) z.1.1.2.2 < z.1.1.2.1 (k.succAbove i) ∧
        z.1.1.2.1 (k.succAbove i) < (q.1.1 i).b ((g i).toOrderHom (Fin.last _)) z.1.1.2.2 := by
    intro hbox i
    have hs : z.1.1.2.2 = ExtSimplex.vertex 0 := Subsingleton.elim _ _
    have hb := hbox (k.succAbove i)
    rw [hs] at hb ⊢
    rw [← (hends i _ _ (hg i 0 0 rfl)).1,
      ← (hends i _ _ (hg i (Fin.last _) (Fin.last _) (hlen i))).2]
    exact hb
  have hb := boxFamily_reindex_subset p.1.1 (fun i => (g' i).toOrderHom) (a := z.1.1.2)
  constructor
  · rintro ⟨hz, hbox⟩
    obtain ⟨e0, -, e2, e3, e4, e5⟩ := hp.le hz
    exact ⟨e0, hbox, e2, e3, e4, e5, hq hbox⟩
  · rintro ⟨e0, hbox, e2, e3, e4, e5, -⟩
    exact ⟨hp.ge ⟨e0, hb hbox, e2, e3, e4, e5⟩, hbox⟩

/-- The identity of an arrow `p` of the first direction, in the other directions. -/
def identityArrow {X : NUpleSimplicialSpace.{0} (n + 1)} (K : Fin n → SimplexCategory)
    (p : (X.obj (op (arrowIndex n))) _⦋0⦌) :
    (X.obj (op ((consFunctor n).obj (⦋1⦌, K)))) _⦋0⦌ :=
  (X.map ((consFunctor n).map (X := (⦋1⦌, K)) (Y := (⦋1⦌, zeroIndex n))
    (𝟙 _, fun _ => SimplexCategory.const _ ⦋0⦌ 0)).op).app (op ⦋0⦌) p

/-- The product of the identity of an object with a half-interval is the identity of the product of
the object, for an arrow a square with a free side. -/
theorem isTimesHalfInterval_identity {q : FramedBordism (zeroIndex n)}
    {p : ColouredBordism (arrowIndex n)} (h : IsTimesHalfInterval 0 i q p.1.1 (p.1.2 0))
    (K : Fin n → SimplexCategory) :
    IsTimesHalfInterval 0 i (identity K q) (identityArrow K p).1.1 ((identityArrow K p).1.2 0) :=
  isTimesHalfInterval_map h _ _ rfl (fun _ => rfl) (fun _ => rfl) fun _ _ _ _ => rfl

/-- The source's example as a bordism: the identity of the point has a product with a half-interval
whose vector has the number `1` in the frame.  The vectors number `0` and `2` are those of the
identity. -/
theorem exists_isTimesHalfInterval_identity_point (K : Fin 2 → SimplexCategory) :
    ∃ p : ColouredBordism ((consFunctor 2).obj (⦋1⦌, K)),
      IsTimesHalfInterval 0 1 (identity K (PBordFrGamma.point 2)) p.1.1 (p.1.2 0) ∧
        (p.1.2 0).Nonempty ∧
        ∀ z ∈ p.1.2 0, Triple.coord z = ![z.1.2.2 1, z.1.2.2 0, z.1.2.2 2] := by
  obtain ⟨N, hN⟩ := exists_isTimesHalfInterval_point 2 1
  have h := isTimesHalfInterval_identity hN K
  refine ⟨_, h, ?_, fun z hz => ?_⟩
  · obtain ⟨z, hz, -⟩ := exists_mem_freeEnd h ((mem_identity_point_iff K
      (((0, fun _ => 1 / 2, ExtSimplex.vertex 0), (0, 0)), ⟨PUnit.unit, 0⟩)).2
        ⟨rfl, fun _ => ⟨by norm_num, by norm_num⟩, rfl, rfl⟩)
    exact ⟨z, hz⟩
  · obtain ⟨-, -, -, -, c, -, -, hp⟩ := h
    obtain ⟨h1, w, hw, e, hf⟩ := frame_timesHalfInterval (hp.le hz)
    have hc := ((mem_identity_point_iff K w).1 hw).2.2.2
    rw [e] at hc
    funext l
    fin_cases l
    exacts [(hf 0).symm.trans (congrFun hc 0), h1, (hf 1).symm.trans (congrFun hc 1)]

/-- When the product in the direction `k` is a bordism with coloured boundary, the bordism has no ends
in the directions before `k`: there it lies over none of its intervals, because the free boundary of
the product may not run into them. -/
theorem lt_of_isTimesHalfInterval (h : IsTimesHalfInterval k i q p.1.1 (p.1.2 0)) {w}
    (hw : w ∈ q.1.2 0)
    {j : Fin n} (hj : j.castSucc < k) (l : Fin ((K j).len + 1))
    (ha : (q.1.1 j).a l (ExtSimplex.vertex 0) ≤ w.1.1.2.1 j) :
    (q.1.1 j).b l (ExtSimplex.vertex 0) < w.1.1.2.1 j := by
  by_contra! hb
  obtain ⟨z, hz, h0, rfl⟩ := exists_mem_freeEnd h hw
  obtain ⟨-, hl, -, hends, c, -, -, hp⟩ := h
  obtain ⟨r, hI, ht, hr⟩ := p.2
  let l' : Fin ((K' (k.succAbove j)).len + 1) := l.cast (congrArg (· + 1) (hl j).symm)
  obtain ⟨ea, eb⟩ := hends j l' l rfl
  have hs : z.1.1.2.2 = ExtSimplex.vertex 0 := Subsingleton.elim _ _
  obtain ⟨z', hz', he, hne, h1⟩ := (ht 0).2 (k.succAbove j) l' z ((hr 0).le hz).1 h0
    (by rw [hs]; exact ea.trans_le ha) (by rw [hs]; exact hb.trans_eq eb.symm)
  have hz₀ : z' ∈ p.1.2 0 := (hr 0).ge ⟨hz', ((congrArg (fun x => x.1 0) he).trans h0).ge⟩
  exact hne ((hp.le hz₀).2.2.2.1.trans
    (h1 k (by rw [Fin.succAbove_of_castSucc_lt _ _ hj]; exact hj.le)))

/-- The product of a nonempty `k`-morphism in the direction `k` is a bordism with coloured boundary
exactly when the morphism is a closed manifold: the ends of another one would first have to be bent
away from the free boundary. -/
theorem exists_colouredBordism_isTimesHalfInterval_iff (hq : (q.1.2 0).Nonempty)
    (hK : ∀ i : Fin n, (K i).len = if (i : ℕ) < k then 1 else 0)
    (hl : ∀ i, (K' (k.succAbove i)).len = (K i).len) (hk : (K' k).len = 1) (i : Fin (n + 1)) :
    (∃ p : ColouredBordism K', IsTimesHalfInterval k i q p.1.1 (p.1.2 0)) ↔ IsClosedCell k q := by
  refine ⟨fun ⟨p, h⟩ => ⟨Nat.lt_succ_iff.1 k.isLt, hK, hq, fun w hw i hi => ?_⟩, fun h =>
    let ⟨_, ⟨p, hp, _⟩, _⟩ := HalfInterval.existsUnique_isTimesHalfInterval h hl hk i
    ⟨p, hp⟩⟩
  have hb := mem_boxFamily hw i
  rw [show w.1.1.2.2 = ExtSimplex.vertex 0 from Subsingleton.elim _ _] at hb
  exact ⟨lt_of_isTimesHalfInterval h hw hi 0 hb.1.le,
    lt_of_not_ge fun ha => (lt_of_isTimesHalfInterval h hw hi (Fin.last _) ha).not_gt hb.2⟩

/-- For a closed manifold and every number of the vector of the half-interval there is a bordism with
coloured boundary that is a product, and any two with the same number are joined by a path: the
heights and the intervals in the direction of the half-interval do not matter. -/
theorem existsUnique_isTimesHalfInterval (h : IsClosedCell k q)
    (hl : ∀ i, (K' (k.succAbove i)).len = (K i).len) (hk : (K' k).len = 1) (i : Fin (n + 1)) :
    ∃! x : SSet.π₀ ((coloured (n + 1) (n + 1)).obj (op K')),
      ∃ p, IsTimesHalfInterval k i q p.1.1 (p.1.2 0) ∧ SSet.π₀.mk p = x :=
  HalfInterval.existsUnique_isTimesHalfInterval h hl hk i

/-- There is a framed point of which the standard half-interval is no product, the one with all
vectors of its frame reversed. -/
theorem exists_point_not_isTimesHalfInterval (n : ℕ) :
    ∃ q : FramedBordism (zeroIndex (n + 1)), (q.1.2 0).Nonempty ∧
      ¬ IsTimesHalfInterval 0 (Fin.last _) q (halfInterval (n + 1)).1.1.1
        ((halfInterval (n + 1)).1.1.2 0) := by
  obtain ⟨q, -, hq⟩ := exists_changed_frame (LinearEquiv.neg ℝ) (PBordFrGamma.point (n + 1))
  have hw : ∀ u : Fin (n + 1) → ℝ, ((((0, fun _ => 1 / 2, ExtSimplex.vertex 0), (0, u)),
      ⟨PUnit.unit, WithLp.toLp 2 u⟩) : Triple (n + 1)) ∈ (PBordFrGamma.point (n + 1)).1.2 0 :=
    fun u => (StrSimplex.mem_graphInf_box _ _ _ _).2 ⟨rfl, fun _ =>
      ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩, rfl, rfl⟩
  refine ⟨q, ⟨(((0, fun _ => 1 / 2, ExtSimplex.vertex 0), (0, 0)), ⟨PUnit.unit, 0⟩), (hq _).2 ?_⟩,
    fun h => ?_⟩
  · refine Set.mem_of_eq_of_mem ?_ (hw 0)
    exact Prod.ext rfl (TotalSpace.ext rfl
      (heq_of_eq (neg_zero (G := EuclideanSpace ℝ (Fin (n + 1))))))
  have h1 := eq_of_isTimesHalfInterval (isTimesHalfInterval_halfInterval (n + 1)) h ▸
    hw fun _ => 1
  obtain ⟨-, -, -, hf⟩ := (StrSimplex.mem_graphInf_box _ _ _ _).1 ((hq _).1 h1)
  have h2 := congrArg (fun e : TotalSpace (EuclideanSpace ℝ (Fin (n + 1)))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) =>
      (show EuclideanSpace ℝ (Fin (n + 1)) from e.snd) 0) hf
  simp at h2
  norm_num at h2

end Properties

/-! ### The source's example -/

/-- The source makes a product a bordism with free boundary by turning its frame: the vector of the
half-interval, number `j`, comes last after a quarter turn along the free boundary. -/
theorem isTurnedProduct_iff {K : Fin n → SimplexCategory} {K' : Fin (n + 1) → SimplexCategory}
    (j : Fin n) (k : Fin (n + 1)) (q : FramedBordism K) (p : FreeBordism K') :
    IsTurnedProduct j k q p ↔ ∃ (N : ColouredBordism K') (θ : C(Fin (n + 1) → ℝ, ℝ)),
      IsTimesHalfInterval k j.castSucc q N.1.1 (N.1.2 0) ∧
        (∀ z ∈ N.1.2 0, z.1.1.1 0 = 0 → θ z.1.1.2.1 = Real.pi / 2) ∧
          p.1.1.1 = N.1.1 ∧ p.1.1.2 0 = turnedFraming j θ (N.1.2 0) :=
  Iff.rfl

/-- The example of the source: the point gives a bordism `b` from nothing to the point in this way,
and the identity of the point gives the identity of `b`. -/
theorem exists_isTurnedProduct_identity :
    ∃ b : FreeBordism (arrowIndex 2), IsTurnedProduct 1 0 (PBordFrGamma.point 2) b ∧
      ∀ K, IsTurnedProduct 1 0 (identity K (PBordFrGamma.point 2)) (identityArrow K b) := by
  obtain ⟨N, hN⟩ := exists_isTimesHalfInterval_point 2 1
  let θ : C(Fin 3 → ℝ, ℝ) := .const _ (Real.pi / 2)
  obtain ⟨b, hI, hb⟩ := (exists_freeBordism_turned_iff (j := 1) hN θ).2 fun _ _ _ =>
    Real.sin_pi_div_two
  refine ⟨b, ⟨N, θ, hN, fun _ _ _ => rfl, hI, hb⟩, fun K =>
    ⟨identityArrow K N, θ, isTimesHalfInterval_identity hN K, fun _ _ _ => rfl, ?_, ?_⟩⟩
  · change (fun i => (b.1.1.1 i).reindex _) = _
    rw [hI]
    rfl
  · change b.1.1.2 0 ∩ {z | z.1.1.2 ∈ boxFamily fun i => (b.1.1.1 i).reindex _} = _
    rw [hb, hI]
    rfl

end

end FurtherNotions.HalfIntervalSanity
