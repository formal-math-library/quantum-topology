import Canon.Braid.Homological.Cover.Sanity
import Canon.Braid.Homological.HalfTwist.Sanity
import Canon.Braid.Homological.Representation
import Canon.LawrenceKrammer.Matrix
import Canon.Lemmas.Braid.Homological.BoundaryTwist
import Canon.Lemmas.Braid.Homological.FigureEightTorus
import Canon.Lemmas.Braid.Homological.FullTwist
import Canon.Lemmas.Braid.Homological.HalfTwistClass
import Canon.Lemmas.Braid.Homological.TwistEigenclass
import Canon.Lemmas.Braid.Homological.TwoPunctures
import Canon.Lemmas.Braid.Homological.Unpunctured
import Canon.Lemmas.SingularHomology.Augmentation

/-!
# Tests for the homological Lawrence–Krammer representation

* The lift of a homeomorphism of the disc lies above its action on pairs, fixes the base point of
  the cover and commutes with the covering transformations, and it is the only continuous map
  with these properties; lifting is compatible with composition.  Without the condition at the
  base point uniqueness fails: a lift followed by a covering transformation other than the
  identity differs from the lift at every point.  The choice of the base point of the cover does
  not matter: the lift fixes every point above the base point of the configuration space.
* The group elements of the ring `Λ` act on the homology of the cover by the maps induced by the
  covering transformations.
* The representation sends the class of a homeomorphism to the map induced by its lift; it is
  linear over `Λ`, isotopic homeomorphisms act in the same way, and a product acts by its right
  factor first.
* The full twist: for every finite set of `n` marked points, the twist about the boundary of
  the disc acts on the homology of the cover, in every degree, as multiplication by
  `q ^ (2 n) t ^ 2`.  Its total winding number is `n (n - 1)`, the exponent sum of the full
  twist of the braid group on `n` strands.
* The square of a half twist: for the disc with its `n` standard punctures, the lift of the
  square of the half twist `σ_i`, the full twist about the punctures `p_i` and `p_{i+1}`, is the
  covering transformation `q ^ 2` at the points of the cover above the pairs with one point in
  the inner disc of the twist, which the twist turns once around, and the other outside the disc
  that the twist moves.  For four punctures it moves a point of the cover although it fixes the
  pair under this point.
* Two punctures: up to isotopy the twist about the boundary is the square of the half twist, so
  the square of the half twist acts as multiplication by `q ^ 4 t ^ 2`.  This is the square of
  the only entry `-t q²` of the matrix `LawrenceKrammer.genMatrix q t 2 0` of Theorem 4.1 of
  the source.
* The homology of degree `1`: for every `n` and every `i`, the half twist `σ_i` of the disc with
  its `n` standard punctures moves a class of the homology of degree `1` of the cover; the proof
  takes the class of a closed curve above the curve of configurations in which one point runs
  once counterclockwise around the puncture `p_i` and the other once clockwise around `p_{i+1}`.
  So the representation is not trivial on any of the standard generators, and this homology is
  not zero when there are at least two punctures.
* The homology of degree `2`, for the disc with its four standard punctures: this homology is
  not zero; the covering transformation `t` moves one of its classes, so `t` does not act on it
  as the identity, in contrast with the homology of degree `0`; the half twist `σ_0` moves one
  of its classes, so the representation on it is not trivial; and `σ_0` has the eigenvalue `-q`,
  that is, there is a non-zero class `w` with `σ_0 w = -q w`.  The proofs use the class of a
  torus in the cover, which lies above the torus of the pairs in which one point runs along a
  figure eight around the first two punctures, which `σ_0` exchanges, and the other along the
  mirror image of this curve around the last two.  The matrix of `σ_0` in Theorem 4.1 of the
  source for four strands has the eigenvalue `-q` as well.
* The disc without marked points: the cover is a disjoint union of contractible sheets, which
  `q` permutes and `t` preserves.  The lift of the half turn that exchanges the points `1 / 2`
  and `-1 / 2` is `t` at the centre of every sheet, and that of the full turn is `t ^ 2`.  The
  homology of the cover vanishes in positive degrees; on the homology of degree `0`, which is
  not zero, `t` acts as the identity and `q` sends the class of a sheet to that of the next one, and every braid acts as the identity.
* The homology of degree `0` when there is a marked point: the cover is path connected, this
  homology is the group of the integers, and the covering transformations and all braids act on
  it as the identity.
-/

namespace Braid.RepresentationSanity

open LKCover

variable (P : Finset (Metric.ball (0 : ℂ) 1))

/-! ### The lift -/

/-- The lift of `h` lies above the action of `h` on unordered pairs. -/
theorem proj_lift (h : discHomeoGroup P) (x : LKCover P) :
    proj P (lift P h x) = PairConfig.map P h (proj P x) :=
  (isLift_liftFun P h).2.1 x

/-- The lift fixes the base point of the cover. -/
theorem lift_base (h : discHomeoGroup P) : lift P h (base P) = base P :=
  (isLift_liftFun P h).2.2.2

/-- The lift commutes with the covering transformations. -/
theorem lift_deck_comm (h : discHomeoGroup P) (a : Multiplicative (ℤ × ℤ)) (x : LKCover P) :
    lift P h (deck P a x) = deck P a (lift P h x) :=
  lift_deck P h a x

/-- The lift of `h` is the only continuous self-map of the cover that lies above the action of
`h`, commutes with the covering transformations and fixes the base point. -/
theorem lift_unique (h : discHomeoGroup P) (F : LKCover P → LKCover P) (hF : Continuous F)
    (hproj : ∀ x, proj P (F x) = PairConfig.map P h (proj P x))
    (hdeck : ∀ a x, F (deck P a x) = deck P a (F x)) (hbase : F (base P) = base P)
    (x : LKCover P) : F x = lift P h x :=
  congrFun (IsLift.unique ⟨hF, hproj, hdeck, hbase⟩ (isLift_liftFun P h)) x

/-- The lift fixes every point of the cover above the base point of the configuration space,
not only the chosen base point. -/
theorem lift_eq_self_of_proj_eq_base (h : discHomeoGroup P) (x : LKCover P)
    (hx : proj P x = PairConfig.base P) : lift P h x = x := by
  obtain ⟨g, rfl⟩ := exists_deck_eq P (base P) x hx.symm
  rw [lift_deck, lift_base]

/-- The lift does not depend on the choice of the base point of the cover: a continuous self-map
of the cover that lies above the action of `h`, commutes with the covering transformations and
fixes any one point `x₀` above the base point of the configuration space is the lift of `h`. -/
theorem lift_unique_of_proj_eq_base (h : discHomeoGroup P) (x₀ : LKCover P)
    (hx₀ : proj P x₀ = PairConfig.base P) (F : LKCover P → LKCover P) (hF : Continuous F)
    (hproj : ∀ x, proj P (F x) = PairConfig.map P h (proj P x))
    (hdeck : ∀ a x, F (deck P a x) = deck P a (F x)) (hbase : F x₀ = x₀) (x : LKCover P) :
    F x = lift P h x := by
  obtain ⟨g, rfl⟩ := exists_deck_eq P (base P) x₀ hx₀.symm
  refine lift_unique P h F hF hproj hdeck ?_ x
  rw [hdeck] at hbase
  exact (deck P g).injective hbase

/-- The lift of the identity is the identity of the cover. -/
theorem lift_one (x : LKCover P) : lift P 1 x = x := by
  rw [map_one]
  rfl

/-- The lift of a composite is the composite of the lifts. -/
theorem lift_mul (h g : discHomeoGroup P) (x : LKCover P) :
    lift P (h * g) x = lift P h (lift P g x) := by
  rw [map_mul]
  rfl

/-- A covering transformation other than the identity moves every point of the cover. -/
theorem deck_ne_self (a : Multiplicative (ℤ × ℤ)) (ha : a ≠ 1) (x : LKCover P) :
    deck P a x ≠ x := by
  intro h
  apply ha
  have h1 : (deck P a x).1.2.1 = x.1.2.1 := congrArg (fun y : LKCover P => y.1.2.1) h
  have h2 : (deck P a x).1.2.2 = x.1.2.2 := congrArg (fun y : LKCover P => y.1.2.2) h
  rw [deck_logProd] at h1
  rw [deck_logSep] at h2
  simp only [add_eq_left, mul_eq_zero, Int.cast_eq_zero,
    OfNat.ofNat_ne_zero, Complex.ofReal_eq_zero, Real.pi_ne_zero, Complex.I_ne_zero, or_self,
    or_false] at h1 h2
  exact Prod.ext h1 h2

/-- The condition at the base point is needed for uniqueness: a lift followed by a covering
transformation other than the identity is again continuous, lies above the same action and
commutes with the covering transformations, but it differs from the lift at every point. -/
theorem deck_lift_ne_lift (h : discHomeoGroup P) (a : Multiplicative (ℤ × ℤ)) (ha : a ≠ 1)
    (x : LKCover P) : deck P a (lift P h x) ≠ lift P h x :=
  deck_ne_self P a ha _

/-! ### The homology of the cover -/

/-- The group element `g` of the ring `Λ` acts on the homology of the cover by the map induced
by the covering transformation of `g`. -/
theorem of_smul (k : ℕ) (g : Multiplicative (ℤ × ℤ)) (v : coverHomology P k) :
    MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) g • v =
      coverHomologyMap P ℤ k (deck P g : LKCover P ≃ₜ LKCover P) v := by
  show (deckRep P ℤ k).asAlgebraHom (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) g) v = _
  rw [Representation.asAlgebraHom_of]
  rfl

/-! ### The representation -/

/-- The class of a homeomorphism acts by the map that its lift induces on homology. -/
theorem coverHomologyRep_mk (k : ℕ) (h : discHomeoGroup P) (v : coverHomology P k) :
    (coverHomologyRep P k (QuotientGroup.mk h)).val v =
      coverHomologyMap P ℤ k (lift P h : LKCover P ≃ₜ LKCover P) v :=
  rfl

/-- Homeomorphisms that are isotopic through the group act in the same way. -/
theorem coverHomologyRep_eq_of_isotopicThrough (k : ℕ) {h g : discHomeoGroup P}
    (hi : Homeomorph.IsotopicThrough (discHomeoGroup P) h g) :
    coverHomologyRep P k (QuotientGroup.mk h) = coverHomologyRep P k (QuotientGroup.mk g) :=
  congrArg _ (Homeomorph.mk_eq_mk_iff_isotopicThrough.2 hi)

/-- The product of two classes acts by the composite of their actions, the right factor first,
as the composite `h ∘ g` of homeomorphisms applies `g` first. -/
theorem coverHomologyRep_mk_mul (k : ℕ) (h g : discHomeoGroup P) (v : coverHomology P k) :
    (coverHomologyRep P k (QuotientGroup.mk (h * g))).val v =
      (coverHomologyRep P k (QuotientGroup.mk h)).val
        ((coverHomologyRep P k (QuotientGroup.mk g)).val v) := by
  rw [QuotientGroup.mk_mul, map_mul]
  rfl

/-- The action of a braid commutes with the action of the ring `Λ`, in particular with the
covering transformations `q` and `t`. -/
theorem coverHomologyRep_smul (k : ℕ) (b : DiscBraidGroup P)
    (a : MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) (v : coverHomology P k) :
    (coverHomologyRep P k b).val (a • v) = a • (coverHomologyRep P k b).val v :=
  map_smul _ _ _

/-! ### The full twist -/

/-- The lift of the twist about the boundary is homotopic to the covering transformation
`(2 n, 2)`, where `n` is the number of marked points. -/
theorem lift_boundaryTwist_homotopic {r : ℝ} (hr : r < 1) (hP : ∀ p ∈ P, ‖(p : ℂ)‖ ≤ r) :
    ((lift P (boundaryTwist P hr hP) : LKCover P ≃ₜ LKCover P) :
      C(LKCover P, LKCover P)).Homotopic
      ((deck P (Multiplicative.ofAdd ((2 * P.card : ℤ), (2 : ℤ))) : LKCover P ≃ₜ LKCover P) :
        C(LKCover P, LKCover P)) :=
  homotopic_deck_of_boundaryTwist hr hP _ (proj_lift P _) (lift_deck P _) (lift_base P _)

/-- The class of the twist about the boundary, the full twist of the braid group, acts on the
homology of the cover, in every degree, as multiplication by `q ^ (2 n) t ^ 2`, where `n` is the
number of marked points. -/
theorem coverHomologyRep_boundaryTwist {r : ℝ} (hr : r < 1) (hP : ∀ p ∈ P, ‖(p : ℂ)‖ ≤ r)
    (k : ℕ) (v : coverHomology P k) :
    (coverHomologyRep P k (QuotientGroup.mk (boundaryTwist P hr hP))).val v =
      (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (1, 0)) ^ (2 * P.card) *
        MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (0, 1)) ^ 2) • v := by
  have hg : (Multiplicative.ofAdd ((1, 0) : ℤ × ℤ)) ^ (2 * P.card) *
      (Multiplicative.ofAdd ((0, 1) : ℤ × ℤ)) ^ 2 =
      Multiplicative.ofAdd ((2 * P.card : ℤ), (2 : ℤ)) := by
    rw [← ofAdd_nsmul, ← ofAdd_nsmul, ← ofAdd_add]
    congr 1
    ext <;> simp
  have hq : MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (1, 0)) ^
        (2 * P.card) *
      MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (0, 1)) ^ 2 =
      MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ))
        (Multiplicative.ofAdd ((2 * P.card : ℤ), (2 : ℤ))) := by
    rw [← hg, map_mul, map_pow, map_pow]
  rw [hq, of_smul, coverHomologyRep_mk]
  exact LinearMap.congr_fun
    (coverHomologyMap_eq_of_homotopic P ℤ k (lift_boundaryTwist_homotopic P hr hP)) v

/-- Every finite set of marked points lies in a closed disc of radius less than one, so the
twist about the boundary exists for every set of marked points. -/
theorem exists_boundaryTwist : ∃ r : ℝ, ∃ hr : r < 1, ∃ hP : ∀ p ∈ P, ‖(p : ℂ)‖ ≤ r,
    ∀ (k : ℕ) (v : coverHomology P k),
      (coverHomologyRep P k (QuotientGroup.mk (boundaryTwist P hr hP))).val v =
        (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (1, 0)) ^
            (2 * P.card) *
          MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (0, 1)) ^ 2) • v := by
  obtain ⟨r, hr, hP⟩ := exists_lt_one_forall_norm_le P
  exact ⟨r, hr, hP, coverHomologyRep_boundaryTwist P hr hP⟩

/-- The total winding number of the twist about the boundary is `n (n - 1)`, where `n` is the
number of marked points: the exponent sum of the full twist of the braid group on `n` strands,
in which every pair of strands turns once. -/
theorem discWinding_mk_boundaryTwist {r : ℝ} (hr : r < 1) (hP : ∀ p ∈ P, ‖(p : ℂ)‖ ≤ r) :
    discWinding P (QuotientGroup.mk (boundaryTwist P hr hP)) =
      Multiplicative.ofAdd ((P.card : ℤ) * (P.card - 1)) :=
  discWinding_boundaryTwist P hr hP

/-! ### The square of a half twist -/

/-- A value of the lift for marked points: the lift of the square of the half twist `σ_i`, the
full twist about the punctures `p_i` and `p_{i+1}`, is the covering transformation `q ^ 2` at
every point `ξ` of the cover such that the pair `{x, y}` under `ξ` has `x` in the closed disc of
radius `1 / (n + 1)` about the midpoint of the two punctures, which the twist turns once around,
and `y` at distance at least `2 / (n + 1)` from the midpoint, where the twist is the identity.
The exponent `2` is the number of punctures in the inner disc, around which `x` turns; `t` does
not appear, since the two points of the pair do not turn around each other. -/
theorem lift_halfTwist_sq (n : ℕ) (i : Fin (n - 1)) {x y : Metric.closedBall (0 : ℂ) 1}
    (hxP : (x : ℂ) ∉ punctures (standardPunctures n))
    (hyP : (y : ℂ) ∉ punctures (standardPunctures n)) (hxy : x ≠ y)
    (hx : ‖(x : ℂ) - (standardMid n i : ℂ)‖ ≤ 2 / ((n : ℝ) + 1) / 2)
    (hy : 2 / ((n : ℝ) + 1) ≤ ‖(y : ℂ) - (standardMid n i : ℂ)‖)
    (ξ : LKCover (standardPunctures n))
    (hξ : proj (standardPunctures n) ξ = PairConfig.mk (standardPunctures n) x y hxP hyP hxy) :
    lift (standardPunctures n) (halfTwist n i * halfTwist n i) ξ =
      deck (standardPunctures n) (Multiplicative.ofAdd (2, 0)) ξ := by
  have hρ : (0 : ℝ) < 2 / ((n : ℝ) + 1) := by positivity
  have h2 : ∀ z : Metric.closedBall (0 : ℂ) 1,
      (((halfTwist n i * halfTwist n i : discHomeoGroup (standardPunctures n)).1 z :
        Metric.closedBall (0 : ℂ) 1) : ℂ) =
      DiscTwist.rotate (standardMid n i) (2 / ((n : ℝ) + 1)) (2 * Real.pi) z := by
    intro z
    show DiscTwist.rotate (standardMid n i) (2 / ((n : ℝ) + 1)) Real.pi
      (DiscTwist.rotate (standardMid n i) (2 / ((n : ℝ) + 1)) Real.pi z) = _
    rw [DiscTwist.rotate_rotate]
    congr 1
    ring
  have h3 := eq_deck_of_rotate_two_pi hρ
    (norm_standardMid_add_le i.isLt (two_div_le_three_div n)) (halfTwist n i * halfTwist n i) h2
    (standardPunctures_sub_standardMid n i le_rfl (two_div_le_three_div n))
    (F := lift (standardPunctures n) (halfTwist n i * halfTwist n i)) (Homeomorph.continuous _)
    (proj_lift _ _) (lift_deck _ _) (lift_base _ _) hxP hyP hxy hx hy ξ hξ
  rw [card_filter_standardPunctures (by have := i.isLt; omega) le_rfl
    (two_div_le_three_div n)] at h3
  exact h3

/-- An instance for four punctures: at some point of the cover the lift of the square of the
half twist `σ_0` is the covering transformation `q ^ 2`, and so it moves this point, although the
square of `σ_0` fixes the pair under it.  The proof takes a point above the pair
`{-2/5, 2/5}`. -/
theorem exists_lift_halfTwist_sq_ne :
    ∃ ξ : LKCover (standardPunctures 4),
      lift (standardPunctures 4) (halfTwist 4 0 * halfTwist 4 0) ξ =
        deck (standardPunctures 4) (Multiplicative.ofAdd (2, 0)) ξ ∧
      lift (standardPunctures 4) (halfTwist 4 0 * halfTwist 4 0) ξ ≠ ξ := by
  have hmid : ((standardMid 4 ((0 : Fin (4 - 1)) : ℕ) : ℝ) : ℂ) = -(2 / 5) := by
    simp [standardMid]
    norm_num
  have hx1 : ‖(-(2 / 5) : ℂ)‖ ≤ 1 := by norm_num
  have hy1 : ‖(2 / 5 : ℂ)‖ ≤ 1 := by norm_num
  have hxP : (-(2 / 5) : ℂ) ∉ punctures (standardPunctures 4) := by
    rw [mem_punctures_standardPunctures_four]
    norm_num
  have hyP : (2 / 5 : ℂ) ∉ punctures (standardPunctures 4) := by
    rw [mem_punctures_standardPunctures_four]
    norm_num
  have hxy : (⟨-(2 / 5), mem_closedBall_zero_iff.2 hx1⟩ : Metric.closedBall (0 : ℂ) 1) ≠
      ⟨2 / 5, mem_closedBall_zero_iff.2 hy1⟩ := by
    intro h
    have := congrArg Subtype.val h
    norm_num at this
  obtain ⟨ξ, hξ⟩ := LKCover.proj_surjective (standardPunctures 4)
    (PairConfig.mk (standardPunctures 4) ⟨-(2 / 5), mem_closedBall_zero_iff.2 hx1⟩
      ⟨2 / 5, mem_closedBall_zero_iff.2 hy1⟩ hxP hyP hxy)
  have h := lift_halfTwist_sq 4 0 hxP hyP hxy
    (by rw [hmid]; norm_num) (by rw [hmid]; norm_num) ξ hξ
  refine ⟨ξ, h, ?_⟩
  rw [h]
  exact deck_ne_self _ _ (by decide) ξ

/-! ### Two punctures -/

/-- For the two standard punctures the twist about the boundary is, up to isotopy, the square of
the half twist: both have the total winding number `2`, which determines a braid on two
strands. -/
theorem mk_boundaryTwist_two {r : ℝ} (hr : r < 1)
    (hP : ∀ p ∈ standardPunctures 2, ‖(p : ℂ)‖ ≤ r) :
    (QuotientGroup.mk (boundaryTwist (standardPunctures 2) hr hP) :
        DiscBraidGroup (standardPunctures 2)) =
      QuotientGroup.mk (halfTwist 2 0) ^ 2 := by
  apply discWinding_injective_of_card_eq_two (HalfTwistSanity.card_standardPunctures 2)
  rw [discWinding_boundaryTwist, map_pow, HalfTwistSanity.discWinding_halfTwist,
    HalfTwistSanity.card_standardPunctures]
  rfl

/-- Two punctures: in every degree the square of the half twist acts on the homology of the
cover as multiplication by `q ^ 4 * t ^ 2`. -/
theorem coverHomologyRep_halfTwist_two_sq (k : ℕ) (v : coverHomology (standardPunctures 2) k) :
    (coverHomologyRep (standardPunctures 2) k (QuotientGroup.mk (halfTwist 2 0))).val
        ((coverHomologyRep (standardPunctures 2) k (QuotientGroup.mk (halfTwist 2 0))).val v) =
      (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (1, 0)) ^ 4 *
        MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (0, 1)) ^ 2) • v := by
  obtain ⟨r, hr, hP⟩ := exists_lt_one_forall_norm_le (standardPunctures 2)
  have h1 := coverHomologyRep_boundaryTwist (standardPunctures 2) hr hP k v
  rw [mk_boundaryTwist_two hr hP, HalfTwistSanity.card_standardPunctures, pow_two, map_mul] at h1
  exact h1

/-- Two punctures, the comparison with Theorem 4.1 of the source: in every degree the square of
the half twist acts on the homology of the cover as multiplication by the square of the only
entry `-t q²` of the matrix `LawrenceKrammer.genMatrix q t 2 0`. -/
theorem coverHomologyRep_halfTwist_two_sq_eq_genMatrix_sq (k : ℕ)
    (v : coverHomology (standardPunctures 2) k) :
    (coverHomologyRep (standardPunctures 2) k (QuotientGroup.mk (halfTwist 2 0))).val
        ((coverHomologyRep (standardPunctures 2) k (QuotientGroup.mk (halfTwist 2 0))).val v) =
      (LawrenceKrammer.genMatrix
          (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (1, 0)))
          (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (0, 1))) 2 0
          ⟨(0, 1), by decide⟩ ⟨(0, 1), by decide⟩ ^ 2) • v := by
  rw [coverHomologyRep_halfTwist_two_sq]
  congr 1
  generalize MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (1, 0)) = q
  generalize MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (0, 1)) = t
  simp only [LawrenceKrammer.genMatrix, LawrenceKrammer.coeff, Matrix.of_apply]
  norm_num
  ring

/-! ### The half twists on the homology of degree one -/

/-- The half twist `σ_i` of the disc with its `n` standard punctures does not act as the identity
on the homology of degree `1` of the cover: it moves a class.  The proof takes the class of a
closed curve of the cover above the curve of configurations in which one point runs once
counterclockwise around the puncture `p_i` and the other once clockwise around `p_{i+1}`. -/
theorem exists_coverHomologyRep_halfTwist_ne (n : ℕ) (i : Fin (n - 1)) :
    ∃ v : coverHomology (standardPunctures n) 1,
      (coverHomologyRep (standardPunctures n) 1 (QuotientGroup.mk (halfTwist n i))).val v ≠ v :=
  exists_homologyOne_map_ne_of_halfTwist n i _ (proj_lift _ _)

/-- The representation on the homology of degree `1` of the cover is not trivial on any of the
half twists. -/
theorem coverHomologyRep_halfTwist_ne_one (n : ℕ) (i : Fin (n - 1)) :
    coverHomologyRep (standardPunctures n) 1 (QuotientGroup.mk (halfTwist n i)) ≠ 1 := by
  obtain ⟨v, hv⟩ := exists_coverHomologyRep_halfTwist_ne n i
  intro h
  exact hv (by rw [h]; rfl)

/-- With at least two standard punctures the homology of degree `1` of the cover is not zero. -/
theorem nontrivial_coverHomology_one {n : ℕ} (hn : 2 ≤ n) :
    Nontrivial (coverHomology (standardPunctures n) 1) := by
  obtain ⟨v, hv⟩ := exists_coverHomologyRep_halfTwist_ne n ⟨0, by omega⟩
  exact ⟨⟨_, v, hv⟩⟩

/-! ### The homology of degree two -/

/-- The torus `FigureEight.torus` in the cover of the disc with its four standard punctures
lies above the torus of the pairs `{x, y}` in which `x` runs along the figure eight
`FigureEight.curve` around the punctures `-3/5` and `-1/5`, and `y` along the mirror image of
this curve around the punctures `1/5` and `3/5`. -/
theorem proj_figureEight_torus (s t : Circle) :
    proj (standardPunctures 4) (FigureEight.torus (s, t)) =
      PairConfig.mk (standardPunctures 4)
        ⟨FigureEight.curve s, mem_closedBall_zero_iff.2 (FigureEight.norm_curve_le s)⟩
        ⟨-FigureEight.curve t,
          mem_closedBall_zero_iff.2 (by rw [norm_neg]; exact FigureEight.norm_curve_le t)⟩
        (FigureEight.curve_not_mem s) (FigureEight.neg_curve_not_mem t)
        (fun h => FigureEight.curve_ne_neg_curve s t (congrArg Subtype.val h)) :=
  FigureEight.proj_torus (s, t)

/-- With four standard punctures the homology of degree `2` of the cover is not zero.  The
proof detects the class of the torus above. -/
theorem nontrivial_coverHomology_two : Nontrivial (coverHomology (standardPunctures 4) 2) :=
  nontrivial_homologyTwo_standardPunctures_four

/-- With four standard punctures the covering transformation `t` moves a class of the homology
of degree `2` of the cover: the variable `t` of the ring `Λ` does not act on this module as the
identity, in contrast with the homology of degree `0`.  The proof takes the class of the torus
above: `t` exchanges the two points of the ordered pair under a point of the cover. -/
theorem exists_t_smul_two_ne : ∃ v : coverHomology (standardPunctures 4) 2,
    MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (0, 1)) • v ≠ v := by
  obtain ⟨v, hv⟩ := exists_homologyTwo_map_deck_t_ne_four
  exact ⟨v, fun h => hv ((of_smul _ 2 _ _).symm.trans h)⟩

/-- The half twist `σ_0` of the disc with its four standard punctures does not act as the
identity on the homology of degree `2` of the cover: it moves a class.  The proof takes the
class of the torus above, in which one point runs around the two punctures that `σ_0`
exchanges. -/
theorem exists_coverHomologyRep_halfTwist_two_ne :
    ∃ v : coverHomology (standardPunctures 4) 2,
      (coverHomologyRep (standardPunctures 4) 2 (QuotientGroup.mk (halfTwist 4 0))).val v ≠ v :=
  exists_homologyTwo_map_ne_of_halfTwist_four _ (proj_lift _ _)

/-- The representation on the homology of degree `2` of the cover of the disc with its four
standard punctures is not trivial on the half twist `σ_0`. -/
theorem coverHomologyRep_halfTwist_two_ne_one :
    coverHomologyRep (standardPunctures 4) 2 (QuotientGroup.mk (halfTwist 4 0)) ≠ 1 := by
  obtain ⟨v, hv⟩ := exists_coverHomologyRep_halfTwist_two_ne
  intro h
  exact hv (by rw [h]; rfl)

/-- Four punctures, the half twist `σ_0` on the homology of degree `2` of the cover: there is a
non-zero class `w` with `σ_0 w = -q w`, so `-q` is an eigenvalue of `σ_0` in degree `2`, with no
choice of a basis or of a sign.  In the proof `w` is the class `σ_0 v - q v`, where `v` is the
class of the torus above: the square of `σ_0` is a full twist about the punctures `p_0` and
`p_1`, whose lift is the covering transformation `q²` at the points of this torus, so
`σ_0² v = q² v`. -/
theorem exists_coverHomologyRep_halfTwist_two_eq_neg_q :
    ∃ w : coverHomology (standardPunctures 4) 2, w ≠ 0 ∧
      (coverHomologyRep (standardPunctures 4) 2 (QuotientGroup.mk (halfTwist 4 0))).val w =
        -(MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (1, 0)) • w) := by
  have h₁ : 2 / (((4 : ℕ) : ℝ) + 1) ≤ 1 / 2 := by norm_num
  have h₂ : (1 / 2 : ℝ) ≤ 3 / (((4 : ℕ) : ℝ) + 1) := by norm_num
  let g : discHomeoGroup (standardPunctures 4) :=
    ⟨DiscTwist.homeo (standardMid 4 0) (1 / 2) (by norm_num)
        (norm_standardMid_add_le (n := 4) (i := 0) (by norm_num) h₂) Real.pi,
      twist_mem_discHomeoGroup 4 0 (by norm_num) h₁ h₂ Complex.exp_pi_mul_I⟩
  have hg : (QuotientGroup.mk g : DiscBraidGroup (standardPunctures 4)) =
      QuotientGroup.mk (halfTwist 4 0) :=
    HalfTwistSanity.mk_eq_mk_halfTwist 4 0 h₁ h₂ g fun z => by
      show DiscTwist.rotate (standardMid 4 0) (1 / 2) Real.pi z = _
      simp [standardMid]
  obtain ⟨w, hw0, hw⟩ : ∃ w : coverHomology (standardPunctures 4) 2, w ≠ 0 ∧
      coverHomologyMap (standardPunctures 4) ℤ 2 (lift (standardPunctures 4) g :
        LKCover (standardPunctures 4) ≃ₜ LKCover (standardPunctures 4)) w =
      -coverHomologyMap (standardPunctures 4) ℤ 2 (deck (standardPunctures 4)
        (Multiplicative.ofAdd (1, 0)) :
          LKCover (standardPunctures 4) ≃ₜ LKCover (standardPunctures 4)) w :=
    exists_homologyTwo_map_eq_neg_deck_four g (fun z => rfl) _ (proj_lift _ g) (lift_deck _ g)
      (lift_base _ g)
  exact ⟨w, hw0, by rw [← hg, coverHomologyRep_mk, of_smul]; exact hw⟩

/-- The comparison with Theorem 4.1 of the source for four punctures: `-q` is an eigenvalue of
the matrix `LawrenceKrammer.genMatrix q t 4 0` of `σ_0` over `Λ` as well.  The proof takes the
vector `(1 - t q) (v_{0,2} - v_{1,2}) + (q - 1) v_{0,1}`. -/
theorem exists_genMatrix_four_mulVec_eq_neg_q :
    ∃ u : {p : Fin 4 × Fin 4 // p.1 < p.2} → MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)), u ≠ 0 ∧
      Matrix.mulVec (LawrenceKrammer.genMatrix
          (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (1, 0)))
          (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (0, 1))) 4 0) u =
        -(MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (1, 0)) • u) := by
  have hq : MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (1, 0)) ≠ 1 := by
    rw [← (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ))).map_one]
    exact fun h => by simpa using MonoidAlgebra.of_injective h
  generalize MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (1, 0)) = q at hq ⊢
  generalize MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (0, 1)) = t
  refine ⟨(1 - t * q) • (Pi.single ⟨(0, 2), by decide⟩ 1 - Pi.single ⟨(1, 2), by decide⟩ 1) +
    (q - 1) • Pi.single ⟨(0, 1), by decide⟩ 1, fun h => hq ?_, ?_⟩
  · simpa [sub_eq_zero] using congrFun h ⟨(0, 1), by decide⟩
  · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_sub,
      Matrix.mulVec_single_one, Matrix.mulVec_single_one, Matrix.mulVec_single_one]
    funext β
    obtain ⟨⟨a, b⟩, h⟩ := β
    fin_cases a <;> fin_cases b <;>
      first
      | exact absurd h (by decide)
      | (simp [LawrenceKrammer.genMatrix, LawrenceKrammer.coeff]; try ring)

/-- Four punctures: the half twist `σ_0` on the homology of degree `2` of the cover and the
matrix `LawrenceKrammer.genMatrix q t 4 0` of `σ_0` in Theorem 4.1 of the source have the
eigenvalue `-q` in common. -/
theorem exists_eigenvector_neg_q_coverHomologyRep_and_genMatrix :
    (∃ w : coverHomology (standardPunctures 4) 2, w ≠ 0 ∧
      (coverHomologyRep (standardPunctures 4) 2 (QuotientGroup.mk (halfTwist 4 0))).val w =
        -(MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (1, 0)) • w)) ∧
    ∃ u : {p : Fin 4 × Fin 4 // p.1 < p.2} → MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)), u ≠ 0 ∧
      Matrix.mulVec (LawrenceKrammer.genMatrix
          (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (1, 0)))
          (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (0, 1))) 4 0) u =
        -(MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (1, 0)) • u) :=
  ⟨exists_coverHomologyRep_halfTwist_two_eq_neg_q, exists_genMatrix_four_mulVec_eq_neg_q⟩

/-! ### The disc without marked points -/

/-- Without marked points the lift of a homeomorphism preserves the sheets of the cover. -/
theorem sheet_lift (h : discHomeoGroup ∅) (x : LKCover ∅) : sheet (lift ∅ h x) = sheet x := by
  have hc : Continuous fun y : LKCover ∅ => (lift ∅ h y).1.2.1 - y.1.2.1 :=
    ((continuous_logProd ∅).comp (lift ∅ h).continuous).sub (continuous_logProd ∅)
  have hint : ∀ y : LKCover ∅, ∃ n : ℤ,
      (lift ∅ h y).1.2.1 - y.1.2.1 = n * (2 * Real.pi * Complex.I) := fun y =>
    ⟨sheet (lift ∅ h y) - sheet y, by
      rw [logProd_eq_sheet (lift ∅ h y), logProd_eq_sheet y]
      push_cast
      ring⟩
  have hdeck : ∀ (a : Multiplicative (ℤ × ℤ)) (y : LKCover ∅),
      (lift ∅ h (deck ∅ a y)).1.2.1 - (deck ∅ a y).1.2.1 = (lift ∅ h y).1.2.1 - y.1.2.1 :=
    fun a y => by
      rw [lift_deck, deck_logProd, deck_logProd]
      ring
  have h1 := eq_of_deck_invariant ∅ hc hint hdeck x
  rw [lift_base, sub_self, sub_eq_zero] at h1
  exact sheet_eq_of_logProd (h1.trans (logProd_eq_sheet x))

/-- The half turn of the disc of radius `1 / 2`, which exchanges the points `1 / 2` and `-1 / 2`,
lifts at the centre `({1 / 2, -1 / 2}, 2 π i n, 0)` of every sheet to the covering
transformation `t`: the two points wind half a turn around each other. -/
theorem lift_discTwist_pi_centre (n : ℤ) :
    lift ∅ (discTwist Real.pi) (centre n) = deck ∅ (Multiplicative.ofAdd (0, 1)) (centre n) :=
  eq_deck_centre_of_twist_pi (F := lift ∅ (discTwist Real.pi)) (lift ∅ _).continuous
    (proj_lift ∅ _) (lift_deck ∅ _) (lift_base ∅ _) n

/-- The full turn of the disc of radius `1 / 2`, a twist about the boundary, lifts at the centre
of every sheet to the covering transformation `t ^ 2`. -/
theorem lift_discTwist_two_pi_centre (n : ℤ) :
    lift ∅ (discTwist (2 * Real.pi)) (centre n) =
      deck ∅ (Multiplicative.ofAdd (0, 2)) (centre n) :=
  eq_deck_centre_of_twist_two_pi (F := lift ∅ (discTwist (2 * Real.pi))) (lift ∅ _).continuous
    (proj_lift ∅ _) (lift_deck ∅ _) (lift_base ∅ _) n

/-- The half turn maps the configuration `{1 / 2, -1 / 2}` to itself, but its lift moves the
centres of the sheets. -/
theorem lift_discTwist_pi_centre_ne (n : ℤ) :
    lift ∅ (discTwist Real.pi) (centre n) ≠ centre n := by
  rw [lift_discTwist_pi_centre]
  refine deck_ne_self ∅ _ (fun h => ?_) _
  have h1 := congrArg (fun g : Multiplicative (ℤ × ℤ) => (Multiplicative.toAdd g).2) h
  simp at h1

/-- Without marked points the homology of the cover vanishes in positive degrees. -/
theorem subsingleton_coverHomology_empty {k : ℕ} (hk : k ≠ 0) :
    Subsingleton (coverHomology ∅ k) :=
  subsingleton_singularHomology_empty hk

/-- Without marked points the homology of degree `0` of the cover is not zero. -/
theorem nontrivial_coverHomology_empty_zero : Nontrivial (coverHomology ∅ 0) :=
  singularHomologyZeroEquivEmpty.toEquiv.nontrivial

/-- Without marked points the covering transformation `t` acts as the identity on the homology
of the cover: it preserves the sheets, which are contractible. -/
theorem t_smul_empty (k : ℕ) (v : coverHomology ∅ k) :
    MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (0, 1)) • v = v := by
  rw [of_smul]
  have h := homotopic_id_of_sheet
    ((deck ∅ (Multiplicative.ofAdd (0, 1)) : LKCover ∅ ≃ₜ LKCover ∅) : C(LKCover ∅, LKCover ∅))
    (fun x => (sheet_deck _ x).trans (add_zero _))
  rw [coverHomologyMap_eq_of_homotopic ∅ ℤ k h, coverHomologyMap_id]
  rfl

/-- Without marked points the covering transformation `q` does not act as the identity on the
homology of degree `0` of the cover: it permutes the sheets. -/
theorem exists_q_smul_ne_empty : ∃ v : coverHomology ∅ 0,
    MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (1, 0)) • v ≠ v := by
  by_contra hcon
  refine singularHomology_zero_map_deck_ne (g := Multiplicative.ofAdd (1, 0)) one_ne_zero
    (LinearMap.ext fun v => ?_)
  by_contra hv
  exact hcon ⟨(v : coverHomology ∅ 0), fun h => hv ((of_smul ∅ 0 _ _).symm.trans h)⟩

/-- Without marked points `q` sends the class of a point of the sheet `n` to the class of a
point of the sheet `n + 1`: it moves the sheets upwards, in the direction in which the winding
number about the punctures grows.  The class of a point is the image of a class of the one-point
space. -/
theorem q_smul_centre (n : ℤ) (g : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 0).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of PUnit)) :
    MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (1, 0)) •
        (show coverHomology ∅ 0 from
          ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 0).obj
            (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom (ContinuousMap.const PUnit (centre n)))).hom g)) =
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 0).obj
        (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom (ContinuousMap.const PUnit (centre (n + 1))))).hom g := by
  have hd : deck ∅ (Multiplicative.ofAdd (1, 0)) (centre n) = centre (n + 1) := by
    refine Subtype.ext (Prod.ext rfl (Prod.ext ?_ ?_))
    · rw [deck_logProd]
      show (n : ℂ) * _ + ((1 : ℤ) : ℂ) * _ = ((n + 1 : ℤ) : ℂ) * _
      push_cast
      ring
    · rw [deck_logSep]
      show (0 : ℂ) + ((0 : ℤ) : ℂ) * _ = 0
      push_cast
      ring
  rw [of_smul, ← hd]
  show (CategoryTheory.CategoryStruct.comp
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 0).obj (ModuleCat.of ℤ ℤ)).map _)
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 0).obj
      (ModuleCat.of ℤ ℤ)).map _)).hom g = _
  rw [← CategoryTheory.Functor.map_comp]
  rfl

/-- Without marked points every braid acts as the identity on the homology of the cover. -/
theorem coverHomologyRep_empty (k : ℕ) (b : DiscBraidGroup ∅) : coverHomologyRep ∅ k b = 1 := by
  induction b using QuotientGroup.induction_on with
  | H h =>
    refine Units.ext (LinearMap.ext fun v => ?_)
    rw [coverHomologyRep_mk]
    have hh := homotopic_id_of_sheet
      ((lift ∅ h : LKCover ∅ ≃ₜ LKCover ∅) : C(LKCover ∅, LKCover ∅)) (sheet_lift h)
    rw [coverHomologyMap_eq_of_homotopic ∅ ℤ k hh, coverHomologyMap_id]
    rfl

/-! ### The homology of degree zero -/

/-- With a marked point the cover is path connected, so every continuous self-map of the cover
induces the identity on its homology of degree `0`. -/
theorem coverHomologyMap_zero (hP : P.Nonempty) (f : C(LKCover P, LKCover P)) :
    coverHomologyMap P ℤ 0 f = LinearMap.id := by
  have hpc : PathConnectedSpace (LKCover P) := LKCoverSanity.pathConnectedSpace_of_nonempty hP
  have hpc2 : PathConnectedSpace (TopCat.of (LKCover P)) := hpc
  have h := AlgebraicTopology.singularHomologyFunctor_map_singularHomology₀ε (TopCat.ofHom f)
    (ModuleCat.of ℤ ℤ)
  have h2 : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 0).obj
      (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom f) = CategoryTheory.CategoryStruct.id _ := by
    rw [← CategoryTheory.cancel_mono
      ((TopCat.of (LKCover P)).singularHomology₀ε (ModuleCat.of ℤ ℤ)), h,
      CategoryTheory.Category.id_comp]
  unfold coverHomologyMap
  rw [h2]
  rfl

/-- With a marked point the homology of degree `0` of the cover is the group of the integers. -/
theorem nonempty_coverHomology_zero_addEquiv (hP : P.Nonempty) :
    Nonempty (coverHomology P 0 ≃+ ℤ) := by
  have hpc : PathConnectedSpace (LKCover P) := LKCoverSanity.pathConnectedSpace_of_nonempty hP
  exact ⟨(AlgebraicTopology.singularHomologyZeroLinearEquivOfPathConnected (ModuleCat.of ℤ ℤ)
    (LKCover P)).toAddEquiv⟩

/-- With a marked point the covering transformations act as the identity on the homology of
degree `0` of the cover: as a module over `Λ` it is the group of the integers on which `q` and
`t` act trivially. -/
theorem of_smul_zero (hP : P.Nonempty) (g : Multiplicative (ℤ × ℤ)) (v : coverHomology P 0) :
    MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) g • v = v := by
  rw [of_smul, coverHomologyMap_zero P hP]
  rfl

/-- With a marked point every braid acts as the identity on the homology of degree `0` of the
cover. -/
theorem coverHomologyRep_zero (hP : P.Nonempty) (b : DiscBraidGroup P) :
    coverHomologyRep P 0 b = 1 := by
  induction b using QuotientGroup.induction_on with
  | H h =>
    refine Units.ext (LinearMap.ext fun v => ?_)
    rw [coverHomologyRep_mk, coverHomologyMap_zero P hP]
    rfl

end Braid.RepresentationSanity
