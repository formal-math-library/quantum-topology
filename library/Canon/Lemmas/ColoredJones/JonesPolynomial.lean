import Canon.ColoredJones.KnotFunction
import Canon.LinkPoly.Jones
import Canon.Lemmas.Braid.ClosureBridge
import Canon.Lemmas.ColoredJones.Invariance
import Canon.Lemmas.ColoredJones.JonesSkein
import Canon.Lemmas.Homfly.ClosureTrace
import Canon.Lemmas.Knot.TwistKnotJones
import Canon.Lemmas.LinkPoly.JonesInvariance
import Canon.Lemmas.LinkPoly.JonesParity
import Canon.Lemmas.LinkPoly.JonesSkein

/-!
# The coloured Jones function at the colour 2 is the Jones polynomial

For the two-dimensional representation the normalised coloured Jones polynomial of braid words
satisfies the skein relation `T⁻⁴ J(x σᵢ y) - T⁴ J(x σᵢ⁻¹ y) = (T⁻² - T²) J(x y)`
(`ColoredJones.normalized_two_skein`).  It is invariant under Markov moves and `1` on the braid
with one strand; a function on braids with these three properties is determined, and the Jones
state sum of the closure diagram at `t ^ (1 / 2) = -T²` has them.  Hence the coloured Jones
polynomial for `N = 2` of a braid word is the Jones polynomial of its closure at `t = T⁴`, and the
coloured Jones function of a knot at the colour `2` is `t² + t⁻²` times the Jones polynomial of
the knot at `t⁻⁴`.

## Main results

* `ColoredJones.normalized_two_one_nil`: the polynomial of the braid on one strand for `N = 2`
  is `1`.
* `ColoredJones.normalized_two_eq_jonesAt`: the polynomial of a braid word for `N = 2` is the
  Jones state sum of the closure diagram of the word at `-T²`.
* `ColoredJones.IsJonesFunction.apply_two`: for a coloured Jones function `J` of a knot `K` and
  a diagram `P` of `K`, `J 2 = (t² + t⁻²) V(t⁻⁴)` with `V` the Jones polynomial of `P`.
-/

open scoped Manifold

open LaurentPolynomial Diagram Braid

namespace ColoredJones

/-- The normalised coloured Jones polynomial of the unknot, the closure of the braid on one
strand, is `1` for the two-dimensional representation. -/
theorem normalized_two_one_nil : normalized 2 1 [] = 1 := by
  rw [normalized_eq_brokenTrace 2 one_ne_zero, brokenTrace,
    Finset.sum_eq_single (fun _ => (0 : Fin 2))]
  · simp [wordExponent, braidMatrix, YangBaxter.wordMatrix]
  · intro a _ ha
    rw [if_neg]
    intro h
    apply ha
    funext j
    exact Fin.ext (h j (by omega))
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The Jones state sum at a unit `x` of a commutative ring, `x` standing for `t ^ (1 / 2)`,
satisfies the HOMFLY-PT relations with `a = x⁻²` and `z = x - x⁻¹`. -/
theorem isHomflyPT_jonesAt_sq {R : Type*} [CommRing R] (x : Rˣ) :
    LinkPoly.IsHomflyPT (x ^ 2)⁻¹ ((x : R) - ((x⁻¹ : Rˣ) : R))
      fun D => LinkPoly.jonesAt x D.1 D.2 := by
  rw [← inv_pow]
  exact ⟨fun _ _ _ _ h => h.elim (LinkPoly.jonesAt_eq_of_isoCarrying x) fun ⟨_, hm⟩ =>
      hm.elim (fun hm' => LinkPoly.jonesAt_eq_of_isOrientedMove x hm'.1) fun hm' =>
        (LinkPoly.jonesAt_eq_of_isOrientedMove x hm'.1).symm,
    fun D h0 h1 => by rw [LinkPoly.jonesAt_of_crossingless x D.1 D.2 h0, h1, pow_zero],
    fun _ _ _ _ h => LinkPoly.jonesAt_skein_units x h⟩

/-- **The coloured Jones polynomial of the two-dimensional representation is the Jones
polynomial.**  For a braid word `w` on `n + 1` strands, the normalised coloured Jones polynomial
of `w` for `N = 2` is the Jones state sum of the closure diagram of `w` at `t ^ (1 / 2) = -T²`,
that is at `t = T⁴`. -/
theorem normalized_two_eq_jonesAt (n : ℕ) (w : List (Fin (n + 1 - 1) × Bool)) :
    normalized 2 (n + 1) w =
      LinkPoly.jonesAt (-v) (closureDiagram w) (closureOrientation w) := by
  let K := FractionRing ℤ[T;T⁻¹]
  let φ : ℤ[T;T⁻¹] →+* K := algebraMap ℤ[T;T⁻¹] K
  have hφ : Function.Injective φ := IsFractionRing.injective ℤ[T;T⁻¹] K
  let x : Kˣ := Units.map (φ : ℤ[T;T⁻¹] →* K) (-v)
  have hx : (x : K) = φ (-T 2) := rfl
  have hxi : ((x⁻¹ : Kˣ) : K) = φ (-T (-2)) := rfl
  have hTne : ∀ a b : ℤ, a ≠ b → (T a : ℤ[T;T⁻¹]) ≠ T b := by
    intro a b hab h
    have h2 := congrArg LaurentPolynomial.degree h
    rw [degree_T, degree_T] at h2
    exact hab (WithBot.coe_injective h2)
  have hz : (x : K) - ((x⁻¹ : Kˣ) : K) ≠ 0 := by
    rw [hx, hxi, ← map_sub, Ne, map_eq_zero_iff φ hφ]
    intro h
    exact hTne (-2) 2 (by decide) (by linear_combination h)
  have hx2 : ((x ^ 2 : Kˣ) : K) = φ (T 4) := by
    rw [Units.val_pow_eq_pow_val, hx, ← map_pow]
    congr 1
    rw [neg_sq, T_pow]
    norm_num
  have hx2i : ((x ^ 2 : Kˣ) : K)⁻¹ = φ (T (-4)) := by
    rw [hx2]
    refine (eq_inv_of_mul_eq_one_left ?_).symm
    rw [← map_mul, ← T_add]
    norm_num
  have hv : ((x ^ 2 : Kˣ) : K) ^ 2 ≠ 1 := by
    rw [hx2, ← map_pow, ← map_one φ, Ne, hφ.eq_iff, T_pow]
    exact hTne _ 0 (by norm_num)
  let P : (Σ m, BraidGroup m) → K := fun y => φ (normalized 2 y.1 (exists_mk_eq y.2).choose)
  have hP : ∀ (m : ℕ) (u : List (Fin (m - 1) × Bool)),
      P ⟨m, BraidGroup.mk m (FreeGroup.mk u)⟩ = φ (normalized 2 m u) := fun m u =>
    congrArg φ (normalized_congr 2 m
      (exists_mk_eq (BraidGroup.mk m (FreeGroup.mk u))).choose_spec)
  have hM : ∀ y y' : Σ m, BraidGroup m, MarkovEquiv y y' → P y = P y' := by
    intro y y' h
    refine congrArg φ (normalized_eq_of_markovEquiv 2 _ _ ?_)
    rw [(exists_mk_eq y.2).choose_spec, (exists_mk_eq y'.2).choose_spec]
    exact h
  have hskein : ∀ m (y y' : BraidGroup m) (i : Fin (m - 1)),
      ((x ^ 2 : Kˣ) : K)⁻¹ * P ⟨m, y * BraidGroup.σ i * y'⟩ -
          ((x ^ 2 : Kˣ) : K) * P ⟨m, y * (BraidGroup.σ i)⁻¹ * y'⟩ =
        ((x : K) - ((x⁻¹ : Kˣ) : K)) * P ⟨m, y * y'⟩ := by
    intro m y y' i
    obtain ⟨wx, rfl⟩ := exists_mk_eq y
    obtain ⟨wy, rfl⟩ := exists_mk_eq y'
    have e1 : BraidGroup.mk m (FreeGroup.mk wx) * BraidGroup.σ i *
        BraidGroup.mk m (FreeGroup.mk wy) =
        BraidGroup.mk m (FreeGroup.mk (wx ++ (i, true) :: wy)) := by
      rw [← List.singleton_append, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, map_mul, map_mul,
        mul_assoc]
      rfl
    have e2 : BraidGroup.mk m (FreeGroup.mk wx) * (BraidGroup.σ i)⁻¹ *
        BraidGroup.mk m (FreeGroup.mk wy) =
        BraidGroup.mk m (FreeGroup.mk (wx ++ (i, false) :: wy)) := by
      rw [← List.singleton_append, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, map_mul, map_mul,
        mul_assoc]
      have f : FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ := rfl
      rw [f, map_inv]
      rfl
    have e3 : BraidGroup.mk m (FreeGroup.mk wx) * BraidGroup.mk m (FreeGroup.mk wy) =
        BraidGroup.mk m (FreeGroup.mk (wx ++ wy)) := by
      rw [← FreeGroup.mul_mk, map_mul]
    rw [e1, e2, e3, hP, hP, hP, hx2i, hx2, hx, hxi, ← map_mul, ← map_mul, ← map_sub, ← map_sub,
      ← map_mul]
    congr 1
    linear_combination normalized_two_skein m wx wy i
  have hone : P ⟨1, 1⟩ = 1 := by
    have h1 : (1 : BraidGroup 1) = BraidGroup.mk 1 (FreeGroup.mk []) := (map_one _).symm
    rw [h1, hP, normalized_two_one_nil, map_one]
  have hmain := (isHomflyPT_jonesAt_sq x).apply_closureDiagram_eq_of_skein_of_markovEquiv
    hz hv hM hskein hone n w
  rw [hP] at hmain
  apply hφ
  rw [← hmain, LinkPoly.map_jonesAt]

/-- **The coloured Jones function at the colour `2` is the Jones polynomial.**  Let `J` be the
coloured Jones function of a knot `K` of the 3-sphere and let `P` be any oriented diagram of
`K`.  Then `J 2 = (t² + t⁻²) V(t⁻⁴)`, where `V` is the Jones polynomial of `P`: the Jones
polynomial is a Laurent polynomial in `T = t_J ^ (1 / 2)`, and `T` is given the value `t⁻²`. -/
theorem IsJonesFunction.apply_two {R : Type*} [CommRing R]
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {J : ℤ → R[T;T⁻¹]}
    (hJ : IsJonesFunction K J) {P : PD} {o : P.Orientation} (hP : P.IsDiagramOfSphere o K) :
    J 2 = (T 2 + T (-2)) *
      eval₂ (Int.castRingHom R[T;T⁻¹]) (isUnit_T (-2)).unit (LinkPoly.jones P o) := by
  obtain ⟨K₀, m, w, hK, hw, rfl⟩ := hJ
  have hm : 1 ≤ m := by
    obtain ⟨f, -⟩ := hw
    exact (f 0).pos
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hD : (closureDiagram w).IsDiagramOfSphere (closureOrientation w) K :=
    ⟨K₀, hK, Braid.IsClosedBraid.isDiagramOf hw⟩
  have hc : (closureDiagram w).numComponentsB = 1 := hD.numComponents_eq
  have h1 : normalized 2 (n + 1) w =
      LinkPoly.jonesAt v (closureDiagram w) (closureOrientation w) := by
    rw [normalized_two_eq_jonesAt]
    have h := LinkPoly.jonesSum_neg v (isPlanar_closureDiagram w) (by omega)
      (closureOrientation w)
    rw [hc, Nat.sub_self, pow_zero, one_mul] at h
    exact h
  have h2 : LinkPoly.jonesAt v (closureDiagram w) (closureOrientation w) =
      LinkPoly.jonesAt v P o := LinkPoly.jonesAt_eq_of_isDiagramOfSphere v hD hP
  have hq : QuantumGroup.qInt v ((2 : ℕ) : ℤ) = T 2 + T (-2) := by
    have hs : Int.sign 2 = 1 := rfl
    rw [Nat.cast_ofNat]
    simp [QuantumGroup.qInt, Finset.sum_range_succ, v, hs]
  have hu : (((isUnit_T (R := R) (-1)).unit⁻¹ : R[T;T⁻¹]ˣ) : R[T;T⁻¹]) = T 1 := by
    rw [Units.inv_eq_of_mul_eq_one_right]
    rw [IsUnit.unit_spec, ← T_add]
    simp
  have hs : Int.sign 2 = 1 := rfl
  have hn : Int.natAbs 2 = 2 := rfl
  rw [wordFunction, hs, hn, one_smul, unnormalized_succ, hq, h1, h2, map_mul,
    LinkPoly.map_jonesAt,
    LinkPoly.jones, LinkPoly.map_jonesAt]
  have hT2 : eval₂ (Int.castRingHom R[T;T⁻¹]) (isUnit_T (R := R) (-1)).unit (T 2) = T (-2) := by
    have e1 : (T 2 : ℤ[T;T⁻¹]) = T ((2 : ℕ) : ℤ) := by rw [Nat.cast_ofNat]
    rw [e1, eval₂_T_n, IsUnit.unit_spec, T_pow]
    norm_num
  have hT2' : eval₂ (Int.castRingHom R[T;T⁻¹]) (isUnit_T (R := R) (-1)).unit (T (-2)) = T 2 := by
    have e2 : (T (-2) : ℤ[T;T⁻¹]) = T (-((2 : ℕ) : ℤ)) := by rw [Nat.cast_ofNat]
    rw [e2, eval₂_T_neg_n, hu, T_pow]
    norm_num
  have hT1 : eval₂ (Int.castRingHom R[T;T⁻¹]) (isUnit_T (R := R) (-2)).unit (T 1) = T (-2) := by
    have e3 : (T 1 : ℤ[T;T⁻¹]) = T ((1 : ℕ) : ℤ) := by rw [Nat.cast_one]
    rw [e3, eval₂_T_n, IsUnit.unit_spec, pow_one]
  have hunits : Units.map (eval₂ (Int.castRingHom R[T;T⁻¹]) (isUnit_T (R := R) (-1)).unit :
        ℤ[T;T⁻¹] →* R[T;T⁻¹]) v =
      Units.map (eval₂ (Int.castRingHom R[T;T⁻¹]) (isUnit_T (R := R) (-2)).unit :
        ℤ[T;T⁻¹] →* R[T;T⁻¹]) (isUnit_T (R := ℤ) 1).unit := by
    ext1
    rw [Units.coe_map, Units.coe_map]
    exact hT2.trans hT1.symm
  rw [map_add, hT2, hT2', hunits, add_comm]

end ColoredJones
