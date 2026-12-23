/-
The relations of the planar algebra BMW alone, among tangles with at least one string.
-/
import Canon.Lemmas.BMWPlanar.ClosedString
import Canon.Lemmas.BMWPlanar.ClosedForm
import Canon.Lemmas.BMWPlanar.Main

/-!
# The relations of BMW alone, among tangles with a string

The relations (i) to (v) of BMW give a closed string beside a string the value
`(a + a⁻¹) / x - 1` (`PlanarAlgebraB.BMW.ofWord_cap_cup`).  In a tangle with at least one string
every closed string can be brought beside a string: it has a string on its right, or at least
two strings on its left (`PlanarAlgebraB.BMW.ofWord_cap_cup_two`), or the slice above it is the
cup that ends the last two strings, and the closed string may be moved above that cup
(`PlanarAlgebraB.BMW.ofWord_loop`).  So among tangles with at least one string the value of a
closed string adds nothing to the consequences of (i) to (v)
(`PlanarAlgebraB.BMW.relationSpan_relationsWithLoop`), and the relations alone present the
Birman–Murakami–Wenzl algebras on `n ≥ 1` strands
(`PlanarAlgebraB.BMW.exists_algEquiv_presented_of_pos`), with the dimension count
`1 · 3 · 5 ⋯ (2 n - 1)` (`PlanarAlgebraB.BMW.finrank_presented_of_pos`).
-/

namespace PlanarAlgebraB

namespace Presented

universe u w

variable {L : ℕ → Type u} {K : Type w} [CommRing K]

/-- Two sets of relations with the same consequences among `k`-tangles present the same
`k`-th algebra: the identity of tangles gives an isomorphism of the quotients. -/
theorem exists_algEquiv_of_relationSpan_eq
    {R R' : Set (Σ j : ℕ, MonoidAlgebra K (TangleB L false j j))} {k : ℕ}
    (h : relationSpan K R k = relationSpan K R' k) :
    ∃ e : Presented K R k ≃ₐ[K] Presented K R' k, ∀ y, e (mk K R k y) = mk K R' k y := by
  have key : ∀ {R₁ R₂ : Set (Σ j : ℕ, MonoidAlgebra K (TangleB L false j j))},
      relationSpan K R₁ k = relationSpan K R₂ k →
      (relationIdeal K R₁ k).ringCon ≤ RingCon.ker (mk K R₂ k).toRingHom := by
    intro R₁ R₂ h12 y z hyz
    have hm : y - z ∈ relationSpan K R₁ k :=
      (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).1 ((TwoSidedIdeal.rel_iff _ y z).1 hyz)
    rw [h12] at hm
    have h0 := (mk_eq_zero_iff K R₂ k _).2 hm
    rw [map_sub, sub_eq_zero] at h0
    exact h0
  let f : Presented K R k →ₐ[K] Presented K R' k := RingCon.liftₐ _ (mk K R' k) (key h)
  let g : Presented K R' k →ₐ[K] Presented K R k := RingCon.liftₐ _ (mk K R k) (key h.symm)
  have hf : ∀ y, f (mk K R k y) = mk K R' k y := fun y => rfl
  have hg : ∀ y, g (mk K R' k y) = mk K R k y := fun y => rfl
  refine ⟨AlgEquiv.ofAlgHom f g ?_ ?_, hf⟩
  · refine AlgHom.ext fun z => ?_
    obtain ⟨y, rfl⟩ := mk_surjective K R' k z
    rw [AlgHom.comp_apply, hg, hf, AlgHom.id_apply]
  · refine AlgHom.ext fun z => ?_
    obtain ⟨y, rfl⟩ := mk_surjective K R k z
    rw [AlgHom.comp_apply, hf, hg, AlgHom.id_apply]

end Presented

namespace BMW

variable {K : Type*} [CommRing K] {a x : Kˣ}
  {S : Set (Σ j : ℕ, MonoidAlgebra K (TangleB Label false j j))}

/-- A closed string on the right of two strings is `(a + a⁻¹) / x - 1` times the two
strings. -/
theorem ofWord_cap_cup_two (hS : relations a x ⊆ S) :
    Presented.ofWord K S 2 [Slice.cap 2, Slice.cup 2] =
      (((a : K) + ((a⁻¹ : Kˣ) : K)) * ((x⁻¹ : Kˣ) : K) - 1) • 1 := by
  obtain ⟨F, hF⟩ := Presented.exists_context_shift (K := K) (R := S) (i := 2) (j := 1) (k := 2)
    (c := 4) (U := [Slice.cap 2]) (V := [Slice.cup 1]) (by decide) (by decide) (by decide)
    (by decide)
  have h := congrArg F (ofWord_cap_cup (S := S) hS)
  rw [map_smul, ← Presented.ofWord_nil, hF _ (by decide), hF _ (by decide)] at h
  have h1 : Presented.ofWord K S 2 ([Slice.cap 2] ++
      List.map (Slice.shift 2) [Slice.cap 0, Slice.cup 0] ++ [Slice.cup 1]) =
      Presented.ofWord K S 2 [Slice.cap 2, Slice.cup 2] :=
    Presented.ofWord_eq_of_runMoves [Move.up 0, Move.up 1, Move.del 2] (by decide) (by decide)
  have h2 : Presented.ofWord K S 2 ([Slice.cap 2] ++ List.map (Slice.shift 2) [] ++
      [Slice.cup 1]) = Presented.ofWord K S 2 [] :=
    Presented.ofWord_eq_of_runMoves [Move.del 0] (by decide) (by decide)
  rw [h1, h2, Presented.ofWord_nil] at h
  exact h

/-- A closed string with a string on its right, anywhere in a tangle, may be removed for the
factor `(a + a⁻¹) / x - 1`. -/
theorem ofWord_loop_of_lt (hS : relations a x ⊆ S) {k c p : ℕ} {u v : List (Slice Label)}
    (hu : Valid false k u c) (hp : p + 1 ≤ c) (hs : shade false p = false)
    (hv : Valid false c v k) :
    Presented.ofWord K S k (u ++ [Slice.cap p, Slice.cup p] ++ v) =
      (((a : K) + ((a⁻¹ : Kˣ) : K)) * ((x⁻¹ : Kˣ) : K) - 1) •
        Presented.ofWord K S k (u ++ v) := by
  obtain ⟨F, hF⟩ := Presented.exists_context_shift (K := K) (R := S) hu hp hs hv
  have h := congrArg F (ofWord_cap_cup (S := S) hS)
  rw [map_smul, ← Presented.ofWord_nil, hF _ (by decide), hF _ (by decide), List.map_nil,
    List.append_nil] at h
  exact h

/-- A closed string on the right of all strings of a tangle, at a height with at least two
strings, may be removed for the factor `(a + a⁻¹) / x - 1`. -/
theorem ofWord_loop_of_two_le (hS : relations a x ⊆ S) {k i : ℕ} {u v : List (Slice Label)}
    (hu : Valid false k u (i + 2)) (hs : shade false i = false) (hv : Valid false (i + 2) v k) :
    Presented.ofWord K S k (u ++ [Slice.cap (i + 2), Slice.cup (i + 2)] ++ v) =
      (((a : K) + ((a⁻¹ : Kˣ) : K)) * ((x⁻¹ : Kˣ) : K) - 1) •
        Presented.ofWord K S k (u ++ v) := by
  obtain ⟨F, hF⟩ := Presented.exists_context_shift (K := K) (R := S) hu le_rfl hs hv
  have h := congrArg F (ofWord_cap_cup_two (S := S) hS)
  rw [map_smul, ← Presented.ofWord_nil, hF _ (by decide), hF _ (by decide), List.map_nil,
    List.append_nil] at h
  exact h

/-- A list of slices that leads from at least one string to no string ends with the cup on
the last two strings. -/
theorem exists_eq_append_cup_of_valid_zero {k : ℕ} (hk : 1 ≤ k) {u : List (Slice Label)}
    (hu : Valid false k u 0) : ∃ u', u = u' ++ [Slice.cup 0] ∧ Valid false k u' 2 := by
  rcases u.eq_nil_or_concat' with rfl | ⟨u', g, rfl⟩
  · have e : k = 0 := hu
    omega
  · obtain ⟨c, hu', hg, hc⟩ := hu.of_append
    have hc : c - g.top + g.bot = 0 := hc
    rcases g with ⟨i, (_ | _) | ⟨m, l⟩⟩
    · have hg : i + 2 ≤ c := hg
      have hc : c - 2 + 0 = 0 := hc
      obtain rfl : c = 2 := by omega
      obtain rfl : i = 0 := by omega
      exact ⟨u', rfl, hu'⟩
    · have hc : c - 0 + 2 = 0 := hc
      omega
    · cases l <;>
      · have hg : i + 2 ≤ c := hg.1
        have hc : c - 2 + 2 = 0 := hc
        omega

/-- In every planar algebra whose relations contain the relations (i) to (v) of BMW, a closed
string in an unshaded region of a tangle with at least one string may be removed for the factor
`(a + a⁻¹) / x - 1`. -/
theorem ofWord_loop (hS : relations a x ⊆ S) {k c p : ℕ} (hk : 1 ≤ k)
    {u v : List (Slice Label)} (hu : Valid false k u c) (hp : p ≤ c)
    (hs : shade false p = false) (hv : Valid false c v k) :
    Presented.ofWord K S k (u ++ [Slice.cap p, Slice.cup p] ++ v) =
      (((a : K) + ((a⁻¹ : Kˣ) : K)) * ((x⁻¹ : Kˣ) : K) - 1) •
        Presented.ofWord K S k (u ++ v) := by
  rcases Nat.lt_or_ge p c with h | h
  · exact ofWord_loop_of_lt hS hu h hs hv
  obtain rfl : p = c := le_antisymm hp h
  rcases p with _ | _ | i
  · obtain ⟨u', rfl, hu'⟩ := exists_eq_append_cup_of_valid_zero hk hu
    have hw : Valid false k (u' ++ (Slice.cup 0 :: [Slice.cap 0, Slice.cup 0].map
        (Slice.shift ((Slice.cup 0 : Slice Label).pos + (Slice.cup 0 : Slice Label).bot + 0)))
          ++ v) k :=
      (hu'.append (by decide : Valid false 2 [(Slice.cup 0 : Slice Label), Slice.cap 0,
        Slice.cup 0] 0)).append hv
    have hiso := IsotopicB.block_down [Slice.cap 0, Slice.cup 0] (Slice.cup 0) 0 u' v hw
    have e1 : u' ++ [Slice.cup 0] ++ [Slice.cap 0, Slice.cup 0] ++ v =
        u' ++ (Slice.cup 0 :: [Slice.cap 0, Slice.cup 0].map
          (Slice.shift ((Slice.cup 0 : Slice Label).pos + (Slice.cup 0 : Slice Label).bot + 0)))
            ++ v :=
      congrArg (· ++ v) (List.append_assoc u' [Slice.cup 0] [Slice.cap 0, Slice.cup 0])
    have e2 : u' ++ ([(Slice.cap 0 : Slice Label), Slice.cup 0].map
        (Slice.shift ((Slice.cup 0 : Slice Label).pos + (Slice.cup 0 : Slice Label).top + 0)) ++
          [Slice.cup 0]) ++ v = u' ++ [Slice.cap (0 + 2), Slice.cup (0 + 2)] ++
            (Slice.cup 0 :: v) := by
      simp only [List.append_assoc]
      rfl
    have hv' : Valid false (0 + 2) (Slice.cup 0 :: v) k := ⟨by decide, hv⟩
    rw [e1, Presented.ofWord_eq_of_isotopic hiso, e2,
      ofWord_loop_of_two_le hS hu' rfl hv', List.append_assoc, List.singleton_append]
  · cases hs
  · exact ofWord_loop_of_two_le hS hu ((shade_add_two false i).symm.trans hs) hv

/-- In every planar algebra whose relations contain the relations (i) to (v) of BMW, a closed
string put into the hole of an annular tangle with at least one string on its outer edges is
`(a + a⁻¹) / x - 1` times the annular tangle with nothing in its hole. -/
theorem mk_act_closeRight_one (hS : relations a x ⊆ S) {k : ℕ} (hk : 1 ≤ k)
    (A : AnnularTangle Label 0 k) :
    Presented.mk K S k (MonoidAlgebra.of K _
        (A.act (TangleB.closeRight (1 : TangleB Label false 1 1)))) =
      (((a : K) + ((a⁻¹ : Kˣ) : K)) * ((x⁻¹ : Kˣ) : K) - 1) •
        Presented.mk K S k (MonoidAlgebra.of K _ (A.act 1)) := by
  obtain ⟨u, v, i, c, hu, hi, hs, hv, hA⟩ := A.exists_act_ofWord
  have h1 : Valid false 0 ([] : List (Slice Label)) 0 := rfl
  have h2 : Valid false 0 [(Slice.cap 0 : Slice Label), Slice.cup 0] 0 := by decide
  have e1 : TangleB.closeRight (1 : TangleB Label false 1 1) = TangleB.ofWord _ h2 := rfl
  have e2 : (1 : TangleB Label false 0 0) = TangleB.ofWord _ h1 := rfl
  rw [e1, e2, hA _ h2 (hu.context_shift hi hs hv h2), hA _ h1 (hu.context_shift hi hs hv h1),
    ← Presented.ofWord_of_valid, ← Presented.ofWord_of_valid, List.map_nil, List.append_nil]
  exact ofWord_loop hS hk hu (by omega) hs hv

/-- Among the tangles with at least one string, the value of a closed string adds nothing to
the consequences of the relations (i) to (v) of BMW. -/
theorem relationSpan_relationsWithLoop {k : ℕ} (hk : 1 ≤ k) :
    relationSpan K (relationsWithLoop a x) k = relationSpan K (relations a x) k := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
  · rintro y ⟨j, r, A, hr, rfl⟩
    rcases hr with hr | hr
    · obtain ⟨rfl, hr⟩ := Sigma.mk.inj_iff.1 hr
      obtain rfl := eq_of_heq hr
      refine (Presented.mk_eq_zero_iff K (relations a x) k _).1 ?_
      have e1 : MonoidAlgebra.of K (TangleB Label false 0 0)
          (TangleB.closeRight (1 : TangleB Label false 1 1)) =
          MonoidAlgebra.single (TangleB.closeRight (1 : TangleB Label false 1 1)) 1 := rfl
      have e2 : algebraMap K (MonoidAlgebra K (TangleB Label false 0 0)) (BMWAlgebraB.delta a x) =
          MonoidAlgebra.single 1 (BMWAlgebraB.delta a x) := rfl
      show Presented.mk K (relations a x) k (MonoidAlgebra.mapDomainLinearMap K K A.act
        (MonoidAlgebra.of K (TangleB Label false 0 0)
          (TangleB.closeRight (1 : TangleB Label false 1 1)) -
            algebraMap K (MonoidAlgebra K (TangleB Label false 0 0)) (BMWAlgebraB.delta a x))) = 0
      rw [e1, e2, map_sub, MonoidAlgebra.mapDomainLinearMap_single,
        MonoidAlgebra.mapDomainLinearMap_single, map_sub, mk_single_eq_smul_mk_of,
        mk_single_eq_smul_mk_of, one_smul, mk_act_closeRight_one subset_rfl hk A]
      exact sub_self _
    · exact Submodule.subset_span ⟨j, r, A, hr, rfl⟩
  · rintro y ⟨j, r, A, hr, rfl⟩
    exact ⟨j, r, A, Set.mem_insert_of_mem _ hr, rfl⟩

/-- The relations (i) to (v) of BMW alone present the Birman–Murakami–Wenzl algebras on at
least one strand: the algebra on `n ≥ 1` strings of the planar algebra that they present is
isomorphic to the Birman–Murakami–Wenzl algebra on `n` strands, the placed boxes going to the
generators and their inverses. -/
theorem exists_algEquiv_presented_of_pos (a x : ℂˣ) {n : ℕ} (hn : 1 ≤ n) :
    ∃ e : Presented ℂ (relations a x) n ≃ₐ[ℂ] BMWAlgebraB ℂ a x n, ∀ i : Fin (n - 1),
      e (Presented.mk ℂ (relations a x) n (MonoidAlgebra.of ℂ _ (place Label.R n i))) =
          (if (i : ℕ) % 2 = 0 then BMWAlgebraB.g a x i else (BMWAlgebraB.g a x i)⁻¹ :
            (BMWAlgebraB ℂ a x n)ˣ) ∧
        e (Presented.mk ℂ (relations a x) n (MonoidAlgebra.of ℂ _ (place Label.Q n i))) =
          (if (i : ℕ) % 2 = 0 then (BMWAlgebraB.g a x i)⁻¹ else BMWAlgebraB.g a x i :
            (BMWAlgebraB ℂ a x n)ˣ) := by
  have hδ : ((a : ℂ) + ((a⁻¹ : ℂˣ) : ℂ)) / x - 1 = BMWAlgebraB.delta a x := by
    rw [BMWAlgebraB.delta, div_eq_mul_inv, ← Units.val_inv_eq_inv_val]
  obtain ⟨e₁, h₁⟩ := Presented.exists_algEquiv_of_relationSpan_eq
    (relationSpan_relationsWithLoop (a := a) (x := x) hn).symm
  obtain ⟨e₂, h₂⟩ := exists_algEquiv_presented_insert_loop a x (relationsWithLoop a x)
    (by rw [hδ]; rfl) n
  refine ⟨e₁.trans e₂, fun i => ?_⟩
  rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, h₁, h₁]
  exact h₂ i

/-- The relations (i) to (v) of BMW alone give the dimension count of the source on at least
one string: the algebra on `n ≥ 1` strings has dimension `1 · 3 · 5 ⋯ (2 n - 1)`. -/
theorem finrank_presented_of_pos (a x : ℂˣ) {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank ℂ (Presented ℂ (relations a x) n) = Nat.doubleFactorial (2 * n - 1) := by
  obtain ⟨e, -⟩ := exists_algEquiv_presented_of_pos a x hn
  rw [← BMWAlgebraB.finrank_eq a x n]
  exact e.toLinearEquiv.finrank_eq

/-- In the planar algebra presented by the relations (i) to (v) of BMW alone, the algebra on
one string consists of the multiples of the string. -/
theorem exists_algebraMap_eq_presented_one (a x : ℂˣ) (y : Presented ℂ (relations a x) 1) :
    ∃ c : ℂ, algebraMap ℂ _ c = y := by
  obtain ⟨e, -⟩ := exists_algEquiv_presented_of_pos a x (le_refl 1)
  obtain ⟨c, hc⟩ := BMWAlgebraB.exists_algebraMap_eq_of_le_one a x (le_refl 1) (e y)
  exact ⟨c, e.injective (by rw [AlgEquiv.commutes, hc])⟩

/-- In the planar algebra presented by the relations (i) to (v) of BMW alone, every closed
network with a string added on its right is a multiple of the string. -/
theorem exists_incl_eq_algebraMap (a x : ℂˣ) (X : Presented ℂ (relations a x) 0) :
    ∃ c : ℂ, Presented.incl ℂ (relations a x) 0 X = algebraMap ℂ _ c := by
  obtain ⟨c, hc⟩ := exists_algebraMap_eq_presented_one a x (Presented.incl ℂ (relations a x) 0 X)
  exact ⟨c, hc.symm⟩

/-- In the planar algebra presented by the relations (i) to (v) of BMW alone, the closed
networks, as they lie in the algebra on one string, form a space of dimension one. -/
theorem finrank_range_incl_zero (a x : ℂˣ) :
    Module.finrank ℂ (LinearMap.range (Presented.incl ℂ (relations a x) 0).toLinearMap) = 1 := by
  have htop : LinearMap.range (Presented.incl ℂ (relations a x) 0).toLinearMap = ⊤ := by
    refine eq_top_iff.2 fun y _ => ?_
    obtain ⟨c, rfl⟩ := exists_algebraMap_eq_presented_one a x y
    exact ⟨algebraMap ℂ _ c, AlgHom.commutes (Presented.incl ℂ (relations a x) 0) c⟩
  rw [htop, finrank_top, finrank_presented_of_pos a x (le_refl 1)]
  rfl

/-- The relations (i) to (v) of BMW alone give the braid relation on three strings: `R` on the
first two strings and `Q` placed on the last two, which is the same crossing there, may be
exchanged three at a time. -/
theorem mk_place_braid (a x : ℂˣ) :
    Presented.mk ℂ (relations a x) 3 (MonoidAlgebra.of ℂ _ (place Label.R 3 0)) *
        Presented.mk ℂ (relations a x) 3 (MonoidAlgebra.of ℂ _ (place Label.Q 3 1)) *
          Presented.mk ℂ (relations a x) 3 (MonoidAlgebra.of ℂ _ (place Label.R 3 0)) =
      Presented.mk ℂ (relations a x) 3 (MonoidAlgebra.of ℂ _ (place Label.Q 3 1)) *
        Presented.mk ℂ (relations a x) 3 (MonoidAlgebra.of ℂ _ (place Label.R 3 0)) *
          Presented.mk ℂ (relations a x) 3 (MonoidAlgebra.of ℂ _ (place Label.Q 3 1)) := by
  obtain ⟨e, he⟩ := exists_algEquiv_presented_of_pos a x (n := 3) (by norm_num)
  have h0 : e (Presented.mk ℂ (relations a x) 3 (MonoidAlgebra.of ℂ _ (place Label.R 3 0))) =
      (BMWAlgebraB.g a x ⟨0, by norm_num⟩ : (BMWAlgebraB ℂ a x 3)ˣ) :=
    (he ⟨0, by norm_num⟩).1
  have h1 : e (Presented.mk ℂ (relations a x) 3 (MonoidAlgebra.of ℂ _ (place Label.Q 3 1))) =
      (BMWAlgebraB.g a x ⟨1, by norm_num⟩ : (BMWAlgebraB ℂ a x 3)ˣ) :=
    (he ⟨1, by norm_num⟩).2
  refine e.injective ?_
  rw [map_mul, map_mul, map_mul, map_mul, h0, h1]
  exact BMWAlgebraB.g_braid _ _ _ _ rfl

end BMW

end PlanarAlgebraB
