/-
Linear forms on the planar algebra BMW from functions on lists of slices.
-/
import Canon.PlanarAlgebra.BMW.LinkDiagram
import Canon.Lemmas.PlanarAlgebra.AnnularOps
import Canon.Lemmas.PlanarAlgebra.PresentedAct
import Canon.Lemmas.BMWPlanar.RelationWords

/-!
# Linear forms on the planar algebra BMW from functions on lists of slices

Let `P k` be the `k`-th algebra of the planar algebra presented by the relations (i) to (v) of
BMW and the value of a closed string.  A linear form on `P k` is given by a function on lists of
slices that is unchanged by the isotopy moves and satisfies every relation wherever it occurs
in a `k`-tangle (`PlanarAlgebraB.BMW.exists_linearForm_of_words`): an annular tangle puts the
tangles of a relation between two fixed lists of slices
(`PlanarAlgebraB.AnnularTangle.exists_act_ofWord`).

For a function `Λ` on the codes of link diagrams this gives the two linear forms from which the
partition function of BMW is computed (`PlanarAlgebraB.BMW.exists_closedForms`): one on the closed
networks, with the value one on the empty network and the value of a closed string times `Λ` of
the link diagram on every other, and one on the tangles with one string, whose value is `Λ` of
the link diagram of the closure.  The conditions on `Λ` are statements about closed networks
only: invariance under the isotopy moves, the relations of BMW inside closed networks, the value
of a closed string beside a network and around a network, and the value one on the circle.
-/

universe u w

namespace PlanarAlgebraB

variable {L : ℕ → Type u}

/-- A slice fits where it fits as a slice of the labels with holes. -/
theorem Slice.Fits.of_unholed {s : Bool} {c : ℕ} {g : Slice L} (h : g.unholed.Fits s c) :
    g.Fits s c := by
  rcases g with ⟨i, (_ | _) | ⟨k, x⟩⟩ <;> exact h

/-- A list of slices is valid when it is valid as a list of slices of the labels with holes. -/
theorem Valid.of_map_unholed {s : Bool} {a b : ℕ} {w : List (Slice L)}
    (h : Valid s a (w.map Slice.unholed) b) : Valid s a w b := by
  induction w generalizing a with
  | nil => exact h
  | cons g w ih =>
    obtain ⟨hg, hw⟩ := h
    rw [Slice.top_unholed, Slice.bot_unholed] at hw
    exact ⟨hg.of_unholed, ih hw⟩

/-- An annular tangle puts the lists of slices of a tangle, moved to the place of its hole,
between two fixed lists of slices. -/
theorem AnnularTangle.exists_act_ofWord {j k : ℕ} (A : AnnularTangle L j k) :
    ∃ (u v : List (Slice L)) (i c : ℕ), Valid false k u c ∧ i + j ≤ c ∧
      shade false i = false ∧ Valid false c v k ∧ ∀ (t : List (Slice L)) (ht : Valid false j t j)
        (h : Valid false k (u ++ t.map (Slice.shift i) ++ v) k),
        A.act (TangleB.ofWord t ht) = TangleB.ofWord (u ++ t.map (Slice.shift i) ++ v) h := by
  obtain ⟨⟨W, hW, hh⟩⟩ := A
  obtain ⟨u, v, i, rfl⟩ := exists_eq_unholed_hole_unholed hh
  obtain ⟨c, hu, hv⟩ := hW.of_append
  obtain ⟨⟨hi, hs⟩, hv⟩ := hv
  have hi : i + j ≤ c := hi
  have e : c - j + j = c := by omega
  have hv' : Valid false (c - j + j) (v.map Slice.unholed) k := hv
  rw [e] at hv'
  refine ⟨u, v, i, c, hu.of_map_unholed, hi, hs, hv'.of_map_unholed, fun t ht h => ?_⟩
  refine TangleB.ofWord_congr ?_ _ _
  rw [fill_append, fill_cons, fill_map_unholed, fill_map_unholed, List.append_assoc]
  rfl

/-- A list of slices moved to a place with an unshaded region on its left, between a list of
slices above and one below, is a tangle. -/
theorem Valid.context_shift {j k c i : ℕ} {u v t : List (Slice L)} (hu : Valid false k u c)
    (hi : i + j ≤ c) (hs : shade false i = false) (hv : Valid false c v k)
    (ht : Valid false j t j) : Valid false k (u ++ t.map (Slice.shift i) ++ v) k := by
  have ht' : Valid (shade false i) j t j := by rw [hs]; exact ht
  have h := ht'.shift (c - (i + j))
  have e : i + j + (c - (i + j)) = c := by omega
  rw [e] at h
  exact (hu.append h).append hv

namespace BMW

variable {K : Type w} [CommRing K] (a x : Kˣ)

/-- Every list of slices of every relation of BMW is a tangle of the size of its relation. -/
theorem valid_of_mem_relationList {p : ℕ × List (K × List (Slice Label))}
    (hp : p ∈ relationList a x) {cw : K × List (Slice Label)} (hcw : cw ∈ p.2) :
    Valid false p.1 cw.2 p.1 := by
  have key : ∀ q ∈ (relationList a x).map (fun p => (p.1, p.2.map Prod.snd)),
      ∀ t ∈ q.2, Valid false q.1 t q.1 := by
    simp only [relationList, List.map_cons, List.map_nil]
    decide
  exact key _ (List.mem_map_of_mem hp) _ (List.mem_map_of_mem hcw)

/-- No relation of BMW is about closed networks. -/
theorem one_le_of_mem_relationList {p : ℕ × List (K × List (Slice Label))}
    (hp : p ∈ relationList a x) : 1 ≤ p.1 := by
  have key : ∀ q ∈ (relationList a x).map Prod.fst, 1 ≤ q := by
    simp only [relationList, List.map_cons, List.map_nil]
    decide
  exact key _ (List.mem_map_of_mem hp)

/-- A function on lists of slices that is unchanged by the isotopy moves of `k`-tangles, and
that satisfies the relations of BMW and the value of a closed string wherever they occur in a
`k`-tangle, is a linear form on the `k`-th algebra of the planar algebra. -/
theorem exists_linearForm_of_words (k : ℕ) (zw : List (Slice Label) → K)
    (hstep : ∀ w w', Valid false k w k → Valid false k w' k → Step (fun _ => True) w w' →
      zw w = zw w')
    (hrel : ∀ p ∈ relationList a x, ∀ (u v : List (Slice Label)) (i c : ℕ),
      IsContext k u c i p.1 v →
        (p.2.map fun cw => cw.1 * zw (u ++ cw.2.map (Slice.shift i) ++ v)).sum = 0)
    (hloop : ∀ (u v : List (Slice Label)) (i c : ℕ), IsContext k u c i 0 v →
      zw (u ++ [Slice.cap i, Slice.cup i] ++ v) = BMWAlgebraB.delta a x * zw (u ++ v)) :
    ∃ Z : Presented K (relationsWithLoop a x) k →ₗ[K] K,
      ∀ (w : List (Slice Label)) (h : Valid false k w k),
        Z (Presented.mk K (relationsWithLoop a x) k (MonoidAlgebra.of K _ (TangleB.ofWord w h))) =
          zw w := by
  let zT : TangleB Label false k k → K :=
    Quot.lift (fun w => zw w.1) fun w w' hs => hstep w.1 w'.1 w.2 w'.2 hs
  let f : MonoidAlgebra K (TangleB Label false k k) →ₗ[K] K :=
    (Finsupp.linearCombination K zT).comp (MonoidAlgebra.coeffLinearEquiv K).toLinearMap
  have hf : ∀ (T : TangleB Label false k k) (c : K), f (MonoidAlgebra.single T c) = c * zT T := by
    intro T c
    show Finsupp.linearCombination K zT (Finsupp.single T c) = _
    rw [Finsupp.linearCombination_single, smul_eq_mul]
  have hker : relationSpan K (relationsWithLoop a x) k ≤ LinearMap.ker f := by
    refine Submodule.span_le.2 ?_
    rintro y ⟨j, r, A, hr, rfl⟩
    obtain ⟨u, v, i, c, hu, hi, hs, hv, hA⟩ := A.exists_act_ofWord
    have key : ∀ (t : List (Slice Label)) (ht : Valid false j t j) (c' : K),
        f (MonoidAlgebra.mapDomainLinearMap K K A.act
          (MonoidAlgebra.single (TangleB.ofWord t ht) c')) =
          c' * zw (u ++ t.map (Slice.shift i) ++ v) := by
      intro t ht c'
      rw [MonoidAlgebra.mapDomainLinearMap_single, hf,
        hA t ht (hu.context_shift hi hs hv ht)]
      rfl
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    show f (MonoidAlgebra.mapDomainLinearMap K K A.act r) = 0
    rcases hr with hr | ⟨p, hp, hr⟩
    · cases hr
      have h1 : Valid false 0 ([] : List (Slice Label)) 0 := rfl
      have h2 : Valid false 0 [(Slice.cap 0 : Slice Label), Slice.cup 0] 0 := by decide
      have e1 : MonoidAlgebra.of K (TangleB Label false 0 0)
          (TangleB.closeRight (1 : TangleB Label false 1 1)) =
          MonoidAlgebra.single (TangleB.ofWord _ h2) 1 := rfl
      have e2 : algebraMap K (MonoidAlgebra K (TangleB Label false 0 0)) (BMWAlgebraB.delta a x) =
          MonoidAlgebra.single (TangleB.ofWord _ h1) (BMWAlgebraB.delta a x) := rfl
      rw [e1, e2, map_sub, map_sub, key, key, one_mul, sub_eq_zero, List.map_nil,
        List.append_nil]
      exact hloop u v i c ⟨hu, hi, hs, hv⟩
    · cases hr
      rw [combination, map_list_sum, map_list_sum, List.map_map, List.map_map,
        ← hrel p hp u v i c ⟨hu, hi, hs, hv⟩]
      refine congrArg List.sum (List.map_congr_left fun cw hcw => ?_)
      rw [Function.comp_apply, Function.comp_apply, dif_pos (valid_of_mem_relationList a x hp hcw),
        key]
  refine ⟨Presented.liftLinear K (relationsWithLoop a x) k f hker, fun w h => ?_⟩
  rw [Presented.liftLinear_mk, MonoidAlgebra.of_apply, hf, one_mul]
  rfl


/-- An isotopy move changes a list of slices that is not empty. -/
theorem _root_.PlanarAlgebraB.Step.ne_nil {L : ℕ → Type u} {p : Sigma L → Prop}
    {w w' : List (Slice L)} (h : Step p w w') : w ≠ [] := by
  obtain ⟨u, v, l, l', rfl, rfl, h⟩ := h
  rcases h with ⟨⟨i, rfl | rfl⟩, rfl⟩ | ⟨g, t, d, rfl, rfl⟩ | ⟨i, k, y, hp, rfl, _⟩ <;>
    simp

/-- An isotopy move does not make a closed network empty. -/
theorem _root_.PlanarAlgebraB.Step.ne_nil_of_valid {L : ℕ → Type u} {p : Sigma L → Prop}
    {s : Bool} {w w' : List (Slice L)} (h : Step p w w') (hw : Valid s 0 w 0) : w' ≠ [] := by
  obtain ⟨u, v, l, l', rfl, rfl, h⟩ := h
  intro he
  obtain ⟨he', rfl⟩ := List.append_eq_nil_iff.1 he
  obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 he'
  rcases h with ⟨⟨i, rfl | rfl⟩, -⟩ | ⟨g, t, d, -, h⟩ | ⟨i, k, y, hp, -, h | h⟩
  · have h2 : i + 1 + 2 ≤ 0 - 0 + 2 := hw.2.1
    omega
  · have h1 : i + 1 ≤ 0 := hw.1
    omega
  · cases h
  · simp at h
  · simp at h

/-- The closure of a tangle with one string is a closed network. -/
theorem valid_cap_append_cup {c : ℕ} {u v : List (Slice Label)} (hu : Valid false 1 u c)
    (hv : Valid false c v 1) :
    Valid false 0 (Slice.cap 0 :: u) (c + 1) ∧ Valid false (c + 1) (v ++ [Slice.cup 0]) 0 :=
  ⟨⟨Nat.le_refl 0, hu.add_right 1⟩, (hv.add_right 1).append ⟨Nat.le_refl 2, rfl⟩⟩

variable {a x}

/-- A function on closed networks that is unchanged by isotopy moves, satisfies the relations of
BMW wherever they occur, is multiplied by the value of a closed string when a closed string is
added to a network that is not empty, and is one on the closed string, gives a linear form on
the closed networks of the planar algebra: one on the empty network and the value of a closed
string times the function on all others. -/
theorem exists_closedForm_of_words (vw : List (Slice Label) → K)
    (hS : ∀ w w', Valid false 0 w 0 → Valid false 0 w' 0 → Step (fun _ => True) w w' →
      vw w = vw w')
    (hR : ∀ p ∈ relationList a x, ∀ (u v : List (Slice Label)) (i c : ℕ),
      IsContext 0 u c i p.1 v →
        (p.2.map fun cw => cw.1 * vw (u ++ cw.2.map (Slice.shift i) ++ v)).sum = 0)
    (hL : ∀ (u v : List (Slice Label)) (i c : ℕ), IsContext 0 u c i 0 v → u ++ v ≠ [] →
      vw (u ++ [Slice.cap i, Slice.cup i] ++ v) = BMWAlgebraB.delta a x * vw (u ++ v))
    (h1 : vw [Slice.cap 0, Slice.cup 0] = 1) :
    ∃ Z : Presented K (relationsWithLoop a x) 0 →ₗ[K] K,
      ∀ (w : List (Slice Label)) (h : Valid false 0 w 0),
        Z (Presented.mk K (relationsWithLoop a x) 0 (MonoidAlgebra.of K _ (TangleB.ofWord w h))) =
          if w = [] then 1 else BMWAlgebraB.delta a x * vw w := by
  refine exists_linearForm_of_words a x 0
    (fun w => if w = [] then 1 else BMWAlgebraB.delta a x * vw w) ?_ ?_ ?_
  · intro w w' hw hw' hs
    show (if w = [] then 1 else BMWAlgebraB.delta a x * vw w) =
      if w' = [] then 1 else BMWAlgebraB.delta a x * vw w'
    rw [if_neg hs.ne_nil, if_neg (hs.ne_nil_of_valid hw), hS w w' hw hw' hs]
  · intro p hp u v i c hc
    have hu : u ≠ [] := by
      rintro rfl
      have h0 : 0 = c := hc.1
      have h1 := one_le_of_mem_relationList a x hp
      have h2 := hc.2.1
      omega
    have e : ∀ cw ∈ p.2, cw.1 * (if u ++ cw.2.map (Slice.shift i) ++ v = [] then 1 else
        BMWAlgebraB.delta a x * vw (u ++ cw.2.map (Slice.shift i) ++ v)) =
        BMWAlgebraB.delta a x * (cw.1 * vw (u ++ cw.2.map (Slice.shift i) ++ v)) := by
      intro cw _
      rw [if_neg (by simp [hu]), mul_left_comm]
    rw [List.map_congr_left e, List.sum_map_mul_left, hR p hp u v i c hc, mul_zero]
  · intro u v i c hc
    show (if u ++ [Slice.cap i, Slice.cup i] ++ v = [] then 1 else
      BMWAlgebraB.delta a x * vw (u ++ [Slice.cap i, Slice.cup i] ++ v)) =
      BMWAlgebraB.delta a x * if u ++ v = [] then 1 else BMWAlgebraB.delta a x * vw (u ++ v)
    rw [if_neg (by simp)]
    by_cases huv : u ++ v = []
    · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 huv
      have h0 : 0 = c := hc.1
      have hi : i = 0 := by
        have := hc.2.1
        omega
      subst hi
      rw [if_pos huv]
      exact congrArg _ h1
    · rw [if_neg huv, hL u v i c hc huv]

/-- Under the same conditions the function on the closures of the tangles with one string is a
linear form on the second algebra of the planar algebra, with the value one on the straight
string. -/
theorem exists_stringForm_of_words (vw : List (Slice Label) → K)
    (hS : ∀ w w', Valid false 0 w 0 → Valid false 0 w' 0 → Step (fun _ => True) w w' →
      vw w = vw w')
    (hR : ∀ p ∈ relationList a x, ∀ (u v : List (Slice Label)) (i c : ℕ),
      IsContext 0 u c i p.1 v →
        (p.2.map fun cw => cw.1 * vw (u ++ cw.2.map (Slice.shift i) ++ v)).sum = 0)
    (hL : ∀ (u v : List (Slice Label)) (i c : ℕ), IsContext 0 u c i 0 v → u ++ v ≠ [] →
      vw (u ++ [Slice.cap i, Slice.cup i] ++ v) = BMWAlgebraB.delta a x * vw (u ++ v))
    (h1 : vw [Slice.cap 0, Slice.cup 0] = 1) :
    ∃ Z : Presented K (relationsWithLoop a x) 1 →ₗ[K] K, Z 1 = 1 ∧
      ∀ (w : List (Slice Label)) (h : Valid false 1 w 1),
        Z (Presented.mk K (relationsWithLoop a x) 1 (MonoidAlgebra.of K _ (TangleB.ofWord w h))) =
          vw (Slice.cap 0 :: (w ++ [Slice.cup 0])) := by
  have hex : ∃ Z : Presented K (relationsWithLoop a x) 1 →ₗ[K] K,
      ∀ (w : List (Slice Label)) (h : Valid false 1 w 1),
        Z (Presented.mk K (relationsWithLoop a x) 1 (MonoidAlgebra.of K _ (TangleB.ofWord w h))) =
          vw (Slice.cap 0 :: (w ++ [Slice.cup 0])) := by
    refine exists_linearForm_of_words a x 1
      (fun t => vw (Slice.cap 0 :: (t ++ [Slice.cup 0]))) ?_ ?_ ?_
    · intro w w' hw hw' hs
      have hv := valid_cap_append_cup (v := []) hw rfl
      have hv' := valid_cap_append_cup (v := []) hw' rfl
      exact hS _ _ (hv.1.append hv.2) (hv'.1.append hv'.2) ((hs.append_right _).append_left [_])
    · intro p hp u v i c hc
      have hv := valid_cap_append_cup hc.1 hc.2.2.2
      have h := hR p hp (Slice.cap 0 :: u) (v ++ [Slice.cup 0]) i (c + 1)
        ⟨hv.1, Nat.le_succ_of_le hc.2.1, hc.2.2.1, hv.2⟩
      simp only [List.cons_append, List.append_assoc] at h ⊢
      exact h
    · intro u v i c hc
      have hv := valid_cap_append_cup hc.1 hc.2.2.2
      have h := hL (Slice.cap 0 :: u) (v ++ [Slice.cup 0]) i (c + 1)
        ⟨hv.1, Nat.le_succ_of_le hc.2.1, hc.2.2.1, hv.2⟩ (by simp)
      simp only [List.cons_append, List.append_assoc] at h ⊢
      exact h
  obtain ⟨Z, hZ⟩ := hex
  refine ⟨Z, ?_, hZ⟩
  have h := hZ [] rfl
  rw [← map_one (Presented.mk K (relationsWithLoop a x) 1),
    ← map_one (MonoidAlgebra.of K (TangleB Label false 1 1))]
  exact h.trans h1

/-- **The linear forms of the partition function of BMW.**  Let `Λ` be a function on the codes
of link diagrams such that, on the link diagrams of closed networks, `Λ` is unchanged by the
isotopy moves, satisfies the relations of BMW wherever they occur, is multiplied by the value of
a closed string when a closed string is added beside or around a network that is not empty, and
is one on the circle.  Then there are a linear form on the closed networks of the planar algebra
which is one on the empty network and the value of a closed string times `Λ` of the link diagram
on every other network, and a linear form on the tangles with one string which is one on the
straight string and takes the same values on the networks with shaded outer region put on the
right of a straight string. -/
theorem exists_closedForms (Λ : Diagram.PD → K)
    (hS : ∀ w w', Valid false 0 w 0 → Valid false 0 w' 0 → Step (fun _ => True) w w' →
      Λ (diagramOfWord w) = Λ (diagramOfWord w'))
    (hR : ∀ p ∈ relationList a x, ∀ (u v : List (Slice Label)) (i c : ℕ),
      IsContext 0 u c i p.1 v →
        (p.2.map fun cw => cw.1 * Λ (diagramOfWord (u ++ cw.2.map (Slice.shift i) ++ v))).sum = 0)
    (hL : ∀ (u v : List (Slice Label)) (i c : ℕ), IsContext 0 u c i 0 v → u ++ v ≠ [] →
      Λ (diagramOfWord (u ++ [Slice.cap i, Slice.cup i] ++ v)) =
        BMWAlgebraB.delta a x * Λ (diagramOfWord (u ++ v)))
    (h1 : Λ (diagramOfWord [Slice.cap 0, Slice.cup 0]) = 1)
    (hO : ∀ w : List (Slice Label), Valid true 0 w 0 → w ≠ [] →
      Λ (diagramOfWord (Slice.cap 0 :: (w.map (Slice.shift 1) ++ [Slice.cup 0]))) =
        BMWAlgebraB.delta a x * Λ (diagramOfWord w)) :
    (∃ Z : Presented K (relationsWithLoop a x) 0 →ₗ[K] K,
      ∀ (w : List (Slice Label)) (h : Valid false 0 w 0),
        Z (Presented.mk K (relationsWithLoop a x) 0 (MonoidAlgebra.of K _ (TangleB.ofWord w h))) =
          if w = [] then 1 else BMWAlgebraB.delta a x * Λ (diagramOfWord w)) ∧
    ∃ Z : Presented K (relationsWithLoop a x) 1 →ₗ[K] K, Z 1 = 1 ∧
      ∀ (w : List (Slice Label)) (h : Valid true 0 w 0), w ≠ [] →
        Z (Presented.mk K (relationsWithLoop a x) 1
            (MonoidAlgebra.of K _ (TangleB.ofWord w h).addStrandLeft)) =
          BMWAlgebraB.delta a x * Λ (diagramOfWord w) := by
  refine ⟨exists_closedForm_of_words (fun w => Λ (diagramOfWord w)) hS hR hL h1, ?_⟩
  obtain ⟨Z, hZ1, hZ⟩ := exists_stringForm_of_words (fun w => Λ (diagramOfWord w)) hS hR hL h1
  exact ⟨Z, hZ1, fun w h hw => (hZ (w.map (Slice.shift 1)) (h.shift_left 1)).trans (hO w h hw)⟩

end BMW

end PlanarAlgebraB
