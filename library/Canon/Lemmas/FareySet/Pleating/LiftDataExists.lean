/-
Existence of chosen lifts of the faces with their fans.
-/
import Canon.Lemmas.FareySet.CornerFan
import Canon.Lemmas.FareySet.CornerMap
import Canon.Lemmas.FareySet.LiftedCusp
import Canon.Lemmas.FareySet.Pleating.LiftData
import Canon.Lemmas.FareySet.SurfaceUnique
import Canon.QuantumTeichmuller.InnerChekhovFock

/-!
# The lifts of the faces of a triangulation without boundary edges

The corners at a cusp are the orbit of one of them under the passage to the next one, which has
an inverse because every edge has cusps on both sides.  They increase in the order of the cusps
seen from that cusp, so that no edge comes back.

## Main results

* `FareySet.nonempty_liftData`: chosen lifts of the faces with their fans exist.
-/

namespace FareySet

open IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} (T : IdealTriangulation G p cusp ι)

/-- The corner before a corner at the same cusp has one possible first cusp. -/
theorem isCorner_left_unique {v x x' y : C} (h : IsCorner T.label v x y)
    (h' : IsCorner T.label v x' y) : x = x' :=
  IsCorner.unique T.not_crosses h.rotate.rotate h'.rotate.rotate

variable (hin : ∀ i, T.IsInnerEdge i)
include hin

/-- Without boundary edges there is a corner on the other side of each side. -/
theorem exists_isCorner_reverse {v x y : C} (h : IsCorner T.label v x y) :
    ∃ z, IsCorner T.label x v z := by
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 h.2.1
  obtain ⟨c, hc⟩ := hin i v x hi
  obtain ⟨z, hz, h1, h2⟩ := T.exists_face (T.isEdge_of_label_eq_some hi) hc
  have hcor : IsCorner T.label v z x := ⟨hz, h1, h2, by rw [Sym2.eq_swap]; exact h.2.1⟩
  exact ⟨z, hcor.rotate.rotate⟩

/-- Without boundary edges the corners at a cusp form a chain indexed by the integers in which no
edge comes back and every corner occurs. -/
theorem exists_fan {v x y : C} (h : IsCorner T.label v x y) :
    ∃ w : ℤ → C, w 0 = x ∧ w 1 = y ∧ (∀ i, IsCorner T.label v (w i) (w (i + 1))) ∧
      Function.Injective w ∧
      ∀ a b, IsCorner T.label v a b → ∃ i, w i = a ∧ w (i + 1) = b := by
  let β := {q : C × C // IsCorner T.label v q.1 q.2}
  have hsucc : ∀ q : β, ∃ q' : β, q'.1.1 = q.1.2 := fun q => by
    obtain ⟨z, hz⟩ := exists_isCorner_reverse T hin q.2.rotate.rotate
    exact ⟨⟨(q.1.2, z), hz⟩, rfl⟩
  have hpred : ∀ q : β, ∃ q' : β, q'.1.2 = q.1.1 := fun q => by
    obtain ⟨z, hz⟩ := exists_isCorner_reverse T hin q.2
    exact ⟨⟨(z, q.1.1), hz.rotate⟩, rfl⟩
  choose nx hnx using hsucc
  choose pv hpv using hpred
  have hext : ∀ q q' : β, q.1.1 = q'.1.1 → q = q' := fun q q' e =>
    Subtype.ext (Prod.ext e (IsCorner.unique T.not_crosses q.2 (by rw [e]; exact q'.2)))
  have hext' : ∀ q q' : β, q.1.2 = q'.1.2 → q = q' := fun q q' e =>
    Subtype.ext (Prod.ext (isCorner_left_unique T q.2 (by rw [e]; exact q'.2)) e)
  let σ : Equiv.Perm β :=
    { toFun := nx
      invFun := pv
      left_inv := fun q => hext' _ _ (by rw [hpv, hnx])
      right_inv := fun q => hext _ _ (by rw [hnx, hpv]) }
  let u : ℤ → β := fun i => (σ ^ i) ⟨(x, y), h⟩
  have hu : ∀ i, (u i).1.2 = (u (i + 1)).1.1 := fun i => by
    simp only [u, add_comm i 1, zpow_add, zpow_one, Equiv.Perm.mul_apply]
    exact (hnx _).symm
  obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw v
  have hmono : StrictMono fun i => (u i).1.1 := strictMono_int_of_lt_succ fun i => by
    have h1 := (u i).2.1
    have h2 := hbot (u i).1.1
    have h3 := hbot (u i).1.2
    rw [← hu]
    simp only [hL] at h1
    grind
  refine ⟨fun i => (u i).1.1, by simp [u], ?_, fun i => ?_, hmono.injective, fun a b hab => ?_⟩
  · have e := hu 0
    simp only [zero_add] at e
    show (u 1).1.1 = y
    rw [← e]
    simp [u]
  · show IsCorner T.label v (u i).1.1 (u (i + 1)).1.1
    rw [← hu]
    exact (u i).2
  · have hchain := reflTransGen_isCorner T.not_crosses T.finite_crosses T.exists_crosses h hab
    suffices ∀ q : C × C, Relation.ReflTransGen (CornerAdj T.label v) (x, y) q →
        ∃ i, (u i).1 = q by
      obtain ⟨i, hi⟩ := this _ hchain
      exact ⟨i, congrArg Prod.fst hi, (hu i).symm.trans (congrArg Prod.snd hi)⟩
    intro q hq
    induction hq with
    | refl => exact ⟨0, by simp [u]⟩
    | @tail c d _ hcd ih =>
      obtain ⟨i, hi⟩ := ih
      obtain ⟨-, hd, e | e⟩ := hcd
      · refine ⟨i + 1, congrArg Subtype.val (hext (u (i + 1)) ⟨d, hd⟩ ?_)⟩
        rw [← hu, hi]
        exact e
      · refine ⟨i - 1, congrArg Subtype.val (hext' (u (i - 1)) ⟨d, hd⟩ ?_)⟩
        rw [hu, sub_add_cancel, hi]
        exact e.symm

omit hin in
/-- Two chains of corners at a cusp with one common member are equal. -/
theorem fan_unique {v : C} {w w' : ℤ → C} (hw : ∀ i, IsCorner T.label v (w i) (w (i + 1)))
    (hw' : ∀ i, IsCorner T.label v (w' i) (w' (i + 1))) (h : w 0 = w' 0) : w = w' := by
  funext i
  induction i using Int.induction_on with
  | zero => exact h
  | succ k ih => exact IsCorner.unique T.not_crosses (hw k) (by rw [ih]; exact hw' k)
  | pred k ih =>
    refine isCorner_left_unique T (hw (-(k : ℤ) - 1)) ?_
    have h1 := hw' (-(k : ℤ) - 1)
    rw [sub_add_cancel] at h1 ⊢
    rwa [ih]

/-- **Chosen lifts of the faces with their fans exist** on a triangulation without boundary
edges. -/
theorem nonempty_liftData : Nonempty (LiftData T) := by
  have := T.isFareyAction
  obtain ⟨n, T₀, π, -, hrot, hsurj, hiff⟩ := T.hasCornerMap
  choose a b c hcor hπ using fun f : Fin n => hsurj (f, 0)
  let vtx : Fin n → Fin 3 → C := fun f => ![a f, b f, c f]
  have hC : ∀ f k, IsCorner T.label (vtx f k) (vtx f (k + 1)) (vtx f (k + 2)) := by
    intro f k
    fin_cases k
    exacts [hcor f, (hcor f).rotate, (hcor f).rotate.rotate]
  have hπ' : ∀ f k, π (vtx f k, vtx f (k + 1), vtx f (k + 2)) = (f, k) := by
    intro f k
    fin_cases k
    · exact hπ f
    · exact (hrot _ _ _ (hcor f)).trans (by rw [hπ f]; rfl)
    · refine (hrot _ _ _ (hcor f).rotate).trans ?_
      rw [hrot _ _ _ (hcor f), hπ f]
      rfl
  have hne : ∀ f k, vtx f k ≠ vtx f (k + 1) := fun f k =>
    (T.isEdge_of_label_eq_some (Option.isSome_iff_exists.1 (hC f k).2.1).choose_spec).ne
  -- a corner is the translate of exactly one chosen corner
  have hex : ∀ v x y : C, IsCorner T.label v x y → ∃! q : G × (Fin n × Fin 3),
      q.1 • vtx q.2.1 q.2.2 = v ∧ q.1 • vtx q.2.1 (q.2.2 + 1) = x ∧
        q.1 • vtx q.2.1 (q.2.2 + 2) = y := by
    intro v x y h
    obtain ⟨g, hg⟩ := (hiff _ _ _ _ _ _ (hC (π (v, x, y)).1 (π (v, x, y)).2) h).1 (hπ' _ _)
    simp only [Prod.smul_mk, Prod.mk.injEq] at hg
    refine ⟨(g, π (v, x, y)), hg, ?_⟩
    rintro ⟨g', q⟩ ⟨h1, h2, h3⟩
    obtain rfl : q = π (v, x, y) :=
      (hπ' q.1 q.2).symm.trans ((hiff _ _ _ _ _ _ (hC q.1 q.2) h).2
        ⟨g', by simp only [Prod.smul_mk, h1, h2, h3]⟩)
    refine Prod.ext (inv_mul_eq_one.1 (T.eq_one_of_smul_eq (g'⁻¹ * g) _ _
      (hne (π (v, x, y)).1 (π (v, x, y)).2) ?_ ?_)) rfl
    · rw [mul_smul, hg.1, inv_smul_eq_iff]
      exact h1.symm
    · rw [mul_smul, hg.2.1, inv_smul_eq_iff]
      exact h2.symm
  -- two corners on the two sides of one lifted edge lie over different corners
  have hrev : ∀ v x y z : C, IsCorner T.label v x y → IsCorner T.label x v z →
      π (v, x, y) ≠ π (x, v, z) := by
    intro v x y z h h' e
    obtain ⟨g, hg⟩ := (hiff _ _ _ _ _ _ h h').1 e
    simp only [Prod.smul_mk, Prod.mk.injEq] at hg
    obtain ⟨hgv, hgx, -⟩ := hg
    have hvx : v ≠ x := (T.isEdge_of_label_eq_some (Option.isSome_iff_exists.1 h.2.1).choose_spec).ne
    have hg2 : g ^ 2 = 1 := T.eq_one_of_smul_eq (g ^ 2) v x hvx
      (by rw [sq, mul_smul, hgv, hgx]) (by rw [sq, mul_smul, hgx, hgv])
    rw [T.eq_one_of_pow_eq_one g 2 two_ne_zero hg2, one_smul] at hgv
    exact hvx hgv
  choose fan hfan0 hfan1 hfan hfinj hfex using
    fun q : Fin n × Fin 3 => exists_fan T hin (hC q.1 q.2)
  -- the next corner round the vertex
  let nxt : Fin n × Fin 3 → Fin n × Fin 3 := fun q => π (vtx q.1 q.2, fan q 1, fan q (1 + 1))
  have hnxt : ∀ q, ∃ g : G, g • vtx (nxt q).1 (nxt q).2 = vtx q.1 q.2 ∧
      g • vtx (nxt q).1 ((nxt q).2 + 1) = fan q 1 := fun q => by
    obtain ⟨g, hg⟩ := (hiff _ _ _ _ _ _ (hC (nxt q).1 (nxt q).2) (hfan q 1)).1 (hπ' _ _)
    simp only [Prod.smul_mk, Prod.mk.injEq] at hg
    exact ⟨g, hg.1, hg.2.1⟩
  have hnxt_inj : Function.Injective nxt := fun q q' e => by
    obtain ⟨g, hg⟩ := (hiff _ _ _ _ _ _ (hfan q 1) (hfan q' 1)).1 e
    simp only [Prod.smul_mk, Prod.mk.injEq] at hg
    have h2 := isCorner_smul T.label_smul g (hfan q 0)
    simp only [zero_add] at h2
    rw [hg.1, hg.2.1] at h2
    have h3 := hfan q' 0
    simp only [zero_add] at h3
    have h4 : g • fan q 0 = fan q' 0 := isCorner_left_unique T h2 h3
    refine (hπ' q.1 q.2).symm.trans (Eq.trans ?_ (hπ' q'.1 q'.2))
    rw [← hfan0, ← hfan1, ← hfan0, ← hfan1]
    exact (hiff _ _ _ _ _ _ (by simpa using hfan q 0) (by simpa using hfan q' 0)).2
      ⟨g, by simp only [Prod.smul_mk, hg.1, h4, hg.2.1]⟩
  exact ⟨{
    n := n
    vertex := vtx
    isCorner := hC
    existsUnique := hex
    fan := fan
    fan_zero := hfan0
    fan_one := hfan1
    isCorner_fan := hfan
    fan_injective := hfinj
    exists_fan_eq := hfex
    next := Equiv.ofBijective nxt (Finite.injective_iff_bijective.1 hnxt_inj)
    exists_smul_fan := fun q => by
      obtain ⟨g, hg, hg'⟩ := hnxt q
      refine ⟨g, hg, congrFun (fan_unique T (v := vtx q.1 q.2)
        (w := fun i => g • fan (nxt q) i) (w' := fun i => fan q (i + 1)) (fun i => ?_)
        (fun i => hfan q (i + 1)) ?_)⟩
      · rw [← hg]
        exact isCorner_smul T.label_smul g (hfan (nxt q) i)
      · simp only [hfan0, zero_add]
        exact hg'
    exists_smul_side := fun q => by
      obtain ⟨z, hz⟩ := exists_isCorner_reverse T hin (hC q.1 q.2)
      obtain ⟨g, hg⟩ := (hiff _ _ _ _ _ _ (hC _ _) hz).1 (hπ' (π _).1 (π _).2)
      simp only [Prod.smul_mk, Prod.mk.injEq] at hg
      refine ⟨g, π (vtx q.1 (q.2 + 1), vtx q.1 q.2, z), fun e => ?_, hg.2.1, hg.1⟩
      exact hrev _ _ _ _ (hC q.1 q.2) hz ((hπ' q.1 q.2).trans e.symm)
    smul_side_unique := fun q g g' b b' h1 h2 h1' h2' => by
      have hb := isCorner_smul T.label_smul g (hC b.1 b.2)
      have hb' := isCorner_smul T.label_smul g' (hC b'.1 b'.2)
      rw [h1, h2] at hb
      rw [h1', h2'] at hb'
      have e := IsCorner.unique T.not_crosses hb hb'
      exact Prod.ext_iff.1 ((hex _ _ _ hb).unique (y₁ := (g, b)) (y₂ := (g', b'))
        ⟨h2, h1, rfl⟩ ⟨h2', h1', e.symm⟩)
    ncard_label := fun i => by
      obtain ⟨s, hs⟩ := T.exists_label_eq i
      induction s using Sym2.ind with
      | _ u w =>
      obtain ⟨d, hd⟩ := hin i w u (by rw [Sym2.eq_swap]; exact hs)
      obtain ⟨z, hz, h1, h2⟩ := T.exists_face
        (T.isEdge_of_label_eq_some (show T.label s(w, u) = some i by
          rw [Sym2.eq_swap]; exact hs)) hd
      have hc₁ : IsCorner T.label u w z := IsCorner.rotate (IsCorner.rotate
        ⟨hz, h1, h2, Option.isSome_iff_exists.2 ⟨i, hs⟩⟩)
      obtain ⟨z', hc₂⟩ := exists_isCorner_reverse T hin hc₁
      have hlab : ∀ q : Fin n × Fin 3, ∀ g : G,
          T.label s(g • vtx q.1 q.2, g • vtx q.1 (q.2 + 1)) =
            T.label s(vtx q.1 q.2, vtx q.1 (q.2 + 1)) := fun q g => by
        rw [← T.label_smul g s(vtx q.1 q.2, vtx q.1 (q.2 + 1)), Sym2.map_mk]
      have hset : {q : Fin n × Fin 3 | T.label s(vtx q.1 q.2, vtx q.1 (q.2 + 1)) = some i} =
          {π (u, w, z), π (w, u, z')} := by
        ext q
        simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · intro hq
          obtain ⟨g, hg⟩ := T.exists_smul_eq _ _ i hq hs
          have hgc := isCorner_smul T.label_smul g (hC q.1 q.2)
          rw [Sym2.map_mk, Sym2.eq_iff] at hg
          rcases hg with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] at hgc
          · refine Or.inl ((hπ' q.1 q.2).symm.trans ((hiff _ _ _ _ _ _ (hC _ _) hc₁).2 ⟨g, ?_⟩))
            simp only [Prod.smul_mk, e1, e2, IsCorner.unique T.not_crosses hgc hc₁]
          · refine Or.inr ((hπ' q.1 q.2).symm.trans ((hiff _ _ _ _ _ _ (hC _ _) hc₂).2 ⟨g, ?_⟩))
            simp only [Prod.smul_mk, e1, e2, IsCorner.unique T.not_crosses hgc hc₂]
        · rintro (rfl | rfl)
          · obtain ⟨g, hg⟩ := (hiff _ _ _ _ _ _ (hC _ _) hc₁).1 (hπ' (π _).1 (π _).2)
            simp only [Prod.smul_mk, Prod.mk.injEq] at hg
            rw [← hlab _ g, hg.1, hg.2.1, hs]
          · obtain ⟨g, hg⟩ := (hiff _ _ _ _ _ _ (hC _ _) hc₂).1 (hπ' (π _).1 (π _).2)
            simp only [Prod.smul_mk, Prod.mk.injEq] at hg
            rw [← hlab _ g, hg.1, hg.2.1, Sym2.eq_swap, hs]
      rw [hset]
      exact Set.ncard_pair (hrev _ _ _ _ hc₁ hc₂) }⟩

end FareySet
