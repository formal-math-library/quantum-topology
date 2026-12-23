/-
Unimodularity at the vertex of a short loop.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.SeamMonomial
import Canon.Lemmas.FieldTheory.BVBFV.ReorderingSign
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.FactorOrder
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.LoopChange

/-!
# The vertex of a short loop

The changes to one loop configuration are the summands of the contraction of the interaction at
the word of the fields off the loop.  For a unimodular interaction the coefficients at the vertex,
with the signs of moving the loop to the front, add up to zero.

## Main definitions

* `BVBFV.loopKey`: the order loop, coefficient, other fields at a vertex.
* `BVBFV.VertexChange.loopSign`: the sign of this order.
* `BVBFV.VertexChange.coeffForm`: the coefficient in the degree of the configuration changed to.

## Main results

* `BVBFV.sum_loopSign_smul_coeffForm`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {G : GaugeData n M N} {k : ℕ}
  {V : Interaction n M ι} {l : List (G.variables ι).Point}

/-- The key of the coefficient or a field of a monomial with the loop at `a` and `b`. -/
def loopKey {A : ℕ} (a b : Fin A) : Option (Fin A) → ℕ
  | none => 2
  | some p => if p = a then 0 else if p = b then 1 else 3 + p.1

/-- The places of the fields off the loop. -/
abbrev otherFields {A : ℕ} (a b : Fin A) : List (Fin A) :=
  (List.finRange A).filter fun p => p ≠ a ∧ p ≠ b

/-- The place of a field among those off the loop. -/
theorem mem_otherFields {A : ℕ} {a b p : Fin A} : p ∈ otherFields a b ↔ p ≠ a ∧ p ≠ b := by
  simp [otherFields]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A cuttable edge carried along a correspondence of the insertions vertex by vertex. -/
theorem IsCuttable.vertexwise {τ τ' : Fin k → V.Monomial}
    (e : ∀ u, Fin (V.arity (τ u)) ≃ Fin (V.arity (τ' u)))
    {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}
    {P' : HalfEdge V G τ' l → HalfEdge V G τ' l ⊕ Fin l.length}
    (hP : ∀ h, P' (vertexwiseInsertion e h) = Sum.map (vertexwiseInsertion e) id (P h))
    {g g' : HalfEdge V G τ l} {i i' : ι} (hgA : g.field = Sum.inl i) (hgB : g'.field = Sum.inr i)
    (hf : ∀ h, h ≠ g → h ≠ g' → (vertexwiseInsertion e h).field = h.field)
    (hc : IsCuttable P' (vertexwiseInsertion e g) (vertexwiseInsertion e g') i') :
    IsCuttable P g g' i := by
  set E := vertexwiseInsertion (G := G) (l := l) e
  have hback : ∀ h h', P' (E h) = Sum.inl (E h') → P h = Sum.inl h' := fun h h' he => by
    rw [hP] at he
    rcases hPh : P h with u | u <;> rw [hPh] at he
    · rw [E.injective (Sum.inl.inj he)]
    · cases he
  refine ⟨hback _ _ hc.forward, hback _ _ hc.backward, hgA, hgB, fun h h' n₁ n₂ he => ?_,
    fun h a he => ?_, fun a ha => ?_⟩
  · obtain ⟨e', hj, hv⟩ := hc.join (E h) (E h') (E.injective.ne n₁) (E.injective.ne n₂)
      (by rw [hP, he]; rfl)
    have m₁ : h' ≠ g := fun hh => by
      rw [hh, hc.forward] at e'
      exact n₂ (E.injective (Sum.inl.inj e').symm)
    have m₂ : h' ≠ g' := fun hh => by
      rw [hh, hc.backward] at e'
      exact n₁ (E.injective (Sum.inl.inj e').symm)
    refine ⟨hback _ _ e', by rwa [hf h n₁ n₂, hf h' m₁ m₂] at hj, ?_⟩
    rintro ⟨u, p⟩ ⟨u', p'⟩ rfl rfl
    exact hv ⟨u, e u p⟩ ⟨u', e u' p'⟩ rfl rfl
  · have n₁ : h ≠ g := fun hh => by
      rw [hh, hback _ _ hc.forward] at he; cases he
    have n₂ : h ≠ g' := fun hh => by
      rw [hh, hback _ _ hc.backward] at he; cases he
    obtain ⟨j, r, hl⟩ := hc.leaf (E h) a (by rw [hP, he]; rfl)
    rw [hf h n₁ n₂] at hl
    exact ⟨j, r, hl⟩
  · obtain ⟨u, he, hu⟩ := hc.covered a ha
    obtain ⟨h, rfl⟩ := E.surjective u
    refine ⟨h, ?_, fun q hq => E.injective (hu _ (show P' (E q) = _ by rw [hP, hq]; rfl))⟩
    rw [hP] at he
    rcases hPh : P h with u | u <;> rw [hPh] at he
    · cases he
    · exact congrArg Sum.inr (Sum.inr.inj he)

variable {v : Fin k} {x y : LoopConfiguration V l v}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The fields of the loop. -/
theorem LoopConfiguration.field_ends (x : LoopConfiguration V l v) :
    V.field (x.monomial v) x.start = Sum.inl x.component ∧
      V.field (x.monomial v) x.finish = Sum.inr x.component :=
  ⟨x.cuttable.field_left, x.cuttable.field_right⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The degrees of the fields at the vertex are kept. -/
theorem VertexChange.fieldDegree_eq (c : VertexChange x y) (p : Fin (V.arity (x.monomial v))) :
    fieldDegree n (V.field (y.monomial v) (c.equiv v p)) =
      fieldDegree n (V.field (x.monomial v) p) := by
  by_cases h₁ : p = x.start
  · subst h₁
    rw [c.map_start, y.field_ends.1, x.field_ends.1]
    rfl
  by_cases h₂ : p = x.finish
  · subst h₂
    rw [c.map_finish, y.field_ends.2, x.field_ends.2]
    rfl
  rw [c.field_eq p h₁ h₂]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The degree of the coefficient is kept.** -/
theorem VertexChange.coeffDegree_eq (c : VertexChange x y) :
    V.coeffDegree (x.monomial v) = V.coeffDegree (y.monomial v) := by
  have hx := V.degree_eq (x.monomial v)
  have hy := V.degree_eq (y.monomial v)
  rw [← (c.equiv v).sum_comp, Finset.sum_congr rfl fun p _ => c.fieldDegree_eq p] at hy
  omega

/-- The sign of bringing the loop in front of the coefficient and the other fields into the order
of the configuration changed to. -/
def VertexChange.loopSign (c : VertexChange x y) : ℤˣ :=
  sortingSign (keyed
    (fun o : Option (Fin (V.arity (x.monomial v))) =>
      o.elim (V.coeffDegree (x.monomial v) : ℤ) fun p => fieldDegree n (V.field (x.monomial v) p))
    (fun o => loopKey y.start y.finish (o.map (c.equiv v)))
    (none :: (List.finRange (V.arity (x.monomial v))).map some))

/-- The coefficient at the vertex in the degree of the configuration changed to. -/
def VertexChange.coeffForm (c : VertexChange x y) (z : M) :
    EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (V.coeffDegree (y.monomial v))]→L[ℝ] ℝ :=
  castDegree c.coeffDegree_eq
    (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (V.coeffDegree (x.monomial v))]→L[ℝ] ℝ from
      V.coeff (x.monomial v) z)

variable [Fintype ι] [DecidableEq ι]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **Unimodularity at the vertex**: over the changes to a configuration, the coefficients with
the signs of the loop add up to zero. -/
theorem sum_loopSign_smul_coeffForm (hV : V.IsUnimodular) (y : LoopConfiguration V l v) (z : M) :
    ∑ t : Σ x, VertexChange x y, signValue t.2.loopSign • t.2.coeffForm z = 0 := by
  classical
  refine ContinuousAlternatingMap.ext fun u => ?_
  set O := otherFields y.start y.finish
  set word := O.map (V.field (y.monomial v)) with hword
  have hlen : word.length = O.length := List.length_map _
  have hO : ∀ {x : LoopConfiguration V l v} (c : VertexChange x y)
      (p : {p // p ≠ x.start ∧ p ≠ x.finish}), c.equiv v p.1 ∈ O := fun c p =>
    mem_otherFields.mpr ⟨fun e => p.2.1 ((c.equiv v).injective (e.trans c.map_start.symm)),
      fun e => p.2.2 ((c.equiv v).injective (e.trans c.map_finish.symm))⟩
  let σ : (t : Σ x, VertexChange x y) →
      {p // p ≠ t.1.start ∧ p ≠ t.1.finish} → Fin word.length := fun t p =>
    Fin.cast hlen.symm ⟨O.idxOf (t.2.equiv v p.1), List.idxOf_lt_length_of_mem (hO t.2 p)⟩
  have hget : ∀ t p, word.get (σ t p) = V.field (y.monomial v) (t.2.equiv v p.1) := fun t p => by
    simp [σ, hword, List.getElem_idxOf]
  let T := Σ (_ : ι) (s : V.Monomial) (a : Fin (V.arity s)) (b : Fin (V.arity s)),
    {p // p ≠ a ∧ p ≠ b} → Fin word.length
  let cond : T → Prop := fun T =>
    V.field T.2.1 T.2.2.1 = Sum.inl T.1 ∧ V.field T.2.1 T.2.2.2.1 = Sum.inr T.1 ∧
      Function.Bijective T.2.2.2.2 ∧
        ∀ p, word.get (T.2.2.2.2 p) = V.field T.2.1 p.1
  let val : T → ℝ := fun T =>
    ((sortingSign (α := WithBot (WithBot (WithBot (Fin word.length))))
      (((V.coeffDegree T.2.1 : ℤ), WithBot.some (WithBot.some ⊥)) ::
        (List.finRange (V.arity T.2.1)).map fun p => (fieldDegree n (V.field T.2.1 p),
          if h : p ≠ T.2.2.1 ∧ p ≠ T.2.2.2.1 then
            WithBot.some (WithBot.some (WithBot.some (T.2.2.2.2 ⟨p, h⟩)))
          else if p = T.2.2.1 then ⊥ else WithBot.some ⊥)) : ℤˣ) : ℤ) *
      wedgeValue [V.coeffAt T.2.1 z] u
  have hzero : ∑ T ∈ Finset.univ.filter cond, val T = 0 := by
    refine Eq.trans ?_ (hV word z _ u)
    rw [Finset.sum_filter, Interaction.loopCoefficient]
    simp only [T, Fintype.sum_sigma, val]
  rw [ContinuousAlternatingMap.sum_apply]
  refine Eq.trans ?_ hzero
  refine Finset.sum_bij (fun t _ => ⟨t.1.component, t.1.monomial v, t.1.start, t.1.finish, σ t⟩)
    ?_ ?_ ?_ ?_
  · intro t _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.1.field_ends.1, t.1.field_ends.2,
      ⟨fun p q e => ?_, fun i => ?_⟩, fun p => ?_⟩
    · have e' : O.idxOf (t.2.equiv v p.1) = O.idxOf (t.2.equiv v q.1) := by
        simpa [σ, Fin.ext_iff] using e
      exact Subtype.ext ((t.2.equiv v).injective ((List.idxOf_inj (hO t.2 p)).mp e'))
    · have hmem := List.get_mem O (Fin.cast hlen i)
      obtain ⟨h₁, h₂⟩ := mem_otherFields.mp hmem
      refine ⟨⟨(t.2.equiv v).symm (O.get (Fin.cast hlen i)), fun e => h₁ ?_, fun e => h₂ ?_⟩, ?_⟩
      · rw [← t.2.map_start]; exact (t.2.equiv v).symm_apply_eq.mp e
      · rw [← t.2.map_finish]; exact (t.2.equiv v).symm_apply_eq.mp e
      · apply Fin.ext
        simp only [σ, Equiv.apply_symm_apply, Fin.val_cast]
        exact List.get_idxOf ((List.nodup_finRange _).filter _) (Fin.cast hlen i)
    · rw [hget, t.2.field_eq p.1 p.2.1 p.2.2]
  · rintro ⟨⟨τ, i, a, b, P, hc⟩, c⟩ _ ⟨⟨τ', i', a', b', P', hc'⟩, c'⟩ _ e
    simp only [T] at e
    obtain rfl : i = i' := congrArg Sigma.fst e
    have e := eq_of_heq (Sigma.mk.inj_iff.mp e).2
    obtain rfl : τ = τ' := funext fun w => by
      by_cases hw : w = v
      · subst hw; exact congrArg Sigma.fst e
      · exact (c.monomial_eq w hw).trans (c'.monomial_eq w hw).symm
    have e := eq_of_heq (Sigma.mk.inj_iff.mp e).2
    obtain rfl : a = a' := congrArg Sigma.fst e
    have e := eq_of_heq (Sigma.mk.inj_iff.mp e).2
    obtain rfl : b = b' := congrArg Sigma.fst e
    have e := eq_of_heq (Sigma.mk.inj_iff.mp e).2
    have he : c.equiv = c'.equiv := funext fun w => Equiv.ext fun p => by
      by_cases hw : w = v
      · subst hw
        by_cases h₁ : p = a
        · rw [h₁]; exact c.map_start.trans c'.map_start.symm
        by_cases h₂ : p = b
        · rw [h₂]; exact c.map_finish.trans c'.map_finish.symm
        have h := congrArg Fin.val (congrFun e ⟨p, h₁, h₂⟩)
        simp only [σ, Fin.val_cast] at h
        exact (List.idxOf_inj (hO c ⟨p, h₁, h₂⟩)).mp h
      · exact Fin.ext ((c.val_eq w hw p).trans (c'.val_eq w hw p).symm)
    obtain rfl : P = P' := funext fun h => by
      refine (Sum.map_injective.mpr ⟨(vertexwiseInsertion c.equiv).injective,
        Function.injective_id⟩) ((c.joins_eq h).symm.trans ?_)
      have := c'.joins_eq h
      rw [← he] at this
      exact this
    exact congrArg (Sigma.mk _) (VertexChange.ext he)
  · rintro ⟨i, s, a, b, ρ⟩ hT
    obtain ⟨ha, hb, hρ, hw⟩ := (Finset.mem_filter.mp hT).2
    dsimp only at ha hb hρ hw
    obtain ⟨τ, rfl, hτ⟩ : ∃ τ : Fin k → V.Monomial, τ v = s ∧ ∀ w, w ≠ v → τ w = y.monomial w :=
      ⟨Function.update y.monomial v s, Function.update_self .., fun w hw =>
        Function.update_of_ne hw _ _⟩
    have hne : a ≠ b := fun e => by rw [e, hb] at ha; cases ha
    have hyne : y.start ≠ y.finish := fun e => by
      have := y.field_ends.1
      rw [e, y.field_ends.2] at this
      cases this
    let f : Fin (V.arity (τ v)) → Fin (V.arity (y.monomial v)) := fun p =>
      if h₁ : p = a then y.start else if h₂ : p = b then y.finish
      else O.get (Fin.cast hlen (ρ ⟨p, h₁, h₂⟩))
    have hoth : ∀ q, O.get q ≠ y.start ∧ O.get q ≠ y.finish := fun q =>
      mem_otherFields.mp (List.get_mem O q)
    have hfb : Function.Bijective f := by
      constructor
      · intro p q e
        by_cases p₁ : p = a <;> by_cases q₁ : q = a
        · exact p₁.trans q₁.symm
        · by_cases q₂ : q = b <;> simp only [f, p₁, q₁, q₂, dite_true, dite_false] at e
          · exact absurd (by simpa [hne.symm] using e) hyne
          · exact absurd e.symm (hoth _).1
        · by_cases p₂ : p = b <;> simp only [f, p₁, q₁, p₂, dite_true, dite_false] at e
          · exact absurd (by simpa [hne.symm] using e.symm) hyne
          · exact absurd e (hoth _).1
        · by_cases p₂ : p = b <;> by_cases q₂ : q = b
          · exact p₂.trans q₂.symm
          · simp only [f, q₁, p₂, q₂, dite_true, dite_false, dif_neg hne.symm] at e
            exact absurd e.symm (hoth _).2
          · simp only [f, p₁, p₂, q₂, dite_true, dite_false, dif_neg hne.symm] at e
            exact absurd e (hoth _).2
          · simp only [f, p₁, q₁, p₂, q₂, dite_false] at e
            have := hρ.1 ((Fin.cast_injective hlen)
              (List.nodup_iff_injective_get.mp ((List.nodup_finRange _).filter _) e))
            exact congrArg Subtype.val this
      · intro q
        by_cases q₁ : q = y.start
        · exact ⟨a, by simp [f, q₁]⟩
        by_cases q₂ : q = y.finish
        · exact ⟨b, by simp [f, hne.symm, q₂]⟩
        obtain ⟨o, ho⟩ := List.get_of_mem (show q ∈ O from mem_otherFields.mpr ⟨q₁, q₂⟩)
        obtain ⟨p, hp⟩ := hρ.2 (Fin.cast hlen.symm o)
        refine ⟨p.1, ?_⟩
        simp only [f, dif_neg p.2.1, dif_neg p.2.2]
        rw [show (⟨p.1, p.2⟩ : {p // p ≠ a ∧ p ≠ b}) = p from rfl, hp]
        exact ho
    let e : ∀ w, Fin (V.arity (τ w)) ≃ Fin (V.arity (y.monomial w)) := fun w =>
      if h : w = v then (finCongr (by rw [h])).trans
        ((Equiv.ofBijective f hfb).trans (finCongr (by rw [h])))
      else finCongr (congrArg V.arity (hτ w h))
    have hev : e v = Equiv.ofBijective f hfb := Equiv.ext fun p => by simp [e]
    have heval : ∀ w, w ≠ v → ∀ p, (e w p).1 = p.1 := fun w hw p => by
      simp [e, dif_neg hw]
    let E := vertexwiseInsertion (G := G) (l := l) e
    let P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length := fun h =>
      Sum.map E.symm id (y.joins (E h))
    have hjoins : ∀ h, y.joins (E h) = Sum.map E id (P h) := fun h => by
      simp only [P]
      rcases y.joins (E h) with q | q <;> simp
    have hea : e v a = y.start := by simp [hev, f]
    have heb : e v b = y.finish := by simp [hev, f, hne.symm]
    have hfield : ∀ p, p ≠ a → p ≠ b →
        V.field (y.monomial v) (e v p) = V.field (τ v) p := fun p h₁ h₂ => by
      have := hw ⟨p, h₁, h₂⟩
      rw [← this]
      simp [hev, f, h₁, h₂, hword]
    have hcut : IsCuttable P (Sum.inl ⟨v, a⟩) (Sum.inl ⟨v, b⟩) i := by
      refine IsCuttable.vertexwise e (P' := y.joins) hjoins (i' := y.component) ha hb ?_ ?_
      · rintro (⟨w, p⟩ | h) h₁ h₂
        · by_cases hwv : w = v
          · subst hwv
            exact hfield p (fun he => h₁ (by rw [he])) fun he => h₂ (by rw [he])
          · show V.field (y.monomial w) (e w p) = V.field (τ w) p
            have key : ∀ (t t' : V.Monomial) (_ : t = t') (p : Fin (V.arity t))
                (q : Fin (V.arity t')), q.1 = p.1 → V.field t' q = V.field t p := by
              rintro t t' rfl p q hq
              rw [Fin.ext hq]
            exact key _ _ (hτ w hwv) p _ (heval w hwv p)
        · rfl
      · show IsCuttable y.joins (Sum.inl ⟨v, e v a⟩) (Sum.inl ⟨v, e v b⟩) y.component
        rw [hea, heb]
        exact y.cuttable
    refine ⟨⟨⟨τ, i, a, b, P, hcut⟩, ⟨e, hτ, heval, hea, heb, hfield, hjoins⟩⟩,
      Finset.mem_univ _, ?_⟩
    refine congrArg (fun r => (⟨i, τ v, a, b, r⟩ : T)) (funext fun p => Fin.ext ?_)
    simp only [σ, Fin.val_cast, hev, Equiv.ofBijective_apply, f, dif_neg p.2.1, dif_neg p.2.2]
    exact List.get_idxOf ((List.nodup_finRange _).filter _) _
  · rintro ⟨x, c⟩ _
    have hsingle : (signValue c.loopSign • c.coeffForm z) u =
        signValue c.loopSign * wedgeValue [V.coeffAt (x.monomial v) z] u := by
      rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, VertexChange.coeffForm,
        castDegree_apply, ← wedgeValue_singleton_apply, ← wedgeValue_congr_cast]
      rfl
    rw [hsingle]
    simp only [val, signValue]
    congr 3
    refine Eq.trans ?_ (congrArg sortingSign (show keyed
      (fun o : Option (Fin (V.arity (x.monomial v))) => o.elim (V.coeffDegree (x.monomial v) : ℤ)
        fun p => fieldDegree n (V.field (x.monomial v) p))
      (fun o : Option (Fin (V.arity (x.monomial v))) => o.elim
        (WithBot.some (WithBot.some ⊥) : WithBot (WithBot (WithBot (Fin word.length))))
        fun p => if h : p ≠ x.start ∧ p ≠ x.finish then
            WithBot.some (WithBot.some (WithBot.some (σ ⟨x, c⟩ ⟨p, h⟩)))
          else if p = x.start then ⊥ else WithBot.some ⊥)
      (none :: (List.finRange (V.arity (x.monomial v))).map some) = _ by
        simp [keyed, List.map_map, Function.comp_def]))
    refine sortingSign_congr_key _ _ ?_
    have hne : x.finish ≠ x.start := fun e => by
      have := x.field_ends.1
      rw [← e, x.field_ends.2] at this
      cases this
    have hyne : y.finish ≠ y.start := fun e => hne ((c.equiv v).injective (by
      rw [c.map_finish, c.map_start, e]))
    have key : ∀ o, (o = none) ∨ (o = some x.start) ∨ (o = some x.finish) ∨
        ∃ p : {p // p ≠ x.start ∧ p ≠ x.finish}, o = some p.1 := fun o => by
      rcases o with _ | p
      · exact Or.inl rfl
      by_cases h₁ : p = x.start
      · exact Or.inr (Or.inl (by rw [h₁]))
      by_cases h₂ : p = x.finish
      · exact Or.inr (Or.inr (Or.inl (by rw [h₂])))
      exact Or.inr (Or.inr (Or.inr ⟨⟨p, h₁, h₂⟩, rfl⟩))
    have hk : ∀ p : {p // p ≠ x.start ∧ p ≠ x.finish},
        loopKey y.start y.finish ((some p.1).map (c.equiv v)) = 3 + (c.equiv v p.1).1 := fun p => by
      obtain ⟨h₁, h₂⟩ := mem_otherFields.mp (hO c p)
      simp [loopKey, h₁, h₂]
    have hσ : ∀ p q : {p // p ≠ x.start ∧ p ≠ x.finish},
        σ ⟨x, c⟩ p < σ ⟨x, c⟩ q ↔ (c.equiv v p.1).1 < (c.equiv v q.1).1 := fun p q => by
      rw [Fin.lt_def, ← Fin.lt_def (a := c.equiv v p.1)]
      exact idxOf_lt_idxOf_iff ((List.pairwise_lt_finRange _).filter _) (hO c p) (hO c q)
    have hka : loopKey y.start y.finish ((some x.start).map (c.equiv v)) = 0 := by
      simp [loopKey, c.map_start]
    have hkb : loopKey y.start y.finish ((some x.finish).map (c.equiv v)) = 1 := by
      simp [loopKey, c.map_finish, hyne]
    have hp₁ : ∀ p : {p // p ≠ x.start ∧ p ≠ x.finish}, p.1 ≠ x.start := fun p => p.2.1
    have hp₂ : ∀ p : {p // p ≠ x.start ∧ p ≠ x.finish}, p.1 ≠ x.finish := fun p => p.2.2
    intro o _ o' _
    rcases key o with rfl | rfl | rfl | ⟨p, rfl⟩ <;>
      rcases key o' with rfl | rfl | rfl | ⟨q, rfl⟩ <;>
      simp only [hk, hka, hkb] <;>
      simp [loopKey, hne, hp₁, hp₂, hσ] <;>
      omega

end BVBFV
