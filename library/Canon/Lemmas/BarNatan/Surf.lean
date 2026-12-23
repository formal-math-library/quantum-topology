/-
Cobordisms between collections of circles, given by labelled loops.
-/
import Canon.Lemmas.BarNatan.CompId
import Canon.Lemmas.BarNatan.PlanarTube
import Mathlib.Tactic.LinearCombination

/-!
# Surfaces between collections of circles

A cobordism between two smoothings without boundary points is described by a labelling of the
loops of its two ends, two loops having the same label when they bound one component, by a
genus for every label and by the genera of the components without boundary:
`BarNatan.Cobordism.surf`.  The composite of two cobordisms so described is computed by
`BarNatan.Cobordism.surf_comp` from maps `μ` and `ν` of the two sets of labels to the labels of
the composite; the number `1 - genus` of a component of the composite is the sum of these
numbers of its pieces, less the number of middle loops on it.
-/

namespace BarNatan

open Finset

namespace Cobordism

variable {O O' O'' : Smoothing 0} {L M Q : Type}

/-- A labelling of the loops of the two ends as a labelling of the ports. -/
def loopLabel (f : O.Loop ⊕ O'.Loop → L) : Port O O' → L := Sum.elim (fun i => i.elim0) f

section

variable [DecidableEq L] [DecidableEq M] [DecidableEq Q]

/-- The cobordism in which two loops bound one component when they have the same label, the
component of the label `a` having genus `γ a`, with further components without boundary of the
genera `cl`. -/
def surf (f : O.Loop ⊕ O'.Loop → L) (γ : L → ℕ) (cl : Multiset ℕ) : Cobordism O O' where
  rel := Setoid.ker (loopLabel f)
  decRel := fun x y => inferInstanceAs (Decidable (loopLabel f x = loopLabel f y))
  rel_pair := fun i => i.elim0
  rel_pair' := fun i => i.elim0
  genus := fun x => γ (loopLabel f x)
  genus_congr := fun _ _ h => congrArg γ h
  closed := cl

/-- Two ports of `surf f γ cl` lie on one component when they have the same label. -/
theorem surf_rel (f : O.Loop ⊕ O'.Loop → L) (γ : L → ℕ) (cl : Multiset ℕ) (x y : Port O O') :
    (surf f γ cl).rel.r x y ↔ loopLabel f x = loopLabel f y :=
  Iff.rfl

/-- Two descriptions with the same components and the same genera give one cobordism. -/
theorem surf_ext {f : O.Loop ⊕ O'.Loop → L} {g : O.Loop ⊕ O'.Loop → M} {γ : L → ℕ} {δ : M → ℕ}
    {cl cl' : Multiset ℕ} (h : ∀ x y, f x = f y ↔ g x = g y) (hg : ∀ x, γ (f x) = δ (g x))
    (hc : cl = cl') : surf f γ cl = surf g δ cl' := by
  refine ext' ?_ ?_ hc
  · rintro (i | x) (j | y)
    · exact i.elim0
    · exact i.elim0
    · exact j.elim0
    · exact h x y
  · rintro (i | x)
    · exact i.elim0
    · exact hg x

/-- Every cobordism without boundary points is given by labelled loops. -/
theorem exists_eq_surf (C : Cobordism O O') :
    C = surf (fun x => C.cls (Sum.inr x)) (fun K => K.sup C.genus) C.closed := by
  refine ext' ?_ ?_ rfl
  · rintro (i | x) (j | y)
    · exact i.elim0
    · exact i.elim0
    · exact j.elim0
    · change _ ↔ C.cls (Sum.inr x) = C.cls (Sum.inr y)
      refine ⟨C.cls_eq_of_rel, fun h => ?_⟩
      rw [← mem_cls, h]
      exact (mem_cls C).2 (C.rel.refl _)
  · rintro (i | x)
    · exact i.elim0
    · exact (C.sup_genus_cls _).symm

/-- The identity cobordism, by labelled loops. -/
theorem id_eq_surf (O : Smoothing 0) :
    Cobordism.id O = surf (Sum.elim id id : O.Loop ⊕ O.Loop → O.Loop) (fun _ => 0) 0 := by
  refine ext' ?_ (fun _ => rfl) rfl
  rintro (i | x | x) (j | y | y) <;> first
    | exact i.elim0
    | exact j.elim0
    | exact ⟨fun h => Sum.inl.inj (Sum.inr.inj h),
        fun h => congrArg (fun l => (Sum.inr (Sum.inl l) : Port O O)) h⟩

/-- The sum of the weights of the components of a labelled cobordism with labels in `S`. -/
theorem sum_partWeight_surf (f : O.Loop ⊕ O'.Loop → L) (γ : L → ℕ) (cl : Multiset ℕ)
    (P : L → Prop) [DecidablePred P] (K : Finset (Port O O'))
    (hK : ∀ x, x ∈ K ↔ P (loopLabel f x)) :
    ∑ r ∈ K.image (surf f γ cl).cls, partWeight O O' (r.sup (surf f γ cl).genus) r =
      2 * ∑ a ∈ (univ.image f).filter P, (1 - (γ a : ℤ)) -
        ((univ.filter fun x => P (f x)).card : ℤ) := by
  set C := surf f γ cl
  rw [C.sum_partWeight K fun x hx y hxy =>
    (hK y).2 ((show loopLabel f x = loopLabel f y from hxy) ▸ (hK x).1 hx)]
  have hbij : ∀ F : Finset (Port O O') → ℕ → ℤ,
      ∑ r ∈ K.image C.cls, F r (r.sup C.genus) =
        ∑ a ∈ (univ.image f).filter P, F (univ.filter fun y => a = loopLabel f y) (γ a) := by
    intro F
    symm
    refine Finset.sum_bij (fun a _ => univ.filter fun y => a = loopLabel f y) ?_ ?_ ?_ ?_
    · intro a ha
      obtain ⟨ha, hP⟩ := mem_filter.1 ha
      obtain ⟨x, -, rfl⟩ := mem_image.1 ha
      exact mem_image.2 ⟨Sum.inr x, (hK _).2 hP, by ext y; simp [mem_cls, C, surf_rel]; rfl⟩
    · intro a ha b hb h
      obtain ⟨ha, hP⟩ := mem_filter.1 ha
      obtain ⟨x, -, rfl⟩ := mem_image.1 ha
      have hx : (Sum.inr x : Port O O') ∈ univ.filter fun y => f x = loopLabel f y :=
        mem_filter.2 ⟨mem_univ _, rfl⟩
      rw [h] at hx
      exact (mem_filter.1 hx).2.symm
    · intro r hr
      obtain ⟨(i | x), hx, rfl⟩ := mem_image.1 hr
      · exact i.elim0
      · refine ⟨f x, ?_, ?_⟩
        · exact mem_filter.2 ⟨mem_image_of_mem _ (mem_univ _), (hK _).1 hx⟩
        · ext y
          simp [mem_cls, C, surf_rel]
          rfl
    · intro a ha
      obtain ⟨ha, hP⟩ := mem_filter.1 ha
      obtain ⟨x, -, rfl⟩ := mem_image.1 ha
      have hc : (univ.filter fun y => f x = loopLabel f y) = C.cls (Sum.inr x) := by
        ext y; simp [mem_cls, C, surf_rel]; rfl
      rw [hc, C.sup_genus_cls]
      rfl
  have h1 : ((K.image C.cls).card : ℤ) = ∑ _a ∈ (univ.image f).filter P, (1 : ℤ) := by
    rw [← hbij fun _ _ => 1]; simp
  have h2 : ((∑ r ∈ K.image C.cls, r.sup C.genus : ℕ) : ℤ) =
      ∑ a ∈ (univ.image f).filter P, (γ a : ℤ) := by
    rw [Nat.cast_sum]; exact hbij fun _ g => (g : ℤ)
  rw [h1, h2, sum_sub_distrib]
  have h3 : (univ.filter fun l : O.Loop ⊕ O'.Loop => Sum.inr l ∈ K) =
      univ.filter fun x => P (f x) := filter_congr fun x _ => hK _
  rw [h3]
  simp
  ring

/-! ### Composition -/

end

/-- The label in the composite of a port of the stack of two labelled cobordisms. -/
def stackLabel (f : O.Loop ⊕ O'.Loop → L) (f' : O'.Loop ⊕ O''.Loop → M) (μ : L → Q)
    (ν : M → Q) : Mid O O' O'' → Q
  | Sum.inl i => i.elim0
  | Sum.inr (Sum.inl l) => μ (f (Sum.inl l))
  | Sum.inr (Sum.inr (Sum.inl y)) => μ (f (Sum.inr y))
  | Sum.inr (Sum.inr (Sum.inr l)) => ν (f' (Sum.inr l))

variable {f : O.Loop ⊕ O'.Loop → L} {γ : L → ℕ} {cl : Multiset ℕ}
  {f' : O'.Loop ⊕ O''.Loop → M} {γ' : M → ℕ} {cl' : Multiset ℕ} {μ : L → Q} {ν : M → Q}

/-- The label of a port of the lower cobordism. -/
theorem stackLabel_lowPort (p : Port O O') :
    stackLabel f f' μ ν (lowPort O'' p) = μ (loopLabel f p) := by
  rcases p with i | l | l
  · exact i.elim0
  · rfl
  · rfl

/-- The label of a port of the upper cobordism. -/
theorem stackLabel_upPort (h1 : ∀ y, μ (f (Sum.inr y)) = ν (f' (Sum.inl y)))
    (p : Port O' O'') : stackLabel f f' μ ν (upPort O p) = ν (loopLabel f' p) := by
  rcases p with i | l | l
  · exact i.elim0
  · exact h1 l
  · rfl

/-- The label in the composite of a loop of one of the two ends. -/
def compLabel (f : O.Loop ⊕ O'.Loop → L) (f' : O'.Loop ⊕ O''.Loop → M) (μ : L → Q)
    (ν : M → Q) : O.Loop ⊕ O''.Loop → Q :=
  Sum.elim (fun l => μ (f (Sum.inl l))) fun l => ν (f' (Sum.inr l))

/-- The label of a loop below is that of the first cobordism. -/
@[simp] theorem compLabel_inl (l : O.Loop) :
    compLabel f f' μ ν (Sum.inl l) = μ (f (Sum.inl l)) := rfl

/-- The label of a loop above is that of the second cobordism. -/
@[simp] theorem compLabel_inr (l : O''.Loop) :
    compLabel f f' μ ν (Sum.inr l) = ν (f' (Sum.inr l)) := rfl

/-- The label of a port of the composite. -/
theorem stackLabel_keepPort (x : Port O O'') :
    stackLabel f f' μ ν (keepPort O' x) = loopLabel (compLabel f f' μ ν) x := by
  rcases x with i | l | l
  · exact i.elim0
  · rfl
  · rfl

variable [DecidableEq L] [DecidableEq M] [DecidableEq Q]

/-- **The composite of two labelled cobordisms.**  `μ` and `ν` send the labels to labels of the
composite and agree along the middle loops; a label of the lower cobordism without middle loop
keeps a label of its own; ports of the upper cobordism with one label in the composite are
glued.  For every label `q` in use, `1 - δ q` is the sum of `1 - genus` over the labels sent to
`q`, less the number of middle loops sent to `q`. -/
theorem surf_comp (δ : Q → ℕ) (h1 : ∀ y, μ (f (Sum.inr y)) = ν (f' (Sum.inl y)))
    (hlow : ∀ u, (∃ y, f (Sum.inr y) = f u) ∨
      ((∀ u', μ (f u') = μ (f u) → f u' = f u) ∧ ∀ u', ν (f' u') ≠ μ (f u)))
    (hup : ∀ u u', ν (f' u) = ν (f' u') →
      ((surf f γ cl).glue (surf f' γ' cl')).r (upPort O (Sum.inr u)) (upPort O (Sum.inr u')))
    (hδ : ∀ q, ((∃ u, μ (f u) = q) ∨ ∃ u, ν (f' u) = q) →
      1 - (δ q : ℤ) = ∑ a ∈ (univ.image f).filter (fun a => μ a = q), (1 - (γ a : ℤ)) +
        ∑ b ∈ (univ.image f').filter (fun b => ν b = q), (1 - (γ' b : ℤ)) -
        (univ.filter fun y => μ (f (Sum.inr y)) = q).card) :
    (surf f γ cl).comp (surf f' γ' cl') = surf (compLabel f f' μ ν) δ
      (cl + cl' + ((univ.image fun y => μ (f (Sum.inr y))).filter
        fun q => ∀ x, compLabel f f' μ ν x ≠ q).val.map δ) := by
  set C := surf f γ cl with hC
  set C' := surf f' γ' cl' with hC'
  let ml := stackLabel f f' μ ν
  have hto : ∀ z, (∃ p, z = lowPort O'' p ∧ ∀ y, f (Sum.inr y) ≠ loopLabel f p) ∨
      ∃ u, (C.glue C').r z (upPort O (Sum.inr u)) := by
    have hlo : ∀ p, (∀ y, f (Sum.inr y) ≠ loopLabel f p) ∨
        ∃ u, (C.glue C').r (lowPort O'' p) (upPort O (Sum.inr u)) := by
      intro p
      by_cases h : ∃ y, f (Sum.inr y) = loopLabel f p
      · obtain ⟨y, hy⟩ := h
        exact Or.inr ⟨Sum.inl y, C.glue_lowPort C' (q := Sum.inr (Sum.inr y))
          (show loopLabel f p = loopLabel f (Sum.inr (Sum.inr y)) from hy.symm)⟩
      · exact Or.inl (not_exists.1 h)
    rintro (i | l | l | l)
    · exact i.elim0
    · rcases hlo (Sum.inr (Sum.inl l)) with h | h
      · exact Or.inl ⟨_, rfl, h⟩
      · exact Or.inr h
    · exact Or.inr ⟨Sum.inl l, (C.glue C').refl _⟩
    · exact Or.inr ⟨Sum.inr l, (C.glue C').refl _⟩
  have hml : ∀ z w, (C.glue C').r z w → ml z = ml w := by
    intro z w h
    have key : C.glue C' ≤ Setoid.ker ml := by
      refine Setoid.eqvGen_le fun a b hab => ?_
      rcases hab with ⟨p, hp, q, hq, hpq⟩ | ⟨p, hp, q, hq, hpq⟩
      · rw [eq_lowPort_of_mem_asLow hp, eq_lowPort_of_mem_asLow hq]
        change ml (lowPort O'' p) = ml (lowPort O'' q)
        simp only [ml, stackLabel_lowPort]
        exact congrArg μ hpq
      · rw [eq_upPort_of_mem_asUp hp, eq_upPort_of_mem_asUp hq]
        change ml (upPort O p) = ml (upPort O q)
        simp only [ml, stackLabel_upPort h1]
        exact congrArg ν hpq
    exact key h
  have hiff : ∀ z w, (C.glue C').r z w ↔ ml z = ml w := by
    refine fun z w => ⟨hml z w, fun h => ?_⟩
    have lonely : ∀ (p : Port O O') (u : O'.Loop ⊕ O''.Loop),
        (∀ y, f (Sum.inr y) ≠ loopLabel f p) → ν (f' u) ≠ μ (loopLabel f p) := by
      intro p u hp
      rcases p with i | p
      · exact i.elim0
      · exact ((hlow p).resolve_left fun ⟨y, hy⟩ => hp y hy).2 u
    rcases hto z with ⟨p, rfl, hp⟩ | ⟨u, hu⟩ <;> rcases hto w with ⟨q, rfl, hq⟩ | ⟨v, hv⟩
    · simp only [ml, stackLabel_lowPort] at h
      rcases p with i | p
      · exact i.elim0
      rcases q with i | q
      · exact i.elim0
      exact C.glue_lowPort C' (((hlow p).resolve_left fun ⟨y, hy⟩ => hp y hy).1 q h.symm).symm
    · refine absurd ?_ (lonely p v hp)
      have := hml _ _ hv
      simp only [ml, stackLabel_lowPort, stackLabel_upPort h1] at h this
      exact (h.trans this).symm
    · refine absurd ?_ (lonely q u hq)
      have := hml _ _ hu
      simp only [ml, stackLabel_lowPort, stackLabel_upPort h1] at h this
      exact this.symm.trans h
    · refine (C.glue C').trans hu ((C.glue C').trans (hup u v ?_) ((C.glue C').symm hv))
      have h' := (hml _ _ hu).symm.trans (h.trans (hml _ _ hv))
      simp only [ml, stackLabel_upPort h1] at h'
      exact h'
  have hgw : ∀ z, C.glueWeight C' (C.glueCls C' z) = 2 - 2 * (δ (ml z) : ℤ) -
      ((univ.filter fun x => compLabel f f' μ ν x = ml z).card : ℤ) := by
    intro z
    unfold glueWeight
    rw [hC, hC', sum_partWeight_surf f γ cl (fun a => μ a = ml z) _ (fun x => ?_),
      sum_partWeight_surf f' γ' cl' (fun b => ν b = ml z) _ (fun x => ?_)]
    rotate_left
    · simp only [mem_filter, mem_univ, true_and, mem_glueCls, ← hC, ← hC', hiff, ml,
        stackLabel_upPort h1]
      exact eq_comm
    · simp only [mem_filter, mem_univ, true_and, mem_glueCls, ← hC, ← hC', hiff, ml,
        stackLabel_lowPort]
      exact eq_comm
    have hq : (∃ u, μ (f u) = ml z) ∨ ∃ u, ν (f' u) = ml z := by
      rcases z with i | l | l | l
      · exact i.elim0
      · exact Or.inl ⟨_, rfl⟩
      · exact Or.inl ⟨_, rfl⟩
      · exact Or.inr ⟨_, rfl⟩
    have := hδ _ hq
    have e : ((univ.filter fun x => compLabel f f' μ ν x = ml z).card : ℤ) =
        (univ.filter fun l => μ (f (Sum.inl l)) = ml z).card +
          (univ.filter fun l => ν (f' (Sum.inr l)) = ml z).card := by
      rw [card_filter_sum, Nat.cast_add]
      congr! 4
    rw [card_filter_sum, card_filter_sum, e]
    simp only [← h1]
    push_cast
    linear_combination (-2 : ℤ) * this
  refine ext_of_weight ?_ ?_ ?_
  · intro x y
    rw [surf_rel, ← stackLabel_keepPort, ← stackLabel_keepPort]
    exact hiff _ _
  · intro x
    rw [weight_comp, hgw]
    unfold weight partWeight circleCount pointCount
    have hc : (surf (compLabel f f' μ ν) δ (cl + cl' +
        ((univ.image fun y => μ (f (Sum.inr y))).filter
          fun q => ∀ x, compLabel f f' μ ν x ≠ q).val.map δ)).genus x =
          δ (ml (keepPort O' x)) := congrArg δ (stackLabel_keepPort x).symm
    rw [hc]
    simp only [mem_cls, surf_rel]
    have hx : (univ.filter fun i : Fin 0 => loopLabel (compLabel f f' μ ν) x =
        loopLabel (compLabel f f' μ ν) (Sum.inl i)) = ∅ := Finset.eq_empty_of_forall_notMem
      fun i _ => i.elim0
    rw [hx]
    simp only [ml, stackLabel_keepPort, image_empty, card_empty, Nat.zero_div, Nat.cast_zero,
      zero_add, sub_zero, loopLabel, Sum.elim_inr, eq_comm]
    rfl
  · change cl + cl' + _ = cl + cl' + _
    congr 1
    refine Multiset.map_eq_map_of_bij_of_nodup _ _ (Finset.nodup _) (Finset.nodup _)
      (fun K hK => ml (Classical.choose (mem_image.1 (mem_filter.1 hK).1))) ?_ ?_ ?_ ?_
    · intro K hK
      have hz := (Classical.choose_spec (mem_image.1 (mem_filter.1 hK).1)).2
      set z := Classical.choose (mem_image.1 (mem_filter.1 hK).1)
      have hno : ∀ x, ml (keepPort O' x) ≠ ml z := fun x hx => (mem_filter.1 hK).2 x
        (hz ▸ (mem_glueCls C C').2 ((hiff _ _).2 hx.symm))
      refine mem_filter.2 ⟨?_, fun x hx => hno (Sum.inr x)
        ((stackLabel_keepPort (Sum.inr x)).trans hx)⟩
      rcases z with i | l | l | l
      · exact i.elim0
      · exact absurd rfl (hno (Sum.inr (Sum.inl l)))
      · exact mem_image_of_mem _ (mem_univ l)
      · exact absurd rfl (hno (Sum.inr (Sum.inr l)))
    · intro K hK K' hK' h
      rw [← (Classical.choose_spec (mem_image.1 (mem_filter.1 hK).1)).2,
        ← (Classical.choose_spec (mem_image.1 (mem_filter.1 hK').1)).2]
      exact (C.glueCls_eq_iff C').2 ((hiff _ _).2 h)
    · intro q hq
      rw [Finset.mem_val, mem_filter, mem_image] at hq
      obtain ⟨⟨y, -, rfl⟩, hy⟩ := hq
      set z : Mid O O' O'' := Sum.inr (Sum.inr (Sum.inl y))
      have hK : C.glueCls C' z ∈ ((univ.image (C.glueCls C')).filter
          fun K => ∀ x, keepPort O' x ∉ K).val := by
        refine mem_filter.2 ⟨mem_image_of_mem _ (mem_univ z), fun x hx => ?_⟩
        rcases x with i | x
        · exact i.elim0
        · exact hy x ((stackLabel_keepPort (Sum.inr x)).symm.trans
            ((hiff _ _).1 ((mem_glueCls C C').1 hx)).symm)
      refine ⟨_, hK, ?_⟩
      exact ((hiff _ _).1 ((C.glueCls_eq_iff C').1
        (Classical.choose_spec (mem_image.1 (mem_filter.1 hK).1)).2))
    · intro K hK
      have hz := (Classical.choose_spec (mem_image.1 (mem_filter.1 hK).1)).2
      set z := Classical.choose (mem_image.1 (mem_filter.1 hK).1)
      rw [← hz]
      have h2 := C.two_mul_glueGenus C' z
      have hnone : (univ.filter fun x => keepPort O' x ∈ C.glueCls C' z) =
          (∅ : Finset (Port O O'')) :=
        filter_eq_empty_iff.2 fun x _ hx => (mem_filter.1 hK).2 x (hz ▸ hx)
      have hzero : (univ.filter fun x => compLabel f f' μ ν x = ml z) = ∅ :=
        filter_eq_empty_iff.2 fun x _ hx => (mem_filter.1 hK).2 (Sum.inr x) (hz ▸
          (mem_glueCls C C').2 ((hiff _ _).2
            ((stackLabel_keepPort (Sum.inr x)).trans hx).symm))
      rw [hgw, hnone, hzero] at h2
      unfold circleCount pointCount at h2
      simp at h2
      omega

end Cobordism

end BarNatan
