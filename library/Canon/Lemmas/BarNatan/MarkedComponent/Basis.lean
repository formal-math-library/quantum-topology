/-
A basis of the morphisms of Cob³/l by means of the component of a marked circle.
-/
import Canon.Lemmas.BarNatan.MarkedComponent.Beside

/-!
# A basis of the morphisms of `Cob³/l`

Let `O` and `O'` be smoothings and mark one of the circles of the closed curve made of `O`, `O'` and
the vertical lines.  The cobordisms from `O` to `O'` in which the marked circle and some others
bound one component, every other circle bounds a disk and there is nothing else, are a basis of the
morphisms of `BarNatan.Cob3l k` from `O` to `O'` over the integers.

Every cobordism is obtained from a family of disks by tubes between components and by closed
components.  By `4Tu` a tube between two components may be replaced by tubes from them to the
component of the marked circle, and a closed component by handles on it.

## Main results

* `BarNatan.Cob3l.gatherBasis`: the basis.
-/

open CategoryTheory Finset

namespace BarNatan

variable {k : ℕ} {O O' O'' : Smoothing k}

namespace Cobordism

/-- Joining components beside a closed component. -/
theorem addClosed_join (C : Cobordism O O') (g : ℕ) (p q : Port O O') :
    (C.addClosed g).join p q = (C.join p q).addClosed g := by
  refine ext' (fun x y => ?_) (fun x => ?_) ?_
  · refine (join_rel _ p q x y).trans (join_rel C p q x y).symm
  · exact (join_genus _ p q x).trans (join_genus C p q x).symm
  · exact (join_closed _ p q).trans (congrArg (g ::ₘ ·) (join_closed C p q).symm)

/-- Joining an ungathered circle to the gathered ones. -/
theorem gather_join_of_notMem {s : Finset (BoundaryCircle O O')} {p m : Port O O'}
    (hp : circleOf p ∉ s) (hm : circleOf m ∈ s) (n : ℕ) :
    (gather s n).join p m = gather (insert (circleOf p) s) n := by
  have h1 : ∀ x, (gather s n).rel.r p x ↔ circleOf x = circleOf p := fun x => by
    rw [gather_rel]
    exact ⟨fun h => (h.resolve_right fun h => hp h.1).symm, fun h => Or.inl h.symm⟩
  have h2 : ∀ x, (gather s n).rel.r m x ↔ circleOf x ∈ s := fun x => by
    rw [gather_rel]
    exact ⟨fun h => h.elim (fun h => h ▸ hm) And.right, fun h => Or.inr ⟨hm, h⟩⟩
  refine ext' (fun x y => ?_) (fun x => ?_) (join_closed _ _ _)
  · rw [join_rel, h1, h1, h2, h2, gather_rel, gather_rel, mem_insert, mem_insert]
    tauto
  · have hpm : circleOf m ≠ circleOf p := fun h => hp (h ▸ hm)
    simp only [join_genus, h1, h2, gather_genus, mem_insert, if_neg hp, if_pos hm, if_neg hpm,
      zero_add]
    split_ifs <;> first | rfl | tauto

/-- A tube between gathered circles is a handle. -/
theorem gather_join_of_mem {s : Finset (BoundaryCircle O O')} {p m : Port O O'}
    (hp : circleOf p ∈ s) (hm : circleOf m ∈ s) (n : ℕ) :
    (gather s n).join p m = gather s (n + 1) := by
  have h1 : ∀ (p : Port O O'), circleOf p ∈ s → ∀ x, (gather s n).rel.r p x ↔ circleOf x ∈ s :=
    fun p hp x => by
      rw [gather_rel]
      exact ⟨fun h => h.elim (fun h => h ▸ hp) And.right, fun h => Or.inr ⟨hp, h⟩⟩
  refine ext' (fun x y => ?_) (fun x => ?_) (join_closed _ _ _)
  · rw [join_rel, h1 p hp, h1 p hp, h1 m hm, h1 m hm, gather_rel, gather_rel]
    tauto
  · simp only [join_genus, h1 p hp, h1 m hm, gather_genus, if_pos hp, if_pos hm, or_self]
    split_ifs <;> rfl

/-- Joining components above a tube of `4Tu`. -/
theorem tube_comp_join (D : Cobordism (O.addLoops 4) O') (a b : Fin 4) (p q : Port O O') :
    ((tube O a b).comp D).join p q = (tube O a b).comp (D.join (oldPort 4 p) (oldPort 4 q)) := by
  have h : ∀ p : Port O O', ((tube O a b).glue D).r (upPort O (oldPort 4 p))
      (keepPort (O.addLoops 4) p) := by
    rintro (i | l | l)
    · exact ((tube O a b).glue D).refl _
    · exact (tube O a b).glue_lowPort D (p := Sum.inr (Sum.inr (O.oldLoop 4 l)))
        (q := Sum.inr (Sum.inl l)) rfl
    · exact ((tube O a b).glue D).refl _
  exact (comp_join _ _ (h p) (h q)).symm

/-! ### Every cobordism is made of disks by tubes -/

/-- The cobordism `C` with the circle through `x` cut off, which then bounds a disk. -/
def cutOff (C : Cobordism O O') (x : Port O O') : Cobordism O O' where
  rel :=
    { r := fun y z => C.rel.r y z ∧ (circleOf x = circleOf y ↔ circleOf x = circleOf z)
      iseqv :=
        { refl := fun y => ⟨C.rel.refl y, Iff.rfl⟩
          symm := fun h => ⟨C.rel.symm h.1, h.2.symm⟩
          trans := fun h h' => ⟨C.rel.trans h.1 h'.1, h.2.trans h'.2⟩ } }
  decRel := fun y z => inferInstanceAs (Decidable (_ ∧ _))
  rel_pair := fun i => ⟨C.rel_pair i, by rw [circleOf_pair]⟩
  rel_pair' := fun i => ⟨C.rel_pair' i, by rw [circleOf_pair']⟩
  genus := fun y => if circleOf x = circleOf y then 0 else C.genus y
  genus_congr := fun y z h => by rw [if_congr h.2 rfl (C.genus_congr y z h.1)]
  closed := C.closed

/-- The cobordism `C` with one handle less on the component through `x`. -/
def cutHandle (C : Cobordism O O') (x : Port O O') : Cobordism O O' where
  __ := C
  genus := fun y => C.genus y - if C.rel.r x y then 1 else 0
  genus_congr := fun y z h => by
    have h' : C.rel.r x y ↔ C.rel.r x z :=
      ⟨fun h' => C.rel.trans h' h, fun h' => C.rel.trans h' (C.rel.symm h)⟩
    rw [C.genus_congr y z h, if_congr h' rfl rfl]

/-- Putting a cut circle back by a tube. -/
theorem cutOff_join (C : Cobordism O O') {x y : Port O O'} (h : C.rel.r x y)
    (hxy : circleOf x ≠ circleOf y) : (C.cutOff x).join x y = C := by
  have hsame : ∀ {y z : Port O O'}, circleOf y = circleOf z → C.rel.r y z := fun h =>
    C.rel_of_circleOf_eq h
  have h1 : ∀ z, (C.cutOff x).rel.r x z ↔ circleOf x = circleOf z := fun z =>
    ⟨fun h => h.2.1 rfl, fun h => ⟨hsame h, fun _ => h, fun _ => rfl⟩⟩
  have h2 : ∀ z, (C.cutOff x).rel.r y z ↔ C.rel.r x z ∧ circleOf x ≠ circleOf z := fun z =>
    ⟨fun h' => ⟨C.rel.trans h h'.1, fun h'' => hxy (h'.2.2 h'')⟩,
      fun h' => ⟨C.rel.trans (C.rel.symm h) h'.1, iff_of_false hxy h'.2⟩⟩
  have h3 : ∀ z, circleOf x = circleOf z ∨ C.rel.r x z ∧ circleOf x ≠ circleOf z ↔ C.rel.r x z :=
    fun z => ⟨fun h => h.elim hsame And.left, fun h => (em _).imp_right fun h' => ⟨h, h'⟩⟩
  refine ext' (fun z w => ?_) (fun z => ?_) (join_closed _ _ _)
  · rw [join_rel, h1, h1, h2, h2, h3, h3]
    constructor
    · exact fun h => h.elim And.left fun h => C.rel.trans (C.rel.symm h.1) h.2
    · intro hzw
      by_cases hz : C.rel.r x z
      · exact Or.inr ⟨hz, C.rel.trans hz hzw⟩
      · exact Or.inl ⟨hzw, iff_of_false (fun h => hz (hsame h))
          fun h => hz (C.rel.trans (hsame h) (C.rel.symm hzw))⟩
  · simp only [join_genus, h1, h2, h3, if_neg hxy]
    change (if C.rel.r x z then (if circleOf x = circleOf x then 0 else C.genus x) +
      (if circleOf x = circleOf y then 0 else C.genus y) else
        if circleOf x = circleOf z then 0 else C.genus z) = C.genus z
    rw [if_pos rfl, if_neg hxy, zero_add]
    split_ifs with hz hxz
    · exact C.genus_congr y z (C.rel.trans (C.rel.symm h) hz)
    · exact absurd (hsame hxz) hz
    · rfl

/-- Putting a handle back. -/
theorem cutHandle_join (C : Cobordism O O') {x : Port O O'} (h : C.genus x ≠ 0) :
    (C.cutHandle x).join x x = C := by
  have hrel : ∀ y z, (C.cutHandle x).rel.r y z ↔ C.rel.r y z := fun _ _ => Iff.rfl
  refine ext' (fun z w => ?_) (fun z => ?_) (join_closed _ _ _)
  · rw [join_rel, hrel, hrel, hrel, or_self, or_self]
    exact ⟨fun h => h.elim id fun h => C.rel.trans (C.rel.symm h.1) h.2, Or.inl⟩
  · simp only [join_genus, hrel, or_self, if_pos (C.rel.refl x)]
    change (if C.rel.r x z then C.genus x - (if C.rel.r x x then 1 else 0) + 1 else
      C.genus z - if C.rel.r x z then 1 else 0) = C.genus z
    rw [if_pos (C.rel.refl x)]
    split_ifs with hz
    · rw [← C.genus_congr x z hz]
      omega
    · rfl

end Cobordism

namespace Cob3l

/-- Joining the components of two ports is defined on the morphisms. -/
theorem exists_join (p q : Port O O') :
    ∃ J : (Cob3l.of O ⟶ Cob3l.of O') →+ (Cob3l.of O ⟶ Cob3l.of O'),
      ∀ C, J (Cob3l.homMk C) = Cob3l.homMk (C.join p q) := by
  refine RespectsFourTube.exists_addMonoidHom ⟨fun C hC => ?_, fun C => ?_, fun D => ?_⟩
  · exact homMk_eq_zero_of_sphere _ ((C.join_closed p q).symm ▸ hC)
  · rw [Cobordism.addClosed_join, homMk_addClosed_one]
  · simp only [Cobordism.tube_comp_join]
    exact homMk_fourTu _

/-- A further closed component is defined on the morphisms. -/
theorem exists_addClosed (O O' : Smoothing k) (g : ℕ) :
    ∃ A : (Cob3l.of O ⟶ Cob3l.of O') →+ (Cob3l.of O ⟶ Cob3l.of O'),
      ∀ C, A (Cob3l.homMk C) = Cob3l.homMk (C.addClosed g) := by
  refine RespectsFourTube.exists_addMonoidHom ⟨fun C hC => ?_, fun C => ?_, fun D => ?_⟩
  · exact homMk_eq_zero_of_sphere _ (Multiset.mem_cons_of_mem hC)
  · have h : (C.addClosed 1).addClosed g = (C.addClosed g).addClosed 1 :=
      Cobordism.ext' (fun _ _ => Iff.rfl) (fun _ => rfl) (Multiset.cons_swap g 1 C.closed)
    rw [h, homMk_addClosed_one]
  · simp only [← Cobordism.comp_addClosed]
    exact homMk_fourTu _

/-! ### The basis -/

/-- The combinations of the cobordisms in which the circle `m` and some others bound one component,
every other circle bounds a disk and there is nothing else. -/
noncomputable def gathered (m : BoundaryCircle O O') : Submodule ℤ (Cob3l.of O ⟶ Cob3l.of O') :=
  Submodule.span ℤ (Set.range fun p : {s : Finset (BoundaryCircle O O') // m ∉ s} × ℕ =>
    Cob3l.homMk (Cobordism.gather (insert m p.1.1) p.2))

variable {m : BoundaryCircle O O'}

/-- The generators. -/
theorem homMk_gather_mem {s : Finset (BoundaryCircle O O')} (hm : m ∈ s) (n : ℕ) :
    Cob3l.homMk (Cobordism.gather s n) ∈ gathered m :=
  Submodule.subset_span ⟨(⟨s.erase m, notMem_erase m s⟩, n),
    congrArg (fun t => Cob3l.homMk (Cobordism.gather t n)) (insert_erase hm)⟩

/-- An additive map that keeps the generators keeps their combinations. -/
theorem map_mem_gathered (J : (Cob3l.of O ⟶ Cob3l.of O') →+ (Cob3l.of O ⟶ Cob3l.of O'))
    (h : ∀ s n, m ∈ s → J (Cob3l.homMk (Cobordism.gather s n)) ∈ gathered m)
    {f : Cob3l.of O ⟶ Cob3l.of O'} (hf : f ∈ gathered m) : J f ∈ gathered m := by
  have hle : gathered m ≤ (gathered m).comap J.toIntLinearMap := Submodule.span_le.2 <| by
    rintro _ ⟨p, rfl⟩
    exact h _ _ (mem_insert_self m _)
  exact hle hf

/-- Tubes between components keep the combinations. -/
theorem homMk_join_mem {C : Cobordism O O'} (hC : Cob3l.homMk C ∈ gathered m) (p q : Port O O') :
    Cob3l.homMk (C.join p q) ∈ gathered m := by
  obtain ⟨J, hJ⟩ := exists_join p q
  rw [← hJ]
  refine map_mem_gathered J (fun s n hm => ?_) hC
  have hout : Cobordism.circleOf m.out ∈ s := by
    rwa [show Cobordism.circleOf m.out = m from Quotient.out_eq m]
  have key : ∀ p, Cob3l.homMk ((Cobordism.gather s n).join p m.out) ∈ gathered m := fun p => by
    by_cases hp : Cobordism.circleOf p ∈ s
    · rw [Cobordism.gather_join_of_mem hp hout]
      exact homMk_gather_mem hm _
    · rw [Cobordism.gather_join_of_notMem hp hout]
      exact homMk_gather_mem (mem_insert_of_mem hm) _
  rw [hJ, eq_sub_of_add_eq (homMk_join (Cobordism.gather s n) p q m.out m.out)]
  exact sub_mem (add_mem (key p) (key q)) (key _)

/-- A closed component may be replaced by handles on the component of the gathered circles. -/
theorem homMk_gather_addClosed_succ {s : Finset (BoundaryCircle O O')} (hm : m ∈ s) (n g : ℕ) :
    Cob3l.homMk ((Cobordism.gather s n).addClosed (g + 1)) +
        Cob3l.homMk ((Cobordism.gather s (n + 1)).addClosed g) =
      Cob3l.homMk (Cobordism.gather s (n + g)) + Cob3l.homMk (Cobordism.gather s (n + g)) := by
  have hout : Cobordism.circleOf m.out ∈ s := by
    rwa [show Cobordism.circleOf m.out = m from Quotient.out_eq m]
  have h := congrArg (Cob3l.homMk (Cobordism.disksOn O fun _ => 0) ≫ ·)
    (homMk_join ((Cobordism.gather s n).beside g) (Cobordism.newPort O O' 0)
      (Cobordism.newPort O O' 0) (Cobordism.oldPort 1 m.out) (Cobordism.oldPort 1 m.out))
  simp only [Preadditive.comp_add, homMk_comp, Cobordism.beside_join_new,
    Cobordism.beside_join_old, Cobordism.gather_beside_join hout, Cobordism.disksOn_comp_beside,
    Cobordism.disksOn_comp_perforated, Cobordism.gather_join_of_mem hout hout] at h
  exact h

/-- Closed components keep the combinations. -/
theorem homMk_addClosed_mem {C : Cobordism O O'} (hC : Cob3l.homMk C ∈ gathered m) (g : ℕ) :
    Cob3l.homMk (C.addClosed g) ∈ gathered m := by
  have key : ∀ (s : Finset (BoundaryCircle O O')), m ∈ s → ∀ g n,
      Cob3l.homMk ((Cobordism.gather s n).addClosed g) ∈ gathered m := fun s hm g => by
    induction g with
    | zero =>
      intro n
      rw [homMk_addClosed_zero]
      exact zero_mem _
    | succ g ih =>
      intro n
      rw [eq_sub_of_add_eq (homMk_gather_addClosed_succ hm n g)]
      exact sub_mem (add_mem (homMk_gather_mem hm _) (homMk_gather_mem hm _)) (ih _)
  obtain ⟨A, hA⟩ := exists_addClosed O O' g
  rw [← hA]
  exact map_mem_gathered A (fun s n hm => hA _ ▸ key s hm g n) hC

/-- **The cobordisms in which a marked circle and some others bound one component span the
morphisms.** -/
theorem gathered_eq_top (m : BoundaryCircle O O') : gathered m = ⊤ := by
  have hopen : ∀ (N : ℕ) (C : Cobordism O O'), C.closed = 0 →
      ∑ x, C.genus x + #{p : Port O O' × Port O O' | C.rel.r p.1 p.2} = N →
      Cob3l.homMk C ∈ gathered m := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro C hC hN
      by_cases h1 : ∃ x y, C.rel.r x y ∧ Cobordism.circleOf x ≠ Cobordism.circleOf y
      · obtain ⟨x, y, hxy, hne⟩ := h1
        rw [← C.cutOff_join hxy hne]
        refine homMk_join_mem (ih _ ?_ (C.cutOff x) hC rfl) x y
        rw [← hN]
        refine add_lt_add_of_le_of_lt (sum_le_sum fun z _ => ?_) (card_lt_card ?_)
        · change (if _ then 0 else _) ≤ _
          split_ifs
          exacts [Nat.zero_le _, le_rfl]
        · refine ssubset_iff_of_subset (fun p hp => ?_) |>.2 ⟨(x, y), ?_, fun h => ?_⟩
          · exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hp).2.1⟩
          · exact mem_filter.2 ⟨mem_univ _, hxy⟩
          · exact hne ((mem_filter.1 h).2.2.1 rfl)
      · by_cases h2 : ∃ x, C.genus x ≠ 0
        · obtain ⟨x, hx⟩ := h2
          rw [← C.cutHandle_join hx]
          refine homMk_join_mem (ih _ ?_ (C.cutHandle x) hC rfl) x x
          rw [← hN]
          refine add_lt_add_of_lt_of_le (sum_lt_sum (fun z _ => Nat.sub_le _ _)
            ⟨x, mem_univ x, ?_⟩) le_rfl
          change C.genus x - (if C.rel.r x x then 1 else 0) < C.genus x
          rw [if_pos (C.rel.refl x)]
          omega
        · have hCm : C = Cobordism.gather {m} 0 := by
            refine Cobordism.ext' (fun x y => ?_) (fun x => ?_) hC
            · rw [Cobordism.gather_rel, mem_singleton, mem_singleton]
              constructor
              · exact fun h => Or.inl (not_not.1 fun hne => h1 ⟨x, y, h, hne⟩)
              · exact fun h => C.rel_of_circleOf_eq (h.elim id fun h => h.1.trans h.2.symm)
            · rw [Cobordism.gather_genus, ite_self]
              exact not_not.1 fun hx => h2 ⟨x, hx⟩
          rw [hCm]
          exact homMk_gather_mem (mem_singleton_self m) 0
  refine top_unique fun f _ => hom_induction (P := fun f => f ∈ gathered m) (zero_mem _)
    (fun C => ?_) (fun _ _ => add_mem) (fun _ => neg_mem) f
  have h : ∀ c : Multiset ℕ, Cob3l.homMk (C.withClosed c) ∈ gathered m := fun c => by
    induction c using Multiset.induction with
    | empty => exact hopen _ (C.withClosed 0) rfl rfl
    | cons g c ih => exact homMk_addClosed_mem ih g
  exact h C.closed

/-- **The basis of the morphisms from `O` to `O'`**: the cobordisms in which the circle `m` and some
others bound one component, every other circle bounds a disk and there is nothing else. -/
noncomputable def gatherBasis (m : BoundaryCircle O O') :
    Module.Basis ({s : Finset (BoundaryCircle O O') // m ∉ s} × ℕ) ℤ (Cob3l.of O ⟶ Cob3l.of O') :=
  Module.Basis.mk (linearIndependent_gather m) (gathered_eq_top m).ge

/-- The members of the basis. -/
theorem gatherBasis_apply (m : BoundaryCircle O O')
    (p : {s : Finset (BoundaryCircle O O') // m ∉ s} × ℕ) :
    gatherBasis m p = Cob3l.homMk (Cobordism.gather (insert m p.1.1) p.2) :=
  Module.Basis.mk_apply _ _ p

end Cob3l

end BarNatan
