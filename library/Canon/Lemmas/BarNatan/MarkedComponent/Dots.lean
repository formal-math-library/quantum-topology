/-
Dots on cobordisms by means of tubes to the component of a marked circle.
-/
import Canon.Lemmas.BarNatan.MarkedComponent.Basis

/-!
# Dots by means of a marked component

Mark one of the circles of the boundary curve of the cobordisms from `O` to `O'`.  A dot on another
component stands for a tube from this component to that of the marked circle, minus a handle on the
component of the marked circle.  The families of disks with at most one dot each, none on the disk
of the marked circle, and with handles on this disk, are a basis of the morphisms of
`BarNatan.Cob3l k` from `O` to `O'` over the integers.

## Main definitions and results

* `BarNatan.Cob3l.tube p q`: the product with a tube between the components of two points.
* `BarNatan.Cob3l.dot m p`: a dot on the component of the point `p`.
* `BarNatan.Cob3l.dotted m s n`: disks with dots on the circles in `s`, and `n` handles on the disk
  of the marked circle.
* `BarNatan.Cob3l.dot_comp_dotted`, `BarNatan.Cob3l.dotted_comp_dot`: one dot more.
* `BarNatan.Cob3l.dottedBasis`: the basis.
-/

open CategoryTheory Finset

namespace BarNatan

variable {k : ℕ} {O O' : Smoothing k}

namespace Cobordism

/-- A point of the bottom, that is a boundary point or a loop, as a port. -/
def atBottom (O O' : Smoothing k) : Fin k ⊕ O.Loop → Port O O' := Sum.map id Sum.inl

/-- A point of the top, that is a boundary point or a loop, as a port. -/
def atTop (O O' : Smoothing k) : Fin k ⊕ O'.Loop → Port O O' := Sum.map id Sum.inr

/-- A product with a tube below a cobordism. -/
theorem join_id_comp (C : Cobordism O O') (p q : Fin k ⊕ O.Loop) :
    ((Cobordism.id O).join (atBottom O O p) (atBottom O O q)).comp C =
      C.join (atBottom O O' p) (atBottom O O' q) := by
  have h : ∀ p, ((Cobordism.id O).glue C).r (lowPort O' (atBottom O O p))
      (keepPort O (atBottom O O' p)) := by
    rintro (i | l) <;> exact ((Cobordism.id O).glue C).refl _
  rw [join_comp _ C (h p) (h q), id_comp]

/-- A product with a tube above a cobordism. -/
theorem comp_join_id (C : Cobordism O O') (p q : Fin k ⊕ O'.Loop) :
    C.comp ((Cobordism.id O').join (atBottom O' O' p) (atBottom O' O' q)) =
      C.join (atTop O O' p) (atTop O O' q) := by
  have h : ∀ p, (C.glue (Cobordism.id O')).r (upPort O (atBottom O' O' p))
      (keepPort O' (atTop O O' p)) := by
    rintro (i | l)
    · exact (C.glue (Cobordism.id O')).refl _
    · exact C.glue_upPort (Cobordism.id O') (p := Sum.inr (Sum.inl l))
        (q := Sum.inr (Sum.inr l)) rfl
  rw [comp_join C _ (h p) (h q), comp_id]

end Cobordism

namespace Cob3l

open Cobordism

/-- The product over `O` with a tube between the components of two points, or with a handle if they
lie on one component. -/
noncomputable def tube (p q : Fin k ⊕ O.Loop) : Cob3l.of O ⟶ Cob3l.of O :=
  Cob3l.homMk ((Cobordism.id O).join (atBottom O O p) (atBottom O O q))

/-- A dot on the component of the point `p`: a tube to the component of the point `m`, minus a
handle on this component. -/
noncomputable def dot (m p : Fin k ⊕ O.Loop) : Cob3l.of O ⟶ Cob3l.of O := tube p m - tube m m

/-- The relation `4Tu` for tubes in a product. -/
theorem tube_add_tube (p q r s : Fin k ⊕ O.Loop) : tube p q + tube r s = tube p r + tube q s :=
  homMk_join _ _ _ _ _

/-- **A tube in terms of dots**: the dot on one component, the dot on the other one, and a handle on
the marked component. -/
theorem tube_eq (m p q : Fin k ⊕ O.Loop) : tube p q = dot m p + dot m q + tube m m := by
  rw [eq_sub_of_add_eq (tube_add_tube p q m m), dot, dot]
  abel

/-- The disks with dots on the circles in `s` and `n` handles on the disk of the circle `m`. -/
noncomputable def dotted (m : BoundaryCircle O O') (s : Finset (BoundaryCircle O O')) (n : ℕ) :
    Cob3l.of O ⟶ Cob3l.of O' :=
  ∑ t ∈ s.powerset, (-1 : ℤ) ^ #(s \ t) • Cob3l.homMk (gather (insert m t) (n + #(s \ t)))

/-- The disks without dots. -/
theorem dotted_empty (m : BoundaryCircle O O') (n : ℕ) :
    dotted m ∅ n = Cob3l.homMk (gather {m} n) := by
  simp [dotted]

/-- One more dot, by tubes and handles. -/
theorem dotted_insert {m p : Port O O'} {s : Finset (BoundaryCircle O O')} (hp : circleOf p ∉ s)
    (hpm : circleOf p ≠ circleOf m) (n : ℕ)
    {J J' : (Cob3l.of O ⟶ Cob3l.of O') →+ (Cob3l.of O ⟶ Cob3l.of O')}
    (hJ : ∀ C, J (Cob3l.homMk C) = Cob3l.homMk (C.join p m))
    (hJ' : ∀ C, J' (Cob3l.homMk C) = Cob3l.homMk (C.join m m)) :
    J (dotted (circleOf m) s n) - J' (dotted (circleOf m) s n) =
      dotted (circleOf m) (insert (circleOf p) s) n := by
  rw [dotted, dotted, map_sum, map_sum, sum_powerset_insert hp, add_comm, sub_eq_add_neg,
    ← sum_neg_distrib]
  refine congrArg₂ (· + ·) (sum_congr rfl fun t ht => ?_) (sum_congr rfl fun t ht => ?_)
  · have hpt : circleOf p ∉ insert (circleOf m) t := fun h =>
      (mem_insert.1 h).elim hpm fun h => hp (mem_powerset.1 ht h)
    rw [map_zsmul, hJ, gather_join_of_notMem hpt (mem_insert_self _ _), Finset.insert_comm,
      insert_sdiff_insert, sdiff_insert_of_notMem hp]
  · have hpt : circleOf p ∉ t := fun h => hp (mem_powerset.1 ht h)
    rw [map_zsmul, hJ', gather_join_of_mem (mem_insert_self _ _) (mem_insert_self _ _),
      insert_sdiff_of_notMem _ hpt, card_insert_of_notMem fun h => hp (mem_sdiff.1 h).1, pow_succ,
      mul_neg_one, neg_smul, add_assoc]

/-- One more handle. -/
theorem dotted_succ (m : Port O O') (s : Finset (BoundaryCircle O O')) (n : ℕ)
    {J : (Cob3l.of O ⟶ Cob3l.of O') →+ (Cob3l.of O ⟶ Cob3l.of O')}
    (hJ : ∀ C, J (Cob3l.homMk C) = Cob3l.homMk (C.join m m)) :
    J (dotted (circleOf m) s n) = dotted (circleOf m) s (n + 1) := by
  rw [dotted, dotted, map_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [map_zsmul, hJ, gather_join_of_mem (mem_insert_self _ _) (mem_insert_self _ _), add_right_comm]

/-- A product with a tube below a cobordism. -/
theorem tube_comp (p q : Fin k ⊕ O.Loop) (C : Cobordism O O') :
    tube p q ≫ Cob3l.homMk C = Cob3l.homMk (C.join (atBottom O O' p) (atBottom O O' q)) := by
  rw [tube, homMk_comp, join_id_comp]

/-- A product with a tube above a cobordism. -/
theorem comp_tube (C : Cobordism O O') (p q : Fin k ⊕ O'.Loop) :
    Cob3l.homMk C ≫ tube p q = Cob3l.homMk (C.join (atTop O O' p) (atTop O O' q)) := by
  rw [tube, homMk_comp, comp_join_id]

/-- **A dot below the dotted disks.** -/
theorem dot_comp_dotted {m p : Fin k ⊕ O.Loop} {s : Finset (BoundaryCircle O O')}
    (hp : circleOf (atBottom O O' p) ∉ s)
    (hpm : circleOf (atBottom O O' p) ≠ circleOf (atBottom O O' m)) (n : ℕ) :
    dot m p ≫ dotted (circleOf (atBottom O O' m)) s n =
      dotted (circleOf (atBottom O O' m)) (insert (circleOf (atBottom O O' p)) s) n := by
  rw [dot, Preadditive.sub_comp]
  exact dotted_insert hp hpm n (J := Preadditive.leftComp (Cob3l.of O') (tube p m))
    (J' := Preadditive.leftComp (Cob3l.of O') (tube m m)) (tube_comp p m) (tube_comp m m)

/-- **A dot above the dotted disks.** -/
theorem dotted_comp_dot {m p : Fin k ⊕ O'.Loop} {s : Finset (BoundaryCircle O O')}
    (hp : circleOf (atTop O O' p) ∉ s)
    (hpm : circleOf (atTop O O' p) ≠ circleOf (atTop O O' m)) (n : ℕ) :
    dotted (circleOf (atTop O O' m)) s n ≫ dot m p =
      dotted (circleOf (atTop O O' m)) (insert (circleOf (atTop O O' p)) s) n := by
  rw [dot, Preadditive.comp_sub]
  exact dotted_insert hp hpm n (J := Preadditive.rightComp (Cob3l.of O) (tube p m))
    (J' := Preadditive.rightComp (Cob3l.of O) (tube m m)) (fun C => comp_tube C p m)
    fun C => comp_tube C m m

/-- A handle below the dotted disks. -/
theorem handle_comp_dotted (m : Fin k ⊕ O.Loop) (s : Finset (BoundaryCircle O O')) (n : ℕ) :
    tube m m ≫ dotted (circleOf (atBottom O O' m)) s n =
      dotted (circleOf (atBottom O O' m)) s (n + 1) :=
  dotted_succ _ s n (J := Preadditive.leftComp (Cob3l.of O') (tube m m)) (tube_comp m m)

/-- A handle above the dotted disks. -/
theorem dotted_comp_handle (m : Fin k ⊕ O'.Loop) (s : Finset (BoundaryCircle O O')) (n : ℕ) :
    dotted (circleOf (atTop O O' m)) s n ≫ tube m m =
      dotted (circleOf (atTop O O' m)) s (n + 1) :=
  dotted_succ _ s n (J := Preadditive.rightComp (Cob3l.of O) (tube m m)) fun C => comp_tube C m m

/-! ### The basis -/

/-- The dotted disks are linearly independent. -/
theorem linearIndependent_dotted (m : BoundaryCircle O O') :
    LinearIndependent ℤ fun p : {s : Finset (BoundaryCircle O O') // m ∉ s} × ℕ =>
      dotted m p.1.1 p.2 := by
  refine linearIndependent_of_closeValue m (dotted m) fun φ hφ s t n hs ht => ?_
  have hv : ∀ u ∈ s.powerset, φ t ((-1 : ℤ) ^ #(s \ u) •
      Cob3l.homMk (gather (insert m u) (n + #(s \ u)))) = (-1 : ℤ) ^ #(s \ u) •
        if t ⊆ u then Polynomial.X ^ (n + #(s \ u) + #(u \ t)) else 0 := fun u hu => by
    rw [map_zsmul, hφ, closeValue_gather (fun h => hs (mem_powerset.1 hu h)) ht]
  rw [dotted, map_sum, sum_congr rfl hv]
  by_cases hst : s = t
  · subst hst
    refine Or.inr ?_
    rw [if_pos rfl, sum_eq_single s (fun u hu hus => ?_) fun h => absurd (mem_powerset_self s) h]
    · simp
    · rw [if_neg fun h => hus (subset_antisymm (mem_powerset.1 hu) h), smul_zero]
  · by_cases h : t ⊆ s
    · exact Or.inl ⟨h, hst⟩
    · refine Or.inr ?_
      rw [if_neg hst]
      exact sum_eq_zero fun u hu => by
        rw [if_neg fun h' => h (h'.trans (mem_powerset.1 hu)), smul_zero]

/-- The dotted disks span the morphisms. -/
theorem span_dotted (m : BoundaryCircle O O') :
    Submodule.span ℤ (Set.range fun p : {s : Finset (BoundaryCircle O O') // m ∉ s} × ℕ =>
      dotted m p.1.1 p.2) = ⊤ := by
  set W := Submodule.span ℤ (Set.range fun p : {s : Finset (BoundaryCircle O O') // m ∉ s} × ℕ =>
      dotted m p.1.1 p.2)
  have key : ∀ s : Finset (BoundaryCircle O O'), m ∉ s → ∀ n,
      Cob3l.homMk (gather (insert m s) n) ∈ W := fun s => by
    induction s using Finset.strongInduction with
    | H s ih =>
      intro hs n
      have h : dotted m s n ∈ W := Submodule.subset_span ⟨(⟨s, hs⟩, n), rfl⟩
      have h0 : #(s \ s) = 0 := by rw [sdiff_self]; rfl
      rw [dotted, ← add_sum_erase _ _ (mem_powerset_self s), h0, pow_zero, one_smul] at h
      refine (Submodule.add_mem_iff_left W (sum_mem fun t ht => W.smul_mem _ ?_)).1 h
      obtain ⟨hts, ht⟩ := mem_erase.1 ht
      exact ih t (ssubset_of_subset_of_ne (mem_powerset.1 ht) hts)
        (fun h => hs (mem_powerset.1 ht h)) _
  refine top_unique ((gathered_eq_top m).ge.trans (Submodule.span_le.2 ?_))
  rintro _ ⟨p, rfl⟩
  exact key p.1.1 p.1.2 p.2

/-- **The basis of dotted disks**: families of disks with at most one dot each, none on the disk of
the circle `m`, and with handles on this disk. -/
noncomputable def dottedBasis (m : BoundaryCircle O O') :
    Module.Basis ({s : Finset (BoundaryCircle O O') // m ∉ s} × ℕ) ℤ (Cob3l.of O ⟶ Cob3l.of O') :=
  Module.Basis.mk (linearIndependent_dotted m) (span_dotted m).ge

/-- The members of the basis. -/
theorem dottedBasis_apply (m : BoundaryCircle O O')
    (p : {s : Finset (BoundaryCircle O O') // m ∉ s} × ℕ) :
    dottedBasis m p = dotted m p.1.1 p.2 :=
  Module.Basis.mk_apply _ _ p

end Cob3l

end BarNatan
