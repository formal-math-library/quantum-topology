/-
The local relations between cobordisms without ends, in the two parts of the library.
-/
import Canon.Bridge.Proofs.BarNatan.Cobordism
import Canon.Lemmas.BarNatan.Cob3Relations
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.ClosedTorus
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.CircleRelations
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Flip
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Undotted

/-!
# The category `Cob³/l(∅)` in both forms

Reading cobordisms between smoothings without ends as multisets of components carries the
relations `S`, `T` and `4Tu` of `BarNatan.localGen` to those of `Canon.BarNatan.localRelations`,
and back.

## Main results

* `BarNatan.toUndotted`: the functor from `Cob3l 0` to `UndottedCob ℤ 0`.
* `BarNatan.toUndotted_full`, `BarNatan.toUndotted_faithful`: it is fully faithful.
-/

namespace BarNatan

open CategoryTheory
open Canon.BarNatan (ComponentData Atom amalgamate localRelations localClass glueLocal)
open Canon.BarNatan.Cobordism (flip keepIncl pictureIncl closedSurface sideBySide)

section Turning

variable {S T : Canon.BarNatan.Smoothing 0} {C : Type} [Fintype C] [DecidableEq C]

/-- Exchanging source and target, with the further circles left in the target. -/
def turnAtom : Atom S (T.addCircles C) → Atom T (S.addCircles C) :=
  Sum.elim (fun s => Sum.inr (Sum.inl (Sum.inl s)))
    (Sum.elim (Sum.elim Sum.inl fun c => Sum.inr (Sum.inl (Sum.inr c))) fun i => i.elim0)

@[simp] theorem turnAtom_turnAtom (a : Atom S (T.addCircles C)) : turnAtom (turnAtom a) = a := by
  rcases a with a | (a | a) | i
  iterate 3 rfl
  exact i.elim0

theorem turnAtom_injective :
    Function.Injective (turnAtom : Atom S (T.addCircles C) → Atom T (S.addCircles C)) :=
  Function.LeftInverse.injective turnAtom_turnAtom

/-- A cobordism with further circles in its target, turned upside down around them. -/
def turn (X : Canon.BarNatan.Cobordism S (T.addCircles C)) :
    Canon.BarNatan.Cobordism T (S.addCircles C) where
  components := X.components.map (ComponentData.map turnAtom)
  countP_eq_one a := by
    rw [Multiset.countP_map, ← Multiset.countP_eq_card_filter]
    obtain ⟨a, rfl⟩ : ∃ b, turnAtom b = a := ⟨turnAtom a, turnAtom_turnAtom a⟩
    simpa only [ComponentData.map_boundary, Finset.mem_image, turnAtom_injective.eq_iff,
      exists_eq_right] using X.countP_eq_one a
  isSurface p hp := by
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
    obtain ⟨g, hg⟩ := (Canon.BarNatan.ComponentData.isSurface_zero_iff q).1 (X.isSurface q hq)
    refine (Canon.BarNatan.ComponentData.isSurface_zero_iff _).2 ⟨g, ?_⟩
    rw [ComponentData.map_degree, ComponentData.map_boundary,
      Finset.card_image_of_injective _ turnAtom_injective]
    exact hg

theorem turn_turn (X : Canon.BarNatan.Cobordism S (T.addCircles C)) : turn (turn X) = X := by
  refine Canon.BarNatan.Cobordism.ext ?_
  show (X.components.map _).map _ = _
  rw [Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id' X.components]
  exact Multiset.map_congr rfl fun p _ => ComponentData.ext
    (by simp [Finset.image_image, Function.comp_def]) rfl rfl

theorem isUndotted_turn {X : Canon.BarNatan.Cobordism S (T.addCircles C)} (h : X.IsUndotted) :
    (turn X).IsUndotted := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
  exact h q hq

/-- Filling the further circles commutes with turning upside down. -/
theorem fill_turn (X : Canon.BarNatan.Cobordism S (T.addCircles C))
    (P : Canon.BarNatan.Cobordism (Canon.BarNatan.Smoothing.ofCircles C)
      Canon.BarNatan.Smoothing.empty) :
    (turn X).comp (sideBySide (Canon.BarNatan.Cobordism.id S) P) =
      (X.comp (sideBySide (Canon.BarNatan.Cobordism.id T) P)).flip := by
  refine Canon.BarNatan.Cobordism.ext ?_
  have hP : P.components.map (ComponentData.map (pictureIncl (S := T) (T := S))) =
      (P.components.map (ComponentData.map (pictureIncl (S := S) (T := T)))).map
        (ComponentData.map turnAtom) := by
    rw [Multiset.map_map]
    refine Multiset.map_congr rfl fun p _ => ?_
    rw [Function.comp_apply, ComponentData.map_map]
    congr 1
    funext x
    rcases x with x | x | x
    · rfl
    · exact x.elim0
    · exact x.elim0
  rw [Canon.BarNatan.Cobordism.flip_components, Canon.BarNatan.Cobordism.fill_components,
    Canon.BarNatan.Cobordism.fill_components, hP,
    show (turn X).components = X.components.map (ComponentData.map turnAtom) from rfl,
    ← Multiset.map_add, Canon.BarNatan.amalgamate_map turnAtom_injective, Multiset.map_map,
    Multiset.map_map]
  refine Multiset.map_congr rfl fun p _ => ?_
  simp only [Function.comp_apply]
  refine ComponentData.ext (Finset.ext fun x => ?_) rfl rfl
  simp only [ComponentData.mem_comap_boundary, ComponentData.map_boundary, Finset.mem_image]
  constructor
  · rintro ⟨a, ha, e⟩
    refine ⟨Canon.BarNatan.flipAtom x, ?_, Canon.BarNatan.flipAtom_flipAtom x⟩
    have e' : keepIncl (Canon.BarNatan.flipAtom x) = a := by
      rw [← turnAtom_turnAtom a, e]
      rcases x with x | x | i
      iterate 2 rfl
      exact i.elim0
    exact e' ▸ ha
  · rintro ⟨b, hb, rfl⟩
    refine ⟨_, hb, ?_⟩
    rcases b with b | b | i
    iterate 2 rfl
    exact i.elim0

/-- A closed surface glued in beside a cobordism is one more component. -/
theorem fill_closedSurface (X : Canon.BarNatan.Cobordism S (T.addCircles (Fin 0))) (g : ℕ) :
    (X.comp (sideBySide (Canon.BarNatan.Cobordism.id T) (closedSurface g 0))).components =
      ⟨∅, 2 - 2 * (g : ℤ), 0⟩ ::ₘ (X.comp (sideBySide (Canon.BarNatan.Cobordism.id T)
        (Canon.BarNatan.Cobordism.id Canon.BarNatan.Smoothing.empty))).components := by
  rw [Canon.BarNatan.Cobordism.fill_components, Canon.BarNatan.Cobordism.fill_components,
    show (Canon.BarNatan.Cobordism.id Canon.BarNatan.Smoothing.empty).components = 0 from rfl,
    Multiset.map_zero, add_zero,
    show (closedSurface g 0).components.map (ComponentData.map (pictureIncl (S := S) (T := T))) =
      {(⟨∅, 2 - 2 * (g : ℤ), 0⟩ : ComponentData (Atom S (T.addCircles (Fin 0))))} from by
        simp [closedSurface, ComponentData.map],
    add_comm, amalgamate_add_of_empty _ fun p hp => by
      rw [Multiset.mem_singleton] at hp
      simp [hp],
    Multiset.map_add, Multiset.map_singleton, Multiset.singleton_add]
  congr 1
  exact ComponentData.ext (by ext; simp) rfl rfl

end Turning

variable {O O' : Smoothing 0}

/-- The tube between two of four further loops, in the other form. -/
theorem otherCob_tube (O : Smoothing 0) {a b : Fin 4} (h : a ≠ b) :
    otherCob (Cobordism.tube O a b) =
      (sideBySide (Canon.BarNatan.Cobordism.id (otherSmoothing O))
        (Canon.BarNatan.Cobordism.tube a b h)).flip := by
  refine Canon.BarNatan.Cobordism.ext ?_
  rw [otherCob_components, Cobordism.otherClosed,
    show (Cobordism.tube O a b).closed = 0 from rfl, Multiset.map_zero, add_zero]
  refine Canon.BarNatan.eq_of_forall_mem (Cobordism.countP_otherOpen _)
    (fun x => Canon.BarNatan.Cobordism.countP_eq_one _ x) (Cobordism.otherOpen_nonempty _) ?_ ?_
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
    rcases Multiset.mem_add.1 hq with hq | hq <;> obtain ⟨q, hq', rfl⟩ := Multiset.mem_map.1 hq
    · rcases Multiset.mem_add.1 hq' with hq' | hq' <;> obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 hq'
      · exact Finset.Nonempty.image (Finset.Nonempty.image ⟨_, Finset.mem_insert_self _ _⟩ _) _
      · exact c.elim0
    · simp only [Canon.BarNatan.Cobordism.tube, Multiset.mem_cons, Multiset.mem_map] at hq'
      rcases hq' with rfl | ⟨c, -, rfl⟩ <;>
        exact Finset.Nonempty.image (Finset.Nonempty.image (by simp) _) _
  intro p hp
  obtain ⟨x, rfl⟩ := (Cobordism.tube O a b).mem_otherOpen.1 hp
  suffices key : ∀ (L : Fin 0 ⊕ O.Loop ⊕ Fin 4)
      (B : Finset (Atom (otherSmoothing O) ((otherSmoothing O).addCircles (Fin 4)))),
      (∀ j, L = Sum.inr (Sum.inr j) → j ≠ b) →
      (∀ m, Sum.inl m ∈ B ↔ L = Sum.inr (Sum.inl m)) →
      (∀ m, Sum.inr (Sum.inl (Sum.inl m)) ∈ B ↔ L = Sum.inr (Sum.inl m)) →
      (∀ m, Sum.inr (Sum.inl (Sum.inr m)) ∈ B ↔
        L = Sum.inr (Sum.inr (if m = b then a else m))) →
      surfacePiece B 0 ∈ (sideBySide (Canon.BarNatan.Cobordism.id (otherSmoothing O))
        (Canon.BarNatan.Cobordism.tube a b h)).flip.components by
    have hb := fun y => (Cobordism.tube O a b).mem_otherPiece_cls x y
    rw [show (Cobordism.tube O a b).otherPiece ((Cobordism.tube O a b).cls x) =
      surfacePiece (((Cobordism.tube O a b).cls x).image (portAtom _ _)) 0 from
        congrArg _ ((Cobordism.tube O a b).sup_genus_cls x)]
    refine key (tubeLabel O a b x) _ ?_ (fun m => hb (Sum.inl m))
      (fun m => hb (Sum.inr (Sum.inl (Sum.inl m)))) fun m => hb (Sum.inr (Sum.inl (Sum.inr m)))
    rcases x with i | l | l | j <;> intro j' hj'
    · exact i.elim0
    iterate 2 exact absurd hj' (by simp [tubeLabel])
    simp only [tubeLabel, Sum.inr.injEq] at hj'
    split_ifs at hj' <;> subst hj' <;> assumption
  intro L B hLb h₁ h₂ h₃
  have hpiece : ∀ q ∈ (sideBySide (Canon.BarNatan.Cobordism.id (otherSmoothing O))
      (Canon.BarNatan.Cobordism.tube a b h)).flip.components,
      q.boundary = B → q.degree = 2 - q.boundary.card → q.dots = 0 →
      surfacePiece B 0 ∈ (sideBySide (Canon.BarNatan.Cobordism.id (otherSmoothing O))
        (Canon.BarNatan.Cobordism.tube a b h)).flip.components := by
    intro q hq hB hd ho
    rwa [show surfacePiece B 0 = q from
      ComponentData.ext hB.symm (by simp [surfacePiece, ← hB, hd]) ho.symm]
  rcases L with i | l | j
  · exact i.elim0
  · refine hpiece _ (Multiset.mem_map_of_mem _ (Multiset.mem_add.2 (.inl
      (Multiset.mem_map_of_mem _ (Multiset.mem_add.2 (.inl
        (Multiset.mem_map_of_mem _ (Finset.mem_univ l)))))))) (Finset.ext fun y => ?_) ?_ rfl
    · rcases y with m | (m | m) | i
      · simp [h₁, Canon.BarNatan.Cobordism.cylinder, Canon.BarNatan.atomMap,
          Canon.BarNatan.flipAtom, eq_comm]
      · simp [h₂, Canon.BarNatan.Cobordism.cylinder, Canon.BarNatan.atomMap,
          Canon.BarNatan.flipAtom, eq_comm]
      · simp [h₃, Canon.BarNatan.Cobordism.cylinder, Canon.BarNatan.atomMap,
          Canon.BarNatan.flipAtom]
      · exact i.elim0
    · simp [Canon.BarNatan.Cobordism.cylinder, Canon.BarNatan.atomMap, Canon.BarNatan.flipAtom]
  have hj := hLb j rfl
  by_cases hja : j = a
  · refine hpiece _ (Multiset.mem_map_of_mem _ (Multiset.mem_add.2 (.inr
      (Multiset.mem_map_of_mem _ (show (⟨{Sum.inl a, Sum.inl b}, 0, 0⟩ : ComponentData _) ∈
        (Canon.BarNatan.Cobordism.tube a b h).components from by
          simp [Canon.BarNatan.Cobordism.tube])))))
      (Finset.ext fun y => ?_) ?_ rfl
    · rcases y with m | (m | m) | i
      · simp [h₁, Canon.BarNatan.atomMap, Canon.BarNatan.flipAtom]
      · simp [h₂, Canon.BarNatan.atomMap, Canon.BarNatan.flipAtom]
      · subst hja
        by_cases hm : m = b
        · subst hm
          simp [h₃, Canon.BarNatan.atomMap, Canon.BarNatan.flipAtom]
        · simp [h₃, hm, Ne.symm hm, Canon.BarNatan.atomMap, Canon.BarNatan.flipAtom, eq_comm]
      · exact i.elim0
    · simp [Canon.BarNatan.atomMap, Canon.BarNatan.flipAtom, h]
  · refine hpiece _ (Multiset.mem_map_of_mem _ (Multiset.mem_add.2 (.inr
      (Multiset.mem_map_of_mem _ (show (⟨{Sum.inl j}, 1, 0⟩ : ComponentData _) ∈
        (Canon.BarNatan.Cobordism.tube a b h).components from by
          simp only [Canon.BarNatan.Cobordism.tube]
          exact Multiset.mem_cons_of_mem (Multiset.mem_map.2 ⟨j, Finset.mem_compl.2
            (show j ∉ ({a, b} : Finset (Fin 4)) by simp [hja, hj]), rfl⟩))))))
      (Finset.ext fun y => ?_) ?_ rfl
    · rcases y with m | (m | m) | i
      · simp [h₁, Canon.BarNatan.atomMap, Canon.BarNatan.flipAtom]
      · simp [h₂, Canon.BarNatan.atomMap, Canon.BarNatan.flipAtom]
      · by_cases hm : m = b
        · subst hm
          simp [h₃, hja, Ne.symm hj, Canon.BarNatan.atomMap, Canon.BarNatan.flipAtom]
        · simp [h₃, hm, Canon.BarNatan.atomMap, Canon.BarNatan.flipAtom, eq_comm]
      · exact i.elim0
    · simp [Canon.BarNatan.atomMap, Canon.BarNatan.flipAtom]

/-- Gluing a tube between the further loops at the bottom of a cobordism is filling the further
circles with it. -/
theorem flip_tube_comp (f : Canon.BarNatan.Cobordism (otherSmoothing (O.addLoops 4))
    (otherSmoothing O')) {a b : Fin 4} (h : a ≠ b) :
    (otherCob (Cobordism.tube O a b)).comp f =
      (turn (flip (S := (otherSmoothing O).addCircles (Fin 4)) f)).comp
        (sideBySide (Canon.BarNatan.Cobordism.id (otherSmoothing O'))
          (Canon.BarNatan.Cobordism.tube a b h)) := by
  rw [fill_turn, Canon.BarNatan.Cobordism.flip_comp, otherCob_tube O h]
  exact congrArg _ (Canon.BarNatan.Cobordism.flip_flip f).symm

section Functor

/-- Smoothings and cobordisms without ends, read in the undotted category over the integers. -/
noncomputable def cob3ToUndotted : Cob3 0 ⥤ Canon.BarNatan.UndottedCob ℤ 0 where
  obj X := ⟨otherSmoothing (Cob3.smoothing X)⟩
  map f := Canon.BarNatan.UndottedCob.ofCobordism (otherCob (Cob3.cob f)) (isUndotted_otherCob _)
  map_id X := Subtype.ext (congrArg (localClass (localRelations ℤ))
    (otherCob_id (Cob3.smoothing X)))
  map_comp f g := by
    rw [Canon.BarNatan.UndottedCob.ofCobordism_comp]
    exact Subtype.ext (congrArg (localClass (localRelations ℤ))
      (otherCob_comp (Cob3.cob f) (Cob3.cob g)))

/-- Formal combinations of cobordisms, read in the undotted category over the integers. -/
noncomputable def freeToUndotted : Free ℤ (Cob3 0) ⥤ Canon.BarNatan.UndottedCob ℤ 0 :=
  Free.lift ℤ cob3ToUndotted

instance : freeToUndotted.Additive :=
  inferInstanceAs (Free.lift ℤ cob3ToUndotted).Additive

theorem freeToUndotted_map_freeMk (C : Cobordism O O') :
    (freeToUndotted.map (Cob3.freeMk C)).1 = localClass (localRelations ℤ) (otherCob C) := by
  have h : freeToUndotted.map (Cob3.freeMk C) = cob3ToUndotted.map (Cob3.homMk C) :=
    (Free.lift_map_single ℤ cob3ToUndotted (Cob3.homMk C) 1).trans (one_smul _ _)
  rw [h]
  rfl

theorem freeToUndotted_map_eq_zero {x : Cob3.freeOf O ⟶ Cob3.freeOf O'} (hx : x ∈ localGen O O') :
    freeToUndotted.map x = 0 := by
  refine Subtype.ext ?_
  rcases hx with ⟨C, hC, rfl⟩ | ⟨C, rfl⟩ | ⟨D, rfl⟩
  · rw [freeToUndotted_map_freeMk]
    refine Canon.BarNatan.localClass_eq_zero_of_sphere
      (otherCob { C with closed := C.closed.erase 0 }) _ ?_
    rw [otherCob_components, otherCob_components, ← Multiset.add_cons]
    congr 1
    show C.closed.map (surfacePiece ∅) = _ ::ₘ (C.closed.erase 0).map (surfacePiece ∅)
    conv_lhs => rw [← Multiset.cons_erase hC, Multiset.map_cons]
    simp [surfacePiece]
  · have ht : localClass (localRelations ℤ) (otherCob (C.addClosed 1)) =
        (2 : ℤ) • localClass (localRelations ℤ) (otherCob C) := by
      refine Canon.BarNatan.localClass_eq_two_smul_of_torus _ _ ?_
      rw [otherCob_components, otherCob_components, ← Multiset.add_cons]
      congr 1
      show (1 ::ₘ C.closed).map (surfacePiece ∅) = _
      rw [Multiset.map_cons]
      simp [surfacePiece, Cobordism.otherClosed]
    rw [Functor.map_sub, Functor.map_add]
    change (freeToUndotted.map _).1 - ((freeToUndotted.map _).1 + (freeToUndotted.map _).1) = 0
    rw [freeToUndotted_map_freeMk, freeToUndotted_map_freeMk]
    exact sub_eq_zero.2 (ht.trans (two_smul ℤ _))
  · simp only [fourTuTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      one_smul, neg_smul, Functor.map_add, Functor.map_neg]
    change (freeToUndotted.map _).1 + ((freeToUndotted.map _).1 +
      (-(freeToUndotted.map _).1 + -(freeToUndotted.map _).1)) = 0
    simp only [freeToUndotted_map_freeMk, otherCob_comp]
    rw [flip_tube_comp _ (by decide : (0 : Fin 4) ≠ 1), flip_tube_comp _
        (by decide : (2 : Fin 4) ≠ 3),
      flip_tube_comp _ (by decide : (0 : Fin 4) ≠ 2), flip_tube_comp _
          (by decide : (1 : Fin 4) ≠ 3)]
    have h := Canon.BarNatan.glueLocal_mem (R := localRelations ℤ)
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      (turn (flip (S := (otherSmoothing O).addCircles (Fin 4)) (otherCob D)))
    simp only [glueLocal, Finsupp.mapDomain_sub, Finsupp.mapDomain_add,
      Finsupp.mapDomain_single] at h
    have h' := (Submodule.Quotient.mk_eq_zero _).2 h
    simp only [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_add] at h'
    refine Eq.trans ?_ h'
    simp only [localClass]
    abel

/-- The category `Cob³/l(∅)`, read in the undotted category over the integers. -/
noncomputable def toUndotted : Cob3l 0 ⥤ Canon.BarNatan.UndottedCob ℤ 0 :=
  CategoryTheory.Quotient.lift (localRel 0) freeToUndotted fun X Y f g h => by
    rw [← sub_eq_zero, ← Functor.map_sub]
    refine AddSubgroup.closure_induction (p := fun y _ => freeToUndotted.map y = 0) ?_
      (Functor.map_zero _ _ _) (fun y z _ _ hy hz => by rw [Functor.map_add, hy, hz, add_zero])
      (fun y _ hy => by rw [Functor.map_neg, hy, neg_zero]) h
    rintro y ⟨O, O', a, x, b, hx, rfl⟩
    rw [Functor.map_comp, Functor.map_comp, freeToUndotted_map_eq_zero hx, Limits.zero_comp,
      Limits.comp_zero]

theorem toUndotted_map_homMk (C : Cobordism O O') :
    (toUndotted.map (Cob3l.homMk C)).1 = localClass (localRelations ℤ) (otherCob C) :=
  freeToUndotted_map_freeMk C

instance : toUndotted.Additive where
  map_add {X Y f g} := by
    obtain ⟨f, rfl⟩ := (CategoryTheory.Quotient.functor (localRel 0)).map_surjective f
    obtain ⟨g, rfl⟩ := (CategoryTheory.Quotient.functor (localRel 0)).map_surjective g
    exact (congrArg toUndotted.map ((Cob3l.quotient 0).map_add (f := f) (g := g)).symm).trans
        freeToUndotted.map_add

/-- Every combination of cobordisms without dots comes from `Cob3l 0`. -/
theorem exists_toUndotted_map_eq {X Y : Cob3l 0}
    (x : toUndotted.obj X ⟶ toUndotted.obj Y) : ∃ f, toUndotted.map f = x := by
  suffices h : ∀ z ∈ Canon.BarNatan.undottedHom ℤ (otherSmoothing X.smoothing)
      (otherSmoothing Y.smoothing), ∃ f : X ⟶ Y, (toUndotted.map f).1 = z by
    obtain ⟨f, hf⟩ := h x.1 x.2
    exact ⟨f, Subtype.ext hf⟩
  intro z hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨g, hg, rfl⟩ := hz
    obtain ⟨C, rfl⟩ := exists_otherCob_eq g hg
    exact ⟨Cob3l.homMk C, toUndotted_map_homMk C⟩
  | zero => exact ⟨0, congrArg Subtype.val (toUndotted.map_zero X Y)⟩
  | add z z' _ _ h h' =>
    obtain ⟨f, rfl⟩ := h
    obtain ⟨f', rfl⟩ := h'
    exact ⟨f + f', congrArg Subtype.val toUndotted.map_add⟩
  | smul n z _ h =>
    obtain ⟨f, rfl⟩ := h
    exact ⟨n • f, (congrArg Subtype.val (toUndotted.map_zsmul (f := f) (r := n))).trans
      (map_zsmul (Canon.BarNatan.undottedHom ℤ _ _).subtype n (toUndotted.map f))⟩

instance toUndotted_full : toUndotted.Full :=
  ⟨fun x => exists_toUndotted_map_eq x⟩

/-- The class in `Cob3l 0` of the cobordism without dots that a cobordism is, or zero. -/
noncomputable def fromOther (g : Canon.BarNatan.Cobordism (otherSmoothing O) (otherSmoothing O')) :
    Cob3l.of O ⟶ Cob3l.of O' :=
  Function.extend otherCob Cob3l.homMk 0 g

theorem fromOther_otherCob (C : Cobordism O O') : fromOther (otherCob C) = Cob3l.homMk C :=
  otherCob_injective.extend_apply Cob3l.homMk 0 C

/-- The combination in `Cob3l 0` of a combination of cobordisms. -/
noncomputable def fromOtherLinear :
    (Canon.BarNatan.Cobordism (otherSmoothing O) (otherSmoothing O') →₀ ℤ) →+
      (Cob3l.of O ⟶ Cob3l.of O') :=
  Finsupp.liftAddHom fun g => zmultiplesHom _ (fromOther g)

theorem fromOtherLinear_single (g : Canon.BarNatan.Cobordism (otherSmoothing O) (otherSmoothing O'))
    (n : ℤ) : fromOtherLinear (Finsupp.single g n) = n • fromOther g := by
  simp [fromOtherLinear]

theorem fromOtherLinear_glueLocal {r : Canon.BarNatan.LocalPicture ℤ}
    (hr : r ∈ localRelations ℤ)
    (X : Canon.BarNatan.Cobordism (otherSmoothing O) ((otherSmoothing O').addCircles (Fin r.1)))
    (hX : X.IsUndotted) : fromOtherLinear (glueLocal X r.2) = 0 := by
  simp only [localRelations, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  have hclosed : ∀ (X : Canon.BarNatan.Cobordism (otherSmoothing O)
      ((otherSmoothing O').addCircles (Fin 0))), X.IsUndotted → ∃ C : Cobordism O O',
      X.comp (sideBySide (Canon.BarNatan.Cobordism.id _)
          (Canon.BarNatan.Cobordism.id Canon.BarNatan.Smoothing.empty)) = otherCob C ∧
        ∀ g, X.comp (sideBySide (Canon.BarNatan.Cobordism.id _) (closedSurface g 0)) =
          otherCob (C.addClosed g) := by
    intro X hX
    obtain ⟨C, hC⟩ := exists_otherCob_eq (X.comp (sideBySide (Canon.BarNatan.Cobordism.id _)
      (Canon.BarNatan.Cobordism.id Canon.BarNatan.Smoothing.empty))) (by
        rw [Canon.BarNatan.Cobordism.isUndotted_iff_sum_dots, Canon.BarNatan.sum_dots_fill,
          (Canon.BarNatan.Cobordism.isUndotted_iff_sum_dots X).1 hX]
        rfl)
    refine ⟨C, hC.symm, fun g => Canon.BarNatan.Cobordism.ext ?_⟩
    rw [fill_closedSurface, ← hC, otherCob_components, otherCob_components, ← Multiset.add_cons]
    congr 1
    show _ = (g ::ₘ C.closed).map (surfacePiece ∅)
    rw [Multiset.map_cons]
    simp [surfacePiece, Cobordism.otherClosed]
  rcases hr with rfl | rfl | rfl
  · obtain ⟨C, -, h⟩ := hclosed X hX
    simp only [glueLocal, Finsupp.mapDomain_single, fromOtherLinear_single, one_smul]
    rw [h, fromOther_otherCob, Cob3l.homMk_addClosed_zero]
  · obtain ⟨C, h₀, h⟩ := hclosed X hX
    simp only [glueLocal, Finsupp.mapDomain_sub, Finsupp.mapDomain_single, map_sub,
      fromOtherLinear_single]
    rw [h, h₀, fromOther_otherCob, fromOther_otherCob, Cob3l.homMk_addClosed_one]
    abel
  · obtain ⟨D, hD⟩ := exists_otherCob_eq (O := O.addLoops 4) (O' := O') (turn X).flip
      (Canon.BarNatan.Cobordism.flip_dots (isUndotted_turn hX))
    have key : ∀ {a b : Fin 4} (h : a ≠ b),
        X.comp (sideBySide (Canon.BarNatan.Cobordism.id _)
            (Canon.BarNatan.Cobordism.tube a b h)) =
          otherCob ((Cobordism.tube O a b).comp D) := by
      intro a b h
      rw [otherCob_comp, flip_tube_comp (otherCob D) h, hD, Canon.BarNatan.Cobordism.flip_flip,
        turn_turn]
    simp only [glueLocal, Finsupp.mapDomain_sub, Finsupp.mapDomain_add, Finsupp.mapDomain_single,
      map_sub, map_add, fromOtherLinear_single, one_smul]
    rw [key, key, key, key, fromOther_otherCob, fromOther_otherCob, fromOther_otherCob,
      fromOther_otherCob, Cob3l.homMk_fourTu]
    abel

theorem freeToUndotted_map_eq_mk (c : Cobordism O O' →₀ ℤ) :
    (freeToUndotted.map (X := Cob3.freeOf O) (Y := Cob3.freeOf O') c).1 =
      Submodule.Quotient.mk (c.mapDomain otherCob) := by
  have h : (freeToUndotted.map (X := Cob3.freeOf O) (Y := Cob3.freeOf O') c) =
      c.sum fun C n => n • cob3ToUndotted.map (Cob3.homMk C) := rfl
  rw [h, Finsupp.sum, Finsupp.mapDomain, Finsupp.sum, AddSubmonoidClass.coe_finsetSum]
  refine Eq.trans ?_ (map_sum (Submodule.mkQ _) _ _).symm
  refine Finset.sum_congr rfl fun C _ => ?_
  have e : Finsupp.single (otherCob C) (c C) = c C • Finsupp.single (otherCob C) (1 : ℤ) := by
    simp
  rw [e]
  exact (map_zsmul (Submodule.mkQ _) (c C) _).symm

/-- Only zero becomes zero among combinations of cobordisms without dots. -/
theorem eq_zero_of_toUndotted_map (f : Cob3l.of O ⟶ Cob3l.of O') (hf : toUndotted.map f = 0) :
    f = 0 := by
  classical
  obtain ⟨c, rfl⟩ : ∃ c : Cobordism O O' →₀ ℤ,
      (CategoryTheory.Quotient.functor (localRel 0)).map (X := Cob3.freeOf O)
        (Y := Cob3.freeOf O') c = f :=
    (CategoryTheory.Quotient.functor (localRel 0)).map_surjective f
  have hmem : Finsupp.mapDomain otherCob c ∈ Canon.BarNatan.localSubmodule (localRelations ℤ)
      (otherSmoothing O) (otherSmoothing O') :=
    (Submodule.Quotient.mk_eq_zero _).1
      ((freeToUndotted_map_eq_mk c).symm.trans (congrArg Subtype.val hf))
  have hspan := Canon.BarNatan.mem_span_undotted_gluings hmem fun g hg => by
    obtain ⟨C, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hg)
    exact isUndotted_otherCob C
  have hz : fromOtherLinear (Finsupp.mapDomain otherCob c) = 0 := by
    refine Submodule.span_induction (p := fun y _ => fromOtherLinear y = 0) ?_ (map_zero _)
      (fun y z _ _ hy hz => by rw [map_add, hy, hz, add_zero])
      (fun n y _ hy => (map_zsmul fromOtherLinear n y).trans (by rw [hy, smul_zero])) hspan
    rintro y ⟨r, hr, X', hX', rfl⟩
    exact fromOtherLinear_glueLocal hr X' hX'
  rw [← hz, Cob3l.map_eq_sum_homMk, fromOtherLinear, Finsupp.liftAddHom_apply,
    Finsupp.sum_mapDomain_index (fun _ => map_zero _) fun _ _ _ => map_add _ _ _]
  exact Finsupp.sum_congr fun C _ => by rw [zmultiplesHom_apply, fromOther_otherCob]

instance toUndotted_faithful : toUndotted.Faithful where
  map_injective {X Y f g} h := sub_eq_zero.1
    (eq_zero_of_toUndotted_map (O := X.smoothing) (O' := Y.smoothing) (f - g)
      ((toUndotted.map_sub).trans (sub_eq_zero.2 h)))

end Functor

end BarNatan
