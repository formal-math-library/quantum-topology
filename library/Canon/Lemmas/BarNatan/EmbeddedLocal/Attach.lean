/-
Tubes attached to a cobordism between two of its ports.
-/
import Canon.Lemmas.BarNatan.DottedFourTu
import Canon.Lemmas.BarNatan.LoopIso

/-!
# Tubes attached to a cobordism

A tube may be attached to a cobordism `C` between the components through two ports `p` and `q`.  The
relation `4Tu` says that the class of the result, as a function of the two ports, is a sum of a
function of `p` and a function of `q`.

## Main definitions and results

* `BarNatan.Cobordism.puncture C v`: the cobordism `C` with a hole in the component through `v j`,
  for each `j`, bounded by a further loop of the bottom.
* `BarNatan.Cobordism.attach C p q`: the cobordism `C` with a tube between two components.
* `BarNatan.Cob3l.homMk_attach`: the relation `4Tu` for these tubes.
-/

namespace BarNatan

variable {k n : ℕ} {O O' : Smoothing k}

namespace Cobordism

/-- The cobordism `C` with `n` holes, the hole `j` being cut into the component through the port
`v j` and bounded by a further loop of the bottom. -/
def puncture (C : Cobordism O O') (v : Fin n → Port O O') : Cobordism (O.addLoops n) O' where
  rel := C.rel.comap (portExt id v)
  decRel := fun x y => C.decRel (portExt id v x) (portExt id v y)
  rel_pair := C.rel_pair
  rel_pair' := C.rel_pair'
  genus := fun x => C.genus (portExt id v x)
  genus_congr := fun _ _ h => C.genus_congr _ _ h
  closed := C.closed

/-- Two more holes filled with disks are as if they had never been cut. -/
theorem capOff_puncture (C : Cobordism O O') (v : Fin n → Port O O') :
    (C.puncture v).capOff (fun _ => 0) = C := by
  refine ext' (fun x y => ?_) (fun x => ?_) ?_
  · change C.rel.r (portExt id v (oldPort n x)) (portExt id v (oldPort n y)) ↔ _
    rw [portExt_oldPort, portExt_oldPort]
    rfl
  · change C.genus (portExt id v (oldPort n x)) + Finset.sum _ _ = _
    rw [portExt_oldPort, Finset.sum_const_zero, add_zero]
    rfl
  · change C.closed + _ = _
    rw [Finset.filter_eq_empty_iff.2 fun K hK h => ?_]
    · exact add_zero _
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hK
      refine h (portExt id v x) ((mem_cls _).2 ?_)
      change C.rel.r _ (portExt id v (oldPort n _))
      rw [portExt_oldPort]
      exact C.rel.refl _

/-- Two further loops and two more are four further loops. -/
def fourIso (O : Smoothing k) (e : Fin 2 ⊕ Fin 2 ≃ Fin 4) :
    ((O.addLoops 2).addLoops 2).Iso (O.addLoops 4) :=
  ⟨fun _ => rfl, (Equiv.sumAssoc O.Loop (Fin 2) (Fin 2)).trans
    (Equiv.sumCongr (Equiv.refl O.Loop) e)⟩

/-- The cobordism that prolongs two loops to two of four loops caps the other two. -/
theorem spread_eq_transport (O : Smoothing k) (e : Fin 2 ⊕ Fin 2 ≃ Fin 4) :
    spread O (e (Sum.inl 0)) (e (Sum.inl 1)) =
      (disksOn (O.addLoops 2) fun _ : Fin 2 => 0).transport (Smoothing.Iso.refl _)
        (fourIso O e) := by
  let ψ : Fin k ⊕ (O.addLoops 2).Loop ⊕ Fin 2 ≃ Fin k ⊕ O.Loop ⊕ Fin 4 :=
    Equiv.sumCongr (Equiv.refl _) (fourIso O e).loop
  have hj : ∀ j : Fin 2, (if j = 0 then e (Sum.inl 0) else e (Sum.inl 1)) = e (Sum.inl j) := by
    intro j
    fin_cases j <;> rfl
  have key : ∀ x, spreadLabel O (e (Sum.inl 0)) (e (Sum.inl 1)) x = ψ (capLabel (O.addLoops 2) id
      ((portEquiv (Smoothing.Iso.refl _) (fourIso O e)).symm x)) := by
    rintro (i | m | m)
    · rfl
    · rcases O.addLoops_cases m with ⟨l, rfl⟩ | ⟨j, rfl⟩
      · rfl
      · exact congrArg (fun c => Sum.inr (Sum.inr c)) (hj j)
    · obtain ⟨m, rfl⟩ := (fourIso O e).loop.surjective m
      rw [portEquiv_symm_inr_inr, Equiv.symm_apply_apply]
      rcases (O.addLoops 2).addLoops_cases m with ⟨l, rfl⟩ | ⟨j, rfl⟩ <;> rfl
  refine ext' (fun x y => ?_) (fun x => ?_) rfl
  · rw [spread_rel, key, key, ψ.apply_eq_iff_eq]
    rfl
  · change 0 = capGenus (O.addLoops 2) id (fun _ => 0) _
    generalize (portEquiv _ _).symm x = y
    rcases capPort_cases y with ⟨i, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩ | ⟨j, rfl⟩ <;> rfl

/-- **A tube of `4Tu` placed below a cobordism** joins two of its four further loops, after the
other two are filled by disks. -/
theorem tube_comp (D : Cobordism (O.addLoops 4) O') (e : Fin 2 ⊕ Fin 2 ≃ Fin 4) :
    (tube O (e (Sum.inl 0)) (e (Sum.inl 1))).comp D =
      ((D.transport (fourIso O e).symm (Smoothing.Iso.refl O')).capOff fun _ => 0).neckOff := by
  have h := transport_comp (Smoothing.Iso.refl (O.addLoops 2)) (fourIso O e)
    (Smoothing.Iso.refl O') (disksOn (O.addLoops 2) fun _ : Fin 2 => 0)
    (D.transport (fourIso O e).symm (Smoothing.Iso.refl O'))
  have hne : e (Sum.inl 0) ≠ e (Sum.inl 1) := by simp
  rw [← neckOn_comp_spread O hne, comp_assoc, neckOn_comp, spread_eq_transport]
  congr 1
  rw [transport_transport, Smoothing.Iso.symm_trans, Smoothing.Iso.refl_trans, transport_refl,
    transport_refl, disksOn_comp] at h
  exact h.symm

/-- Two different numbers among four, with the other two behind them. -/
theorem exists_equiv_of_ne {a b : Fin 4} (hab : a ≠ b) :
    ∃ e : Fin 2 ⊕ Fin 2 ≃ Fin 4, e (Sum.inl 0) = a ∧ e (Sum.inl 1) = b :=
  ⟨finSumFinEquiv.trans ((Equiv.swap 0 a).trans (Equiv.swap (Equiv.swap 0 a 1) b)), by
    revert a b
    decide⟩

/-- A tube of `4Tu` has no first end. -/
theorem tube_comm (O : Smoothing k) (a b : Fin 4) : tube O a b = tube O b a := by
  let ψ : Fin k ⊕ O.Loop ⊕ Fin 4 ≃ Fin k ⊕ O.Loop ⊕ Fin 4 :=
    Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _) (Equiv.swap a b))
  have key : ∀ x, tubeLabel O b a x = ψ (tubeLabel O a b x) := by
    rintro (i | l | l)
    · rfl
    · rfl
    · rcases O.addLoops_cases l with ⟨l, rfl⟩ | ⟨j, rfl⟩
      · rfl
      · refine congrArg (fun c => Sum.inr (Sum.inr c)) (?_ : (if j = a then b else j) =
          Equiv.swap a b (if j = b then a else j))
        revert a b j
        decide
  refine ext' (fun x y => ?_) (fun x => rfl) rfl
  change tubeLabel O a b x = tubeLabel O a b y ↔ tubeLabel O b a x = tubeLabel O b a y
  rw [key, key, ψ.apply_eq_iff_eq]

/-- **A tube of `4Tu` between two of four holes**, the other two being filled by disks. -/
theorem tube_comp_puncture (C : Cobordism O O') (v : Fin 4 → Port O O') {a b : Fin 4}
    (hab : a ≠ b) : (tube O a b).comp (C.puncture v) = (C.puncture ![v a, v b]).neckOff := by
  obtain ⟨e, rfl, rfl⟩ := exists_equiv_of_ne hab
  have h : (C.puncture v).transport (fourIso O e).symm (Smoothing.Iso.refl O') =
      (C.puncture ![v (e (Sum.inl 0)), v (e (Sum.inl 1))]).puncture
        fun j => oldPort 2 (v (e (Sum.inr j))) := by
    have key : ∀ x, portExt id v ((portEquiv (fourIso O e).symm (Smoothing.Iso.refl O')).symm x) =
        portExt id ![v (e (Sum.inl 0)), v (e (Sum.inl 1))]
          (portExt id (fun j => oldPort 2 (v (e (Sum.inr j)))) x) := by
      intro x
      rcases exists_oldPort_or_newPort x with ⟨x, rfl⟩ | ⟨j, rfl⟩
      · rcases exists_oldPort_or_newPort x with ⟨x, rfl⟩ | ⟨j, rfl⟩
        · rcases x with i | l | l <;> rfl
        · fin_cases j <;> rfl
      · rw [portExt_newPort, portExt_oldPort]
        rfl
    refine ext' (fun x y => ?_) (fun x => congrArg C.genus (key x)) rfl
    change C.rel.r _ _ ↔ C.rel.r _ _
    rw [key, key]
  rw [tube_comp, h, capOff_puncture]

/-- The cobordism `C` with a tube attached between the components through the ports `p` and `q`. -/
def attach (C : Cobordism O O') (p q : Port O O') : Cobordism O O' :=
  (C.puncture ![p, q]).neckOff

variable (C : Cobordism O O') (p q x y : Port O O')

/-- The ports on the components between which a tube is attached. -/
theorem onNeck_puncture :
    (C.puncture ![p, q]).OnNeck (oldPort 2 x) ↔ C.rel.r p x ∨ C.rel.r q x := by
  change C.rel.r p (portExt id _ (oldPort 2 x)) ∨ C.rel.r q (portExt id _ (oldPort 2 x)) ↔ _
  rw [portExt_oldPort]
  rfl

/-- A tube joins the two components that it is attached to. -/
theorem attach_rel : (C.attach p q).rel.r x y ↔
    C.rel.r x y ∨ (C.rel.r p x ∨ C.rel.r q x) ∧ (C.rel.r p y ∨ C.rel.r q y) := by
  change C.rel.r (portExt id _ (oldPort 2 x)) (portExt id _ (oldPort 2 y)) ∨
    (C.puncture ![p, q]).OnNeck (oldPort 2 x) ∧ (C.puncture ![p, q]).OnNeck (oldPort 2 y) ↔ _
  rw [portExt_oldPort, portExt_oldPort, onNeck_puncture, onNeck_puncture]
  rfl

/-- The genera after a tube is attached. -/
theorem attach_genus : (C.attach p q).genus x = if C.rel.r p x ∨ C.rel.r q x then
    C.genus p + (if C.rel.r p q then 1 else C.genus q) else C.genus x := by
  change (if (C.puncture ![p, q]).OnNeck (oldPort 2 x) then _ else
    C.genus (portExt id _ (oldPort 2 x))) = _
  rw [if_congr (onNeck_puncture C p q x) rfl rfl, portExt_oldPort]
  rfl

/-- A tube between two components with boundary closes nothing up. -/
theorem attach_closed : (C.attach p q).closed = C.closed := by
  change C.closed + (if _ then _ else _) = _
  rw [if_neg fun h => h p ((onNeck_puncture C p q p).2 (Or.inl (C.rel.refl p))), add_zero]

end Cobordism

/-- **The relation `4Tu` for tubes attached to a cobordism.** -/
theorem Cob3l.homMk_attach (C : Cobordism O O') (p q r s : Port O O') :
    Cob3l.homMk (C.attach p q) + Cob3l.homMk (C.attach r s) =
      Cob3l.homMk (C.attach p r) + Cob3l.homMk (C.attach q s) := by
  have h := Cob3l.homMk_fourTu (C.puncture ![p, q, r, s])
  rwa [Cobordism.tube_comp_puncture _ _ (by decide), Cobordism.tube_comp_puncture _ _ (by decide),
    Cobordism.tube_comp_puncture _ _ (by decide), Cobordism.tube_comp_puncture _ _ (by decide)] at h

end BarNatan
