import Canon.Lemmas.BarNatan.FlipNeck
import Canon.Lemmas.Export.LinkHom.PlanarOverLaws

/-!
# Necks and closed surfaces over a commutative ring

Between smoothings without end points the relations `S`, `T` and `4Tu` over a commutative ring
give the neck relation and the value of closed surfaces of genus two.

## Main results

* `Export.overMk_neck`: twice a cobordism is the sum of the two ways of cutting a boundary circle
  off, with a handle on one side or the other.
* `Export.overMk_addClosed_two`: twice a cobordism with one more closed surface of genus two is
  zero.
-/

open CategoryTheory BarNatan Finset Sum

namespace BarNatan.Cobordism

variable {O O' : Smoothing 0} {L : Type} [DecidableEq L]

/-- The labels of a cobordism with two further tori with two holes: the further loops `0`, `1`
bound the first and `2`, `3` the second. -/
def toriLabel (f : O.Loop ⊕ O'.Loop → L) : (O.addLoops 4).Loop ⊕ O'.Loop → L ⊕ Bool :=
  Sum.elim (fun m => Sum.elim (fun y => inl (f (inl y)))
    (![inr true, inr true, inr false, inr false]) (O.splitLoop m)) fun y => inl (f (inr y))

omit [DecidableEq L] in
/-- An old port keeps its label. -/
theorem toriLabel_old (f : O.Loop ⊕ O'.Loop → L) (y : O.Loop ⊕ O'.Loop) :
    toriLabel f (tubePort O O' 4 y) = inl (f y) := by
  rcases y with y | y <;> rfl

/-- A tube that joins the two holes of one torus. -/
theorem tube_comp_tori (f : O.Loop ⊕ O'.Loop → L) (γ : L → ℕ) (cl : Multiset ℕ) {a b : Fin 4}
    (hab : a ≠ b) (t : Bool) (ha : toriLabel f (tubeNew O O' a) = inr t)
    (hb : toriLabel f (tubeNew O O' b) = inr t) :
    (Cobordism.tube O a b).comp (surf (toriLabel f) (Sum.elim γ fun _ => 1) cl) =
      surf f γ (cl + {2, 1}) := by
  rw [tube_comp_surf hab (toriLabel f) (Sum.elim γ fun _ => 1) cl id (fun y => inl (f y))
    (Sum.elim γ fun s => if s = t then 2 else 1) (fun y => (toriLabel_old f y).symm)
    (ha.trans hb.symm) (fun u u' e => .inl e) fun u => ?_]
  · refine surf_ext (fun x y => Sum.inl_injective.eq_iff) (fun x => rfl) (congrArg (cl + ·) ?_)
    have himg : ((univ.image fun j : Fin 4 => id (toriLabel f (tubeNew O O' j))).filter
        fun q => ∀ x, (inl (f x) : L ⊕ Bool) ≠ q) = {inr t, inr !t} := by
      ext q
      simp only [mem_filter, mem_image, mem_univ, true_and, Fin.exists_fin_succ, mem_insert,
        mem_singleton]
      cases t <;> simp [toriLabel, tubeNew, eq_comm]
      all_goals aesop
    rw [himg]
    cases t <;> simp
  · rw [ha, hb]
    generalize toriLabel f u = p
    rcases p with l | s
    · simp
    · cases s <;> cases t <;> simp

/-- A tube that joins the two tori makes of them a closed surface of genus two. -/
theorem tube_comp_tori_join (f : O.Loop ⊕ O'.Loop → L) (γ : L → ℕ) (cl : Multiset ℕ)
    {a b : Fin 4} (hab : a ≠ b) (ha : toriLabel f (tubeNew O O' a) = inr true)
    (hb : toriLabel f (tubeNew O O' b) = inr false) :
    (Cobordism.tube O a b).comp (surf (toriLabel f) (Sum.elim γ fun _ => 1) cl) =
      surf f γ (cl + {2}) := by
  rw [tube_comp_surf hab (toriLabel f) (Sum.elim γ fun _ => 1) cl (Sum.map id fun _ => ())
    (fun y => inl (f y)) (Sum.elim γ fun _ => 2)
    (fun y => (congrArg (Sum.map id fun _ => ()) (toriLabel_old f y)).symm) ?_
    (fun u u' e => ?_) fun u => ?_]
  · refine surf_ext (fun x y => Sum.inl_injective.eq_iff) (fun x => rfl) (congrArg (cl + ·) ?_)
    have himg : ((univ.image fun j : Fin 4 =>
        Sum.map id (fun _ => ()) (toriLabel f (tubeNew O O' j))).filter
        fun q => ∀ x, (inl (f x) : L ⊕ Unit) ≠ q) = {inr ()} := by
      ext q
      simp only [mem_filter, mem_image, mem_univ, true_and, Fin.exists_fin_succ, mem_singleton]
      simp [toriLabel, tubeNew, eq_comm]
      aesop
    rw [himg]
    simp
  · rw [ha, hb]
    rfl
  · rw [ha, hb]
    revert e
    generalize toriLabel f u = p
    generalize toriLabel f u' = p'
    rcases p with l | s <;> rcases p' with l' | s' <;> simp
    cases s <;> cases s' <;> simp
  · rw [ha, hb]
    generalize toriLabel f u = p
    rcases p with l | s <;> simp

end BarNatan.Cobordism

namespace BarNatan.Cob3l

variable {O O' : Smoothing 0}

/-- **Closed surfaces of genus two**: twice a cobordism with one more of them is zero. -/
theorem homMk_addClosed_two (C : Cobordism O O') :
    homMk (C.addClosed 2) + homMk (C.addClosed 2) = 0 := by
  classical
  obtain ⟨L, _, f, γ, cl, rfl⟩ : ∃ (L : Type) (_ : DecidableEq L) (f : O.Loop ⊕ O'.Loop → L)
      (γ : L → ℕ) (cl : Multiset ℕ), C = Cobordism.surf f γ cl :=
    ⟨_, _, _, _, _, Cobordism.exists_eq_surf C⟩
  have h := homMk_fourTu (Cobordism.surf (Cobordism.toriLabel f) (Sum.elim γ fun _ => 1) cl)
  rw [Cobordism.tube_comp_tori f γ cl (by decide) true rfl rfl,
    Cobordism.tube_comp_tori f γ cl (by decide) false rfl rfl,
    Cobordism.tube_comp_tori_join f γ cl (by decide) rfl rfl,
    Cobordism.tube_comp_tori_join f γ cl (by decide) rfl rfl] at h
  have e₂ : Cobordism.surf f γ (cl + {2}) = (Cobordism.surf f γ cl).addClosed 2 :=
    Cobordism.ext' (fun _ _ => Iff.rfl) (fun _ => rfl) (add_comm cl {2})
  have e₁ : Cobordism.surf f γ (cl + {2, 1}) = ((Cobordism.surf f γ cl).addClosed 2).addClosed 1 :=
    Cobordism.ext' (fun _ _ => Iff.rfl) (fun _ => rfl)
      ((add_comm cl {2, 1}).trans ((Multiset.cons_add 2 {1} cl).trans
        ((congrArg (2 ::ₘ ·) (Multiset.singleton_add 1 cl)).trans (Multiset.cons_swap 2 1 cl))))
  rw [e₁, e₂, homMk_addClosed_one] at h
  exact add_eq_left.1 h

end BarNatan.Cob3l

namespace Export

variable (R : Type) [CommRing R] {O O' : Smoothing 0}

/-- **The neck relation** over `R`: twice a cobordism is the sum of the two ways of cutting a
boundary circle off, with a handle on the piece that is cut off or on the rest. -/
theorem overMk_neck {L : Type} [DecidableEq L] (f : O.Loop ⊕ O'.Loop → L) (γ : L → ℕ)
    (cl : Multiset ℕ) (x : O.Loop ⊕ O'.Loop) :
    overMk R (Cobordism.cut f γ cl x 0 1) + overMk R (Cobordism.cut f γ cl x 1 0) =
      (2 : R) • overMk R (Cobordism.surf f γ cl) := by
  have := cob3lToOver_additive R 0
  have h := congrArg (cob3lToOver R 0).map (Cobordism.homMk_neck f γ cl x)
  rw [Functor.map_add, Functor.map_add] at h
  simp only [cob3lToOver_map_homMk] at h
  exact h.trans (two_smul R _).symm

/-- **Closed surfaces of genus two** over `R`: twice a cobordism with one more of them is zero. -/
theorem overMk_addClosed_two (C : Cobordism O O') :
    (2 : R) • overMk R (C.addClosed 2) = 0 := by
  have := cob3lToOver_additive R 0
  have h := congrArg (cob3lToOver R 0).map (Cob3l.homMk_addClosed_two C)
  rw [Functor.map_add, Functor.map_zero] at h
  simp only [cob3lToOver_map_homMk] at h
  exact (two_smul R _).trans h

end Export
