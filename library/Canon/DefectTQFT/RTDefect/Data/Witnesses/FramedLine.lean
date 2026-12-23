/-
Frames of lines in the data of theories with surface defects.
-/
import Canon.Lemmas.FurtherTheory.RTDefect.UnitMultimodule

/-!
# Lines with a frame

Where lines have a frame, an object with commuting actions of a list of algebras labels a line,
whatever its twist.  A transparent surface that ends at the line can serve as this frame: with one
more algebra in front, whose unit is an isomorphism, the object is a cyclic multimodule.

* `FurtherTheory.RTDefect.exists_framed`: this multimodule.
-/

open CategoryTheory MonoidalCategory MonObj TensorCat

noncomputable section

universe u v w t

namespace FurtherTheory.RTDefect

open CyclicMultimodule

/-- Of two lists that differ in the first place alone at most one is left as it is by a rotation. -/
theorem isAsymmetric_or {L : Type*} {n : ℕ} {f g : Fin (n + 1) → L × ℤˣ} (h0 : f 0 ≠ g 0)
    (h : ∀ i : Fin n, f i.succ = g i.succ) : IsAsymmetric f ∨ IsAsymmetric g := by
  by_contra hc
  simp only [not_or, IsAsymmetric, not_forall, not_exists, not_not] at hc
  obtain ⟨⟨p, hp, hpn, hf⟩, q, hq, hqn, hg⟩ := hc
  have hr (p : ℕ) (hpn : p < n + 1) (i : Fin (n + 1)) :
      (finRotate (n + 1) ^ p) i = i + ⟨p, hpn⟩ :=
    Fin.ext ((val_finRotate_pow p i).trans (Fin.val_add i ⟨p, hpn⟩).symm)
  simp only [hr p hpn] at hf
  simp only [hr q hqn] at hg
  obtain ⟨i, hi⟩ := Fin.exists_succ_eq.2 (show (⟨p, hpn⟩ : Fin (n + 1)) ≠ 0 from
    fun h => hp.ne' (congrArg Fin.val h))
  obtain ⟨j, hj⟩ := Fin.exists_succ_eq.2 (show (⟨q, hqn⟩ : Fin (n + 1)) ≠ 0 from
    fun h => hq.ne' (congrArg Fin.val h))
  rw [← hi] at hf
  rw [← hj] at hg
  have hs : g (i.succ + j.succ) = f 0 := by rw [hg, ← h, ← hf 0, zero_add]
  by_cases hij : i.succ + j.succ = 0
  · exact h0 (hs.symm.trans (congrArg g hij))
  · obtain ⟨m, hm⟩ := Fin.exists_succ_eq.2 hij
    refine h0 ?_
    rw [← hs, ← hm, ← h, hm, add_comm, hf, h, ← hg 0, zero_add]

variable {k : Type u} [CommRing k] {B : LinearRibbonCat.{v, w} k} {L : Type t}
  {alg : L → Mon B.Obj}

/-- The action of an algebra whose unit is an isomorphism commutes with every later one. -/
theorem unit_braidCommute {X A M : B.Obj} [MonObj A] [IsIso η[A]] {b : A ⊗ M ⟶ M}
    (hb : η[A] ▷ M ≫ b = (λ_ M).hom) (a : X ⊗ M ⟶ M) : BraidCommute b a := by
  have h := braidCommute_turned (B := B) (braidCommute_of_isIso_one
    (X ◁ B.twist.hom.app M ≫ a ≫ B.twist.inv.app M) hb)
  rw [turnedAction_eq_conj] at h
  simpa using h

/-- **Frames.**  An object with commuting actions of a list of algebras with signs is a cyclic
multimodule over the list with one more algebra in front, whose unit is an isomorphism. -/
theorem exists_framed {n : ℕ} {u : L} (hu : IsIso η[(alg u).X]) (list : Fin n → L × ℤˣ) (M : B.Obj)
    (act : ∀ i, ModObj (signedAlgebra B alg (list i)).X M)
    (comm : ∀ i j, i < j → BraidCommute (act i).smul (act j).smul) :
    ∃ (ε : ℤˣ) (N : CyclicMultimodule B alg (Fin.cons (u, ε) list : Fin (n + 1) → L × ℤˣ)),
      N.obj = M ∧ ∀ i : Fin n, HEq (N.act i.succ rfl).smul (act i).smul := by
  obtain ⟨ε, hε⟩ : ∃ ε : ℤˣ, IsAsymmetric (Fin.cons (u, ε) list : Fin (n + 1) → L × ℤˣ) :=
    (isAsymmetric_or (f := Fin.cons (u, 1) list) (g := Fin.cons (u, -1) list)
      (fun h => absurd (congrArg Prod.snd h) (show (1 : ℤˣ) ≠ -1 by decide))
      fun _ => rfl).elim (⟨_, ·⟩) (⟨_, ·⟩)
  let list' : Fin (n + 1) → L × ℤˣ := Fin.cons (u, ε) list
  have : IsIso η[(signedAlgebra B alg (list' 0)).X] := isIso_one_signedAlgebra u ε hu
  let act' (i : Fin (n + 1)) : ModObj (signedAlgebra B alg (list' i)).X M :=
    i.cases (unitMod _ M) act
  have comm' (i j : Fin (n + 1)) (hij : i < j) : BraidCommute (act' i).smul (act' j).smul := by
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt hij)
    induction i using Fin.cases with
    | zero => exact unit_braidCommute (unitMod (signedAlgebra B alg (list' 0)).X M).one_smul _
    | succ i => exact comm i j (Fin.succ_lt_succ_iff.1 hij)
  exact ⟨ε, .ofActions n.succ_ne_zero hε M (fun i _ h => h ▸ act' i) comm', rfl, fun _ => HEq.rfl⟩

end FurtherTheory.RTDefect

end
