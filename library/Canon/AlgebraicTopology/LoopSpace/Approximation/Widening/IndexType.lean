import Canon.AlgebraicTopology.LoopSpace.Approximation

namespace SmashPairingWidening

open unitInterval
open scoped Topology Topology.Homotopy

/-- The centre `1/2` of the unit interval.

See more: May, The Geometry of Iterated Loop Spaces, §8, unnumbered, p. 71 (pdf p. 41).
Catalogue: ht-con-smash-product-pairing-of-loop-spaces. -/
noncomputable def half : I := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The loop of the Sierpiński space `Prop`, based at `True`, that is `False` exactly at the
centre `(1/2, 1/2, …)` of the cube `I^N`: the set where it is `True` is the complement of a
closed point, and it holds `True` on the boundary, where some coordinate is `0` or `1`. For `N`
empty it is the point `False` of `Ω⁰ Prop = Prop`.

See more: May, The Geometry of Iterated Loop Spaces, §8, unnumbered, p. 71 (pdf p. 41).
Catalogue: ht-con-smash-product-pairing-of-loop-spaces. -/
noncomputable def centreLoop (N : Type) : Ω^ N Prop True :=
  ⟨⟨fun t => t ≠ fun _ => half,
      continuous_Prop.2 (isClosed_eq continuous_id continuous_const).isOpen_compl⟩,
    fun y ⟨i, hi⟩ => eq_true fun h => by
      have hv := congrArg Subtype.val (congrFun h i)
      rcases hi with h0 | h1
      · rw [h0] at hv
        norm_num [half] at hv
      · rw [h1] at hv
        norm_num [half] at hv⟩

/-- (1) The pairing at the index types `M = N = ℕ`: `f ∧ g` with `f = g` the centre loop of
`I^ℕ`, evaluated at the centre of `I^(ℕ ⊕ ℕ)`, is `False ∧ False`, not the basepoint.
See more: May, The Geometry of Iterated Loop Spaces, §8, unnumbered, p. 71 (pdf p. 41).
Catalogue: ht-con-smash-product-pairing-of-loop-spaces. -/
theorem smash_centreLoop_nat_ne_base :
    GenLoop.smash (centreLoop ℕ) (centreLoop ℕ) (fun _ => half) ≠
      SmashProduct.base True True := by
  intro h
  have key : ∀ a b : Prop, SmashProduct.mk True True a b = SmashProduct.base True True →
      a = True ∨ b = True := fun a b e => by
    have := congrArg (Quot.lift (fun p : Prop × Prop => p.1 = True ∨ p.2 = True)
      fun _ _ h => propext ⟨fun _ => h.2, fun _ => h.1⟩) e
    change (a = True ∨ b = True) = (True = True ∨ True = True) at this
    exact cast this.symm (Or.inl rfl)
  rcases key _ _ h with e | e <;> exact of_eq_true e rfl

/-- (2) The index type `ℕ` is no `{1, …, m}`: the cube `I^ℕ` of (1) is none of May's `Iᵐ`.
See more: May, The Geometry of Iterated Loop Spaces, §8, unnumbered, p. 71 (pdf p. 41).
Catalogue: ht-con-smash-product-pairing-of-loop-spaces. -/
theorem not_exists_equiv_fin : ¬ ∃ m : ℕ, Nonempty (ℕ ≃ Fin m) := by
  rintro ⟨_, ⟨e⟩⟩
  have := Finite.of_equiv _ e.symm
  exact not_finite ℕ

/-- (1′) The pairing at `m = 0`, `n = 1`: the point `False` of `Ω⁰ Prop` smashed with the
centre loop of `I¹`, evaluated at `1/2`, is not the basepoint.
See more: May, The Geometry of Iterated Loop Spaces, §8, unnumbered, p. 71 (pdf p. 41).
Catalogue: ht-con-smash-product-pairing-of-loop-spaces. -/
theorem smashFin_zero_one_ne_base :
    GenLoop.smashFin (m := 0) (n := 1) (centreLoop (Fin 0)) (centreLoop (Fin 1))
      (fun _ => half) ≠ SmashProduct.base True True := by
  intro h
  have key : ∀ a b : Prop, SmashProduct.mk True True a b = SmashProduct.base True True →
      a = True ∨ b = True := fun a b e => by
    have := congrArg (Quot.lift (fun p : Prop × Prop => p.1 = True ∨ p.2 = True)
      fun _ _ h => propext ⟨fun _ => h.2, fun _ => h.1⟩) e
    change (a = True ∨ b = True) = (True = True ∨ True = True) at this
    exact cast this.symm (Or.inl rfl)
  rcases key _ _ h with e | e
  · exact of_eq_true e (funext fun i => i.elim0)
  · exact of_eq_true e rfl

/-- (2′) The index `m = 0` of (1′) is not a positive integer.
See more: May, The Geometry of Iterated Loop Spaces, §8, Proposition 8.2, p. 71 (pdf p. 41).
Catalogue: ht-con-smash-product-pairing-of-loop-spaces. -/
theorem zero_not_pos : ¬ 0 < (0 : ℕ) := lt_irrefl 0

/-- The printed case: `(f ∧ g)(s, t) = f(s) ∧ g(t)` for `f ∈ Ωᵐ X`, `g ∈ Ωⁿ Y`, the first `m`
coordinates of `Iᵐ⁺ⁿ` being `s` and the last `n` being `t`.
See more: May, The Geometry of Iterated Loop Spaces, §8, unnumbered, p. 71 (pdf p. 41).
Catalogue: ht-con-smash-product-pairing-of-loop-spaces. -/
theorem smashFin_apply {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}
    {m n : ℕ} (f : Ω^ (Fin m) X x₀) (g : Ω^ (Fin n) Y y₀) (u : I^(Fin (m + n))) :
    GenLoop.smashFin f g u =
      SmashProduct.mk x₀ y₀ (f fun i => u (Fin.castAdd n i)) (g fun j => u (Fin.natAdd m j)) := by
  rfl

end SmashPairingWidening
