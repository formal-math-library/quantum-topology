import Canon.Lemmas.InfinityCat.Operators.Operations

/-!
# The product of endomorphisms of the unit

In a category of operators let `o` lie over the empty set and let `h` be a universal arrow from `o`
to the unit `c`.  Two endomorphisms of `c` have a product: the arrow from `o` to the pair `(c, c)`
with these components, followed by the multiplication.  It is their composite.

## Main results

* `ComplementaryLemmas.EnAlgebra.eq_comp_of_unit`
-/

universe w u v

open CategoryTheory InfinityCat Operators

namespace ComplementaryLemmas.EnAlgebra

variable {E : Type u} [Category.{v} E] {P : E ⥤ FinPtd.{w}}

/-- An operation that factors through an object over `{*}` selects no point. -/
theorem selection_eq_noPoint {o a : E} (ho : P.obj o = FinPtd.of 0) {x : Colour P} (d : a ⟶ o)
    (h : o ⟶ x.1) : selection (d ≫ h) = noPoint (P.obj a) := by
  rw [selection_comp]
  funext k
  change (P.map d k).bind _ = none
  cases hk : P.map d k with
  | none => rfl
  | some l =>
    have l' : Fin 0 := Fin.cast (congrArg FinPtd.card ho) l
    exact l'.elim0

variable {o x : E} {c : Colour P} {π : Fin 2 → (x ⟶ c.1)} {h : o ⟶ c.1}

/-- **The product of two endomorphisms of the unit is their composite.** -/
theorem eq_comp_of_unit (hP : IsOperatorCategory P) (hπ : IsOperatorTuple P π)
    (hx : P.obj x = FinPtd.of 2) (ho : P.obj o = FinPtd.of 0) (hh : IsUniversalArrow P h)
    {k w : o ⟶ x} {s : x ⟶ c.1} (hk : ∀ i, k ≫ π i = h) (hks : k ≫ s = h)
    (hs : P.IsHomLift (FinPtd.fold.{w} 2) s) {a b r : c ⟶ c} (ha : w ≫ π 0 = h ≫ a.1)
    (hb : w ≫ π 1 = h ≫ b.1) (hr : w ≫ s = h ≫ r.1) : r = a ≫ b := by
  obtain ⟨d, -⟩ := exists_into_tuple hP (x := fun i : Fin 0 => i.elim0) (a := o)
    (π := fun i => i.elim0) (fun i => i.elim0) ho (b := c.1) (fun i => i.elim0) fun i => i.elim0
  have hd : ∀ f : o ⟶ o, f = 𝟙 o := fun f =>
    IsOperatorTuple.hom_ext (x := fun i : Fin 0 => i.elim0) (π := fun i => i.elim0)
      (fun i => i.elim0) hP ho fun i => i.elim0
  have hsel : ∀ (f : c.1 ⟶ x) (l : Fin 2), f ≫ π l = 𝟙 _ → P.map (f ≫ s) = P.map (𝟙 c.1) := by
    intro f l hf
    refine (Category.comp_id _).symm.trans (map_eq_of_selection_eq (x := c) (y := c) ?_)
    have hne : ∀ k, selection (x := c) (𝟙 c.1) k ≠ none := fun k => by
      have : ∀ {m n : FinPtd.{w}} (e : m = n) (k), (eqToHom e : m ⟶ n) k ≠ none := by
        rintro _ _ rfl k
        exact Option.some_ne_none _
      rw [selection, P.map_id, Category.id_comp]
      exact this _ _
    have h₁ := congrArg (selection (x := c)) hf
    rw [selection_comp, selection_proj (x := fun _ : Fin 2 => c) hπ hx, ← Category.assoc] at h₁
    rw [selection_comp, selection_of_isHomLift s hs, ← Category.assoc]
    refine funext fun k => ?_
    have h₂ : ((P.map f ≫ eqToHom hx) k).bind (FinPtd.rho.{w} 2 l) ≠ none :=
      fun h => hne k ((congrFun h₁ k).symm.trans h)
    change ((P.map f ≫ eqToHom hx) k).bind (FinPtd.fold.{w} 2) = _
    obtain ⟨m, hm⟩ : ∃ m, (P.map f ≫ eqToHom hx) k = some m :=
      Option.ne_none_iff_exists'.1 fun h => h₂ (congrArg (Option.bind · _) h)
    obtain ⟨n, hn⟩ := Option.ne_none_iff_exists'.1 (hne k)
    rw [hm, hn]
    exact congrArg some (Subsingleton.elim (α := Fin 1) _ _)
  have hext : ∀ {z : E} {f g : z ⟶ x}, f ≫ π 0 = g ≫ π 0 → f ≫ π 1 = g ≫ π 1 → f = g :=
    fun h₀ h₁ => IsOperatorTuple.hom_ext (x := fun _ : Fin 2 => c.1) hπ hP hx
      (Fin.forall_fin_two.2 ⟨h₀, h₁⟩)
  have hdis : ∀ (f : o ⟶ c.1) (g : c.1 ⟶ c.1), Disjoint (selection (d ≫ f)) (selection g) :=
    fun f g => selection_eq_noPoint ho d f ▸ disjoint_noPoint_left _
  obtain ⟨i, hi⟩ := exists_into_tuple hP (x := fun _ : Fin 2 => c) hπ hx
    (fun l => if l = 0 then 𝟙 c.1 else d ≫ h ≫ b.1) fun l m hlm => by
      fin_cases l <;> fin_cases m
      · exact absurd rfl hlm
      · exact (hdis _ _).symm
      · exact hdis _ _
      · exact absurd rfl hlm
  obtain ⟨j, hj⟩ := exists_into_tuple hP (x := fun _ : Fin 2 => c) hπ hx
    (fun l => if l = 0 then d ≫ h else 𝟙 c.1) fun l m hlm => by
      fin_cases l <;> fin_cases m
      · exact absurd rfl hlm
      · exact hdis _ _
      · exact (hdis _ _).symm
      · exact absurd rfl hlm
  have hi₀ : i ≫ π 0 = 𝟙 _ := hi 0
  have hi₁ : i ≫ π 1 = d ≫ h ≫ b.1 := hi 1
  have hj₀ : j ≫ π 0 = d ≫ h := hj 0
  have hj₁ : j ≫ π 1 = 𝟙 _ := hj 1
  have hdd : ∀ {z : E} (t : o ⟶ c.1) (g : o ⟶ z), t ≫ d ≫ g = g := fun t g =>
    (Category.assoc t d g).symm.trans ((congrArg (· ≫ g) (hd (t ≫ d))).trans (Category.id_comp g))
  have e₁ : h ≫ j = k := hext (by rw [Category.assoc, hj₀, hk]; exact hdd h h)
    (by rw [Category.assoc, hj₁, Category.comp_id, hk])
  have e₂ : h ≫ i = (h ≫ b.1) ≫ j := hext
    (by rw [Category.assoc, hi₀, Category.comp_id, Category.assoc, hj₀]; exact (hdd _ h).symm)
    (by rw [Category.assoc, hi₁, Category.assoc, hj₁, Category.comp_id]; exact hdd h _)
  have e₃ : w = (h ≫ a.1) ≫ i := hext
    (by rw [ha, Category.assoc, hi₀, Category.comp_id])
    (by rw [hb, Category.assoc, hi₁]; exact (hdd _ _).symm)
  have e₄ : j ≫ s = 𝟙 _ := hh.hom_ext (hsel j 1 hj₁) (by
    rw [← Category.assoc, e₁, hks, Category.comp_id])
  have e₅ : i ≫ s = b.1 := hh.hom_ext ((hsel i 0 hi₀).trans (by
    rw [map_colourHom b, P.map_id, eqToHom_refl])) (by
      rw [← Category.assoc, e₂, Category.assoc, e₄, Category.comp_id])
  refine colourHom_ext hh ?_
  change h ≫ r.1 = h ≫ a.1 ≫ b.1
  rw [← hr, e₃, Category.assoc, Category.assoc, e₅]

end ComplementaryLemmas.EnAlgebra
