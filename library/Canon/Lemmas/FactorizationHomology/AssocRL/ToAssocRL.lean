/-
The functor from intervals to AssocRL on the families of basic intervals.
-/
import Canon.FactorizationHomology.IntervalAlgebra.ModulePairs
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence

/-!
# The functor from intervals to `AssocRL` on families of basic intervals

The simplicial set on which the functor from the intervals of `J` to `AssocRL` is defined is
isomorphic to the nerve of the category of finite families of basic intervals of `J`.

## Main results

* `ComparisonTheorems.IntervalAlgebra.toRange_comp_toAssocRL`
* `ComparisonTheorems.IntervalAlgebra.areNaturallyEquivalentOver_toAssocRL_iff`
-/

universe u

open CategoryTheory SSet InfinityCat FactorizationHomology

namespace ComparisonTheorems.IntervalAlgebra

variable {J : Set ℝ}

/-- A faithful functor that is injective on objects is injective on strings of arrows. -/
private theorem mapComposableArrows_obj_injective {C : Type*} [Category C] {D : Type*} [Category D]
    (F : C ⥤ D) (hF : F.Faithful) (hobj : Function.Injective F.obj) (n : ℕ) :
    Function.Injective (F.mapComposableArrows n).obj := by
  intro X Y h
  have h' : X ⋙ F = Y ⋙ F := h
  refine CategoryTheory.Functor.ext (fun i => hobj (Functor.congr_obj h' i))
    fun i j f => F.map_injective ?_
  rw [F.map_comp, F.map_comp, eqToHom_map F, eqToHom_map F]
  exact Functor.congr_hom h' f

/-- Two lists in order for an asymmetric relation are equal if they have the same members. -/
private theorem list_eq_of_pairwise {α : Type*} {r : α → α → Prop}
    (hr : ∀ a b, r a b → ¬ r b a) (l : List α) : ∀ l' : List α, l.Pairwise r → l'.Pairwise r →
      (∀ a, a ∈ l ↔ a ∈ l') → l = l' := by
  induction l with
  | nil =>
    intro l' _ _ h
    exact (List.eq_nil_iff_forall_not_mem.mpr fun a ha => by simpa using (h a).mpr ha).symm
  | cons a l ih =>
    intro l' hl hl' h
    cases l' with
    | nil => exact absurd ((h a).mp (by simp)) (by simp)
    | cons b l' =>
      obtain ⟨ha, hl⟩ := List.pairwise_cons.mp hl
      obtain ⟨hb, hl₂⟩ := List.pairwise_cons.mp hl'
      obtain rfl : a = b := by
        rcases List.mem_cons.mp ((h a).mp (by simp)) with hab | hab
        · exact hab
        · rcases List.mem_cons.mp ((h b).mpr (by simp)) with hba | hba
          · exact hba.symm
          · exact absurd (hb a hab) (hr a b (ha b hba))
      refine congrArg (List.cons a) (ih l' hl hl₂ fun x => ⟨fun hx => ?_, fun hx => ?_⟩)
      · rcases List.mem_cons.mp ((h x).mp (List.mem_cons_of_mem a hx)) with hxa | hxa
        · subst hxa
          exact absurd (ha x hx) (hr x x (ha x hx))
        · exact hxa
      · rcases List.mem_cons.mp ((h x).mpr (List.mem_cons_of_mem a hx)) with hxa | hxa
        · subst hxa
          exact absurd (hb x hx) (hr x x (hb x hx))
        · exact hxa

/-- The nerve of the category of families of basic intervals is isomorphic to its image. -/
instance isIso_toRange_discs : IsIso (Subcomplex.toRange (IntervalFam.discs.{u} J)) := by
  have hfaithful : (IntervalFam.toFam.{u} J).Faithful := by
    constructor
    intro X Y f g h
    have h₁ := congrArg (fun k => k.1) h
    refine Subtype.ext (Subtype.ext ?_)
    have hne (i : Fin X.colours.card) : ∃ x, x ∈ X.mem i := by
      first
        | exact X.nonempty_mem i
        | exact X.mem_nonempty i
        | exact X.nonempty i
        | exact (X.1.2 i).nonempty
        | exact (X.1.2 i).2.nonempty
        | exact (X.1.2 i).2.1
        | exact (X.1.2 i).2.2
        | exact (X.1.2 i).2.2.1
        | exact (X.1.2 i).2.2.2
        | (have hi := (X.1.2 i).2
           try unfold IntervalFam.mem
           try rcases hi with ⟨hi₁, hi₂⟩
           assumption)
    obtain ⟨⟨⟨a, s⟩, p⟩, q⟩ := f
    obtain ⟨⟨⟨b, t⟩, p'⟩, q'⟩ := g
    obtain rfl : a = b := congrArg Subtype.val h₁
    have hmem (s : Fin Y.colours.card → List (Fin X.colours.card))
        (p : X.colours.IsHom Y.colours (a, s)) (i : Fin X.colours.card)
        (j : Fin Y.colours.card) : i ∈ s j ↔ a i = some j :=
      (p j).2.1 i
    refine Prod.ext rfl (funext fun j => ?_)
    change s j = t j
    refine list_eq_of_pairwise ?_ _ _ (q.2 j) (q'.2 j)
      fun i => (hmem s p i j).trans (hmem t p' i j).symm
    intro i i' hi hi'
    obtain ⟨x, hx⟩ := hne i
    obtain ⟨y, hy⟩ := hne i'
    exact lt_asymm (hi x hx y hy) (hi' y hy x hx)
  have hobj : Function.Injective (IntervalFam.toFam.{u} J).obj := by
    rintro ⟨⟨n, a⟩⟩ ⟨⟨m, b⟩⟩ h
    first
      | injection h with hn hf
      | (injection h with h; injection h with hn hf)
      | (injection h with h; injection h with h; injection h with hn hf)
    obtain rfl : n = m := hn
    have h2 := eq_of_heq hf
    obtain rfl : a = b := by
      funext i
      have h3 := congrArg Subtype.val (congrFun h2 i)
      exact Subtype.ext h3
    rfl
  have hmono : Mono (IntervalFam.discs.{u} J) := by
    have happ (n) : Mono ((IntervalFam.discs.{u} J).app n) :=
      (mono_iff_injective _).mpr fun _ _ h =>
        mapComposableArrows_obj_injective (IntervalFam.toFam.{u} J) hfaithful hobj n.unop.len h
    exact NatTrans.mono_of_mono_app _
  first
    | infer_instance
    | (have := mono_of_mono_fac (Subcomplex.toRange_ι (IntervalFam.discs.{u} J))
       exact isIso_of_mono_of_epi _)

variable (J) in
/-- The functor to `AssocRL` on the nerve of the category of families of basic intervals. -/
@[reassoc]
theorem toRange_comp_toAssocRL : Subcomplex.toRange (IntervalFam.discs.{u} J) ≫
    inv (Subcomplex.toRange (IntervalFam.discs.{u} J)) ≫ nerveMap (IntervalFam.toOperators J) =
    nerveMap (IntervalFam.toOperators J) :=
  IsIso.hom_inv_id_assoc _ _

/-- A map out of `AssocRL` and a map out of the families of disks agree on the intervals of `J` if
and only if they agree on the nerve of the category of families of basic intervals. -/
theorem areNaturallyEquivalentOver_toAssocRL_iff {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}
    {S : assocRL.{u + 1}.1 ⟶ V} {T : (IntervalOp.{u} J).1 ⟶ V} :
    AreNaturallyEquivalentOver q
        ((inv (Subcomplex.toRange (IntervalFam.discs.{u} J)) ≫
          nerveMap (IntervalFam.toOperators J)) ≫ S)
        ((Subcomplex.range (IntervalFam.discs.{u} J)).ι ≫ T) ↔
      AreNaturallyEquivalentOver q (nerveMap (IntervalFam.toOperators J) ≫ S)
        (IntervalFam.discs J ≫ T) := by
  let i := Subcomplex.toRange (IntervalFam.discs.{u} J)
  have h : AreNaturallyEquivalentOver q
        (i ≫ (inv i ≫ nerveMap (IntervalFam.toOperators J)) ≫ S)
        (i ≫ (Subcomplex.range (IntervalFam.discs.{u} J)).ι ≫ T) ↔
      AreNaturallyEquivalentOver q (nerveMap (IntervalFam.toOperators J) ≫ S)
        (IntervalFam.discs J ≫ T) :=
    iff_of_eq (congrArg₂ (AreNaturallyEquivalentOver q)
      ((congrArg (i ≫ ·) (Category.assoc (inv i) (nerveMap (IntervalFam.toOperators J)) S)).trans
        (toRange_comp_toAssocRL_assoc J S)) rfl)
  refine Iff.trans ⟨CatTransfer.areNaturallyEquivalentOver_comp_left i, fun h => ?_⟩ h
  exact (congrArg₂ (AreNaturallyEquivalentOver q) (IsIso.inv_hom_id_assoc i _)
    (IsIso.inv_hom_id_assoc i _)).mp (CatTransfer.areNaturallyEquivalentOver_comp_left (inv i) h)

end ComparisonTheorems.IntervalAlgebra
