/-
Cartesian morphisms of lettered families.
-/
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.SmallFamilies

/-!
# Cartesian morphisms of lettered families

A cartesian morphism of lettered families forgets no point; over a module colour it has one
point, over an algebra colour one for each letter over its letter.  So it keeps the module colour
and the pullback of an inert morphism along the letters is inert (Lurie, *Higher algebra*,
2.2.4).

## Main results

* `FieldTheoryResults.DefectTriple.LetteredFamily.length_fibre_of_isStronglyCartesian`.
* `FieldTheoryResults.DefectTriple.LetteredFamily.family_eq_moduleColour_of_isStronglyCartesian`.
* `FieldTheoryResults.DefectTriple.LetterFibre.isInertHom_of_cartesian_square`.
-/

universe u

open CategoryTheory InfinityCat InfinityCat.leftModuleOperad ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple

open SplitFamily

/-- A list is not longer than its expansion by lists with a member. -/
theorem length_le_flatMap {α β : Type} (L : List α) (F : α → List β) (h : ∀ a ∈ L, F a ≠ []) :
    L.length ≤ (L.flatMap F).length := by
  induction L with
  | nil => exact Nat.le_refl 0
  | cons a L ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have := List.length_pos_of_ne_nil (h a List.mem_cons_self)
    have := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    omega

/-- An expansion by lists with at most one member that is as long as the list has one member
everywhere. -/
theorem length_eq_one_of_flatMap {α β : Type} (L : List α) (F : α → List β)
    (h : ∀ a ∈ L, (F a).length ≤ 1) (e : (L.flatMap F).length = L.length) :
    ∀ a ∈ L, (F a).length = 1 := by
  have key : ∀ L : List α, (∀ a ∈ L, (F a).length ≤ 1) → (L.flatMap F).length ≤ L.length := by
    intro L h
    induction L with
    | nil => exact Nat.le_refl 0
    | cons a L ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons]
      have := h a List.mem_cons_self
      have := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
      omega
  induction L with
  | nil => exact fun _ h' => absurd h' List.not_mem_nil
  | cons a L ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons] at e
    have h₁ := h a List.mem_cons_self
    have h' : ∀ b ∈ L, (F b).length ≤ 1 := fun b hb => h b (List.mem_cons_of_mem _ hb)
    have h₂ := key L h'
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · omega
    · exact ih h' (by omega) b hb

/-- Isomorphisms of split families have one point over each. -/
theorem length_fibre_hom {X Y : SplitFamily.{u}} (e : X ≅ Y) :
    (∀ t, (e.hom.hom.1.1.fibre t).length = 1) ∧ ∀ i, e.hom.hom.1.1.map i ≠ none := by
  have h₁ : ∀ t, (e.hom.hom.1.1.fibre t).flatMap e.inv.hom.1.1.fibre = [t] := fun t =>
    congrArg (fun k : Y ⟶ Y => k.hom.1.1.fibre t) e.inv_hom_id
  have h₂ : ∀ i, (e.inv.hom.1.1.fibre i).flatMap e.hom.hom.1.1.fibre = [i] := fun i =>
    congrArg (fun k : X ⟶ X => k.hom.1.1.fibre i) e.hom_inv_id
  have hne : ∀ i, e.inv.hom.1.1.fibre i ≠ [] := fun i h => by
    have := h₂ i
    rw [h] at this
    simp at this
  refine ⟨fun t => le_antisymm ((length_le_flatMap _ _ fun i _ => hne i).trans ?_) ?_, fun i => ?_⟩
  · rw [h₁ t]
    exact le_rfl
  · refine List.length_pos_of_ne_nil fun h => ?_
    have := h₁ t
    rw [h] at this
    simp at this
  · intro h
    obtain ⟨s, -, hs⟩ := List.mem_flatMap.1 ((h₂ i).symm ▸ List.mem_singleton_self i)
    exact Option.some_ne_none _ (((e.hom.hom.1.1.mem_fibre i s).1 hs).symm.trans h)

namespace LetteredFamily

/-- A selection that selects all of a list has its length. -/
theorem length_filterMap_of_forall {α β : Type} (f : α → Option β) :
    ∀ L : List α, (∀ a ∈ L, f a ≠ none) → (L.filterMap f).length = L.length
  | [], _ => rfl
  | a :: L, h => by
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 (h a List.mem_cons_self)
    rw [List.filterMap_cons_some hb, List.length_cons, List.length_cons,
      length_filterMap_of_forall f L fun a' ha' => h a' (List.mem_cons_of_mem _ ha')]

/-- The lists of a cartesian morphism. -/
theorem length_fibre_of_isStronglyCartesian {x y : LetteredFamily.{u}} (φ : x ⟶ y)
    {R S : Letters.{u}} (f : R ⟶ S) [toLetters.IsStronglyCartesian f φ] :
    (∀ i, φ.onFamily.hom.1.1.map i ≠ none) ∧
      (∀ t ∈ y.family.obj.points.2, (φ.onFamily.hom.1.1.fibre t).length = 1) ∧
      ∀ t l, y.label t = some l →
        (φ.onFamily.hom.1.1.fibre t).length = (φ.onLetters.hom.fibre l).length := by
  classical
  subst_hom_lift toLetters f φ
  have := isStronglyCartesian_liftMap y φ.onLetters
  have : toLetters.IsStronglyCartesian φ.onLetters φ :=
    (inferInstance : toLetters.IsStronglyCartesian (toLetters.map φ) φ)
  let e : x ≅ lift y φ.onLetters :=
    Functor.IsCartesian.domainUniqueUpToIso toLetters φ.onLetters (liftMap y φ.onLetters) φ
  have he : e.hom ≫ liftMap y φ.onLetters = φ :=
    Functor.IsCartesian.fac toLetters φ.onLetters (liftMap y φ.onLetters) φ
  have hfam : ∀ t, φ.onFamily.hom.1.1.fibre t =
      (liftFibre y φ.onLetters t).flatMap e.hom.onFamily.hom.1.1.fibre := fun t =>
    congrArg (fun k : x ⟶ y => k.onFamily.hom.1.1.fibre t) he.symm
  obtain ⟨h₁, h₂⟩ := length_fibre_hom (toFamily.mapIso e)
  have hlen : ∀ t, (φ.onFamily.hom.1.1.fibre t).length = (liftFibre y φ.onLetters t).length :=
    fun t => by
      rw [hfam t, List.length_flatMap]
      refine (congrArg List.sum (List.map_congr_left (g := fun _ => 1) fun p _ => h₁ p)).trans ?_
      exact (congrArg List.sum List.map_const').trans ((List.sum_replicate ..).trans (mul_one _))
  refine ⟨fun i h => ?_, fun t ht => ?_, fun t l hl => ?_⟩
  · have := congrArg (fun k : x ⟶ y => k.onFamily.hom.1.1.map i) he
    obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 (h₂ i)
    change (e.hom.onFamily.hom.1.1.map i).bind _ = _ at this
    rw [show e.hom.onFamily.hom.1.1.map i = some p from hp] at this
    exact Option.some_ne_none _ (this.trans h)
  · rw [hlen t, liftFibre, dif_pos ht]
    rfl
  · rw [hlen t, liftFibre, dif_neg (y.notMem_of_label_eq hl)]
    have e' : (y.exists_label_eq (y.notMem_of_label_eq hl)).choose = l :=
      Option.some.inj ((y.exists_label_eq (y.notMem_of_label_eq hl)).choose_spec.symm.trans hl)
    rw [e']
    refine length_filterMap_of_forall _ _ fun k hk => ?_
    rw [dif_pos ⟨t, l, (φ.onLetters.hom.mem_fibre k l).1 hk, hl⟩]
    exact Option.some_ne_none _

/-- The lists of the letters of a morphism over a morphism of letters are those of the latter. -/
theorem length_fibre_onLetters {x y : LetteredFamily.{u}} (φ : x ⟶ y) {R S : Letters.{u}}
    (g : R ⟶ S) [toLetters.IsHomLift g φ] (hy : y.letters = S) (l : Fin y.letters.down) :
    (φ.onLetters.hom.fibre l).length =
      (g.hom.fibre (Fin.cast (congrArg (fun T : Letters.{u} => T.down) hy) l)).length := by
  subst_hom_lift toLetters g φ
  rfl

/-- The source of a cartesian morphism to a module colour is one. -/
theorem family_eq_moduleColour_of_isStronglyCartesian {x y : LetteredFamily.{u}} (φ : x ⟶ y)
    {R S : Letters.{u}} (f : R ⟶ S) [toLetters.IsStronglyCartesian f φ]
    (hy : y.family = moduleColour) : x.family = moduleColour := by
  obtain ⟨h₁, h₂, -⟩ := length_fibre_of_isStronglyCartesian φ f
  have hone : ∀ t t' : Points y.family, t = t' := by
    rw [hy]
    exact fun t t' => Subsingleton.elim (α := Fin 1) t t'
  have hmem : ∀ t : Points y.family, t ∈ y.family.obj.points.2 := by
    rw [hy]
    exact fun t => Set.mem_univ _
  obtain ⟨t⟩ : Nonempty (Points y.family) := by rw [hy]; exact ⟨(0 : Fin 1)⟩
  obtain ⟨l, s, hls, hs, -⟩ := φ.onFamily.hom.1.1.exists_fibre_eq (hmem t)
  refine eq_moduleColour s (fun i => ?_) hs
  obtain ⟨t', ht'⟩ := Option.ne_none_iff_exists'.1 (h₁ i)
  have hi := (φ.onFamily.hom.1.1.mem_fibre i t).2 (hone t' t ▸ ht')
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 (h₂ t (hmem t))
  have hs' : s ∈ φ.onFamily.hom.1.1.fibre t :=
    hls ▸ List.mem_append_right _ (List.mem_singleton_self s)
  rw [ha] at hi hs'
  exact (List.mem_singleton.1 hi).trans (List.mem_singleton.1 hs').symm

end LetteredFamily

namespace LetterFibre

variable {S S' : Letters.{u}}

/-- **The pullback of an inert morphism is inert.** -/
theorem isInertHom_of_cartesian_square {a b : LetterFibre S'} {a₀ b₀ : LetterFibre S}
    (g : S' ⟶ S) (α : a.1 ⟶ a₀.1) (β : b.1 ⟶ b₀.1)
    [LetteredFamily.toLetters.IsStronglyCartesian g α]
    [LetteredFamily.toLetters.IsStronglyCartesian g β] (h : a ⟶ b) (f : a₀ ⟶ b₀)
    (sq : h.1 ≫ β = α ≫ f.1) (hf : IsInertHom f) : IsInertHom h := by
  intro p
  obtain ⟨hα, hα₁, hα₂⟩ := LetteredFamily.length_fibre_of_isStronglyCartesian α g
  obtain ⟨hβ, hβ₁, hβ₂⟩ := LetteredFamily.length_fibre_of_isStronglyCartesian β g
  obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 (hβ p)
  have hp : p ∈ β.onFamily.hom.1.1.fibre t := (β.onFamily.hom.1.1.mem_fibre p t).2 ht
  obtain ⟨i, hi⟩ := hf t
  have hlist : (β.onFamily.hom.1.1.fibre t).flatMap (fibreList h) =
      α.onFamily.hom.1.1.fibre i := by
    have := congrArg (fun k : a.1 ⟶ b₀.1 => k.onFamily.hom.1.1.fibre t) sq
    change (β.onFamily.hom.1.1.fibre t).flatMap (fibreList h) =
      (fibreList f t).flatMap α.onFamily.hom.1.1.fibre at this
    rw [hi, List.flatMap_singleton] at this
    exact this
  refine List.length_eq_one_iff.1 ?_
  by_cases hmt : t ∈ b₀.1.family.obj.points.2
  · obtain ⟨l, s, e, hs, -⟩ := exists_fibreList_eq f ((letterOf_eq_none_iff _ _).2 hmt)
    obtain ⟨rfl, rfl⟩ : l = [] ∧ s = i := by
      rw [hi] at e
      obtain ⟨h₁, h₂⟩ := List.append_inj' (s₁ := ([] : List (Pts a₀))) (t₁ := [i]) e rfl
      exact ⟨h₁.symm, (List.singleton_inj.1 h₂).symm⟩
    obtain ⟨p', hp'⟩ := List.length_eq_one_iff.1 (hβ₁ t hmt)
    rw [hp'] at hp hlist
    rw [List.mem_singleton.1 hp, ← List.flatMap_singleton (fibreList h) p', hlist]
    exact hα₁ _ ((letterOf_eq_none_iff _ _).1 hs)
  · refine length_eq_one_of_flatMap _ _ (fun p' hp' => ?_) ?_ p hp
    · obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.1 fun e =>
        LetteredFamily.notMem_of_mem_fibre β.onFamily hmt hp' ((letterOf_eq_none_iff b p').1 e)
      rcases hL : fibreList h p' with _ | ⟨j, L⟩
      · exact Nat.zero_le 1
      · have := fibreList_eq_of_mem h (hL ▸ List.mem_cons_self : j ∈ fibreList h p') hl
        rw [hL] at this
        rw [this]
        exact le_rfl
    · rw [hlist]
      obtain ⟨l, hl⟩ := b₀.1.exists_label_eq hmt
      have hil := letterOf_of_mem_fibreList f (hi ▸ List.mem_singleton_self i)
        (l := Fin.cast (congrArg (fun T : Letters.{u} => T.down) b₀.2) l)
        (Option.map_eq_some_iff.2 ⟨l, hl, rfl⟩)
      obtain ⟨l', hl', e⟩ := Option.map_eq_some_iff.1 hil
      refine (hα₂ i l' hl').trans (Eq.trans ?_ (hβ₂ t l hl).symm)
      exact (LetteredFamily.length_fibre_onLetters α g a₀.2 l').trans
        ((congrArg (fun k => (g.hom.fibre k).length) e).trans
          (LetteredFamily.length_fibre_onLetters β g b₀.2 l).symm)

end LetterFibre

end FieldTheoryResults.DefectTriple

end
