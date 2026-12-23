/-
Values of a presented 2-category and substitution of its generators.
-/
import Canon.Lemmas.Bicategory.PresentedSubst
import Canon.Lemmas.Bicategory.PresentedUniversal

/-!
# Values and substitution of generators

If the generators of one presented 2-category are sent to combinations of diagrams of another one,
values for the second 2-category give values for the first one. This file shows that the first
2-category is then evaluated by substitution, and that a strict 2-functor from the second
2-category has these values after the substitution.

## Main definitions

* `PresentedBicategory.Values.restrict`: the values of the generators that are substituted.

## Main results

* `PresentedBicategory.Values.eval_subst`: the value of a substituted combination of diagrams.
* `PresentedBicategory.valuesOf_substFunctor_comp`: the values of a substitution followed by a
  strict `k`-linear 2-functor.
-/

noncomputable section

open CategoryTheory Bicategory

namespace PresentedBicategory

universe u₁ u₂ u₃ u₃' u₄ w v u

variable {X : Type u₁} {L : Type u₂} {G : Type u₃} {G' : Type u₃'} {act : L → X → X}
  {reg : G → X} {dom cod : G → List L} {reg' : G' → X} {dom' cod' : G' → List L} {k : Type u₄}
  [CommRing k] {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]

namespace Values

/-- The values of generators that stand for combinations of diagrams of other generators. -/
abbrev restrict (E : Values act reg' dom' cod' B) (θ : G → PreCell k L G') :
    Values act reg dom cod B where
  obj := E.obj
  map := E.map
  cell g h := E.eval h rfl (θ g)

variable [BicategoryLinear k B] (E : Values act reg' dom' cod' B) {θ : G → PreCell k L G'}

/-- The value of a substituted combination of diagrams. -/
theorem eval_subst (hθ : ∀ g, θ g ∈ cells k act reg' dom' cod' (reg g) (dom g) (cod g))
    {x y : List L} {a b : X} (hx : wordAct act x a = b) (hy : wordAct act y a = b)
    {m : PreCell k L G} (hm : m ∈ cells k act reg dom cod a x y) :
    E.eval hx hy (subst θ m) = (E.restrict θ : Values act reg dom cod B).eval hx hy m := by
  induction hm using Submodule.span_induction with
  | zero => simp
  | add m m' _ _ h h' => simp only [map_add, h, h']
  | smul c m _ h => simp only [map_smul, h]
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    induction d generalizing x with
    | nil =>
      cases hd
      simp only [List.map_nil, List.prod_nil, map_one, eval_one]
    | cons l d ih =>
      obtain ⟨u, g, v⟩ := l
      obtain ⟨hg, hw, rfl, hd⟩ := hd
      have hc := wordAct_step (l := (u, g, v)) ⟨hg, hw, rfl⟩ hx
      have hg' : θ g ∈ cells k act reg' dom' cod' (wordAct act v a) (dom g) (cod g) := by
        rw [← hg]
        exact hθ g
      have h₁ := whisk_mem_cells u v hg'
      have h₂ := subst_prod_mem_cells hθ hd
      have h₃ : FreeAlgebra.ι k (u, g, v) ∈
          cells k act reg dom cod a (u ++ dom g ++ v) (u ++ cod g ++ v) :=
        ι_mem_cells ⟨hg, hw, rfl, rfl⟩
      rw [List.map_cons, List.prod_cons, map_mul, subst_ι, E.eval_mul hx hc hy h₁ h₂, ih hc hd,
        eval_mul _ hx hc hy h₃ (prod_mem_cells hd)]
      have ht := wordAct_left hg hc
      have h₄ : wordAct act (dom g) (wordAct act v a) = wordAct act (cod g) (reg g) := hg ▸ hw
      have h₅ : wordAct act (cod g) (wordAct act v a) = wordAct act (cod g) (reg g) := by rw [hg]
      refine congrArg (· ≫ _) (eq_of_heq (HEq.trans ?_ (eval_ι _ hx hc hg hw rfl rfl ht).symm))
      rw [E.eval_whisk rfl ht h₄ h₅ hx hc hg']
      refine (eqToHom_conj_cell_heq _ _ _).trans ?_
      have key (c : X) (hc : reg g = c) (hv : wordAct act v a = c)
          (h : wordAct act (dom g) c = wordAct act (cod g) (reg g))
          (h' : wordAct act (cod g) c = wordAct act (cod g) (reg g)) :
          E.word v hv ◁ (E.eval h h' (θ g) ▷ E.word u ht) ≍
            E.word v hg.symm ◁ (E.eval hw rfl (θ g) ▷ E.word u ht) := by
        subst hc
        rfl
      exact key _ hg rfl h₄ h₅

end Values

variable {R : X → List L → List L → Set (PreCell k L G)}
  {R' : X → List L → List L → Set (PreCell k L G')}
  {Φ : StrictPseudofunctor (PresentedBicategory k act reg' dom' cod' R') B} {θ : G → PreCell k L G'}
  (hθ : ∀ g, θ g ∈ cells k act reg' dom' cod' (reg g) (dom g) (cod g))
  (hR : ∀ a x y ρ, ρ ∈ R a x y → ρ ∈ cells k act reg dom cod a x y →
    subst θ ρ ∈ ideal k act reg' dom' cod' R' a x y)

/-- The values under a substitution followed by a strict `k`-linear 2-functor. -/
theorem valuesOf_substFunctor_comp (hΦ : Φ.toPseudofunctor.IsLinear k) :
    valuesOf ((substFunctor θ hθ hR).comp Φ) = (valuesOf Φ).restrict θ := by
  refine Values.ext_of_heq (fun _ => rfl) (fun _ _ => HEq.rfl) fun g h => ?_
  have e : subst θ (FreeAlgebra.ι k ([], g, [])) = θ g := by simp
  refine (eqToHom_conj_cell_heq _ _ _).trans ?_
  refine (map₂_cell_heq hΦ (subst θ (FreeAlgebra.ι k ([], g, []))) ?_).trans ?_
  rw [e]
  rfl

omit [Bicategory.Strict B] in
/-- A substitution followed by a strict `k`-linear 2-functor is `k`-linear. -/
theorem isLinear_substFunctor_comp (hΦ : Φ.toPseudofunctor.IsLinear k) :
    ((substFunctor θ hθ hR).comp Φ).toPseudofunctor.IsLinear k where
  additive a b := by
    have := hΦ.additive (mk a.as) (mk b.as)
    exact ⟨fun {f g η ζ} => (congrArg Φ.map₂
      ((Hom₂.substMap θ hθ hR a.as f.1 g.1).map_add η ζ)).trans
        ((Φ.mapFunctor (mk a.as) (mk b.as)).map_add)⟩
  linear a b := by
    have := hΦ.linear (mk a.as) (mk b.as)
    exact ⟨fun {f g} η c => (congrArg Φ.map₂
      ((Hom₂.substMap θ hθ hR a.as f.1 g.1).map_smul c η)).trans
        ((Φ.mapFunctor (mk a.as) (mk b.as)).map_smul c _)⟩

end PresentedBicategory
