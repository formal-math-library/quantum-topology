import Canon.Lemmas.ComplementaryLemmas.SpectrumHocolim.Basic

/-!
# The terms of a homotopy colimit at initial vertices

Let `j` be an object to which only identities lead. The term at `j` is a retract, as a set, of each
level of the homotopy colimit: a point `(c, t, x)` goes to `x` if all vertices with a positive
coordinate lie at `j`, and to the base point otherwise. Examples are the minimal elements of a
partial order. If the order has one element only, the inclusion of its term is an isomorphism.
-/

open CategoryTheory

universe u

namespace ComplementaryLemmas.spectrumHocolim

/-- The support of the image of a point of a simplex. -/
theorem exists_map_ne_zero {m k : ℕ} (θ : Fin (m + 1) → Fin (k + 1))
    (t : stdSimplex ℝ (Fin (m + 1))) (i : Fin (k + 1)) :
    stdSimplex.map θ t i ≠ 0 ↔ ∃ a, θ a = i ∧ t a ≠ 0 := by
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Ne]
  refine (not_congr (Finset.sum_eq_zero_iff_of_nonneg fun a _ => t.2.1 a)).trans ?_
  simp only [Finset.mem_filter_univ, not_forall]
  exact exists_congr fun a => exists_prop

theorem exists_ne_zero {k : ℕ} (t : stdSimplex ℝ (Fin (k + 1))) : ∃ i, t i ≠ 0 := by
  by_contra h
  push Not at h
  exact zero_ne_one ((Finset.sum_eq_zero fun i _ => h i).symm.trans t.2.2)

section Category

variable {J : Type u} [SmallCategory J] {D : J ⥤ OrthogonalSpectrum.{u}} {j : J}
  (hj : ∀ (i : J) (a : i ⟶ j), ∃ h : i = j, a = eqToHom h)
include hj

/-- A chain that meets `j` begins there. -/
theorem obj_zero_eq {k : ℕ} {c : ComposableArrows J k} {t : stdSimplex ℝ (Fin (k + 1))}
    (h : ∀ i, t i ≠ 0 → c.obj i = j) : c.obj 0 = j :=
  have ⟨i, hi⟩ := exists_ne_zero t
  (hj _ (c.map (homOfLE (Fin.zero_le i)) ≫ eqToHom (h i hi))).1

open Classical in
/-- The retraction of a level to the term at `j`. -/
noncomputable def toMin (n : ℕ) : (spectrumHocolim D).X n → (D.obj j).X n :=
  Level.lift (fun _ c t x => if h : ∀ i, t i ≠ 0 → c.obj i = j then
      (D.map (eqToHom (obj_zero_eq hj h))).f n x else (D.obj j).base n) ((D.obj j).base n)
    (fun m k θ c t x => by
      have e : (∀ i, stdSimplex.map θ t i ≠ 0 → c.obj i = j) ↔
          ∀ i, t i ≠ 0 → (θ.monotone.functor ⋙ c).obj i = j := by
        simp only [exists_map_ne_zero]
        exact ⟨fun h i hi => h _ ⟨i, rfl, hi⟩, by rintro h _ ⟨i, rfl, hi⟩; exact h i hi⟩
      by_cases h : ∀ i, stdSimplex.map θ t i ≠ 0 → c.obj i = j
      · rw [dif_pos h, dif_pos (e.1 h)]
        have := congrArg (fun f => (D.map f).f n x) (hj _ (c.map (homOfLE (Fin.zero_le (θ 0))) ≫
          eqToHom (obj_zero_eq hj (e.1 h)))).2.symm
        exact this.trans (congrArg (fun f => MatrixGroupSpectrum.Hom.f f n x) (D.map_comp _ _))
      · rw [dif_neg h, dif_neg (mt e.2 h)])
    fun k c t => by
      split_ifs with h
      exacts [(D.map _).f_base n, rfl]

theorem toMin_inclusion (n : ℕ) (x : (D.obj j).X n) :
    toMin hj n ((inclusion D j).f n x) = x :=
  (dif_pos fun _ _ => rfl).trans
    (congrArg (fun f => MatrixGroupSpectrum.Hom.f f n x) (D.map_id j))

/-- If only identities lead to `j`, then the term at `j` lies in the homotopy colimit. -/
theorem inclusion_injective_of_forall_eq (n : ℕ) : Function.Injective ((inclusion D j).f n) :=
  Function.LeftInverse.injective (toMin_inclusion hj n)

end Category

variable {J : Type u} [PartialOrder J] {D : J ⥤ OrthogonalSpectrum.{u}}

/-- The term at a minimal element lies in the homotopy colimit. -/
theorem inclusion_injective {j : J} (hj : IsMin j) (n : ℕ) :
    Function.Injective ((inclusion D j).f n) :=
  inclusion_injective_of_forall_eq
    (fun _ a => ⟨hj.eq_of_le (leOfHom a), Subsingleton.elim _ _⟩) n

theorem map_self {i : J} (a : i ⟶ i) (n : ℕ) (y : (D.obj i).X n) : (D.map a).f n y = y := by
  rw [Subsingleton.elim a (𝟙 i), D.map_id]
  rfl

/-- The homotopy colimit over one point. -/
theorem isIso_inclusion [Subsingleton J] (j : J) : IsIso (inclusion D j) := by
  let s : D ⟶ (Functor.const J).obj (D.obj j) :=
    { app := fun k => D.map (homOfLE (Subsingleton.elim k j).le)
      naturality := fun _ _ _ => (D.map_comp _ _).symm.trans
        ((congrArg D.map (Subsingleton.elim _ _)).trans (Category.comp_id _).symm) }
  refine ⟨desc s, (inclusion_desc s j).trans
    ((congrArg D.map (Subsingleton.elim _ (𝟙 j))).trans (D.map_id j)), ?_⟩
  refine hom_ext fun n k c t x => ?_
  have key (c' : ComposableArrows J k) (e : c' = c) (y : (D.obj (c'.obj 0)).X n)
      (hy : (D.map (homOfLE (Subsingleton.elim (c'.obj 0) (c.obj 0)).le)).f n y = x) :
      mk c' t y = mk c t x := by
    subst e
    rw [← hy, map_self]
  obtain rfl : j = c.obj 0 := Subsingleton.elim _ _
  let θ : Fin (k + 1) →o Fin (0 + 1) := OrderHom.const _ 0
  change mk (D := D) (ComposableArrows.mk₀ (c.obj 0)) (stdSimplex.vertex 0)
    ((s.app (c.obj 0)).f n x) = mk c t x
  have e : stdSimplex.vertex 0 = stdSimplex.map θ t :=
    Subsingleton.elim (α := stdSimplex ℝ (Fin 1)) _ _
  rw [e]
  refine (mk_simplex θ (ComposableArrows.mk₀ (c.obj 0)) t _).trans (key _ ?_ _ ?_)
  · exact CategoryTheory.Functor.ext (fun _ => Subsingleton.elim _ _)
      fun _ _ _ => Subsingleton.elim _ _
  · exact (map_self _ n _).trans ((map_self _ n _).trans (map_self _ n x))

end ComplementaryLemmas.spectrumHocolim
