/-
Modules with a free generator on every open.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.Totalisation
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.SubquotientCoherent
import Mathlib.RingTheory.Flat.Basic

/-!
# Modules with a free generator on every open

Let every open `U` have a section of weight `m U` that generates a module freely on the opens
inside `U`.  Then the sum of the weights of the module on each open is free of rank one, and a
morphism out of the module is a choice of sections that satisfy the relations between the
generators on pairs of opens.

## Main results

* `AlgebraicGeometry.GradedRingDiagram.exists_hom_of_freeGenerators`
* `AlgebraicGeometry.GradedRingDiagram.flat_tot_of_freeGenerator`
-/

open CategoryTheory LaurentPolynomial LaurentCoaction DirectSum

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P : Type} [Preorder P] {X : GradedRingDiagram P} {L M : X.Modules}

/-- Outside the opens inside its source a morphism is zero. -/
theorem Site.eq_zero_of_not_le {A B : X.Site} (f : A ⟶ B) (h : ¬A.pos ≤ B.pos) : f = 0 :=
  Subtype.ext (f.2.2 h)

/-- **A morphism out of a module with free generators** is given by sections satisfying their
relations. -/
theorem exists_hom_of_freeGenerators (m : P → ℤ) (x : ∀ U, L.obj.obj (⟨U, m U⟩ : X.Site))
    (hx : ∀ (U : P) (A : X.Site), U ≤ A.pos →
      Function.Bijective fun f : (⟨U, m U⟩ : X.Site) ⟶ A => L.obj.map f (x U))
    (y : ∀ U, M.obj.obj (⟨U, m U⟩ : X.Site))
    (hy : ∀ (U V : P) (h : U ≤ V) (r r' : X.ring V),
      r • totRes L h (totOf L U (m U) (x U)) = r' • totOf L V (m V) (x V) →
        r • totRes M h (totOf M U (m U) (y U)) = r' • totOf M V (m V) (y V)) :
    ∃ φ : L ⟶ M, ∀ U, φ.hom.app ⟨U, m U⟩ (x U) = y U := by
  have hrel {A B : X.Site} (f : (⟨A.pos, m A.pos⟩ : X.Site) ⟶ A) (g : A ⟶ B)
      (f' : (⟨B.pos, m B.pos⟩ : X.Site) ⟶ B) (h : A.pos ≤ B.pos)
      (he : L.obj.map (f ≫ g) (x A.pos) = L.obj.map f' (x B.pos)) :
      M.obj.map (f ≫ g) (y A.pos) = M.obj.map f' (y B.pos) := by
    obtain ⟨V, e⟩ := B
    refine DirectSum.of_injective (β := fun d : ℤ => M.obj.obj (⟨V, d⟩ : X.Site)) e ?_
    change totOf M V e _ = totOf M V e _
    rw [← smul_totRes_totOf h, ← smul_totRes_totOf le_rfl, totRes_self]
    refine hy _ _ h _ _ ?_
    rw [← totRes_self (totOf L V (m V) (x V)), smul_totRes_totOf h, smul_totRes_totOf le_rfl, he]
  let e (A : X.Site) : ((⟨A.pos, m A.pos⟩ : X.Site) ⟶ A) ≃ L.obj.obj A :=
    Equiv.ofBijective _ (hx A.pos A le_rfl)
  let value (A : X.Site) (s : L.obj.obj A) : M.obj.obj A := M.obj.map ((e A).symm s) (y A.pos)
  have hval (A : X.Site) (f : (⟨A.pos, m A.pos⟩ : X.Site) ⟶ A) :
      value A (L.obj.map f (x A.pos)) = M.obj.map f (y A.pos) :=
    congrArg (fun f => M.obj.map f (y A.pos)) ((e A).symm_apply_apply f)
  have hvalue (A : X.Site) : ∃ l : L.obj.obj A →ₗ[ℂ] M.obj.obj A, ∀ s, l s = value A s := by
    refine ⟨{ toFun := value A, map_add' := fun s t => ?_, map_smul' := fun r s => ?_ }, fun _ => rfl⟩
    · obtain ⟨f, rfl⟩ := (hx A.pos A le_rfl).2 s
      obtain ⟨g, rfl⟩ := (hx A.pos A le_rfl).2 t
      rw [← LinearMap.add_apply, ← ModuleCat.hom_add, ← Functor.map_add, hval, hval, hval,
        Functor.map_add]
      rfl
    · obtain ⟨f, rfl⟩ := (hx A.pos A le_rfl).2 s
      have hs (N : X.Modules) (z : N.obj.obj (⟨A.pos, m A.pos⟩ : X.Site)) :
          N.obj.map (r • f) z = r • N.obj.map f z := by
        rw [show N.obj.map (r • f) = r • N.obj.map f by simpa using N.property r f 0]
        rfl
      rw [← hs, hval, hval, hs, RingHom.id_apply]
  choose l hl using hvalue
  refine ⟨⟨{ app := fun A => ModuleCat.ofHom (l A), naturality := fun A B g => ?_ }⟩, fun U => ?_⟩
  · refine ModuleCat.hom_ext (LinearMap.ext fun s => ?_)
    show l B (L.obj.map g s) = M.obj.map g (l A s)
    rw [hl, hl]
    obtain ⟨f, rfl⟩ := (hx A.pos A le_rfl).2 s
    obtain ⟨f', hf'⟩ := (hx B.pos B le_rfl).2 (L.obj.map g (L.obj.map f (x A.pos)))
    rw [← hf', hval, hval]
    by_cases h : A.pos ≤ B.pos
    · rw [map_comp_elem]
      exact (hrel f g f' h ((map_comp_elem L f g (x A.pos)).symm.trans hf'.symm)).symm
    · have : f' = 0 := by
        refine (hx B.pos B le_rfl).1 (hf'.trans ?_)
        rw [Site.eq_zero_of_not_le g h]
        simp
      rw [this, Site.eq_zero_of_not_le g h, Functor.map_zero, Functor.map_zero]
      rfl
  · show l _ (x U) = y U
    rw [hl]
    conv_lhs => arg 2; rw [show x U = L.obj.map (𝟙 (⟨U, m U⟩ : X.Site)) (x U) by simp]
    rw [hval, M.obj.map_id]
    rfl

/-- A free generator is not killed by any function. -/
theorem injective_smul_totOf_of_freeGenerator {U : P} {m : ℤ}
    (x : L.obj.obj (⟨U, m⟩ : X.Site))
    (hx : ∀ e, Function.Bijective fun f : (⟨U, m⟩ : X.Site) ⟶ ⟨U, e⟩ => L.obj.map f x) :
    Function.Injective (LinearMap.toSpanSingleton (X.ring U) (Tot L U) (totOf L U m x)) := by
  refine (injective_iff_map_eq_zero _).2 fun r hr => ?_
  have hr' : ∀ d, (X.coaction U r).coeff d = 0 := fun d => by
    have h0 := congrArg (fun z : Tot L U => z (d + m)) hr
    simp only [LinearMap.toSpanSingleton_apply, smul_totOf_apply] at h0
    have h1 : homComponent (X := X) le_rfl m (d + m) r = 0 :=
      (hx (d + m)).1 (h0.trans (by simp))
    have h2 : (X.coaction U r).coeff (d + m - m) = 0 := congrArg Subtype.val h1
    rwa [add_sub_cancel_right] at h2
  rw [← sum_coeff_coaction r]
  exact Finset.sum_eq_zero fun d _ => hr' d

/-- **The sum of the weights at an open with a free generator is free of rank one.** -/
theorem flat_tot_of_freeGenerator {U : P} {m : ℤ} (x : L.obj.obj (⟨U, m⟩ : X.Site))
    (hx : ∀ e, Function.Bijective fun f : (⟨U, m⟩ : X.Site) ⟶ ⟨U, e⟩ => L.obj.map f x) :
    Module.Flat (X.ring U) ((totFunctor U).obj L) := by
  let l : X.ring U →ₗ[X.ring U] Tot L U :=
    LinearMap.toSpanSingleton (X.ring U) (Tot L U) (totOf L U m x)
  have hl : Function.Bijective l := by
    refine ⟨injective_smul_totOf_of_freeGenerator x hx, fun z => ?_⟩
    · induction z using DirectSum.induction_on with
      | zero => exact ⟨0, map_zero _⟩
      | add a b ha hb =>
        obtain ⟨⟨r, rfl⟩, ⟨r', rfl⟩⟩ := And.intro ha hb
        exact ⟨r + r', map_add _ _ _⟩
      | of e s =>
        obtain ⟨f, rfl⟩ := (hx e).2 s
        refine ⟨f.1, ?_⟩
        show f.1 • totOf L U m x = totOf L U e (L.obj.map f x)
        rw [← smul_totRes_totOf le_rfl f x, totRes_self]
  exact Module.Flat.of_linearEquiv (LinearEquiv.ofBijective l hl).symm

end AlgebraicGeometry.GradedRingDiagram
