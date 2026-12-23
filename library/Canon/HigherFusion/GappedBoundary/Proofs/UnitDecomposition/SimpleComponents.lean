/-
Linear endofunctors that cut the identity into its values at simple objects.
-/
import Canon.Lemmas.Semisimple.Completeness
import Canon.Other.Proofs.Lemmas.Category.Split.Extension
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# The identity as a biproduct of functors that each fix one simple object

Let every object of a linear category be a finite sum of members of an orthogonal family with
scalar endomorphisms.

* `HigherFusion.exists_biproduct_id`: endofunctors, each fixing one member and killing the
  others, sum to the identity.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Semisimple

namespace HigherFusion

universe w v u

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  {ι : Type*} {X : ι → C}

/-- Linear endofunctors of which the `j`-th fixes the `j`-th member and kills the others have the
identity as their biproduct. -/
theorem exists_biproduct_id [Fintype ι] (o : HomOrthogonal X)
    (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i))
    (hdec : ∀ Z, Nonempty (Decomposition X Z)) (T : ι → C ⥤ C) [∀ j, (T j).Additive]
    [∀ j, (T j).Linear k] (hd : ∀ j, Nonempty ((T j).obj (X j) ≅ X j))
    (ho : ∀ i j, i ≠ j → IsZero ((T j).obj (X i))) :
    ∃ (a : ∀ j, T j ⟶ 𝟭 C) (b : ∀ j, 𝟭 C ⟶ T j), (∀ j, a j ≫ b j = 𝟙 (T j)) ∧
      (∀ i j, i ≠ j → a i ≫ b j = 0) ∧ ∑ j, b j ≫ a j = 𝟙 (𝟭 C) := by
  classical
  have htot : ∀ (F : C ⥤ C) [F.Additive] Z (d : Decomposition X Z),
      ∑ j, F.map (d.π j) ≫ F.map (d.ι j) = 𝟙 (F.obj Z) := fun F _ Z d => by
    simp only [← F.map_comp, ← F.map_sum, d.total, F.map_id]
  have hext : ∀ {F G : C ⥤ C} [F.Additive] {η η' : F ⟶ G},
      (∀ i, η.app (X i) = η'.app (X i)) → η = η' := fun {F} _ _ _ _ h =>
    Canon.natTrans_ext_of_decomposition (fun Z => (hdec Z).elim fun d =>
      ⟨Fin d.n, inferInstance, d.idx, d.π, d.ι, htot F Z d⟩) h
  have hex : ∀ (F G : C ⥤ C) [F.Additive] [G.Additive] [F.Linear k] [G.Linear k]
      (φ : ∀ i, F.obj (X i) ⟶ G.obj (X i)), ∃ α : F ⟶ G, ∀ i, α.app (X i) = φ i :=
    fun F G _ _ _ _ φ => Canon.exists_natTrans_of_decomposition (fun Z => (hdec Z).elim fun d =>
      ⟨Fin d.n, inferInstance, d.idx, d.π, d.ι, htot F Z d, htot G Z d⟩) φ fun a b g => by
        by_cases hab : a = b
        · subst hab
          obtain ⟨c, rfl⟩ := hs a g
          simp [Functor.map_smul, Linear.smul_comp, Linear.comp_smul]
        · rw [o.eq_zero hab g, F.map_zero, G.map_zero, zero_comp, comp_zero]
  let e := fun j => (hd j).some
  choose a ha using fun j => hex (T j) (𝟭 C) fun i => if h : i = j then
    eqToHom (congrArg (T j).obj (congrArg X h)) ≫ (e j).hom ≫ eqToHom (congrArg X h.symm) else 0
  choose b hb using fun j => hex (𝟭 C) (T j) fun i => if h : i = j then
    eqToHom (congrArg X h) ≫ (e j).inv ≫
      eqToHom (congrArg (T j).obj (congrArg X h.symm)) else 0
  refine ⟨a, b, fun j => hext fun i => ?_, fun i j h => hext fun l => ?_, hext fun i => ?_⟩
  · by_cases h : i = j
    · subst h
      simp [ha, hb]
    · exact (ho i j h).eq_of_src _ _
  · by_cases hl : l = i
    · subst hl
      simp [ha, hb, h]
    · exact (ho l i hl).eq_of_src _ _
  · rw [NatTrans.app_sum, Finset.sum_eq_single i (fun j _ hj => by simp [ha, hb, Ne.symm hj])
      (fun h => absurd (Finset.mem_univ i) h)]
    simp [ha, hb]

end HigherFusion
