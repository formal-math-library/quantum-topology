import Canon.InfinityCat.PrR
import Canon.Bridge.Proofs.HigherCat.Morita.PredicateSpace
import Canon.Lemmas.InfinityCat.CoherentQuasicategory

/-!
# The infinity-categories of presentable infinity-categories

The mapping objects of `PrL` and `PrR` are full simplicial subsets of cores, hence Kan complexes,
so both coherent nerves are quasicategories.

## Main results

* `InfinityCat.kanComplex_inf_fullSubcomplex`.
* `InfinityCat.quasicategory_prL`, `InfinityCat.quasicategory_prR`.

See more: Lurie, *Higher topos theory*, Definition 5.5.3.1.
-/

universe w u

open CategoryTheory SSet Simplicial SimplicialCategory Opposite

namespace InfinityCat

/-- The part of a Kan subcomplex on a set of vertices is a Kan complex. -/
theorem kanComplex_inf_fullSubcomplex {X : SSet.{u}} (A : X.Subcomplex) [KanComplex (A : SSet.{u})]
    (P : Set (X _⦋0⦌)) : KanComplex ((A ⊓ fullSubcomplex X P : X.Subcomplex) : SSet.{u}) := by
  rw [KanComplex.iff]
  intro n i f hf
  rcases n with _ | n
  · obtain ⟨j, hj⟩ : ∃ j : Fin 2, j ≠ i := exists_ne i
    refine ⟨SSet.stdSimplex.σ 0 ≫ f j hj, fun k hk => ?_⟩
    obtain rfl : k = j := by lia
    rw [← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext (SSet.stdSimplex.δ k ≫ _) (𝟙 _),
      Category.id_comp]
  · let g : ∀ j : Fin (n + 3), j ≠ i → (Δ[n + 1] ⟶ (A : SSet.{u})) := fun j hj =>
      f j hj ≫ Subcomplex.homOfLE inf_le_left
    have hg : horn.IsCompatible g := fun j k hj hk hjk => by
      simp only [g, ← Category.assoc, hf j k hj hk hjk]
    obtain ⟨φ, hφ⟩ := KanComplex.iff.1 inferInstance g hg
    have hmem : SSet.yonedaEquiv (φ ≫ A.ι) ∈ (fullSubcomplex X P).obj (op ⦋n + 2⦌) := fun v => by
      obtain ⟨j, hji, hjv⟩ : ∃ j : Fin (n + 3), j ≠ i ∧ j ≠ v.toOrderHom 0 := by
        by_contra h
        push Not at h
        have : (Finset.univ : Finset (Fin (n + 3))).card ≤ ({i, v.toOrderHom 0} : Finset _).card :=
          Finset.card_le_card fun j _ => by
            by_cases hj : j = i
            · simp [hj]
            · simp [h j hj]
        have h2 := this.trans Finset.card_le_two
        simp at h2
      obtain ⟨t, ht⟩ := Fin.exists_succAbove_eq hjv.symm
      have hv : v = SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ t ≫ SimplexCategory.δ j := by
        ext k
        obtain rfl : k = 0 := Subsingleton.elim (α := Fin 1) _ _
        exact congrArg Fin.val ht.symm
      rw [hv, op_comp, Functor.map_comp_apply]
      have h := (SSet.yonedaEquiv (f j hji)).2.2 (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ t)
      have e : (SSet.yonedaEquiv (f j hji)).1 = X.δ j (SSet.yonedaEquiv (φ ≫ A.ι)) := by
        rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hφ j hji, Category.assoc]
        rfl
      rw [e] at h
      exact h
    refine ⟨Subcomplex.lift (φ ≫ A.ι) ?_, fun j hj => ?_⟩
    · rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff]
      exact ⟨(SSet.yonedaEquiv φ).2, hmem⟩
    · rw [← cancel_mono (A ⊓ fullSubcomplex X P).ι, Category.assoc, Subcomplex.lift_ι,
        ← Category.assoc, hφ j hj]
      rfl

/-- The mapping objects of `PrL` are Kan complexes. -/
instance kanComplex_sHom_presentableObj (X Y : PresentableObj.{w, u}) : KanComplex (sHom X Y) :=
  haveI : Quasicategory (sHom X.carrier Y.carrier) :=
    inferInstanceAs (Quasicategory ((ihom X.carrier).obj Y.carrier))
  haveI := kanComplex_core (sHom X.carrier Y.carrier)
  kanComplex_inf_fullSubcomplex _ _

/-- The mapping objects of `PrR` are Kan complexes. -/
instance kanComplex_sHom_presentableObjR (X Y : PresentableObjR.{w, u}) : KanComplex (sHom X Y) :=
  haveI : Quasicategory (sHom X.carrier Y.carrier) :=
    inferInstanceAs (Quasicategory ((ihom X.carrier).obj Y.carrier))
  haveI := kanComplex_core (sHom X.carrier Y.carrier)
  kanComplex_inf_fullSubcomplex _ _

/-- `PrL` is a quasicategory. -/
theorem quasicategory_prL : Quasicategory PrL.{w, u} :=
  CoherentNerve.quasicategory_simplicialNerve

/-- `PrR` is a quasicategory. -/
theorem quasicategory_prR : Quasicategory PrR.{w, u} :=
  CoherentNerve.quasicategory_simplicialNerve

end InfinityCat
