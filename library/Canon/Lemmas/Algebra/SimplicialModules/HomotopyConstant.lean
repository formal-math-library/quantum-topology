import Canon.Lemmas.Algebra.SimplicialModules.GradedSum
import Mathlib.Algebra.FiveLemma

/-!
# Complexes of simplicial modules with homotopy-constant homology

A presheaf of modules over a simplicial ring has bijective operators when every simplicial
operator is bijective.  Such presheaves are closed under isomorphisms and satisfy the five lemma.
The homology presheaves of a complex have bijective operators exactly when every operator is
bijective on the homology of the sum of its degrees.

## Main results

* `SimplicialDifferential.hasBijectiveOperators_of_exact`: the five lemma.
* `SimplicialDifferential.hasBijectiveOperators_homology_iff`.
-/

universe u

open CategoryTheory Opposite Simplicial

namespace SimplicialDifferential

variable {A : SimplicialObject CommRingCat.{u}}

/-- Every simplicial operator of the presheaf is bijective. -/
def HasBijectiveOperators (P : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)) : Prop :=
  ∀ {p p' : SimplexCategoryᵒᵖ} (θ : p ⟶ p'), Function.Bijective (P.map θ)

/-- A simplicial operator as an additive map between the modules of the two levels. -/
noncomputable abbrev operatorHom (P : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat))
    {p p' : SimplexCategoryᵒᵖ} (θ : p ⟶ p') : P.obj p →+ P.obj p' where
  toFun x := P.map θ x
  map_zero' := map_zero (P.map θ).hom
  map_add' := map_add (P.map θ).hom

theorem HasBijectiveOperators.of_iso
    {P Q : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)} (e : P ≅ Q)
    (h : HasBijectiveOperators P) : HasBijectiveOperators Q := by
  intro p p' θ
  have hb : ∀ p, Function.Bijective (e.hom.app p) := fun p =>
    ConcreteCategory.bijective_of_isIso
      ((PresheafOfModules.evaluation (A ⋙ forget₂ CommRingCat RingCat) p).map e.hom)
  have hc : (Q.map θ) ∘ (e.hom.app p) = (e.hom.app p') ∘ (P.map θ) :=
    funext fun x => (PresheafOfModules.naturality_apply e.hom θ x).symm
  exact ((hb p).of_comp_iff _).1 (hc ▸ (hb p').comp (h θ))

/-- **The five lemma for presheaves with bijective operators.** -/
theorem hasBijectiveOperators_of_exact
    {a b c d e : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)} {f₁ : a ⟶ b}
    {f₂ : b ⟶ c} {f₃ : c ⟶ d} {f₄ : d ⟶ e} {w₁ : f₁ ≫ f₂ = 0} {w₂ : f₂ ≫ f₃ = 0}
    {w₃ : f₃ ≫ f₄ = 0} (h₁ : (ShortComplex.mk f₁ f₂ w₁).Exact)
    (h₂ : (ShortComplex.mk f₂ f₃ w₂).Exact) (h₃ : (ShortComplex.mk f₃ f₄ w₃).Exact)
    (ha : HasBijectiveOperators a) (hb : HasBijectiveOperators b) (hd : HasBijectiveOperators d)
    (he : HasBijectiveOperators e) : HasBijectiveOperators c := by
  intro p p' θ
  let F := fun p => PresheafOfModules.evaluation.{u} (A ⋙ forget₂ CommRingCat RingCat) p
  have hex : ∀ {P Q R : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)} {f : P ⟶ Q}
      {g : Q ⟶ R} {w : f ≫ g = 0}, (ShortComplex.mk f g w).Exact → ∀ p,
        Function.Exact (f.app p).hom.toAddMonoidHom (g.app p).hom.toAddMonoidHom :=
    fun h p => (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 (h.map (F p))
  have hn : ∀ {P Q : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)} (f : P ⟶ Q),
      (f.app p').hom.toAddMonoidHom.comp (P.map θ).hom.toAddMonoidHom =
        (Q.map θ).hom.toAddMonoidHom.comp (f.app p).hom.toAddMonoidHom :=
    fun f => AddMonoidHom.ext fun x => PresheafOfModules.naturality_apply f θ x
  exact AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
    (f₁.app p).hom.toAddMonoidHom (f₂.app p).hom.toAddMonoidHom (f₃.app p).hom.toAddMonoidHom
    (f₄.app p).hom.toAddMonoidHom (f₁.app p').hom.toAddMonoidHom (f₂.app p').hom.toAddMonoidHom
    (f₃.app p').hom.toAddMonoidHom (f₄.app p').hom.toAddMonoidHom
    (a.map θ).hom.toAddMonoidHom (b.map θ).hom.toAddMonoidHom (c.map θ).hom.toAddMonoidHom
    (d.map θ).hom.toAddMonoidHom (e.map θ).hom.toAddMonoidHom (hn f₁) (hn f₂) (hn f₃) (hn f₄)
    (hex h₁ p) (hex h₂ p) (hex h₃ p) (hex h₁ p') (hex h₂ p') (hex h₃ p') (ha θ).2 (hb θ) (hd θ)
    (he θ).1

variable {M : ModuleComplex A}

/-- An operator of a homology presheaf is bijective exactly when the operator is, on the cycles
modulo boundaries. -/
theorem bijective_homology_map_iff {p p' : SimplexCategoryᵒᵖ} (θ : p ⟶ p') (n : ℤ) :
    Function.Bijective ((M.homology n).map θ) ↔
      (∀ z : (M.X n).obj p', (M.d n (n - 1)).app p' z = 0 →
        ∃ (x : (M.X n).obj p) (w : (M.X (n + 1)).obj p'),
          (M.d n (n - 1)).app p x = 0 ∧ z = operatorHom (M.X n) θ x + (M.d (n + 1) n).app p' w) ∧
      ∀ (x : (M.X n).obj p) (w : (M.X (n + 1)).obj p'), (M.d n (n - 1)).app p x = 0 →
        (M.X n).map θ x = (M.d (n + 1) n).app p' w →
          ∃ y : (M.X (n + 1)).obj p, x = (M.d (n + 1) n).app p y := by
  let τ := PresheafOfModules.restriction (R := A ⋙ forget₂ CommRingCat RingCat) θ
  have hiff : QuasiIsoAt ((NatTrans.mapHomologicalComplex τ (ComplexShape.down ℤ)).app M) n ↔
      Function.Bijective ((M.homology n).map θ) := by
    rw [quasiIsoAt_iff, ShortComplex.quasiIso_iff]
    change IsIso (ShortComplex.homologyMap ((M.sc n).mapNatTrans τ)) ↔ _
    rw [ShortComplex.homologyMap_mapNatTrans, isIso_comp_left_iff, isIso_comp_right_iff]
    exact ConcreteCategory.isIso_iff_bijective _
  rw [← hiff]
  exact HomologicalComplex.moduleCat_quasiIsoAt_iff _ (n + 1) n (n - 1)
    ((ComplexShape.down ℤ).prev_eq' rfl) ((ComplexShape.down ℤ).next_eq' (sub_add_cancel n 1))

/-- **The homology presheaves have bijective operators exactly when the operators are bijective
on the homology of the sums of the degrees.** -/
theorem hasBijectiveOperators_homology_iff :
    (∀ n, HasBijectiveOperators (M.homology n)) ↔
      ∀ (p p' : SimplexCategoryᵒᵖ) (θ : p ⟶ p'),
        IsHomologyEquiv ((sumDifferential M).app p).hom.toAddMonoidHom
          ((sumDifferential M).app p').hom.toAddMonoidHom
          ((sumModule M).presheaf.map θ).hom := by
  have hd : ∀ (p : SimplexCategoryᵒᵖ) (n : ℤ) (v : (M.X (n + 1)).obj p),
      (sumDifferential M).app p (sumOf M p (n + 1) v) =
        sumOf M p n ((M.d (n + 1) n).app p v) := fun p n v => by
    have key : ∀ (j : ℤ) (_ : j = n), sumOf M p j ((M.d (n + 1) j).app p v) =
        sumOf M p n ((M.d (n + 1) n).app p v) := by
      rintro j rfl
      rfl
    exact (sumDifferential_sumOf p (n + 1) v).trans (key _ (add_sub_cancel_right n 1))
  have hm : ∀ {p p' : SimplexCategoryᵒᵖ} (θ : p ⟶ p') (n : ℤ) (v : (M.X n).obj p),
      (sumModule M).map θ (sumOf M p n v) = sumOf M p' n ((M.X n).map θ v) :=
    fun θ n v => (DirectSum.map_of (fun n => ((M.X n).presheaf.map θ).hom) n v :)
  refine ⟨fun h p p' θ => ?_, fun h n p p' θ => (bijective_homology_map_iff θ n).2 ?_⟩
  · have h' := fun n => (bijective_homology_map_iff θ n).1 (h n θ)
    refine ⟨fun y hy => ?_, fun x hx ⟨z, hz⟩ => ?_⟩
    · choose x w hx hw using fun n => (h' n).1 (sumPart M p' n y)
        ((sumPart_sumDifferential_sub M p' y n).symm.trans
          ((congrArg (sumPart M p' (n - 1)) hy).trans (map_zero _)))
      obtain ⟨S, hS⟩ := exists_eq_sum_sumOf M p' y
      refine ⟨∑ n ∈ S, sumOf M p n (x n), ?_, -∑ n ∈ S, sumOf M p' (n + 1) (w n), ?_⟩
      · refine (map_sum _ _ _).trans (Finset.sum_eq_zero fun n _ => ?_)
        exact (sumDifferential_sumOf p n (x n)).trans
          ((congrArg (sumOf M p (n - 1)) (hx n)).trans (map_zero _))
      · change (sumDifferential M).app p' (-∑ n ∈ S, sumOf M p' (n + 1) (w n)) =
          operatorHom (sumModule M) θ (∑ n ∈ S, sumOf M p n (x n)) - y
        rw [map_neg, map_sum, map_sum]
        conv_rhs => rw [hS, ← Finset.sum_sub_distrib]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun n _ => ?_
        change -(sumDifferential M).app p' (sumOf M p' (n + 1) (w n)) =
          operatorHom (sumModule M) θ (sumOf M p n (x n)) - sumOf M p' n (sumPart M p' n y)
        rw [hd, show operatorHom (sumModule M) θ (sumOf M p n (x n)) =
          sumOf M p' n (operatorHom (M.X n) θ (x n)) from hm θ n (x n), ← map_sub, hw n,
          ← map_neg]
        congr 1
        abel
    · choose w hw using fun n => (h' n).2 (sumPart M p n x) (sumPart M p' (n + 1) z)
        ((sumPart_sumDifferential_sub M p x n).symm.trans
          ((congrArg (sumPart M p (n - 1)) hx).trans (map_zero _)))
        ((sumPart_map M θ x n).symm.trans ((congrArg (sumPart M p' n) hz).symm.trans
          (sumPart_sumDifferential M p' z n)))
      obtain ⟨S, hS⟩ := exists_eq_sum_sumOf M p x
      refine ⟨∑ n ∈ S, sumOf M p (n + 1) (w n), ?_⟩
      rw [map_sum]
      conv_rhs => rw [hS]
      refine Finset.sum_congr rfl fun n _ => ?_
      exact (hd p n (w n)).trans (congrArg (sumOf M p n) (hw n).symm)
  · obtain ⟨hs, hi⟩ := h p p' θ
    refine ⟨fun z hz => ?_, fun x w hx hw => ?_⟩
    · obtain ⟨x, hx, w, hw⟩ := hs (sumOf M p' n z) ((sumDifferential_sumOf p' n z).trans
        ((congrArg (sumOf M p' (n - 1)) hz).trans (map_zero _)))
      refine ⟨sumPart M p n x, -sumPart M p' (n + 1) w, ?_, ?_⟩
      · exact (sumPart_sumDifferential_sub M p x n).symm.trans
          ((congrArg (sumPart M p (n - 1)) hx).trans (map_zero _))
      · have e : (M.d (n + 1) n).app p' (sumPart M p' (n + 1) w) =
            operatorHom (M.X n) θ (sumPart M p n x) - z :=
          (sumPart_sumDifferential M p' w n).symm.trans ((congrArg (sumPart M p' n) hw).trans
            ((map_sub _ _ _).trans
              (congrArg₂ (· - ·) (sumPart_map M θ x n) (sumPart_sumOf_same M p' n z))))
        rw [map_neg, e]
        abel
    · obtain ⟨y, hy⟩ := hi (sumOf M p n x) ((sumDifferential_sumOf p n x).trans
          ((congrArg (sumOf M p (n - 1)) hx).trans (map_zero _)))
        ⟨sumOf M p' (n + 1) w, (hd p' n w).trans ((congrArg (sumOf M p' n) hw).symm.trans
          (hm θ n x).symm)⟩
      exact ⟨sumPart M p (n + 1) y, (sumPart_sumOf_same M p n x).symm.trans
        ((congrArg (sumPart M p n) hy).symm.trans (sumPart_sumDifferential M p y n))⟩

end SimplicialDifferential
