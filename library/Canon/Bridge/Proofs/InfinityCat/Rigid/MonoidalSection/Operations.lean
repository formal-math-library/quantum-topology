import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.HomotopyCoCartesian
import Canon.InfinityCat.LaxSymmetricMonoidalFunctor
import Canon.InfinityCat.PrLTensor
import Canon.InfinityCat.PresentablyMonoidal
import Canon.Lemmas.InfinityCat.CatInftyTimes.Product
import Canon.Lemmas.InfinityCat.CommutativeModules.SegalPartition
import Canon.Lemmas.InfinityCat.Multilinear.Basic
import Canon.Lemmas.InfinityCat.PiLift
import Canon.Lemmas.InfinityCat.Proofs.CocontinuousTransfer
import Canon.Lemmas.InfinityCat.SymmetricMonoidalOfValues
import Canon.Lemmas.InfinityCat.TransportTensor

/-!
# The transports of a presentably symmetric monoidal infinity-category are operators

The Segal equivalences identify the fibre over `{*, 1, …, n}` with the power of the underlying
infinity-category.  The functor associated to an inert map is then a projection, and the one
associated to the fold map a multiplication of `n` variables that preserves small colimits in
each of them, by induction from two variables.  So the functor associated to any map `a` of
pointed finite sets is, in the component `j`, the multiplication of the variables that `a` sends
to `j`.

See more: Lurie, *Higher algebra*, Proposition 2.4.1.7 and Remark 4.8.1.9.

## Main results

* `InfinityCat.SymmetricMonoidalInfinityCategory.exists_isMultilinear_transport`: the operator of a
  transport, for given Segal equivalences.
* `InfinityCat.SymmetricMonoidalInfinityCategory.exists_segal_operations`: the Segal equivalences
  under which all transports are operators.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat

/-- Natural equivalences of the components give one of the maps into the product of a family. -/
theorem AreNaturallyEquivalent.piSSet_lift {ι : Type} {A : SSet.{u}} {Z : ι → SSet.{u}}
    {f g : ∀ i, A ⟶ Z i} (h : ∀ i, AreNaturallyEquivalent (f i) (g i)) :
    AreNaturallyEquivalent (piSSetLift f) (piSSetLift g) := by
  have : IsIso (Pi.lift fun i => piSSetProj (X := Z) i) :=
    isIso_pi_lift_of_bijective _ _ (fun d x y hxy => funext hxy) fun d z => ⟨z, fun i => rfl⟩
  have e : ∀ k : ∀ i, A ⟶ Z i,
      piSSetLift k = Pi.lift k ≫ inv (Pi.lift fun i => piSSetProj (X := Z) i) := fun k => by
    rw [IsIso.eq_comp_inv]
    refine Pi.hom_ext _ _ fun i => ?_
    rw [Category.assoc, Pi.lift_π, piSSetLift_proj, Pi.lift_π]
  rw [e f, e g]
  exact (AreNaturallyEquivalent.pi_lift h).comp_right _

/-- An equivalence into a product is one into the product of the family. -/
theorem isEquivalence_piSSetLift_of_pi_lift {ι : Type} {A : SSet.{u}} {Z : ι → SSet.{u}}
    [∀ i, Quasicategory (Z i)] {f : ∀ i, A ⟶ Z i} (h : IsEquivalence (Pi.lift f)) :
    IsEquivalence (piSSetLift f) := by
  have : IsIso (Pi.lift fun i => piSSetProj (X := Z) i) :=
    isIso_pi_lift_of_bijective _ _ (fun d x y hxy => funext hxy) fun d z => ⟨z, fun i => rfl⟩
  have : Quasicategory (∏ᶜ Z) := h.2.1
  have e : piSSetLift f = Pi.lift f ≫ inv (Pi.lift fun i => piSSetProj (X := Z) i) := by
    rw [IsIso.eq_comp_inv]
    refine Pi.hom_ext _ _ fun i => ?_
    rw [Category.assoc, Pi.lift_π, piSSetLift_proj, Pi.lift_π]
  rw [e]
  exact h.comp (isEquivalence_of_isIso _)

namespace SymmetricMonoidalInfinityCategory

variable (C : SymmetricMonoidalInfinityCategory.{u})

/-- The power of the underlying infinity-category. -/
abbrev power (n : ℕ) : SSet.{u} :=
  piSSet fun _ : Fin n => (underlying C.proj : SSet.{u})

/-- The variables at the values of a map of indices. -/
abbrev reindex {k n : ℕ} (e : Fin k → Fin n) : C.power n ⟶ C.power k :=
  piSSetLift fun q => piSSetProj (X := fun _ : Fin n => (underlying C.proj : SSet.{u})) (e q)

/-- The underlying presentable infinity-category. -/
abbrev underlyingObj (hC : C.IsPresentablySymmetricMonoidal.{w}) : PresentableObj.{w, u} :=
  ⟨(underlying C.proj : SSet.{u}), hC.1⟩

/-- The family of copies of the underlying infinity-category. -/
abbrev powerFamily (hC : C.IsPresentablySymmetricMonoidal.{w}) (n : ℕ) :
    PresentableFamily.{w, u} :=
  ⟨n, fun _ => C.underlyingObj hC⟩

variable {C} {G : ∀ n, Fin n → ((fibre C.proj (NFin.pt n) : SSet.{u}) ⟶ fibre C.proj (NFin.pt 1))}
  (hG : ∀ n i, IsAssociatedFunctor C.proj (NFin.rho n i) (G n i))

include hG in
/-- The functor at a map that keeps the points in the image of an injection and folds them is
the multiplication of these variables. -/
theorem areNaturallyEquivalent_partial_fold {μ : ∀ k, C.power k ⟶ (underlying C.proj : SSet.{u})}
    {k n : ℕ} (e : Fin k → Fin n) (he : Function.Injective e)
    (hμ : ∀ F, IsAssociatedFunctor C.proj (NFin.fold k) F →
      AreNaturallyEquivalent F (piSSetLift (G k) ≫ μ k))
    (β : FinPtd.of.{u} n ⟶ FinPtd.of 1) (hβ : ∀ q, β (e q) = some (0 : Fin 1))
    (hβ' : ∀ i, (∀ q, e q ≠ i) → β i = none)
    {H : (fibre C.proj (NFin.pt n) : SSet.{u}) ⟶ fibre C.proj (NFin.pt 1)}
    (hH : IsAssociatedFunctor C.proj (nerve.edgeMk β) H) :
    AreNaturallyEquivalent H (piSSetLift (G n) ≫ C.reindex e ≫ μ k) := by
  have hc := C.isSymmetricMonoidal.isCoCartesianFibration
  have := hc.1
  have : ∀ v, Quasicategory (fibre C.proj v : SSet.{u}) := fun _ => quasicategory_fibre _ _
  have : InnerFibration (Y := nerve FinPtd.{u}) C.proj := hc.1
  have : ∀ l, Quasicategory
      (fibre (S := nerve FinPtd.{u}) C.proj (nerveEquiv.symm (FinPtd.of.{u} l)) : SSet.{u}) :=
    fun _ => quasicategory_fibre _ _
  classical
  let ι : FinPtd.of.{u} n ⟶ FinPtd.of k := fun i =>
    if h : ∃ q, e q = i then some h.choose else none
  have hι : ∀ q, ι (e q) = some q := fun q => by
    have h : ∃ q', e q' = e q := ⟨q, rfl⟩
    exact (dif_pos h).trans (congrArg some (he h.choose_spec))
  have hι' : ∀ i, (∀ q, e q ≠ i) → ι i = none := fun i h =>
    dif_neg fun ⟨q, hq⟩ => h q hq
  obtain ⟨P, hP⟩ := hc.exists_isAssociatedFunctor (nerve.edgeMk ι)
  obtain ⟨Φ, hΦ⟩ := hc.exists_isAssociatedFunctor (NFin.fold.{u} k)
  have h₁ : ∀ q, AreNaturallyEquivalent (P ≫ G k q) (G n (e q)) := fun q => by
    refine IsAssociatedFunctor.areNaturallyEquivalent_comp hc ?_ hP (hG k q) (hG n (e q))
    refine funext fun i => ?_
    change (ι i).bind (FinPtd.rho k q) = FinPtd.rho n (e q) i
    by_cases h : ∃ q', e q' = i
    · obtain ⟨q', rfl⟩ := h
      rw [hι, Option.bind_some]
      simp only [FinPtd.rho, he.eq_iff]
    · rw [hι' i fun q' hq' => h ⟨q', hq'⟩, Option.bind_none]
      exact (if_neg (c := i = e q) fun hi => h ⟨q, hi.symm⟩).symm
  have h₂ : AreNaturallyEquivalent (P ≫ piSSetLift (G k)) (piSSetLift (G n) ≫ C.reindex e) := by
    have := AreNaturallyEquivalent.piSSet_lift h₁
    exact this
  have h₃ : AreNaturallyEquivalent (P ≫ Φ) H := by
    refine IsAssociatedFunctor.areNaturallyEquivalent_comp hc ?_ hP hΦ hH
    refine funext fun i => ?_
    change (ι i).bind (FinPtd.fold k) = β i
    by_cases h : ∃ q', e q' = i
    · obtain ⟨q', rfl⟩ := h
      rw [hι, Option.bind_some, hβ]
      rfl
    · rw [hι' i fun q' hq' => h ⟨q', hq'⟩, hβ' i fun q' hq' => h ⟨q', hq'⟩, Option.bind_none]
  have h₄ := (h₃.symm.trans ((hμ Φ hΦ).comp_left P))
  refine h₄.trans ?_
  have h₅ := h₂.comp_right (μ k)
  rw [Category.assoc, Category.assoc] at h₅
  exact h₅

section

variable (hC : C.IsPresentablySymmetricMonoidal.{w})
  (hE : ∀ n, IsEquivalence (piSSetLift (G n)))
  {μ : ∀ k, C.power k ⟶ (underlying C.proj : SSet.{u})}
  (hμ : ∀ k F, IsAssociatedFunctor C.proj (NFin.fold k) F →
    AreNaturallyEquivalent F (piSSetLift (G k) ≫ μ k))

include hG hC hμ in
/-- The multiplication of two variables preserves small colimits in each of them. -/
theorem preservesColimitsSeparately_two : PreservesColimitsSeparately.{w} (μ 2) := by
  obtain ⟨Φ, hΦ⟩ := C.isSymmetricMonoidal.isCoCartesianFibration.exists_isAssociatedFunctor
    (NFin.fold.{u} 2)
  let U : SSet.{u} := (underlying C.proj : SSet.{u})
  let j : U ⊗ U ⟶ C.power 2 := piSSetLift ![fst U U, snd U U]
  have hj : lift (G 2 0) (G 2 1) ≫ j = piSSetLift (G 2) := piSSet_hom_ext fun i => by
    rw [Category.assoc, piSSetLift_proj, piSSetLift_proj]
    fin_cases i
    · exact lift_fst _ _
    · exact lift_snd _ _
  have hT : C.IsTensorProduct (j ≫ μ 2) := by
    refine ⟨Φ, G 2, hΦ, hG 2, ?_⟩
    rw [← Category.assoc, hj]
    exact hμ 2 Φ hΦ
  obtain ⟨h₁, h₂⟩ := hC.2 _ hT
  intro i x
  fin_cases i
  · have e : piSSetInsert (X := fun _ : Fin 2 => U) (0 : Fin 2) x =
        lift (𝟙 U) (SSet.const (x 1 (by decide))) ≫ j := piSSet_hom_ext fun l => by
      rw [Category.assoc, piSSetLift_proj]
      fin_cases l
      · exact (piSSetInsert_proj_self _ _).trans (lift_fst _ _).symm
      · exact (piSSetInsert_proj_of_ne _ _ (i' := (1 : Fin 2)) (by decide)).trans
          (lift_snd _ _).symm
    change SSet.PreservesSmallColimits.{w} (piSSetInsert (0 : Fin 2) x ≫ μ 2)
    rw [e, Category.assoc]
    exact h₁ _
  · have e : piSSetInsert (X := fun _ : Fin 2 => U) (1 : Fin 2) x =
        lift (SSet.const (x 0 (by decide))) (𝟙 U) ≫ j := piSSet_hom_ext fun l => by
      rw [Category.assoc, piSSetLift_proj]
      fin_cases l
      · exact (piSSetInsert_proj_of_ne _ _ (i' := (0 : Fin 2)) (by decide)).trans
          (lift_fst _ _).symm
      · exact (piSSetInsert_proj_self _ _).trans (lift_snd _ _).symm
    change SSet.PreservesSmallColimits.{w} (piSSetInsert (1 : Fin 2) x ≫ μ 2)
    rw [e, Category.assoc]
    exact h₂ _

include hG hC hE hμ in
/-- **The multiplication of any number of variables preserves small colimits in each of them.** -/
theorem preservesColimitsSeparately_power :
    ∀ k, PreservesColimitsSeparately.{w} (μ k) := by
  intro k
  induction k with
  | zero => exact fun i => i.elim0
  | succ k ih =>
    have hc := C.isSymmetricMonoidal.isCoCartesianFibration
    have := hc.1
    have : ∀ v, Quasicategory (fibre C.proj v : SSet.{u}) := fun _ => quasicategory_fibre _ _
    have : InnerFibration (Y := nerve FinPtd.{u}) C.proj := hc.1
    have : ∀ l, Quasicategory
      (fibre (S := nerve FinPtd.{u}) C.proj (nerveEquiv.symm (FinPtd.of.{u} l)) : SSet.{u}) :=
      fun _ => quasicategory_fibre _ _
    let γ : FinPtd.of.{u} (k + 1) ⟶ FinPtd.of 2 := fun i =>
      some (if i = Fin.last k then (1 : Fin 2) else 0)
    obtain ⟨P, hP⟩ := hc.exists_isAssociatedFunctor (nerve.edgeMk γ)
    obtain ⟨Φ, hΦ⟩ := hc.exists_isAssociatedFunctor (NFin.fold.{u} (k + 1))
    obtain ⟨Φ₂, hΦ₂⟩ := hc.exists_isAssociatedFunctor (NFin.fold.{u} 2)
    let β : FinPtd.of.{u} (k + 1) ⟶ FinPtd.of 1 := γ ≫ FinPtd.rho 2 0
    obtain ⟨H, hH⟩ := hc.exists_isAssociatedFunctor (nerve.edgeMk β)
    have hlast : ∀ q : Fin k, q.castSucc ≠ Fin.last k := fun q => q.castSucc_ne_last
    have h₀ : AreNaturallyEquivalent (P ≫ G 2 0)
        (piSSetLift (G (k + 1)) ≫ C.reindex Fin.castSucc ≫ μ k) := by
      refine (IsAssociatedFunctor.areNaturallyEquivalent_comp hc (rfl : _ = β) hP (hG 2 0) hH).trans
        (areNaturallyEquivalent_partial_fold hG Fin.castSucc (Fin.castSucc_injective k) (hμ k) β
          (fun q => ?_) (fun i h => ?_) hH)
      · change (γ q.castSucc).bind (FinPtd.rho 2 0) = _
        simp only [γ, if_neg (hlast q), Option.bind_some, FinPtd.rho, if_pos]
      · obtain rfl : i = Fin.last k := by
          by_contra hi
          exact h (i.castPred hi) (Fin.castSucc_castPred i hi)
        change (γ (Fin.last k)).bind (FinPtd.rho 2 0) = _
        simp only [γ, if_pos, Option.bind_some, FinPtd.rho]
        rfl
    have h₁ : AreNaturallyEquivalent (P ≫ G 2 1) (G (k + 1) (Fin.last k)) := by
      refine IsAssociatedFunctor.areNaturallyEquivalent_comp hc (funext fun i => ?_) hP (hG 2 1)
        (hG (k + 1) (Fin.last k))
      change (γ i).bind (FinPtd.rho 2 1) = FinPtd.rho (k + 1) (Fin.last k) i
      by_cases hi : i = Fin.last k
      · simp only [γ, hi, if_pos, Option.bind_some, FinPtd.rho]
      · simp only [γ, if_neg hi, Option.bind_some, FinPtd.rho]
        rfl
    let r : Fin 2 → (C.power (k + 1) ⟶ (underlying C.proj : SSet.{u})) :=
      ![C.reindex Fin.castSucc ≫ μ k, piSSetProj (Fin.last k)]
    have h₂ : AreNaturallyEquivalent (P ≫ piSSetLift (G 2))
        (piSSetLift (G (k + 1)) ≫ piSSetLift r) := by
      refine AreNaturallyEquivalent.piSSet_lift
        (Z := fun _ : Fin 2 => (underlying C.proj : SSet.{u}))
        (f := fun i => P ≫ G 2 i) (g := fun i => piSSetLift (G (k + 1)) ≫ r i) fun i => ?_
      fin_cases i
      · exact h₀
      · exact h₁
    have h₃ : AreNaturallyEquivalent Φ (P ≫ Φ₂) :=
      (IsAssociatedFunctor.areNaturallyEquivalent_comp hc
        (funext fun i => rfl : γ ≫ FinPtd.fold 2 = FinPtd.fold (k + 1)) hP hΦ₂ hΦ).symm
    have h₄ : AreNaturallyEquivalent (piSSetLift r ≫ μ 2) (μ (k + 1)) := by
      refine (hE (k + 1)).cancel_left ?_
      have h := h₂.comp_right (μ 2)
      rw [Category.assoc, Category.assoc] at h
      exact ((h.symm.trans ((hμ 2 Φ₂ hΦ₂).comp_left P).symm).trans h₃.symm).trans (hμ _ Φ hΦ)
    have hsep : PreservesColimitsSeparately.{w} (piSSetLift r ≫ μ 2) := by
      refine preservesColimitsSeparately_lift_comp r (preservesColimitsSeparately_two hG hC hμ)
        (fun i => if i = Fin.last k then (1 : Fin 2) else 0) (fun i x => ?_) (fun i x p hp => ?_)
      · by_cases hi : i = Fin.last k
        · subst hi
          simp only [if_pos]
          exact (congrArg SSet.PreservesSmallColimits.{w} (piSSetInsert_proj_self _ x)).mpr
            (PresentableObj.preservesSmallColimits_id _)
        · obtain ⟨q, rfl⟩ : ∃ q : Fin k, q.castSucc = i :=
            ⟨i.castPred hi, Fin.castSucc_castPred i hi⟩
          simp only [if_neg hi]
          exact (congrArg SSet.PreservesSmallColimits.{w} ((Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ μ k) (piSSetInsert_comp_reindex Fin.castSucc
              (Fin.castSucc_injective k) q x)))).mpr (ih _ _)
      · by_cases hi : i = Fin.last k
        · subst hi
          rw [if_pos rfl] at hp
          obtain rfl : p = 0 := by omega
          exact ⟨_, (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ μ k)
            (piSSetInsert_comp_reindex_of_ne Fin.castSucc _ hlast x)).trans (SSet.const_comp _ _))⟩
        · rw [if_neg hi] at hp
          obtain rfl : p = 1 := by omega
          exact ⟨_, piSSetInsert_proj_of_ne i x (Ne.symm hi)⟩
    obtain ⟨_, hU⟩ := hC.1
    exact fun i x => preservesSmallColimits_of_areNaturallyEquivalent
      (fun _ hK => hU.hasColimitsOfShape hK) (hsep i x) (h₄.comp_left _)

end

include hG in
/-- The functor at an inert map is the projection to the points that it keeps. -/
theorem exists_universal_of_inert (hC : C.IsPresentablySymmetricMonoidal.{w}) {n m : ℕ}
    (a : FinPtd.of.{u} n ⟶ FinPtd.of m)
    (F : (fibre C.proj (NFin.pt n) : SSet.{u}) ⟶ fibre C.proj (NFin.pt m))
    (hF : IsAssociatedFunctor C.proj (nerve.edgeMk a) F) (ha : FinPtd.IsInert a) :
    ∃ e : (show PresentableFamily.subcategory.{w, u}.Obj from C.powerFamily hC n) ⟶
        (show PresentableFamily.subcategory.{w, u}.Obj from C.powerFamily hC m),
      PresentableFamily.IsUniversalHom e ∧ CatFamily.index e.1 = a ∧
        AreNaturallyEquivalent (F ≫ piSSetLift (G m))
          (piSSetLift (G n) ≫ CatFamily.productHom e.1) := by
  have hc := C.isSymmetricMonoidal.isCoCartesianFibration
  have := hc.1
  have : ∀ v, Quasicategory (fibre C.proj v : SSet.{u}) := fun _ => quasicategory_fibre _ _
  choose i hi hiu using ha
  let U : SSet.{u} := (underlying C.proj : SSet.{u})
  let σ : ∀ j : Fin m, Unit → {q : Fin n // a q = some j} := fun j _ => ⟨i j, hi j⟩
  have hσ : ∀ j, Function.Bijective (σ j) := fun j =>
    ⟨fun _ _ _ => rfl, fun b => ⟨(), Subtype.ext (hiu j b.1 b.2).symm⟩⟩
  let p : ∀ j : Fin m, (piSSet fun _ : {q : Fin n // a q = some j} => U) ⟶ U :=
    fun j => piSSetProj ⟨i j, hi j⟩
  let e := PrLTensor.familyHom (fun _ : Fin n => C.underlyingObj hC)
    (fun _ : Fin m => C.underlyingObj hC) a p fun j q x => by
      obtain rfl : q = ⟨i j, hi j⟩ := Subtype.ext (hiu j q.1 q.2)
      exact (congrArg SSet.PreservesSmallColimits.{w} (piSSetInsert_proj_self _ x)).mpr
        (PresentableObj.preservesSmallColimits_id _)
  have hop : ∀ j, CatFamily.operation e.1 j = p j := CatFamily.operation_homMk
    (X := PresentableFamily.toCatFamily (C.powerFamily hC n))
    (Y := PresentableFamily.toCatFamily (C.powerFamily hC m)) a p
  refine ⟨e, fun j => ?_, rfl, ?_⟩
  · refine cast (congrArg (fun r => IsUniversalMultilinear.{w} r) ?_)
      (isUniversalMultilinear_reindex.{w} (X := fun _ : {q : Fin n // a q = some j} => U) (hσ j))
    exact congrArg piSSetLift (funext fun _ => (hop j).symm)
  · have h : ∀ j, AreNaturallyEquivalent (F ≫ G m j) (G n (i j)) := fun j => by
      refine IsAssociatedFunctor.areNaturallyEquivalent_comp hc (funext fun q => ?_) hF (hG m j)
        (hG n (i j))
      change (a q).bind (FinPtd.rho m j) = FinPtd.rho n (i j) q
      by_cases hq : q = i j
      · subst hq
        rw [hi j, Option.bind_some]
        simp [FinPtd.rho]
      · refine Eq.trans ?_ (if_neg hq).symm
        rcases haq : a q with - | l
        · rfl
        · exact if_neg fun hl => hq (hiu j q (haq.trans (congrArg some hl)))
    have key : piSSetLift (G n) ≫ CatFamily.productHom e.1 =
        piSSetLift fun j => G n (i j) := by
      refine piSSet_hom_ext fun j => ?_
      exact congrArg (fun φ => piSSetLift (G n) ≫
        (piSSetLift fun q : {q : Fin n // a q = some j} => piSSetProj q.1) ≫ φ) (hop j)
    exact (congrArg (AreNaturallyEquivalent _) key).mpr (AreNaturallyEquivalent.piSSet_lift h)

include hG in
/-- **The functor at any map of pointed finite sets is an operator**, which multiplies the
variables with the same image. -/
theorem exists_isMultilinear_transport (hC : C.IsPresentablySymmetricMonoidal.{w})
    (hE : ∀ n, IsEquivalence (piSSetLift (G n))) {n m : ℕ} (a : FinPtd.of.{u} n ⟶ FinPtd.of m)
    (F : (fibre C.proj (NFin.pt n) : SSet.{u}) ⟶ fibre C.proj (NFin.pt m))
    (hF : IsAssociatedFunctor C.proj (nerve.edgeMk a) F) :
    ∃ o : PresentableFamily.toCatFamily (C.powerFamily hC n) ⟶
        PresentableFamily.toCatFamily (C.powerFamily hC m),
      CatFamily.index o = a ∧ PresentableFamily.IsMultilinear.{w} o ∧
        AreNaturallyEquivalent (F ≫ piSSetLift (G m))
          (piSSetLift (G n) ≫ CatFamily.productHom o) := by
  have hc := C.isSymmetricMonoidal.isCoCartesianFibration
  have := hc.1
  have : ∀ v, Quasicategory (fibre C.proj v : SSet.{u}) := fun _ => quasicategory_fibre _ _
  have : InnerFibration (Y := nerve FinPtd.{u}) C.proj := hc.1
  have : ∀ l, Quasicategory
      (fibre (S := nerve FinPtd.{u}) C.proj (nerveEquiv.symm (FinPtd.of.{u} l)) : SSet.{u}) :=
    fun _ => quasicategory_fibre _ _
  have hR : ∀ n, ∃ R : C.power n ⟶ (fibre C.proj (NFin.pt n) : SSet.{u}),
      AreNaturallyEquivalent (𝟙 _) (piSSetLift (G n) ≫ R) := fun n => by
    obtain ⟨_, _, R, h₁, -⟩ := hE n
    exact ⟨R, h₁⟩
  choose R hR using hR
  choose Φ hΦ using fun k => hc.exists_isAssociatedFunctor (NFin.fold.{u} k)
  let μ : ∀ k, C.power k ⟶ (underlying C.proj : SSet.{u}) := fun k => R k ≫ Φ k
  have hμ : ∀ k F, IsAssociatedFunctor C.proj (NFin.fold k) F →
      AreNaturallyEquivalent F (piSSetLift (G k) ≫ μ k) := fun k F hF => by
    have huniq : AreNaturallyEquivalent F (Φ k) := by
      obtain ⟨I, hI⟩ := hc.exists_isAssociatedFunctor (nerve.edgeMk (𝟙 (FinPtd.of.{u} k)))
      exact (IsAssociatedFunctor.areNaturallyEquivalent_comp hc (Category.id_comp _) hI (hΦ k)
        hF).symm.trans
          (IsAssociatedFunctor.areNaturallyEquivalent_comp hc (Category.id_comp _) hI (hΦ k) (hΦ k))
    have h := ((hR k).comp_right (Φ k))
    rw [Category.id_comp, Category.assoc] at h
    exact huniq.trans h
  have hsep := preservesColimitsSeparately_power hG hC hE hμ
  classical
  let k : Fin m → ℕ := fun j => Fintype.card {i : Fin n // a i = some j}
  let e : ∀ j, Fin (k j) ≃ {i : Fin n // a i = some j} := fun j => (Fintype.equivFin _).symm
  let op' : ∀ j, (piSSet fun _ : {i : Fin n // a i = some j} =>
      (underlying C.proj : SSet.{u})) ⟶ (underlying C.proj : SSet.{u}) :=
    fun j => piSSetLift (fun q => piSSetProj (e j q)) ≫ μ (k j)
  refine ⟨CatFamily.homMk (PresentableFamily.toCatFamily (C.powerFamily hC n))
    (PresentableFamily.toCatFamily (C.powerFamily hC m)) a op', rfl, fun j => ?_, ?_⟩
  · refine (congrArg PreservesColimitsSeparately.{w} (CatFamily.operation_homMk
      (X := PresentableFamily.toCatFamily (C.powerFamily hC n))
      (Y := PresentableFamily.toCatFamily (C.powerFamily hC m)) a op' j)).mpr ?_
    intro i x
    obtain ⟨q, rfl⟩ := (e j).surjective i
    exact (congrArg SSet.PreservesSmallColimits.{w} ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ μ (k j)) (piSSetInsert_comp_reindex (e j) (e j).injective q x)))).mpr
        (hsep _ _ _)
  · have h : ∀ j, AreNaturallyEquivalent (F ≫ G m j)
        (piSSetLift (G n) ≫ C.reindex (fun q => (e j q).1) ≫ μ (k j)) := fun j => by
      obtain ⟨H, hH⟩ := hc.exists_isAssociatedFunctor (nerve.edgeMk (a ≫ FinPtd.rho m j))
      refine (IsAssociatedFunctor.areNaturallyEquivalent_comp hc rfl hF (hG m j) hH).trans
        (areNaturallyEquivalent_partial_fold hG _
          (Subtype.val_injective.comp (e j).injective) (hμ _) _ (fun q => ?_) (fun i hi => ?_) hH)
      · change (a (e j q).1).bind (FinPtd.rho m j) = _
        rw [(e j q).2, Option.bind_some]
        exact if_pos rfl
      · change (a i).bind (FinPtd.rho m j) = none
        rcases hai : a i with - | l
        · rfl
        · refine if_neg fun hl => hi ((e j).symm ⟨i, hai.trans (congrArg some hl)⟩) ?_
          exact congrArg Subtype.val ((e j).apply_symm_apply _)
    have key : piSSetLift (G n) ≫ CatFamily.productHom (CatFamily.homMk
        (PresentableFamily.toCatFamily (C.powerFamily hC n))
        (PresentableFamily.toCatFamily (C.powerFamily hC m)) a op') =
        piSSetLift fun j => piSSetLift (G n) ≫ C.reindex (fun q => (e j q).1) ≫ μ (k j) := by
      refine piSSet_hom_ext fun j => ?_
      exact congrArg (fun φ => piSSetLift (G n) ≫
        (piSSetLift fun i : {i : Fin n // a i = some j} => piSSetProj i.1) ≫ φ)
          (CatFamily.operation_homMk (X := PresentableFamily.toCatFamily (C.powerFamily hC n))
            (Y := PresentableFamily.toCatFamily (C.powerFamily hC m)) a op' j)
    exact (congrArg (AreNaturallyEquivalent _) key).mpr (AreNaturallyEquivalent.piSSet_lift h)

variable (C)

/-- **All transports are operators between powers, with universal operations over the inert
maps.** -/
theorem exists_segal_operations (hC : C.IsPresentablySymmetricMonoidal.{w}) :
    ∃ E : ∀ n, (fibre C.proj (NFin.pt n) : SSet.{u}) ⟶
        (CatFamily.productObj (PresentableFamily.toCatFamily (C.powerFamily hC n))).carrier,
      (∀ n, IsEquivalence (E n)) ∧ (∀ {n m : ℕ} (a : FinPtd.of.{u} n ⟶ FinPtd.of m)
        (F : (fibre C.proj (NFin.pt n) : SSet.{u}) ⟶ fibre C.proj (NFin.pt m)),
        IsAssociatedFunctor C.proj (nerve.edgeMk a) F →
          ∃ o : PresentableFamily.toCatFamily (C.powerFamily hC n) ⟶
              PresentableFamily.toCatFamily (C.powerFamily hC m),
            CatFamily.index o = a ∧ PresentableFamily.IsMultilinear.{w} o ∧
              AreNaturallyEquivalent (F ≫ E m) (E n ≫ CatFamily.productHom o)) ∧
      ∀ {n m : ℕ} (a : FinPtd.of.{u} n ⟶ FinPtd.of m)
        (F : (fibre C.proj (NFin.pt n) : SSet.{u}) ⟶ fibre C.proj (NFin.pt m)),
        IsAssociatedFunctor C.proj (nerve.edgeMk a) F → FinPtd.IsInert a →
          ∃ e : (show PresentableFamily.subcategory.{w, u}.Obj from C.powerFamily hC n) ⟶
              (show PresentableFamily.subcategory.{w, u}.Obj from C.powerFamily hC m),
            PresentableFamily.IsUniversalHom e ∧ CatFamily.index e.1 = a ∧
              AreNaturallyEquivalent (F ≫ E m) (E n ≫ CatFamily.productHom e.1) := by
  have hc := C.isSymmetricMonoidal.isCoCartesianFibration
  have := hc.1
  have : ∀ v, Quasicategory (fibre C.proj v : SSet.{u}) := fun _ => quasicategory_fibre _ _
  choose G hG hE' using C.isSymmetricMonoidal.segal
  have hE : ∀ n, IsEquivalence (piSSetLift (G n)) := fun n =>
    isEquivalence_piSSetLift_of_pi_lift (hE' n)
  exact ⟨fun n => piSSetLift (G n), hE, exists_isMultilinear_transport hG hC hE,
    exists_universal_of_inert hG hC⟩

end SymmetricMonoidalInfinityCategory

end InfinityCat
