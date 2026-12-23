import Canon.Lemmas.ComplementaryLemmas.HomotopyColimit.NoColimit
import Canon.Lemmas.Algebra.Homology.DerivedCategory.GrothendieckTStructure
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle

/-!
# The homotopy colimit of a sequence of modules

In the derived category of modules the homotopy colimit of a sequence of modules (in degree zero)
is their colimit as modules: the telescope `0 → ⨁ Xₙ → ⨁ Xₙ → colim Xₙ → 0` is exact.
-/

open CategoryTheory Limits Pretriangulated

universe w u v

namespace ComplementaryLemmas.Telescope

section Abelian

variable {A : Type u} [Category.{v} A] [Abelian A] {X : ℕ → A} (f : ∀ n, X n ⟶ X (n + 1))
  [HasCoproduct X]

/-- The components of the telescope map. -/
lemma sequenceOneSubShift_π_zero : sequenceOneSubShift f ≫ Sigma.π X 0 = Sigma.π X 0 :=
  Sigma.hom_ext _ _ fun n ↦ by
    rw [← Category.assoc, ι_sequenceOneSubShift, Preadditive.sub_comp, Category.assoc,
      Sigma.ι_π_of_ne _ (Nat.succ_ne_zero n), comp_zero, sub_zero]

/-- The components of the telescope map. -/
lemma sequenceOneSubShift_π_succ (i : ℕ) : sequenceOneSubShift f ≫ Sigma.π X (i + 1) =
    Sigma.π X (i + 1) - Sigma.π X i ≫ f i :=
  Sigma.hom_ext _ _ fun n ↦ by
    rw [← Category.assoc, ι_sequenceOneSubShift, Preadditive.sub_comp, Category.assoc,
      Preadditive.comp_sub]
    congr 1
    by_cases h : n = i
    · subst h
      rw [Sigma.ι_π_eq_id, Category.comp_id, ← Category.assoc, Sigma.ι_π_eq_id, Category.id_comp]
    · rw [Sigma.ι_π_of_ne _ fun h' ↦ h (Nat.succ_injective h'), comp_zero, ← Category.assoc,
        Sigma.ι_π_of_ne _ h, zero_comp]

/-- The telescope map is a monomorphism when maps to the sum are determined by their
components. -/
lemma mono_sequenceOneSubShift
    (hX : ∀ {K : A} (k : K ⟶ ∐ X), (∀ i, k ≫ Sigma.π X i = 0) → k = 0) :
    Mono (sequenceOneSubShift f) :=
  Preadditive.mono_of_cancel_zero _ fun k hk ↦ hX k fun i ↦ by
    induction i with
    | zero => rw [← sequenceOneSubShift_π_zero f, ← Category.assoc, hk, zero_comp]
    | succ i ih =>
      have h := congrArg (· ≫ Sigma.π X (i + 1)) hk
      simp only [Category.assoc, sequenceOneSubShift_π_succ, Preadditive.comp_sub, zero_comp] at h
      rw [sub_eq_zero.1 h, ← Category.assoc, ih, zero_comp]

variable {f} {c : Cocone (Functor.ofSequence f)} (hc : IsColimit c)

/-- The telescope of a sequence with its colimit, a short complex. -/
noncomputable abbrev shortComplex (c : Cocone (Functor.ofSequence f)) : ShortComplex A :=
  .mk (sequenceOneSubShift f) (Sigma.desc (sequenceι c))
    ((sequenceOneSubShift_desc_eq_zero_iff f _).2 (sequence_w c))

include hc in
/-- The telescope is exact when maps to the sum are determined by their components. -/
theorem shortExact_shortComplex
    (hX : ∀ {K : A} (k : K ⟶ ∐ X), (∀ i, k ≫ Sigma.π X i = 0) → k = 0) :
    (shortComplex c).ShortExact := by
  have hk' {Y : A} (k : ∐ X ⟶ Y) (hk : sequenceOneSubShift f ≫ k = 0) (n : ℕ) :
      f n ≫ Sigma.ι X (n + 1) ≫ k = Sigma.ι X n ≫ k := by
    refine (sequenceOneSubShift_desc_eq_zero_iff f (fun n ↦ Sigma.ι X n ≫ k)).1 ?_ n
    rwa [show Sigma.desc (fun n ↦ Sigma.ι X n ≫ k) = k from Sigma.hom_ext _ _ fun n ↦
      Sigma.ι_desc _ _]
  have hd {Y : A} (k : ∐ X ⟶ Y) (hk : sequenceOneSubShift f ≫ k = 0) :
      ∃ l : c.pt ⟶ Y, Sigma.desc (sequenceι c) ≫ l = k := by
    obtain ⟨l, hl⟩ : ∃ l : c.pt ⟶ Y, ∀ n, sequenceι c n ≫ l = Sigma.ι X n ≫ k :=
      ⟨hc.desc (sequenceCocone (fun n ↦ Sigma.ι X n ≫ k) (hk' k hk)), hc.fac _⟩
    exact ⟨l, Sigma.hom_ext _ _ fun n ↦ by rw [Sigma.ι_desc_assoc, hl]⟩
  have hepi : Epi (shortComplex c).g := Preadditive.epi_of_cancel_zero _ fun k hk ↦
    hc.hom_ext fun n ↦ by
      have h : Sigma.ι X n ≫ Sigma.desc (sequenceι c) ≫ k = Sigma.ι X n ≫ 0 := congrArg _ hk
      rw [Sigma.ι_desc_assoc, comp_zero] at h
      exact h.trans comp_zero.symm
  have := mono_sequenceOneSubShift f hX
  exact
    { exact := ShortComplex.exact_of_g_is_cokernel _ (CokernelCofork.IsColimit.ofπ _ _
        (fun k hk ↦ (hd k hk).choose) (fun k hk ↦ (hd k hk).choose_spec)
        fun k hk l hl ↦ (cancel_epi (shortComplex c).g).1 (hl.trans (hd k hk).choose_spec.symm)) }

end Abelian

section Derived

open DerivedCategory

variable {A : Type u} [Category.{v} A] [Abelian A] [IsGrothendieckAbelian.{w} A]
  [HasDerivedCategory A] {X : ℕ → A} {f : ∀ n, X n ⟶ X (n + 1)} [HasCoproduct X]

/-- Countable sums of objects are sums in the derived category. -/
theorem preservesColimitsOfShape_singleFunctor :
    PreservesColimitsOfShape (Discrete ℕ) (singleFunctor A 0) := by
  have := preservesColimitsOfShape_Q_discrete (C := A) (ULift.{w} ℕ)
  have : PreservesColimitsOfShape (Discrete ℕ) (Q (C := A)) :=
    preservesColimitsOfShape_of_equiv (Discrete.equivalence Equiv.ulift) _
  let e : HomologicalComplex.single A (ComplexShape.up ℤ) 0 ⋙ Q ≅ singleFunctor A 0 :=
    ((SingleFunctors.evaluation _ _ 0).mapIso (singleFunctorsPostcompQIso A)).symm
  exact preservesColimitsOfShape_of_natIso e

attribute [local instance] preservesColimitsOfShape_singleFunctor

/-- A countable family of objects which has a sum has one in the derived category. -/
theorem hasCoproduct_singleFunctor : HasCoproduct fun n ↦ (singleFunctor A 0).obj (X n) :=
  have : HasColimit (Discrete.functor X ⋙ singleFunctor A 0) :=
    ⟨⟨⟨_, isColimitOfPreserves _ (colimit.isColimit _)⟩⟩⟩
  hasColimit_of_iso (F := Discrete.functor X ⋙ singleFunctor A 0)
    (Discrete.natIso fun _ ↦ Iso.refl _)

attribute [local instance] hasCoproduct_singleFunctor

/-- In the derived category the homotopy colimit of a sequence of objects in degree zero is their
colimit, when maps to the sum of the sequence are determined by their components. -/
theorem isHomotopyColimit_singleFunctor {c : Cocone (Functor.ofSequence f)} (hc : IsColimit c)
    (hX : ∀ {K : A} (k : K ⟶ ∐ X), (∀ i, k ≫ Sigma.π X i = 0) → k = 0) :
    IsHomotopyColimit (fun n ↦ (singleFunctor A 0).map (f n))
      fun n ↦ (singleFunctor A 0).map (sequenceι c n) := by
  let e : (singleFunctor A 0).obj (∐ X) ≅ ∐ fun n ↦ (singleFunctor A 0).obj (X n) :=
    PreservesCoproduct.iso (singleFunctor A 0) X
  have he (n : ℕ) : Sigma.ι (fun n ↦ (singleFunctor A 0).obj (X n)) n ≫ e.inv =
      (singleFunctor A 0).map (Sigma.ι X n) :=
    ι_comp_sigmaComparison (singleFunctor A 0) X n
  have h := shortExact_shortComplex hc hX
  refine ⟨h.singleδ ≫ (shiftFunctor _ (1 : ℤ)).map e.hom,
    isomorphic_distinguished _ h.singleTriangle_distinguished _
      (Triangle.isoMk _ _ e.symm e.symm (Iso.refl _) ?_ ?_ ?_)⟩
  · refine Sigma.hom_ext _ _ fun n ↦ ?_
    change Sigma.ι _ n ≫ sequenceOneSubShift _ ≫ e.inv =
      Sigma.ι _ n ≫ e.inv ≫ (singleFunctor A 0).map (sequenceOneSubShift f)
    rw [← Category.assoc, ι_sequenceOneSubShift, Preadditive.sub_comp, he, ← Category.assoc, he,
      ← Functor.map_comp, ι_sequenceOneSubShift, Category.assoc, he, ← Functor.map_comp,
      Functor.map_sub]
  · refine Sigma.hom_ext _ _ fun n ↦ ?_
    change Sigma.ι _ n ≫ Sigma.desc (fun n ↦ (singleFunctor A 0).map (sequenceι c n)) ≫ 𝟙 _ =
      Sigma.ι _ n ≫ e.inv ≫ (singleFunctor A 0).map (Sigma.desc (sequenceι c))
    rw [Category.comp_id, Sigma.ι_desc, ← Category.assoc, he, ← Functor.map_comp, Sigma.ι_desc]
  · change (h.singleδ ≫ (shiftFunctor _ (1 : ℤ)).map e.hom) ≫ (shiftFunctor _ (1 : ℤ)).map e.inv =
      𝟙 _ ≫ h.singleδ
    rw [Category.assoc, ← Functor.map_comp, e.hom_inv_id, CategoryTheory.Functor.map_id,
      Category.comp_id, Category.id_comp]

end Derived

section Modules

open DerivedCategory

variable {R : Type u} [Ring R] {X : ℕ → ModuleCat.{u} R} {f : ∀ n, X n ⟶ X (n + 1)}

/-- Maps to a direct sum of modules are determined by their components. -/
lemma eq_zero_of_forall_comp_π {K : ModuleCat.{u} R} (k : K ⟶ ∐ X)
    (hk : ∀ i, k ≫ Sigma.π X i = 0) : k = 0 := by
  let e := ModuleCat.coprodIsoDirectSum X
  have he (i : ℕ) : e.hom ≫ ModuleCat.ofHom (DirectSum.component R ℕ (fun i ↦ X i) i) =
      Sigma.π X i := Sigma.hom_ext _ _ fun n ↦ by
    rw [← Category.assoc, ModuleCat.ι_coprodIsoDirectSum_hom]
    ext x
    by_cases h : n = i
    · subst h
      rw [Sigma.ι_π_eq_id]
      exact DirectSum.component.lof_self R (M := fun i ↦ X i) n x
    · rw [Sigma.ι_π_of_ne _ h]
      exact (DirectSum.component.of R (M := fun i ↦ X i) i n x).trans (dif_neg h)
  rw [← cancel_mono e.hom, zero_comp]
  ext x : 2
  refine DirectSum.ext_component R fun i ↦ ?_
  exact congrArg (fun g : K ⟶ X i ↦ g x) ((Category.assoc _ _ _).trans
    ((congrArg (k ≫ ·) (he i)).trans (hk i)))

/-- In the derived category of modules the homotopy colimit of a sequence of modules is their
colimit. -/
theorem isHomotopyColimit_modules [HasDerivedCategory (ModuleCat.{u} R)]
    [HasCoproduct fun n ↦ (singleFunctor (ModuleCat.{u} R) 0).obj (X n)]
    {c : Cocone (Functor.ofSequence f)} (hc : IsColimit c) :
    IsHomotopyColimit (fun n ↦ (singleFunctor (ModuleCat.{u} R) 0).map (f n))
      fun n ↦ (singleFunctor (ModuleCat.{u} R) 0).map (sequenceι c n) :=
  isHomotopyColimit_singleFunctor.{u} hc eq_zero_of_forall_comp_π

end Modules

end ComplementaryLemmas.Telescope
