import Canon.AlgebraicTopology.Quasicategory.Presentable.Foundations.Sanity
import Canon.InfinityCat.BicocontinuousExtension
import Canon.Lemmas.InfinityCat.BiCocontinuousTruthValues
import Canon.Lemmas.InfinityCat.BicocontinuousRestriction
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.RelativeTensor.Invariance

/-!
# Tests for extensions that preserve colimits in each variable

The subsets of `ℕ` are the ind-completion of the finite subsets.  Intersection of finite subsets
extends to intersection of all subsets and to nothing else.  The extension that is the whole of
`ℕ` at infinite arguments does not preserve colimits, and the empty extension has the wrong
restriction.  On the truth values conjunction extends itself, although it does not preserve the
colimits of the product, and a projection does not.  Along Ind-completions an extension is
determined by the functor it extends, as a left Kan extension is.
-/

namespace InfinityCat.BicocontinuousExtensionSanity

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite TruthPair
open CobordismGeneral.Localisation

variable {X Y A B E : SSet.{u}}

/-- A functor that preserves colimits in each variable extends its restriction. -/
theorem isBicocontinuousExtension_restriction (j : X ⟶ A) (k : Y ⟶ B) {e : A ⊗ B ⟶ E}
    (he : PreservesColimitsInEachVariable.{w} e) :
    IsBicocontinuousExtension.{w} j k ((j ⊗ₘ k) ≫ e) e :=
  ⟨he, ⟨Iso.refl _⟩⟩

/-- An extension of a functor extends every equivalent functor. -/
theorem isBicocontinuousExtension_congr {j : X ⟶ A} {k : Y ⟶ B} {m m' : X ⊗ Y ⟶ E}
    {e : A ⊗ B ⟶ E} (h : IsBicocontinuousExtension.{w} j k m e) (hm : SSet.NatEquiv m m') :
    IsBicocontinuousExtension.{w} j k m' e :=
  ⟨h.1, natEquiv_trans h.2 hm⟩

/-- Exchanging the variables carries extensions to extensions. -/
theorem isBicocontinuousExtension_swap {j : X ⟶ A} {k : Y ⟶ B} {m : X ⊗ Y ⟶ E}
    {e : A ⊗ B ⟶ E} (h : IsBicocontinuousExtension.{w} j k m e) :
    IsBicocontinuousExtension.{w} k j (lift (snd Y X) (fst Y X) ≫ m)
      (lift (snd B A) (fst B A) ≫ e) := by
  refine ⟨⟨fun a => ?_, fun b => ?_⟩, ?_⟩
  · rw [comp_lift_assoc, lift_fst, lift_snd]
    exact h.1.2 a
  · rw [comp_lift_assoc, lift_fst, lift_snd]
    exact h.1.1 b
  · have hs : (k ⊗ₘ j) ≫ lift (snd B A) (fst B A) ≫ e =
        lift (snd Y X) (fst Y X) ≫ (j ⊗ₘ k) ≫ e := by
      simp [← Category.assoc, comp_lift, lift_map, tensorHom_fst, tensorHom_snd]
    rw [hs]
    exact natEquiv_comp_left _ h.2

/-- **Uniqueness.**  If restriction along `j` and along `k` are equivalences from the functors
to `E` that preserve small colimits, as along Ind-completions onto the right exact ones, then all
extensions of `m` are equivalent. -/
theorem natEquiv_of_isBicocontinuousExtension [Quasicategory E] {j : X ⟶ A} {k : Y ⟶ B}
    {Q : Set (((ihom X).obj E) _⦋0⦌)} {Q' : Set (((ihom Y).obj E) _⦋0⦌)}
    {R : (InfinityCat.fullSubcomplex _ (cocontinuousMaps.{w} A E) : SSet.{u}) ⟶
      InfinityCat.fullSubcomplex _ Q}
    {R' : (InfinityCat.fullSubcomplex _ (cocontinuousMaps.{w} B E) : SSet.{u}) ⟶
      InfinityCat.fullSubcomplex _ Q'}
    (hR : R ≫ (InfinityCat.fullSubcomplex _ Q).ι =
      (InfinityCat.fullSubcomplex _ _).ι ≫ (MonoidalClosed.pre j).app E)
    (hRe : IsEquivalence R)
    (hR' : R' ≫ (InfinityCat.fullSubcomplex _ Q').ι =
      (InfinityCat.fullSubcomplex _ _).ι ≫ (MonoidalClosed.pre k).app E)
    (hRe' : IsEquivalence R') {m : X ⊗ Y ⟶ E} {e e' : A ⊗ B ⟶ E}
    (h : IsBicocontinuousExtension.{w} j k m e) (h' : IsBicocontinuousExtension.{w} j k m e') :
    SSet.NatEquiv e e' :=
  areNaturallyEquivalent_iff_natEquiv.1
    (areNaturallyEquivalent_of_biRestriction hR' hRe' hR hRe h.1 h'.1
      ((areNaturallyEquivalent_iff_natEquiv.2 h.2).trans
        (areNaturallyEquivalent_iff_natEquiv.2 h'.2).symm))

/-! ### Finite subsets inside all subsets -/

theorem monotone_coe : Monotone fun s : Finset ℕ => (↑s : Set ℕ) :=
  fun _ _ h => Finset.coe_subset.2 h

theorem monotone_finInter :
    Monotone fun z : Finset ℕ × Finset ℕ => ((↑z.1 : Set ℕ) ∩ ↑z.2 : Set ℕ) :=
  fun _ _ h => Set.inter_subset_inter (Finset.coe_subset.2 h.1) (Finset.coe_subset.2 h.2)

theorem monotone_inter : Monotone fun z : Set ℕ × Set ℕ => z.1 ∩ z.2 :=
  fun _ _ h => Set.inter_subset_inter h.1 h.2

/-- The inclusion of the finite subsets of `ℕ` among all subsets. -/
abbrev finiteSubsets : nerve (Finset ℕ) ⟶ nerve (Set ℕ) :=
  nerveMap monotone_coe.functor

/-- Intersection of finite subsets. -/
abbrev finInter : nerve (Finset ℕ) ⊗ nerve (Finset ℕ) ⟶ nerve (Set ℕ) :=
  pairNerve (f := fun s t : Finset ℕ => ((↑s : Set ℕ) ∩ ↑t : Set ℕ)) monotone_finInter

theorem finiteSubsets_app (s : Finset ℕ) :
    finiteSubsets.app (op ⦋0⦌) (nerveEquiv.symm s) = nerveEquiv.symm (↑s : Set ℕ) :=
  nerveEquiv.injective rfl

theorem isLUB_inter_left (T : Set ℕ) (s : Set (Set ℕ)) (a : Set ℕ) (h : IsLUB s a) :
    IsLUB ((· ∩ T) '' s) (a ∩ T) := by
  obtain rfl := h.sSup_eq.symm
  refine ⟨?_, fun U hU n hn => ?_⟩
  · rintro _ ⟨Z, hZ, rfl⟩ n hn
    exact ⟨Set.mem_sUnion.2 ⟨Z, hZ, hn.1⟩, hn.2⟩
  · obtain ⟨Z, hZ, hn'⟩ := Set.mem_sUnion.1 hn.1
    exact hU ⟨Z, hZ, rfl⟩ ⟨hn', hn.2⟩

theorem isLUB_inter_right (T : Set ℕ) (s : Set (Set ℕ)) (a : Set ℕ) (h : IsLUB s a) :
    IsLUB ((T ∩ ·) '' s) (T ∩ a) := by
  simpa only [Set.inter_comm T] using isLUB_inter_left T s a h

/-- **Example.**  Intersection of finite subsets extends to intersection of all subsets. -/
theorem isBicocontinuousExtension_inter :
    IsBicocontinuousExtension.{w} finiteSubsets finiteSubsets finInter
      (pairNerve monotone_inter) := by
  have h : (finiteSubsets ⊗ₘ finiteSubsets) ≫ pairNerve monotone_inter = finInter :=
    nerve_hom_ext_of_vertices fun ⟨_, _⟩ => nerveEquiv.injective rfl
  exact h ▸ isBicocontinuousExtension_restriction _ _
    (preservesColimitsInEachVariable_pairNerve _ isLUB_inter_left isLUB_inter_right)

/-- A set is the union of the singletons of its elements. -/
theorem isLUB_singletons (S : Set ℕ) : IsLUB ((fun n => ({n} : Set ℕ)) '' S) S :=
  ⟨fun _ ⟨_, hn, h⟩ => h ▸ Set.singleton_subset_iff.2 hn,
    fun _ hU n hn => hU ⟨n, hn, rfl⟩ rfl⟩

/-- The restriction of an extension has the values of the given functor. -/
theorem app_eq_of_isBicocontinuousExtension {e : nerve (Set ℕ) ⊗ nerve (Set ℕ) ⟶ nerve (Set ℕ)}
    {m : nerve (Finset ℕ) ⊗ nerve (Finset ℕ) ⟶ nerve (Set ℕ)}
    (h : IsBicocontinuousExtension.{w} finiteSubsets finiteSubsets m e) :
    (finiteSubsets ⊗ₘ finiteSubsets) ≫ e = m :=
  eq_of_areNaturallyEquivalent_nerve (fun _ _ i => le_antisymm (leOfHom i.hom) (leOfHom i.inv))
    (areNaturallyEquivalent_iff_natEquiv.2 h.2)

/-- **Uniqueness.**  Intersection is the only extension of intersection of finite subsets. -/
theorem eq_inter_of_isBicocontinuousExtension
    {e : nerve (Set ℕ) ⊗ nerve (Set ℕ) ⟶ nerve (Set ℕ)}
    (h : IsBicocontinuousExtension.{0} finiteSubsets finiteSubsets finInter e) :
    e = pairNerve monotone_inter := by
  let g : Set ℕ → Set ℕ → Set ℕ := fun S T =>
    nerveEquiv (e.app (op ⦋0⦌) (nerveEquiv.symm S, nerveEquiv.symm T))
  have hfin : ∀ n k : ℕ, g {n} {k} = {n} ∩ {k} := fun n k => by
    have := congrArg (fun f => nerveEquiv (f.app (op ⦋0⦌)
      (nerveEquiv.symm ({n} : Finset ℕ), nerveEquiv.symm ({k} : Finset ℕ))))
      (app_eq_of_isBicocontinuousExtension h)
    change nerveEquiv (e.app (op ⦋0⦌) (finiteSubsets.app (op ⦋0⦌) (nerveEquiv.symm {n}),
      finiteSubsets.app (op ⦋0⦌) (nerveEquiv.symm {k}))) =
        ((↑({n} : Finset ℕ) : Set ℕ) ∩ ↑({k} : Finset ℕ)) at this
    rw [finiteSubsets_app, finiteSubsets_app, Finset.coe_singleton, Finset.coe_singleton] at this
    exact this
  have h₂ : ∀ (S : Set ℕ) (s : Set (Set ℕ)) (a : Set ℕ), IsLUB s a →
      IsLUB (g S '' s) (g S a) := fun S s a ha => by
    have := (FoundationsSanity.preservesSmallColimits_nerve_iff _).1
      (h.1.2 (nerveEquiv.symm S)) s a inferInstance ha
    exact this
  have h₁ : ∀ (T : Set ℕ) (s : Set (Set ℕ)) (a : Set ℕ), IsLUB s a →
      IsLUB ((g · T) '' s) (g a T) := fun T s a ha => by
    have := (FoundationsSanity.preservesSmallColimits_nerve_iff _).1
      (h.1.1 (nerveEquiv.symm T)) s a inferInstance ha
    exact this
  have hone : ∀ (n : ℕ) (T : Set ℕ), g {n} T = {n} ∩ T := fun n T => by
    refine (h₂ _ _ _ (isLUB_singletons T)).unique ?_
    have e₁ : g {n} '' ((fun k => ({k} : Set ℕ)) '' T) =
        (({n} : Set ℕ) ∩ ·) '' ((fun k => ({k} : Set ℕ)) '' T) := by
      simp [Set.image_image, hfin]
    exact e₁ ▸ isLUB_inter_right _ _ _ (isLUB_singletons T)
  have hall : ∀ S T : Set ℕ, g S T = S ∩ T := fun S T => by
    refine (h₁ T _ _ (isLUB_singletons S)).unique ?_
    have e₁ : (g · T) '' ((fun k => ({k} : Set ℕ)) '' S) =
        (· ∩ T) '' ((fun k => ({k} : Set ℕ)) '' S) := by
      simp [Set.image_image, hone]
    exact e₁ ▸ isLUB_inter_left _ _ _ (isLUB_singletons S)
  refine nerve_hom_ext_of_vertices fun ⟨x, y⟩ => nerveEquiv.injective ?_
  obtain ⟨S, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨T, rfl⟩ := nerveEquiv.symm.surjective y
  exact hall S T

open Classical in
/-- Intersection on finite arguments and the whole of `ℕ` on all others. -/
noncomputable def coarse (S T : Set ℕ) : Set ℕ :=
  if S.Finite ∧ T.Finite then S ∩ T else Set.univ

theorem monotone_coarse : Monotone fun z : Set ℕ × Set ℕ => coarse z.1 z.2 := fun x y h => by
  dsimp only [coarse]
  by_cases hy : y.1.Finite ∧ y.2.Finite
  · rw [if_pos hy, if_pos ⟨hy.1.subset h.1, hy.2.subset h.2⟩]
    exact Set.inter_subset_inter h.1 h.2
  · rw [if_neg hy]
    exact Set.subset_univ _

/-- **Not an extension.**  The coarse functor has the right restriction and does not preserve
colimits. -/
theorem not_isBicocontinuousExtension_coarse :
    ¬ IsBicocontinuousExtension.{0} finiteSubsets finiteSubsets finInter
      (pairNerve monotone_coarse) := fun h => by
  have := congrArg (fun f => nerveEquiv (f.app (op ⦋0⦌)
    (nerveEquiv.symm (Set.univ : Set ℕ), nerveEquiv.symm (∅ : Set ℕ))))
    (eq_inter_of_isBicocontinuousExtension h)
  change coarse Set.univ ∅ = Set.univ ∩ ∅ at this
  simp [coarse, Set.infinite_univ.not_finite] at this

theorem monotone_empty : Monotone fun _ : Set ℕ × Set ℕ => (∅ : Set ℕ) :=
  monotone_const

/-- The empty functor preserves colimits in each variable. -/
theorem preservesColimitsInEachVariable_empty :
    PreservesColimitsInEachVariable.{w}
      (pairNerve (f := fun _ _ : Set ℕ => (∅ : Set ℕ)) monotone_empty) :=
  preservesColimitsInEachVariable_pairNerve _
    (fun _ _ _ _ => ⟨fun _ ⟨_, _, h⟩ => h.symm.le, fun _ _ => Set.empty_subset _⟩)
    fun _ _ _ _ => ⟨fun _ ⟨_, _, h⟩ => h.symm.le, fun _ _ => Set.empty_subset _⟩

/-- **Not an extension.**  The empty functor preserves colimits and has the wrong restriction. -/
theorem not_isBicocontinuousExtension_empty :
    ¬ IsBicocontinuousExtension.{0} finiteSubsets finiteSubsets finInter
      (pairNerve (f := fun _ _ : Set ℕ => (∅ : Set ℕ)) monotone_empty) := fun h => by
  have := congrArg (fun f => nerveEquiv (f.app (op ⦋0⦌)
    (nerveEquiv.symm (Set.univ : Set ℕ), nerveEquiv.symm (Set.univ : Set ℕ))))
    (eq_inter_of_isBicocontinuousExtension h)
  change (∅ : Set ℕ) = Set.univ ∩ Set.univ at this
  exact Set.empty_ne_univ (this.trans (Set.inter_self _))

/-! ### Truth values -/

/-- Conjunction extends itself. -/
theorem isBicocontinuousExtension_andMap :
    IsBicocontinuousExtension.{0} (𝟙 (nerve Prop)) (𝟙 (nerve Prop)) andMap andMap := by
  simpa using isBicocontinuousExtension_restriction (𝟙 (nerve Prop)) (𝟙 (nerve Prop))
    preservesColimitsInEachVariable_andMap.{0}

/-- A projection does not extend itself: it preserves colimits in one variable only. -/
theorem not_isBicocontinuousExtension_fst :
    ¬ IsBicocontinuousExtension.{0} (𝟙 (nerve Prop)) (𝟙 (nerve Prop))
      (fst (nerve Prop) (nerve Prop)) (fst (nerve Prop) (nerve Prop)) := fun h =>
  not_preservesSmallColimits_const_true (by simpa [lift_fst] using h.1.2 (nerveEquiv.symm True))

theorem monotone_false : Monotone fun _ : Prop × Prop => False :=
  monotone_const

/-- The false functor does not extend conjunction, although a transformation from one to the
other exists. -/
theorem not_isBicocontinuousExtension_false :
    ¬ IsBicocontinuousExtension.{0} (𝟙 (nerve Prop)) (𝟙 (nerve Prop)) andMap
      (pairNerve (f := fun _ _ : Prop => False) monotone_false) := fun h => by
  have := congrArg (fun f => nerveEquiv (f.app (op ⦋0⦌)
    (nerveEquiv.symm True, nerveEquiv.symm True)))
    (eq_of_areNaturallyEquivalent_nerve
      (fun _ _ i => le_antisymm (leOfHom i.hom) (leOfHom i.inv))
      (areNaturallyEquivalent_iff_natEquiv.2 h.2))
  change False = (True ⊓ True : Prop) at this
  exact this ▸ ⟨trivial, trivial⟩

end InfinityCat.BicocontinuousExtensionSanity
