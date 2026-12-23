import Canon.Bridge.Proofs.InfinityCat.IndCompletion.Criterion
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.Restriction
import Canon.Bridge.Proofs.InfinityCat.PresentableAlgebras.ProductShapes
import Canon.Bridge.Proofs.InfinityCat.Sifted.Filtered
import Canon.InfinityCat.IndCompletionPredicate
import Canon.Lemmas.FoundationalLemmas.FullyFaithful.MapSpaceComparison
import Canon.Lemmas.InfinityCat.CompactObjects.Product
import Canon.Lemmas.InfinityCat.MappingSpaces.Product

/-!
# Finite products of Ind-completions

A finite product of Ind-completions is one: it has componentwise filtered colimits, the values are
compact componentwise, the map is fully faithful componentwise, and every family of objects is
reached by varying one component at a time, filtered diagrams constant in the other components
having constant colimit there.

See more: Lurie, *Higher algebra*, proof of Corollary 4.8.1.14; *Higher topos theory*, 5.3.5.11.

## Main results

* `InfinityCat.IsIndCompletion.fan`: a finite product of Ind-completions is one.
* `InfinityCat.preservesFilteredColimits_fan_lift`: maps into a product.
-/

universe w u v

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Cardinal Limits
open SSet hiding Homotopy

namespace InfinityCat

variable {ι : Type v} {C D : ι → SSet.{u}} {f : ∀ i, C i ⟶ D i}

/-- Small filtered colimits in the form of colimit cocones on cylinders. -/
theorem HasFilteredColimits.hasColimitsOfShape {X : SSet.{u}} [Quasicategory X]
    (hX : HasFilteredColimits.{w} X) {K : SSet.{u}} (hK : ∀ n, Small.{w} (K.obj n))
    (hfil : SSet.IsCardinalFiltered.{w} ℵ₀ K) : HasColimitsOfShape K X := fun p =>
  let ⟨c, hc⟩ := hX K hK hfil p
  ⟨coconeCylinder c, coconeApex c, ι₀_coconeCylinder c, isColimitCocone_of_sset hc⟩

/-- An Ind-completion has small filtered colimits. -/
theorem IsIndCompletion.hasFilteredColimits {A B : SSet.{u}} {j : A ⟶ B}
    (h : IsIndCompletion.{w} j) : HasFilteredColimits.{w} B :=
  let ⟨_, _, hcol, _⟩ := h
  fun K hK hfil p => hcol K hK p hfil

/-- A constant cocone on a small filtered shape is a colimit cocone. -/
theorem isColimitCocone_const_of_isCardinalFiltered {X K : SSet.{u}} [Quasicategory X]
    (hK : SSet.IsCardinalFiltered.{w} ℵ₀ K) (x : X _⦋0⦌) :
    IsColimitCocone (SSet.const x : K ⊗ Δ[1] ⟶ X) x :=
  isColimitCocone_iff_isColimitCylinder.2 (SSet.isColimitCylinder_const_of_contractible
    (SSet.isWeakEquivalence_toPt_of_isContractible
      (isContractible_of_finite_nullhomotopic (hK.exists_homotopy_const le_rfl))) x)

/-- A product of quasicategories in the form of a limit cone is one. -/
theorem quasicategory_of_isLimit_fan [∀ i, Quasicategory (D i)] {c : Fan D} (hc : IsLimit c) :
    Quasicategory c.pt where
  hornFilling' n i σ₀ h0 hn := by
    choose σ hσ using fun j => Quasicategory.hornFilling' (σ₀ ≫ c.proj j) h0 hn
    exact ⟨Fan.IsLimit.lift hc σ, Fan.IsLimit.hom_ext hc _ _ fun j => by
      rw [Category.assoc, Fan.IsLimit.fac, hσ]⟩

/-- A map to a product of categories with small filtered colimits preserves these if its
components do. -/
theorem preservesFilteredColimits_fan_lift {A : SSet.{u}} [Quasicategory A]
    [∀ i, Quasicategory (D i)] {c : Fan D} (hc : IsLimit c) {G : A ⟶ c.pt}
    (hG : ∀ i, PreservesFilteredColimits.{w} (G ≫ c.proj i)) :
    PreservesFilteredColimits.{w} G :=
  have := quasicategory_of_isLimit_fan hc
  preservesFilteredColimits_of_isColimitCocone_comp fun K hK hfil h x hh =>
    IsColimitCocone.of_isLimit_fan hc (ι₁_comp_comp_eq_const G hh.choose) fun i => by
      rw [Category.assoc]
      exact (hG i).isColimitCocone_comp hK hfil hh

/-- A finite product of Ind-completions is one. -/
theorem IsIndCompletion.fan [Finite ι] {c : Fan C} {c' : Fan D} (hc : IsLimit c)
    (hc' : IsLimit c')
    (h : ∀ i, IsIndCompletion.{w} (f i)) {F : c.pt ⟶ c'.pt}
    (hF : ∀ i, F ≫ c'.proj i = c.proj i ≫ f i) : IsIndCompletion.{w} F := by
  classical
  have : ∀ i, Quasicategory (C i) := fun i => (h i).choose
  have : ∀ i, Quasicategory (D i) := fun i => (h i).choose_spec.choose
  have := quasicategory_of_isLimit_fan hc
  have := quasicategory_of_isLimit_fan hc'
  have hval : ∀ (i : ι) (a : c.pt _⦋0⦌),
      (c'.proj i).app _ (F.app _ a) = (f i).app _ ((c.proj i).app _ a) := fun i a =>
    congrArg (fun φ : c.pt ⟶ D i => φ.app _ a) (hF i)
  have hsh : ∀ (i : ι) (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)),
      SSet.IsCardinalFiltered.{w} ℵ₀ K → HasColimitsOfShape K (D i) := fun i K hK hfil =>
    (h i).hasFilteredColimits.hasColimitsOfShape hK hfil
  refine ⟨inferInstance, inferInstance, fun K hK p hfil => ?_,
    (isFullyFaithful_of_fan hc hc' hF fun i =>
      ((FoundationalLemmas.FullyFaithful.isFullyFaithful_iff_infinityCat _).1
        (h i).choose_spec.choose_spec.2.1)).toQuasicategory, fun a => ?_,
    fun P hP hcl x => ?_⟩
  · obtain ⟨k, y, rfl, hk, -⟩ := exists_isColimitCocone_fan hc' (fun i => hsh i K hK hfil) p
    obtain ⟨cc, hcyl, hy⟩ := exists_coconeCylinder_eq (p := ι₀ ≫ k) k y rfl hk.choose
    exact ⟨cc, IsColimitCocone.sset (by rwa [hcyl, hy])⟩
  · exact isCardinalCompact_of_fan hc' hsh fun i => by
      rw [hval]
      exact (h i).choose_spec.choose_spec.2.2.1 _
  · have key : ∀ (s : Finset ι) (x : c'.pt _⦋0⦌),
        (∀ i ∉ s, ∃ a, (f i).app _ a = (c'.proj i).app _ x) → P x := by
      intro s
      induction s using Finset.induction with
      | empty =>
        intro x hx
        choose a ha using fun i => hx i (Finset.notMem_empty i)
        let A := SSet.yonedaEquiv (Fan.IsLimit.lift hc fun i => SSet.yonedaEquiv.symm (a i))
        suffices hA : F.app _ A = x from hA ▸ hP A
        refine SSet.yonedaEquiv.symm.injective (Fan.IsLimit.hom_ext hc' _ _ fun i => ?_)
        refine SSet.yonedaEquiv.injective ?_
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply, hval, ← ha i]
        exact congrArg _ ((SSet.yonedaEquiv_comp _ _).symm.trans
          (by rw [Fan.IsLimit.fac, Equiv.apply_symm_apply]))
      | insert j s _ ih =>
        suffices hj : ∀ (z : (D j) _⦋0⦌) (x : c'.pt _⦋0⦌), (c'.proj j).app _ x = z →
            (∀ i ∉ insert j s, ∃ a, (f i).app _ a = (c'.proj i).app _ x) → P x from
          fun x hx => hj _ x rfl hx
        refine (h j).choose_spec.choose_spec.2.2.2 _ (fun a x hxa hx => ?_)
          (fun K hK p cc hfil hcc hk x hxa hx => ?_)
        · refine ih x fun i hi => ?_
          by_cases hij : i = j
          · subst hij
            exact ⟨a, hxa.symm⟩
          · exact hx i (by simp [hij, hi])
        · let g : ∀ i, K ⊗ Δ[1] ⟶ D i :=
            Function.update (fun i => SSet.const ((c'.proj i).app _ x)) j (coconeCylinder cc)
          let H : K ⊗ Δ[1] ⟶ c'.pt := Fan.IsLimit.lift hc' g
          have hH : ∀ i, H ≫ c'.proj i = g i := fun i => Fan.IsLimit.fac hc' _ i
          have hg₁ : ∀ i, ι₁ ≫ g i = SSet.const ((c'.proj i).app _ x) := fun i => by
            by_cases hij : i = j
            · subst hij
              rw [hxa, ← ι₁_coconeCylinder cc]
              exact congrArg (ι₁ ≫ ·) (Function.update_self i _ _)
            · simp only [g, Function.update_of_ne hij, comp_const]
          have hH₁ : ι₁ ≫ H = SSet.const x := Fan.IsLimit.hom_ext hc' _ _ fun i => by
            rw [Category.assoc, hH, hg₁, const_comp]
          have hcol : IsColimitCocone H x := IsColimitCocone.of_isLimit_fan hc' hH₁ fun i => by
            rw [hH]
            by_cases hij : i = j
            · subst hij
              rw [hxa]
              simpa only [g, Function.update_self] using isColimitCocone_of_sset hcc
            · simpa only [g, Function.update_of_ne hij] using
                isColimitCocone_const_of_isCardinalFiltered hfil _
          obtain ⟨cx, hcyl, hapex⟩ := exists_coconeCylinder_eq (p := ι₀ ≫ H) H x rfl hH₁
          rw [← hapex]
          refine hcl K hK _ cx hfil (IsColimitCocone.sset (by rwa [hcyl, hapex])) fun k => ?_
          have hv : ∀ i, (c'.proj i).app _ ((ι₀ ≫ H).app _ k) = (ι₀ ≫ g i).app _ k := fun i => by
            rw [← hH i]
            rfl
          refine hk k _ ?_ fun i hi => ?_
          · rw [hv]
            simp only [g, Function.update_self, ι₀_coconeCylinder]
          · obtain ⟨a, ha⟩ := hx i hi
            refine ⟨a, ha.trans ?_⟩
            rw [hv]
            have hij : i ≠ j := fun e => hi (e ▸ Finset.mem_insert_self _ _)
            simp only [g, Function.update_of_ne hij, comp_const, const_app_vertex]
    have := Fintype.ofFinite ι
    exact key Finset.univ x fun i hi => absurd (Finset.mem_univ i) hi

end InfinityCat
