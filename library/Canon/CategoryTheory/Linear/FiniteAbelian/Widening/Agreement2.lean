import Canon.CategoryTheory.Linear.FiniteAbelian
import Mathlib.Order.OrderIsoNat
import Mathlib.Order.RelSeries

universe v u

namespace CategoryTheory

open Limits

/-- In an abelian category, if the subobject `B` of `X` covers the subobject `A` (`A < B` with
nothing strictly between), then the quotient `B / A`, the cokernel of the inclusion `A ↪ B`, is
a simple object.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 1.5.3.
Catalogue: qt-def-object-of-finite-length. -/
theorem IsFiniteLengthObject.simple_cokernel_ofLE_of_covBy {C : Type u} [Category.{v} C]
    [Abelian C] {X : C} {A B : Subobject X} (hAB : A ⋖ B) :
    Simple (cokernel (Subobject.ofLE A B hAB.le)) := by
  set f := Subobject.ofLE A B hAB.le
  set π := cokernel.π f
  apply simple_of_cosimple
  intro Z g _
  constructor
  · intro hg h0
    have hQ : IsZero (cokernel f) := by
      rw [IsZero.iff_id_eq_zero]
      rw [← cancel_mono g, h0, comp_zero, comp_zero]
    have : Epi f := Preadditive.epi_of_isZero_cokernel f hQ
    have : IsIso f := isIso_of_mono_of_epi f
    have hle : B ≤ A := Subobject.le_of_comm (inv f) (by
      rw [← Subobject.ofLE_arrow hAB.le, IsIso.inv_hom_id_assoc])
    exact lt_irrefl _ (lt_of_lt_of_le hAB.lt hle)
  · intro hg
    let h : (B : C) ⟶ Z := π ≫ g
    have : Epi h := epi_comp π g
    let M : Subobject X := Subobject.mk (kernel.ι h ≫ B.arrow)
    have hAM : A ≤ M := Subobject.le_mk_of_comm (kernel.lift h f (by
      change f ≫ π ≫ g = 0
      rw [← Category.assoc, cokernel.condition, zero_comp])) (by
      rw [kernel.lift_ι_assoc, Subobject.ofLE_arrow])
    have hMB : M ≤ B := Subobject.mk_le_of_comm (kernel.ι h) rfl
    have hMA : M ≤ A := by
      by_contra hne
      have hlt : A < M := lt_of_le_of_ne hAM (fun e => hne (e ▸ le_rfl))
      have hBM : B ≤ M := by
        by_contra hBM
        exact hAB.2 hlt (lt_of_le_of_ne hMB (fun e => hBM (e ▸ le_rfl)))
      let t : (B : C) ⟶ kernel h := Subobject.ofLEMk B (kernel.ι h ≫ B.arrow) hBM
      have ht : t ≫ kernel.ι h = 𝟙 _ := by
        rw [← cancel_mono B.arrow, Category.assoc, Subobject.ofLEMk_comp, Category.id_comp]
      apply hg
      rw [← cancel_epi π, comp_zero]
      change h = 0
      rw [← Category.id_comp h, ← ht, Category.assoc, kernel.condition, comp_zero]
    have hk : Subobject.ofMkLE (kernel.ι h ≫ B.arrow) A hMA ≫ f = kernel.ι h := by
      rw [← cancel_mono B.arrow, Category.assoc, Subobject.ofLE_arrow, Subobject.ofMkLE_arrow]
    have hcol := Abelian.epiIsCokernelOfKernel (f := h) _ (kernelIsKernel h)
    let s : Z ⟶ cokernel f := hcol.desc (CokernelCofork.ofπ π (by
      change kernel.ι h ≫ π = 0
      rw [← hk, Category.assoc, cokernel.condition, comp_zero]))
    have hs : h ≫ s = π := hcol.fac _ WalkingParallelPair.one
    refine ⟨⟨s, ?_, ?_⟩⟩
    · rw [← cancel_epi π, ← Category.assoc]
      change h ≫ s = π ≫ 𝟙 _
      rw [hs, Category.comp_id]
    · rw [← cancel_epi h, ← Category.assoc, hs, Category.comp_id]

/-- An object of an abelian category of finite length in the sense of
`Canon.CategoryTheory.Linear.FiniteAbelian` (both chain conditions on its subobjects) has a
composition series: a finite chain `⊥ = X₀ ≤ X₁ ≤ ⋯ ≤ Xₙ = ⊤` of subobjects whose quotients
`Xᵢ₊₁ / Xᵢ` (the cokernels of the inclusions) are simple objects.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 1.5.3.
Catalogue: qt-def-object-of-finite-length. -/
theorem IsFiniteLengthObject.exists_relSeries_simple_cokernel {C : Type u} [Category.{v} C]
    [Abelian C] {X : C} (hX : IsFiniteLengthObject X) :
    ∃ s : RelSeries {p : Subobject X × Subobject X |
        ∃ h : p.1 ≤ p.2, Simple (cokernel (Subobject.ofLE p.1 p.2 h))},
      s.head = ⊥ ∧ s.last = ⊤ := by
  have := hX.isArtinianObject
  have := hX.isNoetherianObject
  obtain ⟨a, ha0, n, han, hcov⟩ := exists_covBy_seq_of_wellFoundedLT_wellFoundedGT (Subobject X)
  refine ⟨⟨n, fun i => a i, fun i => ?_⟩, ha0.eq_bot, han.eq_top⟩
  have hc : a i ⋖ a (i + 1) := hcov i i.2
  exact ⟨hc.le, IsFiniteLengthObject.simple_cokernel_ofLE_of_covBy hc⟩

/-- In an abelian category, let `A ≤ B` be subobjects of `X` whose quotient `B / A` is simple.
Two subobjects `T ≤ T' ≤ B` with the same meet with `A`, where `T` does not lie in `A`, are
equal.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 1.5.3.
Catalogue: qt-def-object-of-finite-length. -/
theorem IsFiniteLengthObject.eq_of_inf_eq_of_simple_cokernel {C : Type u} [Category.{v} C]
    [Abelian C] {X : C} {A B T T' : Subobject X} (hAB : A ≤ B)
    (hQ : Simple (cokernel (Subobject.ofLE A B hAB))) (hTT' : T ≤ T') (hT'B : T' ≤ B)
    (hinf : T ⊓ A = T' ⊓ A) (hTA : ¬ T ≤ A) : T = T' := by
  have hlim := Abelian.monoIsKernelOfCokernel _ (cokernelIsCokernel (Subobject.ofLE A B hAB))
  have hfac : ∀ {W : C} (g : W ⟶ (B : C)), g ≫ cokernel.π (Subobject.ofLE A B hAB) = 0 →
      ∃ v : W ⟶ (A : C), v ≫ Subobject.ofLE A B hAB = g := by
    intro W g hg
    obtain ⟨v, hv⟩ := KernelFork.IsLimit.lift' hlim g hg
    exact ⟨v, hv⟩
  have hTB : T ≤ B := hTT'.trans hT'B
  have hpT : Subobject.ofLE T B hTB ≫ cokernel.π (Subobject.ofLE A B hAB) ≠ 0 := by
    intro h0
    obtain ⟨v, hv⟩ := hfac _ h0
    apply hTA
    refine Subobject.le_of_comm v ?_
    rw [← Subobject.ofLE_arrow hAB, ← Category.assoc, hv, Subobject.ofLE_arrow]
  have : Epi (Subobject.ofLE T B hTB ≫ cokernel.π (Subobject.ofLE A B hAB)) :=
    epi_of_nonzero_to_simple hpT
  let a := pullback.fst (Subobject.ofLE T' B hT'B ≫ cokernel.π (Subobject.ofLE A B hAB))
    (Subobject.ofLE T B hTB ≫ cokernel.π (Subobject.ofLE A B hAB))
  let b := pullback.snd (Subobject.ofLE T' B hT'B ≫ cokernel.π (Subobject.ofLE A B hAB))
    (Subobject.ofLE T B hTB ≫ cokernel.π (Subobject.ofLE A B hAB))
  have hab : a ≫ Subobject.ofLE T' B hT'B ≫ cokernel.π (Subobject.ofLE A B hAB) =
      b ≫ Subobject.ofLE T B hTB ≫ cokernel.π (Subobject.ofLE A B hAB) := pullback.condition
  have : Epi a := Abelian.epi_pullback_of_epi_g _ _
  have hd : (a ≫ Subobject.ofLE T' B hT'B - b ≫ Subobject.ofLE T B hTB) ≫
      cokernel.π (Subobject.ofLE A B hAB) = 0 := by
    rw [Preadditive.sub_comp, Category.assoc, Category.assoc, hab, sub_self]
  obtain ⟨v, hv⟩ := hfac _ hd
  have hdB : (a ≫ Subobject.ofLE T' B hT'B - b ≫ Subobject.ofLE T B hTB) ≫ B.arrow =
      a ≫ T'.arrow - b ≫ T.arrow := by
    rw [Preadditive.sub_comp, Category.assoc, Category.assoc, Subobject.ofLE_arrow,
      Subobject.ofLE_arrow]
  have hdT' : T'.Factors (a ≫ T'.arrow - b ≫ T.arrow) := by
    have : a ≫ T'.arrow - b ≫ T.arrow = (a - b ≫ Subobject.ofLE T T' hTT') ≫ T'.arrow := by
      rw [Preadditive.sub_comp, Category.assoc, Subobject.ofLE_arrow]
    rw [this]
    exact Subobject.factors_comp_arrow _
  have hdA : A.Factors (a ≫ T'.arrow - b ≫ T.arrow) := by
    rw [← hdB, ← hv, Category.assoc, Subobject.ofLE_arrow]
    exact Subobject.factors_comp_arrow _
  have hdT : T.Factors (a ≫ T'.arrow - b ≫ T.arrow) := by
    have h1 : (T' ⊓ A).Factors (a ≫ T'.arrow - b ≫ T.arrow) :=
      (Subobject.inf_factors _).2 ⟨hdT', hdA⟩
    rw [← hinf] at h1
    exact Subobject.factors_of_le _ inf_le_left h1
  have haT : T.Factors (a ≫ T'.arrow) := by
    have : a ≫ T'.arrow = (a ≫ T'.arrow - b ≫ T.arrow) + b ≫ T.arrow := by
      rw [sub_add_cancel]
    rw [this]
    exact Subobject.factors_add _ _ hdT (Subobject.factors_comp_arrow _)
  have hw : T.factorThru (a ≫ T'.arrow) haT ≫ Subobject.ofLE T T' hTT' = a := by
    rw [← cancel_mono T'.arrow, Category.assoc, Subobject.ofLE_arrow,
      Subobject.factorThru_arrow]
  have : Epi (Subobject.ofLE T T' hTT') := epi_of_epi_fac hw
  have : IsIso (Subobject.ofLE T T' hTT') := isIso_of_mono_of_epi _
  refine le_antisymm hTT' (Subobject.le_of_comm (inv (Subobject.ofLE T T' hTT')) ?_)
  rw [IsIso.inv_comp_eq, Subobject.ofLE_arrow]

/-- In an abelian category, let `A ≤ B` be subobjects of `X` whose quotient `B / A` is simple.
If both chain conditions hold on the subobjects of `X` below `A`, they hold on those below `B`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 1.5.3.
Catalogue: qt-def-object-of-finite-length. -/
theorem IsFiniteLengthObject.wellFounded_Iic_of_simple_cokernel {C : Type u} [Category.{v} C]
    [Abelian C] {X : C} {A B : Subobject X} (hAB : A ≤ B)
    (hQ : Simple (cokernel (Subobject.ofLE A B hAB)))
    (hA : WellFoundedLT (Set.Iic A) ∧ WellFoundedGT (Set.Iic A)) :
    WellFoundedLT (Set.Iic B) ∧ WellFoundedGT (Set.Iic B) := by
  obtain ⟨h1, h2⟩ := hA
  let φ : Set.Iic B → Set.Iic A × Prop := fun T =>
    (⟨(T : Subobject X) ⊓ A, Set.mem_Iic.2 inf_le_right⟩, ¬ (T : Subobject X) ≤ A)
  have hφ : StrictMono φ := by
    intro T T' hTT'
    have hle : (T : Subobject X) ≤ T' := hTT'.le
    have hne : (T : Subobject X) ≠ T' := fun e => hTT'.ne (Subtype.ext e)
    refine lt_of_le_not_ge (Prod.mk_le_mk.2 ⟨inf_le_inf_right A hle,
      fun hT h' => hT (hle.trans h')⟩) ?_
    intro h
    obtain ⟨hinf, hflag⟩ := Prod.mk_le_mk.1 h
    have hinf' : (T : Subobject X) ⊓ A = (T' : Subobject X) ⊓ A :=
      le_antisymm (inf_le_inf_right A hle) hinf
    by_cases hTA : (T : Subobject X) ≤ A
    · by_cases hT'A : (T' : Subobject X) ≤ A
      · exact hne (by rw [← inf_eq_left.2 hTA, ← inf_eq_left.2 hT'A]; exact hinf')
      · exact hflag hT'A hTA
    · exact hne (IsFiniteLengthObject.eq_of_inf_eq_of_simple_cokernel hAB hQ hle T'.2 hinf' hTA)
  exact ⟨hφ.wellFoundedLT, hφ.wellFoundedGT⟩

/-- An object of an abelian category with a composition series (a finite chain
`⊥ = X₀ ≤ X₁ ≤ ⋯ ≤ Xₙ = ⊤` of subobjects whose quotients `Xᵢ₊₁ / Xᵢ` are simple objects) has
finite length in the sense of `Canon.CategoryTheory.Linear.FiniteAbelian`: both chain conditions
hold on its subobjects.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 1.5.3.
Catalogue: qt-def-object-of-finite-length. -/
theorem IsFiniteLengthObject.of_relSeries_simple_cokernel {C : Type u} [Category.{v} C]
    [Abelian C] {X : C}
    (s : RelSeries {p : Subobject X × Subobject X |
        ∃ h : p.1 ≤ p.2, Simple (cokernel (Subobject.ofLE p.1 p.2 h))})
    (hs0 : s.head = ⊥) (hs1 : s.last = ⊤) : IsFiniteLengthObject X := by
  have key : ∀ i : Fin (s.length + 1),
      WellFoundedLT (Set.Iic (s i)) ∧ WellFoundedGT (Set.Iic (s i)) := by
    intro i
    induction i using Fin.induction with
    | zero =>
      have h0 : s 0 = ⊥ := hs0
      rw [h0]
      have : Subsingleton (Set.Iic (⊥ : Subobject X)) :=
        ⟨fun a b => Subtype.ext ((le_bot_iff.1 a.2).trans (le_bot_iff.1 b.2).symm)⟩
      exact ⟨inferInstance, inferInstance⟩
    | succ i ih =>
      obtain ⟨hle, hsimple⟩ := s.step i
      exact IsFiniteLengthObject.wellFounded_Iic_of_simple_cokernel hle hsimple ih
  obtain ⟨h1, h2⟩ := key (Fin.last _)
  have hl : s (Fin.last _) = ⊤ := hs1
  rw [hl] at h1 h2
  exact ⟨⟨OrderIso.IicTop.symm.strictMono.wellFoundedLT⟩,
    ⟨OrderIso.IicTop.symm.strictMono.wellFoundedGT⟩⟩

/-- The bridge between the two forms of ⸢finite length⸣: an object of an abelian category
satisfies both chain conditions on its subobjects (`IsFiniteLengthObject`, the form of
`Canon.CategoryTheory.Linear.FiniteAbelian`) exactly when it has a composition series, a finite
chain `⊥ = X₀ ≤ X₁ ≤ ⋯ ≤ Xₙ = ⊤` of subobjects whose quotients `Xᵢ₊₁ / Xᵢ` are simple objects.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 1.5.3.
Catalogue: qt-def-object-of-finite-length. -/
theorem IsFiniteLengthObject.iff_exists_relSeries_simple_cokernel {C : Type u} [Category.{v} C]
    [Abelian C] {X : C} :
    IsFiniteLengthObject X ↔ ∃ s : RelSeries {p : Subobject X × Subobject X |
        ∃ h : p.1 ≤ p.2, Simple (cokernel (Subobject.ofLE p.1 p.2 h))},
      s.head = ⊥ ∧ s.last = ⊤ :=
  ⟨fun h => h.exists_relSeries_simple_cokernel,
    fun ⟨s, hs0, hs1⟩ => IsFiniteLengthObject.of_relSeries_simple_cokernel s hs0 hs1⟩

end CategoryTheory
