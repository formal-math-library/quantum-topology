import Canon.Lemmas.ClassicalLanglands.DModule.ChartGeneration
import Canon.Lemmas.ClassicalLanglands.DModule.DualityFreeLocalizing
import Canon.Lemmas.ClassicalLanglands.LocalFrame.CoordinateCount

/-!
# The dual of a chart module near the chart

A map onto a module near an open gives a long exact sequence of the cohomology of the duals near
it. A module with finitely generated sections localising on a chart with `m` coordinates is
presented by a finite sum of the free module, so its dual has no cohomology below degree `-m`
there.

## Main results

* `ClassicalLanglands.exists_chartDual_kernel_sequence`
* `ClassicalLanglands.exists_chart_presentation`
* `ClassicalLanglands.isZero_chartDual_of_lt`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace DerivedGeometry Opposite
  LanglandsStatement SheafOfModules

namespace CategoryTheory

/-- Exchanging the first terms of two consecutive stretches of a long exact sequence along
isomorphisms keeps it exact. -/
theorem exists_exact_of_iso_first {D : Type*} [Category D] [Abelian D] {A A' B C A₂ A₂' B₂ : D}
    {a : A ⟶ B} {a' : A' ⟶ B} {b : B ⟶ C} {a₂ : A₂ ⟶ B₂} {a₂' : A₂' ⟶ B₂} (e : A' ⟶ A) [IsIso e]
    (e₂ : A₂' ⟶ A₂) [IsIso e₂] (ha : a' = e ≫ a) (ha₂ : a₂' = e₂ ≫ a₂)
    (h : (∃ w, (ShortComplex.mk a b w).Exact) ∧ ∃ (δ : C ⟶ A₂) (w₁ : b ≫ δ = 0) (w₂ : δ ≫ a₂ = 0),
      (ShortComplex.mk _ _ w₁).Exact ∧ (ShortComplex.mk _ _ w₂).Exact) :
    (∃ w, (ShortComplex.mk a' b w).Exact) ∧ ∃ (δ : C ⟶ A₂') (w₁ : b ≫ δ = 0) (w₂ : δ ≫ a₂' = 0),
      (ShortComplex.mk _ _ w₁).Exact ∧ (ShortComplex.mk _ _ w₂).Exact := by
  obtain ⟨⟨w, h₀⟩, δ, w₁, w₂, h₁, h₂⟩ := h
  refine ⟨⟨by rw [ha, Category.assoc, w, comp_zero], ?_⟩, δ ≫ inv e₂,
    by rw [← Category.assoc, w₁, zero_comp],
    by rw [ha₂, Category.assoc, IsIso.inv_hom_id_assoc, w₂], ?_, ?_⟩
  · refine ShortComplex.exact_of_iso ?_ h₀
    exact ShortComplex.isoMk (asIso e).symm (Iso.refl _) (Iso.refl _) (by simp [ha]) (by simp)
  · refine ShortComplex.exact_of_iso ?_ h₁
    exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (asIso e₂).symm (by simp) (by simp)
  · refine ShortComplex.exact_of_iso ?_ h₂
    exact ShortComplex.isoMk (Iso.refl _) (asIso e₂).symm (Iso.refl _) (by simp) (by simp [ha₂])

/-- A map and the inclusion of its kernel give a short exact sequence onto the image. -/
theorem exists_shortExact_kernel_image {C : Type*} [Category C] [Abelian C] {A B : C} (p : A ⟶ B) :
    ∃ (I : C) (f : A ⟶ I) (g : I ⟶ B) (w : kernel.ι p ≫ f = 0),
      Mono g ∧ f ≫ g = p ∧ (ShortComplex.mk (kernel.ι p) f w).ShortExact := by
  refine ⟨_, Abelian.factorThruImage p, Abelian.image.ι p,
    by rw [← cancel_mono (Abelian.image.ι p), Category.assoc, Abelian.image.fac, kernel.condition,
      zero_comp], inferInstance, Abelian.image.fac p, ?_⟩
  refine ShortComplex.ShortExact.mk' ?_ inferInstance inferInstance
  refine ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι' _ _ fun g hg =>
    ⟨kernel.lift p g ?_, kernel.lift_ι _ _ _⟩)
  rw [← Abelian.image.fac p, ← Category.assoc, hg, zero_comp]

end CategoryTheory

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra operatorsRing Abelian.hasFiniteBiproducts

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  {U : X.left.Opens} {m : ℕ}

/-- **The long exact sequence of a presentation**, near an open where it is surjective. -/
theorem exists_chartDual_kernel_sequence {P M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (p : P ⟶ M) (hp : ∀ x ∈ U, Epi ((stalkAb _ x).map p)) (i j : ℤ) (hij : i + 1 = j) :
    (∃ w, (ShortComplex.mk ((chartDual X U i).map p.op)
      ((chartDual X U i).map (kernel.ι p).op) w).Exact) ∧
    ∃ (δ : (chartDual X U i).obj (op (kernel p)) ⟶ (chartDual X U j).obj (op M))
      (w₁ : (chartDual X U i).map (kernel.ι p).op ≫ δ = 0)
      (w₂ : δ ≫ (chartDual X U j).map p.op = 0),
      (ShortComplex.mk _ _ w₁).Exact ∧ (ShortComplex.mk _ _ w₂).Exact := by
  let R := differentialOperatorSheaf X
  let : HasDerivedCategory (SheafOfModules.{u} R) := HasDerivedCategory.standard _
  obtain ⟨I, f, g, w, hg, hfac, hS⟩ := exists_shortExact_kernel_image p
  have hι : ∀ x ∈ U, IsIso ((stalkAb R x).map g) := fun x hx => by
    have := hp x hx
    have : Epi ((stalkAb R x).map g) :=
      epi_of_epi_fac (((stalkAb R x).map_comp f _).symm.trans (congrArg (stalkAb R x).map hfac))
    exact isIso_of_mono_of_epi _
  have hmap : ∀ l, (chartDual X U l).map p.op =
      (chartDual X U l).map g.op ≫ (chartDual X U l).map f.op := fun l =>
    (congrArg (fun q : P ⟶ M => (chartDual X U l).map q.op) hfac.symm).trans
      ((chartDual X U l).map_comp g.op f.op)
  have hiso := fun l => isIso_chartDual_map (U := U) g hι l
  exact @exists_exact_of_iso_first _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (hiso i) _ (hiso j) (hmap i)
    (hmap j) (exists_chartDual_sequence (U := U) hS i j hij)

/-- A chart module is the image of a finite sum of the free module with a chart module as
kernel. -/
theorem exists_chart_presentation (hU : IsAffineOpen U)
    [IsNoetherianRing (differentialOperatorsOn X U)]
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : IsChartModule U M) :
    ∃ (l : ℕ) (p : sumFreeOn U l ⟶ M), IsChartModule U (kernel p) ∧
      Function.Surjective (sectionsMapLinear p U) ∧
        ∀ x ∈ U, Epi ((stalkAb _ x).map p) := by
  have : Module.Finite (differentialOperatorsOn X U) (sectionsModule X M U) := hM.2
  obtain ⟨l, s, hs⟩ := Module.Finite.exists_fin (R := differentialOperatorsOn X U)
    (M := sectionsModule X M U)
  have hp := surjective_sumFreeDesc U s hs
  have := finite_sections_sumFreeOn (X := X) U (m := l)
  have : _root_.IsNoetherian (differentialOperatorsOn X U)
      (sectionsModule X (sumFreeOn U l) U) := isNoetherian_of_isNoetherianRing_of_finite _ _
  exact ⟨l, sumFreeDesc U s,
    ⟨isLocalizingOn_kernel U (isLocalizingOn_sumFreeOn U hU) hM.1,
      Module.Finite.of_injective (sectionsMapLinear (kernel.ι (sumFreeDesc U s)) U)
        (injective_sectionsMapLinear_kernel_ι _ U)⟩,
    hp, fun x hx => epi_stalkAb_of_surjective U hU hM.1 hp hx⟩

/-- Away from the degree of the dimension the duals of finite sums of the free module vanish near
the chart. -/
theorem isZero_chartDual_sumFreeOn (hn : U ≤ dimensionLocus X m) {i : ℤ} (hi : i ≠ -(m : ℤ))
    (l : ℕ) : IsZero ((chartDual X U i).obj (op (sumFreeOn U l))) := by
  let F := (chartDual X U i).rightOp
  have e := F.mapBiproduct fun _ : Fin l => freeOn (differentialOperatorSheaf X) U
  have h : IsZero (F.obj (sumFreeOn U l)) := IsZero.of_iso
    ((IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext' _ _ fun j =>
      ((isZero_chartDual_freeOn hn hi).op).eq_of_src _ _)) e
  exact h.unop

variable (hU : IsAffineOpen U) (c : CoordinateSystem k Γ(X.left, U) (Fin m))

include hU c in
/-- **The dual of a chart module vanishes below degree `-m`** near a chart with `m`
coordinates. -/
theorem isZero_chartDual_of_lt {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hM : IsChartModule U M) {i : ℤ} (hi : i < -(m : ℤ)) :
    IsZero ((chartDual X U i).obj (op M)) := by
  have := smooth_sections (k := k) (X := X) hU
  have hn := le_dimensionLocus_of_coordinateSystem hU c
  have := isNoetherianRing_sections (X := X) hU
  have : IsNoetherianRing (differentialOperatorsOn X U) :=
    isNoetherianRing_differentialOperatorsOn U hU c
  suffices ∀ (d : ℕ) (i : ℤ), i < -(m : ℤ) → ∀ M, IsChartModule U M →
      HasProjectiveDimensionLT ((sectionsAt U).obj M) (d + 1) →
        IsZero ((chartDual X U i).obj (op M)) from
    this (m + 1) i hi M hM (hasProjectiveDimensionLT_sectionsAt hU c hM)
  intro d
  induction d with
  | zero =>
    intro i hi M hM hd
    obtain ⟨l, A, q, ⟨r⟩, hA, hsurj, hinj⟩ := exists_summand_of_projective hU hM
    have hq : ∀ x ∈ U, IsIso ((stalkAb (differentialOperatorSheaf X) x).map q) := fun x hx => by
      have := subsingleton_sections_kernel (U := U) q hinj
      have := epi_stalkAb_of_surjective U hU hM.1 hsurj hx
      have := Preadditive.mono_of_isZero_kernel ((stalkAb (differentialOperatorSheaf X) x).map q)
        ((isZero_stalkAb_of_subsingleton hU (isLocalizingOn_kernel U hA hM.1) hx).of_iso
          (PreservesKernel.iso (stalkAb (differentialOperatorSheaf X) x) q).symm)
      exact isIso_of_mono_of_epi _
    have := isIso_chartDual_map q hq i
    refine IsZero.of_iso ?_ (asIso ((chartDual X U i).map q.op))
    have hP := isZero_chartDual_sumFreeOn hn hi.ne l
    refine (IsZero.iff_id_eq_zero _).2 ?_
    rw [← (chartDual X U i).map_id, show 𝟙 (op A) = r.r.op ≫ r.i.op from
      (congrArg Quiver.Hom.op r.retract).symm, Functor.map_comp,
      hP.eq_of_tgt ((chartDual X U i).map r.r.op) 0, zero_comp]
  | succ d ih =>
    intro i hi M hM hd
    obtain ⟨l, p, hK, hp, hepi⟩ := exists_chart_presentation hU hM
    have hS : ((ShortComplex.mk (kernel.ι p) p (kernel.condition p)).map
        (sectionsAt U)).ShortExact := ShortComplex.ShortExact.mk'
      ((ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel p)).map_of_mono_of_preservesKernel
        (sectionsAt U) inferInstance inferInstance)
      ((ModuleCat.mono_iff_injective _).2 (injective_sectionsMapLinear_kernel_ι p U))
      ((ModuleCat.epi_iff_surjective _).2 hp)
    obtain ⟨-, δ, w₁, w₂, -, h₂⟩ :=
      exists_chartDual_kernel_sequence p hepi (i - 1) i (sub_add_cancel i 1)
    exact h₂.isZero_X₂
      ((ih (i - 1) (by omega) _ hK ((hS.hasProjectiveDimensionLT_X₃_iff d
        (projective_sectionsAt_sumFreeOn U)).1 hd)).eq_of_src _ _)
      ((isZero_chartDual_sumFreeOn hn hi.ne l).eq_of_tgt _ _)

end ClassicalLanglands

end
