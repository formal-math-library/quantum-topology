import Canon.Lemmas.ClassicalLanglands.DerivedTensor.InducedComplex
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.StalkTorConstants
import Canon.Lemmas.ClassicalLanglands.SixOperations.RelativeDeRhamStalk

/-!
# Regular sections on the stalks of the resolution by induced modules

Over a field the stalks of an induced module `R ⊗_k N` are sums of copies of those of `R`, and the
terms of the totalised induced resolution of a complex are retracts of sheafified induced modules.
So sections of `R` regular on the left of a stalk of `R` are regular on that stalk of these terms.

## Main results

* `SheafRightQuotient.isStalkRegular_sheafResolution_X`.
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace Opposite

namespace ClassicalLanglands.SixOperations.SheafRightQuotient

open DerivedTensor (ringStalk stalkObj moduleStalk)

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) {U : Opens X}
  {d : ℕ} (a : Fin d → R.obj.obj (op U)) {x : X} (hx : x ∈ U)

/-- Multiplication by one of the germs on a module over the stalk of the ring. -/
abbrev germSMul (N : ModuleCat.{u} (ringStalk R.obj x)) (l : Fin d) : N →+ N :=
  DistribSMul.toAddMonoidHom N (germElt R a hx l)

/-- The germs act as a regular sequence on a module over the stalk of the ring. -/
def IsGermRegular (N : ModuleCat.{u} (ringStalk R.obj x)) : Prop :=
  ∀ (i : Fin d) (t : N),
    germSMul R a hx N i t ∈ (⨆ l : {l : Fin d // l.1 < i.1}, (germSMul R a hx N l).range) →
      t ∈ ⨆ l : {l : Fin d // l.1 < i.1}, (germSMul R a hx N l).range

theorem map_mem_germSpan {N N' : ModuleCat.{u} (ringStalk R.obj x)}
    (g : N →ₗ[ringStalk R.obj x] N') {j : ℕ} {t : N}
    (ht : t ∈ ⨆ l : {l : Fin d // l.1 < j}, (germSMul R a hx N l).range) :
    g t ∈ ⨆ l : {l : Fin d // l.1 < j}, (germSMul R a hx N' l).range :=
  (iSup_le fun l ↦ by
    rintro _ ⟨t, rfl⟩
    exact AddSubgroup.mem_iSup_of_mem l ⟨g t, (g.map_smul _ t).symm⟩ :
      (⨆ l : {l : Fin d // l.1 < j}, (germSMul R a hx N l).range) ≤
        (⨆ l : {l : Fin d // l.1 < j}, (germSMul R a hx N' l).range).comap g.toAddMonoidHom) ht

variable {R a hx}

/-- Regularity passes to retracts. -/
theorem IsGermRegular.of_retract {N N' : ModuleCat.{u} (ringStalk R.obj x)} {s : N ⟶ N'}
    {r : N' ⟶ N} (h : s ≫ r = 𝟙 N) (hN' : IsGermRegular R a hx N') :
    IsGermRegular R a hx N := fun i t ht ↦ by
  have e : s.hom (germSMul R a hx N i t) = germSMul R a hx N' i (s.hom t) :=
    s.hom.map_smul (germElt R a hx i) t
  have hs := hN' i (s.hom t) (e ▸ map_mem_germSpan R a hx s.hom ht)
  have := map_mem_germSpan R a hx r.hom hs
  rwa [show r.hom (s.hom t) = t from ConcreteCategory.congr_hom h t] at this

/-- Regularity passes to sums of copies. -/
theorem IsGermRegular.finsupp {N : ModuleCat.{u} (ringStalk R.obj x)}
    (hN : IsGermRegular R a hx N) (κ : Type u) :
    IsGermRegular R a hx (ModuleCat.of (ringStalk R.obj x) (κ →₀ N)) := fun i t ht ↦ by
  classical
  change (κ →₀ N) at t
  rw [← Finsupp.sum_single t]
  refine sum_mem fun j _ ↦ map_mem_germSpan R a hx
    (N' := ModuleCat.of (ringStalk R.obj x) (κ →₀ N)) (Finsupp.lsingle j) (hN i _ ?_)
  exact map_mem_germSpan R a hx (N := ModuleCat.of (ringStalk R.obj x) (κ →₀ N))
    (Finsupp.lapply j) ht

variable (R a hx)

theorem isStalkRegular_iff (M : SheafOfModules.{u} R) :
    IsStalkRegular R a hx M ↔ IsGermRegular R a hx ((moduleStalk R.obj x).obj M.val) :=
  Iff.rfl

variable {k : Type u} [Field k] (α : constRing X k ⟶ R.obj)

/-- Germs regular on the stalk of `R` are regular on that of a retract of an induced module. -/
theorem isGermRegular_of_isSplitEpi (hR : IsStalkRegular R a hx (SheafOfModules.unit R))
    (M : PresheafOfModules.{u} R.obj) (hM : IsSplitEpi ((inducedAction α).app M)) :
    IsGermRegular R a hx ((moduleStalk R.obj x).obj M) := by
  obtain ⟨⟨s, hs⟩⟩ := hM.exists_splitEpi
  obtain ⟨κ, ⟨e⟩⟩ := (scalarBimodule α).exists_constTensorStalkEquiv
    ((PresheafOfModules.restrictScalars α).obj M) x
  refine IsGermRegular.of_retract (r := (moduleStalk R.obj x).map ((inducedAction α).app M))
    (s := (moduleStalk R.obj x).map s) ?_ ?_
  · rw [← Functor.map_comp, hs]
    exact (moduleStalk R.obj x).map_id M
  · exact IsGermRegular.of_retract e.toModuleIso.inv_hom_id
      (((isStalkRegular_iff R a hx _).1 hR).finsupp κ)

/-- **The induced resolution.** Germs regular on the stalk of `R` are regular on those of the
terms of the totalised induced resolution. -/
theorem isStalkRegular_sheafResolution_X (hR : IsStalkRegular R a hx (SheafOfModules.unit R))
    (K : CochainComplex (SheafOfModules.{u} R) ℤ) (n : ℤ) :
    IsStalkRegular R a hx (((sheafResolution α).obj K).X n) := by
  obtain ⟨M, hM, ⟨e⟩⟩ := exists_sheafResolution_X_iso α K n
  rw [isStalkRegular_iff]
  let i := RelativeBimodule.sheafifiedModuleStalkIso (R := R) M x ≪≫
    (moduleStalk R.obj x).mapIso ((SheafOfModules.forget R).mapIso e)
  exact (isGermRegular_of_isSplitEpi R a hx α hR M hM).of_retract i.inv_hom_id

end ClassicalLanglands.SixOperations.SheafRightQuotient

end
