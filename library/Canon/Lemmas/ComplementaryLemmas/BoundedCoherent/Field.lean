import Canon.Lemmas.ComplementaryLemmas.BoundedCoherent.Noetherian
import Canon.Lemmas.ComplementaryLemmas.TensorComplexes.FieldDegrees

/-!
# Bounded coherent complexes over a field

Over a field the derived tensor product of two bounded coherent complexes is bounded coherent.
-/

universe u

open CategoryTheory Limits MonoidalCategory HomologicalComplex DerivedCategory

namespace ComplementaryLemmas.TensorComplexes

section Complexes

variable {R : Type u} [CommRing R]

/-- A tensor product of complexes of finite modules, one of them bounded, has finite terms. -/
lemma finite_tensorObj_X {K L : CochainComplex (ModuleCat.{u} R) ℤ}
    (hK : ∀ p, Module.Finite R (K.X p)) (hL : ∀ q, Module.Finite R (L.X q)) {N : ℤ}
    (hN : ∀ p, N < |p| → IsZero (K.X p)) (n : ℤ) : Module.Finite R ((K ⊗ L).X n) := by
  let S : Submodule R ((K ⊗ L).X n) := ⨆ p ∈ Finset.Icc (-N) N,
    LinearMap.range (ιTensorObj K L p (n - p) n (add_sub_cancel p n)).hom
  have hS : S.FG := Submodule.fg_biSup _ _ fun p _ => by
    have := hK p
    have := hL (n - p)
    have : Module.Finite R (K.X p ⊗ L.X (n - p) : ModuleCat.{u} R) :=
      inferInstanceAs (Module.Finite R (TensorProduct R (K.X p) (L.X (n - p))))
    exact Module.Finite.iff_fg.1 (Module.Finite.range _)
  have h₀ : ModuleCat.ofHom S.mkQ = 0 := by
    refine mapBifunctor.hom_ext fun p q hpq => ?_
    by_cases hp : N < |p|
    · exact ((tensorRight (L.X q)).map_isZero (hN p hp)).eq_of_src _ _
    · obtain rfl : q = n - p := eq_sub_of_add_eq' hpq
      refine (ModuleCat.hom_ext (LinearMap.ext fun x => ?_)).trans comp_zero.symm
      exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_iSup_of_mem p
        (Submodule.mem_iSup_of_mem (Finset.mem_Icc.2 (abs_le.1 (not_lt.1 hp))) ⟨x, rfl⟩))
  have h₁ : S = ⊤ := S.ker_mkQ.symm.trans
    ((congrArg (fun f => LinearMap.ker (ModuleCat.Hom.hom f)) h₀).trans LinearMap.ker_zero)
  exact ⟨h₁ ▸ hS⟩

variable [HasDerivedCategory.{u} (ModuleCat.{u} R)] [IsNoetherianRing R]

/-- A bounded complex of finite modules over a noetherian ring has finite homology. -/
lemma noetherianHomology_Q {K : CochainComplex (ModuleCat.{u} R) ℤ}
    (hK : ∀ p, Module.Finite R (K.X p)) {N : ℤ} (hN : ∀ p, N < |p| → IsZero (K.X p)) :
    noetherianHomology R (Q.obj K) := by
  have e (n : ℤ) : (homologyFunctor (ModuleCat.{u} R) n).obj (Q.obj K) ≅ K.homology n :=
    (homologyFunctorFactors (ModuleCat.{u} R) n).app K
  refine ⟨fun n => ?_, N, fun n hn => ?_⟩
  · have := hK n
    have : IsNoetherian R (K.cycles n) := isNoetherian_of_injective (K.iCycles n).hom
      ((ModuleCat.mono_iff_injective _).1 inferInstance)
    have : IsNoetherian R (K.homology n) := isNoetherian_of_surjective (K.homologyπ n).hom
      (LinearMap.range_eq_top.2 ((ModuleCat.epi_iff_surjective _).1 inferInstance))
    exact isNoetherian_of_linearEquiv (e n).symm.toLinearEquiv
  · exact (ExactAt.of_isZero (hN n hn)).isZero_homology.of_iso (e n)

end Complexes

variable {k : Type u} [Field k] [HasDerivedCategory.{u} (ModuleCat.{u} k)]

attribute [local instance] derivedMonoidal kFlatQMonoidal

/-- Over a field a complex with bounded finite homology comes from a bounded complex of finite
modules. -/
lemma exists_iso_Q_of_noetherianHomology {X : DerivedCategory (ModuleCat.{u} k)}
    (hX : noetherianHomology k X) : ∃ (K : CochainComplex (ModuleCat.{u} k) ℤ) (N : ℤ),
      (∀ p, Module.Finite k (K.X p)) ∧ (∀ p, N < |p| → IsZero (K.X p)) ∧
        Nonempty (X ≅ Q.obj K) := by
  have := ModuleCat.splitMonoCategory k
  let L := Q.objPreimage X
  let i : Q.obj L ≅ X := Q.objObjPreimageIso X
  obtain ⟨f, hf⟩ := CochainComplex.exists_quasiIso_from_homology L
  have e (n : ℤ) : L.homology n ≅ (homologyFunctor (ModuleCat.{u} k) n).obj X :=
    ((homologyFunctorFactors (ModuleCat.{u} k) n).app L).symm ≪≫ (homologyFunctor _ n).mapIso i
  obtain ⟨N, hN⟩ := hX.2
  refine ⟨_, N, fun p => ?_, fun p hp => (hN p hp).of_iso (e p), ⟨i.symm ≪≫ (asIso (Q.map f)).symm⟩⟩
  have := hX.1 p
  exact Module.Finite.equiv (e p).symm.toLinearEquiv

/-- **Bounded coherent complexes over a field** contain the unit and are closed under derived tensor
products. -/
instance : (isBoundedPseudoCoherent.{u} (DerivedCategory (ModuleCat.{u} k))).IsMonoidal := by
  rw [isBoundedPseudoCoherent_eq_noetherianHomology]
  exact {
    prop_unit := (noetherianHomology k).prop_of_iso (Functor.Monoidal.εIso (kFlatQ k)).symm
      ((noetherianHomology k).prop_of_iso
        ((singleFunctorIsoCompQ (ModuleCat.{u} k) 0).app (ModuleCat.of k k))
        (noetherianHomology_of_factorsFiniteSums factorsFiniteSums_free))
    prop_tensor X Y hX hY := by
      obtain ⟨K, a, hK, hK', ⟨i⟩⟩ := exists_iso_Q_of_noetherianHomology hX
      obtain ⟨L, b, hL, hL', ⟨j⟩⟩ := exists_iso_Q_of_noetherianHomology hY
      refine (noetherianHomology k).prop_of_iso ((i ⊗ᵢ j) ≪≫ tensorIso K L).symm
        (noetherianHomology_Q (finite_tensorObj_X hK hL hK') (N := a + b) fun n hn =>
          isZero_tensorObj_X fun p q hpq => ?_)
      by_cases hp : a < |p|
      · exact .inl (hK' p hp)
      · refine .inr (hL' q ?_)
        have := abs_add_le p q
        rw [hpq] at this
        lia }

end ComplementaryLemmas.TensorComplexes
