/-
Lemmas only: bounds for the algebra of a number of strands give bounds for each quiver Hecke
algebra.
-/
import Canon.Bridge.Proofs.KLR.ToOther
import Canon.Lemmas.FloerLinks.Webster.MinusculeRings
import Canon.FoamCategories.Webster.Proofs.QuiverHecke.NilpotentModules

/-!
# From all weights of a size to one quiver Hecke algebra

The algebra `KLRAlgebra Q ν` is, up to isomorphism, a factor of the product
`SizeAlgebra hQ.toOther (card ν)`.  A factor is projective over the product, so a bound on the
projective dimensions of the modules of the product bounds those of the factor.

## Main results

* `FloerLinks.Webster.QuiverHecke.hasProjectiveDimensionLT_klrAlgebra`
-/

noncomputable section

open CategoryTheory Limits Canon.KLR

namespace FloerLinks.Webster.QuiverHecke

/-- An exact fully faithful functor that keeps projectives reflects bounds on projective
dimensions. -/
theorem hasProjectiveDimensionLT_of_map {C : Type*} [Category C] [Abelian C] [EnoughProjectives C]
    {E : Type*} [Category E] [Abelian E] (F : C ⥤ E) [F.Additive] [F.Full] [F.Faithful]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (hF : ∀ P : C, Projective P → Projective (F.obj P)) :
    ∀ (d : ℕ) (X : C), HasProjectiveDimensionLT (F.obj X) (d + 1) →
      HasProjectiveDimensionLT X (d + 1) := by
  intro d
  induction d with
  | zero =>
    intro X h
    exact projective_iff_hasProjectiveDimensionLT_one.1
      (F.projective_of_map_projective (projective_iff_hasProjectiveDimensionLT_one.2 h))
  | succ d ih =>
    intro X h
    let S : ShortComplex C := ShortComplex.mk (kernel.ι (Projective.π X)) (Projective.π X)
      (kernel.condition _)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _) }
    exact (hS.hasProjectiveDimensionLT_X₃_iff d (Projective.projective_over X)).2 (ih _
      (((hS.map_of_exact F).hasProjectiveDimensionLT_X₃_iff d
        (hF _ (Projective.projective_over X))).1 h))

universe u v

variable {I : Type u} {C : QuantumGroup.CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {ν : Multiset I}

/-- The sum of the dots on a strand is nilpotent where every dot is. -/
theorem isNilpotent_dotSum {B : Type*} [Ring B] [Algebra k B] (f : KLRAlgebra Q ν →ₐ[k] B)
    (h : ∀ a i, IsNilpotent (f (KLRAlgebra.dot Q a i))) (a : Fin (Multiset.card ν)) :
    IsNilpotent (f (KLRAlgebra.dotSum Q a)) := by
  have hmul : ∀ i j, i ≠ j → KLRAlgebra.dot Q a i * KLRAlgebra.dot Q a j = 0 := fun i j hij => by
    rw [← KLRAlgebra.dot_mul_idem Q a i, ← KLRAlgebra.idem_mul_dot Q a j, mul_assoc,
      ← mul_assoc (KLRAlgebra.idem Q i), KLRAlgebra.idem_mul_idem_of_ne Q hij, zero_mul, mul_zero]
  rw [KLRAlgebra.dotSum, map_sum]
  refine Commute.isNilpotent_sum (fun i _ => h a i) fun i j _ _ => ?_
  rcases eq_or_ne i j with rfl | hij
  · exact Commute.refl _
  · exact Commute.map (show Commute _ _ from (hmul i j hij).trans (hmul j i hij.symm).symm) f

/-- A bound for the modules of all weights of a size with nilpotent dots is a bound, plus one, for
the modules of the algebra of each weight with nilpotent dots. -/
theorem hasProjectiveDimensionLT_klrAlgebra (hQ : KLR.IsParameterPolynomials C Q) {b : ℕ}
    (hb : HasNilpotentBound k (SizeAlgebra hQ.toOther (Multiset.card ν))
      (Set.range (SizeAlgebra.X hQ.toOther)) b)
    (M : Type (max u v)) [AddCommGroup M] [Module (KLRAlgebra Q ν) M] [Module k M]
    [IsScalarTower k (KLRAlgebra Q ν) M] [FiniteDimensional k M]
    (h : ∀ (a : Fin (Multiset.card ν)) (i : KLRAlgebra.Seq ν),
      IsNilpotent (Algebra.lsmul k k M (KLRAlgebra.dot Q a i))) :
    HasProjectiveDimensionLT (ModuleCat.of (KLRAlgebra Q ν) M) (b + 1) := by
  classical
  let μ : I →₀ ℕ := Multiset.toFinsupp ν
  have hν : Finsupp.toMultiset μ = ν := Multiset.toFinsupp_toMultiset ν
  let w : SizeWeight I (Multiset.card ν) := ⟨μ, KLRAlgebra.size_eq_card hν⟩
  let e := KLRAlgebra.otherEquiv hν hQ
  let A := fun w : SizeWeight I (Multiset.card ν) => Canon.KLR.KLRAlgebra hQ.toOther w.1
  let π : SizeAlgebra hQ.toOther (Multiset.card ν) →ₐ[k] KLRAlgebra Q ν :=
    e.symm.toAlgHom.comp (Pi.evalAlgHom k A w)
  let : Module (SizeAlgebra hQ.toOther (Multiset.card ν)) M := Module.compHom M π.toRingHom
  have : IsScalarTower k (SizeAlgebra hQ.toOther (Multiset.card ν)) M :=
    ⟨fun c r x => by
      show π (c • r) • x = c • π r • x
      rw [map_smul, smul_assoc]⟩
  have hM : HasProjectiveDimensionLT
      (ModuleCat.of (SizeAlgebra hQ.toOther (Multiset.card ν)) M) (b + 1) := by
    have := hb M (by
      rintro _ ⟨a, rfl⟩
      show IsNilpotent (Algebra.lsmul k k M (π (SizeAlgebra.X hQ.toOther a)))
      rw [show π (SizeAlgebra.X hQ.toOther a) = KLRAlgebra.xNat Q ν a from
        KLRAlgebra.ofOther_x hν hQ a, KLRAlgebra.xNat]
      split_ifs
      · exact isNilpotent_dotSum _ h _
      · rw [map_zero]; exact IsNilpotent.zero)
    exact hasProjectiveDimensionLT_of_ge _ b _ b.le_succ
  let F := ModuleCat.restrictScalars.{max u v} e.symm.toRingEquiv.toRingHom
  let G := ModuleCat.restrictScalars.{max u v} (Pi.evalRingHom A w)
  have hexact : ∀ {R S : Type (max u v)} [Ring R] [Ring S] (f : R →+* S),
      PreservesFiniteLimits (ModuleCat.restrictScalars.{max u v} f) ∧
        PreservesFiniteColimits (ModuleCat.restrictScalars.{max u v} f) :=
    fun f => ((Functor.exact_tfae (ModuleCat.restrictScalars.{max u v} f)).out 1 3).1
      fun S hS => by
        rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hS ⊢
        exact hS
  have := (hexact (Pi.evalRingHom A w)).1
  have := (hexact (Pi.evalRingHom A w)).2
  have := (hexact e.symm.toRingEquiv.toRingHom).1
  have := (hexact e.symm.toRingEquiv.toRingHom).2
  have : G.Full := ⟨fun {X Y} g => ⟨ModuleCat.ofHom
    { toFun := g, map_add' := map_add g.hom
      map_smul' := fun r x => by
        have := g.hom.map_smul (Pi.single w r) x
        change g (Pi.single w r w • x) = Pi.single w r w • g x at this
        rw [Pi.single_eq_same] at this
        exact this }, rfl⟩⟩
  have hG : HasProjectiveDimensionLT (G.obj (F.obj (ModuleCat.of (KLRAlgebra Q ν) M))) (b + 1) :=
    hM
  exact hasProjectiveDimensionLT_of_map F (fun P hP => F.asEquivalence.map_projective_iff P |>.2 hP)
    _ _ (hasProjectiveDimensionLT_of_map G (fun P hP => projective_compHom_eval w P hP) _ _ hG)

end FloerLinks.Webster.QuiverHecke

end
