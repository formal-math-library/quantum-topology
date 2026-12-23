/-
The Milnor torsion as the image of the maximal abelian torsion.
-/
import Canon.EulerStructure.MaximalAbelianTorsion
import Canon.Lemmas.CWComplex.MilnorInvariance
import Canon.Lemmas.CWComplex.SemilocallySimplyConnected
import Canon.Lemmas.EulerStructure.TorsionHomology
import Canon.Lemmas.EulerStructure.TorsionMatrix
import Canon.Lemmas.EulerStructure.VertexShift
import Canon.Lemmas.GroupRing.Basic
import Canon.Lemmas.GroupRing.FiniteKernel
import Canon.Lemmas.Torsion.FieldMap
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# The Milnor torsion from the torsions of Euler structures

Let `X` be a finite connected CW complex, `H = H₁(X) / Tors H₁(X)` and `K = Q(ℤ[H])`.

* The Milnor torsions are closed under multiplication by `± h`, `h ∈ H`, and so do not depend on
  the CW structure: `Topology.CWComplex.IsMilnorTorsion.mul`, `of_structures`.
* The torsion of an Euler structure for `ℤ[H₁(X)] → K` is a Milnor torsion:
  `Topology.CWComplex.IsEulerTorsion.isMilnorTorsion`.
* As the torsion subgroup of `H₁(X)` is finite, `ℤ[H₁(X)] → K` extends to a homomorphism
  `Q(H₁(X)) → K`; it factors through one of the fields that make up `Q(H₁(X))`, and as torsions
  commute with homomorphisms of fields it carries the maximal abelian torsion to a Milnor
  torsion: `Topology.CWComplex.IsMaximalAbelianTorsion.isMilnorTorsion_of_comp_eq`.
-/

universe u

open CategoryTheory AlgebraicTopology Topology.RelCWComplex

namespace Topology.CWComplex

variable {X : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]
  [Finite (Set.univ : Set X)] [ConnectedSpace X]

/-- **Milnor torsions may be multiplied by a sign and an element of `H`.** -/
theorem IsMilnorTorsion.mul {τ} (h : IsMilnorTorsion (X := X) τ) (ε : ℤˣ)
    (g : Multiplicative ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)))) :
    IsMilnorTorsion (X := X)
      (((ε : ℤ) : FractionRing _) * algebraMap _ _ (MonoidAlgebra.of ℤ _ g) * τ) := by
  obtain ⟨E, _, _, p, hp, f, o, k, ord, c, hc, rfl⟩ := h
  have := hp.1.toMultiplicative.toContinuousConstSMul
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (Multiplicative.toAdd g)
  obtain ⟨i₀⟩ := nonempty_cell_zero (X := X)
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.1
    (FiniteDimensional.eventually_isEmpty_cell (C := (Set.univ : Set X)) (D := ∅))
  have hk : ∀ i, m < i → k i = 0 := by
    intro i hi
    have h1 := hm i hi.le
    have h2 : IsEmpty (Fin (k i)) := (ord i).isEmpty
    by_contra h3
    exact h2.elim ⟨0, Nat.pos_of_ne_zero h3⟩
  obtain ⟨f', o', c', hc', he⟩ :=
    RelCWComplex.exists_basis_acyclicTorsion_extendScalars_eq_mul hp.1.toMultiplicative
      (milnorHom X) f o ord c hc m hk i₀ ε (Multiplicative.ofAdd a)
  refine ⟨E, inferInstance, inferInstance, p, hp, f', o', k, ord, c', hc', ?_⟩
  rw [milnorHom_of_ofAdd, ha] at he
  exact he.symm

omit [CWComplex (Set.univ : Set X)] [Finite (Set.univ : Set X)] in
/-- **Milnor torsions do not depend on the CW structure.** -/
theorem IsMilnorTorsion.of_structures (cw cw' : CWComplex (Set.univ : Set X))
    (fin : letI := cw; Finite (Set.univ : Set X)) (fin' : letI := cw'; Finite (Set.univ : Set X))
    {τ} (h : letI := cw; letI := fin; IsMilnorTorsion (X := X) τ) :
    letI := cw'; letI := fin'; IsMilnorTorsion (X := X) τ := by
  let _ := cw'; let _ := fin'
  obtain ⟨τ', h'⟩ := IsMilnorTorsion.exists_of_connectedSpace (X := X)
  obtain ⟨ε, g, rfl⟩ := IsMilnorTorsion.exists_eq_mul_of_structures cw' cw fin' fin h' h
  exact h'.mul ε g

/-- **The torsion of an Euler structure over `Q(ℤ[H])` is a Milnor torsion.** -/
theorem IsEulerTorsion.isMilnorTorsion {e : EulerStructure X} {ω : HomologyOrientation X} {t}
    (h : IsEulerTorsion (milnorHom X) e ω t) : IsMilnorTorsion (X := X) t := by
  obtain ⟨E, _, _, p, hp, hc⟩ := h
  obtain ⟨s, t₀, ht₀, rfl⟩ := hc.exists_isReidemeisterTorsion
  have h := IsMilnorTorsion.mul (X := X) ⟨E, inferInstance, inferInstance, p, hp, ht₀⟩ s 1
  simpa [← MonoidAlgebra.one_def] using h

variable (X) in
/-- The non-zero-divisors of `ℤ[H₁(X)]` stay non-zero in `Q(ℤ[H])`. -/
theorem milnorHom_ne_zero_of_mem_nonZeroDivisors
    {x : MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)))}
    (hx : x ∈ nonZeroDivisors _) : milnorHom X x ≠ 0 := by
  let A : Type u := ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)
  let _ : Module ℤ A := AddCommGroup.toIntModule A
  have : AddGroup.FG A := homology_one_fg (X := X)
  have : Module.Finite ℤ A := Module.Finite.iff_addGroup_fg.2 ‹_›
  have : _root_.Finite (Submodule.torsion ℤ A) :=
    Module.finite_of_fg_torsion _ (Submodule.torsion_isTorsion (R := ℤ) (M := A))
  have : _root_.Finite (AddCommGroup.torsion A) :=
    _root_.Finite.of_injective (β := Submodule.torsion ℤ A)
      (fun a => ⟨a.1, by
        rw [← Submodule.mem_toAddSubgroup, Submodule.torsion_int]
        exact a.2⟩)
      fun a b hab => Subtype.ext (congrArg Subtype.val hab :)
  have : _root_.Finite (AddMonoidHom.toMultiplicative
      (QuotientAddGroup.mk' (AddCommGroup.torsion A))).ker := by
    refine _root_.Finite.of_injective (β := AddCommGroup.torsion A)
      (fun k => ⟨Multiplicative.toAdd k.1, ?_⟩) fun k l hkl => Subtype.ext ?_
    · exact (QuotientAddGroup.eq_zero_iff _).1 (congrArg Multiplicative.toAdd k.2)
    · exact congrArg (fun a : AddCommGroup.torsion A => Multiplicative.ofAdd a.1) hkl
  unfold milnorHom
  rw [RingHom.comp_apply, ne_eq, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
  exact MonoidAlgebra.mapDomainRingHom_ne_zero_of_mem_nonZeroDivisors hx

variable (X) in
/-- The homomorphism `ℤ[H₁(X)] → Q(ℤ[H])` extends to the ring of fractions `Q(H₁(X))`. -/
theorem exists_comp_algebraMap_eq_milnorHom :
    ∃ g : FractionRing (MonoidAlgebra ℤ (Multiplicative
        (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)))) →+* _,
      g.comp (algebraMap _ _) = milnorHom X :=
  ⟨IsLocalization.lift fun y : nonZeroDivisors _ =>
    isUnit_iff_ne_zero.2 (milnorHom_ne_zero_of_mem_nonZeroDivisors X y.2),
    IsLocalization.lift_comp _⟩

/-- **The image of the maximal abelian torsion in `Q(ℤ[H])` is a Milnor torsion.** -/
theorem IsMaximalAbelianTorsion.isMilnorTorsion_of_comp_eq {e : EulerStructure X}
    {ω : HomologyOrientation X}
    {q : FractionRing (MonoidAlgebra ℤ (Multiplicative
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))))}
    (hq : IsMaximalAbelianTorsion e ω q)
    {g : FractionRing (MonoidAlgebra ℤ (Multiplicative
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)))) →+* _}
    (hg : g.comp (algebraMap _ _) = milnorHom X) : IsMilnorTorsion (X := X) (g q) := by
  obtain ⟨E, _, _, p, hp⟩ := exists_isMaximalAbelianCovering (X := X)
  obtain ⟨f, N, ord, b, s, -, -, hall⟩ := IsEulerTorsion.exists_basis_forall hp e ω
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.1
    (FiniteDimensional.eventually_isEmpty_cell (C := (Set.univ : Set X)) (D := ∅))
  have hN : ∀ i, m < i → N i = 0 := by
    intro i hi
    have h1 := hm i hi.le
    have h2 : IsEmpty (Fin (N i)) := (ord i).isEmpty
    by_contra h3
    exact h2.elim ⟨0, Nat.pos_of_ne_zero h3⟩
  have : Group.FG (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))) :=
    GroupFG.iff_add_fg.2 (homology_one_fg (X := X))
  have := GroupRing.isArtinianRing_fractionRing (Multiplicative
    (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)))
  have hprime : (RingHom.ker g).IsPrime := RingHom.ker_isPrime g
  have hmax : (RingHom.ker g).IsMaximal := IsArtinianRing.isMaximal_of_isPrime _
  let 𝔪 : MaximalSpectrum _ := ⟨RingHom.ker g, hmax⟩
  let _ := Ideal.Quotient.field 𝔪.asIdeal
  let σ := Ideal.Quotient.lift 𝔪.asIdeal g fun a ha => ha
  have hσ : ∀ x, σ (Ideal.Quotient.mk 𝔪.asIdeal (algebraMap _ _ x)) = milnorHom X x := fun x =>
    RingHom.congr_fun hg x
  have hval := IsEulerTorsion.unique (hq 𝔪) (hall _ ((Ideal.Quotient.mk 𝔪.asIdeal).comp
    (algebraMap _ _)))
  have hcongr : ∀ {K : Type u} [Field K] (M M' : ∀ i, Matrix (Fin (N i)) (Fin (N (i + 1))) K),
      M = M' → ∀ hM hM', Torsion.acyclicTorsion (Torsion.matrixComplex M hM)
          (Torsion.matrixBasis M hM fun _ => Equiv.refl _) =
        Torsion.acyclicTorsion (Torsion.matrixComplex M' hM')
          (Torsion.matrixBasis M' hM' fun _ => Equiv.refl _) := by
    rintro K _ M _ rfl hM hM'
    rfl
  refine IsEulerTorsion.isMilnorTorsion (e := e) (ω := ω) ?_
  convert hall _ (milnorHom X) using 1
  calc g q = σ (Ideal.Quotient.mk 𝔪.asIdeal q) := (Ideal.Quotient.lift_mk _ _ _).symm
    _ = _ := by
      rw [hval, map_mul, map_intCast, ← Torsion.acyclicTorsion_matrixComplex_map' σ _ _ _ m hN]
      congr 1
      exact hcongr _ _ (funext fun i => Matrix.ext fun a c => hσ _) _ _

/-- **The projection of an integral maximal abelian torsion is a Milnor torsion.** -/
theorem IsMaximalAbelianTorsion.isMilnorTorsion_milnorHom {e : EulerStructure X}
    {ω : HomologyOrientation X}
    {x : MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)))}
    (hx : IsMaximalAbelianTorsion e ω (algebraMap _ _ x)) :
    IsMilnorTorsion (X := X) (milnorHom X x) := by
  obtain ⟨g, hg⟩ := exists_comp_algebraMap_eq_milnorHom X
  rw [← hg]
  exact hx.isMilnorTorsion_of_comp_eq hg

end Topology.CWComplex
