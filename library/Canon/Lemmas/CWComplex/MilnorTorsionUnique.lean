/-
The Milnor torsions of a finite CW complex differ by signs and elements of `H`.
-/
import Canon.AlgebraicTopology.MilnorTorsion
import Canon.Lemmas.Covering.MaximalAbelianExistence
import Canon.Lemmas.Covering.MaximalAbelianUnique
import Canon.Lemmas.CWComplex.CircleMilnorTorsion
import Canon.Lemmas.CWComplex.CoveringIso
import Canon.Lemmas.CWComplex.LocallyPathConnected
import Canon.Lemmas.CWComplex.TorsionChoices

/-!
# Uniqueness of the Milnor torsion up to `± H`

Two maximal abelian coverings of a finite CW complex are isomorphic over it, compatibly with the
translations, and the Reidemeister torsions in one covering differ by factors `± φ(g)`.  So any
two Milnor torsions differ by a sign and an element of `H = H₁(X) / Tors H₁(X)`.
-/

universe u

open CategoryTheory AlgebraicTopology Topology.RelCWComplex

namespace Topology.CWComplex.IsMilnorTorsion

variable {X : Type u} [TopologicalSpace X] [ConnectedSpace X] [T2Space X]
  [CWComplex (Set.univ : Set X)] [Finite (Set.univ : Set X)]

/-- A Milnor torsion is a Reidemeister torsion in every maximal abelian covering. -/
theorem isReidemeisterTorsion {E : Type u} [TopologicalSpace E]
    [AddAction (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) E]
    {p : C(E, X)} (hp : IsMaximalAbelianCovering p) {τ} (h : IsMilnorTorsion (X := X) τ) :
    IsReidemeisterTorsion hp.1.toMultiplicative (milnorHom X) τ := by
  obtain ⟨E', _, _, p', hp', f', o, k, ord, htor⟩ := h
  have hlpc : LocallyPathConnectedSpace X := Topology.CWComplex.locallyPathConnectedSpace X
  have := hp'.2.1
  obtain ⟨a'⟩ := (inferInstance : Nonempty E')
  obtain ⟨a, ha⟩ := hp.1.surjective (p' a')
  obtain ⟨Φ, hΦ, hΦG, -⟩ := hp'.exists_homeomorph hp ha.symm
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.1
    (FiniteDimensional.eventually_isEmpty_cell (C := (Set.univ : Set X)) (D := ∅))
  have hk : ∀ i, m < i → k i = 0 := by
    intro i hi
    have h1 := hm i hi.le
    have h2 : IsEmpty (Fin (k i)) := (ord i).isEmpty
    by_contra h3
    exact h2.elim ⟨0, Nat.pos_of_ne_zero h3⟩
  let Φc : C(E', E) := ⟨Φ, Φ.continuous⟩
  let f : FundamentalFamily p := FundamentalFamily.mk hp.1.isCoveringMap
    (fun n i => Φc.comp (f'.lift n i)) (fun n i v => (hΦ _).trans (f'.apply_lift n i v))
  exact ⟨f, o, k, ord, htor.of_homeomorph m hk Φ hΦ
    (fun g y => hΦG (Multiplicative.toAdd g) y) (fun n i v => rfl)⟩

/-- Any two Milnor torsions differ by a sign and an element of `H`. -/
theorem exists_eq_mul {τ τ'} (h : IsMilnorTorsion (X := X) τ)
    (h' : IsMilnorTorsion (X := X) τ') :
    ∃ (ε : ℤˣ) (g : Multiplicative
      ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)))),
      τ' = ((ε : ℤ) : FractionRing _) *
        algebraMap _ _ (MonoidAlgebra.of ℤ _ g) * τ := by
  obtain ⟨E, _, _, p, hp, hτ⟩ := h
  obtain ⟨f, o, k, ord, c, hc, rfl⟩ := hτ
  obtain ⟨f', o', k', ord', c', hc', rfl⟩ := h'.isReidemeisterTorsion hp
  have hkk : k' = k := funext fun n => Fin.equiv_iff_eq.1 ⟨(ord' n).trans (ord n).symm⟩
  subst hkk
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.1
    (FiniteDimensional.eventually_isEmpty_cell (C := (Set.univ : Set X)) (D := ∅))
  have hk : ∀ i, m < i → k' i = 0 := by
    intro i hi
    have h1 := hm i hi.le
    have h2 : IsEmpty (Fin (k' i)) := (ord i).isEmpty
    by_contra h3
    exact h2.elim ⟨0, Nat.pos_of_ne_zero h3⟩
  have := hp.1.toMultiplicative.toContinuousConstSMul
  obtain ⟨ε, g, he⟩ := RelCWComplex.exists_acyclicTorsion_extendScalars_eq_mul
    hp.1.toMultiplicative (milnorHom X) f f' o o' ord ord' c c' hc hc' m hk
  refine ⟨ε, Multiplicative.ofAdd (QuotientAddGroup.mk (Multiplicative.toAdd g)), ?_⟩
  rw [← milnorHom_of_ofAdd]
  exact he

/-- A connected finite CW complex has a Milnor torsion. -/
theorem exists_of_connectedSpace : ∃ τ, IsMilnorTorsion (X := X) τ := by
  obtain ⟨E, _, _, p, hp⟩ := exists_isMaximalAbelianCovering (X := X)
  exact exists_isMilnorTorsion_of_isMaximalAbelianCovering hp

end Topology.CWComplex.IsMilnorTorsion
