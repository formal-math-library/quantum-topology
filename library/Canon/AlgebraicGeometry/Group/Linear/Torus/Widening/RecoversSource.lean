import Mathlib.RingTheory.Finiteness.Descent
import Canon.AlgebraicGeometry.Group.Linear.Torus.Sanity


universe u
open CategoryTheory AlgebraicGeometry.FunctorOfPoints TensorProduct
open AlgebraicGeometry.AffineGroupScheme AlgebraicGeometry.AffineGroupScheme.Example
open AlgebraicGeometry.AffineGroupScheme.ReductiveExample
noncomputable section
namespace AlgebraicGeometry.AffineGroupScheme.TorusExample


section RecoversSource

theorem isCorepresentable_of_isSplitTorus {k : Type u} [CommRing k]
    (T : CommAlgCat.{u} k ⥤ GrpCat.{u}) (h : IsSplitTorus T) :
    (T ⋙ forget GrpCat).IsCorepresentable := by
  obtain ⟨n, ⟨e⟩⟩ := h
  exact ((splitTorusCorepresentableBy k n).ofIso
    (Functor.isoWhiskerRight e.symm (forget GrpCat))).isCorepresentable

variable {K : Type u} [Field K]

theorem isSplitTorus_iff_isTorusOfRank_and_iso (T : CommAlgCat.{u} K ⥤ GrpCat.{u})
    [(T ⋙ forget GrpCat).IsCorepresentable] :
    IsSplitTorus T ↔ ∃ n, IsTorusOfRank T n ∧ Nonempty (T ≅ splitTorus K n) := by
  constructor
  · rintro ⟨n, ⟨e⟩⟩
    exact ⟨n, ⟨Functor.isoWhiskerLeft _ e ≪≫ splitTorusBaseChange K _ n⟩, ⟨e⟩⟩
  · rintro ⟨n, -, he⟩
    exact ⟨n, he⟩

theorem isTorus_of_isSplitTorus (T : CommAlgCat.{u} K ⥤ GrpCat.{u})
    [(T ⋙ forget GrpCat).IsCorepresentable] (h : IsSplitTorus T) : IsTorus T :=
  let ⟨n, hn, _⟩ := (isSplitTorus_iff_isTorusOfRank_and_iso T).1 h
  ⟨n, hn⟩

theorem isAlgebraicGroup_of_isTorusOfRank (T : CommAlgCat.{u} K ⥤ GrpCat.{u})
    [(T ⋙ forget GrpCat).IsCorepresentable] {n : ℕ} (h : IsTorusOfRank T n) :
    IsAlgebraicGroup T := by
  obtain ⟨e⟩ := h
  let S := SeparableClosure K
  let c₁ := CommAlgCat.corepresentableByBaseChange K S (T ⋙ forget GrpCat).corepresentableBy
  let c₂ := (splitTorusCorepresentableBy S n).ofIso (Functor.isoWhiskerRight e.symm (forget GrpCat))
  let a := CommAlgCat.algEquivOfIso (c₂.uniqueUpToIso c₁)
  have : Algebra.FiniteType S
      (S ⊗[K] ringOfFunctions (C := CommAlgCat.{u} K) (T ⋙ forget GrpCat)) :=
    Algebra.FiniteType.equiv inferInstance a
  exact Algebra.FiniteType.of_finiteType_tensorProduct_of_faithfullyFlat S

theorem isAlgebraicGroup_of_isTorus (T : CommAlgCat.{u} K ⥤ GrpCat.{u})
    [(T ⋙ forget GrpCat).IsCorepresentable] (h : IsTorus T) : IsAlgebraicGroup T :=
  let ⟨_, hn⟩ := h
  isAlgebraicGroup_of_isTorusOfRank T hn

theorem isAlgebraicGroup_of_isAnisotropic (T : CommAlgCat.{u} K ⥤ GrpCat.{u})
    [(T ⋙ forget GrpCat).IsCorepresentable] (h : IsAnisotropic T) : IsAlgebraicGroup T :=
  isAlgebraicGroup_of_isTorus T h.1

variable {G : CommAlgCat.{u} K ⥤ GrpCat.{u}} [(G ⋙ forget GrpCat).IsCorepresentable]

theorem rank_eq_zero_of_forall_not_isMaximalTorus
    (h : ∀ T : ClosedSubgroup G, ¬ T.IsMaximalTorus) : rank G = 0 :=
  Nat.sInf_eq_zero.2 (Or.inr (Set.eq_empty_iff_forall_notMem.2 fun _ ⟨T, hT, _⟩ => h T hT))

theorem exists_isMaximalTorus_isTorusOfRank_rank (h : ∃ T : ClosedSubgroup G, T.IsMaximalTorus) :
    ∃ T : ClosedSubgroup G, T.IsMaximalTorus ∧ IsTorusOfRank T.group (rank G) := by
  obtain ⟨T, hT⟩ := h
  obtain ⟨n, hn⟩ := hT.1
  exact Nat.sInf_mem (s := {n | ∃ T : ClosedSubgroup G, T.IsMaximalTorus ∧
    IsTorusOfRank T.group n}) ⟨n, T, hT, hn⟩

theorem rank_eq_of_isMaximalTorus_of_forall (T : ClosedSubgroup G) (hT : T.IsMaximalTorus)
    {n : ℕ} (hn : IsTorusOfRank T.group n)
    (hinv : ∀ T' : ClosedSubgroup G, T'.IsMaximalTorus → ∀ m, IsTorusOfRank T'.group m → m = n) :
    rank G = n :=
  le_antisymm (Nat.sInf_le ⟨T, hT, hn⟩)
    (le_csInf ⟨n, T, hT, hn⟩ fun m ⟨T', hT', hm⟩ => (hinv T' hT' m hm).ge)

end RecoversSource

end AlgebraicGeometry.AffineGroupScheme.TorusExample
end
