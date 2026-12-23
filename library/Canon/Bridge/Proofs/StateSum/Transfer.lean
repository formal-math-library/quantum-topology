/-
The Barrett–Westbury state sum along a monoidal equivalence that keeps the traces.
-/
import Canon.Other.Proofs.Lemmas.StateSum.LabelInvariance

/-!
# Transfer of the state sum along a monoidal functor

A fully faithful linear monoidal functor between finite semisimple spherical categories that keeps
the scalars of all traces keeps the functionals of the labelled tetrahedra, the simplicial
invariants and, for a complete family carried to a complete family, the state sum.

## Main results

* `Canon.StateSum.simplicialInvariant_map`: the simplicial invariant of a labelling.
* `Canon.StateSum.stateSum_map`: the state sum.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Canon.StateSum

universe w v v' u u' t i

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategory C] [IsFiniteSemisimpleSpherical k C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D] [RightRigidCategory D]
  [PivotalCategory D] [IsFiniteSemisimpleSpherical k D]
  (F : C ⥤ D) [F.Monoidal]
  (htr : ∀ (X : C) (f : X ⟶ X), endScalar k (catTrace (F.map f)) = endScalar k (catTrace f))

omit [F.Monoidal] in
include htr in
/-- A functor that keeps the traces keeps the dimensions. -/
theorem qdim_map (X : C) : qdim k (F.obj X) = qdim k X := by
  rw [qdim, qdim, ← catTrace_id, ← catTrace_id, ← F.map_id, htr]

include htr in
/-- The functional of a positive tetrahedron is kept. -/
theorem tetrahedronPos_map {a b c d e f : C} (β : triangleSpace d f b) (γ : triangleSpace c b a)
    (α : dualTriangleSpace d e c) (η : dualTriangleSpace e f a) :
    tetrahedronPos k (F.map β ≫ δ F d b) (F.map γ ≫ δ F c a) (μ F d c ≫ F.map α)
      (μ F e a ≫ F.map η) = tetrahedronPos k β γ α η := by
  unfold tetrahedronPos
  rw [← htr]
  congr 2
  simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft,
    Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_associator_inv,
    MonoidalCategory.whiskerLeft_comp, comp_whiskerRight,
    Category.assoc, Functor.Monoidal.μ_δ_assoc]

include htr in
/-- The functional of a negative tetrahedron is kept. -/
theorem tetrahedronNeg_map {a b c d e f : C} (α : triangleSpace d e c) (η : triangleSpace e f a)
    (β : dualTriangleSpace d f b) (γ : dualTriangleSpace c b a) :
    tetrahedronNeg k (F.map α ≫ δ F d c) (F.map η ≫ δ F e a) (μ F d b ≫ F.map β)
      (μ F c a ≫ F.map γ) = tetrahedronNeg k α η β γ := by
  unfold tetrahedronNeg
  rw [← htr]
  congr 2
  simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft,
    Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_associator,
    MonoidalCategory.whiskerLeft_comp, comp_whiskerRight,
    Category.assoc, Functor.Monoidal.μ_δ_assoc]

variable {V : Type t} [DecidableEq V] [Fintype V] (M : OrientedSingularManifold V)
  [F.Additive] [F.Linear k] [F.Full] [F.Faithful]

include htr in
/-- The simplicial invariant of the image of a labelling is that of the labelling. -/
theorem simplicialInvariant_map (l : M.Simplex 1 → C) :
    simplicialInvariant k M (fun e => F.obj (l e)) = simplicialInvariant k M l := by
  classical
  let E : ∀ s, faceSpace M l s ≃ₗ[k] faceSpace M (fun e => F.obj (l e)) s := fun s =>
    (LinearEquiv.ofBijective (F.mapLinearMap k) ⟨F.map_injective, F.map_surjective⟩).trans
      (Linear.homCongr k (Iso.refl _)
        (Functor.Monoidal.μIso F (l (s.edge 1 2 (by decide))) (l (s.edge 0 1 (by decide)))).symm)
  have hE : ∀ s (x : faceSpace M l s), E s x = F.map x ≫
      δ F (l (s.edge 1 2 (by decide))) (l (s.edge 0 1 (by decide))) := fun s x => by
    simp [E, Linear.homCongr_apply]
    rfl
  rw [simplicialInvariant_eq_sum k M l fun s => Module.finBasis k (faceSpace M l s),
    simplicialInvariant_eq_sum k M (fun e => F.obj (l e))
      fun s => (Module.finBasis k (faceSpace M l s)).map (E s)]
  refine Finset.sum_congr rfl fun j _ => Finset.prod_congr rfl fun τ _ => ?_
  set x := fun s => Module.finBasis k (faceSpace M l s) (j s) with hxdef
  set y := fun s => pairingDualBasis
    (homTracePairing k (l (s.edge 0 2 (by decide)))
      (l (s.edge 1 2 (by decide)) ⊗ l (s.edge 0 1 (by decide))))
    (homTracePairing_flip_bijective k _ _) (Module.finBasis k (faceSpace M l s)) (j s) with hydef
  have hy : (fun s => pairingDualBasis
      (homTracePairing k (F.obj (l (s.edge 0 2 (by decide))))
        (F.obj (l (s.edge 1 2 (by decide))) ⊗ F.obj (l (s.edge 0 1 (by decide)))))
      (homTracePairing_flip_bijective k _ _) ((Module.finBasis k (faceSpace M l s)).map (E s))
      (j s)) = fun s =>
        μ F (l (s.edge 1 2 (by decide))) (l (s.edge 0 1 (by decide))) ≫ F.map (y s) := by
    funext s
    refine (eq_pairingDualBasis _ _ _ _ _ fun i => ?_).symm
    rw [← pairing_pairingDualBasis _ (homTracePairing_flip_bijective k _ _)
      (Module.finBasis k (faceSpace M l s)) i (j s)]
    refine Eq.trans (congrArg (fun g => endScalar k (catTrace g)) ?_) (htr _ _)
    rw [Module.Basis.map_apply, hE, Category.assoc, Functor.Monoidal.δ_μ_assoc, ← F.map_comp]
  have hx : (fun s => (Module.finBasis k (faceSpace M l s)).map (E s) (j s)) = fun s =>
      F.map (x s) ≫ δ F (l (s.edge 1 2 (by decide))) (l (s.edge 0 1 (by decide))) :=
    funext fun s => by rw [Module.Basis.map_apply, hE]
  rw [hx, hy]
  unfold tetrahedronValue
  rcases Int.units_eq_one_or (M.sign τ) with h | h <;> rw [h]
  · rw [if_pos rfl, if_pos rfl]
    exact tetrahedronPos_map F htr _ _ _ _
  · rw [if_neg (by decide), if_neg (by decide)]
    exact tetrahedronNeg_map F htr _ _ _ _

include htr in
/-- The state sum of the image of a complete family is the state sum of the family. -/
theorem stateSum_map {ι : Type i} [Fintype ι] [DecidableEq ι] {J : ι → C}
    (hJ : IsCompleteSimpleFamily k J) (hJ' : IsCompleteSimpleFamily k fun a => F.obj (J a)) :
    stateSum k M (fun a => F.obj (J a)) hJ' = stateSum k M J hJ := by
  unfold stateSum categoryDimension familyDimension
  simp only [qdim_map F htr, simplicialInvariant_map F htr M]

end Canon.StateSum
