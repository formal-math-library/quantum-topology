import Canon.Lemmas.ComplementaryLemmas.Quasicategory.DiscreteGroup
import Canon.Lemmas.ComplementaryLemmas.Quasicategory.HomotopyType
import Canon.Lemmas.ComplementaryLemmas.Spectral.UnitsFunctor.SpecialFunctor

/-!
# The invertible points of a discrete commutative monoid

The points of the powers of a commutative monoid, as discrete spaces, are the families of its
elements. So a point is the first component of a pair of points whose sum is zero exactly when the
element is invertible.

## Main results

* `ComplementaryLemmas.SpecialFunctor.exists_equiv_powers`: the points of the powers.
* `ComplementaryLemmas.SpecialFunctor.exists_equiv_points_discreteGroup`: the invertible points.
-/

universe w

open CategoryTheory SSet Simplicial Opposite DerivedGeometry

noncomputable section

namespace ComplementaryLemmas.SpecialFunctor

variable {A : Type w}

/-- In a discrete simplicial set the ends of an edge are equal. -/
theorem eq_of_nonempty_edge_discrete {x y : (discreteKanComplex.obj A).obj _⦋0⦌}
    (h : Nonempty (Edge x y)) : x = y := by
  obtain ⟨e⟩ := h
  exact e.src_eq.symm.trans e.tgt_eq

/-- The class of a point followed by a map of sets. -/
theorem homotopyType_map_pointMap_comp {B : Type w} (f : A ⟶ B) (a : A) :
    homotopyType.map (pointMap (L := discreteKanComplex.obj A) a) ≫
      homotopyType.map (discreteKanComplex.map f) =
        homotopyType.map (pointMap (L := discreteKanComplex.obj B) (f a)) := by
  rw [← homotopyType.map_comp]
  refine congrArg _ (ObjectProperty.hom_ext _ (SSet.yonedaEquiv.injective ?_))
  rfl

variable (A) [AddCommMonoid A]

/-- **The points of the powers of a discrete commutative monoid** are the families of elements. -/
theorem exists_equiv_powers : ∃ c : ∀ n : ℕ, (Fin n → A) ≃
      (homotopyType.obj pointKan ⟶ (segalDiagram (discreteGroup A)).obj (fin n)),
    ∀ {m n : ℕ} (f : fin m ⟶ fin n) (x : Fin m → A),
      c m x ≫ (segalDiagram (discreteGroup A)).map f = c n ((powers A).map f x) := by
  have h : segalDiagram (discreteGroup A) = groupPowers A ⋙ homotopyType :=
    segalDiagram_segalNerve_comp.{w, w + 1} (groupPowers A) (CoherentNerve.ofNerve _)
  rw [h]
  exact ⟨fun n => Equiv.ofBijective
    (fun x => homotopyType.map (pointMap (L := discreteKanComplex.obj (Fin n → A)) x))
    ⟨fun x y h => eq_of_nonempty_edge_discrete ((homotopyType_map_pointMap_eq_iff _ _).1 h),
      exists_homotopyType_map_pointMap_eq⟩, fun f x => homotopyType_map_pointMap_comp _ _⟩

/-- **The points of a discrete commutative monoid** are its elements, and the points with an inverse
are the invertible elements. -/
theorem exists_equiv_points_discreteGroup :
    ∃ e : A ≃ (homotopyType.obj pointKan ⟶ (segalDiagram (discreteGroup A)).obj (fin 1)),
      ∀ a, (∃ (z : homotopyType.obj pointKan ⟶ (segalDiagram (discreteGroup A)).obj (fin 2))
        (o : homotopyType.obj pointKan ⟶ (segalDiagram (discreteGroup A)).obj (fin 0)),
          z ≫ (segalDiagram (discreteGroup A)).map (FinBasedSet.rho 2 0) = e a ∧
            z ≫ (segalDiagram (discreteGroup A)).map (FinBasedSet.fold 2) =
              o ≫ (segalDiagram (discreteGroup A)).map (FinBasedSet.fold 0)) ↔ IsAddUnit a := by
  obtain ⟨c, hc⟩ := exists_equiv_powers A
  refine ⟨(Equiv.funUnique (Fin 1) A).symm.trans (c 1), fun a => ?_⟩
  change (∃ z o, _ = c 1 (fun _ => a) ∧ _) ↔ _
  constructor
  · rintro ⟨z, o, h₁, h₂⟩
    obtain ⟨x, rfl⟩ := (c 2).surjective z
    obtain ⟨y, rfl⟩ := (c 0).surjective o
    rw [hc, powers_map_rho] at h₁
    rw [hc, hc, powers_map_fold, powers_map_fold] at h₂
    have h₁ : x 0 = a := congrFun ((c 1).injective h₁) 0
    have h₂ : ∑ i, x i = ∑ i, y i := congrFun ((c 1).injective h₂) 0
    rw [Fin.sum_univ_two, Fin.sum_univ_zero, h₁] at h₂
    exact IsAddUnit.of_add_eq_zero _ h₂
  · intro ha
    obtain ⟨b, hb⟩ := ha.exists_neg
    refine ⟨c 2 ![a, b], c 0 Fin.elim0, ?_, ?_⟩
    · rw [hc, powers_map_rho]
      rfl
    · rw [hc, hc, powers_map_fold, powers_map_fold]
      exact congrArg (c 1) (funext fun _ => by simpa using hb)

end ComplementaryLemmas.SpecialFunctor
