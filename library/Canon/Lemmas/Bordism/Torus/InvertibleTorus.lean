import Canon.Lemmas.Bordism.Torus.BaseSphereSaddle
import Canon.Lemmas.Bordism.Torus.HandleSigns
import Canon.Lemmas.Bordism.Torus.InvertibleAll
import Canon.Lemmas.Bordism.Torus.ProductBase
import Canon.Lemmas.Bordism.Torus.ProductMiddle
import Canon.Lemmas.Bordism.Torus.SlabAll

/-!
# From tori to invertible theories

A theory with invertible values at the tori has invertible values at the closed products of
spheres, as soon as its values at the objects with a circle factor are invertible, and a theory
with invertible values at the handles is invertible.

## Main results

* `HigherBord.Torus.closedInvertible_of_hasInvertibleTorusValues`: the products of spheres.
* `HigherBord.hasInvertibleHandles_of_tori`,
  `HigherBord.hasInvertibleHandles_of_hasInvertibleTorusValues`: the handles.
* `HigherBord.hasInvertibleHandles_of_isSpherophilic`: the handles of surfaces, for a spherophilic
  structure.
* `HigherBord.isInvertibleTheory_of_hasInvertibleHandles`: the theory.
-/

open Bundle CategoryTheory Simplicial Opposite HigherCat HigherCat.TwoFold

namespace HigherBord

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)}

/-- **Closed products of spheres from tori**: with invertible values at the tori and at the
objects with a circle factor, all closed products of spheres have invertible values. -/
theorem Torus.closedInvertible_of_hasInvertibleTorusValues {k : ℕ}
    {Z : (symmMonoidalFun (PBordStrGamma F E (1 + k) (1 + 1)) C).Obj}
    (hC : IsSymmetricMonoidalComplete C) (hZ : PBordStrGamma.HasInvertibleTorusValues Z)
    (hO : ∀ {ι : Type} [Fintype ι] (a : ι → ℕ), 1 + k = ∑ i, a i + 2 → (∃ i, a i = 1) →
      Torus.ClosedInvertible Z (fun o : Option ι => o.elim 1 a) → Torus.ObjectInvertible Z a)
    {κ : Type} [Fintype κ] (a : κ → ℕ) (hn : 1 + k = ∑ i, a i + 1) :
    Torus.ClosedInvertible Z a :=
  Torus.closedInvertible_of_tori_of_objects hC
    (fun b hb hb' => Torus.closedInvertible_of_forall_eq_one hZ b hb hb') hO a hn

/-- **Handles from tori**: from dimension three on, invertible values at the closed products of
circles and at the objects with a circle factor give invertible values at the handles. -/
theorem hasInvertibleHandles_of_tori {n : ℕ} (hn : 3 ≤ n)
    {Z : (symmMonoidalFun (PBordStrGamma F E n (1 + 1)) C).Obj} (hC : IsSymmetricMonoidalComplete C)
    (hT : ∀ {ι : Type} [Fintype ι] (a : ι → ℕ), (∀ i, a i = 1) → n = ∑ i, a i + 1 →
      Torus.ClosedInvertible Z a)
    (hO : ∀ {ι : Type} [Fintype ι] (a : ι → ℕ), n = ∑ i, a i + 2 → (∃ i, a i = 1) →
      Torus.ClosedInvertible Z (fun o : Option ι => o.elim 1 a) → Torus.ObjectInvertible Z a) :
    HasInvertibleHandles C Z :=
  hasInvertibleHandles_of_closedInvertible hC (by omega)
    (fun _ _ a ha => Torus.closedInvertible_of_tori_of_objects hC hT hO a ha)
    fun i m h => Torus.middleInvertible_of_objectInvertible hC
      (by simp [TorusHandle.sideDims]; omega)
      (hO _ (by simp [TorusHandle.sideDims, Fintype.sum_option]; omega) ⟨some true, rfl⟩
        (Torus.closedInvertible_of_tori_of_objects hC hT hO _
          (by simp [TorusHandle.sideDims, Fintype.sum_option]; omega)))

/-- **Handles from torus values**: from dimension three on, invertible values at the tori and at the
objects with a circle factor give invertible values at the handles. -/
theorem hasInvertibleHandles_of_hasInvertibleTorusValues {k : ℕ} (hk : 2 ≤ k)
    {Z : (symmMonoidalFun (PBordStrGamma F E (1 + k) (1 + 1)) C).Obj}
    (hC : IsSymmetricMonoidalComplete C) (hZ : PBordStrGamma.HasInvertibleTorusValues Z)
    (hO : ∀ {ι : Type} [Fintype ι] (a : ι → ℕ), 1 + k = ∑ i, a i + 2 → (∃ i, a i = 1) →
      Torus.ClosedInvertible Z (fun o : Option ι => o.elim 1 a) → Torus.ObjectInvertible Z a) :
    HasInvertibleHandles C Z :=
  hasInvertibleHandles_of_tori (by omega) hC
    (fun b hb hb' => Torus.closedInvertible_of_forall_eq_one hZ b hb hb') hO

/-- **Handles of surfaces from circles**: for a spherophilic structure, invertible values at the
circles give invertible values at the handles. -/
theorem hasInvertibleHandles_of_isSpherophilic {k : ℕ} (hk : k = 1) (hX : IsSpherophilic F E)
    {Z : (symmMonoidalFun (PBordStrGamma F E (1 + k) (1 + 1)) C).Obj}
    (hC : IsSymmetricMonoidalComplete C) (hZ : PBordStrGamma.HasInvertibleTorusValues Z) :
    HasInvertibleHandles C Z := by
  -- no product of spheres of dimension `0` has a circle factor
  have hO : ∀ {ι : Type} [Fintype ι] (a : ι → ℕ), 1 + k = ∑ i, a i + 2 → (∃ i, a i = 1) →
      Torus.ClosedInvertible Z (fun o : Option ι => o.elim 1 a) → Torus.ObjectInvertible Z a :=
    fun a hn ⟨i, hi⟩ _ => by
      have := Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
  have hP := fun {κ : Type} [Fintype κ] (a : κ → ℕ) (hn : 1 + k = ∑ i, a i + 1) =>
    Torus.closedInvertible_of_hasInvertibleTorusValues hC hZ hO a hn
  exact hasInvertibleHandles_of_saddleInvertible (a := fun e : Empty => e.elim) hC
    (by simp; omega) (fun _ _ b hb => hP b hb)
    (Torus.saddleInvertible_of_isSpherophilic hC hX (by simp; omega)
      (hP _ (by
        rw [Fintype.sum_option]
        show 1 + k = 1 + ∑ e : Empty, e.elim + 1
        simp
        omega)))

/-- **A theory with invertible values at the handles is invertible.** -/
theorem isInvertibleTheory_of_hasInvertibleHandles {n : ℕ}
    {Z : (symmMonoidalFun (PBordStrGamma F E n (1 + 1)) C).Obj}
    (hC : IsSymmetricMonoidalComplete C) (hH : HasInvertibleHandles C Z) :
    symmMonoidalFun.IsInvertibleTheory Z :=
  isInvertibleTheory_of_invVert hC fun q => by
    obtain ⟨r, N, I, h, e⟩ := exists_cls_eq_cell q
    exact (invVert_congr hC e).2 (N.invVert_cell_of_handles hC hH (boxCoord r).contDiff h)

end HigherBord
