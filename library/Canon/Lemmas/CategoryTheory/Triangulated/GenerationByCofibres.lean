import Canon.Lemmas.CategoryTheory.Triangulated.Colocalization

/-!
# Generation by coproducts and cofibres

In a triangulated category with coproducts let `G` be a small family of compact objects which is
closed under desuspension and such that only zero objects receive no nonzero map from it.  Then
every property of objects that holds on `G` and passes to isomorphic objects, to coproducts and to
third vertices of distinguished triangles holds everywhere.

The property itself is not asked to be stable under desuspension, as is the case for the closure
of `G` under colimits in a stable infinity-category: the objects all of whose shifts have it form
a triangulated subcategory.

## Main results

* `CategoryTheory.Triangulated.prop_of_cofibres`: the induction principle.
-/

universe w v u

namespace CategoryTheory.Triangulated

open Category Limits Pretriangulated CompactThick
open scoped ZeroObject

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ] [HasZeroObject C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

section Cofibres

variable (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms]
  (hcof : ∀ T ∈ distTriang C, P T.obj₁ → P T.obj₂ → P T.obj₃)
  (h0 : ∀ Z, IsZero Z → P Z)

include hcof h0

omit [P.IsClosedUnderIsomorphisms] in
/-- A property closed under cofibres that holds for zero objects passes to suspensions. -/
lemma prop_shift_one {X : C} (hX : P X) : P (X⟦(1 : ℤ)⟧) :=
  hcof (contractibleTriangle X).rotate (rot_of_distTriang _ (contractible_distinguished X)) hX
    (h0 _ (isZero_zero C))

/-- Such a property passes to all positive shifts. -/
lemma prop_shift_nat {X : C} (hX : P X) (k : ℕ) : P (X⟦(k : ℤ)⟧) := by
  induction k with
  | zero => exact P.prop_of_iso ((shiftFunctorZero C ℤ).app X).symm hX
  | succ k ih =>
    exact P.prop_of_iso ((shiftFunctorAdd' C (k : ℤ) 1 _ (by push_cast; ring)).app X).symm
      (prop_shift_one P hcof h0 ih)

/-- The objects all of whose shifts have such a property form a triangulated subcategory. -/
lemma isTriangulated_shiftCore :
    ObjectProperty.IsTriangulated (fun X : C => ∀ n : ℤ, P (X⟦n⟧)) := by
  let R : ObjectProperty C := fun X => ∀ n : ℤ, P (X⟦n⟧)
  have hR : R.IsClosedUnderIsomorphisms :=
    ⟨fun e hX n => P.prop_of_iso ((shiftFunctor C n).mapIso e) (hX n)⟩
  have : R.IsStableUnderShift ℤ :=
    { isStableUnderShiftBy := fun a => ⟨fun X hX n =>
        P.prop_of_iso ((shiftFunctorAdd C a n).app X) (hX (a + n))⟩ }
  have : R.IsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ n => by
    refine hcof _ (Triangle.shift_distinguished _ (inv_rot_of_distTriang _ hT) n) ?_ (h₁ n)
    exact P.prop_of_iso ((shiftFunctorAdd C (-1) n).app T.obj₃) (h₃ (-1 + n))
  exact { exists_zero := ⟨0, isZero_zero C, fun n =>
    h0 _ ((shiftFunctor C n).map_isZero (isZero_zero C))⟩ }

end Cofibres

variable [IsTriangulated C] [HasCoproducts.{w} C] [LocallySmall.{w} C]

/-- **Generation by coproducts and cofibres.**  If a small family of compact objects is closed
under desuspension and detects zero objects, a property that holds on it and is closed under
isomorphisms, coproducts and cofibres holds for every object. -/
theorem prop_of_cofibres (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms]
    (hsum : ∀ (J : Type w) (X : J → C), (∀ j, P (X j)) → P (∐ X))
    (hcof : ∀ T ∈ distTriang C, P T.obj₁ → P T.obj₂ → P T.obj₃)
    {ι : Type w} (G : ι → C) (hG : ∀ i, factorsFiniteSums.{w} C (G i)) (hGP : ∀ i, P (G i))
    (hshift : ∀ i, ∃ j, Nonempty ((G j)⟦(1 : ℤ)⟧ ≅ G i))
    (horth : ∀ Z, (∀ i (f : G i ⟶ Z), f = 0) → IsZero Z) (X : C) : P X := by
  have h0 : ∀ Z, IsZero Z → P Z := fun Z hZ => by
    have hI : IsInitial (∐ fun j : PEmpty.{w + 1} => (j.elim : C)) :=
      IsInitial.ofUniqueHom (fun _ => Sigma.desc fun j => j.elim)
        fun _ _ => Sigma.hom_ext _ _ fun j => j.elim
    exact P.prop_of_iso (hI.uniqueUpToIso hZ.isInitial) (hsum _ _ fun j => j.elim)
  let R : ObjectProperty C := fun X => ∀ n : ℤ, P (X⟦n⟧)
  have hR : R.IsTriangulated := isTriangulated_shiftCore P hcof h0
  have hiso : R.IsClosedUnderIsomorphisms :=
    ⟨fun e hX n => P.prop_of_iso ((shiftFunctor C n).mapIso e) (hX n)⟩
  have hsumR : ∀ J : Type w, R.IsClosedUnderColimitsOfShape (Discrete J) := fun J =>
    ⟨fun Y ⟨p⟩ n => by
      have hc := isColimitOfPreserves (shiftFunctor C n) p.isColimit
      have e : ∐ (fun j => (p.diag.obj ⟨j⟩)⟦n⟧) ≅ Y⟦n⟧ :=
        (colimit.isColimit _).coconePointUniqueUpToIso
          ((IsColimit.precomposeInvEquiv Discrete.natIsoFunctor _).symm hc)
      exact P.prop_of_iso e (hsum _ _ fun j => p.prop_diag_obj ⟨j⟩ n)⟩
  have hneg : ∀ (k : ℕ) (i : ι), P ((G i)⟦-(k : ℤ)⟧) := by
    intro k
    induction k with
    | zero =>
      intro i
      exact P.prop_of_iso ((shiftFunctorZero' C _ (by simp)).app (G i)).symm (hGP i)
    | succ k ih =>
      intro i
      obtain ⟨j, ⟨e⟩⟩ := hshift i
      exact P.prop_of_iso (((shiftFunctorAdd' C (1 : ℤ) (-((k + 1 : ℕ) : ℤ)) (-(k : ℤ))
        (by push_cast; ring)).app (G j)) ≪≫ (shiftFunctor C _).mapIso e) (ih j)
  have hGR : ∀ i, R (G i) := fun i n => by
    obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
    exacts [prop_shift_nat P hcof h0 (hGP i) k, hneg k i]
  obtain ⟨A, Z, f, g, h, hT, hA, hZ⟩ := exists_colocalization G hG X
  have hZ₀ : IsZero Z := horth Z fun i a => hZ a (localizing_mem G i)
  have : IsIso f := (Triangle.isZero₃_iff_isIso₁ _ hT).1 hZ₀
  exact P.prop_of_iso ((shiftFunctorZero C ℤ).app X)
    (hiso.of_iso (asIso f) (hA R hR hiso hsumR hGR) 0)

end CategoryTheory.Triangulated
