import Canon.AlgebraicTopology.SimplicialSpace.Segal.Sanity

universe v₁ u₁
open CategoryTheory Limits Opposite Simplicial SimplexCategory
namespace SegalSanity

/-- The points of a finite product of Delta-generated spaces are the families of points
of the factors.

Catalogue: qt-con-box-product-assembly-functor-for-n-fold-simplicial-spaces. -/
noncomputable def piPointsEquiv {J : Type} [Finite J] (F : J → DeltaGenerated.{0}) :
    ((∏ᶜ F : DeltaGenerated.{0}) : Type) ≃ ∀ j, (F j : Type) where
  toFun x j := (Pi.π F j).hom.hom x
  invFun w := (Pi.lift (fun j => pointHom (w j))).hom.hom PUnit.unit
  left_inv x := by
    have : Pi.lift (fun j => pointHom ((Pi.π F j).hom.hom x)) = pointHom x :=
      Pi.hom_ext _ _ fun j => by
        rw [Pi.lift_π]
        rfl
    exact congrArg (fun f => f.hom.hom PUnit.unit) this
  right_inv w := funext fun j =>
    congrArg (fun f : pointSpace ⟶ F j => f.hom.hom PUnit.unit)
      (Pi.lift_π (fun j => pointHom (w j)) j)

/-- Isomorphic Delta-generated spaces have the same points.

Catalogue: qt-con-box-product-assembly-functor-for-n-fold-simplicial-spaces. -/
def isoPointsEquiv {A B : DeltaGenerated.{0}} (e : A ≅ B) : (A : Type) ≃ (B : Type) where
  toFun x := e.hom.hom.hom x
  invFun y := e.inv.hom.hom y
  left_inv x := congrArg (fun f => f.hom.hom x) e.hom_inv_id
  right_inv y := congrArg (fun f => f.hom.hom y) e.inv_hom_id

/-- The box product sends the discrete standard simplices `(Δ[k_1], …, Δ[k_n])` to an n-fold
space whose points at `[m_1] ⊠ ⋯ ⊠ [m_n]` are the maps `[m_j] → [k_j]`, the points of the
representable `[k_1] ⊠ ⋯ ⊠ [k_n]`, by a bijection (the statement gives its existence only). Shown on
points at each level only: the topology (discrete) and the naturality in `m` are not shown here.
See more: Schommer-Pries, Invertible topological field theories, §5.1.2, unnumbered, p. 33.
Catalogue: qt-con-box-product-assembly-functor-for-n-fold-simplicial-spaces. -/
theorem boxProduct_discrete_stdSimplex_points (n : ℕ) (k : Fin n → ℕ)
    (m : Fin n → SimplexCategoryᵒᵖ) :
    Nonempty ((((NFoldSimplicialObject.boxProduct n).obj
      fun j => discreteSpace Δ[k j]).obj m : DeltaGenerated.{0}) ≃
        ((fun j => op ⦋k j⦌) ⟶ m)) := by
  obtain ⟨e⟩ := nonempty_boxProduct_obj_iso (fun j => discreteSpace Δ[k j]) m
  exact ⟨(isoPointsEquiv e).trans ((piPointsEquiv _).trans (Equiv.piCongrRight fun j =>
      SSet.stdSimplex.objEquiv.trans ⟨Quiver.Hom.op, Quiver.Hom.unop, fun _ => rfl,
        fun _ => rfl⟩))⟩

/-- In the source's spaces the box product commutes with the empty colimit in each variable;
levelwise, as stated here: if one factor `X_j` is empty at `[k_j]`, then `X_1 ⊠ ⋯ ⊠ X_n` is empty
at `[k_1] ⊠ ⋯ ⊠ [k_n]` (empty Delta-generated spaces are initial, and the initial simplicial space
is empty at each level). Only this one colimit shape is treated: the statement for all colimits
is not shown here.
See more: Schommer-Pries, Invertible topological field theories, §5.1.2, unnumbered, p. 33.
Catalogue: qt-con-box-product-assembly-functor-for-n-fold-simplicial-spaces. -/
theorem isEmpty_boxProduct_of_isEmpty (n : ℕ) (X : Fin n → SimplicialObject DeltaGenerated.{0})
    (j : Fin n) (k : Fin n → SimplexCategoryᵒᵖ) (h : IsEmpty ((X j).obj (k j))) :
    IsEmpty (((NFoldSimplicialObject.boxProduct n).obj X).obj k : DeltaGenerated.{0}) := by
  obtain ⟨e⟩ := nonempty_boxProduct_obj_iso X k
  exact ⟨fun x => h.false ((Pi.π (fun j => (X j).obj (k j)) j).hom.hom (e.hom.hom.hom x))⟩

/-- See more: Schommer-Pries, Invertible topological field theories, §5.1.2, unnumbered, p. 33.
Catalogue: qt-con-box-product-assembly-functor-for-n-fold-simplicial-spaces. -/
theorem not_preservesInitial_boxProduct_typeOp :
    ¬ PreservesColimitsOfShape (Discrete PEmpty.{1})
      (Functor.pi' (fun j : Fin 2 => if j = 0 then 𝟭 (SimplicialObject Typeᵒᵖ) else
        (Functor.const _).obj ((Functor.const SimplexCategoryᵒᵖ).obj (op (ULift Bool)))) ⋙
        NFoldSimplicialObject.boxProduct (C := Typeᵒᵖ) 2) := by
  intro hP
  let G := Functor.pi' (fun j : Fin 2 => if j = 0 then 𝟭 (SimplicialObject Typeᵒᵖ) else
        (Functor.const _).obj ((Functor.const SimplexCategoryᵒᵖ).obj (op (ULift Bool))))
  let k : Fin 2 → SimplexCategoryᵒᵖ := fun _ => op ⦋0⦌
  have h1 : IsInitial ((G ⋙ NFoldSimplicialObject.boxProduct (C := Typeᵒᵖ) 2).obj (⊥_ _)) :=
    IsInitial.isInitialObj _ _ initialIsInitial
  have h2 : IsInitial
      (((G ⋙ NFoldSimplicialObject.boxProduct (C := Typeᵒᵖ) 2).obj (⊥_ _)).obj k) :=
    IsInitial.isInitialObj ((evaluation _ _).obj k) _ h1
  obtain ⟨e⟩ := nonempty_boxProduct_obj_iso (G.obj (⊥_ _)) k
  have h3 := h2.ofIso e
  let f := fun j : Fin 2 => (G.obj (⊥_ _) j).obj (k j)
  let g : ∀ j, op (ULift Bool) ⟶ f j := fun j => match j with
    | 0 => (TypeCat.ofHom (fun _ => ULift.up true : (f 0).unop → ULift Bool)).op
    | 1 => 𝟙 _
  have hl : ∀ a, (Pi.lift g).unop ((Pi.π f 1).unop a) = a := fun a =>
    types_congr_hom (congrArg Quiver.Hom.unop (Pi.lift_π g 1)) a
  have hinj : Function.Injective (Pi.π f 1).unop := fun a b hab =>
    (hl a).symm.trans ((congrArg (Pi.lift g).unop hab).trans (hl b))
  have := h3.hom_ext
    (TypeCat.ofHom (fun _ => (Pi.π f 1).unop (ULift.up true)) : PUnit.{1} ⟶ (∏ᶜ f).unop).op
    (TypeCat.ofHom (fun _ => (Pi.π f 1).unop (ULift.up false)) : PUnit.{1} ⟶ (∏ᶜ f).unop).op
  have := types_congr_hom (congrArg Quiver.Hom.unop this) PUnit.unit
  exact Bool.noConfusion (congrArg ULift.down (hinj this))

/-- The 2-fold space `X_{a,b} = N(Fin 2)_b` (discrete nerve in the second coordinate, constant in
the first) satisfies the strict Segal condition in each direction, and yet its Segal space `X_0`
is not essentially constant: the predicate renders the Segal Condition (with `Local`'s recursion)
and not Globularity, which Definition 5.5 lists as a separate condition: the degeneracy map from
level `0` to level `1` of `X_0` is not a weak homotopy
equivalence.
See more: Schommer-Pries, Invertible topological field theories, §5.1.2, Definition 5.5 (Local and
Segal Condition) with the remark following it, p. 33.
Catalogue: qt-def-strict-segal-condition-in-each-direction. -/
theorem satisfiesStrictSegalInEachDirection_nerveSecond_not_globular :
    NFoldSimplicialObject.SatisfiesStrictSegalInEachDirection
        (Pi.eval (fun _ : Fin 2 => SimplexCategoryᵒᵖ) 1 ⋙ discreteSpace (nerve (Fin 2))) ∧
      ¬ DeltaGenerated.weakHomotopyEquivalences ((NFoldSimplicialObject.level
        (Pi.eval (fun _ : Fin 2 => SimplexCategoryᵒᵖ) 1 ⋙ discreteSpace (nerve (Fin 2))) 0).map
          (fun _ => (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op :
            (fun _ => op ⦋0⦌) ⟶ fun _ => op ⦋1⦌)) := by
  refine ⟨fun p k => ?_, fun h => ?_⟩
  · match p with
    | 0 => exact fun m => weq_segalMap_constFirst _ k m
    | 1 =>
      have e : Functor.pi' (fun j : Fin 2 => if j = 1 then 𝟭 _ else
            (Functor.const _).obj (k j)) ⋙
          Pi.eval (fun _ : Fin 2 => SimplexCategoryᵒᵖ) 1 ⋙ discreteSpace (nerve (Fin 2)) =
            discreteSpace (nerve (Fin 2)) := by
        rw [← Functor.assoc, Functor.pi'_eval, if_pos rfl, Functor.id_comp]
      rw [e]
      exact satisfiesStrictSegal_discrete_nerve (Fin 2)
  · have hs := surjective_of_weq _
      (fun a b hab => eq_of_joined_discrete (Y := (nerve (Fin 2)) _⦋1⦌) a b hab)
      h
    obtain ⟨x, hx⟩ := hs (ComposableArrows.mk₁ (homOfLE (show (0 : Fin 2) ≤ 1 by decide)))
    have h0 := congrArg (fun F : ComposableArrows (Fin 2) 1 => F.obj 0) hx
    have h1 := congrArg (fun F : ComposableArrows (Fin 2) 1 => F.obj 1) hx
    exact absurd (h0.symm.trans h1) (by decide)

end SegalSanity
