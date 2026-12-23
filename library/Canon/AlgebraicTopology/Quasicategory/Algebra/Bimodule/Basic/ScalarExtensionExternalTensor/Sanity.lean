import Canon.AlgebraicTopology.Quasicategory.Algebra.Bimodule.Basic.ScalarExtensionExternalTensor
import Canon.AlgebraicTopology.Quasicategory.Algebra.Bimodule.Basic.Sanity
import Canon.AlgebraicTopology.Quasicategory.Algebra.Associative.Sanity
import Canon.AlgebraicTopology.Quasicategory.Operad.Algebra.Sanity
import Canon.AlgebraicTopology.Quasicategory.Operad.BarConstruction.Sanity
import Canon.AlgebraicTopology.Spectrum.RingSpectrum.Ek.Sanity

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace SSet.BimoduleSanity

variable {C O O' M P O'' : SSet.{u}}

/-- Restriction of scalars keeps underlying objects on simplices of every dimension: `ρ` followed
by evaluation at the module colour is evaluation at the module colour (so `ρ(N)` has the
underlying object of `N`); fails if `ρ(N) → N` were pinned at the module colour only at its ends
(any arrow `ρ(N)(c) → N(c)` allowed).
Catalogue: ht-con-extension-of-scalars-left-adjoint-for-bimodules-along-f-a-b. -/
theorem scalarExtension_ρ_comp_moduleEval {q : C ⟶ assNerve.{u}} {m : M ⟶ assNerve.{u}}
    {ι : P ⟶ M} {c : M _⦋0⦌} {f : ((ihom Δ[1]).obj (assocAlgebras q : SSet.{u})) _⦋0⦌}
    (R : BimoduleScalarExtension q m ι c f) :
    R.ρ ≫ (pullback.fst _ _ : modulesOver q m ι ((evalArrow _ 0).app _ f) ⟶
        (moduleObjects q m : SSet.{u})) ≫ moduleEval q m c =
      (pullback.fst _ _ : modulesOver q m ι ((evalArrow _ 1).app _ f) ⟶
        (moduleObjects q m : SSet.{u})) ≫ moduleEval q m c := by
  rw [← Category.assoc, ← R.restrictArrow_src, Category.assoc, ← evalArrow_naturality,
    ← Category.assoc, R.restrictArrow_at, Category.assoc, constArrow_evalArrow',
    Category.comp_id]

/-- The left-adjoint clause: the universal arrow `N → ρ(B ⊗_A N ⊗_A B)` maps to every arrow
`N → ρ(N')` (every vertex of the comma `N ↓ ρ` receives an edge from `extend N`); fails if
`isInitial` were dropped or asked only at `extend N` itself.
Catalogue: ht-con-extension-of-scalars-left-adjoint-for-bimodules-along-f-a-b. -/
theorem scalarExtension_extend_hom {q : C ⟶ assNerve.{u}} {m : M ⟶ assNerve.{u}}
    {ι : P ⟶ M} {c : M _⦋0⦌} {f : ((ihom Δ[1]).obj (assocAlgebras q : SSet.{u})) _⦋0⦌}
    (R : BimoduleScalarExtension q m ι c f)
    (N : (modulesOver q m ι ((evalArrow _ 0).app _ f)) _⦋0⦌)
    (w : (comma (const (X := Δ[0]) N) R.ρ) _⦋0⦌) :
    Nonempty ((homSpace (comma (const (X := Δ[0]) N) R.ρ) (R.extend N) w) _⦋0⦌) :=
  let ⟨x, _⟩ := exists_app_eq_of_trivialFibrations' (R.isInitial N w) (yonedaEquiv (toUnit Δ[0]))
  ⟨x⟩

/-- The module colour `m` is none of the algebra colours: neither `a₋` nor `a₊` carries a vertex
of `Assoc^⊗` to it; fails if the module colour were an algebra colour.
Catalogue: ht-con-extension-of-scalars-left-adjoint-for-bimodules-along-f-a-b. -/
theorem bmModuleColourVertex_ne_algColour :
    ∀ (i : Fin 2) (x : assNerve.{u} _⦋0⦌), (bmAlgColour i).app _ x ≠ bmModuleColourVertex := by
  intro i x h
  have h1 : ∃ j, (bmModuleColourVertex.{u}.down.obj 0).lo j ≠
      (bmModuleColourVertex.{u}.down.obj 0).hi j :=
    ⟨⟨0, Nat.one_pos⟩, show (0 : Fin 2) ≠ 1 by decide⟩
  rw [← h] at h1
  obtain ⟨j, hj⟩ := h1
  exact hj rfl

/-- The two algebra colours differ: `a₋ ⊔ a₊` carries the vertex `⟨1⟩` of the first summand and of
the second to different vertices of `BM^⊗`; fails if one colour stood for both sides.
Catalogue: ht-con-extension-of-scalars-left-adjoint-for-bimodules-along-f-a-b. -/
theorem bmAlgebraColours_inl_ne_inr :
    (coprod.inl ≫ bmAlgebraColours.{u}).app _ (assVertex 1) ≠
      (coprod.inr ≫ bmAlgebraColours.{u}).app _ (assVertex 1) := by
  rw [bmAlgebraColours, coprod.inl_desc, coprod.inr_desc]
  intro h
  have h0 : ∀ j, (((bmAlgColour.{u} 0).app _ (assVertex 1)).down.obj 0).lo j = 0 := fun _ => rfl
  rw [h] at h0
  exact absurd (h0 ⟨0, Nat.one_pos⟩) (show (1 : Fin 2) ≠ 0 by decide)

/-- Restriction of scalars keeps underlying objects at the module colour `m` of `BM^⊗`: `ρ` followed
by evaluation at `m` is evaluation at `m`.
Catalogue: ht-con-extension-of-scalars-left-adjoint-for-bimodules-along-f-a-b. -/
theorem bmScalarExtension_ρ_comp_moduleEval {q : C ⟶ assNerve.{u}}
    {f : ((ihom Δ[1]).obj (assocAlgebras q : SSet.{u})) _⦋0⦌} (R : BMScalarExtension q f) :
    R.ρ ≫ (pullback.fst _ _ : modulesOver q bmToAss bmAlgebraColours ((evalArrow _ 0).app _ f) ⟶
        (moduleObjects q bmToAss : SSet.{u})) ≫ moduleEval q bmToAss bmModuleColourVertex =
      (pullback.fst _ _ : modulesOver q bmToAss bmAlgebraColours ((evalArrow _ 1).app _ f) ⟶
        (moduleObjects q bmToAss : SSet.{u})) ≫ moduleEval q bmToAss bmModuleColourVertex :=
  SSet.BimoduleSanity.scalarExtension_ρ_comp_moduleEval R

/-- `N ⊠ N'` lies over `⟨1⟩`; fails if `N ⊠ N'` were read off the SOURCE of the coCartesian edge.
Catalogue: ht-not-external-tensor-product-of-bimodule-objects. -/
theorem externalTensor_obj_over {pO' : O' ⟶ finPointedNerve.{u}}
    {f : finPointedNerve.{u} ⊗ O' ⟶ O''} {pO'' : O'' ⟶ finPointedNerve.{u}} {q : C ⟶ O''}
    {N N' : (algebraTensorOperad pO' f pO'' q : SSet.{u}) _⦋0⦌}
    (T : ExternalTensorProduct pO' f pO'' q N N') :
    (algebraTensorProj pO' f pO'' q).app _ T.obj = finStarVertex 1 :=
  T.tensor_active.2

/-- The pair `(N, N')` lies over `⟨2⟩` (the source of its inert edges `ρ¹`, `ρ²`).
Catalogue: ht-not-external-tensor-product-of-bimodule-objects. -/
theorem externalTensor_pair_over {pO' : O' ⟶ finPointedNerve.{u}}
    {f : finPointedNerve.{u} ⊗ O' ⟶ O''} {pO'' : O'' ⟶ finPointedNerve.{u}} {q : C ⟶ O''}
    {N N' : (algebraTensorOperad pO' f pO'' q : SSet.{u}) _⦋0⦌}
    (T : ExternalTensorProduct pO' f pO'' q N N') :
    (algebraTensorProj pO' f pO'' q).app _ T.pair = finStarVertex 2 := by
  have h : (algebraTensorProj pO' f pO'' q).app _
      ((algebraTensorOperad pO' f pO'' q : SSet.{u}).δ 1 (T.proj 0)) =
      finPointedNerve.{u}.δ 1 ((algebraTensorProj pO' f pO'' q).app _ (T.proj 0)) :=
    ConcreteCategory.congr_hom ((algebraTensorProj pO' f pO'' q).naturality
      (SimplexCategory.δ 1).op) (T.proj 0)
  rw [← T.proj_src 0, h, (T.proj_inert 0).1]
  exact ULift.ext _ _ (ComposableArrows.ext₀ rfl)

/-- `N ⊠ N'` is not the pair `(N, N')` (over `⟨1⟩`, not `⟨2⟩`); fails if `⊠` were the source of
the coCartesian edge.
Catalogue: ht-not-external-tensor-product-of-bimodule-objects. -/
theorem externalTensor_obj_ne_pair {pO' : O' ⟶ finPointedNerve.{u}}
    {f : finPointedNerve.{u} ⊗ O' ⟶ O''} {pO'' : O'' ⟶ finPointedNerve.{u}} {q : C ⟶ O''}
    {N N' : (algebraTensorOperad pO' f pO'' q : SSet.{u}) _⦋0⦌}
    (T : ExternalTensorProduct pO' f pO'' q N N') : T.obj ≠ T.pair := by
  intro h
  have h1 := externalTensor_obj_over T
  rw [h, externalTensor_pair_over T] at h1
  have h2 : (2 : ℕ) = 1 := congrArg (fun v => v.down.obj 0) h1
  omega

/-- Degenerate witness: extension of scalars along the identity of the unique algebra of the
trivial monoidal ∞-category `𝟙 : Assoc^⊗ → Assoc^⊗` (module operad `Assoc^⊗` itself, no algebra
colours); `ρ`, the comma and its initial vertex are all points.
Catalogue: ht-con-extension-of-scalars-left-adjoint-for-bimodules-along-f-a-b. -/
def degenerateScalarExtension :
    BimoduleScalarExtension (𝟙 assNerve.{u}) (𝟙 assNerve.{u}) emptyColours (assVertex 1)
      trivialAlgebraArrow where
  ρ := (trivialModulesOver_isTerminal _).from _
  restrictArrow := pullback.fst _ _ ≫ constArrow _
  restrictArrow_src := trivialModuleObjects_hom_ext _ _
  restrictArrow_tgt := trivialModuleObjects_hom_ext _ _
  restrictArrow_alg := uncurry_injective (ihom_empty_hom_ext _ _)
  restrictArrow_at := by rw [Category.assoc, constArrow_comp_map, Category.assoc]
  extend _ := yonedaEquiv ((isTerminalPullbackOf _ _
    (isTerminalSHomOf _ (trivialModulesOver_isTerminal _))
    (isTerminalTensorOf stdSimplex.isTerminalObj₀ (trivialModulesOver_isTerminal _))
    (isTerminalTensorOf (isTerminalSHomOf _ (trivialModulesOver_isTerminal _))
      (isTerminalSHomOf _ (trivialModulesOver_isTerminal _)))).from Δ[0])
  isInitial _ := isHomInitial_of_isTerminal' (isTerminalPullbackOf _ _
    (isTerminalSHomOf _ (trivialModulesOver_isTerminal _))
    (isTerminalTensorOf stdSimplex.isTerminalObj₀ (trivialModulesOver_isTerminal _))
    (isTerminalTensorOf (isTerminalSHomOf _ (trivialModulesOver_isTerminal _))
      (isTerminalSHomOf _ (trivialModulesOver_isTerminal _)))) _

/-- Degenerate witness: `N ⊠ N'` in `Alg_∅(N(Fin∗))^⊗ ≅ N(Fin∗)` for the EMPTY ∞-operad `O' = ∅`
(no colours, so the only ⸢algebra⸣ is the empty one and every edge is coCartesian): the pair is
`⟨2⟩`, its legs `ρ¹, ρ²`, the tensor the fold `⟨2⟩ → ⟨1⟩`.
Catalogue: ht-not-external-tensor-product-of-bimodule-objects. -/
def degenerateExternalTensor :
    ExternalTensorProduct emptyOperad (fst finPointedNerve.{u} emptySSet.{u}) (𝟙 _)
      (𝟙 finPointedNerve.{u})
      (emptyAlgSection.app _ (finStarVertex 1)) (emptyAlgSection.app _ (finStarVertex 1)) where
  pair := emptyAlgSection.app _ (finStarVertex 2)
  proj i := emptyAlgSection.app _ (finStarEdge (FinPointed.proj 2 i))
  proj_src i := by rw [emptyAlgSection_δ]; exact congrArg _ (ULift.ext _ _
    (ComposableArrows.ext₀ rfl))
  proj_tgt := by
    rw [emptyAlgSection_δ, emptyAlgSection_δ]
    exact ⟨congrArg _ (ULift.ext _ _ (ComposableArrows.ext₀ rfl)),
      congrArg _ (ULift.ext _ _ (ComposableArrows.ext₀ rfl))⟩
  proj_inert i := ⟨rfl, inert_proj_two i, isCocartesianEdge_of_isIso' _ _⟩
  tensor := emptyAlgSection.app _ (finStarEdge (FinPointed.ofPartial fun _ : Fin 2 =>
    (some 0 : Option (Fin 1))))
  tensor_src := by rw [emptyAlgSection_δ]; exact congrArg _ (ULift.ext _ _
    (ComposableArrows.ext₀ rfl))
  tensor_active := ⟨isActive_fold_two, by
    rw [emptyAlgSection_δ]; exact ULift.ext _ _ (ComposableArrows.ext₀ rfl)⟩
  isCocartesian := isCocartesianEdge_of_isIso' _ _

end SSet.BimoduleSanity
