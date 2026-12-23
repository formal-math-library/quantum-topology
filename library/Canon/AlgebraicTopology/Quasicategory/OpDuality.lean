import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.BeckChevalley
import Mathlib.AlgebraicTopology.SimplicialSet.Finite
import Mathlib.AlgebraicTopology.SimplicialSet.Op
import Mathlib.CategoryTheory.Monoidal.Closed.Functor

/-!
# Opposites of ∞-categories

The opposite of simplicial sets is compatible with exponentials. So the mapping spaces of `Qᵒᵖ` are
the opposites of those of `Q` with exchanged ends, and the terminal objects of `Q` are the initial
ones of `Qᵒᵖ`.

## Main results

* `SSet.opFunctor_monoidalClosedFunctor`: the opposite preserves exponentials.
* `SSet.homSpaceOpIso`: the mapping spaces of the opposite.
* `SSet.isHomTerminal_iff_isHomInitial_op`: terminal objects are initial in the opposite.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial

namespace SSet

/-- The opposite functor is a Cartesian closed functor: for every `A`, the exponential comparison
`((ihom A).obj X).op ⟶ (ihom A.op).obj X.op` is an isomorphism, natural in `X`.

Catalogue: qt-def-left-exact-functor. -/
theorem opFunctor_monoidalClosedFunctor : MonoidalClosedFunctor opFunctor.{u} :=
  have : opFunctor.{u}.IsEquivalence := opEquivalence.{u}.isEquivalence_functor
  cartesianClosedFunctorOfLeftAdjointPreservesBinaryProducts opFunctor.{u}
    opEquivalence.{u}.symm.toAdjunction

/-- If the map `H ⟶ Δ⁰` is a trivial fibration, so is `Hᵒᵖ ⟶ Δ⁰`: a lifting problem against a
monomorphism `j` for `Hᵒᵖ` is a lifting problem against the monomorphism `jᵒᵖ` for `H`.

Catalogue: qt-def-left-exact-functor. -/
theorem trivialFibrations_toUnit_op {H : SSet.{u}} (h : trivialFibrations (toUnit H)) :
    trivialFibrations (toUnit H.op) := by
  have hop : trivialFibrations (opFunctor.map (toUnit H)) := by
    intro A B j hj
    have : Mono j := hj
    exact (opEquivalence.{u}.symm.toAdjunction.hasLiftingProperty_iff j (toUnit H)).1
      (h _ (MorphismProperty.monomorphisms.infer_property _))
  have : IsIso (toUnit (opFunctor.obj (𝟙_ SSet.{u}))) :=
    isIso_of_isTerminal (isTerminalTensorUnit.isTerminalObj opEquivalence.{u}.functor _)
      isTerminalTensorUnit _
  rw [show toUnit H.op = opFunctor.map (toUnit H) ≫ toUnit _ from Subsingleton.elim _ _]
  exact (MorphismProperty.monomorphisms _).rlp.comp_mem _ _ hop (MorphismProperty.rlp_of_isIso _ _)

/-- `H ⟶ Δ⁰` is a trivial fibration exactly when `Hᵒᵖ ⟶ Δ⁰` is one.

Catalogue: qt-def-left-exact-functor. -/
theorem trivialFibrations_toUnit_op_iff (H : SSet.{u}) :
    trivialFibrations (toUnit H.op) ↔ trivialFibrations (toUnit H) := by
  refine ⟨fun h => ?_, trivialFibrations_toUnit_op⟩
  have h' := trivialFibrations_toUnit_op h
  let e : H.op.op ≅ H := opFunctorCompOpFunctorIso.app H
  rw [show toUnit H = e.inv ≫ toUnit H.op.op from Subsingleton.elim _ _]
  exact (MorphismProperty.monomorphisms _).rlp.comp_mem _ _ (MorphismProperty.rlp_of_isIso _ _) h'

/-- A degenerate simplex of `X` is a degenerate simplex of `Xᵒᵖ`: reversal carries a degeneracy
`⦋n⦌ ⟶ ⦋m⦌` to a degeneracy.

Catalogue: qt-def-left-exact-functor. -/
theorem opObjEquiv_symm_mem_degenerate {X : SSet.{u}} {n : ℕ} {x : X _⦋n⦌}
    (h : x ∈ X.degenerate n) : opObjEquiv.symm x ∈ X.op.degenerate n := by
  rw [mem_degenerate_iff] at h ⊢
  obtain ⟨m, hm, f, hf, y, rfl⟩ := h
  refine ⟨m, hm, SimplexCategory.rev.map f, inferInstance, opObjEquiv.symm y, ?_⟩
  rw [op_map]
  simp only [Quiver.Hom.unop_op, SimplexCategory.rev_map_rev_map, Equiv.apply_symm_apply]

/-- The opposite of a finite simplicial set is finite.

Catalogue: qt-def-left-exact-functor. -/
theorem finite_op (K : SSet.{u}) [K.Finite] : K.op.Finite := by
  obtain ⟨d, _⟩ := K.hasDimensionLT_of_finite
  have : K.op.HasDimensionLT d := ⟨fun n hn => by
    refine Set.eq_univ_of_forall fun x => ?_
    have hx : opObjEquiv x ∈ K.degenerate n := by
      rw [K.degenerate_eq_univ_of_hasDimensionLT d n hn]
      trivial
    simpa only [Equiv.symm_apply_apply] using opObjEquiv_symm_mem_degenerate hx⟩
  exact finite_of_hasDimensionLT _ d fun i _ =>
    Finite.of_injective (fun x : K.op.nonDegenerate i => (opObjEquiv x.1 : K _⦋i⦌))
      fun a b h => Subtype.ext (opObjEquiv.injective h)

/-- The reversal isomorphism `Δ[n]ᵒᵖ ≅ Δ[n]`: an `m`-simplex `f : ⦋m⦌ ⟶ ⦋n⦌` of `Δ[n]ᵒᵖ` goes to
its reversal `i ↦ (f i.rev).rev`.

Catalogue: qt-def-left-exact-functor. -/
noncomputable def stdSimplexOpIso (n : ℕ) : (Δ[n] : SSet.{u}).op ≅ Δ[n] :=
  NatIso.ofComponents
    (fun m => Equiv.toIso
      { toFun := fun x => stdSimplex.objEquiv.symm
          (SimplexCategory.rev.map (stdSimplex.objEquiv (opObjEquiv x)))
        invFun := fun x => opObjEquiv.symm (stdSimplex.objEquiv.symm
          (SimplexCategory.rev.map (stdSimplex.objEquiv x)))
        left_inv := fun x => by
          simp only [Equiv.apply_symm_apply, SimplexCategory.rev_map_rev_map,
            Equiv.symm_apply_apply]
        right_inv := fun x => by
          simp only [Equiv.apply_symm_apply, SimplexCategory.rev_map_rev_map,
            Equiv.symm_apply_apply] })
    (fun {m m'} f => by
      ext x
      change stdSimplex.objEquiv.symm (SimplexCategory.rev.map
          (SimplexCategory.rev.map f.unop ≫ stdSimplex.objEquiv (opObjEquiv x))) =
        stdSimplex.objEquiv.symm (f.unop ≫ SimplexCategory.rev.map
          (stdSimplex.objEquiv (opObjEquiv x)))
      rw [Functor.map_comp, SimplexCategory.rev_map_rev_map])

/-- The reversal `Δ[n]ᵒᵖ ≅ Δ[n]` sends the vertex `i` to the vertex `i.rev`.

Catalogue: qt-def-left-exact-functor. -/
theorem stdSimplexOpIso_hom_vertex (n : ℕ) (i : Fin (n + 1)) :
    (stdSimplexOpIso.{u} n).hom.app _ (opObjEquiv.symm (stdSimplex.obj₀Equiv.symm i)) =
      stdSimplex.obj₀Equiv.symm i.rev := by
  apply stdSimplex.obj₀Equiv.injective
  rfl

/-- The opposite functor is an equivalence of categories.

Catalogue: qt-def-left-exact-functor. -/
theorem opFunctor_isEquivalence : opFunctor.{u}.IsEquivalence :=
  opEquivalence.{u}.isEquivalence_functor

attribute [local instance] opFunctor_isEquivalence opFunctor_monoidalClosedFunctor

/-- The opposite of a constant map is the constant map at the same vertex.

Catalogue: qt-def-left-exact-functor. -/
theorem opFunctor_map_const {X Y : SSet.{u}} (y : Y _⦋0⦌) :
    opFunctor.map (const (X := X) y) = const (opObjEquiv.symm y) := by
  ext n x
  change Y.map (n.unop.const _ 0).op y =
    Y.map (SimplexCategory.rev.map (n.unop.const _ 0)).op y
  congr 3

/-- Evaluation at a vertex `a` of `A` commutes with the opposite, through the exponential
comparison `((ihom A).obj Q).op ⟶ (ihom A.op).obj Q.op`.

Catalogue: qt-def-left-exact-functor. -/
theorem opFunctor_map_lift_const_ev (A Q : SSet.{u}) (a : A _⦋0⦌) :
    opFunctor.map (lift (const a) (𝟙 ((ihom A).obj Q)) ≫ (ihom.ev A).app Q) =
      (expComparison opFunctor A).natTrans.app Q ≫
        lift (const (opObjEquiv.symm a)) (𝟙 _) ≫ (ihom.ev A.op).app Q.op := by
  have h := expComparison_ev opFunctor A Q
  have hl : lift (const (opObjEquiv.symm a)) (𝟙 (opFunctor.obj ((ihom A).obj Q))) =
      opFunctor.map (lift (const a) (𝟙 _)) ≫ prodComparison opFunctor A ((ihom A).obj Q) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, Category.assoc, CartesianMonoidalCategory.prodComparison_fst,
        ← Functor.map_comp, lift_fst, opFunctor_map_const]
    · rw [lift_snd, Category.assoc, CartesianMonoidalCategory.prodComparison_snd,
        ← Functor.map_comp, lift_snd]
      exact (opFunctor.map_id _).symm
  have e1 : (expComparison opFunctor A).natTrans.app Q ≫ lift (const (opObjEquiv.symm a)) (𝟙 _) =
      lift (const (opObjEquiv.symm a)) (𝟙 (opFunctor.obj ((ihom A).obj Q))) ≫
        (opFunctor.obj A ◁ (expComparison opFunctor A).natTrans.app Q) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [← Category.assoc, e1, Category.assoc]
  erw [h]
  rw [hl, Category.assoc, IsIso.hom_inv_id_assoc, Functor.map_comp]

/-- Precomposition `ihom B ≅ ihom A` along an isomorphism `A ≅ B`.

Catalogue: qt-def-left-exact-functor. -/
noncomputable def preIsoOfIso {A B : SSet.{u}} (e : A ≅ B) : ihom B ≅ ihom A where
  hom := pre e.hom
  inv := pre e.inv
  hom_inv_id := by rw [← pre_map, e.inv_hom_id, pre_id]
  inv_hom_id := by rw [← pre_map, e.hom_inv_id, pre_id]

/-- Evaluation at a vertex `w` after precomposition along `f` is evaluation at `f w`.

Catalogue: qt-def-left-exact-functor. -/
theorem pre_app_lift_const_ev {A B X : SSet.{u}} (f : B ⟶ A) (w : B _⦋0⦌) :
    (pre f).app X ≫ lift (const w) (𝟙 _) ≫ (ihom.ev B).app X =
      lift (const (f.app _ w)) (𝟙 _) ≫ (ihom.ev A).app X := by
  have h1 : (pre f).app X ≫ lift (const w) (𝟙 _) =
      lift (const w) (𝟙 _) ≫ (B ◁ (pre f).app X) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  have h2 : lift (const w) (𝟙 ((ihom A).obj X)) ≫ (f ▷ _) = lift (const (f.app _ w)) (𝟙 _) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [reassoc_of% h1, id_tensor_pre_app_comp_ev, reassoc_of% h2]

/-- The path space of the opposite: `(Q^{Δ¹})ᵒᵖ ≅ (Qᵒᵖ)^{Δ¹}`, the exponential comparison followed
by the reversal of `Δ¹`.

Catalogue: qt-def-left-exact-functor. -/
noncomputable def pathOpIso (Q : SSet.{u}) : ((ihom Δ[1]).obj Q).op ≅ (ihom Δ[1]).obj Q.op :=
  asIso ((expComparison opFunctor.{u} Δ[1]).natTrans.app Q) ≪≫
    (preIsoOfIso (stdSimplexOpIso.{u} 1).symm).app Q.op

/-- Evaluating a reversed path of `Qᵒᵖ` at the vertex `i.rev` is the opposite of evaluating the
path of `Q` at `i`.

Catalogue: qt-def-left-exact-functor. -/
theorem opFunctor_map_evPath (Q : SSet.{u}) (i : Fin 2) :
    opFunctor.map (lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ (ihom.ev Δ[1]).app Q) =
      (pathOpIso Q).hom ≫
        lift (const (stdSimplex.obj₀Equiv.symm i.rev)) (𝟙 _) ≫ (ihom.ev Δ[1]).app Q.op := by
  rw [opFunctor_map_lift_const_ev]
  simp only [pathOpIso, Iso.trans_hom, asIso_hom, Iso.app_hom, Category.assoc]
  congr 1
  simp only [preIsoOfIso, Iso.symm_hom]
  rw [pre_app_lift_const_ev]
  congr 3
  rw [← stdSimplexOpIso_hom_vertex, Iso.hom_inv_id_app_apply]

/-- The comparison `(Q × Q)ᵒᵖ ⟶ Qᵒᵖ × Qᵒᵖ` with the two factors exchanged.

Catalogue: qt-def-left-exact-functor. -/
noncomputable def tensorSelfOpSwap (Q : SSet.{u}) : opFunctor.obj (Q ⊗ Q) ⟶ Q.op ⊗ Q.op :=
  lift (opFunctor.map (snd Q Q)) (opFunctor.map (fst Q Q))

/-- The exchanged comparison `(Q × Q)ᵒᵖ ⟶ Qᵒᵖ × Qᵒᵖ` is an isomorphism.

Catalogue: qt-def-left-exact-functor. -/
theorem isIso_tensorSelfOpSwap (Q : SSet.{u}) : IsIso (tensorSelfOpSwap Q) := by
  have : tensorSelfOpSwap Q =
      CartesianMonoidalCategory.prodComparison opFunctor.{u} Q Q ≫ (β_ _ _).hom := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [tensorSelfOpSwap]
  rw [this]
  infer_instance

/-- The endpoint map of the path space, `(ev₀, ev₁)`, commutes with the opposite: the ends are
exchanged.

Catalogue: qt-def-left-exact-functor. -/
theorem evPair_op (Q : SSet.{u}) :
    opFunctor.map
        (lift (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ (ihom.ev Δ[1]).app Q)
          (lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ (ihom.ev Δ[1]).app Q)) ≫
        tensorSelfOpSwap Q =
      (pathOpIso Q).hom ≫
        lift (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ (ihom.ev Δ[1]).app Q.op)
          (lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ (ihom.ev Δ[1]).app Q.op) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, tensorSelfOpSwap, lift_fst, ← Functor.map_comp]
    simp only [Category.assoc]
    exact opFunctor_map_evPath Q 1
  · rw [Category.assoc, tensorSelfOpSwap, lift_snd, ← Functor.map_comp]
    simp only [Category.assoc]
    exact opFunctor_map_evPath Q 0

/-- The pair of constant vertices `(x, y)` goes under the opposite to the pair `(y, x)`.

Catalogue: qt-def-left-exact-functor. -/
theorem constPair_op (Q : SSet.{u}) (x y : Q _⦋0⦌) :
    opFunctor.map (lift (const (X := Δ[0]) x) (const y)) ≫ tensorSelfOpSwap Q =
      (stdSimplexOpIso.{u} 0).hom ≫
        lift (const (X := Δ[0]) (opObjEquiv.symm y)) (const (opObjEquiv.symm x)) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, tensorSelfOpSwap, lift_fst, ← Functor.map_comp, lift_snd,
      opFunctor_map_const, Category.assoc, lift_fst, comp_const]
  · rw [Category.assoc, tensorSelfOpSwap, lift_snd, ← Functor.map_comp, lift_fst,
      opFunctor_map_const, Category.assoc, lift_snd, comp_const]

/-- The mapping space of the opposite: `(Map_Q(x, y))ᵒᵖ ≅ Map_{Qᵒᵖ}(y, x)`.

Catalogue: qt-def-left-exact-functor. -/
noncomputable def homSpaceOpIso (Q : SSet.{u}) (x y : Q _⦋0⦌) :
    (homSpace Q x y).op ≅ homSpace Q.op (opObjEquiv.symm y) (opObjEquiv.symm x) := by
  unfold homSpace
  haveI := isIso_tensorSelfOpSwap Q
  exact PreservesPullback.iso opFunctor.{u} _ _ ≪≫ asIso (pullback.map _ _ _ _ (pathOpIso Q).hom
    (stdSimplexOpIso.{u} 0).hom (tensorSelfOpSwap Q) (evPair_op Q) (constPair_op Q x y))

/-- Contractibility (`H ⟶ Δ⁰` a trivial fibration) is invariant under isomorphism.

Catalogue: qt-def-left-exact-functor. -/
theorem trivialFibrations_toUnit_iff_of_iso {H H' : SSet.{u}} (e : H ≅ H') :
    trivialFibrations (toUnit H) ↔ trivialFibrations (toUnit H') := by
  constructor <;> intro h
  · rw [show toUnit H' = e.inv ≫ toUnit H from Subsingleton.elim _ _]
    exact (MorphismProperty.monomorphisms _).rlp.comp_mem _ _ (MorphismProperty.rlp_of_isIso _ _) h
  · rw [show toUnit H = e.hom ≫ toUnit H' from Subsingleton.elim _ _]
    exact (MorphismProperty.monomorphisms _).rlp.comp_mem _ _ (MorphismProperty.rlp_of_isIso _ _) h

/-- A vertex `v` is terminal in `Q` (every `Map_Q(w, v)` contractible) exactly when it is initial
in `Qᵒᵖ` (every `Map_{Qᵒᵖ}(v, w)` contractible).

Catalogue: qt-def-left-exact-functor. -/
theorem isHomTerminal_iff_isHomInitial_op (Q : SSet.{u}) (v : Q _⦋0⦌) :
    IsHomTerminal Q v ↔ IsHomInitial Q.op (opObjEquiv.symm v) := by
  constructor
  · intro h w
    have hw := (trivialFibrations_toUnit_op_iff _).2 (h (opObjEquiv w))
    exact (trivialFibrations_toUnit_iff_of_iso (homSpaceOpIso Q (opObjEquiv w) v)).1 hw
  · intro h w
    rw [← trivialFibrations_toUnit_op_iff]
    exact (trivialFibrations_toUnit_iff_of_iso (homSpaceOpIso Q w v)).2 (h (opObjEquiv.symm w))

end SSet
