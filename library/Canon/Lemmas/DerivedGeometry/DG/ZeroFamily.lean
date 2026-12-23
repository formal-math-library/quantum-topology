import Canon.InfinityCat.CorrespondenceFamily
import Canon.Lemmas.DerivedGeometry.DG.ZeroTuples

/-!
# Zero modules over every chain of operators

In a family on correspondences with values in modules the zero modules form a simplex over every
chain of operators, compatibly with restriction: a map from the operators to the family.
-/

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
  InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}} {W : SSet.{u + 1}} (ω : W ⟶ nerve (InfinityCat.Operation π))
  (β : W ⟶ DGAlgebra k)

/-- Along a map of parts that keeps the level, each position of the end has one over it. -/
theorem exists_fibre_leavesMap_eq_singleton {n : ℕ} {σ : ComposableArrows O n}
    {x y : SubOperation π σ} (f : x ⟶ y) (h : x.level = y.level) (j : Fin y.leaves.card) :
    ∃ i : Fin x.leaves.card, Koszul.fibre (q := y.leaves.card)
      (SubOperation.leavesMap f) j = {i} := by
  obtain ⟨x₁, l, x₂, x₃, x₄, x₅⟩ := x
  obtain ⟨y₁, l', y₂, y₃, y₄, y₅⟩ := y
  obtain rfl : l = l' := h
  set b := (SubOperation.leaves (⟨y₁, l, y₂, y₃, y₄, y₅⟩ : SubOperation π σ)).orderEmbOfFin rfl j
    with hb
  have hid : positionMap π (σ.map (homOfLE f.level_le)) = some := by
    rw [show σ.map (homOfLE f.level_le) = 𝟙 _ from σ.map_id _, positionMap_id]
  have hbx : b ∈ (⟨x₁, l, x₂, x₃, x₄, x₅⟩ : SubOperation π σ).leaves :=
    SubOperation.mem_leaves_of_map f (congrFun hid b) (Finset.orderEmbOfFin_mem _ rfl j)
  let ex := (SubOperation.leaves (⟨x₁, l, x₂, x₃, x₄, x₅⟩ : SubOperation π σ)).orderIsoOfFin rfl
  refine ⟨ex.symm ⟨b, hbx⟩, Finset.ext fun i => ?_⟩
  rw [Koszul.mem_fibre, Finset.mem_singleton, SubOperation.leavesMap, congrFun hid _,
    Option.bind_some]
  constructor
  · intro hi
    split_ifs at hi with hm
    have h₁ := congrArg Subtype.val ((OrderIso.symm_apply_eq _).1 (Option.some_injective _ hi))
    exact ((OrderIso.symm_apply_eq ex).2 (Subtype.ext h₁.symm)).symm
  · rintro rfl
    have e : (SubOperation.leaves _).orderEmbOfFin rfl (ex.symm ⟨b, hbx⟩) = b :=
      congrArg Subtype.val (ex.apply_symm_apply ⟨b, hbx⟩)
    rw [dif_pos (e.symm ▸ Finset.orderEmbOfFin_mem _ rfl j)]
    exact congrArg some ((OrderIso.symm_apply_eq _).2 (Subtype.ext (e.trans hb)))

/-- The zero modules form a section over every chain. -/
theorem isCorrespondenceSection_zero {n : ℕ} (σ : ComposableArrows O n) :
    IsCorrespondenceSection ω β (moduleFamilyProj k) σ
      (partPoints.base ω β σ ≫ zeroTuples k) := by
  refine ⟨by rw [Category.assoc, zeroTuples_proj, Category.comp_id], fun e he => ?_⟩
  refine isCoCartesianEdge_zeroTuples k _ fun j => ?_
  let c : ComposableArrows (SubOperation π σ) 1 :=
    (pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app _ e
  exact exists_fibre_leavesMap_eq_singleton c.hom he j

/-- **The zero objects**: a map from the operators to a family on correspondences in modules. -/
def zeroFamily : nerve O ⟶ correspondenceFamily ω β (moduleFamilyProj k) where
  app d := ↾fun σ => ⟨σ, _, isCorrespondenceSection_zero ω β σ⟩
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun σ =>
    congrArg (Sigma.mk (σ.whiskerLeft θ.unop.toOrderHom.monotone.functor)) (Subtype.ext
      ((partPoints.restrict_base ω β σ θ.unop.toOrderHom =≫ zeroTuples k).symm.trans
        (Category.assoc _ _ _)))

/-- They lie over the operators. -/
theorem zeroFamily_proj :
    zeroFamily ω β ≫ correspondenceFamily.proj ω β (moduleFamilyProj k) = 𝟙 _ := by
  ext d σ
  rfl

end DerivedGeometry

end
