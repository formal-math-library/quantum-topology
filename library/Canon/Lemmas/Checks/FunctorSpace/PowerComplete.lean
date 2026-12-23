import Canon.Lemmas.Checks.FunctorSpace.Monomorphisms
import Canon.Lemmas.Checks.FunctorSpace.PowerShapes
import Canon.Lemmas.FoundationalLemmas.Joyal.Isofibration
import Canon.Lemmas.InfinityCat.CatElements.NerveToggle

/-!
# Powers of complete Segal spaces

The power of a complete Segal space with fibrant restrictions by a simplex is a complete Segal
space.

The maps from a simplicial set `L` to the spaces of a complete Segal space form a quasicategory,
and restriction along a monomorphism in `L` is an isofibration.  So restriction of maps into the
complete Segal space is a trivial fibration along every monomorphism that lifts against the
isofibrations of quasicategories.  Such monomorphisms stay so after multiplying by a simplex.  They
include the spines, which give the Segal condition, and the end of the interval of the Joyal model
structure, which gives completeness.

## Main results

* `Checks.FunctorSpace.isIsofibration_whiskerLeft`: restriction is an isofibration.
* `Checks.FunctorSpace.innerAnodyne_splitShape`: the faces before and after a vertex.
* `Checks.FunctorSpace.isCompleteSegalSpace_powerAt`: powers are complete.
-/

open CategoryTheory Simplicial MonoidalCategory Opposite HomotopicalAlgebra Limits
open SSet.modelCategoryQuillen
open HigherCat HigherFusion FoundationalLemmas.Joyal

universe u

namespace Checks.FunctorSpace

/-- A standard simplex is the simplicial set represented by its dimension. -/
def simplexIso (n : ℕ) : (Δ[n] : SSet.{u}) ≅ corepresented.{u} (op ⦋n⦌) :=
  NatIso.ofComponents fun d => Equiv.toIso
    (SSet.stdSimplex.objEquiv.trans (Quiver.Hom.opEquiv.trans Equiv.ulift.symm))

section Interval

/-- Isomorphic spans have isomorphic pushouts. -/
theorem exists_pushout_iso {C : Type*} [Category* C] [HasPushouts C] {X Y Z X' Y' Z' : C}
    {f : X ⟶ Y} {g : X ⟶ Z} {f' : X' ⟶ Y'} {g' : X' ⟶ Z'} (a : X ≅ X') (b : Y ≅ Y') (c : Z ≅ Z')
    (hf : f ≫ b.hom = a.hom ≫ f') (hg : g ≫ c.hom = a.hom ≫ g') :
    ∃ e : pushout f g ≅ pushout f' g', pushout.inl f g ≫ e.hom = b.hom ≫ pushout.inl f' g' :=
  ⟨asIso (pushout.map f g f' g' b.hom c.hom a.hom hf hg), pushout.inl_desc _ _ _⟩

/-- The shape of two retraction triangles in a simplicial set is the interval of the Joyal model
structure. -/
theorem nonempty_retractionsVertex_iso : Nonempty (Arrow.mk (retractionsVertex.{u}
      (SimplexCategory.δ (0 : Fin 3)).op (SimplexCategory.δ (1 : Fin 3)).op
      (SimplexCategory.δ (2 : Fin 3)).op (SimplexCategory.σ (0 : Fin 1)).op
      (SimplexCategory.δ (1 : Fin 2)).op) ≅
    Arrow.mk (SSet.stdSimplex.δ 1 ≫ SSet.freeInversionInterval.edge)) := by
  obtain ⟨e, he⟩ := exists_pushout_iso (simplexIso.{u} 1).symm (simplexIso 2).symm
    (simplexIso 0).symm (f := corepresented.map.{u} (SimplexCategory.δ (1 : Fin 3)).op)
    (g := corepresented.map.{u} (SimplexCategory.σ (0 : Fin 1)).op)
    (f' := SSet.stdSimplex.δ 1) (g' := SSet.stdSimplex.isTerminalObj₀.from Δ[1]) rfl
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  have side : ∀ i : Fin 3, (corepresented.map.{u} (SimplexCategory.δ i).op ≫
      pushout.inl (corepresented.map.{u} (SimplexCategory.δ (1 : Fin 3)).op)
        (corepresented.map.{u} (SimplexCategory.σ (0 : Fin 1)).op)) ≫ e.hom =
      (simplexIso 1).inv ≫ SSet.stdSimplex.δ i ≫ SSet.collapsedTriangle.σ := fun i =>
    (Category.assoc _ _ _).trans (congrArg (corepresented.map.{u} (SimplexCategory.δ i).op ≫ ·) he)
  obtain ⟨e', he'⟩ := exists_pushout_iso (simplexIso.{u} 1).symm e e (side 2) (side 0)
  have h := (Category.assoc _ _ _).trans ((congrArg ((corepresented.map.{u}
    (SimplexCategory.δ (2 : Fin 3)).op ≫ pushout.inl _ _) ≫ ·) he').trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ pushout.inl _ _) (side 2))))
  exact ⟨Arrow.isoMk (simplexIso 0).symm e'
    (congrArg (corepresented.map.{u} (SimplexCategory.δ (1 : Fin 2)).op ≫ ·) h).symm⟩

end Interval

section Conditions

variable {X : SimplicialObject SSet.{u}} (hX : HasFibrantRestrictions X)

/-- Two maps whose images meet in a third, in the opposite category. -/
theorem op_meet {a₀ a₁ a₂ b : SimplexCategory} {f₁ : a₁ ⟶ b} {f₂ : a₂ ⟶ b} {g₁ : a₀ ⟶ a₁}
    {g₂ : a₀ ⟶ a₂} (h : ∀ (a : SimplexCategory) (x : a ⟶ a₁) (y : a ⟶ a₂), x ≫ f₁ = y ≫ f₂ →
      ∃ z : a ⟶ a₀, z ≫ g₁ = x ∧ z ≫ g₂ = y) (d : SimplexCategoryᵒᵖ) (x : op a₁ ⟶ d)
    (y : op a₂ ⟶ d) (e : f₁.op ≫ x = f₂.op ≫ y) :
    ∃ z : op a₀ ⟶ d, g₁.op ≫ z = x ∧ g₂.op ≫ z = y :=
  let ⟨z, hx, hy⟩ := h d.unop x.unop y.unop (congrArg Quiver.Hom.unop e)
  ⟨z.op, Quiver.Hom.unop_inj hx, Quiver.Hom.unop_inj hy⟩

include hX

/-- A simplicial space with trivial restrictions to the faces before and after a vertex is a Segal
space. -/
theorem isSegalSpace_of_rlp (hK : ∀ d, SSet.KanComplex (X.obj d))
    (h : ∀ {n : ℕ} (p : Fin (n + 1)),
      (MorphismProperty.monomorphisms SSet.{u}).rlp (shapeSpace.res (splitShape p ∅).ι X)) :
    IsSegalSpace X := by
  refine ⟨fun n => hK _, fun m j => (isHomotopyPullback_iff_rlp_gap
    (SimplexCategory.subinterval (n := m + j) 0 m (by omega)).op
    (SimplexCategory.subinterval (n := m + j) m j le_rfl).op ?_
    (op_meet (subinterval_meet m j)) hX hK).2 ?_⟩
  · rw [← op_comp, ← op_comp]
    congr 1
    ext t
    change (Fin.last m).val + 0 = 0 + m
    simp
  · rw [← splitShape_empty m j (by omega)]
    exact h _

/-- A Segal space is complete exactly when restriction from the interval of the Joyal model
structure to its end is a trivial fibration. -/
theorem isCompleteSegalSpace_iff_rlp (hS : IsSegalSpace X) :
    IsCompleteSegalSpace X ↔ (MorphismProperty.monomorphisms SSet.{u}).rlp
      (shapeSpace.res (SSet.stdSimplex.δ 1 ≫ SSet.freeInversionInterval.edge) X) := by
  have w : ∀ {a₁ a₂ : Fin 3} {b₁ b₂ : Fin 2} (_ : SimplexCategory.δ b₁ ≫ SimplexCategory.δ a₁ =
      SimplexCategory.δ b₂ ≫ SimplexCategory.δ a₂),
      (SimplexCategory.δ a₁).op ≫ (SimplexCategory.δ b₁).op =
        (SimplexCategory.δ a₂).op ≫ (SimplexCategory.δ b₂).op := fun h => by
    rw [← op_comp, ← op_comp, h]
  have : Fibration (hornZeroMap X) :=
    hX.fibration_gap _ _ (w (by ext t; fin_cases t; rfl)) (op_meet horn_zero_meet)
  have : Fibration (hornTwoMap X) :=
    hX.fibration_gap _ _ (w (by ext t; fin_cases t; rfl)) (op_meet horn_two_meet)
  have : Fibration (X.δ (1 : Fin 2)) := hX.fibration_map (SimplexCategory.δ (1 : Fin 2)).op
  have hk : (MorphismProperty.monomorphisms SSet.{u}).rlp (spineMap X) := by
    refine (rlp_gap_iff _ _ (w (by ext t; fin_cases t; rfl)) (op_meet spine_two_meet)).2 ?_
    have h := rlp_res_splitShape_empty hX hS (n := 1 + 1) ⟨1, by omega⟩
    rwa [splitShape_empty, show SimplexCategory.subinterval (n := 1 + 1) 0 1 (by omega) =
      SimplexCategory.δ (2 : Fin 3) by ext t; fin_cases t <;> rfl,
      show SimplexCategory.subinterval (n := 1 + 1) 1 1 le_rfl =
        SimplexCategory.δ (0 : Fin 3) by ext t; fin_cases t <;> rfl] at h
  refine (isCompleteSegalSpace_iff_rlp_retractionsBase hS hk).trans
    ((rlp_retractionsVertex_iff (H := X) _ _ _ _ _).symm.trans ?_)
  obtain ⟨e⟩ := nonempty_retractionsVertex_iso.{u}
  exact forall₄_congr fun _ _ j _ => (hasLiftingProperty_res_iff _ j).trans
    ((HasLiftingProperty.iff_of_arrow_iso_left e _).trans (hasLiftingProperty_res_iff _ j).symm)

end Conditions

section Spine

/-- Corresponding parts of isomorphic simplicial sets have isomorphic inclusions. -/
theorem nonempty_ι_iso {S T : SSet.{u}} (e : S ≅ T) (A : Subfunctor S) (B : Subfunctor T)
    (h : ∀ d x, x ∈ A.obj d ↔ e.hom.app d x ∈ B.obj d) : Nonempty (Arrow.mk A.ι ≅ Arrow.mk B.ι) :=
  ⟨Arrow.isoMk (NatIso.ofComponents (fun d => Equiv.toIso ((e.app d).toEquiv.subtypeEquiv (h d)))
    fun f => ConcreteCategory.hom_ext _ _ fun x =>
      Subtype.ext (NatTrans.naturality_apply e.hom f x.1)) e⟩

variable {n : ℕ} (p : Fin (n + 1))

/-- The vertices in a set lie on one side of the vertex `p`. -/
def OnOneSide (A : Set (ULift.{u} (Fin (n + 1)))) : Prop :=
  (∀ x ∈ A, x.down ≤ p) ∨ ∀ x ∈ A, p ≤ x.down

variable {p} in
/-- The condition passes to subsets. -/
theorem OnOneSide.mono ⦃A B : Set (ULift.{u} (Fin (n + 1)))⦄ (h : A ⊆ B) :
    OnOneSide p B → OnOneSide p A :=
  Or.imp (fun h' x hx => h' x (h hx)) fun h' x hx => h' x (h hx)

/-- The chains with vertices on both sides of `p` are paired by adding `p`. -/
def splitToggle : SSet.NerveToggle (OnOneSide.{u} p) fun _ => True where
  pivot _ := ⟨p⟩
  rank _ := 0
  comparable _ _ _ y _ := le_total y ⟨p⟩
  exists_lt _ _ h := by
    rw [OnOneSide, not_or] at h
    push Not at h
    exact h.2
  exists_gt _ _ h := by
    rw [OnOneSide, not_or] at h
    push Not at h
    exact h.1
  insert_mem _ _ _ _ := ⟨trivial, rfl⟩
  erase_mem _ _ h _ := by
    refine ⟨fun h' => h (h'.imp (fun h' x hx => ?_) fun h' x hx => ?_), rfl⟩ <;>
    · by_cases e : x = ⟨p⟩
      · rw [e]
      · exact h' x (by simpa using ⟨hx, e⟩)
  rank_lt _ _ _ _ _ _ _ h h' _ := absurd h' h

/-- The inclusion of the faces before and after a vertex of a simplex is inner anodyne. -/
theorem innerAnodyne_splitShape : SSet.innerAnodyneExtensions (splitShape.{u} p ∅).ι := by
  let R := SSet.chainsWith (U := ULift.{u} (Fin (n + 1))) (fun _ => True) fun _ _ _ _ => trivial
  have : IsIso R.ι := by
    rw [NatTrans.isIso_iff_isIso_app]
    exact fun d => (isIso_iff_bijective _).2
      ⟨fun _ _ h => Subtype.ext h, fun x => ⟨⟨x, trivial⟩, rfl⟩⟩
  obtain ⟨e⟩ := nonempty_ι_iso (asIso R.ι ≪≫ (SSet.stdSimplex.isoNerve n).symm ≪≫ simplexIso n)
    (SSet.NerveToggle.base (OnOneSide.mono (p := p)) fun _ _ _ _ => trivial) (splitShape.{u} p ∅)
      fun d x => by
      refine (or_congr Set.forall_mem_range Set.forall_mem_range).trans (or_congr Iff.rfl ?_)
      exact ⟨Or.inl, fun h => h.resolve_right fun ⟨_, h, _⟩ => h.elim⟩
  exact (SSet.innerAnodyneExtensions.arrow_mk_iso_iff e).1
    ((splitToggle.{u} p).innerAnodyneExtensions _ _)

end Spine

/-- The maps out of an initial object form a point. -/
def isTerminalMaps {C : Type (u + 1)} [Category.{u} C] {P : C} (hP : IsInitial P)
    (H : SimplexCategoryᵒᵖ ⥤ C) : IsTerminal (C := SSet.{u}) (H ⋙ coyoneda.obj (op P)) :=
  IsTerminal.ofUniqueHom (fun X =>
    { app := fun d => ↾fun _ => hP.to (H.obj d)
      naturality := fun d d' f => by
        ext x
        exact hP.hom_ext _ _ })
    fun X m => by
      ext d x
      exact hP.hom_ext _ _

section Restriction

variable {Y : SimplicialObject SSet.{u}} (hY : HasFibrantRestrictions Y) {K L : SSet.{u}}

include hY

/-- The space of maps out of a simplicial set is a Kan complex. -/
theorem kanComplex_shapeSpace (T : SSet.{u}) : SSet.KanComplex (shapeSpace T Y) :=
  (isFibrant_iff_of_isTerminal (shapeSpace.res (⊥ : T.Subcomplex).ι Y)
    (isTerminalMaps SSet.Subcomplex.isInitialBot _)).2 (fibration_res hY _)

/-- Restriction of the maps into a Segal space along a monomorphism is an inner fibration. -/
theorem innerFibration_whiskerLeft (hS : IsSegalSpace Y) (j : K ⟶ L) [Mono j] :
    SSet.InnerFibration (Functor.whiskerLeft Y (coyoneda.map j.op)) :=
  ⟨fun _ _ i hi => (hasLiftingProperty_res_iff i j).1
    (rlp_res_of_innerAnodyne hY hS i (MorphismProperty.le_llp_rlp _ _ hi) j
      (MorphismProperty.monomorphisms.infer_property j))⟩

/-- The maps from a simplicial set to the spaces of a Segal space form a quasicategory. -/
theorem quasicategory_maps (hS : IsSegalSpace Y) (L : SSet.{u}) :
    SSet.Quasicategory (Y ⋙ coyoneda.obj (op L)) :=
  (SSet.quasicategory_iff_of_isTerminal _ (isTerminalMaps SSet.Subcomplex.isInitialBot Y)).2
    (innerFibration_whiskerLeft hY hS (⊥ : L.Subcomplex).ι)

/-- **Restriction of the maps into a complete Segal space** along a monomorphism is an
isofibration of quasicategories. -/
theorem isIsofibration_whiskerLeft (hc : IsCompleteSegalSpace Y) (j : K ⟶ L) [Mono j] :
    InfinityCat.IsIsofibration (Functor.whiskerLeft Y (coyoneda.map j.op)) := by
  have hL := quasicategory_maps hY hc.1 L
  have hK := quasicategory_maps hY hc.1 K
  refine ⟨hL, hK, innerFibration_whiskerLeft hY hc.1 j, fun x y f ⟨I⟩ => ?_⟩
  have := (hasLiftingProperty_res_iff _ j).1 ((isCompleteSegalSpace_iff_rlp hY hc.1).1 hc j
    (MorphismProperty.monomorphisms.infer_property j))
  obtain ⟨l, hl⟩ := exists_map_of_isInvertibleEdge (e := f.edge) ⟨I.ofEq rfl⟩
  have sq : CommSq (SSet.yonedaEquiv.symm x)
      (SSet.stdSimplex.δ 1 ≫ SSet.freeInversionInterval.edge)
      (Functor.whiskerLeft Y (coyoneda.map j.op)) l := ⟨SSet.yonedaEquiv.injective (by
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Category.assoc,
      SSet.stdSimplex.yonedaEquiv_δ_comp, hl, f.src_eq])⟩
  obtain ⟨J⟩ := isInvertibleEdge_edge_comp sq.lift
  refine ⟨_, SSet.Edge.mk (SSet.yonedaEquiv (SSet.freeInversionInterval.edge ≫ sq.lift)) ?_ rfl,
    ⟨J.ofEq rfl⟩, ?_⟩
  · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, sq.fac_left,
      Equiv.apply_symm_apply]
  · refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
    rw [Category.assoc, sq.fac_right, hl]

end Restriction

section Power

/-- Restriction of maps into a power is restriction along the product. -/
def resPowerIso {C : Type} [SmallCategory C] (c : C) (Y : C ⥤ SSet.{u}) {S T : C ⥤ Type u}
    (α : S ⟶ T) : Arrow.mk (shapeSpace.res (pairShape.map c α) Y) ≅
      Arrow.mk (shapeSpace.res α (powerAt c Y)) :=
  (Arrow.isoMk (shapePowerIso c Y T) (shapePowerIso c Y S) (res_comp_shapePowerIso α).symm).symm

/-- The product of a represented shape with a simplicial set is the product with a simplex. -/
def pairShapeIso (c : SimplexCategoryᵒᵖ) (T : SSet.{u}) : pairShape c T ≅ Δ[c.unop.len] ⊗ T :=
  NatIso.ofComponents fun d => Equiv.toIso
    ((SSet.stdSimplex.objEquiv.trans Quiver.Hom.opEquiv).symm.prodCongr (Equiv.refl (T.obj d)))

variable {Y : SimplexCategoryᵒᵖ ⥤ SSet.{u}} (hY : HasFibrantRestrictions Y)

include hY

/-- Powers restrict to subshapes by fibrations. -/
theorem hasFibrantRestrictions_powerAt (c : SimplexCategoryᵒᵖ) :
    HasFibrantRestrictions (powerAt c Y) := fun a U => by
  have : Mono (pairShape.map c U.ι) := (NatTrans.mono_iff_mono_app _).2 fun d =>
    (mono_iff_injective _).2 fun x y h =>
      Prod.ext (Prod.ext_iff.1 h).1 (Subtype.ext (Prod.ext_iff.1 h).2)
  have := fibration_res hY (pairShape.map c U.ι)
  exact (HomotopicalAlgebra.fibration_iff _).2 (((fibrations SSet.{u}).arrow_mk_iso_iff
    (resPowerIso c Y U.ι)).1 (mem_fibrations _))

/-- Restriction of the maps into a power of a complete Segal space is a trivial fibration along
every monomorphism that lifts against the isofibrations of quasicategories. -/
theorem rlp_res_powerAt (hc : IsCompleteSegalSpace Y) (c : SimplexCategoryᵒᵖ) {S T : SSet.{u}}
    (α : S ⟶ T) [Mono α] (hα : isofibrations.llp α) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (shapeSpace.res α (powerAt c Y)) := by
  intro K L j hj
  have : Mono j := hj
  have := mono_whiskerLeft Δ[c.unop.len] α
  have := ((restrictionBijective_of_llp hα).whiskerLeft Δ[c.unop.len]).hasLiftingProperty
    (isIsofibration_whiskerLeft hY hc j)
  let e : Arrow.mk (Δ[c.unop.len] ◁ α) ≅ Arrow.mk (pairShape.map c α) :=
    Arrow.isoMk (pairShapeIso c S).symm (pairShapeIso c T).symm
  have := (hasLiftingProperty_res_iff _ j).2
    (HasLiftingProperty.of_arrow_iso_left e (Functor.whiskerLeft Y (coyoneda.map j.op)))
  exact HasLiftingProperty.of_arrow_iso_right j (resPowerIso _ Y α)

/-- **Powers are complete.** The power of a complete Segal space with fibrant restrictions by a
simplex is a complete Segal space. -/
theorem isCompleteSegalSpace_powerAt (hc : IsCompleteSegalSpace Y) (c : SimplexCategoryᵒᵖ) :
    IsCompleteSegalSpace (powerAt c Y) := by
  have hW := hasFibrantRestrictions_powerAt hY c
  have hS : IsSegalSpace (powerAt c Y) := isSegalSpace_of_rlp hW
    (fun d => kanComplex_shapeSpace hY _) fun p => rlp_res_powerAt hY hc c _
      fun _ _ q hq => innerAnodyne_splitShape p q hq.2.2.1.mem
  have := SSet.stdSimplex.isTerminalObj₀.mono_from
    (SSet.stdSimplex.δ 1 ≫ SSet.freeInversionInterval.edge.{u})
  exact (isCompleteSegalSpace_iff_rlp hW hS).2 (rlp_res_powerAt hY hc c _ llp_isofibrations_end₀)

end Power

end Checks.FunctorSpace
