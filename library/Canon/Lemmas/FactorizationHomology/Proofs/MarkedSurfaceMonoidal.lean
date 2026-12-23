/-
The marked surfaces form a symmetric monoidal ∞-category.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedSymMon
import Canon.Lemmas.InfinityCat.OperadicNerveSegal

/-!
# The symmetric monoidal ∞-category of marked surfaces

A map of pointed finite sets out of a family of marked surfaces lifts to the edge to the disjoint
unions of the members, which hits every marked point.  A morphism of families that keeps the indices
hits every marked point exactly when its members do.  So the map from the marked surfaces to the
pointed finite sets is a coCartesian fibration and satisfies the Segal condition.

## Main results

* `FactorizationHomology.Mkd2Op.isSymmetricMonoidal`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory InfinityCat
  InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Mkd2Op

open MarkedPointSurface FactorizationHomology.Bridge

/-! ### CoCartesian lifts -/

/-- The map from the marked surfaces to the pointed finite sets is a coCartesian fibration. -/
theorem isCoCartesianFibration : IsCoCartesianFibration (Mkd2Op.{u}).2 := by
  refine ⟨innerFibration_mkd2Op, fun x f hf => ?_⟩
  have hf' : NFin.δ 1 f = NFin.pt (family x.1).1 := by
    rw [hf]
    change (proj _ _).app _ x.1 = _
    rw [← proj_app_vertex (family x.1), vertex_family]
  obtain ⟨l, α, rfl⟩ := NFin.exists_mk₁_of_δ_one f hf'
  choose S inc hS using fun j : Fin l =>
    exists_markedUnion fun i : {i : Fin (family x.1).1 // α i = some j} => (family x.1).2 i.1
  obtain ⟨F, hF, hFs⟩ := exists_hom_of_slots (X := family x.1) (Y := (⟨l, S⟩ : Families.{u})) α
    (fun i j h => inc j ⟨i, h⟩) (fun i j h => injective_markedForget_map _)
    (fun i i' hne j h h' => (hS j).disjoint (i := ⟨i, h⟩) (j := ⟨i', h'⟩) fun e =>
      hne (congrArg Subtype.val e))
  have hFc : IsMarkedCover F := fun j y => by
    obtain ⟨⟨i, hi⟩, x, hx⟩ := (hS j).exists_eq y
    refine ⟨i, (congrFun hF i).trans hi, x, ?_⟩
    rw [hFs i j hi]
    exact hx
  refine ⟨⟨edge F, edge_mem F hFc.coversMarks⟩,
    Subtype.ext ((δ_one_edge F).trans (vertex_family x.1)), (proj_app_edge F).trans ?_,
    hFc.isCoCartesianEdge⟩
  rw [hF]

/-! ### Members -/

variable {X Y : Families.{u}} {F : X ⟶ Y}

/-- The morphism from a family to a member hits the marked points of the member. -/
theorem coversMarks_memberHom (X : Families.{u}) (j : Fin X.1) :
    CoversMarks (Fam.memberHom X j) := fun i q _ => by
  obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
  exact ⟨j, 𝟙 _, Fam.memberHom_apply_self X j, ⟨q, forget.map_id_apply _ q⟩⟩

/-- The projection at either end of the transformation to a member hits every marked point. -/
theorem coversMarks_cylProj (ε : Fin 2) (X : Families.{u}) (j : Fin X.1) :
    CoversMarks (Fam.cylProj ε X j) := by
  fin_cases ε
  · exact coversMarks_id X
  · exact coversMarks_memberHom X j

/-- The restriction to a member, at the end or at both ends, of a morphism that hits every marked
point and sends only this member to its image. -/
theorem coversMarks_cyl (hF : CoversMarks F) {ε ε' : Fin 2} (hε : ε ≤ ε') {jx : Fin X.1}
    {jy : Fin Y.1} (h : ∀ i, Fam.Hom.index F i = some jy ↔ i = jx) :
    CoversMarks (Fam.cylIncl ε X jx ≫ F ≫ Fam.cylProj ε' Y jy) := by
  have h1 := coversMarks_comp_of hF (coversMarks_cylProj ε' Y jy)
  fin_cases ε
  · exact coversMarks_comp_of (coversMarks_id X) h1
  · fin_cases ε'
    · exact absurd hε (by decide)
    · refine coversMarks_of_comp (F := Fam.memberHom X jx) ?_
      have h2 := Fam.memberHom_comp_memberIncl_comp F jx jy h
      rw [Category.assoc] at h2
      exact h2.symm ▸ h1

/-- A morphism of families hits every marked point when its restrictions to the members of the
target do. -/
theorem coversMarks_of_members (h : ∀ j, CoversMarks (F ≫ Fam.memberHom Y j)) : CoversMarks F := by
  intro j q hq
  obtain ⟨i, e, he, x, hx⟩ := h j 0 q hq
  obtain ⟨j', f, g, hf, hg, rfl⟩ := (Fam.compComponent_eq_inr_iff _ _ _ _).1 he
  obtain rfl : j' = j := by
    by_contra hne
    rw [Fam.memberHom_apply_of_ne Y hne] at hg
    exact absurd hg (by simp)
  rw [Fam.memberHom_apply_self] at hg
  obtain rfl := eq_of_heq (Sigma.mk.inj (Sum.inr.inj hg)).2
  exact ⟨i, f, hf, x, by simpa using hx⟩

/-- The morphism at an edge over a pointed finite set keeps the indices. -/
theorem index_underlying_iff {m : ℕ} {J : Type u} [LinearOrder J]
    {σ : EnrichedFunctor SSet.{u} (SimplicialThickening J) Families.{u}} (hσ : IsOver m σ)
    (i : Fin m) {a b : J} (h : a ≤ b) (l : Fin (σ.obj ⟨a⟩).1) :
    Fam.Hom.index (X := σ.obj ⟨a⟩) (Y := σ.obj ⟨b⟩)
      ((CoherentNerve.underlying σ).map (CoherentNerve.edgePath a b h)) l =
      some (Fin.cast (hσ.card b).symm i) ↔ l = Fin.cast (hσ.card a).symm i := by
  have h1 := index_simplexMap_eq_orderFunctor_map σ h (op ⦋0⦌)
    (CoherentNerve.Chains.edge _ _ h (op ⦋0⦌)) default
  have h2 : Fam.Hom.index (X := σ.obj ⟨a⟩) (Y := σ.obj ⟨b⟩)
      ((CoherentNerve.underlying σ).map (CoherentNerve.edgePath a b h)) l =
      some (Fin.cast ((hσ.card a).trans (hσ.card b).symm) l) :=
    (congrFun h1 l).symm.trans (hσ.index a b _ _ _ l)
  rw [h2, Option.some_inj]
  exact ⟨fun e => Fin.ext (congrArg Fin.val e :), fun e => Fin.ext (congrArg Fin.val e :)⟩

/-- The restriction of an edge to members hits every marked point when the edge does. -/
theorem edgeCovers_cylData {m : ℕ}
    {σ : (OperadicNerve forget.{u} MarkedPointSurface.continuous_comp.{u}) _⦋1⦌} (hσ : IsOver m σ)
    (i : Fin m) (t : ULift.{u} (Fin 2) →o Fin 2) (h : EdgeCovers σ) :
    EdgeCovers (cylData hσ i t).functor :=
  (iff_of_eq (congrArg CoversMarks
    (CoherentNerve.RetractData.underlying_functor_map (cylData hσ i t) _))).2
      (coversMarks_cyl h (t.monotone (by decide)) (index_underlying_iff hσ i _))

/-! ### The Segal condition -/

/-- The map from the marked surfaces to the pointed finite sets. -/
abbrev structureMap : (coveringSubcomplex.{u} : SSet.{u + 1}) ⟶ NFin.{u + 1} :=
  coveringSubcomplex.ι ≫ proj forget.{u} MarkedPointSurface.continuous_comp.{u}

/-- The families of `m` marked surfaces among the families of `m` objects of the operadic nerve. -/
def fibreIncl (m : ℕ) : (fibre structureMap.{u} (NFin.pt m) : SSet.{u + 1}) ⟶
    fibre (proj forget.{u} MarkedPointSurface.continuous_comp.{u}) (NFin.pt m) :=
  SSet.Subcomplex.lift ((fibre structureMap.{u} (NFin.pt m)).ι ≫ coveringSubcomplex.ι)
    (range_le_fibre _ _ _ (by rw [Category.assoc, fibre_ι_comp]))

/-- The transformation to the members of index `i` on families of marked surfaces. -/
def memberTransformationOn (m : ℕ) (i : Fin m) :
    (fibre structureMap.{u} (NFin.pt m) : SSet.{u + 1}) ⊗ Δ[1] ⟶
      (coveringSubcomplex.{u} : SSet.{u + 1}) :=
  SSet.Subcomplex.lift (fibreIncl m ▷ Δ[1] ≫
    memberTransformation forget.{u} MarkedPointSurface.continuous_comp.{u} m i) (by
      rintro d _ ⟨x, rfl⟩ e
      rw [← NatTrans.naturality_apply]
      exact edgeCovers_cylData _ i _ (x.1.1.2 e))

/-- It lies over the edge `ρ^i`. -/
theorem memberTransformationOn_comp (m : ℕ) (i : Fin m) :
    memberTransformationOn.{u} m i ≫ structureMap =
      snd _ _ ≫ SSet.yonedaEquiv.symm (NFin.rho.{u + 1} m i).edge := by
  have h : memberTransformationOn.{u} m i ≫ coveringSubcomplex.ι = fibreIncl m ▷ Δ[1] ≫
      memberTransformation forget.{u} MarkedPointSurface.continuous_comp.{u} m i := rfl
  rw [reassoc_of% h, memberTransformation_comp_proj, whiskerRight_snd_assoc]

/-- It starts at the inclusion of the fibre. -/
theorem ι₀_comp_memberTransformationOn (m : ℕ) (i : Fin m) :
    SSet.ι₀ ≫ memberTransformationOn.{u} m i = (fibre structureMap (NFin.pt m)).ι := by
  have h : memberTransformationOn.{u} m i ≫ coveringSubcomplex.ι = fibreIncl m ▷ Δ[1] ≫
      memberTransformation forget.{u} MarkedPointSurface.continuous_comp.{u} m i := rfl
  rw [← cancel_mono coveringSubcomplex.ι, Category.assoc, h, SSet.ι₀_comp_assoc,
    ι₀_comp_memberTransformation]
  rfl

/-- The functor that takes the member of index `i` of a family of `m` marked surfaces. -/
def memberFunctorOn (m : ℕ) (i : Fin m) :
    (fibre structureMap.{u} (NFin.pt m) : SSet.{u + 1}) ⟶ fibre structureMap (NFin.pt 1) :=
  SSet.Subcomplex.lift (SSet.ι₁ ≫ memberTransformationOn m i) (range_le_fibre _ _ _ (by
    rw [Category.assoc, memberTransformationOn_comp, ι₁_snd_yonedaEquiv_symm]
    exact congrArg SSet.const (NFin.rho.{u + 1} m i).tgt_eq))

/-- It is associated to the edge `ρ^i`. -/
theorem isAssociatedFunctor_memberFunctorOn (m : ℕ) (i : Fin m) :
    IsAssociatedFunctor structureMap.{u} (NFin.rho m i) (memberFunctorOn m i) :=
  ⟨memberTransformationOn m i, ⟨memberTransformationOn_comp m i, fun k =>
    isCoCartesianEdge_covering _ (isCoCartesianEdge_memberTransformation_component
      forget.{u} MarkedPointSurface.continuous_comp.{u} m i ((fibreIncl m).app _ k))⟩,
    ι₀_comp_memberTransformationOn m i, rfl⟩

/-- An edge over a pointed finite set hits every marked point when its members do. -/
theorem edgeCovers_of_memberSimplex {m : ℕ}
    {σ : (OperadicNerve forget.{u} MarkedPointSurface.continuous_comp.{u}) _⦋1⦌} (hσ : IsOver m σ)
    (h : ∀ i, EdgeCovers (memberSimplex hσ i)) : EdgeCovers σ := by
  refine coversMarks_of_members fun j => ?_
  have h1 := (iff_of_eq (congrArg CoversMarks (CoherentNerve.RetractData.underlying_functor_map
    (cylData hσ (Fin.cast (hσ.card ⟨1⟩) j) (OrderHom.const _ 1)) _))).1 (h _)
  have h2 := Fam.memberHom_comp_memberIncl_comp _ _ j
    (index_underlying_iff hσ (Fin.cast (hσ.card ⟨1⟩) j) (Fin.zero_le (1 : Fin 2)))
  rw [Category.assoc] at h2
  exact h2 ▸ coversMarks_comp_of (coversMarks_memberHom _ _) h1

/-- Families of `m` marked surfaces are `m`-tuples of marked surfaces. -/
theorem isIso_pi_lift_memberFunctorOn (m : ℕ) :
    IsIso (Limits.Pi.lift (memberFunctorOn.{u} m)) := by
  refine isIso_pi_lift_of_bijective _ _ (fun d x y h => ?_) (fun d z => ?_)
  · refine Subtype.ext (Subtype.ext (eq_of_memberSimplex_eq (isOver_of_mem_ofSimplex x.2)
      (isOver_of_mem_ofSimplex y.2) fun i => ?_))
    exact congrArg (fun w => w.1.1) (h i)
  · obtain ⟨σ, hσ, hτ⟩ := exists_memberSimplex_eq (fun i => (z i).1.1)
      (fun i => isOver_of_mem_ofSimplex (z i).2)
    let x : (fibre (proj forget.{u} MarkedPointSurface.continuous_comp.{u})
      (NFin.pt m) : SSet.{u + 1}).obj d := ⟨σ, mem_ofSimplex_of_isOver hσ⟩
    have hA : σ ∈ coveringSubcomplex.{u}.obj d := fun e =>
      edgeCovers_of_memberSimplex (isOver_of_mem_ofSimplex
        ((fibre (proj _ _) (NFin.pt m) : SSet.{u + 1}).map e.op x).2) fun i => by
          have h1 := NatTrans.naturality_apply (SSet.ι₁ ≫ memberTransformation forget.{u}
            MarkedPointSurface.continuous_comp.{u} m i) e.op x
          refine (iff_of_eq (congrArg EdgeCovers h1)).2 ?_
          refine (iff_of_eq (congrArg (fun w => EdgeCovers ((OperadicNerve _ _).map e.op w))
            (hτ i))).2 ?_
          exact (z i).1.2 e
    exact ⟨⟨⟨σ, hA⟩, mem_ofSimplex_of_isOver hσ⟩, fun i => Subtype.ext (Subtype.ext (hτ i))⟩

/-- **The marked surfaces form a symmetric monoidal ∞-category.** -/
theorem isSymmetricMonoidal : IsSymmetricMonoidal (Mkd2Op.{u}).2 where
  isCoCartesianFibration := isCoCartesianFibration
  segal m :=
    have := isIso_pi_lift_memberFunctorOn.{u} m
    have : SSet.InnerFibration structureMap.{u} := innerFibration_mkd2Op
    ⟨memberFunctorOn m, isAssociatedFunctor_memberFunctorOn m,
      isEquivalence_of_isIso (Limits.Pi.lift (memberFunctorOn.{u} m))⟩

end FactorizationHomology.Mkd2Op

end
