/-
The classes of 1-morphisms labelled by semisimple bimodule categories between separable tensor
categories.
-/
import Canon.Bridge.Proofs.TensorCat.TC.Composite
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.ArrowEdges
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.Device.Closure
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.EdgeClass
import Canon.FusionFieldTheory.Framed.Proofs.Labels
import Canon.Lemmas.FusionFieldTheory.Dualizable.InvertibleSemisimple
import Canon.Lemmas.FusionFieldTheory.Dualizable.SplitProduct
import Canon.Lemmas.FusionFieldTheory.Separable.Composite
import Canon.Lemmas.FusionFieldTheory.Separable.Product
import Canon.Lemmas.HigherCat.PiComponents
import Canon.Lemmas.TensorCat.Dual.DeligneSemisimple
import Canon.Lemmas.TensorCat.Dual.ExternalProduct
import Canon.Lemmas.TensorCat.Dual.ProductExistence
import Canon.Lemmas.TensorCat.Dual.ZigzagProjective
import Canon.Lemmas.TensorCat.TCSep.VectSeparable
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.CompositeTransport

/-!
# The closed set of semisimple bimodule categories between separable tensor categories

For a presentation of a functor `A` as the 3-category of finite tensor categories, the classes
of 1-morphisms labelled by semisimple bimodule categories between separable tensor categories
form a closed set: separable tensor categories and such bimodule categories are closed under
composition and products, and Morita equivalences between separable tensor categories are
semisimple. The tensor categories are those whose simple objects have scalar endomorphisms, all
of them when the field is algebraically closed.

* `FusionFieldTheory.Dualizable.IsSplitSeparable`: separable, with scalar simple objects.
* `FusionFieldTheory.Dualizable.separableEdges`, with `isClosedEdges_separableEdges`.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open TensorCat CobordismLow.DualLink

namespace FusionFieldTheory.Dualizable

variable {k : Type} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A)

/-- The class of the 1-morphism of a bimodule category. -/
noncomputable def labelEdge {C D : FinTensorCat.{0, 0, 1} k} (M : FinBimodCat k C D) :
    EdgeClasses A :=
  edgeClassOf P.complete (oneClass P M)

/-- A separable tensor category whose simple objects have scalar endomorphisms. -/
structure IsSplitSeparable (C : FinTensorCat.{0, 0, 1} k) : Prop where
  /-- It is separable. -/
  separable : IsSeparable k C.carrier
  /-- Its simple objects have scalar endomorphisms. -/
  scalar : ∀ S : C.carrier, Simple S → ∀ x : S ⟶ S, ∃ a : k, x = a • 𝟙 S

omit [PerfectField k] in
/-- Over an algebraically closed field every separable tensor category is split. -/
theorem IsSplitSeparable.of_isAlgClosed [IsAlgClosed k] {C : FinTensorCat.{0, 0, 1} k}
    (hC : IsSeparable k C.carrier) : IsSplitSeparable C :=
  ⟨hC, fun S _ x => exists_eq_smul_id_of_isAlgClosed S x⟩

/-- Vector spaces are split separable. -/
theorem isSplitSeparable_vect : IsSplitSeparable (FinTensorCat.vect k) := by
  refine ⟨FinTensorCat.isSeparable_vect, ?_⟩
  suffices h : ∀ (V : FGModuleCat.{0} k) [Simple V] (x : V ⟶ V), ∃ c : k, x = c • 𝟙 V from
    fun S hS x => @h S hS x
  intro V _ x
  obtain ⟨e⟩ : Nonempty (k ≃ₗ[k] V) :=
    ⟨(Module.nonempty_linearEquiv_of_finrank_eq_one
      (TensorCat.fgModuleCat_finrank_eq_one_of_simple V)).some⟩
  refine ⟨e.symm (x.hom.hom (e 1)), ?_⟩
  apply FGModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  obtain ⟨a, rfl⟩ := e.surjective v
  have : e a = a • e 1 := by rw [← e.map_smul, smul_eq_mul, mul_one]
  rw [this, LinearMap.map_smul]
  change a • x.hom.hom (e 1) = e.symm (x.hom.hom (e 1)) • (a • e 1)
  rw [smul_comm, ← e.map_smul, smul_eq_mul, mul_one, e.apply_symm_apply]

/-- The classes of the semisimple bimodule categories between split separable tensor
categories. -/
def separableEdges : Set (EdgeClasses A) :=
  {c | ∃ (C D : FinTensorCat.{0, 0, 1} k) (M : FinBimodCat k C D), IsSplitSeparable C ∧
    IsSplitSeparable D ∧ IsSemisimple M.carrier ∧ labelEdge P M = c}

/-- The class of the identity bimodule category is that of the identity 1-morphism. -/
theorem labelEdge_regular (C : FinTensorCat.{0, 0, 1} k) :
    labelEdge P (FinBimodCat.regular C) = idClass (SSet.π₀.mk (P.obj C)) :=
  (congrArg (edgeClassOf P.complete) (oneClass_regular P C)).trans (edgeClassOf_id _ _)

/-- The identity 1-morphism of a separable tensor category is in the set. -/
theorem idClass_mem_separableEdges {C : FinTensorCat.{0, 0, 1} k}
    (hC : IsSplitSeparable C) : idClass (SSet.π₀.mk (P.obj C)) ∈ separableEdges P :=
  ⟨C, C, FinBimodCat.regular C, hC, hC, hC.separable.2.1.toIsSemisimple, labelEdge_regular P C⟩

/-- A bimodule category with invertible class between separable tensor categories is
semisimple. -/
theorem isSemisimple_of_isIso_oneClass {C D : FinTensorCat.{0, 0, 1} k}
    (hC : IsSeparable k C.carrier) (hD : IsSeparable k D.carrier) (M : FinBimodCat k C D)
    [h : IsIso (oneClass P M)] : IsSemisimple M.carrier := by
  obtain ⟨N, h₁, h₂⟩ := (isIso_oneClass_iff P M).1 h
  have := hC.2.1.toIsSemisimple
  have := hD.2.1.toIsSemisimple
  have key : ∀ {C D : FinTensorCat.{0, 0, 1} k} {M : FinBimodCat k C D}
      {N : FinBimodCat k D C}, (∀ Q, FinBimodCat.Composite M N Q →
        Nonempty (Bicategory.Equivalence Q (FinBimodCat.regular C))) →
      Nonempty (FinBimodCat.Composite M N (FinBimodCat.regular C)) := by
    intro C D M N h
    obtain ⟨Q, ⟨c⟩⟩ := FinBimodCat.exists_composite M N
    obtain ⟨e⟩ := h Q c
    have := FinBimodCat.isEquivalence_of_equivalence e
    have : (FinBimodCat.toOtherFunctor e.hom).toFunctor.IsEquivalence := this
    exact FinBimodCat.nonempty_composite_iff.1
      ((FinBimodCat.nonempty_composite_iff.2 ⟨c⟩).of_equivalence
        (FinBimodCat.toOtherFunctor e.hom))
  obtain ⟨c⟩ := key h₁
  obtain ⟨c'⟩ := key h₂
  exact isSemisimple_of_composite_regular c c'

/-- Points of a level over `⟨m⟩` with components in the same path components lie in one path
component. -/
theorem π₀_mk_eq_of_forall_segalMorphism (hA : IsSymmetricMonoidal A) {m : ℕ}
    {K : (Fin 3 → SimplexCategory)ᵒᵖ} {z w : ((A.obj m).obj K) _⦋0⦌}
    (h : ∀ β, SSet.π₀.mk (((A.map (SegalGamma.segalMorphism m β)).app K).app (op ⦋0⦌) z) =
      SSet.π₀.mk (((A.map (SegalGamma.segalMorphism m β)).app K).app (op ⦋0⦌) w)) :
    SSet.π₀.mk z = SSet.π₀.mk w := by
  refine (hA.2 m K).bijective_mapπ₀.1 ?_
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  refine π₀_mk_eq_of_forall_pi_π fun β => ?_
  have e : ∀ r, (Limits.Pi.π (fun _ : Fin m => (A.obj (1 : ℕ)).obj K) β).app (op ⦋0⦌)
      ((Limits.Pi.lift fun β : Fin m => (A.map (SegalGamma.segalMorphism m β)).app K).app
        (op ⦋0⦌) r) = ((A.map (SegalGamma.segalMorphism m β)).app K).app (op ⦋0⦌) r := fun r =>
    congrArg (fun φ : (A.obj (m : ℕ)).obj K ⟶ _ => φ.app (op ⦋0⦌) r)
      (Limits.Pi.lift_π (fun β : Fin m => (A.map (SegalGamma.segalMorphism m β)).app K) β)
  exact (congrArg SSet.π₀.mk (e z)).trans ((h β).trans (congrArg SSet.π₀.mk (e w)).symm)

/-- The class of a composite of triangle sides in the set is in the set. -/
theorem comp_mem_separableEdges (s : levelPoint ((A.obj (1 : ℕ)).cells 1) 2)
    (h₁ : SSet.π₀.mk (edgeOf _ s 0 1) ∈ separableEdges P)
    (h₂ : SSet.π₀.mk (edgeOf _ s 1 2) ∈ separableEdges P) :
    SSet.π₀.mk (edgeOf _ s 0 2) ∈ separableEdges P := by
  obtain ⟨C, D, M, hC, hD, hM, hMs⟩ := h₁
  obtain ⟨D', E, N, hD', hE, hN, hNs⟩ := h₂
  let X := A.obj (1 : ℕ)
  let t : (X.zeroSlice _⦋2⦌) _⦋0⦌ := (X.map (columnIndex.inv.app ⦋2⦌).op).app (op ⦋0⦌) s
  have side : ∀ (j : Fin 3) (a b : Fin 3),
      SimplexCategory.mkOfLe a (a ⊔ b) le_sup_left = SimplexCategory.δ (n := 1) j →
      edgeOf (X.cells 1) s a b =
        (edgeLevelMap X).app (op ⦋0⦌) ((X.zeroSlice.δ j).app (op ⦋0⦌) t) := by
    intro j a b hj
    rw [edgeOf, hj]
    let c : (consFunctor 2).obj (⦋1⦌, zeroIndex 2) ⟶ (consFunctor 2).obj (⦋2⦌, zeroIndex 2) :=
      (Prod.sectL SimplexCategory (zeroIndex 2) ⋙ consFunctor 2).map (SimplexCategory.δ (n := 1) j)
    refine Eq.trans ?_ ((congrArg (fun θ => θ.app (op ⦋0⦌) s)
      (X.map_comp ((columnIndex.inv.app ⦋2⦌).op ≫ c.op) (columnIndex.hom.app ⦋1⦌).op)).trans
      (congrArg (fun θ => (X.map (columnIndex.hom.app ⦋1⦌).op).app (op ⦋0⦌) (θ.app (op ⦋0⦌) s))
        (X.map_comp (columnIndex.inv.app ⦋2⦌).op c.op)))
    refine congrArg (fun θ : edgeIndex ⟶ (cellIndexFunctor 1 3).obj (⦋2⦌, ⦋0⦌) =>
      (X.map θ.op).app (op ⦋0⦌) s) ?_
    exact hom_three_ext ((Category.comp_id _).trans (Category.id_comp _)).symm
      (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _) (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _)
  have inj : Function.Injective (SSet.mapπ₀ (edgeLevelMap X)) :=
    (isWeakEquivalence_of_isIso (X.map (columnIndex.hom.app ⦋1⦌).op)).bijective_mapπ₀.1
  have lift : ∀ {x y : X.Obj} (f : hoCat.mk x ⟶ hoCat.mk y) (j a b : Fin 3),
      SimplexCategory.mkOfLe a (a ⊔ b) le_sup_left = SimplexCategory.δ (n := 1) j →
      edgeClassOf P.complete f = SSet.π₀.mk (edgeOf (X.cells 1) s a b) →
        arrowClass P.complete f = SSet.π₀.mk ((X.zeroSlice.δ j).app (op ⦋0⦌) t) :=
    fun f j a b hj hf => inj (hf.trans ((congrArg SSet.π₀.mk (side j a b hj)).trans
      (SSet.mapπ₀_mk _ _).symm))
  obtain ⟨w, hw⟩ := exists_comp_arrowClass P.complete (oneClass P M) (oneClass P N) t
    (lift _ 2 0 1 (by decide) hMs) (lift _ 0 1 2 (by decide) hNs)
  obtain ⟨R, hR⟩ := exists_oneClass_eq P w.hom
  have : IsIso (oneClass P R) := hR ▸ inferInstance
  have := isSemisimple_of_isIso_oneClass P hD.separable hD'.separable R
  obtain ⟨Q, ⟨c⟩⟩ := FinBimodCat.exists_composite R N
  obtain ⟨Q', ⟨c'⟩⟩ := FinBimodCat.exists_composite M Q
  have := Separable.isSemisimple_composite hD'.separable c
  refine ⟨C, E, Q', hC, hE, Separable.isSemisimple_composite hD.separable c', ?_⟩
  rw [labelEdge, oneClass_comp P c', oneClass_comp P c, hR, edgeClassOf, hw, SSet.mapπ₀_mk]
  exact congrArg SSet.π₀.mk (side 1 0 2 (by decide)).symm

/-- The classes over `⟨0⟩` are in the set. -/
theorem unit_mem_separableEdges (t : levelPoint ((A.obj (0 : ℕ)).cells 1) 1) :
    SSet.π₀.mk (mapPoint (cellsMap 1 (A.map (SegalGamma.unitHom (1 : ℕ)))) t) ∈
      separableEdges P := by
  obtain ⟨-, e, he⟩ := P.obj_vect
  have ht : SSet.π₀.mk t =
      SSet.π₀.mk (((A.obj (0 : ℕ)).map (toZero edgeIndex).op).app (op ⦋0⦌) e) :=
    π₀_mk_eq_of_forall_segalMorphism P.monoidal.1 fun β => β.elim0
  have hx := (isEquivalentObj_iff_of_isCompleteNFoldSegal P.complete _ _).1 he
  refine (congrArg (· ∈ separableEdges P) ?_).mp
    (idClass_mem_separableEdges P (isSplitSeparable_vect (k := k)))
  refine ((congrArg idClass hx.symm).trans (SSet.mapπ₀_mk _ _)).trans ?_
  refine Eq.trans ?_ (((SSet.mapπ₀_mk _ _).symm.trans (congrArg
    (SSet.mapπ₀ ((A.map (SegalGamma.unitHom (1 : ℕ))).app (op edgeIndex))) ht.symm)).trans
    (SSet.mapπ₀_mk _ _))
  exact congrArg SSet.π₀.mk (congrArg (fun θ => θ.app (op ⦋0⦌) e)
    ((A.map (SegalGamma.unitHom (1 : ℕ))).naturality (toZero edgeIndex).op)).symm

/-- A 1-morphism over `⟨2⟩` with components in the set folds to a member. -/
theorem fold_mem_separableEdges (t : levelPoint ((A.obj (2 : ℕ)).cells 1) 1)
    (h₀ : SSet.π₀.mk (mapPoint (cellsMap 1 (A.map (SegalGamma.segalMorphism 2 0))) t) ∈
      separableEdges P)
    (h₁ : SSet.π₀.mk (mapPoint (cellsMap 1 (A.map (SegalGamma.segalMorphism 2 1))) t) ∈
      separableEdges P) :
    SSet.π₀.mk (mapPoint (cellsMap 1 (A.map gammaFold)) t) ∈ separableEdges P := by
  obtain ⟨C, D, M, hC, hD, hM, hMt⟩ := h₀
  obtain ⟨C', D', N, hC', hD', hN, hNt⟩ := h₁
  have := hC.separable.2.1.toIsSemisimple
  have := hD.separable.2.1.toIsSemisimple
  have := hC'.separable.2.1.toIsSemisimple
  have := hD'.separable.2.1.toIsSemisimple
  obtain ⟨E, ⟨TA⟩⟩ := FinTensorCat.exists_product_of_isSemisimple (C := C) (D := C')
  obtain ⟨F, ⟨TB⟩⟩ := FinTensorCat.exists_product_of_isSemisimple (C := D) (D := D')
  obtain ⟨Q, ⟨e⟩⟩ := FinBimodCat.exists_externalProduct M N TA TB
  obtain ⟨p, a, b, c, hS, -⟩ := P.symmetry.2
  obtain ⟨u, hu₀, hu₁, hu₂⟩ := @hS ⟨C, C', E, TA⟩ ⟨D, D', F, TB⟩ ⟨M, N, Q, e⟩
  have hA₂ := P.monoidal.2 (2 : ℕ)
  have image : ∀ {g : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)} {x y : (A.obj (1 : ℕ)).Obj}
      (i : (hoCat.map (A.map g)).obj (hoCat.mk (p ⟨C, C', E, TA⟩).as) ≅ hoCat.mk x)
      (j : (hoCat.map (A.map g)).obj (hoCat.mk (p ⟨D, D', F, TB⟩).as) ≅ hoCat.mk y)
      (f : hoCat.mk x ⟶ hoCat.mk y),
      (hoCat.map (A.map g)).map u ≫ j.hom = i.hom ≫ f →
        SSet.mapπ₀ ((A.map g).app (op edgeIndex)) (edgeClassOf hA₂ u) =
          edgeClassOf P.complete f := by
    intro g x y i j f h
    refine (edgeClassOf_map hA₂ P.complete (A.map g) u).symm.trans ?_
    refine (@edgeClassOf_comp_right _ P.complete _ _ _ _ j.hom (Iso.isIso_hom j)).symm.trans ?_
    exact (congrArg (edgeClassOf P.complete) h).trans
      (@edgeClassOf_comp_left _ P.complete _ _ _ i.hom (Iso.isIso_hom i) _)
  have ht : edgeClassOf hA₂ u = SSet.π₀.mk t := by
    obtain ⟨z, hz⟩ := SSet.π₀.mk_surjective (edgeClassOf hA₂ u)
    have im : ∀ g : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ),
        SSet.mapπ₀ ((A.map g).app (op edgeIndex)) (edgeClassOf hA₂ u) =
          SSet.π₀.mk (((A.map g).app (op edgeIndex)).app (op ⦋0⦌) z) := fun g => by
      rw [← hz, SSet.mapπ₀_mk]
    refine hz.symm.trans (π₀_mk_eq_of_forall_segalMorphism P.monoidal.1 fun β => ?_)
    fin_cases β
    · exact ((im _).symm.trans (image (a _) (a _) _ hu₀)).trans hMt
    · exact ((im _).symm.trans (image (b _) (b _) _ hu₁)).trans hNt
  refine ⟨E, F, Q, ⟨Separable.isSeparable_product TA hC.separable hC'.separable,
      exists_eq_smul_id_product TA hC.scalar hC'.scalar⟩,
    ⟨Separable.isSeparable_product TB hD.separable hD'.separable,
      exists_eq_smul_id_product TB hD.scalar hD'.scalar⟩,
    e.isDeligneTensorProduct.isSemisimple, ?_⟩
  rw [show gammaFold = foldMorphism from SegalGamma.hom_ext (by decide)]
  exact (image (c _) (c _) _ hu₂).symm.trans ((congrArg _ ht).trans (SSet.mapπ₀_mk _ _))

/-- The classes of semisimple bimodule categories between separable tensor categories form a
closed set. -/
theorem isClosedEdges_separableEdges : IsClosedEdges (separableEdges P) where
  ident := by
    rintro _ ⟨C, D, M, hC, hD, -, rfl⟩ i
    have h : endClass i (labelEdge P M) = SSet.π₀.mk (P.obj (![C, D] i)) :=
      (endVertex_edgeClassOf P.complete (oneClass P M) i).trans
        (congrArg SSet.π₀.mk (by fin_cases i <;> rfl))
    rw [h]
    fin_cases i
    · exact idClass_mem_separableEdges P hC
    · exact idClass_mem_separableEdges P hD
  comp := comp_mem_separableEdges P
  unit := unit_mem_separableEdges P
  fold := fold_mem_separableEdges P

end FusionFieldTheory.Dualizable
