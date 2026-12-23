import Canon.AlgebraicGeometry.RanSpace.FactorizationCategory.Lax
import Canon.Lemmas.InfinityCat.CommutativeModules.ForgetOperadMap
import Canon.Lemmas.InfinityCat.PrLTensor.AlgebraSegal
import Canon.Lemmas.InfinityCat.PrLTensor.MappingObjects
import Canon.Lemmas.InfinityCat.TransportTensor

/-!
# External products in lax factorization categories

The objects of a lax factorization category over a family of finite sets are the families of objects
over its members.  So the functor of the morphism that joins two disjoint sets is defined on the
pairs of objects.

## Main results

* `ComplementaryLemmas.LaxFactorizationCategory.isEquivalence_members`
* `ComplementaryLemmas.LaxFactorizationCategory.exists_isExternalProduct`
* `ComplementaryLemmas.LaxFactorizationCategory.areNaturallyEquivalent_of_pairs`
* `ComplementaryLemmas.LaxFactorizationCategory.IsExternalProduct.areNaturallyEquivalent`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat Limits

noncomputable section

namespace ComplementaryLemmas

/-- A joint equivalence to a family of two members is one to a product. -/
theorem isEquivalence_lift_of_two {X : SSet.{u}} {Z : Fin 2 → SSet.{u}} (F : ∀ i, X ⟶ Z i)
    (h : IsEquivalence (Pi.lift F)) : IsEquivalence (lift (F 0) (F 1)) := by
  let e : ∏ᶜ Z ⟶ Z 0 ⊗ Z 1 := lift (Pi.π Z 0) (Pi.π Z 1)
  have : IsIso e := ⟨Pi.lift fun i => match i with
      | 0 => fst _ _
      | 1 => snd _ _,
    Pi.hom_ext _ _ (Fin.forall_fin_two.2 ⟨by simp [e], by simp [e]⟩),
    CartesianMonoidalCategory.hom_ext _ _ (by simp [e]) (by simp [e])⟩
  have he : Pi.lift F ≫ e = lift (F 0) (F 1) := by simp [e]
  obtain ⟨-, _, -⟩ := id h
  exact he ▸ h.comp (isEquivalence_of_isIso e)

namespace LaxFactorizationCategory

variable {P : Type u} {V : PresentableBase.{w, u}} (C : LaxFactorizationCategory P V)

theorem toPresentable_proj : C.toPresentable ≫ PrLTensor.proj =
    SSet.uliftFunctor.{u + 1, u}.map (PointFamily.toNFin P) ≫ NFin.ofULift := by
  rw [← C.toMap_proj]
  have := PrLTensor.innerFibration_proj.{w, u}
  exact (Category.assoc _ _ _).trans
    (congrArg (C.toMap ≫ ·) (commutativeModulesOver.isOperadMap_forget PrLTensor.proj V).1)

/-- The projections of a family to its members are projections among presentable
infinity-categories. -/
theorem isCoCartesianEdge_toPresentable (e : (nerve (PointFamily P)) _⦋1⦌)
    (he : PointFamily.IsUnionEdge e) (hi : NFin.IsInertEdge ((PointFamily.toNFin P).app _ e)) :
    IsCoCartesianEdge PrLTensor.proj.{w, u} (C.toPresentable.app _ ⟨e⟩) := by
  have := PrLTensor.innerFibration_proj.{w, u}
  have h : NFin.IsInertEdge
      ((commutativeModulesOver.proj PrLTensor.proj V).app _ (C.toMap.app _ ⟨e⟩)) :=
    (congrArg NFin.IsInertEdge (ConcreteCategory.congr_hom (congr_app C.toMap_proj _) _)).mpr hi
  exact ((commutativeModulesOver.isOperadMap_forget PrLTensor.proj V).2 (C.toMap.app _ ⟨e⟩)
    ⟨h, C.isCoCartesianEdge_of_isInert _ he hi⟩).2

/-- **The objects over a family are the families of objects over its members.** -/
theorem isEquivalence_members (S : PointFamily P)
    {F : ∀ i, (fibre C.proj S.pt : SSet.{u}) ⟶
      fibre C.proj (PointFamily.single (S.set i)).pt}
    (hF : ∀ i, IsAssociatedFunctor C.proj (PointFamily.edge (S.member i)) (F i)) :
    IsEquivalence (Pi.lift F) := by
  have hp : ∀ {d} (x : (SSet.uliftFunctor.{u + 1, u}.obj (nerve (PointFamily P))).obj d),
      PrLTensor.proj.{w, u}.app _ (C.toPresentable.app _ x) =
        (SSet.uliftFunctor.{u + 1, u}.map (PointFamily.toNFin P) ≫ NFin.ofULift).app _ x := by
    intro _ x
    rw [← C.toPresentable_proj]
    rfl
  refine isEquivalence_pi_lift_of_functor C.diagram _ ?_ hF
  refine PrLTensor.isEquivalence_pi_functor_of_rho (Equiv.refl (Fin S.card)) (m := S.card)
    ((hp _).trans (ComposableArrows.ext₀ rfl))
    (fun i => (Ulift.edgeUp (PointFamily.edge (S.member i))).map C.toPresentable) (fun i => ?_)
    fun i => (hp _).trans (ComposableArrows.ext₁ rfl rfl
      ((Category.comp_id _).symm.trans (Category.id_comp _).symm))
  refine C.isCoCartesianEdge_toPresentable (PointFamily.edge (S.member i)).edge
    (S.isUnion_member i) ?_
  rw [S.toNFin_member i]
  exact fun j => ⟨i, (FurtherTheory.PrLAlgebra.keep_eq_some_iff i i j).2 rfl,
    fun l hl => (FurtherTheory.PrLAlgebra.keep_eq_some_iff i l j).1 hl⟩

/-- Every set has a unit object. -/
theorem exists_isUnitObject (S : Finset P) : ∃ x : (C.obj S).obj _⦋0⦌, C.IsUnitObject x := by
  have hC := C.isCoCartesianFibration_proj
  obtain ⟨H, hH⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hC
    (PointFamily.edge (PointFamily.create S))
  obtain ⟨-, -, G, -, -⟩ := C.isEquivalence_members (PointFamily.nil P) (F := fun i => Fin.elim0 i)
    fun i => Fin.elim0 i
  let z : (∏ᶜ fun i => (fibre C.proj (PointFamily.single ((PointFamily.nil P).set i)).pt :
    SSet.{u})) _⦋0⦌ := SSet.yonedaEquiv (Pi.lift fun i => Fin.elim0 i)
  exact ⟨_, H, G.app _ z, hH, rfl⟩

variable [DecidableEq P] {S T : Finset P} (h : Disjoint S T)

/-- Disjoint sets have an external product. -/
theorem exists_isExternalProduct : ∃ M, C.IsExternalProduct h M := by
  have hC := C.isCoCartesianFibration_proj
  choose F hF using fun i => IsAssociatedFunctor.exists_of_isCoCartesianFibration hC
    (PointFamily.edge ((PointFamily.pair S T).member i))
  obtain ⟨H, hH⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hC
    (PointFamily.edge (PointFamily.union h))
  obtain ⟨-, -, G, hG, -⟩ := isEquivalence_lift_of_two F (C.isEquivalence_members _ hF)
  refine ⟨G ≫ H, fun F₀ F₁ H' h₀ h₁ hH' => ?_⟩
  have hFG : AreNaturallyEquivalent (lift F₀ F₁) (lift (F (0 : Fin 2)) (F (1 : Fin 2))) :=
    (h₀.areNaturallyEquivalent hC rfl (hF (0 : Fin 2))).prod_lift
      (h₁.areNaturallyEquivalent hC rfl (hF (1 : Fin 2)))
  exact (hFG.comp_right (G ≫ H)).trans
    ((hG.comp_right H).symm.trans (hH.areNaturallyEquivalent hC rfl hH'))

omit [DecidableEq P] in
variable {C} in
/-- Functors on `C_S × C_T` are naturally equivalent if they are so on the pairs of objects. -/
theorem areNaturallyEquivalent_of_pairs {X : SSet.{u}} [Quasicategory X]
    {F : (fibre C.proj (PointFamily.pair S T).pt : SSet.{u}) ⟶ (C.obj S).obj}
    {G : (fibre C.proj (PointFamily.pair S T).pt : SSet.{u}) ⟶ (C.obj T).obj}
    (hF : IsAssociatedFunctor C.proj
      (PointFamily.edge ((PointFamily.pair S T).member (0 : Fin 2))) F)
    (hG : IsAssociatedFunctor C.proj
      (PointFamily.edge ((PointFamily.pair S T).member (1 : Fin 2))) G)
    {M N : (C.obj S).obj ⊗ (C.obj T).obj ⟶ X}
    (h : AreNaturallyEquivalent (lift F G ≫ M) (lift F G ≫ N)) : AreNaturallyEquivalent M N := by
  have hC := C.isCoCartesianFibration_proj
  choose F' hF' using fun i => IsAssociatedFunctor.exists_of_isCoCartesianFibration hC
    (PointFamily.edge ((PointFamily.pair S T).member i))
  have hFG : AreNaturallyEquivalent (lift F G) (lift (F' (0 : Fin 2)) (F' (1 : Fin 2))) :=
    (hF.areNaturallyEquivalent hC rfl (hF' (0 : Fin 2))).prod_lift
      (hG.areNaturallyEquivalent hC rfl (hF' (1 : Fin 2)))
  exact (isEquivalence_lift_of_two F' (C.isEquivalence_members _ hF')).cancel_left
    ((hFG.comp_right M).symm.trans (h.trans (hFG.comp_right N)))

/-- **External products are unique** up to a natural equivalence. -/
theorem IsExternalProduct.areNaturallyEquivalent {C : LaxFactorizationCategory P V}
    {M N : (C.obj S).obj ⊗ (C.obj T).obj ⟶ (C.obj (S ∪ T)).obj} (hM : C.IsExternalProduct h M)
    (hN : C.IsExternalProduct h N) : AreNaturallyEquivalent M N := by
  have hC := C.isCoCartesianFibration_proj
  have : Quasicategory (C.obj (S ∪ T)).obj := (C.obj (S ∪ T)).property
  obtain ⟨F, hF⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hC
    (PointFamily.edge ((PointFamily.pair S T).member (0 : Fin 2)))
  obtain ⟨G, hG⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hC
    (PointFamily.edge ((PointFamily.pair S T).member (1 : Fin 2)))
  obtain ⟨H, hH⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hC
    (PointFamily.edge (PointFamily.union h))
  exact areNaturallyEquivalent_of_pairs hF hG ((hM F G H hF hG hH).trans (hN F G H hF hG hH).symm)

end LaxFactorizationCategory

end ComplementaryLemmas

end
