import Canon.Bridge.Proofs.CraneYetter.DouglasReutter.Labels
import Canon.Bridge.Proofs.CraneYetter.DouglasReutter.TenJ
import Canon.Bridge.Proofs.CraneYetter.Manifold
import Canon.DouglasReutter.Invariant
import Canon.Lemmas.CraneYetter.Balance
import Canon.Other.Proofs.Lemmas.StateSum.DouglasReutter

/-!
# The state sum of Douglas and Reutter of a delooping

For a prefusion 2-category that deloops a ribbon fusion category, the states of a triangulation
are labellings of its triangles with simple objects, the spaces of associator vectors are spaces
of morphisms of the category, paired by the trace, and the 10j symbols are those of the category.
So the state sum of Douglas and Reutter is the state sum of the ribbon category in the form of
`Canon.StateSum.douglasReutterSum`.

## Main results

* `DouglasReutter.Delooping.action_eq_tenJAction`: the actions of the canonical associated states.
* `DouglasReutter.Delooping.stateSum_eq_douglasReutterSum`: the state sums.
-/

universe w' w v u v₁ u₁ i u₂

namespace DouglasReutter.Delooping

open CategoryTheory Bicategory SemistrictMonoidal MonoidalOpposite MonoidalCategory
  PreAbstractSimplicialComplex
open CraneYetter.Bridge (combinatorialFourManifold triangleEquiv tetrahedronEquiv fourSimplexEquiv
  edgeEquiv simplexEquiv vertex_simplexEquiv)

variable {k : Type w'} [Field k] [IsAlgClosed k] {C : Type u₁} [Category.{v₁} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [BraidedCategory C] [Canon.RibbonCategory C]
  [Canon.IsFiniteSemisimpleSpherical k C] [TensorCat.IsFusion k C] {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : ∀ X : C, (Canon.RibbonCategory.twist X).hom = θ.hom.app X)
  {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, Linear k (a ⟶ b)] [Subsingleton B] {M : SemistrictMonoidal B}
  (h : M.IsPrefusion k) {P : M.PlanarPivotal} (S : Pivotal P) {F : C ⥤ EndUnit M}
  [hFb : @Functor.Braided C _ _ _ (EndUnit M) _ _ M.toGrayMonoid.endUnitBraided F]
  [F.IsEquivalence]
  (hi : ∀ A, ∃ h : _ = _, S.coev A = eqToHom h) (he : ∀ A, ∃ h : _ = _, S.ev A = eqToHom h)
  (hC : ∀ A, ∃ h : _ = _, (S.cuspC A).hom = eqToHom h)
  (hD : ∀ A, ∃ h : _ = _, (S.cuspD A).hom = eqToHom h)
  (hadd : ∀ {X Y : C} (α β : X ⟶ Y),
    ((F.map (α + β)).unmop : (F.obj X).unmop ⟶ (F.obj Y).unmop) =
      (F.map α).unmop + (F.map β).unmop)
  (hsmul : ∀ {X Y : C} (r : k) (α : X ⟶ Y),
    ((F.map (r • α)).unmop : (F.obj X).unmop ⟶ (F.obj Y).unmop) = r • (F.map α).unmop)
  (hτ : ∀ X : C, ∃ τ : leftMate M S.dualObj S.coev S.ev S.dualObj_dualObj
        ((F.obj X).unmop : M.tensorUnit ⟶ M.tensorUnit) ⟶
      rightMate M S.dualObj S.coev S.ev ((F.obj X).unmop : M.tensorUnit ⟶ M.tensorUnit),
    IsRightOverTwist M S.dualObj S.coev S.ev S.dualObj_dualObj P S.cuspC S.cuspD
        ((F.obj X).unmop : M.tensorUnit ⟶ M.tensorUnit) τ ∧
      HEq τ (F.map (θ.hom.app X)).unmop)
  {X : Type u₂} [TopologicalSpace X] {T : TriangulationB X}
  (hT : Canon.SimplicialComplex.IsCombinatorialFourManifold T.complex) (oT : T.Orientation 4)
  {ι : Type i} (J : ι → C)

include hθ hi he hC hD hadd hsmul hτ

open Classical in
/-- The action of the canonical associated state of a state whose triangles carry images of
members of a family is the 10j action of the labelling. -/
theorem action_eq_tenJAction {Γ : State M T.complex.toPreAbstractSimplicialComplex}
    (f : T.complex.toPreAbstractSimplicialComplex.OrdTriangle → ι) {Y : ι → EndUnit M}
    (e : ∀ a, F.obj (J a) ≅ Y a)
    (hY : ∀ t, HEq (Γ.hom t) ((Y (f t)).unmop : M.tensorUnit ⟶ M.tensorUnit)) :
    Γ.action h S oT (fun κ i => Γ.posBasis h κ i)
        (fun κ => Γ.dualFamily h S κ (Γ.posBasis h κ)) =
      Canon.StateSum.tenJAction k J (combinatorialFourManifold T hT oT)
        (fun σ => f (triangleEquiv σ)) := by
  let _ : BraidedCategory (EndUnit M) := M.toGrayMonoid.endUnitBraided
  have hp : ∀ κ, ∃ φ : (J (f κ.face1) ⊗ J (f κ.face3) ⟶ J (f κ.face2) ⊗ J (f κ.face0)) ≃ₗ[k]
      Γ.AssocSpace true κ, ∀ x, CellEq (φ x : (Γ.assocLabels κ).1 ⟶ (Γ.assocLabels κ).2)
        ((tensorImageIso F (e (f κ.face1)) (e (f κ.face3))).inv ≫ F.map x ≫
          (tensorImageIso F (e (f κ.face2)) (e (f κ.face0))).hom).unmop := fun κ =>
    exists_homLinearEquiv F hadd hsmul _ _ (assocLeft_heq (hY κ.face3) (hY κ.face1))
      (assocRight_heq (hY κ.face0) (hY κ.face2))
  have hm : ∀ κ, ∃ ψ : (J (f κ.face2) ⊗ J (f κ.face0) ⟶ J (f κ.face1) ⊗ J (f κ.face3)) ≃ₗ[k]
      Γ.AssocSpace false κ, ∀ x, CellEq (ψ x : (Γ.assocLabels κ).2 ⟶ (Γ.assocLabels κ).1)
        ((tensorImageIso F (e (f κ.face2)) (e (f κ.face0))).inv ≫ F.map x ≫
          (tensorImageIso F (e (f κ.face1)) (e (f κ.face3))).hom).unmop := fun κ =>
    exists_homLinearEquiv F hadd hsmul _ _ (assocRight_heq (hY κ.face0) (hY κ.face2))
      (assocLeft_heq (hY κ.face3) (hY κ.face1))
  choose φ hφ using hp
  choose ψ hψ using hm
  have hpair : ∀ κ x y, Γ.pairing h S κ (ψ κ y) (φ κ x) =
      Canon.StateSum.homTracePairing k _ _ x y := fun κ x y =>
    endUnitEquiv_backTrace_catTrace h S hθ hi he hC hD hsmul hτ
      (tensorImageIso F (e (f κ.face1)) (e (f κ.face3))) (x ≫ y)
      ((CellEq.comp (hφ κ x) (hψ κ y)).trans (CellEq.of_eq (congrArg Quiver.Hom.unmop
        (show (_ ≫ F.map x ≫ _) ≫ (_ ≫ F.map y ≫ _) = _ by
          simp only [Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc]))))
  let b := fun κ => (Γ.posBasis h κ).map (φ κ).symm
  have hbd : ∀ κ i, (ψ κ).symm (Γ.dualFamily h S κ (Γ.posBasis h κ) i) =
      Canon.pairingDualBasis (Canon.StateSum.homTracePairing k _ _)
        (Canon.StateSum.homTracePairing_flip_bijective k _ _) (b κ) i := fun κ i => by
    refine Canon.eq_pairingDualBasis _ _ _ _ _ fun j => ?_
    rw [← hpair, Module.Basis.map_apply, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
    exact (Γ.pairing_dualFamily h S κ _ i j).trans (if_congr eq_comm rfl rfl)
  have hb : ∀ κ i, φ κ (b κ i) = Γ.posBasis h κ i := fun κ i => by
    rw [Module.Basis.map_apply, LinearEquiv.apply_symm_apply]
  have hd : ∀ κ i, ψ κ (Canon.pairingDualBasis (Canon.StateSum.homTracePairing k _ _)
      (Canon.StateSum.homTracePairing_flip_bijective k _ _) (b κ) i) =
        Γ.dualFamily h S κ (Γ.posBasis h κ) i := fun κ i => by
    rw [← hbd, LinearEquiv.apply_symm_apply]
  set N := combinatorialFourManifold T hT oT
  set Γ' : N.Simplex 2 → ι := fun σ => f (triangleEquiv σ)
  rw [Canon.StateSum.tenJAction,
    show (fun (x : ∀ τ, Canon.StateSum.PosAssociatorSpace J N Γ' τ)
        (y : ∀ τ, Canon.StateSum.NegAssociatorSpace J N Γ' τ) =>
          ∏ μ, Canon.StateSum.tenJValue k J N Γ' x y μ) =
      fun x y => Canon.StateSum.tenJMultilinear k Γ' x y from rfl,
    Canon.pairingContraction_eq_sum (κ := fun τ : N.Simplex 3 =>
        Fin (Module.finrank k (Γ.AssocSpace true (tetrahedronEquiv τ)))) _ _
      (Canon.StateSum.tenJMultilinear k Γ') fun τ => b (tetrahedronEquiv τ)]
  rw [State.action_eq_finsum_ite]
  rw [finsum_eq_of_bijective _ (Equiv.bijective (Equiv.piCongrLeft'
    (fun κ => Fin (Module.finrank k (Γ.AssocSpace true κ))) tetrahedronEquiv.symm))
    (g := fun c => Canon.StateSum.tenJMultilinear k Γ'
      (fun τ => b (tetrahedronEquiv τ) (c τ))
      (fun τ => Canon.pairingDualBasis _ (Canon.StateSum.homTracePairing_flip_bijective k _ _)
        (b (tetrahedronEquiv τ)) (c τ))), finsum_eq_sum_of_fintype]
  · exact Finset.sum_congr
      (Finset.ext fun _ => iff_of_true (Finset.mem_univ _) (Finset.mem_univ _)) fun _ _ => rfl
  intro c
  rw [← finprod_comp_equiv fourSimplexEquiv, finprod_eq_prod_of_fintype]
  refine Finset.prod_congr rfl fun η _ => ?_
  set ξ := fourSimplexEquiv η
  have hv : ∀ i, (simplexEquiv T 4 η).vertex i = ξ.toFun i := fun i => by
    rw [vertex_simplexEquiv]
    fin_cases i <;> rfl
  have hcp : ∀ κ, CellEq (Γ.posBasis h κ (c κ) : (Γ.assocLabels κ).1 ⟶ (Γ.assocLabels κ).2)
      ((tensorImageIso F (e (f κ.face1)) (e (f κ.face3))).inv ≫ F.map (b κ (c κ)) ≫
        (tensorImageIso F (e (f κ.face2)) (e (f κ.face0))).hom).unmop := fun κ =>
    hb κ (c κ) ▸ hφ κ _
  have hcm : ∀ κ, CellEq (Γ.dualFamily h S κ (Γ.posBasis h κ) (c κ) :
        (Γ.assocLabels κ).2 ⟶ (Γ.assocLabels κ).1)
      ((tensorImageIso F (e (f κ.face2)) (e (f κ.face0))).inv ≫
        F.map (Canon.pairingDualBasis (Canon.StateSum.homTracePairing k _ _)
          (Canon.StateSum.homTracePairing_flip_bijective k _ _) (b κ) (c κ)) ≫
        (tensorImageIso F (e (f κ.face1)) (e (f κ.face3))).hom).unmop := fun κ =>
    hd κ (c κ) ▸ hψ κ _
  have hP : (∃ s : T.Simplex 4, (∀ i, s.vertex i = ξ.toFun i) ∧ oT.sign s = 1) ↔
      oT.sign (simplexEquiv T 4 η) = 1 :=
    ⟨fun ⟨s, hs, hs'⟩ =>
      CraneYetter.simplex_eq_of_vertex_eq (fun i => (hs i).trans (hv i).symm) ▸ hs',
    fun hs => ⟨_, hv, hs⟩⟩
  unfold Canon.StateSum.tenJValue
  by_cases hs : N.sign η = 1
  · refine (if_pos (hP.2 hs)).trans (Eq.trans ?_ (if_pos hs).symm)
    exact tenJ_true_eq h S hθ hi he hC hD hsmul hτ Γ (fun t => J (f t)) hY (fun t => e (f t)) ξ
      (hcp ξ.face4) (hcp ξ.face2) (hcp ξ.face0) (hcm ξ.face3) (hcm ξ.face1)
  · refine (if_neg fun h' => hs (hP.1 h')).trans (Eq.trans ?_ (if_neg hs).symm)
    exact tenJ_false_eq h S hθ hi he hC hD hsmul hτ Γ (fun t => J (f t)) hY (fun t => e (f t)) ξ
      (hcp ξ.face1) (hcp ξ.face3) (hcm ξ.face0) (hcm ξ.face2) (hcm ξ.face4)

variable [Fintype ι] [CharZero k]

open Classical in
/-- The state sum of Douglas and Reutter of a delooping is the state sum of the ribbon category
in representatives of its simple objects. -/
theorem stateSum_eq_douglasReutterSum (hr : TensorCat.IsRibbon θ)
    (hs : ∀ a, Simple (J a)) (hinj : ∀ a b, Nonempty (J a ≅ J b) → a = b)
    (hsurj : ∀ W : C, Simple W → ∃ a, Nonempty (W ≅ J a))
    (hdim : Canon.StateSum.familyDimension k J = TensorCat.premodularDimAux k θ)
    (hS : S.IsSpherical)
    (hT' : ∀ t : T.Simplex 3, Nat.card {s : T.Simplex 4 // t.1 ⊆ s.1} ≤ 2) (Ω : Skeleton M) :
    stateSum h S hS hT' Ω oT =
      Canon.StateSum.douglasReutterSum k J (combinatorialFourManifold T hT oT) := by
  obtain ⟨Y, Φ, hY, hΦ, hΦY⟩ := exists_labels h Ω F hs hinj hsurj
    T.complex.toPreAbstractSimplicialComplex
  unfold stateSum stateSumWith Canon.StateSum.douglasReutterSum
  let q := Equiv.arrowCongr (triangleEquiv (T := T)) (Equiv.refl ι)
  rw [Fintype.sum_unique, ← finsum_eq_of_bijective (fun l => Φ (q l)) (hΦ.comp q.bijective)
    (fun _ => rfl), finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [action_eq_tenJAction hθ h S hi he hC hD hadd hsmul hτ hT oT J (q l)
    (fun a => (hY a).some) (hΦY (q l))]
  refine congrArg₂ (· * ·) ?_ (congrArg _ (funext fun σ => ?_))
  · simp only [Canon.StateSum.stateFactor,
      dim_eq_inv_premodularDimAux h S hi he hC hD hsmul hτ hr,
      simpleDim_eq_premodularDimAux h S hi he hC hD hsmul hτ hr,
      dim_eq_ribbonScalarDim h S hi he hC hD hsmul hτ (hY (q l _)).some (hΦY (q l) _),
      ← CraneYetter.Bridge.qdim_eq_ribbonScalarDim (k := k) hθ, hdim]
    rw [← finprod_comp_equiv edgeEquiv, finprod_eq_prod_of_fintype,
      ← finprod_comp_equiv triangleEquiv, finprod_eq_prod_of_fintype]
    simp only [show ∀ A : Unit, Canon.qdim k (C := C)
      (letI := Canon.deloopingTwoCategory C; (𝟙 A : A ⟶ A)) = 1 from fun _ =>
        Canon.qdim_tensorUnit]
    simp [q, Canon.StateSum.card_simplex_zero]
    rfl
  · exact congrArg l (triangleEquiv.symm_apply_apply σ)

end DouglasReutter.Delooping
