import Canon.Bridge.Proofs.CraneYetter.DouglasReutter.Transfer
import Canon.CategoryTheory.Bicategory.Semistrict.Prefusion
import Canon.Lemmas.Bicategory.SimpleClassCount
import Canon.Lemmas.CategoryTheory.Bicategory.SquaredNorm
import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.TensorCat.RibbonDual
import Canon.Lemmas.TensorCat.RibbonScalarDim
import Canon.TensorCat.Modular

/-!
# The dimensions of a delooping of a fusion category with a twist

In a prefusion 2-category that deloops a braided fusion category with a ribbon structure, the
trace of a 2-endomorphism is the trace in the category, so the dimension of a 1-morphism is that
of its object, the only object has dimension one, the squared norm of a simple 1-morphism is the
square of its dimension, and the dimension of the 2-category is the inverse of the dimension of
the category.

## Main results

* `DouglasReutter.endUnitEquiv_backTrace`, `DouglasReutter.dim_eq_ribbonScalarDim`: traces and
  dimensions of 1-morphisms.
* `DouglasReutter.squaredNorm_eq_sq`, `DouglasReutter.homDim_eq_premodularDimAux`: squared norms.
* `DouglasReutter.simpleDim_eq_premodularDimAux`, `DouglasReutter.dim_eq_inv_premodularDimAux`:
  the factors of an edge and of a vertex in the state sum.
-/

universe w' w v u v₁ u₁

namespace DouglasReutter

open CategoryTheory Bicategory SemistrictMonoidal MonoidalOpposite MonoidalCategory

variable {k : Type w'} [Field k] [IsAlgClosed k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [TensorCat.IsFusion k C] {θ : 𝟭 C ≅ 𝟭 C}
  {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, Linear k (a ⟶ b)] [Subsingleton B] {M : SemistrictMonoidal B}
  (h : M.IsPrefusion k) {P : M.PlanarPivotal} (S : Pivotal P)
  {F : C ⥤ EndUnit M}
  [hFb : @Functor.Braided C _ _ _ (EndUnit M) _ _ M.toGrayMonoid.endUnitBraided F]
  (hi : ∀ A, ∃ h : _ = _, S.coev A = eqToHom h) (he : ∀ A, ∃ h : _ = _, S.ev A = eqToHom h)
  (hC : ∀ A, ∃ h : _ = _, (S.cuspC A).hom = eqToHom h)
  (hD : ∀ A, ∃ h : _ = _, (S.cuspD A).hom = eqToHom h)
  (hsmul : ∀ {X Y : C} (r : k) (α : X ⟶ Y),
    ((F.map (r • α)).unmop : (F.obj X).unmop ⟶ (F.obj Y).unmop) = r • (F.map α).unmop)
  (hτ : ∀ X : C, ∃ τ : leftMate M S.dualObj S.coev S.ev S.dualObj_dualObj
        ((F.obj X).unmop : M.tensorUnit ⟶ M.tensorUnit) ⟶
      rightMate M S.dualObj S.coev S.ev ((F.obj X).unmop : M.tensorUnit ⟶ M.tensorUnit),
    IsRightOverTwist M S.dualObj S.coev S.ev S.dualObj_dualObj P S.cuspC S.cuspD
        ((F.obj X).unmop : M.tensorUnit ⟶ M.tensorUnit) τ ∧
      HEq τ (F.map (θ.hom.app X)).unmop)
  {W : C} {Y : EndUnit M} (e : F.obj W ≅ Y) {A X : B} {f : A ⟶ X}

include h hi he hC hD hsmul hτ

open Functor.LaxMonoidal Functor.OplaxMonoidal LoopTrace in
/-- The back trace of a 2-endomorphism, as a scalar, is the trace of the endomorphism of its
object. -/
theorem endUnitEquiv_backTrace {α : f ⟶ f} (g : W ⟶ W)
    (hg : CellEq α (e.inv ≫ F.map g ≫ e.hom).unmop) :
    h.endUnitEquiv (S.backTrace α) = TensorCat.endScalar k (TensorCat.ribbonTrace θ g) := by
  let _ : BraidedCategory (EndUnit M) := M.toGrayMonoid.endUnitBraided
  obtain ⟨c, hc⟩ := (TensorCat.IsFusion.unit_end (k := k) (C := C)).2
    (TensorCat.ribbonTrace θ g)
  rw [Algebra.algebraMap_eq_smul_one] at hc
  have h0 : (𝟙 (𝟙_ C) : End (𝟙_ C)) ≠ 0 := fun h0 => zero_ne_one (α := k)
    ((TensorCat.IsFusion.unit_end (k := k) (C := C)).1 (by
      rw [map_zero, map_one]; exact h0.symm))
  have key := cellEq_backTrace_map P S he (F := F) hi hC hD hτ (W' := (Wᘁ : C)) e g hg
  rw [closedTrace, ← TensorCat.ribbonTrace_eq_of_exactPairing θ W (Wᘁ : C) g, ← hc] at key
  have hu : (ε F ≫ F.map (c • (1 : End (𝟙_ C))) ≫ η F).unmop =
      c • 𝟙 (𝟙 M.tensorUnit) := by
    change (ε F).unmop ≫ (F.map (c • 𝟙 (𝟙_ C))).unmop ≫ (η F).unmop = _
    rw [hsmul, F.map_id, Linear.smul_comp, Linear.comp_smul]
    exact congrArg (c • ·) (congrArg Quiver.Hom.unmop
      (by simp : ε F ≫ 𝟙 _ ≫ η F = 𝟙 (𝟙_ (EndUnit M))))
  rw [(key.trans (CellEq.of_eq hu)).eq, ← hc, map_smul]
  exact (congrArg (c • ·) (map_one h.endUnitEquiv)).trans
    ((smul_eq_mul _ _).trans ((mul_one c).trans (TensorCat.endScalar_smul_id k h0 c).symm))

include e in
/-- The dimension of a 1-morphism is that of its object. -/
theorem dim_eq_ribbonScalarDim (hf : HEq f (Y.unmop : M.tensorUnit ⟶ M.tensorUnit)) :
    h.dim S f = TensorCat.ribbonScalarDim k θ W :=
  endUnitEquiv_backTrace h S hi he hC hD hsmul hτ e (𝟙 W)
    (((CellEq.id hf).trans (CellEq.of_eq (congrArg Quiver.Hom.unmop (by simp :
      𝟙 Y = e.inv ≫ F.map (𝟙 W) ≫ e.hom)))))

variable (hθ : TensorCat.IsRibbon θ)

include hθ

open Functor.LaxMonoidal in
/-- The only object has dimension one. -/
theorem objDim_eq_one (A : B) : h.objDim S A = 1 := by
  let _ : BraidedCategory (EndUnit M) := M.toGrayMonoid.endUnitBraided
  have hf : HEq (𝟙 A) ((𝟙_ (EndUnit M)).unmop : M.tensorUnit ⟶ M.tensorUnit) := by
    obtain rfl := Subsingleton.elim A M.tensorUnit
    exact HEq.rfl
  refine (dim_eq_ribbonScalarDim h S hi he hC hD hsmul hτ
    (Functor.Monoidal.εIso F).symm hf).trans (hθ.1.ribbonScalarDim_unit k fun h0 => ?_)
  exact zero_ne_one (α := k) ((TensorCat.IsFusion.unit_end (k := k) (C := C)).1 (by
    rw [map_zero, map_one]; exact h0.symm))

include e in
/-- The squared norm of a simple 1-morphism is the square of the dimension of its object. -/
theorem squaredNorm_eq_sq (hf : HEq f (Y.unmop : M.tensorUnit ⟶ M.tensorUnit)) [Simple f] :
    squaredNorm k f = TensorCat.ribbonScalarDim k θ W ^ 2 := by
  obtain rfl := Subsingleton.elim A M.tensorUnit
  obtain rfl := Subsingleton.elim X M.tensorUnit
  obtain rfl := eq_of_heq hf
  let _ : BraidedCategory (EndUnit M) := M.toGrayMonoid.endUnitBraided
  let f₀ : M.tensorUnit ⟶ M.tensorUnit := Y.unmop
  have := h.locallyLinear
  have := (h.isFiniteSemisimpleCategory M.tensorUnit M.tensorUnit).toIsSemisimpleCategory
  have : Module.Finite k (End f₀) :=
    (h.isFiniteSemisimpleCategory M.tensorUnit M.tensorUnit).finiteDimensional_hom _ _
  have hsc : ∀ φ : f₀ ⟶ f₀, ∃ c : k, φ = c • 𝟙 f₀ := fun φ => by
    obtain ⟨c, hc⟩ := (bijective_algebraMap_end_of_simple k f₀).2 φ
    exact ⟨c, hc.symm.trans (Algebra.algebraMap_eq_smul_one c)⟩
  have hloop : ∀ x : End (𝟙 M.tensorUnit), Bicategory.endScalar k x = h.endUnitEquiv x := by
    intro x
    obtain ⟨c, rfl⟩ := h.bijective_algebraMap.2 x
    rw [AlgEquiv.commutes, Algebra.algebraMap_eq_smul_one]
    refine (endScalar_smul_id k (fun h0 => ?_) c).trans (Algebra.algebraMap_self_apply c).symm
    exact zero_ne_one (α := k) (h.bijective_algebraMap.1 (by rw [map_zero, map_one]; exact h0.symm))
  let _ : ExactPairing (F.obj W) (F.obj (Wᘁ : C)) :=
    Functor.Monoidal.mapExactPairing F W (Wᘁ : C)
  let e' : F.obj (Wᘁ : C) ≅ endDual P Y :=
    rightDualIso (exactPairingCongrLeft e.symm) (endDualPairing P Y)
  have hs : squaredNorm k f₀ = h.dim S (P.dual f₀) * h.dim S f₀ := by
    rw [squaredNorm_eq_squaredNormWith k LocallyLinear.whiskerLeft_smul
      LocallyLinear.smul_whiskerRight (P.adj f₀) (P.adj (P.dual f₀))
      (eqToIso (P.dual_dual f₀).symm) hsc, squaredNormWith, hloop, hloop]
    refine congrArg₂ (· * ·) (congrArg h.endUnitEquiv ?_) (congrArg h.endUnitEquiv ?_)
    · refine CellEq.eq (CellEq.symm ((cellEq_backTrace P S he (endDual P Y) (𝟙 _)
        (CellEq.rfl' _)).trans ?_))
      exact CellEq.comp ((cellEq_endPairUnit P (P.dual f₀)).trans
        (cellEq_adj P (heq_of_eq (P.dual_dual f₀))).1) (CellEq.comp ((CellEq.of_eq
          (Bicategory.whiskerLeft_id _ _)).trans (CellEq.symm ((CellEq.whiskerRight (CellEq.eqToHom
            (P.dual_dual f₀).symm (heq_of_eq (P.dual_dual f₀).symm)) HEq.rfl).trans
              (CellEq.of_eq (Bicategory.id_whiskerRight _ _))))) (CellEq.rfl' _))
    · refine CellEq.eq (CellEq.symm ((cellEq_backTrace P S he Y (𝟙 _)
        (CellEq.rfl' _)).trans ?_))
      exact CellEq.comp (cellEq_endPairUnit P f₀) (CellEq.comp ((CellEq.of_eq
          (Bicategory.whiskerLeft_id _ _)).trans (CellEq.symm ((CellEq.whiskerLeft HEq.rfl
            (CellEq.eqToHom (P.dual_dual f₀) (heq_of_eq (P.dual_dual f₀)))).trans
              (CellEq.of_eq (Bicategory.whiskerLeft_id _ _))))) (CellEq.rfl' _))
  refine hs.trans ?_
  rw [dim_eq_ribbonScalarDim h S hi he hC hD hsmul hτ e (f := f₀) HEq.rfl,
    dim_eq_ribbonScalarDim h S hi he hC hD hsmul hτ e' (f := P.dual f₀) HEq.rfl, sq]
  exact congrArg (· * _) (congrArg (TensorCat.endScalar k) (TensorCat.ribbonDim_rightDual hθ W))

variable [F.IsEquivalence]

/-- The dimension of a category of 1-morphisms is the dimension of the category. -/
theorem homDim_eq_premodularDimAux (A X : B) :
    homDim k A X = TensorCat.premodularDimAux k θ := by
  obtain rfl := Subsingleton.elim A M.tensorUnit
  obtain rfl := Subsingleton.elim X M.tensorUnit
  have := h.locallyLinear
  obtain ⟨n, R, hR, hRs⟩ := TensorCat.IsMultifusion.finite_simples (k := k) (C := C)
  have : Finite (TensorCat.SimpleClass C) :=
    Finite.of_surjective (fun i => @TensorCat.SimpleClass.mk C _ _ (R i) (hR i)) fun a => by
      obtain ⟨i, hi⟩ := hRs a.out inferInstance
      have := hR i
      exact ⟨i, (Quotient.sound (b := Quotient.out a)
        (show Nonempty _ from ⟨hi.some.symm⟩)).trans (Quotient.out_eq a)⟩
  let _ := Fintype.ofFinite (TensorCat.SimpleClass C)
  let s : TensorCat.SimpleClass C → (M.tensorUnit ⟶ M.tensorUnit) :=
    fun a => (F.obj a.out).unmop
  have hs : ∀ a, Simple (s a) := fun a =>
    (simple_iff_simple_of_iso F (Iso.refl (F.obj a.out)) HEq.rfl).2 inferInstance
  have hinj : ∀ a b, Nonempty (s a ≅ s b) → a = b := fun a b ⟨i⟩ =>
    (Quotient.out_eq a).symm.trans ((Quotient.sound
      (show Nonempty (a.out ≅ b.out) from ⟨F.preimageIso i.mop⟩)).trans
      (Quotient.out_eq b))
  have hsc : ∀ a (φ : s a ⟶ s a), ∃ c : k, φ = c • 𝟙 (s a) := fun a φ => by
    have := (h.isFiniteSemisimpleCategory M.tensorUnit M.tensorUnit).toIsSemisimpleCategory
    have : Module.Finite k (End (s a)) :=
      (h.isFiniteSemisimpleCategory M.tensorUnit M.tensorUnit).finiteDimensional_hom _ _
    have := hs a
    obtain ⟨c, hc⟩ := (bijective_algebraMap_end_of_simple k (s a)).2 φ
    exact ⟨c, hc.symm.trans (Algebra.algebraMap_eq_smul_one c)⟩
  have hsurj : ∀ g : M.tensorUnit ⟶ M.tensorUnit, Simple g → ∃ a, Nonempty (g ≅ s a) := by
    intro g hg
    obtain ⟨V, Z, hZ, ⟨e⟩⟩ := exists_iso_obj F g
    obtain rfl := eq_of_heq hZ
    have := (simple_iff_simple_of_iso F e hZ).1 hg
    obtain ⟨i⟩ := Quotient.exact (Quotient.out_eq (TensorCat.SimpleClass.mk V))
    exact ⟨_, ⟨(e.symm ≪≫ F.mapIso i.symm).unmop⟩⟩
  rw [homDim_eq_sum k LocallyLinear.whiskerLeft_smul LocallyLinear.smul_whiskerRight s hs hinj
    hsurj hsc, TensorCat.premodularDimAux, finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun a _ =>
    squaredNorm_eq_sq h S hi he hC hD hsmul hτ (Iso.refl _) hθ HEq.rfl

/-- The factor of an edge in the state sum is the dimension of the category. -/
theorem simpleDim_eq_premodularDimAux (A : {A : B // IsSimple A}) :
    h.simpleDim S A = TensorCat.premodularDimAux k θ := by
  rw [SemistrictMonoidal.IsPrefusion.simpleDim, objDim_eq_one h S hi he hC hD hsmul hτ hθ,
    homDim_eq_premodularDimAux h S hi he hC hD hsmul hτ hθ,
    numSimpleClassesInComponent_eq_one A fun Y _ =>
      Subsingleton.elim A Y ▸ ⟨Bicategory.Equivalence.id A.1⟩]
  simp

/-- The dimension of the 2-category is the inverse of the dimension of the category. -/
theorem dim_eq_inv_premodularDimAux :
    Bicategory.dim B k = (TensorCat.premodularDimAux k θ)⁻¹ := by
  rw [dim_eq_inv_homDim_of_subsingleton k M.tensorUnit h.isSimple_tensorUnit,
    homDim_eq_premodularDimAux h S hi he hC hD hsmul hτ hθ]

end DouglasReutter
