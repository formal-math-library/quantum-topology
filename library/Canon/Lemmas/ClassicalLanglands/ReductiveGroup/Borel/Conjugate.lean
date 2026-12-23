import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Orthogonal
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Reductive
import Canon.Lemmas.SatakeTheory.Parabolic.Standard
import Canon.Lemmas.SatakeCategory.DualGroup.TorusAutomorphism
import Canon.Lemmas.StatementNotions.RegularSlice.RegularConjugate

/-!
# Borel subgroups and conjugates of a torus

Every Borel subgroup of a connected reductive group is that of a base for a conjugate of a given
maximal torus: the Lie algebra of the Borel subgroup contains a regular element of a conjugate of
the Lie algebra of the torus, and so all of it.

See more: Conrad, Reductive group schemes, Proposition 1.4.4; Perrin, Introduction to Kac-Moody
groups and Lie algebras, Theorem 2.2.9; Gille, Introduction to reductive group schemes over rings,
18.5.2.

## Main definitions

* `HopfAlgebra.RootDecomposition.comp`: a root decomposition after an automorphism.

## Main results

* `HopfAlgebra.RootDecomposition.torusLie_mem_idealLie`: a regular element brings its torus along.
* `HopfAlgebra.RootDecomposition.exists_idealLie_eq`: every Borel subgroup contains a conjugate of
  the torus.
-/

noncomputable section

open FurtherTheory.KostantSection Module RootPairing

universe u v

namespace HopfAlgebra.RootDecomposition

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] FDComod.lieActionLieRingModule FDComod.lieActionLieModule

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {X : Type u}
  [AddCommGroup X] {φ : H →ₐc[k] AddMonoidAlgebra k X} {ι : Type v} {Y : Type u} [AddCommGroup Y]
  {R : RootDatum ι X Y} (F : RootDecomposition φ R)

/-- The Lie algebra of a torus after an automorphism of the group. -/
theorem torusLie_comp (e : H ≃ₐc[k] H) (l : X →+ k) :
    torusLie (φ.comp (e : H →ₐc[k] H)) l = PointDerivation.map (e : H →ₐc[k] H) (torusLie φ l) := by
  rw [← map_torusVector, ← map_torusVector, map_comp]

/-- A root decomposition after an automorphism of the group. -/
def comp (e : H ≃ₐc[k] H) : RootDecomposition (φ.comp (e : H →ₐc[k] H)) R where
  rootVec i := PointDerivation.map (e : H →ₐc[k] H) (F.rootVec i)
  surjective := F.surjective.comp e.surjective
  rootVec_ne_zero i h := F.rootVec_ne_zero i (map_injective e (h.trans (map_zero _).symm))
  lie_torus l i := by rw [torusLie_comp, ← LieHom.map_lie, F.lie_torus, map_smul]
  lie_neg i := by rw [torusLie_comp, ← LieHom.map_lie, F.lie_neg]
  span_eq_top := by
    refine eq_top_iff.2 fun ξ _ ↦ ?_
    obtain ⟨_, ⟨l, rfl⟩, u, hu, h⟩ := Submodule.mem_sup.1 (F.span_eq_top.ge
      (Submodule.mem_top (x := PointDerivation.map (e.symm : H →ₐc[k] H) ξ)))
    have hξ : ξ = PointDerivation.map (e : H →ₐc[k] H) (torusLie φ l + u) := by
      rw [← torusLieHom_apply, h]
      exact PointDerivation.ext fun a ↦
        congrArg (PointDerivation.toForm k H ξ) (e.symm_apply_apply a).symm
    rw [hξ, map_add, ← torusLie_comp]
    refine Submodule.add_mem_sup ⟨l, rfl⟩ ?_
    have h1 := Submodule.mem_map_of_mem (f := (PointDerivation.map (e : H →ₐc[k] H)).toLinearMap) hu
    rw [Submodule.map_span, ← Set.range_comp] at h1
    exact h1

variable [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [Module.Free ℤ X] [Finite ι] [R.IsReduced]

include F

/-- A connected group with a root decomposition has a faithful representation whose trace form is
non-degenerate. -/
theorem exists_nondegenerate_traceForm (b : R.Base) :
    ∃ M : FDComod k H, Algebra.adjoin k (FDComod.coeffSpan M : Set H) = ⊤ ∧
      LinearMap.BilinForm.Nondegenerate (LieModule.traceForm k (PointDerivation k H) M) := by
  obtain ⟨M, hM⟩ := exists_comodule_adjoin_coeffSpan_eq_top (k := k) (H := H)
  exact ⟨M, hM,
    (LieModule.traceForm_isSymm k (PointDerivation k H) M).isRefl.nondegenerate_iff_separatingLeft.2
      fun ξ h ↦ (F.isReductive b).eq_zero_of_forall_traceForm F.surjective hM
        (fun _ ↦ F.mem_range_of_forall_lie_eq_zero) h⟩

/-- If the Lie algebra of a Borel subgroup contains a regular element of the Lie algebra of a
maximal torus, it contains the Lie algebra of the torus. -/
theorem torusLie_mem_idealLie (b : R.Base) {J : Ideal H} [J.IsHopfIdeal k]
    (hJ : Minimal (fun I : Ideal H ↦
      IsOppositeBorelPair.IsSmoothConnected k I ∧ Group.IsSolvable (pointsOn k I)) J)
    {t : X →+ k} (ht : ∀ i, t (R.root i) ≠ 0) (hmem : torusLie φ t ∈ idealLie k J) (l : X →+ k) :
    torusLie φ l ∈ idealLie k J := by
  obtain ⟨M, hM, hnd⟩ := F.exists_nondegenerate_traceForm b
  set B := LieModule.traceForm k (PointDerivation k H) M
  have hrefl : LinearMap.BilinForm.IsRefl B :=
    (LieModule.traceForm_isSymm k (PointDerivation k H) M).isRefl
  set W := (idealLie k J).toSubmodule
  set V := LinearMap.BilinForm.orthogonal B W
  suffices h : torusLie φ l ∈ LinearMap.BilinForm.orthogonal B V by
    rwa [LinearMap.BilinForm.orthogonal_orthogonal hnd hrefl] at h
  have hlie (x y z : PointDerivation k H) : B x ⁅y, z⁆ = -B ⁅y, x⁆ z := by
    rw [← LieModule.traceForm_apply_lie_apply, ← lie_skew, map_neg, LinearMap.neg_apply]
  let T := LieAlgebra.ad k (PointDerivation k H) (torusLie φ t)
  have hT : T.IsSemisimple := by
    have h := (adjointComodule k H).isSemisimple_lieAction_map φ (torusVector k X t)
    rwa [map_torusVector, show FDComod.lieAction (adjointComodule k H) (torusLie φ t) = T from
      LinearMap.ext fun η ↦ lieAction_adjointComodule _ η] at h
  have hV : V ≤ V.comap T := fun v hv x hx ↦ by
    change B x ⁅torusLie φ t, v⁆ = 0
    rw [hlie, neg_eq_zero]
    exact hv _ ((idealLie k J).lie_mem hmem hx)
  intro v hv
  obtain ⟨a, c, ha, hac⟩ := StatementNotions.exists_eq_add_of_isSemisimple (hT.restrict hV) ⟨v, hv⟩
  have ha0 : (a : PointDerivation k H) = 0 := by
    have h0 : ⁅PointDerivation.map φ (torusVector k X t), (a : PointDerivation k H)⁆ = 0 :=
      map_torusVector φ t ▸ congrArg Subtype.val ha
    obtain ⟨x, hx⟩ := F.isRootSpanned.mem_of_lie_eq_zero
      (h := ⟨PointDerivation.map φ (torusVector k X t), _, rfl⟩) (fun i ↦ by
        rw [Function.comp_apply, F.rootForm_map, characterDifferential_torusVector]
        exact ht _) h0
    obtain ⟨m, rfl⟩ := exists_torusVector_eq x
    replace hx : torusLie φ m = a := (map_torusVector φ m).symm.trans hx
    rw [← hx]
    refine torusLie_eq_zero_of_isNilpotent 0 (u := 0) (fun N n v _ ↦ by simp) fun N ↦ ?_
    rw [add_zero, hx, ← action_eq_lieAction]
    exact mem_nilpotentCone_of_forall_traceForm hJ hM (fun y hy ↦ hrefl _ _ (a.2 y hy)) N
  have hvc : v = ⁅torusLie φ t, (c : PointDerivation k H)⁆ := by
    have h := congrArg Subtype.val hac
    rwa [Submodule.coe_add, ha0, zero_add] at h
  change B v (torusLie φ l) = 0
  rw [hvc, ← neg_eq_zero, ← hlie, lie_torusLie_torusLie, map_zero]

/-- The Lie algebra of a Borel subgroup and the positive root lines span the Lie algebra of the
torus. -/
theorem torusLie_mem_sup (b : R.Base) {J : Ideal H} [J.IsHopfIdeal k]
    (hJ : Minimal (fun I : Ideal H ↦
      IsOppositeBorelPair.IsSmoothConnected k I ∧ Group.IsSolvable (pointsOn k I)) J) (l : X →+ k) :
    torusLie φ l ∈ (idealLie k J).toSubmodule ⊔ F.rootSpan {i | b.IsPos i} := by
  obtain ⟨M, hM, hnd⟩ := F.exists_nondegenerate_traceForm b
  set B := LieModule.traceForm k (PointDerivation k H) M
  have hrefl : LinearMap.BilinForm.IsRefl B :=
    (LieModule.traceForm_isSymm k (PointDerivation k H) M).isRefl
  set W := (idealLie k J).toSubmodule ⊔ F.rootSpan {i | b.IsPos i}
  suffices h : torusLie φ l ∈ LinearMap.BilinForm.orthogonal B
      (LinearMap.BilinForm.orthogonal B W) by
    rwa [LinearMap.BilinForm.orthogonal_orthogonal hnd hrefl] at h
  intro y hy
  have hnil (N : FDComod k H) : IsNilpotent (N.lieAction y) :=
    action_eq_lieAction y N ▸ mem_nilpotentCone_of_forall_traceForm hJ hM
      (fun z hz ↦ hrefl _ _ (hy z (Submodule.mem_sup_left hz))) N
  have hb : y ∈ F.borelSubalgebra b := by
    have hle : LinearMap.BilinForm.orthogonal B (F.borelSubalgebra b).toSubmodule ≤
        F.rootSpan {i | b.IsPos i} := fun z hz ↦ by
      have hz' (w : PointDerivation k H) (hw : ∀ a ∈ F.borelIdeal b,
          PointDerivation.toForm k H w a = 0) : B z w = 0 :=
        hrefl _ _ (hz w ((F.mem_borelSubalgebra_iff_forall_borelIdeal b).2 hw))
      have := (F.isBorel b).prop.1.1
      refine F.mem_rootSpan_of_isNilpotent b
        ((F.mem_borelSubalgebra_iff_forall_borelIdeal b).2 fun a ha ↦
          mem_idealLie_of_forall_traceForm (F.isBorel b) hM hz' a ha) fun N ↦ ?_
      rw [← action_eq_lieAction]
      exact mem_nilpotentCone_of_forall_traceForm (F.isBorel b) hM hz' N
    have h := LinearMap.BilinForm.orthogonal_le (B := B) hle
      (fun z hz ↦ hy z (Submodule.mem_sup_right hz))
    rwa [LinearMap.BilinForm.orthogonal_orthogonal hnd hrefl] at h
  refine Submodule.span_induction ?_ ?_ ?_ ?_ (F.mem_rootSpan_of_isNilpotent b hb hnil)
  · rintro _ ⟨i, -, rfl⟩
    have h := LieModule.traceForm_apply_lie_apply' k (PointDerivation k H) M
      (torusLie φ (corootMap k R i)) (F.rootVec i) (torusLie φ l)
    rw [F.lie_corootMap_self, lie_torusLie_torusLie, map_zero, neg_zero, map_smul,
      LinearMap.smul_apply] at h
    exact (smul_eq_zero_iff_right two_ne_zero).1 h
  · exact LinearMap.map_zero₂ B _
  · exact fun x y _ _ hx hy ↦ (LinearMap.map_add₂ B x y _).trans (by rw [hx, hy, add_zero])
  · exact fun c x _ hx ↦ (LinearMap.map_smul₂ B c x _).trans (by rw [hx, smul_zero])

omit [IsAlgClosed k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [Free ℤ X]
  [Finite ι] in
/-- The sum of the positive coroots and the sum of the simple root vectors are a principal
frame. -/
theorem isPrincipalFrame_twoRho [Fintype ι] (b : R.Base) : IsPrincipalFrame F b
    (torusVector k X (SatakeTheory.twoRhoCheckMap k b)) (∑ i ∈ b.support, F.rootVec i) :=
  ⟨fun i hi ↦ by
    rw [characterDifferential_torusVector, SatakeTheory.twoRhoCheckMap_root,
      Base.height_one_of_mem_support hi]
    norm_num, fun _ ↦ 1, fun _ _ ↦ one_ne_zero, by simp⟩

/-- **Every Borel subgroup is that of a base for a conjugate of the torus.** -/
theorem exists_idealLie_eq [Module.Finite ℤ X] {J : Ideal H} [J.IsHopfIdeal k]
    (hJ : Minimal (fun I : Ideal H ↦
      IsOppositeBorelPair.IsSmoothConnected k I ∧ Group.IsSolvable (pointsOn k I)) J) :
    ∃ (g : H →ₐ[k] k) (b : R.Base),
      idealLie k J = (F.comp (pointConjugationEquiv g)).borelSubalgebra b := by
  have := Fintype.ofFinite ι
  obtain ⟨b, -⟩ := SatakeTheory.Parabolic.exists_base_nonneg (R := R) 0
  have hF := F.isPrincipalFrame_twoRho b
  set t := SatakeTheory.twoRhoCheckMap k b
  have ht (i : ι) : t (R.root i) ≠ 0 := by
    rw [SatakeTheory.twoRhoCheckMap_root]
    exact Int.cast_ne_zero.2 (mul_ne_zero two_ne_zero (b.height_ne_zero i))
  obtain ⟨x, hx, u, hu, hxu⟩ := Submodule.mem_sup.1 (F.torusLie_mem_sup b hJ t)
  have hu' : u ∈ lowerPart (k := k)
      (halfNeutral k (-PointDerivation.map φ (torusVector k X t))) (-1) := by
    refine Submodule.span_le.2 ?_ hu
    rintro _ ⟨i, hi, rfl⟩
    refine weightPiece_le_lowerPart _ (m := -b.height i) (by
      have := b.isPos_iff.1 hi
      omega) ?_
    rw [weightPiece_halfNeutral_neg, neg_neg]
    exact hF.rootVec_mem_weightPiece i
  obtain ⟨g, hg⟩ := hF.exists_map_add_eq hasExponentials_adjointRepresentation
    (x := torusVector k X t) (u := -u) (fun i ↦ by
      rw [characterDifferential_torusVector]; exact ht i) (neg_mem hu')
  rw [map_torusVector, ← sub_eq_add_neg, ← hxu, add_sub_cancel_right, hxu] at hg
  let F' := F.comp (pointConjugationEquiv g⁻¹.ofConv)
  have hx' : torusLie (φ.comp (pointConjugationEquiv g⁻¹.ofConv : H →ₐc[k] H)) t = x := by
    rw [torusLie_comp, map_pointConjugationEquiv, ← hg]
    exact (lieAdjointRepresentation k H).inv_self_apply g x
  obtain ⟨c, hc⟩ := F'.exists_base_idealLie_le hJ.prop.2
    (F'.torusLie_mem_idealLie b hJ ht (hx' ▸ hx))
  have := F'.isSolvable_borelSubalgebra c
  exact ⟨_, c, le_antisymm hc (le_idealLie_of_isSolvable hJ hc)⟩

end HopfAlgebra.RootDecomposition
