import Canon.CobordismProgram.CobordismCategory.Proofs.Smoothing.SubmersionEquations
import Canon.CobordismProgram.Wall.Proofs.Continuous.Comparison

/-!
# Continuous wall bordisms over a point are smooth

A family of submanifolds over the extended simplex of dimension zero is smooth.  So a continuous
bordism with a wall over a point, whose frame is exact along the wall, is the restriction of a
bordism with a wall, and the bordism with free boundary with the same points and vectors on the
positive side is the positive part of that one.

## Main results

* `HigherFusion.Sheets.isSmooth_of_zero`: families over a point are smooth.
* `HigherFusion.Sheets.exists_toWallSide_eq`: exact wall bordisms over a point lift.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherBord
open CobordismLow (Opens.value)
open CobordismGeneral.Assembly (framesIso)
open CobordismProgram (PBordFrWallGamma)
open CobordismProgram.Wall (toWallSide wallSide IsExactMember IsWallMember framedMembers)
open CobordismProgram.Excision (sideSub)
open CobordismProgram.Smoothing (chartSet isSubmersiveOnAt_of_isSmoothFamilyOn)
open scoped ContDiff Topology
attribute [local instance] Canon.TopologicalSimplex.uniqueZero

noncomputable section

namespace HigherFusion.Sheets

/-- A fibrewise submanifold over a point is a smooth family. -/
theorem isSmoothFamilyOn_univ_of_subsingleton {E V : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Subsingleton V] {n : ℕ} {S : Set (E × V)} (hS : IsFibrewiseSubmanifold n S) :
    IsSmoothFamilyOn n S univ := by
  refine isSmoothFamilyOn_of_equations hS fun p hp ↦ ?_
  obtain ⟨Φ, L, hpΦ, hL, hsnd, hs, hs', hmem⟩ := hS p hp
  obtain ⟨π₀, hπ₀⟩ := LinearMap.exists_leftInverse_of_injective L.subtype L.ker_subtype
  let κ : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - L.subtypeL.comp π₀.toContinuousLinearMap
  have hκ : ∀ x, κ x = 0 ↔ x ∈ L := fun x ↦ by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [show x = π₀ x from sub_eq_zero.1 h]
      exact (π₀ x).2
    · exact sub_eq_zero.2 (congrArg Subtype.val (DFunLike.congr_fun hπ₀ ⟨x, h⟩)).symm
  refine ⟨E, inferInstance, inferInstance, inferInstance, fun q ↦ κ (Φ q).1, Φ.source,
    Φ.open_source, hpΦ, fun q hq ↦ ContDiffAt.contDiffWithinAt ?_,
    fun q hq hqS ↦ (hκ _).2 ((hmem q hq).1 hqS), ?_⟩
  · have e : (fun x : E × V ↦ κ (Φ x).1) = (fun e ↦ κ (Φ (e, q.2)).1) ∘ Prod.fst :=
      funext fun x ↦ congrArg (fun y ↦ κ (Φ y).1)
        (Prod.ext rfl (Subsingleton.elim _ _) : x = (x.1, q.2))
    rw [e]
    exact (κ.contDiff.contDiffAt.comp q.1 (hs.1 q hq)).comp q contDiffAt_fst
  · set A := fibreDeriv (fun x ↦ (Φ x).1) p
    have hAB := (span_tangentConeAt_eq_map hp hpΦ hsnd hs hs' hmem).2
    have hA : Function.Injective A :=
      (LinearMap.injective_iff_surjective (f := A.toLinearMap)).2 fun x ↦
        ⟨_, DFunLike.congr_fun hAB x⟩
    have hd : fibreDeriv (fun q ↦ κ (Φ q).1) p = κ.comp A :=
      (κ.hasFDerivAt.comp p.1 (hs.hasFDerivAt hpΦ)).fderiv
    rw [hd, ← hL]
    exact LinearMap.finrank_le_finrank_of_injective
      (f := (A.toLinearMap.comp (LinearMap.ker (κ.comp A).toLinearMap).subtype).codRestrict L
        fun x ↦ (hκ _).1 x.2)
      fun x y h ↦ Subtype.ext (hA (congrArg Subtype.val h))

/-- **A tuple of families over a point is smooth.** -/
theorem isSmooth_of_zero {n d m : ℕ} {k : Fin d → ℕ} (F : ParamFamily n d m k (ExtSimplex 0)) :
    F.IsSmooth := by
  have hconst : ∀ f : ExtSimplex 0 → ℝ, ExtSimplex.IsSmooth f := fun f ↦
    ⟨fun _ ↦ f (ExtSimplex.vertex 0), contDiff_const,
      fun s ↦ congrArg f (Subsingleton.elim _ _)⟩
  obtain ⟨R, hR⟩ := F.exists_forall_isParamFamilyIn
  refine F.isSmooth_of_submersion (fun _ _ ↦ hconst _) (fun _ _ ↦ hconst _)
    (fun β p hp ↦ (hR β).eq_zero p hp) fun β x hx ↦
      isSubmersiveOnAt_of_isSmoothFamilyOn ?_ hx
  exact isSmoothFamilyOn_univ_of_subsingleton
    ((hR β).isFibrewiseSubmanifold.preimage (ExtSimplex.chart 0).symm.continuous)

variable {n : ℕ} {m : HigherCat.SegalGamma} {K : (Fin (n + 1) → SimplexCategory)ᵒᵖ}

/-- **A wall bordism over a point with frame exact along the wall lifts.**  The lift has the
intervals of the bordism, and over a point lie the combinations of its vectors there. -/
theorem exists_toWallSide_eq (v : ((sideSub (wallSide n)).toDiagram.obj (m, K)) _⦋0⦌)
    {τ : StructuredFamily (fieldStructure (frameType (n + 1) (n + 1))) m
      (fun i ↦ (K.unop i).len) ⦋0⦌} (hv : v.1 = τ)
    (hexact : ∀ p : τ.family.total, p.1.1.1 0 = 0 → ∀ a, a ≠ Fin.last n →
      (Opens.value τ p a).1 0 = 0) :
    ∃ y : (((PBordFrWallGamma n (n + 1)).obj m).obj K) _⦋0⦌,
      ((toWallSide n).app (m, K)).app (op ⦋0⦌) y = v ∧
      (∀ i j, (y.1.1.1 i).a j (ExtSimplex.vertex 0) = (τ.family.intervals i).lo j default ∧
          (y.1.1.1 i).b j (ExtSimplex.vertex 0) = (τ.family.intervals i).hi j default) ∧
      ∀ β z, z ∈ y.1.1.2 β ↔
        ∃ hp : (((z.1.1.1, z.1.1.2.1), default) : Point (n + 1) 0) ∈ τ.family.part β,
          z.1.2 = ∑ j, (z.2.2 : EuclideanSpace ℝ (Fin (n + 1))) j •
            Opens.value τ ⟨_, mem_iUnion.2 ⟨β, hp⟩⟩ j := by
  subst hv
  let τ : StructuredFamily (fieldStructure (frameType (n + 1) (n + 1))) m
    (fun i ↦ (K.unop i).len) ⦋0⦌ := v.1
  let σ : StructuredFamily (framingStructure (n + 1)) m (fun i ↦ (K.unop i).len) ⦋0⦌ :=
    ((framesIso (n + 1)).inv.app (m, K)).app (op ⦋0⦌) v.1
  have hσ : (⟨σ.family, Framing.toTangentField σ.str⟩ :
      StructuredFamily (fieldStructure (frameType (n + 1) (n + 1))) m
        (fun i ↦ (K.unop i).len) ⦋0⦌) = τ :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      ((framesIso (n + 1)).inv_hom_id_app (m, K)) (op ⦋0⦌)) v.1
  have hw := (CobordismProgram.Wall.isAdmissible_wallSide_iff σ).1 (hσ.symm ▸ v.2)
  have hfam : σ.family = τ.family := congrArg Sigma.fst hσ
  have hval : ∀ p (hp : p ∈ σ.family.total) (hp' : p ∈ τ.family.total),
      (σ.str : Framing σ.family.total).vec ⟨p, hp⟩ = Opens.value τ ⟨p, hp'⟩ :=
    fun p hp hp' ↦ StructuredFamily.value_congr hσ hp hp'
  let G := FramedParamFamily.topologicalEquiv.symm σ
  let c : C(ExtSimplex 0, TopologicalSimplex 0) := ContinuousMap.const _ default
  obtain ⟨t, ht⟩ := FramedTuple.exists_toFamily_eq (G.pull c) (isSmooth_of_zero (G.pull c).1)
  have hmem : ∀ s, t.toFamily.member s = framedMembers σ default := fun s ↦ by
    rw [ht, FramedParamFamily.member_pull]
    rfl
  have hwall : ∀ β, GraphInf.IsTransverse t.1.1 (t.1.2 β) ∧ GraphInf.IsInwardFramed (t.1.2 β) :=
    (CobordismProgram.Wall.forall_isWall_iff t).2 fun s ↦ by
      refine ⟨hmem s ▸ hw default, hmem s ▸ fun e he h0 a ha ↦ ?_⟩
      have hp : (e, default) ∈ σ.family.total := ParamFamily.mem_union_member.1 he
      rw [FramedParamFamily.member_vec G (e := e) (s := default) hp]
      exact (congrArg (fun v : Canon.Bordism.Ambient (n + 1) ↦ v.1 0)
        (congrFun (hval _ hp (hfam ▸ hp)) a)).trans (hexact ⟨_, hfam ▸ hp⟩ h0 a ha)
  refine ⟨⟨t, hwall⟩, Subtype.ext ?_, fun i j ↦ ?_, fun β z ↦ ?_⟩
  · show ((framesIso (n + 1)).hom.app (m, K)).app (op ⦋0⦌) (FramedTuple.toOfDim (a := ⦋0⦌) t) = _
    refine Eq.trans ?_ hσ
    have e : FramedTuple.toOfDim (a := ⦋0⦌) t = σ := by
      rw [FramedTuple.toOfDim, ht, FramedParamFamily.pull_pull,
        show c.comp (stdIncl 0) = ContinuousMap.id _ from
          ContinuousMap.ext fun _ ↦ Subsingleton.elim _ _]
      exact FramedParamFamily.topologicalEquiv.apply_symm_apply σ
    exact congrArg (((framesIso (n + 1)).hom.app (m, K)).app (op ⦋0⦌)) e
  · have hI : (G.pull c).1.grid = t.forget.toFamily.grid :=
      congrArg (fun F ↦ F.1.grid) ht.symm
    rw [← show σ.family.intervals = τ.family.intervals from congrArg BordismFamily.intervals hfam]
    exact ⟨(congrArg (fun I ↦ (I.lo i j) (ExtSimplex.vertex 0)) hI).symm,
      (congrArg (fun I ↦ (I.hi i j) (ExtSimplex.vertex 0)) hI).symm⟩
  · have hpart : t.forget.toFamily.part β = (G.pull c).1.part β :=
      congrArg (fun F ↦ F.1.part β) ht
    refine (FramedTuple.mem_graph_iff t).trans ?_
    constructor
    · rintro ⟨hq, e⟩
      have hp : (((z.1.1.1, z.1.1.2.1), default) : Point (n + 1) 0) ∈ σ.family.part β :=
        (Set.ext_iff.1 hpart _).1 hq
      refine ⟨hfam ▸ hp, e.trans (Finset.sum_congr rfl fun j _ ↦ ?_)⟩
      rw [← hval _ (mem_iUnion.2 ⟨β, hp⟩) (mem_iUnion.2 ⟨β, hfam ▸ hp⟩)]
      congr 1
      simp only [ht]
      rfl
    · rintro ⟨hp, e⟩
      have hp' : (((z.1.1.1, z.1.1.2.1), default) : Point (n + 1) 0) ∈ σ.family.part β :=
        hfam.symm ▸ hp
      refine ⟨(Set.ext_iff.1 hpart _).2 hp', e.trans (Finset.sum_congr rfl fun j _ ↦ ?_)⟩
      rw [← hval _ (mem_iUnion.2 ⟨β, hp'⟩) (mem_iUnion.2 ⟨β, hp⟩)]
      congr 1
      simp only [ht]
      rfl

end HigherFusion.Sheets
