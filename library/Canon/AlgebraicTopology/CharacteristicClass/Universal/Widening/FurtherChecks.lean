import Canon.AlgebraicTopology.CharacteristicClass.Universal

namespace UniversalFurtherChecks

open CategoryTheory Opposite Bundle TopPair Module
open scoped Manifold ContDiff

noncomputable def frameBasis {n : ℕ} (X : Grassmannian ℝ RealInfinity n)
    (v : StiefelManifold ℝ RealInfinity n) (hv : (StiefelManifold.span v).1 = X.1) :
    Module.Basis (Fin n) ℝ X.1 :=
  (Module.Basis.span v.2).map (LinearEquiv.ofEq _ X.1 hv)

theorem frameBasis_coe {n : ℕ} (X : Grassmannian ℝ RealInfinity n)
    (v : StiefelManifold ℝ RealInfinity n) (hv : (StiefelManifold.span v).1 = X.1) (i : Fin n) :
    (frameBasis X v hv i : RealInfinity) = v.1 i :=
  Module.Basis.coe_span_apply (hli := v.2) i

theorem frameBasis_toMatrix {n : ℕ} (X : Grassmannian ℝ RealInfinity n)
    (v w : StiefelManifold ℝ RealInfinity n) (hv : (StiefelManifold.span v).1 = X.1)
    (hw : (StiefelManifold.span w).1 = X.1) (g : Matrix (Fin n) (Fin n) ℝ)
    (hg : ∀ j, w.1 j = ∑ i, g i j • v.1 i) :
    (frameBasis X v hv).toMatrix (frameBasis X w hw) = g := by
  have hB : ∀ j, frameBasis X w hw j = ∑ i, g i j • frameBasis X v hv i := fun j => by
    apply Subtype.ext
    rw [Submodule.coe_sum, frameBasis_coe, hg j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Submodule.coe_smul, frameBasis_coe]
  ext i j
  rw [Module.Basis.toMatrix_apply, hB j, Module.Basis.repr_sum_self]

open Classical in
noncomputable def planeOrientation {n : ℕ} (X : Grassmannian ℝ RealInfinity n) :
    BSO n → Option (Orientation ℝ X.1 (Fin n)) :=
  Quot.lift (fun v => if hv : (StiefelManifold.span v).1 = X.1 then
      some (frameBasis X v hv).orientation else none) (by
    rintro v w ⟨hs, g, hdet, hg⟩
    by_cases hv : (StiefelManifold.span v).1 = X.1
    · have hw : (StiefelManifold.span w).1 = X.1 := (congrArg Subtype.val hs).symm.trans hv
      rw [dif_pos hv, dif_pos hw]
      refine congrArg some ((Module.Basis.orientation_eq_iff_det_pos _ _).2 ?_)
      rw [Module.Basis.det_apply, frameBasis_toMatrix X v w hv hw g hg]
      exact hdet
    · have hw : ¬ (StiefelManifold.span w).1 = X.1 :=
        fun h => hv ((congrArg Subtype.val hs).trans h)
      rw [dif_neg hv, dif_neg hw])

theorem planeOrientation_mk {n : ℕ} (X : Grassmannian ℝ RealInfinity n)
    (v : StiefelManifold ℝ RealInfinity n) (hv : (StiefelManifold.span v).1 = X.1) :
    planeOrientation X (Quot.mk _ v) = some (frameBasis X v hv).orientation := by
  classical
  exact dif_pos hv

theorem mk_eq_mk_of_orientation_eq {n : ℕ} (X : Grassmannian ℝ RealInfinity n)
    (v w : StiefelManifold ℝ RealInfinity n) (hv : (StiefelManifold.span v).1 = X.1)
    (hw : (StiefelManifold.span w).1 = X.1)
    (h : (frameBasis X v hv).orientation = (frameBasis X w hw).orientation) :
    (Quot.mk _ v : BSO n) = Quot.mk _ w := by
  refine Quot.sound ⟨Subtype.ext (hv.trans hw.symm),
    (frameBasis X v hv).toMatrix (frameBasis X w hw), ?_, fun j => ?_⟩
  · rw [← Module.Basis.det_apply]
    exact (Module.Basis.orientation_eq_iff_det_pos _ _).1 h
  · have hs := (frameBasis X v hv).sum_toMatrix_smul_self (frameBasis X w hw) j
    rw [← frameBasis_coe X w hw j, ← hs, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Submodule.coe_smul, frameBasis_coe]

theorem ncard_toBO_fiber {n : ℕ} (hn : 1 ≤ n) (X : Grassmannian ℝ RealInfinity n) :
    {P : BSO n | BSO.toBO n P = X}.ncard = 2 := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have := FiniteDimensional.of_rank_eq_nat X.2
  have hcard : Fintype.card (Fin n) = Module.finrank ℝ X.1 := by
    rw [Fintype.card_fin, Module.finrank_eq_of_rank_eq X.2]
  have frame : ∀ B : Module.Basis (Fin n) ℝ X.1, ∃ v : StiefelManifold ℝ RealInfinity n,
      ∃ hv : (StiefelManifold.span v).1 = X.1, (frameBasis X v hv).orientation = B.orientation := by
    intro B
    refine ⟨⟨⇑X.1.subtype ∘ ⇑B, B.linearIndependent.map' X.1.subtype (Submodule.ker_subtype _)⟩,
      ?_, ?_⟩
    · change Submodule.span ℝ (Set.range (⇑X.1.subtype ∘ ⇑B)) = X.1
      rw [Set.range_comp, ← Submodule.map_span, B.span_eq, Submodule.map_subtype_top]
    · exact congrArg Module.Basis.orientation
        (Module.Basis.eq_of_apply_eq fun i => Subtype.ext (frameBasis_coe _ _ _ i))
  let B0 : Module.Basis (Fin n) ℝ X.1 :=
    (Module.finBasis ℝ X.1).reindex (Fintype.equivFinOfCardEq hcard).symm
  obtain ⟨v, hv, hvo⟩ := frame B0
  obtain ⟨w, hw, hwo⟩ := frame ((-B0.orientation).someBasis hcard)
  rw [Orientation.someBasis_orientation] at hwo
  have hfib : ∀ u (hu : (StiefelManifold.span u).1 = X.1),
      (Quot.mk _ u : BSO n) = Quot.mk _ v ∨ (Quot.mk _ u : BSO n) = Quot.mk _ w := by
    intro u hu
    rcases Orientation.eq_or_eq_neg (frameBasis X u hu).orientation B0.orientation hcard with h | h
    · exact Or.inl (mk_eq_mk_of_orientation_eq X u v hu hv (h.trans hvo.symm))
    · exact Or.inr (mk_eq_mk_of_orientation_eq X u w hu hw (h.trans hwo.symm))
  refine Set.ncard_eq_two.2 ⟨Quot.mk _ v, Quot.mk _ w, fun h => ?_, Set.ext fun P => ?_⟩
  · have h2 := congrArg (planeOrientation X) h
    rw [planeOrientation_mk X v hv, planeOrientation_mk X w hw, hvo, hwo] at h2
    exact (Orientation.ne_iff_eq_neg (-B0.orientation) B0.orientation hcard).2 rfl
      (Option.some_injective _ h2).symm
  · obtain ⟨u, rfl⟩ := Quot.exists_rep P
    rw [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hu
      exact hfib u (congrArg Subtype.val hu)
    · rintro (h | h)
      · rw [h]
        exact Subtype.ext hv
      · rw [h]
        exact Subtype.ext hw

end UniversalFurtherChecks
