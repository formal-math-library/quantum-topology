import Canon.Lemmas.DerivedGeometry.DGHom.AtiyahDerivation
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Differentials.Free
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Tangent.DegreeTwoClass

/-!
# Odd derivations of a semifree algebra as cycles of maps of differentials

The differentials of a semifree algebra are free on those of its generators, so every odd
derivation is the composite of the universal one with a unique cycle of degree `-1`, and two odd
derivations that agree on the generators after composition with a map are intertwined by it.

* `DerivedGeometry.DG.exists_derivationOfCycle_eq`: the cycle of a derivation;
* `DerivedGeometry.FreeGenerators.map_oddDerivation_eq`: the test on generators.
-/

universe u

open CategoryTheory DirectSum DerivedGeometry.DGModule DerivedGeometry.Twist

namespace DerivedGeometry

attribute [local instance] FreeGenerators.order

variable {k : Type u} [CommRing k] [Algebra ℚ k] {A B : CommDGAlgCat.{u} k}
  (G : FreeGenerators A)

omit [Algebra ℚ k] in
/-- A map carries one odd derivation to another if it does so on the generators. -/
theorem FreeGenerators.map_oddDerivation_eq (φ : A ⟶ B) (δ : oddDerivations A.obj)
    (ε : oddDerivations B.obj)
    (h : ∀ i, φ.hom.toAlgHom (δ.1 (G.gen i)) = ε.1 (φ.hom.toAlgHom (G.gen i)))
    (a : A.obj.carrier) : φ.hom.toAlgHom (δ.1 a) = ε.1 (φ.hom.toAlgHom a) := by
  induction a using G.induction_on with
  | hone => rw [map_one φ.hom.toAlgHom, oddDerivations_one, map_zero, oddDerivations_one]
  | hzero => simp
  | hadd a b ha hb => rw [map_add δ.1, map_add, map_add, map_add ε.1, ha, hb]
  | hsmul c a ha => rw [map_smul δ.1, map_smul, map_smul, map_smul ε.1, ha]
  | hgen i a ha =>
    rw [δ.2.2.1, map_add, map_mul, map_mul, map_mul, ε.2.2.1, h, ha, Twist.map_twist]

include G in
/-- **Every odd derivation is the derivation of a cycle.** -/
theorem DG.exists_derivationOfCycle_eq (δ : oddDerivations A.obj) :
    ∃ ξ : homCycles (DG.differentials A) (DGModule.self A.obj) (-1),
      DG.derivationOfCycle ξ = δ := by
  let v : G.Index → (DGModule.self A.obj).carrier := fun i => δ.1 (G.gen i)
  let g : G.differentialsModule.toDGModule.carrier →+ (DGModule.self A.obj).carrier :=
    SemifreeModule.extendDeg (F := G.differentialsModule) (-1) v
  have hg : g ∈ gradedHom G.differentialsModule.toDGModule (DGModule.self A.obj) (-1) :=
    SemifreeModule.extendDeg_mem _ fun i => δ.2.1 (G.gen_mem i)
  let ω := G.ofDifferentials.toLinearMap.toAddMonoidHom
  have hω : ω ∈ homCycles (DG.differentials A) G.differentialsModule.toDGModule 0 :=
    SemifreeModule.mem_homCycles_of_hom _
  let s : (DG.differentials A).carrier →+ (DGModule.self A.obj).carrier := g.comp ω
  have hs : s ∈ gradedHom (DG.differentials A) (DGModule.self A.obj) (-1) := by
    simpa using comp_mem_gradedHom hg hω.1
  have hsmul : ∀ (r : A.obj.carrier) (w : (DG.differentials A).carrier),
      (s (r • w) : A.obj.carrier) = twist A.obj r * (show A.obj.carrier from s w) := fun r w => by
    rw [map_smul_twist hs, twist_eq_twistPow]
    refine congrArg (fun z : A.obj.carrier => z * (show A.obj.carrier from s w)) ?_
    induction r using DirectSum.Decomposition.inductionOn A.obj.deg with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | @homogeneous e r =>
      rw [twistPow_apply _ r.2, twistPow_apply _ r.2, neg_one_mul, one_mul, Int.negOnePow_neg]
  have hgen : ∀ i, (s (DG.universalDerivation A (G.gen i)) : A.obj.carrier) = δ.1 (G.gen i) :=
    fun i => (congrArg g (ofDifferentials_universalDerivation_gen G i)).trans
      (SemifreeModule.extendDeg_gen (F := G.differentialsModule) _ _ i)
  have hD : ∀ r : A.obj.carrier, (s (DG.universalDerivation A r) : A.obj.carrier) = δ.1 r := by
    intro r
    have hone : DG.universalDerivation A 1 = 0 := by
      have h := DG.universalDerivation_mul (SetLike.one_mem_graded A.obj.deg) (1 : A.obj.carrier)
      rw [one_mul, twistPow_apply _ (SetLike.one_mem_graded A.obj.deg)] at h
      simpa using h
    induction r using G.induction_on with
    | hone => rw [hone, map_zero, oddDerivations_one]; rfl
    | hzero => simp; rfl
    | hadd a b ha hb => rw [map_add, map_add, map_add, ← ha, ← hb]; rfl
    | hsmul c a ha =>
      have hc : DG.universalDerivation A (algebraMap k A.obj.carrier c) = 0 := Subtype.ext
        (sub_eq_zero.2 (((derivationSection A).hom.toAlgHom.commutes c).trans
          ((zeroSection A).hom.toAlgHom.commutes c).symm))
      rw [Algebra.smul_def, DG.universalDerivation_mul (SetLike.algebraMap_mem_graded A.obj.deg c),
        hc, smul_zero, zero_add, hsmul, ha,
        twist_apply (SetLike.algebraMap_mem_graded A.obj.deg c), Int.negOnePow_zero, Units.val_one,
        one_smul, ← Algebra.smul_def, ← Algebra.smul_def, map_smul]
    | hgen i a ha =>
      rw [DG.universalDerivation_mul (G.gen_mem i), map_add, δ.2.2.1, ← hgen i]
      refine congrArg₂ (fun x y : A.obj.carrier => x + y) ((hsmul _ _).trans ?_)
        ((hsmul _ _).trans (by rw [ha]))
      have hm : (s (DG.universalDerivation A (G.gen i)) : A.obj.carrier) ∈
          A.obj.deg ((G.degree i : ℤ) + -1) := hs.1 (DG.universalDerivation_mem (G.gen_mem i))
      rw [mul_eq_twistPow_mul hm, twist_eq_twistPow, twistPow_twistPow]
      refine congrArg (· * _) ?_
      clear ha
      induction a using DirectSum.Decomposition.inductionOn A.obj.deg with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | @homogeneous e r =>
        rw [twistPow_apply _ r.2, twistPow_apply _ r.2]
        congr 2
        rw [Int.negOnePow_eq_iff]
        exact ⟨e, by ring⟩
  have hcycle : homD (DG.differentials A) (DGModule.self A.obj) (-1) s = 0 := by
    refine eq_of_eq_universalDerivation G (homD_mem _ _ hs) (zero_mem _) fun r => ?_
    rw [homD_apply, ← DG.universalDerivation_d, Int.negOnePow_neg, Int.negOnePow_one,
      Units.val_neg, Units.val_one, neg_one_smul, sub_neg_eq_add, AddMonoidHom.zero_apply]
    show A.obj.d (show A.obj.carrier from s (DG.universalDerivation A r)) +
      (show A.obj.carrier from s (DG.universalDerivation A (A.obj.d r))) = 0
    rw [hD, hD, δ.2.2.2, add_neg_cancel]
  exact ⟨⟨s, hs, hcycle⟩, Subtype.ext (LinearMap.ext fun r => hD r)⟩

end DerivedGeometry
