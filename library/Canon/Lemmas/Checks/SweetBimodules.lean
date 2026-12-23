/-
Tensor products of sweet bimodules over the middle algebra.
-/
import Canon.GradedModule.GradedBimoduleCat
import Canon.Topology.Knot.Khovanov.ArcAlgebra.Module

/-!
# Tensor products of sweet bimodules

If the second factor of `M ⊗_B N` is projective over `B`, with coordinates `n ↦ s n`, then
`m ⊗ n ↦ m (s n)` and the opposite map `m ↦ m ⊗ n` make `M ⊗_B N` a direct summand of a direct
sum of copies of `M`, naturally in `M`; the same holds with the two factors exchanged. So tensoring
with a bimodule that is projective over the middle algebra is exact, it takes projective modules to
projective ones when the bimodule is also projective over the outer algebra, and sweet bimodules
are closed under the tensor product.

## Main results

* `Checks.SweetBimodules.exact_map_app`, `Checks.SweetBimodules.exact_obj_map`.
* `Checks.SweetBimodules.projective_left`, `Checks.SweetBimodules.projective_right`.
* `Checks.SweetBimodules.isSweetBimodule_tensorOver`.
-/

universe u v w

open CategoryTheory MulOpposite RightGradedModuleCat RightGradedModuleCat.GradedBimodule

noncomputable section

namespace Checks.SweetBimodules

/-! ### Coordinates -/

section Coordinates

variable {B M P : Type u} [Ring B] [AddCommGroup M] [Module Bᵐᵒᵖ M] [AddCommGroup P] [Module B P]

/-- A subgroup that contains the elementary tensors is everything. -/
theorem mem_of_tmul {S : AddSubgroup (BalancedTensorProduct B M P)}
    (h : ∀ m p, tmulHom m p ∈ S) (x : BalancedTensorProduct B M P) : x ∈ S :=
  (QuotientAddGroup.eq_zero_iff x).1 (DFunLike.congr_fun
    (f := QuotientAddGroup.mk' S) (g := 0)
    (balanced_ext fun m p => (QuotientAddGroup.eq_zero_iff _).2 (h m p)) x)

/-- `m ⊗ p ↦ m (s p)` for coordinates `s` on the second factor. -/
def rightCoordinates (s : P →ₗ[B] P →₀ B) : BalancedTensorProduct B M P →+ P →₀ M :=
  BalancedTensorProduct.lift
    (AddMonoidHom.mk' (fun m => (Finsupp.mapRange.addMonoidHom (AddMonoidHom.mk'
        (fun b : B => op b • m) fun b b' => by
          rw [MulOpposite.op_add, add_smul])).comp s.toAddMonoidHom)
      fun m m' => AddMonoidHom.ext fun p => Finsupp.ext fun i => by simp)
    fun m b p => Finsupp.ext fun i => by simp [mul_smul]

/-- `m ↦ m ⊗ p` on the summand of `p`. -/
def ofRightCoordinates : (P →₀ M) →+ BalancedTensorProduct B M P :=
  Finsupp.liftAddHom fun p => AddMonoidHom.flip tmulHom p

/-- The coordinates split the tensor product off the direct sum. -/
theorem ofRightCoordinates_rightCoordinates {s : P →ₗ[B] P →₀ B}
    (hs : (Finsupp.linearCombination B id).comp s = LinearMap.id)
    (x : BalancedTensorProduct B M P) : ofRightCoordinates (rightCoordinates s x) = x :=
  DFunLike.congr_fun (f := ofRightCoordinates.comp (rightCoordinates s)) (g := AddMonoidHom.id _)
    (balanced_ext fun m p => by
      show Finsupp.liftAddHom (fun p => AddMonoidHom.flip tmulHom p)
        (Finsupp.mapRange (fun b : B => op b • m) (zero_smul _ m) (s p)) = tmulHom m p
      rw [Finsupp.liftAddHom_apply, Finsupp.sum_mapRange_index fun p => map_zero _]
      conv_rhs => rw [← LinearMap.id_apply (R := B) p, ← hs, LinearMap.comp_apply,
        Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
      exact Finset.sum_congr rfl fun i _ => tmulHom_smul m _ i) x

/-- `m ⊗ p ↦ (s m) p` for coordinates `s` on the first factor. -/
def leftCoordinates (s : M →ₗ[Bᵐᵒᵖ] M →₀ Bᵐᵒᵖ) : BalancedTensorProduct B M P →+ M →₀ P :=
  BalancedTensorProduct.lift
    (AddMonoidHom.flip (AddMonoidHom.mk' (fun p => (Finsupp.mapRange.addMonoidHom
        (AddMonoidHom.mk' (fun b : Bᵐᵒᵖ => unop b • p) fun b b' => by
          rw [MulOpposite.unop_add, add_smul])).comp s.toAddMonoidHom)
      fun p p' => AddMonoidHom.ext fun m => Finsupp.ext fun i => by simp))
    fun m b p => Finsupp.ext fun i => by simp [mul_smul]

/-- `p ↦ m ⊗ p` on the summand of `m`. -/
def ofLeftCoordinates : (M →₀ P) →+ BalancedTensorProduct B M P :=
  Finsupp.liftAddHom fun m => tmulHom m

/-- The coordinates split the tensor product off the direct sum. -/
theorem ofLeftCoordinates_leftCoordinates {s : M →ₗ[Bᵐᵒᵖ] M →₀ Bᵐᵒᵖ}
    (hs : (Finsupp.linearCombination Bᵐᵒᵖ id).comp s = LinearMap.id)
    (x : BalancedTensorProduct B M P) : ofLeftCoordinates (leftCoordinates s x) = x :=
  DFunLike.congr_fun (f := ofLeftCoordinates.comp (leftCoordinates s)) (g := AddMonoidHom.id _)
    (balanced_ext fun m p => by
      show Finsupp.liftAddHom (fun m => tmulHom m)
        (Finsupp.mapRange (fun b : Bᵐᵒᵖ => unop b • p) (zero_smul _ p) (s m)) = tmulHom m p
      rw [Finsupp.liftAddHom_apply, Finsupp.sum_mapRange_index fun p => map_zero _]
      conv_rhs => rw [← LinearMap.id_apply (R := Bᵐᵒᵖ) m, ← hs, LinearMap.comp_apply,
        Finsupp.linearCombination_apply, Finsupp.sum, map_sum, AddMonoidHom.finsetSum_apply]
      exact Finset.sum_congr rfl fun i _ => (tmulHom_smul i _ p).symm) x

/-- A pair of maps with zero composite is exact when it is, compatibly, a direct summand of a
direct sum of copies of an exact pair. -/
theorem exact_of_coordinates {ι X Y Z X' Y' Z' : Type*} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup Z] [AddCommGroup X'] [AddCommGroup Y'] [AddCommGroup Z'] {f : X →+ Y}
    {g : Y →+ Z} (h : Function.Exact f g) {f' : X' →+ Y'} {g' : Y' →+ Z'}
    (h' : ∀ x, g' (f' x) = 0) (c : Y' →+ ι →₀ Y) (d : Z' →+ ι →₀ Z) (o : (ι →₀ X) →+ X')
    (q : (ι →₀ Y) →+ Y') (hq : ∀ y, q (c y) = y) (hd : ∀ y i, d (g' y) i = g (c y i))
    (ho : ∀ i x, f' (o (Finsupp.single i x)) = q (Finsupp.single i (f x))) :
    Function.Exact f' g' := by
  classical
  refine fun y => ⟨fun hy => ?_, ?_⟩
  · have hc : ∀ i, g (c y i) = 0 := fun i => by rw [← hd, hy, map_zero, Finsupp.zero_apply]
    choose φ hφ using fun i => (h (c y i)).1 (hc i)
    refine ⟨∑ i ∈ (c y).support, o (Finsupp.single i (φ i)), ?_⟩
    rw [map_sum]
    simp only [ho, hφ]
    rw [← map_sum]
    exact (congrArg q (Finsupp.sum_single (c y))).trans (hq y)
  · rintro ⟨x, rfl⟩
    exact h' x

end Coordinates

/-! ### Graded bimodules -/

variable {k : Type w} [CommRing k] {A B C : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  [Ring C] [Algebra k C] {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B}
  {𝒞 : ℤ → Submodule k C} {Λ : Type v} [AddCommGroupWithOne Λ] [DecidableEq Λ] [GradedAlgebra ℬ]

/-- Tensoring on the right with a bimodule that is projective over the middle algebra is exact. -/
theorem exact_map_app {G G' G'' : GradedBimodule 𝒜 ℬ Λ} {f : G ⟶ G'} {g : G' ⟶ G''}
    (h : Function.Exact f.1 g.1) (H : GradedBimodule ℬ 𝒞 Λ) [hH : Module.Projective B H.carrier] :
    Function.Exact (((tensorOver 𝒜 ℬ 𝒞 Λ).map f).app H).1
      (((tensorOver 𝒜 ℬ 𝒞 Λ).map g).app H).1 := by
  obtain ⟨s, hs⟩ := Module.projective_def'.1 hH
  refine exact_of_coordinates h (f' := tensorOverFun f (𝟙 H)) (g' := tensorOverFun g (𝟙 H))
    (DFunLike.congr_fun (f := (tensorOverFun g (𝟙 H)).comp (tensorOverFun f (𝟙 H))) (g := 0)
      (balanced_ext fun m p => ?_))
    (rightCoordinates s) (rightCoordinates s) ofRightCoordinates ofRightCoordinates
    (ofRightCoordinates_rightCoordinates hs) (fun y i => ?_) fun i m => ?_
  · show tmulHom (g.1 (f.1 m)) p = 0
    rw [h.apply_apply_eq_zero, map_zero, AddMonoidHom.zero_apply]
  · exact DFunLike.congr_fun
      (f := (Finsupp.applyAddHom i).comp ((rightCoordinates s).comp (tensorOverFun g (𝟙 H))))
      (g := g.1.comp ((Finsupp.applyAddHom i).comp (rightCoordinates s)))
      (balanced_ext fun m p => (g.2.2.1 (op (s p i)) m).symm) y
  · simp only [ofRightCoordinates, Finsupp.liftAddHom_apply_single]
    rfl

/-- Tensoring on the left with a bimodule that is projective over the middle algebra is exact. -/
theorem exact_obj_map (G : GradedBimodule 𝒜 ℬ Λ) [hG : Module.Projective Bᵐᵒᵖ G.carrier]
    {H H' H'' : GradedBimodule ℬ 𝒞 Λ} {f : H ⟶ H'} {g : H' ⟶ H''}
    (h : Function.Exact f.1 g.1) :
    Function.Exact (((tensorOver 𝒜 ℬ 𝒞 Λ).obj G).map f).1
      (((tensorOver 𝒜 ℬ 𝒞 Λ).obj G).map g).1 := by
  obtain ⟨s, hs⟩ := Module.projective_def'.1 hG
  refine exact_of_coordinates h (f' := tensorOverFun (𝟙 G) f) (g' := tensorOverFun (𝟙 G) g)
    (DFunLike.congr_fun (f := (tensorOverFun (𝟙 G) g).comp (tensorOverFun (𝟙 G) f)) (g := 0)
      (balanced_ext fun m p => ?_))
    (leftCoordinates s) (leftCoordinates s) ofLeftCoordinates ofLeftCoordinates
    (ofLeftCoordinates_leftCoordinates hs) (fun y i => ?_) fun i m => ?_
  · show tmulHom m (g.1 (f.1 p)) = 0
    rw [h.apply_apply_eq_zero, map_zero]
  · exact DFunLike.congr_fun
      (f := (Finsupp.applyAddHom i).comp ((leftCoordinates s).comp (tensorOverFun (𝟙 G) g)))
      (g := g.1.comp ((Finsupp.applyAddHom i).comp (leftCoordinates s)))
      (balanced_ext fun m p => (g.2.1 (unop (s m i)) p).symm) y
  · simp only [ofLeftCoordinates, Finsupp.liftAddHom_apply_single]
    rfl

variable (G : GradedBimodule 𝒜 ℬ Λ) (H : GradedBimodule ℬ 𝒞 Λ)

/-- Tensoring with a bimodule that is projective over the middle algebra keeps left projective
bimodules left projective. -/
theorem projective_left [hG : Module.Projective A G.carrier] [hH : Module.Projective B H.carrier] :
    Module.Projective A (((tensorOver 𝒜 ℬ 𝒞 Λ).obj G).obj H).carrier := by
  obtain ⟨s, hs⟩ := Module.projective_def'.1 hH
  have : Module.Projective A (H.carrier →₀ G.carrier) := by
    classical
    exact .of_equiv (finsuppLequivDFinsupp A).symm
  let c : BalancedTensorProduct B G.carrier H.carrier →+ H.carrier →₀ G.carrier :=
    rightCoordinates s
  let o : (H.carrier →₀ G.carrier) →+ BalancedTensorProduct B G.carrier H.carrier :=
    ofRightCoordinates
  let := leftModule G H
  let i : BalancedTensorProduct B G.carrier H.carrier →ₗ[A] H.carrier →₀ G.carrier :=
    { toFun := c
      map_add' := map_add c
      map_smul' := fun a => DFunLike.congr_fun (f := c.comp (leftAct G H a))
        (g := (DistribSMul.toAddMonoidHom _ a).comp c)
        (balanced_ext fun m p => Finsupp.ext fun i => (smul_comm a (op (s p i)) m).symm) }
  let q : (H.carrier →₀ G.carrier) →ₗ[A] BalancedTensorProduct B G.carrier H.carrier :=
    { toFun := o
      map_add' := map_add o
      map_smul' := fun a => DFunLike.congr_fun (f := o.comp (DistribSMul.toAddMonoidHom _ a))
        (g := (leftAct G H a).comp o) (Finsupp.addHom_ext fun i m => by
          show o (a • Finsupp.single i m) = leftAct G H a (o (Finsupp.single i m))
          simp only [o, ofRightCoordinates, Finsupp.smul_single, Finsupp.liftAddHom_apply_single]
          rfl) }
  exact Module.Projective.of_split i q (LinearMap.ext (ofRightCoordinates_rightCoordinates hs))

/-- Tensoring with a right projective bimodule takes bimodules that are projective over the middle
algebra to right projective ones. -/
theorem projective_right [hG : Module.Projective Bᵐᵒᵖ G.carrier]
    [hH : Module.Projective Cᵐᵒᵖ H.carrier] :
    Module.Projective Cᵐᵒᵖ (((tensorOver 𝒜 ℬ 𝒞 Λ).obj G).obj H).carrier := by
  obtain ⟨s, hs⟩ := Module.projective_def'.1 hG
  have : Module.Projective Cᵐᵒᵖ (G.carrier →₀ H.carrier) := by
    classical
    exact .of_equiv (finsuppLequivDFinsupp Cᵐᵒᵖ).symm
  let d : BalancedTensorProduct B G.carrier H.carrier →+ G.carrier →₀ H.carrier :=
    leftCoordinates s
  let o : (G.carrier →₀ H.carrier) →+ BalancedTensorProduct B G.carrier H.carrier :=
    ofLeftCoordinates
  let : Module Cᵐᵒᵖ (BalancedTensorProduct B G.carrier H.carrier) := rightModule
  let i : BalancedTensorProduct B G.carrier H.carrier →ₗ[Cᵐᵒᵖ] G.carrier →₀ H.carrier :=
    { toFun := d
      map_add' := map_add d
      map_smul' := fun c => DFunLike.congr_fun (f := d.comp (rightAct c))
        (g := (DistribSMul.toAddMonoidHom _ c).comp d)
        (balanced_ext fun m p => Finsupp.ext fun i => smul_comm (unop (s m i)) c p) }
  let q : (G.carrier →₀ H.carrier) →ₗ[Cᵐᵒᵖ] BalancedTensorProduct B G.carrier H.carrier :=
    { toFun := o
      map_add' := map_add o
      map_smul' := fun c => DFunLike.congr_fun (f := o.comp (DistribSMul.toAddMonoidHom _ c))
        (g := (rightAct c).comp o) (Finsupp.addHom_ext fun i p => by
          show o (c • Finsupp.single i p) = rightAct c (o (Finsupp.single i p))
          simp only [o, ofLeftCoordinates, Finsupp.smul_single, Finsupp.liftAddHom_apply_single]
          rfl) }
  exact Module.Projective.of_split i q (LinearMap.ext (ofLeftCoordinates_leftCoordinates hs))

/-- The tensor product of two bimodules that are finitely generated from the left is so. -/
theorem finite_left [hG : Module.Finite A G.carrier] [hH : Module.Finite B H.carrier] :
    Module.Finite A (((tensorOver 𝒜 ℬ 𝒞 Λ).obj G).obj H).carrier := by
  obtain ⟨n, e, he⟩ := Module.Finite.exists_fin' B H.carrier
  let q : (Fin n → G.carrier) →+ BalancedTensorProduct B G.carrier H.carrier :=
    AddMonoidHom.mk' (fun v => ∑ i, tmulHom (v i) (e (Pi.single i 1))) fun v v' => by
      simp [Finset.sum_add_distrib]
  let := leftModule G H
  let q' : (Fin n → G.carrier) →ₗ[A] BalancedTensorProduct B G.carrier H.carrier :=
    { toFun := q
      map_add' := map_add q
      map_smul' := fun a v => (map_sum (leftAct G H a) (fun i => tmulHom (v i) (e (Pi.single i 1)))
        Finset.univ).symm }
  refine Module.Finite.of_surjective q' (mem_of_tmul (S := q.range) fun m p => ?_)
  obtain ⟨c, rfl⟩ := he p
  refine ⟨fun i => op (c i) • m, ?_⟩
  have hc : c = ∑ i, c i • (Pi.single i 1 : Fin n → B) := by
    simp [← Pi.single_smul, Finset.univ_sum_single]
  have he' : e c = ∑ i, c i • e (Pi.single i 1) := by
    conv_lhs => rw [hc]
    simp only [map_sum, map_smul]
  rw [he', map_sum]
  show ∑ i, tmulHom (op (c i) • m) (e (Pi.single i 1)) = _
  exact Finset.sum_congr rfl fun i _ => tmulHom_smul m (c i) (e (Pi.single i 1))

/-- The tensor product of two bimodules that are finitely generated from the right is so. -/
theorem finite_right [hG : Module.Finite Bᵐᵒᵖ G.carrier] [hH : Module.Finite Cᵐᵒᵖ H.carrier] :
    Module.Finite Cᵐᵒᵖ (((tensorOver 𝒜 ℬ 𝒞 Λ).obj G).obj H).carrier := by
  obtain ⟨n, e, he⟩ := Module.Finite.exists_fin' Bᵐᵒᵖ G.carrier
  let q : (Fin n → H.carrier) →+ BalancedTensorProduct B G.carrier H.carrier :=
    AddMonoidHom.mk' (fun v => ∑ i, tmulHom (e (Pi.single i 1)) (v i)) fun v v' => by
      simp [Finset.sum_add_distrib]
  let : Module Cᵐᵒᵖ (BalancedTensorProduct B G.carrier H.carrier) := rightModule
  let q' : (Fin n → H.carrier) →ₗ[Cᵐᵒᵖ] BalancedTensorProduct B G.carrier H.carrier :=
    { toFun := q
      map_add' := map_add q
      map_smul' := fun c v => (map_sum (rightAct c) (fun i => tmulHom (e (Pi.single i 1)) (v i))
        Finset.univ).symm }
  refine Module.Finite.of_surjective q' (mem_of_tmul (S := q.range) fun m p => ?_)
  obtain ⟨c, rfl⟩ := he m
  refine ⟨fun i => unop (c i) • p, ?_⟩
  have hc : c = ∑ i, c i • (Pi.single i 1 : Fin n → Bᵐᵒᵖ) := by
    simp [← Pi.single_smul, Finset.univ_sum_single]
  have he' : e c = ∑ i, c i • e (Pi.single i 1) := by
    conv_lhs => rw [hc]
    simp only [map_sum, map_smul]
  rw [he', map_sum, AddMonoidHom.finsetSum_apply]
  show ∑ i, tmulHom (e (Pi.single i 1)) (unop (c i) • p) = _
  exact Finset.sum_congr rfl fun i _ =>
    (tmulHom_smul (e (Pi.single i 1)) (unop (c i)) p).symm

/-- The tensor product of two sweet bimodules over the middle algebra is sweet. -/
theorem isSweetBimodule_tensorOver (hG : IsSweetBimodule A B G.carrier)
    (hH : IsSweetBimodule B C H.carrier) :
    IsSweetBimodule A C (((tensorOver 𝒜 ℬ 𝒞 Λ).obj G).obj H).carrier := by
  have := hG.finite_left
  have := hG.projective_left
  have := hG.finite_right
  have := hG.projective_right
  have := hH.finite_left
  have := hH.projective_left
  have := hH.finite_right
  have := hH.projective_right
  exact ⟨finite_left G H, projective_left G H, finite_right G H, projective_right G H⟩

end Checks.SweetBimodules
