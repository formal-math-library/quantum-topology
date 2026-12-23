/-
The map of a cobordism on Khovanov homology up to sign, and direct summands from retractions.
-/
import Canon.Bridge.Proofs.LevineZemke.Assembly
import Canon.Bridge.Proofs.LevineZemke.Concordance.Euler

/-!
# The map of a cobordism up to sign

All movies that present one link cobordism between chosen diagrams induce one map on Khovanov
homology up to sign, of bidegree `(0, 0)` for a concordance.  A map with a left inverse up to sign
carries a part onto a direct summand.

## Main results

* `ClarkMorrisonWalker.IsPresentedBy.homologyMap_eq_or_neg`: the map up to sign;
* `ClarkMorrisonWalker.IsPresentedBy.map_part_le`: the bidegree of a concordance;
* `Submodule.exists_disjoint_sup_map_eq_of_comp`: the direct summand.
-/

noncomputable section

open CategoryTheory
open scoped Manifold TensorProduct
open BarNatan (OrientedTangleDiagram Movie khovanovTQFT GradedModuleCatB)

/-- The image of a part under a map with a left inverse up to sign that respects the parts has a
complement in the part of the target. -/
theorem Submodule.exists_disjoint_sup_map_eq_of_comp {R V W : Type*} [Ring R] [AddCommGroup V]
    [Module R V] [AddCommGroup W] [Module R W] {f : V →ₗ[R] W} {g : W →ₗ[R] V}
    {P : Submodule R V} {Q : Submodule R W} (hf : P.map f ≤ Q) (hg : Q.map g ≤ P)
    (h : (∀ a, g (f a) = a) ∨ ∀ a, g (f a) = -a) :
    ∃ S : Submodule R W, Disjoint (P.map f) S ∧ P.map f ⊔ S = Q := by
  refine ⟨Q ⊓ LinearMap.ker g, ?_, le_antisymm (sup_le hf inf_le_left) fun x hx => ?_⟩
  · rw [Submodule.disjoint_def]
    rintro x ⟨a, -, rfl⟩ ⟨-, ha⟩
    rcases h with h | h
    · rw [show a = 0 from (h a).symm.trans ha, map_zero]
    · rw [show a = 0 from neg_eq_zero.1 ((h a).symm.trans ha), map_zero]
  · have hgx : g x ∈ P := hg ⟨x, hx, rfl⟩
    rcases h with h | h
    · refine Submodule.mem_sup.2 ⟨f (g x), ⟨g x, hgx, rfl⟩, x - f (g x),
        ⟨sub_mem hx (hf ⟨g x, hgx, rfl⟩), ?_⟩, add_sub_cancel _ _⟩
      simp [h]
    · refine Submodule.mem_sup.2 ⟨f (-g x), ⟨-g x, neg_mem hgx, rfl⟩, x - f (-g x),
        ⟨sub_mem hx (hf ⟨-g x, neg_mem hgx, rfl⟩), ?_⟩, add_sub_cancel _ _⟩
      simp [h]

namespace ClarkMorrisonWalker

open Knot.LinkCobordism

/-- Two maps whose base changes agree up to signs agree up to the product of the signs. -/
theorem eq_zsmul_of_baseChange {V W : ModuleCat.{0} ℤ} (f g : V →ₗ[ℤ] W) (ε ε' : ℤˣ)
    (h : ∀ x, (ε : ℤ) • f.baseChange GaussianInt x = (ε' : ℤ) • g.baseChange GaussianInt x)
    (a : V) : f a = ((ε * ε' : ℤˣ) : ℤ) • g a := by
  have e := congrArg (fun y => TensorProduct.lid ℤ W
    ((({ toFun := fun z : GaussianInt => z.re
         map_add' := fun _ _ => rfl
         map_smul' := fun k z => by simp } : GaussianInt →ₗ[ℤ] ℤ)).rTensor W y)) (h (1 ⊗ₜ a))
  simp only [map_zsmul, LinearMap.baseChange_tmul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
    LinearMap.coe_mk, AddHom.coe_mk, Zsqrtd.re_one] at e
  erw [one_smul, one_smul] at e
  rw [Units.val_mul, mul_smul, ← e, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
    one_smul]

variable {n n' : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n'} {A : DiagramChoice L}
  {B : DiagramChoice L'} {C : Knot.LinkCobordism L L'} {m m' : Movie A.diagram B.diagram}

/-- **Any two movies that present one cobordism induce the same map up to sign.** -/
theorem IsPresentedBy.homologyMap_eq_or_neg
    (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
    (hm : IsPresentedBy A B C m) (hm' : IsPresentedBy A B C m') :
    let Kh := fun {X Y : OrientedTangleDiagram []} (m : Movie X Y) (i : ℤ) =>
      m.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so i
    (∀ i : ℤ, Kh m i = Kh m' i) ∨ ∀ i : ℤ, Kh m i = -Kh m' i := by
  intro Kh
  obtain ⟨κ, hκ⟩ := Canon.ClarkMorrisonWalker.exists_drawnComparison
  obtain ⟨J, S, -, hS, hiso⟩ := hm
  obtain ⟨J', S', -, hS', hiso'⟩ := hm'
  let V := stepValues_of_hasStepReading (hasStepReading_of_thirdMove hasMoveStepReading_r3)
  obtain ⟨φ, hφ⟩ := (V.movie m _ J _ S hS).1
  obtain ⟨Φ, hv, -⟩ := (V.movie m _ J _ S hS).2 φ hφ
  have hv' : S'.toSlab.IsDisorientedValue A.frame.toDrawing B.frame.toDrawing Φ :=
    (hv.of_isotopic (isIsotopicRelBoundary_carried hiso).symm).of_isotopic
      (isIsotopicRelBoundary_carried hiso')
  obtain ⟨ε, hε⟩ := exists_sign_recordHomologyEquiv so hκ hS (V.movie m _ J _ S hS).2
    (isMovieValue_readClass hS hv)
  obtain ⟨ε', hε'⟩ := exists_sign_recordHomologyEquiv so hκ hS' (V.movie m' _ J' _ S' hS').2
    (isMovieValue_readClass hS' hv')
  have h : ∀ i a, (Kh m i).hom a = ((ε * ε' : ℤˣ) : ℤ) • (Kh m' i).hom a :=
    fun i a => eq_zsmul_of_baseChange _ _ ε ε' (fun x => by
      obtain ⟨y, rfl⟩ := (recordHomologyEquiv so κ A.diagram A.frame i).surjective x
      rw [← hε i y, ← hε' i y]) a
  rcases Int.units_eq_one_or (ε * ε') with e | e
  · refine Or.inl fun i => ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
    exact (h i a).trans (by rw [e, Units.val_one, one_smul])
  · refine Or.inr fun i => ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
    exact (h i a).trans (by rw [e, Units.val_neg, Units.val_one]; exact neg_one_zsmul _)

/-- **The map of a concordance has bidegree `(0, 0)`.** -/
theorem IsPresentedBy.map_part_le
    (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
    (hC : C.IsConcordance) (hm : IsPresentedBy A B C m) (i j : ℤ) :
    (BarNatan.khovanovHomologyPart A.diagram Fin.instLinearOrder (so A.diagram) i j).map
        (m.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so i).hom ≤
      BarNatan.khovanovHomologyPart B.diagram Fin.instLinearOrder (so B.diagram) i j := by
  obtain ⟨J, S, -, hS, hiso⟩ := hm
  have h₀ := Knot.Link.Isotopy.isTrackOf_track A.isotopy A.components fun _ _ => rfl
  have h₁ := Knot.Link.Isotopy.isTrackOf_track B.isotopy B.components fun _ _ => rfl
  have hS0 : AlgebraicTopology.eulerCharacteristic S.surface = 0 :=
    ((eulerCharacteristic_toSlab S).symm.trans
      ((Canon.LinkCobordism.eulerCharacteristic_eq_of_isotopic A.frame.toDrawing
        B.frame.toDrawing (isIsotopicRelBoundary_carried hiso)).trans
          (eulerCharacteristic_toSlab _))).trans (hC.eulerCharacteristic_tracks h₀ h₁)
  have a := ((BarNatan.khovanovHomology_functorial_up_to_sign_proved so).1 _ _ _ _ S).1 m J hS i j
  rwa [hS0, add_zero] at a

end ClarkMorrisonWalker

end
