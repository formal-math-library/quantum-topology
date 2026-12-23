import Canon.Lemmas.DefectTQFT.GModular.Anomaly
import Canon.Lemmas.TensorCat.PivotalFunctorDim

/-!
# The action of the group on Kirby colours and on curls of degree one

* `DefectTQFT.GModular.scalarTrace_map`: the functors of the action of a `G`-ribbon category
  preserve traces.
* `DefectTQFT.GModular.exists_equiv_action`: they carry the Kirby colour of degree `a` to that of
  degree `g * a * g⁻¹`.
* `DefectTQFT.GModular.map_trivialBraiding`: they preserve the braiding of the neutral component.
* `DefectTQFT.GModular.neutralTwistScalar_action`: they preserve the twists of its simple objects,
  so that the Gauss sums do not depend on a conjugation.
-/

universe w w' v u

noncomputable section

namespace DefectTQFT.GModular

open CategoryTheory MonoidalCategory TensorCat
open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] (S : BraidedGCrossed k G C)

/-- The scalars are the endomorphisms of the translate of an object with scalar
endomorphisms. -/
theorem bijective_algebraMap_end_action (g : G) {X : C}
    (h : Function.Bijective (algebraMap k (End X))) :
    Function.Bijective (algebraMap k (End ((S.action.F g).obj X))) := by
  refine bijective_algebraMap_end_of_forall_exists_smul (fun h0 => ?_) fun f => ?_
  · refine id_ne_zero_of_bijective_algebraMap h ((S.action.F g).map_injective ?_)
    have hz : (S.action.F g).map (0 : X ⟶ X) = 0 := by
      have h2 := S.map_add g (0 : X ⟶ X) 0
      rw [add_zero] at h2
      exact left_eq_add.1 h2
    rw [(S.action.F g).map_id, hz, h0]
  · obtain ⟨f', rfl⟩ := (S.action.F g).map_surjective f
    obtain ⟨c, rfl⟩ := TensorCat.exists_smul_id_eq h f'
    exact ⟨c, by rw [S.map_smul, (S.action.F g).map_id]⟩

/-- The action carries the braiding of the neutral component to itself. -/
theorem map_trivialBraiding (g : G) (X : C) (hX : S.grading.component 1 X)
    (hX' : S.grading.component 1 ((S.action.F g).obj X)) (Y : C) :
    (S.action.F g).map (S.trivialBraiding X hX Y).hom ≫ δ (S.action.F g) Y X =
      δ (S.action.F g) X Y ≫
        (S.trivialBraiding ((S.action.F g).obj X) hX' ((S.action.F g).obj Y)).hom := by
  have hg : g * 1 * g⁻¹ = 1 := by simp
  have h := S.braiding_action g 1 X hX Y
  have hc := S.braiding_comp_eqToHom hg _ (S.map_component g 1 X hX) hX'
    ((S.action.F g).obj Y)
  have hn := δ_natural_left (S.action.F g) (S.action.unitIso.hom.app Y) X
  dsimp only [Functor.id_obj, Functor.comp_obj] at hn h hc
  rw [S.action.γ_app_one g Y, comp_whiskerRight,
    S.action.γ_congr hg (rfl : g = g) Y] at h
  simp only [comp_whiskerRight, Category.assoc] at h
  rw [BraidedGCrossed.trivialBraiding_hom, BraidedGCrossed.trivialBraiding_hom,
    Functor.map_comp, Category.assoc, ← hn, ← hc, S.action.unitIso_hom_app_F g Y]
  simp only [comp_whiskerRight, Category.assoc]
  rw [← cancel_mono (eqToHom (congrArg (fun m => (S.action.F m).obj Y) (mul_one g).symm) ▷
    (S.action.F g).obj X)]
  simp only [Category.assoc]
  rw [h]
  simp only [← comp_whiskerRight, eqToHom_trans]

variable [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  {S} (hS : S.IsGModular)

include hS

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The action of a `G`-modular category preserves traces. -/
theorem scalarTrace_map (g : G) {X : C} (f : X ⟶ X) :
    PivotalCategoryB.scalarTrace k ((S.action.F g).map f) =
      PivotalCategoryB.scalarTrace k f := by
  have hU := hS.1.unit_end
  rw [PivotalCategoryB.scalarTrace, (hS.2.2.1.isPivotalFunctor g).leftTrace_map,
    ← endScalar_smul_id_eq hU (PivotalCategoryB.leftTrace f), S.map_smul,
    (S.action.F g).map_id, Linear.smul_comp, Category.id_comp, Linear.comp_smul,
    Functor.Monoidal.ε_η, endScalar_smul_id k (id_ne_zero_of_bijective_algebraMap hU)]
  rfl

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The action of a `G`-modular category preserves dimensions. -/
theorem scalarDim_action (g : G) (X : C) :
    PivotalCategoryB.scalarDim k ((S.action.F g).obj X) = PivotalCategoryB.scalarDim k X := by
  rw [PivotalCategoryB.scalarDim_eq_scalarTrace_id, PivotalCategoryB.scalarDim_eq_scalarTrace_id,
    ← scalarTrace_map hS g (𝟙 X), (S.action.F g).map_id]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The translates of a representative family of degree `a` are, up to isomorphism and
renumbering, a representative family of degree `g * a * g⁻¹`, with the same dimensions. -/
theorem exists_equiv_action (g a : G) {n n' : ℕ} {I : Fin n → C} {J : Fin n' → C}
    (hI : S.grading.IsRepresentativeSimples k a I)
    (hJ : S.grading.IsRepresentativeSimples k (g * a * g⁻¹) J) :
    ∃ e : Fin n ≃ Fin n', ∀ i, Nonempty ((S.action.F g).obj (I i) ≅ J (e i)) ∧
      PivotalCategoryB.scalarDim k (J (e i)) = PivotalCategoryB.scalarDim k (I i) := by
  have := hS.1.finite_hom
  obtain ⟨e, he⟩ := exists_equiv_of_forall_exists_iso
    (P := fun X => S.grading.component (g * a * g⁻¹) X ∧
      Function.Bijective (algebraMap k (End X)))
    (S := fun i => (S.action.F g).obj (I i)) (S' := J)
    (fun i => ⟨S.map_component g a _ (hI.mem i),
      bijective_algebraMap_end_action S g (hI.end_scalar i)⟩)
    (fun i j ⟨u⟩ => KirbyColour.eq_of_iso hI ((S.action.F g).preimageIso u))
    (fun X hX => by
      have hd : S.grading.component a ((S.action.F g⁻¹).obj X) := by
        have h' := S.map_component g⁻¹ _ X hX.1
        rwa [show g⁻¹ * (g * a * g⁻¹) * g⁻¹⁻¹ = a by group] at h'
      obtain ⟨i, ⟨u⟩⟩ := KirbyColour.exists_iso_member hI hd
        (bijective_algebraMap_end_action S g⁻¹ hX.2)
      exact ⟨i, ⟨((S.action.invCompIso g).app X).symm ≪≫ (S.action.F g).mapIso u⟩⟩)
    (fun i => ⟨hJ.mem i, hJ.end_scalar i⟩) (fun _ _ h => KirbyColour.eq_of_iso hJ h.some)
    (fun _ h => KirbyColour.exists_iso_member hJ h.1 h.2)
  refine ⟨e, fun i => ⟨he i, ?_⟩⟩
  rw [← PivotalCategoryB.scalarDim_eq_of_iso k (he i).some, scalarDim_action hS]

/-- The action of a `G`-modular category preserves the twists of the simple objects of
degree `1`. -/
theorem neutralTwistScalar_action (g : G) {X : C} (hX : S.grading.component 1 X)
    (hX' : S.grading.component 1 ((S.action.F g).obj X))
    (hend : Function.Bijective (algebraMap k (End X))) :
    neutralTwistScalar S ((S.action.F g).obj X) hX' = neutralTwistScalar S X hX := by
  have hU := hS.1.unit_end
  have := hS.2.1
  have hd : PivotalCategoryB.scalarDim k X ≠ 0 :=
    hS.1.scalarDim_ne_zero (id_ne_zero_of_bijective_algebraMap hend)
      fun f => (TensorCat.exists_smul_id_eq hend f).imp fun _ hc => hc.symm
  refine mul_right_cancel₀ hd ?_
  rw [← scalarTrace_trivialBraiding_self hU hX hend, ← scalarTrace_map hS g,
    ← scalarDim_action hS g X,
    ← scalarTrace_trivialBraiding_self hU hX' (bijective_algebraMap_end_action S g hend)]
  have h := map_trivialBraiding S g X hX hX' X
  calc PivotalCategoryB.scalarTrace k
        (S.trivialBraiding ((S.action.F g).obj X) hX' ((S.action.F g).obj X)).hom
      = PivotalCategoryB.scalarTrace k (μ (S.action.F g) X X ≫ δ (S.action.F g) X X ≫
          (S.trivialBraiding ((S.action.F g).obj X) hX' ((S.action.F g).obj X)).hom) := by
        rw [Functor.Monoidal.μ_δ_assoc]
    _ = _ := by
        rw [← h, PivotalCategoryB.scalarTrace_comp_comm, Category.assoc,
          Functor.Monoidal.δ_μ, Category.comp_id]

end DefectTQFT.GModular
