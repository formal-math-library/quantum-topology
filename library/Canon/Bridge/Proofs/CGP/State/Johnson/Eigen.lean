import Canon.Bridge.Proofs.CGP.State.Johnson.SlideTrace
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.ModelNetwork

/-!
# A joint eigen-submodule at the ends of a line

Endomorphisms of the colours at different ends of a line commute. Finitely many commuting
endomorphisms of a weight module that is not zero have a joint eigen-submodule that is not zero;
for isomorphisms the eigenvalues are not zero, and the submodule has the degree of the module.

## Main results

* `Canon.UnrolledWeightModule.exists_eigenModule`
* `Canon.UnrolledWeightModule.exists_eigenModule_line`
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits

namespace Canon.SlicedTangle

universe v u w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {κ : Type w}
  {F : κ → C} (f g : ∀ c, F c ⟶ F c)

/-- Endomorphisms at different ends commute. -/
lemma lineInsert_commute : ∀ (s : List (TangleEnd κ)) {i j : ℕ}, i ≠ j →
    lineInsert f s i ≫ lineInsert g s j = lineInsert g s j ≫ lineInsert f s i
  | [], _, _, _ => by simp [lineInsert]
  | _ :: _, 0, 0, h => absurd rfl h
  | _ :: _, 0, _ + 1, _ => (tensorHom_comp_tensorHom _ _ _ _).trans
    (.trans (by simp) (tensorHom_comp_tensorHom _ _ _ _).symm)
  | _ :: _, _ + 1, 0, _ => (tensorHom_comp_tensorHom _ _ _ _).trans
    (.trans (by simp) (tensorHom_comp_tensorHom _ _ _ _).symm)
  | _ :: s, i + 1, j + 1, h => (tensorHom_comp_tensorHom _ _ _ _).trans
    ((congrArg (_ ⊗ₘ ·) (lineInsert_commute s (i := i) (j := j) (by omega))).trans
      (tensorHom_comp_tensorHom _ _ _ _).symm)

end Canon.SlicedTangle

namespace Canon.UnrolledWeightModule

open UnrolledQuantumGroup SlicedTangle

variable {r : ℕ} [r.AtLeastTwo]

/-- A morphism that dies in `g` factors through the kernel of `g`. -/
lemma exists_kerLift {Z X Y : UnrolledWeightModule r} (g : X ⟶ Y) (h : Z ⟶ X) (hh : h ≫ g = 0) :
    ∃ k : Z ⟶ kerModule g, k ≫ kerInclusion g = h := by
  have hm : ∀ x, linearMap h x ∈ LinearMap.ker (linearMap g) := fun x =>
    LinearMap.congr_fun (congrArg linearMap hh) x
  exact ⟨ObjectProperty.homMk ⟨FGModuleCat.ofHom ((linearMap h).codRestrict _ hm),
    fun u => LinearMap.ext fun x => Subtype.ext (linearMap_comm h u x)⟩, rfl⟩

/-- **A joint eigen-submodule.**  Commuting endomorphisms of a weight module that is not zero act
by scalars on a submodule that is not zero. -/
theorem exists_eigenModule : ∀ {n : ℕ} {Y : UnrolledWeightModule r} (θ : Fin n → (Y ⟶ Y)),
    ¬ IsZero Y → (∀ i j, θ i ≫ θ j = θ j ≫ θ i) →
    ∃ (X : UnrolledWeightModule r) (ι : X ⟶ Y) (ev : Fin n → ℂ),
      ¬ IsZero X ∧ Function.Injective (linearMap ι) ∧ ∀ i, ι ≫ θ i = ev i • ι
  | 0, Y, _, hY, _ => ⟨Y, 𝟙 Y, Fin.elim0, hY, fun _ _ h => h, fun i => i.elim0⟩
  | n + 1, Y, θ, hY, hθ => by
    have := nontrivial_of_not_isZero hY
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (linearMap (θ 0) : Module.End ℂ Y.obj)
    obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
    set g := θ 0 - μ • 𝟙 Y with hg
    have hgx : linearMap g x = 0 := by
      show linearMap (θ 0) x - μ • x = 0
      rw [hx.apply_eq_smul, sub_self]
    have hinj : Function.Injective (linearMap (kerInclusion g)) := Subtype.val_injective
    have := mono_of_injective hinj
    have h0 : kerInclusion g ≫ θ 0 = μ • kerInclusion g := by
      have h := kerInclusion_comp g
      rw [hg, Preadditive.comp_sub, Linear.comp_smul, Category.comp_id, sub_eq_zero] at h
      exact h
    have hcomm : ∀ i : Fin n, (kerInclusion g ≫ θ i.succ) ≫ g = 0 := fun i => by
      rw [hg, Preadditive.comp_sub, Linear.comp_smul, Category.comp_id, Category.assoc,
        hθ, ← Category.assoc, h0, Linear.smul_comp, sub_self]
    choose θ' hθ' using fun i => exists_kerLift g _ (hcomm i)
    have hK : ¬ IsZero (kerModule g) := fun h => hx.2 (congrArg Subtype.val
      (LinearMap.congr_fun (congrArg linearMap ((IsZero.iff_id_eq_zero _).1 h))
        (⟨x, hgx⟩ : LinearMap.ker (linearMap g))))
    obtain ⟨X, ι, ev, hX, hι, hev⟩ := exists_eigenModule θ' hK fun i j => by
      rw [← cancel_mono (kerInclusion g)]
      simp only [Category.assoc, hθ', reassoc_of% hθ', hθ i.succ j.succ]
    refine ⟨X, ι ≫ kerInclusion g, Fin.cons μ ev, hX, hinj.comp hι, Fin.cases ?_ fun i => ?_⟩
    · rw [Category.assoc, h0, Linear.comp_smul, Fin.cons_zero]
    · rw [Category.assoc, ← hθ' i, ← Category.assoc, hev i, Linear.smul_comp, Fin.cons_succ]

/-- Eigenvalues of an automorphism on a submodule that is not zero are not zero. -/
lemma eigenvalue_ne_zero {X Y : UnrolledWeightModule r} {ι : X ⟶ Y} (hX : ¬ IsZero X)
    (hι : Function.Injective (linearMap ι)) {θ θ' : Y ⟶ Y} (h : θ ≫ θ' = 𝟙 _) {c : ℂ}
    (hc : ι ≫ θ = c • ι) : c ≠ 0 := fun h0 => by
  have := mono_of_injective hι
  refine hX ((IsZero.iff_id_eq_zero X).2 ((cancel_mono ι).1 ?_))
  rw [Category.id_comp, zero_comp, ← Category.comp_id ι, ← h, ← Category.assoc, hc, h0, zero_smul,
    zero_comp]

/-- A submodule has the degree of the module. -/
lemma weightDegree_of_injective {X Y : UnrolledWeightModule r} {ι : X ⟶ Y}
    (hι : Function.Injective (linearMap ι)) {d : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hY : weightDegree d Y) : weightDegree d X := fun μ hμ => by
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hμ
  refine hY μ ((Submodule.ne_bot_iff _).2 ⟨linearMap ι x, ?_, fun h => hx0 (hι
    (h.trans (map_zero _).symm))⟩)
  exact mem_weightSpace.2 ((linearMap_comm ι _ x).symm.trans
    ((congrArg _ (mem_weightSpace.1 hx)).trans (map_smul _ _ _)))

variable (r) in
/-- The twists of the colours. -/
def colourTwist (c : UnrolledWeightModule r) : (id c : UnrolledWeightModule r) ⟶ id c :=
  (RibbonCategory.twist c).hom

/-- **The eigen-submodule of the twists at the ends of a line.** -/
theorem exists_eigenModule_line {P : List (TangleEnd (UnrolledWeightModule r))}
    (hP : ∀ p ∈ P, ¬ IsZero p.1) (hP0 : weightDegree (r := r) 0 (endsObject id P)) :
    ∃ (X : UnrolledWeightModule r) (ι : X ⟶ endsObject id P) (ev : Fin P.length → ℂ),
      ¬ IsZero X ∧ weightDegree (r := r) 0 X ∧ Function.Injective (linearMap ι) ∧
        (∀ i, ev i ≠ 0) ∧ ∀ i : Fin P.length, ι ≫ lineInsert (colourTwist r) P i = ev i • ι := by
  obtain ⟨X, ι, ev, hX, hι, hev⟩ := exists_eigenModule
    (fun i : Fin P.length => lineInsert (colourTwist r) P i) (not_isZero_endsObject hP)
    fun i j => by
      rcases eq_or_ne i j with rfl | h
      · rfl
      · exact lineInsert_commute _ _ P (fun e => h (Fin.ext e))
  refine ⟨X, ι, ev, hX, weightDegree_of_injective hι hP0, hι, fun i => ?_, hev⟩
  exact eigenvalue_ne_zero hX hι (lineInsert_inv (colourTwist r)
    (fun c => (RibbonCategory.twist c).inv) (fun c => (RibbonCategory.twist c).hom_inv_id)
    (fun c => (RibbonCategory.twist c).inv_hom_id) P i) (hev i)

end Canon.UnrolledWeightModule
