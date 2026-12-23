import Canon.Lemmas.AlgebraicGeometry.FiniteQuotient.Existence
import Canon.Lemmas.ComplementaryLemmas.WeilPairing.ClassFactor
import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.Descent

/-!
# Line bundles on a quotient with an invariant trivialisation

Let `q : X → Y` be the quotient of a scheme by a group. A line bundle on `Y` whose inverse image has
a trivialisation fixed by the group is trivial. So a class of line bundles on `Y` with trivial
inverse image gives a character of the group, which is trivial only for the trivial class.

## Main definitions and results

* `ComplementaryLemmas.WeilPairing.nonempty_iso_unit_of_factor_eq_one`: descent of trivialisations.
* `ComplementaryLemmas.WeilPairing.classCharacter`: the character of a class.
* `ComplementaryLemmas.WeilPairing.eq_one_of_classCharacter_eq_one`: it determines whether the class is
  trivial.
-/

universe u

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
  AlgebraicGeometry.Scheme.Modules

noncomputable section

namespace ComplementaryLemmas.WeilPairing

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{u}} {q : X ⟶ Y} {L : Y.Modules}

theorem sectionValue_smul (e : (pullback q).obj L ⟶ SheafOfModules.unit X.ringCatSheaf)
    {U : Y.Opens} (a : Γ(Y, U)) (x : Γ(L, U)) :
    sectionValue e (a • x) = q.app U a * sectionValue e x := by
  rw [sectionValue, pullbackSection_smul, Scheme.Hom.app_eq_appLE]
  exact Hom.app_smul e _ _

theorem sectionValue_res (e : (pullback q).obj L ⟶ SheafOfModules.unit X.ringCatSheaf)
    {U V : Y.Opens} (h : V ≤ U) (x : Γ(L, U)) :
    sectionValue e (L.res h x) =
      X.presheaf.map (homOfLE (q.preimage_mono h)).op (sectionValue e x) := by
  rw [sectionValue, pullbackSection_res, ← res_pullbackSection L le_rfl (q.preimage_mono h)]
  exact (res_app e (q.preimage_mono h) _).symm

variable {G : Type*} [Group G] {σ : G →* Aut X}

/-- **Descent**: a line bundle on the quotient by a group is trivial if the group fixes a
trivialisation of its inverse image. -/
theorem nonempty_iso_unit_of_factor_eq_one (hq : IsInvariantQuotient σ q) (hL : L.IsInvertible)
    (e : (pullback q).obj L ≅ SheafOfModules.unit X.ringCatSheaf)
    (h : ∀ g, factor (hq.comp_eq g) e = 1) :
    Nonempty (L ≅ SheafOfModules.unit Y.ringCatSheaf) := by
  -- generators whose function is one
  have hw (y : Y) : ∃ (U : Y.Opens) (_ : y ∈ U) (w : Γ(L, U)), IsGenerator L w ∧
      sectionValue e.hom w = 1 := by
    obtain ⟨U, hU, l, hl⟩ := hL.exists_isGenerator y
    have hu := isUnit_sectionValue hL e hl
    have hinv (g : G) : (hq.isStableOpen U).translate g (sectionValue e.hom l) =
        sectionValue e.hom l := by
      refine (appLE_sectionValue (hq.comp_eq g) e l).trans ?_
      rw [h, Units.val_one, map_one, mul_one]
    have hinv' (g : G) : (hq.isStableOpen U).translate g ↑hu.unit⁻¹ = ↑hu.unit⁻¹ := by
      refine hu.mul_right_cancel ?_
      refine (congrArg (_ * ·) (hinv g).symm).trans ?_
      rw [← map_mul, IsUnit.val_inv_mul, map_one]
    obtain ⟨b, hb⟩ := hq.exists_app_eq U _ (IsStableOpen.mem_invariantSections.2 hinv')
    obtain ⟨b', hb'⟩ := hq.exists_app_eq U (sectionValue e.hom l)
      (IsStableOpen.mem_invariantSections.2 hinv)
    have hbu : IsUnit b := IsUnit.of_mul_eq_one b' (hq.injective_app U (by
      rw [map_mul, map_one, hb, hb', IsUnit.val_inv_mul]))
    exact ⟨U, hU, b • l, hl.smul hbu, by rw [sectionValue_smul, hb, IsUnit.val_inv_mul]⟩
  choose U hU w hw hw₁ using hw
  obtain ⟨z, hz, -⟩ := TopCat.Sheaf.existsUnique_gluing' (⟨L.presheaf, L.isSheaf⟩ :
      TopCat.Sheaf Ab.{u} Y) U ⊤ (fun _ ↦ homOfLE le_top)
    (fun x _ ↦ Opens.mem_iSup.2 ⟨x, hU x⟩) w fun x y ↦ by
      change L.res inf_le_left (w x) = L.res inf_le_right (w y)
      obtain ⟨a, ha⟩ := (hw x (U x ⊓ U y) inf_le_left).2 (L.res inf_le_right (w y))
      dsimp only at ha
      have h₁ := congrArg (sectionValue e.hom) ha
      rw [sectionValue_smul, sectionValue_res, sectionValue_res, hw₁, hw₁, map_one, map_one,
        mul_one] at h₁
      rw [← ha, hq.injective_app _ (h₁.trans (map_one _).symm), one_smul]
  obtain ⟨θ, -⟩ := (isGenerator_of_locally fun x ↦ ⟨U x, hU x, by
    rw [show L.res le_top z = w x from hz x]
    exact hw x⟩ : IsGenerator L z).exists_iso_unit
  exact ⟨θ⟩

/-- The character of the group by which it multiplies the trivialisations of the inverse image of a
line bundle on the quotient. -/
def classCharacter (hq : IsInvariantQuotient σ q)
    (hσ : ∀ (g : G) (a : Γ(X, ⊤)), (σ g).hom.appTop a = a) {c : Y.LineClass}
    (hc : LineClass.pullback q c = 1) : G →* Γ(X, ⊤)ˣ :=
  MonoidHom.mk' (fun g => classFactor (hq.comp_eq g) hc) fun g h => by
    have hgh : ((σ h).hom ≫ (σ g).hom) ≫ q = q := by
      rw [Category.assoc, hq.comp_eq, hq.comp_eq]
    rw [mul_comm, ← classFactor_comp (hq.comp_eq h) (hσ h) (hq.comp_eq g) (hσ g) hgh hc]
    have key {t t' : X ⟶ X} (ht : t ≫ q = q) (ht' : t' ≫ q = q) (h : t = t') :
        classFactor ht hc = classFactor ht' hc := by
      subst h
      rfl
    exact key _ _ (hom_map_mul g h)

/-- **A class with trivial character is trivial.** -/
theorem eq_one_of_classCharacter_eq_one (hq : IsInvariantQuotient σ q)
    (hσ : ∀ (g : G) (a : Γ(X, ⊤)), (σ g).hom.appTop a = a) {c : Y.LineClass}
    (hc : LineClass.pullback q c = 1) (h : classCharacter hq hσ hc = 1) : c = 1 := by
  obtain ⟨L, hL, rfl, ⟨e⟩⟩ := exists_triv hc
  refine LineClass.mk_eq_one_iff.2 (nonempty_iso_unit_of_factor_eq_one hq hL e fun g => ?_)
  rw [← classFactor_mk (hq.comp_eq g) (hσ g) hL e hc]
  exact DFunLike.congr_fun h g

end ComplementaryLemmas.WeilPairing
