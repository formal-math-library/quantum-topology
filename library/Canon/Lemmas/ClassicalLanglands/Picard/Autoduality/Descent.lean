import Canon.Lemmas.ClassicalLanglands.Connection.GeneratorPullback
import Canon.Lemmas.ClassicalLanglands.Connection.GlobalGenerator
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.BundleLine

/-!
# Descending a trivialisation along a cover with invariant functions

Let `π : Z ⟶ J` have endomorphisms over `J` such that on every open of `J` the functions are the
invariant functions on its preimage. Suppose all functions on `Z` come from a map `p : Z ⟶ T` with
a section fixed by the endomorphisms. A line bundle on `J` trivial on `Z` is then trivial: the
value at the section makes a trivialisation invariant.

## Main results

* `AlgebraicGeometry.Scheme.Modules.exists_isGenerator_of_invariantSections`.
-/

universe u

open CategoryTheory TopologicalSpace Opposite

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

open ClassicalLanglands.CurveBridge

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {J Z T : Scheme.{u}} {L : J.Modules}

/-- A section that is a multiple of a generator by a unit on each open is a unit multiple. -/
theorem IsGenerator.exists_isUnit_smul {W : J.Opens} {w w' : Γ(L, W)} (hw : IsGenerator L w)
    (hw' : IsGenerator L w') : ∃ a : Γ(J, W), IsUnit a ∧ a • w = w' := by
  obtain ⟨a, ha⟩ := (hw W le_rfl).2 w'
  obtain ⟨b, hb⟩ := (hw' W le_rfl).2 w
  simp only [res_self] at ha hb
  refine ⟨a, IsUnit.of_mul_eq_one b ((hw W le_rfl).1 ?_), ha⟩
  simp only [res_self, one_smul]
  rw [mul_comm, mul_smul, ha, hb]

/-- A line bundle trivial on a cover whose invariant functions are the functions of the base, with
all functions of the cover coming from a retraction fixed by the symmetries, is trivial. -/
theorem exists_isGenerator_of_invariantSections (hL : L.IsInvertible) (π : Z ⟶ J) {ι : Type*}
    (σ : ι → (Z ⟶ Z)) (hσ : ∀ i, σ i ≫ π = π)
    (hπ : ∀ W : J.Opens, Function.Injective (π.app W) ∧ ∀ a : Γ(Z, π ⁻¹ᵁ W),
      (∀ i, (σ i).appLE (π ⁻¹ᵁ W) (π ⁻¹ᵁ W) (by rw [← Scheme.Hom.comp_preimage, hσ]) a = a) →
        a ∈ Set.range (π.app W))
    (p : Z ⟶ T) (hp : Function.Surjective p.appTop) (s : T ⟶ Z) (hs : s ≫ p = 𝟙 T)
    (hsσ : ∀ i, s ≫ σ i = s) {e : Γ((pullback π).obj L, ⊤)}
    (he : IsGenerator ((pullback π).obj L) e) : ∃ z : Γ(L, ⊤), IsGenerator L z := by
  choose W hxW w hw using fun x ↦ hL.exists_isGenerator x
  -- the trivialisation on the preimages of the frames
  choose a ha haw using fun x ↦ IsGenerator.exists_isUnit_smul ((hw x).pullbackSection π hL.isQuasicoherent)
    (he.res (le_top : π ⁻¹ᵁ W x ≤ ⊤))
  have hW : ∀ i x, π ⁻¹ᵁ W x ≤ σ i ⁻¹ᵁ (π ⁻¹ᵁ W x) := fun i x ↦ by
    rw [← Scheme.Hom.comp_preimage, hσ]
  have htrans : ∀ x y, ∃ g : Γ(J, W x ⊓ W y),
      g • L.res inf_le_left (w x) = L.res inf_le_right (w y) := fun x y ↦
    ((hw x) _ inf_le_left).2 _
  choose g hg using htrans
  have hga : ∀ x y, Z.presheaf.map (homOfLE (π.preimage_mono
      (inf_le_left : W x ⊓ W y ≤ W x))).op (a x) = π.app (W x ⊓ W y) (g x y) *
        Z.presheaf.map (homOfLE (π.preimage_mono (inf_le_right : W x ⊓ W y ≤ W y))).op (a y) := by
    intro x y
    refine (((hw x).pullbackSection π hL.isQuasicoherent) _ (π.preimage_mono inf_le_left)).1 ?_
    have hx := congrArg (((pullback π).obj L).res (π.preimage_mono
      (inf_le_left : W x ⊓ W y ≤ W x))) (haw x)
    have hy := congrArg (((pullback π).obj L).res (π.preimage_mono
      (inf_le_right : W x ⊓ W y ≤ W y))) (haw y)
    simp only [res_smul, res_res, res_pullbackSection] at hx hy ⊢
    rw [hx, mul_comm, mul_smul]
    have h' : π.app (W x ⊓ W y) (g x y) • Modules.pullbackSectionHom π L
          (π.preimage_mono (inf_le_left : W x ⊓ W y ≤ W x)) (w x) =
        Modules.pullbackSectionHom π L (π.preimage_mono (inf_le_right : W x ⊓ W y ≤ W y)) (w y) := by
      rw [Scheme.Hom.app_eq_appLE, ← pullbackSection_res L le_rfl inf_le_left,
        ← pullbackSection_res L le_rfl inf_le_right, ← pullbackSection_smul, hg]
    rw [h', hy]
  -- the quotient by the translates glues to a function of `T` with value one at the section
  have hinv : ∀ x i, (σ i).appLE (π ⁻¹ᵁ W x) (π ⁻¹ᵁ W x) (hW i x) (a x) = a x := by
    intro x₀ i
    let r : ∀ x, Γ(Z, π ⁻¹ᵁ W x) := fun x ↦
      (σ i).appLE (π ⁻¹ᵁ W x) (π ⁻¹ᵁ W x) (hW i x) (a x) * ↑(ha x).unit⁻¹
    have hr : ∀ x, r x * a x = (σ i).appLE (π ⁻¹ᵁ W x) (π ⁻¹ᵁ W x) (hW i x) (a x) := fun x ↦ by
      simp only [r, mul_assoc, IsUnit.val_inv_mul, mul_one]
    clear_value r
    have hcompat : ∀ x y, Z.presheaf.map (homOfLE (inf_le_left :
        π ⁻¹ᵁ W x ⊓ π ⁻¹ᵁ W y ≤ π ⁻¹ᵁ W x)).op (r x) =
        Z.presheaf.map (homOfLE inf_le_right).op (r y) := by
      intro x y
      refine ((ha x).map (Z.presheaf.map (homOfLE (π.preimage_mono
        (inf_le_left : W x ⊓ W y ≤ W x))).op).hom).mul_right_cancel ?_
      have hσxy : π ⁻¹ᵁ (W x ⊓ W y) ≤ σ i ⁻¹ᵁ (π ⁻¹ᵁ (W x ⊓ W y)) := by
        rw [← Scheme.Hom.comp_preimage, hσ]
      have hgσ : (σ i).appLE (π ⁻¹ᵁ (W x ⊓ W y)) (π ⁻¹ᵁ (W x ⊓ W y)) hσxy
          (π.app (W x ⊓ W y) (g x y)) = π.app (W x ⊓ W y) (g x y) := by
        rw [Scheme.Hom.app_eq_appLE, ← ConcreteCategory.comp_apply,
          Scheme.Hom.appLE_comp_appLE]
        simp only [hσ]
      have key : ∀ z {h : W x ⊓ W y ≤ W z},
          Z.presheaf.map (homOfLE (π.preimage_mono h)).op
            ((σ i).appLE (π ⁻¹ᵁ W z) (π ⁻¹ᵁ W z) (hW i z) (a z)) =
          (σ i).appLE (π ⁻¹ᵁ (W x ⊓ W y)) (π ⁻¹ᵁ (W x ⊓ W y)) hσxy
            (Z.presheaf.map (homOfLE (π.preimage_mono h)).op (a z)) := fun z h ↦ by
        simp only [← ConcreteCategory.comp_apply, Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
      have hx := congrArg (Z.presheaf.map (homOfLE (π.preimage_mono
        (inf_le_left : W x ⊓ W y ≤ W x))).op) (hr x)
      have hy := congrArg (Z.presheaf.map (homOfLE (π.preimage_mono
        (inf_le_right : W x ⊓ W y ≤ W y))).op) (hr y)
      rw [map_mul, key x (h := inf_le_left), hga x y, map_mul, hgσ] at hx
      rw [map_mul, key y (h := inf_le_right)] at hy
      rw [← hy] at hx
      rw [hga x y]
      linear_combination hx
    obtain ⟨c, hc, -⟩ := TopCat.Sheaf.existsUnique_gluing' Z.sheaf (fun x ↦ π ⁻¹ᵁ W x) ⊤
      (fun _ ↦ homOfLE le_top) (fun z _ ↦ Opens.mem_iSup.2 ⟨π z, hxW (π z)⟩) r hcompat
    obtain ⟨t, ht⟩ := hp c
    -- along the section the quotient is one
    have hone : s.appTop c = 1 := by
      refine TopCat.Sheaf.eq_of_locally_eq' T.sheaf (fun x ↦ s ⁻¹ᵁ (π ⁻¹ᵁ W x)) ⊤
        (fun _ ↦ homOfLE le_top) (fun z _ ↦ Opens.mem_iSup.2 ⟨π (s z), hxW (π (s z))⟩) _ _
        fun x ↦ ?_
      change T.presheaf.map (homOfLE le_top).op (s.appTop c) =
        T.presheaf.map (homOfLE le_top).op 1
      rw [map_one]
      have hsr : s.appLE (π ⁻¹ᵁ W x) (s ⁻¹ᵁ (π ⁻¹ᵁ W x)) le_rfl (r x) = 1 := by
        refine ((ha x).map (s.appLE (π ⁻¹ᵁ W x) (s ⁻¹ᵁ (π ⁻¹ᵁ W x))
          le_rfl).hom).mul_right_cancel ?_
        rw [← map_mul, hr, one_mul, ← ConcreteCategory.comp_apply, Scheme.Hom.appLE_comp_appLE]
        simp only [hsσ]
      rw [← hsr, ← show Z.presheaf.map (homOfLE le_top).op c = r x from hc x,
        Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
      simp only [← ConcreteCategory.comp_apply, Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
    have htone : t = 1 := by
      rw [← ht, ← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop, hs] at hone
      simpa using hone
    have hr1 : r x₀ = 1 := by
      refine (hc x₀).symm.trans ?_
      rw [← ht, htone, map_one]
      exact map_one _
    rw [← hr x₀, hr1, one_mul]
  choose b hb using fun x ↦ (hπ (W x)).2 (a x) (hinv x)
  have hbu : ∀ x, IsUnit (b x) := fun x ↦ by
    obtain ⟨b', hb'⟩ := (hπ (W x)).2 ↑(ha x).unit⁻¹ fun i ↦ by
      refine (ha x).mul_right_cancel ?_
      refine (congrArg (_ * ·) (hinv x i).symm).trans ?_
      rw [← map_mul, IsUnit.val_inv_mul, map_one]
    refine IsUnit.of_mul_eq_one b' ((hπ (W x)).1 ?_)
    rw [map_mul, map_one, hb, hb', IsUnit.mul_val_inv]
  have hnat : ∀ {U V : J.Opens} (h : V ≤ U) (c : Γ(J, U)),
      Z.presheaf.map (homOfLE (π.preimage_mono h)).op (π.app U c) =
        π.app V (J.presheaf.map (homOfLE h).op c) := fun {U V} h c ↦ by
    rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply]
    exact (congrArg (fun φ ↦ φ.hom c) (π.naturality (homOfLE h).op)).symm
  obtain ⟨z, hz, -⟩ := TopCat.Sheaf.existsUnique_gluing' (⟨L.presheaf, L.isSheaf⟩ :
      TopCat.Sheaf Ab.{u} J) W ⊤ (fun _ ↦ homOfLE le_top)
    (fun x _ ↦ Opens.mem_iSup.2 ⟨x, hxW x⟩) (fun x ↦ b x • w x) fun x y ↦ by
      change L.res inf_le_left (b x • w x) = L.res inf_le_right (b y • w y)
      rw [res_smul, res_smul, ← hg x y, smul_smul]
      congr 1
      apply (hπ _).1
      rw [map_mul, ← hnat inf_le_left, ← hnat inf_le_right, hb, hb, mul_comm, hga x y]
  refine ⟨z, isGenerator_of_locally fun x ↦ ⟨W x, hxW x, ?_⟩⟩
  rw [show L.res le_top z = b x • w x from hz x]
  intro V hV
  have hu := (hbu x).map (J.presheaf.map (homOfLE hV).op).hom
  convert (hw x V hV).comp (IsUnit.isUnit_iff_mulRight_bijective.1 hu) using 1
  funext r
  simp only [res_smul, Function.comp_apply, mul_smul]

end AlgebraicGeometry.Scheme.Modules
