import Canon.Lemmas.AlgebraicGeometry.FiniteQuotient.Descent.Effective

/-!
# Inverse images along an invariant morphism are linearised

The inverse image of a module along an invariant morphism has a canonical linearisation, whose
translations fix pulled back sections. The map from the inverse image of the invariant module is
equivariant, and every equivariant map out of an inverse image factors through it.

## Main results

* `AlgebraicGeometry.Scheme.Modules.pullbackInvariantsMap_equivariant`.
* `AlgebraicGeometry.Scheme.Modules.exists_comp_invariantsι_eq`.
-/

universe u

open CategoryTheory Limits TopologicalSpace

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{u}} {G : Type*} [Group G] {σ : G →* Aut X} {q : X ⟶ Y}
  (hinv : ∀ g : G, (σ g).hom ≫ q = q) (N : Y.Modules)

/-- The canonical linearisation of an inverse image along an invariant morphism. -/
def pullbackTranslateIso (g : G) :
    (pullback (σ g).hom).obj ((pullback q).obj N) ≅ (pullback q).obj N :=
  (pullbackComp (σ g).hom q).app N ≪≫ (pullbackCongr (hinv g)).app N

theorem translateSection_pullbackTranslateIso (g : G) {W : Y.Opens} {V V' : X.Opens}
    (hV : V ≤ q ⁻¹ᵁ W) (hV' : V' ≤ (σ g).hom ⁻¹ᵁ V) (hle : V' ≤ q ⁻¹ᵁ W) (x : Γ(N, W)) :
    translateSection σ (pullbackTranslateIso hinv N) g hV' (pullbackSectionHom q N hV x) =
      pullbackSectionHom q N hle x := by
  refine Eq.trans ?_ (pullbackCongr_hom_pullbackSection _ (hinv g) N
    (hV'.trans ((σ g).hom.preimage_mono hV)) x)
  exact congrArg (((pullbackCongr (hinv g)).hom.app N).app V')
    (pullbackComp_hom_pullbackSection (σ g).hom q N hV hV' x)

variable [Finite G] {M : X.Modules} (φ : ∀ g : G, (pullback (σ g).hom).obj M ≅ M)

/-- The map from the inverse image of the invariant module is equivariant. -/
theorem pullbackInvariantsMap_equivariant (g : G) :
    (pullback (σ g).hom).map (pullbackInvariantsMap hinv φ) ≫ (φ g).hom =
      (pullbackTranslateIso hinv (invariants hinv φ) g).hom ≫ pullbackInvariantsMap hinv φ := by
  let N' := invariants hinv φ
  refine (cancel_epi ((pullbackComp (σ g).hom q).inv.app N')).1 ?_
  refine hom_ext_pullbackSection _ fun W y => ?_
  have hs := (Scheme.isStableOpen_preimage σ hinv W) g
  have hW : ((σ g).hom ≫ q) ⁻¹ᵁ W ≤ q ⁻¹ᵁ W := by rw [hinv g]
  let z := pullbackSectionHom (σ g).hom ((pullback q).obj N')
    (le_rfl : ((σ g).hom ≫ q) ⁻¹ᵁ W ≤ (σ g).hom ⁻¹ᵁ (q ⁻¹ᵁ W)) (pullbackSectionHom q N' le_rfl y)
  have hz : ((pullbackComp (σ g).hom q).inv.app N').app (((σ g).hom ≫ q) ⁻¹ᵁ W)
      (pullbackSectionHom ((σ g).hom ≫ q) N' le_rfl y) = z := by
    refine (congrArg (((pullbackComp (σ g).hom q).inv.app N').app _)
      (pullbackComp_hom_pullbackSection (σ g).hom q N' (U := q ⁻¹ᵁ W) le_rfl le_rfl y).symm).trans ?_
    exact ConcreteCategory.congr_hom (congrArg (fun t => Hom.app t (((σ g).hom ≫ q) ⁻¹ᵁ W))
      ((pullbackComp (σ g).hom q).hom_inv_id_app N')) z
  refine (congrArg (((pullback (σ g).hom).map (pullbackInvariantsMap hinv φ) ≫ (φ g).hom).app _)
    hz).trans (Eq.trans ?_ (congrArg (((pullbackTranslateIso hinv N' g).hom ≫
      pullbackInvariantsMap hinv φ).app _) hz).symm)
  refine (congrArg ((φ g).hom.app _) (pullbackSection_naturality (pullbackInvariantsMap hinv φ) _
    _)).trans ?_
  refine Eq.trans ?_ (congrArg ((pullbackInvariantsMap hinv φ).app _)
    (translateSection_pullbackTranslateIso hinv N' g le_rfl le_rfl hW y)).symm
  rw [pullbackInvariantsMap_pullbackSection]
  refine Eq.trans ?_ (congrArg ((pullbackInvariantsMap hinv φ).app _)
    (res_pullbackSection N' le_rfl hW y))
  rw [← res_app, pullbackInvariantsMap_pullbackSection]
  exact (res_translateSection σ φ g hs hW _).symm.trans
    (congrArg (M.res hW) (translateSection_invariantsι hinv φ g W y))

/-- An equivariant map out of an inverse image gives a map into the invariant module. -/
theorem exists_comp_invariantsι_eq (e : (pullback q).obj N ⟶ M)
    (he : ∀ g : G, (pullback (σ g).hom).map e ≫ (φ g).hom = (pullbackTranslateIso hinv N g).hom ≫ e) :
    ∃ u : N ⟶ invariants hinv φ,
      u ≫ invariantsι hinv φ = (pullbackPushforwardAdjunction q).homEquiv _ _ e := by
  let ν := (pullbackPushforwardAdjunction q).homEquiv _ _ e
  have hν (W : Y.Opens) (x : Γ(N, W)) :
      ν.app W x = e.app (q ⁻¹ᵁ W) (pullbackSectionHom q N le_rfl x) := by
    simp only [ν, Adjunction.homEquiv_unit]
    exact congrArg (e.app (q ⁻¹ᵁ W)) (res_self _).symm
  have hfix (g : G) : ν ≫ pushforwardTranslate hinv φ g = ν := by
    refine hom_ext _ _ fun W => ?_
    ext x
    have hs := (Scheme.isStableOpen_preimage σ hinv W) g
    have hn := pullbackSection_naturality e hs (pullbackSectionHom q N le_rfl x)
    refine ((pushforwardTranslate_app hinv φ g W (ν.app W x)).trans ?_)
    rw [hν W x]
    refine ((congrArg ((φ g).hom.app (q ⁻¹ᵁ W)) hn).symm.trans ?_)
    refine (ConcreteCategory.congr_hom (congrArg (fun t => Hom.app t (q ⁻¹ᵁ W)) (he g))
      (pullbackSectionHom (σ g).hom _ hs (pullbackSectionHom q N le_rfl x))).trans ?_
    exact congrArg (e.app (q ⁻¹ᵁ W))
      (translateSection_pullbackTranslateIso hinv N g le_rfl hs le_rfl x)
  refine ⟨kernel.lift _ ν (Pi.hom_ext _ _ fun i => ?_), kernel.lift_ι _ _ _⟩
  rw [zero_comp, Category.assoc]
  simp [pushforwardTranslateSub, hfix]

end AlgebraicGeometry.Scheme.Modules
