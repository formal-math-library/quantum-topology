import Canon.ClassicalLanglands.VectorBundle

/-!
# A map to a dual and pullback

For `g : X ⟶ Y`, maps `c : M ⟶ g_* N`, `c' : M' ⟶ g_* N'` and pairings `M' ⟶ M^∨`, `N' ⟶ N^∨`
that `c` and `c'` respect, the two maps `g^* M' ⟶ (g^* M)^∨` agree.
-/

noncomputable section

universe u

open CategoryTheory Opposite TopologicalSpace

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}}

theorem sectionRes_self (M : X.Modules) {U : X.Opens} (x : Γ(M, U)) :
    sectionRes M (le_refl U) x = x :=
  ConcreteCategory.congr_hom (M.presheaf.map_id (op U)) x

theorem app_sectionRes {M N : X.Modules} (φ : M ⟶ N) {U V : X.Opens} (h : V ≤ U) (x : Γ(M, U)) :
    φ.app V (sectionRes M h x) = sectionRes N h (φ.app U x) :=
  ConcreteCategory.congr_hom (φ.mapPresheaf.naturality (homOfLE h).op) x

/-- The map `M → (W ↦ Γ(X, W ∩ A))` given by a functional on `M` over `A`. -/
def functionalWithin {M : X.Modules} {A : X.Opens} (φ : functionals M A) : M ⟶ sectionsWithin A :=
  ⟨{ app := fun W => ModuleCat.ofHom (X := M.val.obj W) (Y := (sectionsWithin A).val.obj W)
      { toFun := fun m : Γ(M, W.unop) =>
          (show Γ(X, W.unop ⊓ A) from φ.1 ⟨W.unop ⊓ A, inf_le_right⟩ (sectionRes M inf_le_left m))
        map_add' := fun (m m' : Γ(M, W.unop)) =>
          (congrArg (φ.1 ⟨W.unop ⊓ A, inf_le_right⟩)
            ((sectionRes M inf_le_left).map_add m m')).trans
            ((φ.1 ⟨W.unop ⊓ A, inf_le_right⟩).map_add _ _)
        map_smul' := fun r (m : Γ(M, W.unop)) =>
          (congrArg (φ.1 ⟨W.unop ⊓ A, inf_le_right⟩) (sectionRes_smul M inf_le_left r m)).trans
            ((φ.1 ⟨W.unop ⊓ A, inf_le_right⟩).map_smul _ _) }
     naturality := fun {W W'} i => ModuleCat.hom_ext <| LinearMap.ext fun m : Γ(M, W.unop) => by
      show φ.1 ⟨W'.unop ⊓ A, inf_le_right⟩ (sectionRes M inf_le_left (sectionRes M i.unop.le m)) =
        resRing (inf_le_inf_right A i.unop.le)
          (φ.1 ⟨W.unop ⊓ A, inf_le_right⟩ (sectionRes M inf_le_left m))
      rw [φ.2 _ _ inf_le_right (inf_le_inf_right A i.unop.le), sectionRes_sectionRes,
        sectionRes_sectionRes] }⟩

variable (g : X ⟶ Y) {M M' : Y.Modules} {N N' : X.Modules}
  (c : M ⟶ (pushforward g).obj N) (c' : M' ⟶ (pushforward g).obj N')
  (τ : M' ⟶ dual M) (τ' : N' ⟶ dual N)
  (hτ : ∀ (U : Y.Opens) (s : Γ(M', U)) (m : Γ(M, U)),
    g.app U ((τ.app U s : functionals M U).1 ⟨U, le_rfl⟩ m) =
      (τ'.app (g ⁻¹ᵁ U) (c'.app U s) : functionals N (g ⁻¹ᵁ U)).1 ⟨g ⁻¹ᵁ U, le_rfl⟩ (c.app U m))

include hτ in
/-- The values of the pullback of a functional. -/
theorem app_extend_eq {U : Y.Opens} (s : Γ(M', U)) :
    c ≫ (pushforward g).map
        (functionalWithin (τ'.app (g ⁻¹ᵁ U) (c'.app U s) : functionals N (g ⁻¹ᵁ U))) =
      extendFunctional g (τ.app U s : functionals M U) := by
  refine hom_ext _ _ fun V => AddCommGrpCat.ext fun m => ?_
  have hle : V ⊓ U ≤ U := inf_le_right
  have hl : (τ.app U s : functionals M U).1 ⟨V ⊓ U, hle⟩ (sectionRes M inf_le_left m) =
      (τ.app (V ⊓ U) (sectionRes M' hle s) : functionals M (V ⊓ U)).1 ⟨V ⊓ U, le_rfl⟩
        (sectionRes M inf_le_left m) :=
    (congrArg (fun z : functionals M (V ⊓ U) => z.1 ⟨V ⊓ U, le_rfl⟩ (sectionRes M inf_le_left m))
      (app_sectionRes τ hle s)).symm
  have hr : (τ'.app (g ⁻¹ᵁ (V ⊓ U)) (c'.app (V ⊓ U) (sectionRes M' hle s)) :
      functionals N (g ⁻¹ᵁ (V ⊓ U))).1 ⟨g ⁻¹ᵁ (V ⊓ U), le_rfl⟩
        (c.app (V ⊓ U) (sectionRes M inf_le_left m)) =
      (τ'.app (g ⁻¹ᵁ U) (c'.app U s) : functionals N (g ⁻¹ᵁ U)).1
        ⟨g ⁻¹ᵁ (V ⊓ U), g.preimage_mono hle⟩
          (sectionRes N (g.preimage_mono inf_le_left) (c.app V m)) := by
    have e : τ'.app (g ⁻¹ᵁ (V ⊓ U)) (c'.app (V ⊓ U) (sectionRes M' hle s)) =
        sectionRes (dual N) (g.preimage_mono hle) (τ'.app (g ⁻¹ᵁ U) (c'.app U s)) :=
      (congrArg (τ'.app (g ⁻¹ᵁ (V ⊓ U))) (app_sectionRes c' hle s)).trans
        (app_sectionRes τ' (g.preimage_mono hle) (c'.app U s))
    exact (congr_arg₂ (fun (z : functionals N (g ⁻¹ᵁ (V ⊓ U))) (t : Γ(N, g ⁻¹ᵁ (V ⊓ U))) =>
      z.1 ⟨g ⁻¹ᵁ (V ⊓ U), le_rfl⟩ t) e (app_sectionRes c inf_le_left m)).trans rfl
  refine (hr.symm.trans (hτ (V ⊓ U) _ _).symm).trans ?_
  show g.app (V ⊓ U) _ = g.appLE (V ⊓ U) (g ⁻¹ᵁ V ⊓ g ⁻¹ᵁ U) (inf_preimage_le g V U) _
  rw [hl, Scheme.Hom.app_eq_appLE]
  rfl

include hτ in
/-- Pairings that two maps respect agree after pullback. -/
theorem map_comp_dualPullback :
    (pullback g).map τ ≫ dualPullback g M =
      ((pullbackPushforwardAdjunction g).homEquiv _ _).symm c' ≫ τ' ≫
        dualMap (((pullbackPushforwardAdjunction g).homEquiv _ _).symm c) := by
  apply ((pullbackPushforwardAdjunction g).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, dualPullback]
  refine (congrArg (τ ≫ ·) (Equiv.apply_symm_apply _ _)).trans ?_
  rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply, Functor.map_comp]
  -- compare the two functionals section by section
  refine hom_ext _ _ fun U => AddCommGrpCat.ext fun s => ?_
  refine Subtype.ext <| funext fun W => LinearMap.ext fun t => ?_
  let φ' : functionals N (g ⁻¹ᵁ U) := τ'.app (g ⁻¹ᵁ U) (c'.app U s)
  show resRing (le_inf le_rfl W.2 : W.1 ≤ W.1 ⊓ g ⁻¹ᵁ U)
      ((((pullbackPushforwardAdjunction g).homEquiv _ _).symm
        (extendFunctional g (τ.app U s : functionals M U))).app W.1 t) =
    φ'.1 W ((((pullbackPushforwardAdjunction g).homEquiv _ _).symm c).app W.1 t)
  rw [← app_extend_eq g c c' τ τ' hτ s, Adjunction.homEquiv_naturality_right_symm]
  show resRing (le_inf le_rfl W.2 : W.1 ≤ W.1 ⊓ g ⁻¹ᵁ U)
      (φ'.1 ⟨W.1 ⊓ g ⁻¹ᵁ U, inf_le_right⟩ (sectionRes N inf_le_left
        ((((pullbackPushforwardAdjunction g).homEquiv _ _).symm c).app W.1 t))) = _
  rw [φ'.2 _ _ inf_le_right (le_inf le_rfl W.2), sectionRes_sectionRes, sectionRes_self]
  rfl

end AlgebraicGeometry.Scheme.Modules
