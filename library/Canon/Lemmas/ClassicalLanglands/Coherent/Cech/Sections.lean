import Canon.ClassicalLanglands.CoherentCohomology
import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.Resolution

/-!
# The Čech complex of a module over an affine base

For `f : X ⟶ Spec A`, opens `U i` and a module `M`, the complex of `A`-modules whose degree `n`
term is the product of `Γ(M, U_s)` over the sets `s` of `n + 1` indices. It is obtained by
applying the functor of global sections to the Čech complex of sheaves.
-/

universe u

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A : CommRingCat.{u}} {X : Scheme.{u}} (f : X ⟶ Spec A)

/-- The functions on an open of `X` given by elements of `A`. -/
def baseToSections (W : X.Opens) : A ⟶ Γ(X, W) :=
  (Scheme.ΓSpecIso A).inv ≫ f.appTop ≫ X.presheaf.map (homOfLE le_top).op

lemma baseToSections_res {W V : X.Opens} (h : V ≤ W) (a : A) :
    X.presheaf.map (homOfLE h).op (baseToSections f W a) = baseToSections f V a := by
  rw [baseToSections, baseToSections, ← ConcreteCategory.comp_apply]
  simp only [Category.assoc, ← Functor.map_comp, ← op_comp, homOfLE_comp]

/-- Global sections with scalars in `A` are sections over `⊤`. -/
def sectionsFunctorEquiv (M : X.Modules) : ↑((sectionsFunctor f).obj M) ≃+ Γ(M, ⊤) :=
  AddEquiv.refl _

lemma sectionsFunctorEquiv_smul (M : X.Modules) (a : A) (x : (sectionsFunctor f).obj M) :
    sectionsFunctorEquiv f M (a • x) = baseToSections f ⊤ a • sectionsFunctorEquiv f M x := by
  let y : Γ(M, f ⁻¹ᵁ ⊤) := sectionsFunctorEquiv f M x
  change f.app ⊤ ((Scheme.ΓSpecIso A).inv a) • y = baseToSections f (f ⁻¹ᵁ ⊤) a • y
  simp [baseToSections]

variable {ι : Type} (U : ι → X.Opens) (M : X.Modules)

/-- The system of `A`-modules `s ↦ Γ(M, U_s)`. -/
abbrev cechModuleSystem : Finset ι ⥤ ModuleCat.{u} A :=
  cechSystem U M ⋙ sectionsFunctor f

/-- The terms of the system are the sections over the intersections. -/
def cechTermEquiv (s : Finset ι) : ↑((cechModuleSystem f U M).obj s) ≃+ Γ(M, s.inf U) :=
  ((sectionsFunctorEquiv f _).trans (extendEquiv (s.inf U) M ⊤)).trans
    { toFun := M.res (le_inf le_rfl le_top)
      invFun := M.res inf_le_left
      left_inv := fun _ ↦ (res_res _ _ _).trans (res_self _)
      right_inv := fun _ ↦ (res_res _ _ _).trans (res_self _)
      map_add' := map_add (M.presheaf.map _).hom }

lemma cechTermEquiv_smul (s : Finset ι) (a : A) (x : (cechModuleSystem f U M).obj s) :
    cechTermEquiv f U M s (a • x) = baseToSections f (s.inf U) a • cechTermEquiv f U M s x := by
  have h1 : cechTermEquiv f U M s (a • x) = M.res (le_inf le_rfl le_top)
      (extendEquiv (s.inf U) M ⊤ (sectionsFunctorEquiv f _ (a • x))) := rfl
  rw [h1, sectionsFunctorEquiv_smul]
  refine ((congrArg (M.res _) (extendEquiv_smul _ _)).trans (res_smul _ _ _)).trans ?_
  congr 1
  rw [baseToSections_res, baseToSections_res]

lemma cechTermEquiv_trans {s t : Finset ι} (h : s ⊆ t) (x : (cechModuleSystem f U M).obj s) :
    cechTermEquiv f U M t (FinsetComplex.trans (cechModuleSystem f U M) h x) =
      M.res (Finset.inf_mono h) (cechTermEquiv f U M s x) := by
  let y : Γ(extendOpen (s.inf U) M, ⊤) := sectionsFunctorEquiv f _ x
  change M.res _ (extendEquiv _ M ⊤ ((extendMap (Finset.inf_mono h) M).app ⊤ y)) =
    M.res _ (M.res _ (extendEquiv _ M ⊤ y))
  rw [extendEquiv_map, res_res, res_res]

variable {M}

/-- The extension from an open of a map of modules. -/
def extendOpenMap (D : X.Opens) {N : X.Modules} (φ : M ⟶ N) : extendOpen D M ⟶ extendOpen D N :=
  (pushforward D.ι).map ((restrictFunctor D.ι).map φ)

lemma extendEquiv_extendOpenMap (D : X.Opens) {N : X.Modules} (φ : M ⟶ N) {W : X.Opens}
    (z : Γ(extendOpen D M, W)) :
    extendEquiv D N W ((extendOpenMap D φ).app W z) = φ.app (D ⊓ W) (extendEquiv D M W z) :=
  res_app φ _ _

/-- The map of systems induced by a map of modules. -/
def cechSystemMap {N : X.Modules} (φ : M ⟶ N) : cechSystem U M ⟶ cechSystem U N where
  app s := extendOpenMap (s.inf U) φ
  naturality s t h := by
    refine extendOpen_hom_ext fun W x ↦ ?_
    have hle : t.inf U ≤ s.inf U := Finset.inf_mono h.le
    let z : Γ(extendOpen (s.inf U) M, W) := x
    refine (extendEquiv_extendOpenMap (t.inf U) φ ((extendMap hle M).app W z)).trans ?_
    refine Eq.trans ?_ (extendEquiv_map hle ((extendOpenMap (s.inf U) φ).app W z)).symm
    rw [extendEquiv_map, extendEquiv_extendOpenMap]
    exact (res_app φ _ _).symm

variable (M)

variable [LinearOrder ι] [Fintype ι]

/-- The Čech complex of `A`-modules, indexed by the integers. -/
def cechModuleComplex : CochainComplex (ModuleCat.{u} A) ℤ :=
  (FinsetComplex.complex (cechModuleSystem f U M)).extend ComplexShape.embeddingUpNat

instance isStrictlyGE_cechModuleComplex : (cechModuleComplex f U M).IsStrictlyGE 0 := by
  dsimp [cechModuleComplex]
  infer_instance

end AlgebraicGeometry.Scheme.Modules
