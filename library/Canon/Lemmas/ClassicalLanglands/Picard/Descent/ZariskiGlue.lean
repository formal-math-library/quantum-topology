import Canon.ClassicalLanglands.Picard.LineBundle
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Exact
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Localization

/-!
# Gluing sheaves of modules along open immersions

For an open immersion `f : Y ⟶ X` a morphism between restrictions to `Y` is a compatible family of
linear maps on the sections over the opens inside the range of `f`. So morphisms glue along a
covering family of open immersions, and sheaves of modules given on the members with compatible
linear maps on the overlaps, the identity on each member and satisfying the cocycle identity, glue
to a sheaf of modules, invertible when the given ones are.

## Main results

* `AlgebraicGeometry.Scheme.Modules.appOn`: the maps on sections of a morphism between
  restrictions, and `exists_hom_appOn` for the converse.
* `AlgebraicGeometry.Scheme.Modules.existsUnique_hom_of_forall_restrict`: morphisms glue.
* `AlgebraicGeometry.Scheme.Modules.GlueData.glued`, `GlueData.gluedIso`: sheaves of modules glue.
* `AlgebraicGeometry.Scheme.Modules.IsInvertible.of_forall_restrict`: invertibility is local.
-/

universe w u

open CategoryTheory TopologicalSpace Opposite

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} {M N K : X.Modules}

lemma res_add {W W' : X.Opens} (h : W' ≤ W) (x y : Γ(M, W)) :
    M.res h (x + y) = M.res h x + M.res h y :=
  map_add _ _ _

lemma res_zero {W W' : X.Opens} (h : W' ≤ W) : M.res h (0 : Γ(M, W)) = 0 :=
  map_zero _

/-- Sections are equal when they are so on a covering family of smaller opens. -/
lemma eq_of_forall_res_eq {ι : Type w} (V : ι → X.Opens) {W : X.Opens}
    (h : ∀ i, V i ≤ W) (hcov : W ≤ iSup V) {x y : Γ(M, W)}
    (he : ∀ i, M.res (h i) x = M.res (h i) y) : x = y := by
  refine TopCat.Presheaf.IsSheaf.section_ext M.isSheaf fun p hp ↦ ?_
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hcov hp)
  exact ⟨V i, h i, hi, he i⟩

section AppOn

variable {f : Y ⟶ X} [IsOpenImmersion f]

lemma image_preimage_eq_of_le {W : X.Opens} (hW : W ≤ f.opensRange) : f ''ᵁ f ⁻¹ᵁ W = W := by
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, inf_eq_right]
  exact hW

/-- The map on sections over the image of an open of a morphism between restrictions. -/
def appImage (φ : M.restrict f ⟶ N.restrict f) (U : Y.Opens) :
    Γ(M, f ''ᵁ U) →+ Γ(N, f ''ᵁ U) :=
  ((M.restrictAppIso f U).inv ≫ φ.app U ≫ (N.restrictAppIso f U).hom).hom

lemma appImage_smul (φ : M.restrict f ⟶ N.restrict f) (U : Y.Opens) (r : Γ(X, f ''ᵁ U))
    (x : Γ(M, f ''ᵁ U)) : appImage φ U (r • x) = r • appImage φ U x := by
  have h1 := smul_restrictAppIso_inv_apply f M U r x
  have h2 : ((f.appIso U).inv ((f.appIso U).hom r)) = r := Iso.hom_inv_id_apply _ _
  change (N.restrictAppIso f U).hom (φ.app U ((M.restrictAppIso f U).inv (r • x))) = _
  refine (congrArg (fun z ↦ (N.restrictAppIso f U).hom (φ.app U z)) h1).trans ?_
  refine (congrArg (fun z ↦ (N.restrictAppIso f U).hom z) (φ.app_smul _ _)).trans ?_
  refine (smul_restrictAppIso_hom_apply f N U _ _).trans ?_
  exact congrArg (· • _) h2

lemma res_appImage (φ : M.restrict f ⟶ N.restrict f) {U U' : Y.Opens} (h : U' ≤ U)
    (x : Γ(M, f ''ᵁ U)) :
    N.res (f.image_mono h) (appImage φ U x) = appImage φ U' (M.res (f.image_mono h) x) :=
  res_app (M := M.restrict f) (N := N.restrict f) φ h x

/-- The maps on sections of a morphism between restrictions, over the opens inside the range. -/
def appOn (φ : M.restrict f ⟶ N.restrict f) (W : X.Opens) (hW : W ≤ f.opensRange) :
    Γ(M, W) →ₗ[Γ(X, W)] Γ(N, W) where
  toFun x := N.res (image_preimage_eq_of_le hW).ge
    (appImage φ (f ⁻¹ᵁ W) (M.res (image_preimage_eq_of_le hW).le x))
  map_add' x y := by simp only [res, map_add]
  map_smul' r x := by
    simp only [RingHom.id_apply]
    rw [res_smul, appImage_smul, res_smul]
    congr 1
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]
    simp

lemma appOn_apply (φ : M.restrict f ⟶ N.restrict f) {W : X.Opens} (hW : W ≤ f.opensRange)
    (x : Γ(M, W)) : appOn φ W hW x = N.res (image_preimage_eq_of_le hW).ge
      (appImage φ (f ⁻¹ᵁ W) (M.res (image_preimage_eq_of_le hW).le x)) :=
  rfl

lemma res_appOn (φ : M.restrict f ⟶ N.restrict f) {W W' : X.Opens} (hW : W ≤ f.opensRange)
    (h : W' ≤ W) (x : Γ(M, W)) :
    N.res h (appOn φ W hW x) = appOn φ W' (h.trans hW) (M.res h x) := by
  rw [appOn_apply, appOn_apply, res_res, res_res]
  have key := res_appImage φ (f.preimage_mono h) (M.res (image_preimage_eq_of_le hW).le x)
  rw [res_res] at key
  rw [← key, res_res]

lemma appOn_image (φ : M.restrict f ⟶ N.restrict f) (U : Y.Opens)
    (h : f ''ᵁ U ≤ f.opensRange) (x : Γ(M, f ''ᵁ U)) :
    appOn φ (f ''ᵁ U) h x = appImage φ U x := by
  have e := f.preimage_image_eq U
  have key := res_appImage φ e.le x
  rw [appOn_apply, ← key, res_res, res_self]

/-- A morphism between restrictions is determined by its maps on sections. -/
lemma hom_ext_appOn {φ ψ : M.restrict f ⟶ N.restrict f}
    (h : ∀ (W : X.Opens) (hW : W ≤ f.opensRange) (x : Γ(M, W)), appOn φ W hW x = appOn ψ W hW x) :
    φ = ψ := by
  refine Modules.hom_ext _ _ fun U ↦ AddCommGrpCat.ext fun (x : Γ(M, f ''ᵁ U)) ↦ ?_
  exact ((appOn_image φ U (f.image_le_opensRange U) x).symm.trans
    (h _ _ x)).trans (appOn_image ψ U _ x)

/-- A compatible family of linear maps on the sections over the opens inside the range comes from
a morphism between restrictions. -/
theorem exists_hom_appOn (t : ∀ (W : X.Opens), W ≤ f.opensRange → (Γ(M, W) →ₗ[Γ(X, W)] Γ(N, W)))
    (ht : ∀ {W W' : X.Opens} (hW : W ≤ f.opensRange) (h : W' ≤ W) (x : Γ(M, W)),
      N.res h (t W hW x) = t W' (h.trans hW) (M.res h x)) :
    ∃ φ : M.restrict f ⟶ N.restrict f, ∀ W hW x, appOn φ W hW x = t W hW x := by
  let φ : M.restrict f ⟶ N.restrict f :=
    ⟨PresheafOfModules.homMk
      { app := fun U ↦ AddCommGrpCat.ofHom
          (t (f ''ᵁ U.unop) (f.image_le_opensRange _)).toAddMonoidHom
        naturality := fun U V i ↦ by
          ext x
          exact (ht _ (f.image_mono i.unop.le) x).symm }
      fun U r (x : Γ(M, f ''ᵁ U.unop)) ↦
        (t (f ''ᵁ U.unop) (f.image_le_opensRange _)).map_smul ((f.appIso U.unop).inv r) x⟩
  refine ⟨φ, fun W hW x ↦ ?_⟩
  rw [appOn_apply]
  change N.res _ (t _ _ (M.res _ x)) = _
  rw [ht, res_res]
  exact congrArg _ (res_self x)

@[simp]
lemma appOn_map (φ : M ⟶ N) (W : X.Opens) (hW : W ≤ f.opensRange) (x : Γ(M, W)) :
    appOn ((restrictFunctor f).map φ) W hW x = φ.app W x := by
  rw [appOn_apply]
  change N.res _ (φ.app _ (M.res _ x)) = _
  rw [res_app, res_res, res_self]

@[simp]
lemma appOn_id (W : X.Opens) (hW : W ≤ f.opensRange) (x : Γ(M, W)) :
    appOn (𝟙 (M.restrict f)) W hW x = x := by
  rw [appOn_apply]
  change M.res _ (M.res _ x) = _
  rw [res_res, res_self]

@[simp]
lemma appOn_comp (φ : M.restrict f ⟶ N.restrict f) (ψ : N.restrict f ⟶ K.restrict f)
    (W : X.Opens) (hW : W ≤ f.opensRange) (x : Γ(M, W)) :
    appOn (φ ≫ ψ) W hW x = appOn ψ W hW (appOn φ W hW x) := by
  rw [appOn_apply, appOn_apply (φ := ψ), appOn_apply (φ := φ), res_res, res_self]
  rfl

end AppOn

section Hom

variable {ι : Type w} {Z : ι → Scheme.{u}} (f : ∀ i, Z i ⟶ X) [∀ i, IsOpenImmersion (f i)]

variable {f} in
lemma le_iSup_inf_opensRange (hcov : ⨆ i, (f i).opensRange = ⊤) (W : X.Opens) :
    W ≤ ⨆ i, W ⊓ (f i).opensRange := by
  rw [← inf_iSup_eq, hcov, inf_top_eq]

/-- Morphisms agreeing on the members of a cover are equal. -/
theorem hom_ext_of_forall_restrict (hcov : ⨆ i, (f i).opensRange = ⊤) {φ ψ : M ⟶ N}
    (h : ∀ i, (restrictFunctor (f i)).map φ = (restrictFunctor (f i)).map ψ) : φ = ψ := by
  refine Modules.hom_ext _ _ fun W ↦ AddCommGrpCat.ext fun x ↦ ?_
  refine eq_of_forall_res_eq (fun i ↦ W ⊓ (f i).opensRange) (fun i ↦ inf_le_left)
    (le_iSup_inf_opensRange hcov W) fun i ↦ ?_
  rw [res_app, res_app, ← appOn_map (f := f i) φ _ inf_le_right,
    ← appOn_map (f := f i) ψ _ inf_le_right, h]

/-- Morphisms on the members of a cover that agree on the overlaps glue. -/
theorem existsUnique_hom_of_forall_restrict (hcov : ⨆ i, (f i).opensRange = ⊤)
    (φ : ∀ i, M.restrict (f i) ⟶ N.restrict (f i))
    (hφ : ∀ i j W (hi : W ≤ (f i).opensRange) (hj : W ≤ (f j).opensRange) x,
      appOn (φ i) W hi x = appOn (φ j) W hj x) :
    ∃! ψ : M ⟶ N, ∀ i, (restrictFunctor (f i)).map ψ = φ i := by
  have glue : ∀ (W : X.Opens) (x : Γ(M, W)), ∃ y : Γ(N, W), ∀ i,
      N.res (inf_le_left : W ⊓ (f i).opensRange ≤ W) y =
        appOn (φ i) _ inf_le_right (M.res inf_le_left x) := by
    intro W x
    obtain ⟨y, hy, -⟩ := TopCat.Sheaf.existsUnique_gluing'
      (⟨N.presheaf, N.isSheaf⟩ : TopCat.Sheaf Ab.{u} X) (fun i ↦ W ⊓ (f i).opensRange) W
      (fun i ↦ homOfLE inf_le_left) (le_iSup_inf_opensRange hcov W)
      (fun i ↦ appOn (φ i) _ inf_le_right (M.res inf_le_left x)) fun i j ↦ by
        refine (res_appOn (φ i) inf_le_right inf_le_left _).trans ?_
        refine Eq.trans ?_ (res_appOn (φ j) inf_le_right inf_le_right _).symm
        rw [res_res, res_res]
        exact hφ i j _ _ _ _
    exact ⟨y, hy⟩
  choose y hy using glue
  have main : ∀ {W : X.Opens} (x : Γ(M, W)) (z : Γ(N, W)),
      (∀ i, N.res (inf_le_left : W ⊓ (f i).opensRange ≤ W) z =
        appOn (φ i) _ inf_le_right (M.res inf_le_left x)) → y W x = z := fun {W} x z hz ↦
    eq_of_forall_res_eq (fun i ↦ W ⊓ (f i).opensRange) (fun i ↦ inf_le_left)
      (le_iSup_inf_opensRange hcov W) fun i ↦ (hy W x i).trans (hz i).symm
  let ψ : M ⟶ N :=
    ⟨PresheafOfModules.homMk
      { app := fun W ↦ AddCommGrpCat.ofHom (AddMonoidHom.mk' (y W.unop) fun a b : Γ(M, W.unop) ↦
          main (a + b) (y W.unop a + y W.unop b) fun i ↦ (res_add _ _ _).trans
            ((congrArg₂ (· + ·) (hy _ a i) (hy _ b i)).trans
              (((appOn (φ i) _ inf_le_right).map_add _ _).symm.trans
                (congrArg _ (res_add _ _ _).symm))))
        naturality := fun W W' i ↦ by
          refine AddCommGrpCat.ext fun (x : Γ(M, W.unop)) ↦ ?_
          refine main _ _ fun j ↦ ?_
          change N.res _ (N.res i.unop.le (y W.unop x)) = appOn _ _ _ (M.res _ (M.res i.unop.le x))
          rw [res_res, res_res, ← res_res (inf_le_left : W.unop ⊓ (f j).opensRange ≤ W.unop)
            (inf_le_inf_right _ i.unop.le), hy, res_appOn, res_res] }
      fun W (r : Γ(X, W.unop)) (x : Γ(M, W.unop)) ↦ main (r • x) (r • y W.unop x) fun i ↦ by
        rw [res_smul, hy, res_smul, LinearMap.map_smul]⟩
  refine ⟨ψ, fun i ↦ hom_ext_appOn fun W hW x ↦ ?_, fun ψ' hψ' ↦
    hom_ext_of_forall_restrict f hcov fun i ↦ ?_⟩
  · rw [appOn_map]
    change y W x = _
    refine main _ _ fun j ↦ ?_
    rw [res_appOn]
    exact hφ i j _ _ _ _
  · rw [hψ' i]
    refine (hom_ext_appOn fun W hW x ↦ ?_).symm
    rw [appOn_map]
    change y W x = _
    refine main _ _ fun j ↦ ?_
    rw [res_appOn]
    exact hφ i j _ _ _ _

end Hom

/-- Modules on `X` considered over the ranges of a family of open immersions, with compatible
linear maps on the overlaps that are the identity on each range and satisfy the cocycle identity. -/
structure GlueData {ι : Type u} {Z : ι → Scheme.{u}} (f : ∀ i, Z i ⟶ X)
    [∀ i, IsOpenImmersion (f i)] where
  /-- The module seen over the range of the `i`-th immersion. -/
  obj : ι → X.Modules
  /-- The maps on the overlaps. -/
  map : ∀ (i j : ι) (W : X.Opens), W ≤ (f i).opensRange → W ≤ (f j).opensRange →
    (Γ(obj i, W) →ₗ[Γ(X, W)] Γ(obj j, W))
  /-- They commute with restriction. -/
  map_res : ∀ {i j : ι} {W W' : X.Opens} (hi : W ≤ (f i).opensRange) (hj : W ≤ (f j).opensRange)
    (h : W' ≤ W) (x : Γ(obj i, W)),
    (obj j).res h (map i j W hi hj x) = map i j W' (h.trans hi) (h.trans hj) ((obj i).res h x)
  /-- They are the identity on each range. -/
  map_self : ∀ {i : ι} {W : X.Opens} (hi : W ≤ (f i).opensRange) (x : Γ(obj i, W)),
    map i i W hi hi x = x
  /-- They compose. -/
  map_map : ∀ {i j l : ι} {W : X.Opens} (hi : W ≤ (f i).opensRange) (hj : W ≤ (f j).opensRange)
    (hl : W ≤ (f l).opensRange) (x : Γ(obj i, W)),
    map j l W hj hl (map i j W hi hj x) = map i l W hi hl x

namespace GlueData

variable {ι : Type u} {Z : ι → Scheme.{u}} {f : ∀ i, Z i ⟶ X} [∀ i, IsOpenImmersion (f i)]
  (D : GlueData f)

/-- A family of sections over the traces of `W` on the ranges agrees on the overlaps. -/
def IsMatching {W : X.Opens} (s : ∀ i, Γ(D.obj i, W ⊓ (f i).opensRange)) : Prop :=
  ∀ (i j : ι) (V : X.Opens) (hi : V ≤ W ⊓ (f i).opensRange) (hj : V ≤ W ⊓ (f j).opensRange),
    D.map i j V (hi.trans inf_le_right) (hj.trans inf_le_right) ((D.obj i).res hi (s i)) =
      (D.obj j).res hj (s j)

/-- The matching families over an open. -/
def sections (W : X.Opens) : AddSubgroup (∀ i, Γ(D.obj i, W ⊓ (f i).opensRange)) where
  carrier := {s | D.IsMatching s}
  add_mem' {a b} ha hb := fun i j V hi hj ↦ by
    rw [Pi.add_apply, Pi.add_apply, res_add, res_add, map_add, ha i j V hi hj, hb i j V hi hj]
  zero_mem' := fun i j V hi hj ↦ by
    rw [Pi.zero_apply, Pi.zero_apply, res_zero, res_zero, map_zero]
  neg_mem' {a} ha := fun i j V hi hj ↦ by
    simp only [res, Pi.neg_apply, map_neg] at ha ⊢
    rw [neg_inj]
    exact ha i j V hi hj

instance (W : X.Opens) : SMul Γ(X, W) (D.sections W) where
  smul r s := ⟨fun i ↦ X.presheaf.map (homOfLE inf_le_left).op r • s.1 i, fun i j V hi hj ↦ by
    rw [res_smul, res_smul, LinearMap.map_smul, s.2 i j V hi hj]
    congr 1
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
      ← Functor.map_comp]
    rfl⟩

lemma sections_smul_apply {W : X.Opens} (r : Γ(X, W)) (s : D.sections W) (i : ι) :
    (r • s).1 i =
      X.presheaf.map (homOfLE (inf_le_left : W ⊓ (f i).opensRange ≤ W)).op r • s.1 i :=
  rfl

instance (W : X.Opens) : Module Γ(X, W) (D.sections W) where
  one_smul s := Subtype.ext (funext fun i ↦ by rw [sections_smul_apply, map_one, one_smul])
  mul_smul r r' s := Subtype.ext (funext fun i ↦ by
    rw [sections_smul_apply, map_mul, mul_smul, sections_smul_apply, sections_smul_apply])
  smul_zero r := Subtype.ext (funext fun i ↦ by
    rw [sections_smul_apply]; exact smul_zero _)
  smul_add r a b := Subtype.ext (funext fun i ↦ by
    rw [sections_smul_apply]; exact smul_add _ _ _)
  add_smul r r' s := Subtype.ext (funext fun i ↦ by
    rw [sections_smul_apply, map_add, add_smul]; rfl)
  zero_smul s := Subtype.ext (funext fun i ↦ by
    rw [sections_smul_apply, map_zero, zero_smul]; rfl)

/-- Restriction of matching families. -/
def restrictSections {W W' : X.Opens} (h : W' ≤ W) : D.sections W →+ D.sections W' where
  toFun s := ⟨fun i ↦ (D.obj i).res (inf_le_inf_right _ h) (s.1 i), fun i j V hi hj ↦ by
    rw [res_res, res_res]
    exact s.2 i j V _ _⟩
  map_zero' := Subtype.ext (funext fun i ↦ res_zero _)
  map_add' a b := Subtype.ext (funext fun i ↦ res_add _ _ _)

/-- The abelian presheaf of matching families. -/
def presheafAb : TopCat.Presheaf Ab.{u} X.toTopCat where
  obj W := AddCommGrpCat.of (D.sections W.unop)
  map i := AddCommGrpCat.ofHom (D.restrictSections i.unop.le)
  map_id W := AddCommGrpCat.ext fun (s : D.sections W.unop) ↦
    show D.restrictSections (le_refl W.unop) s = s from
      Subtype.ext (funext fun i ↦ res_self (s.1 i))
  map_comp {W _ _} a b := AddCommGrpCat.ext fun (s : D.sections W.unop) ↦
    show D.restrictSections (a ≫ b).unop.le s =
        D.restrictSections b.unop.le (D.restrictSections a.unop.le s) from
      Subtype.ext (funext fun i ↦ (res_res _ _ (s.1 i)).symm)

instance (W : (Opens X)ᵒᵖ) : Module (X.ringCatSheaf.obj.obj W) (D.presheafAb.obj W) :=
  inferInstanceAs (Module Γ(X, W.unop) (D.sections W.unop))

/-- The presheaf of modules of matching families. -/
def modulePresheaf : _root_.PresheafOfModules.{u} X.ringCatSheaf.obj :=
  PresheafOfModules.ofPresheaf D.presheafAb fun {W W'} a r s ↦ by
    refine Subtype.ext (funext fun i ↦ ?_)
    change (D.obj i).res (inf_le_inf_right _ a.unop.le)
        (X.presheaf.map (homOfLE inf_le_left).op r • (show D.sections W.unop from s).1 i) = _
    rw [res_smul]
    congr 1
    exact ((ConcreteCategory.congr_hom (X.presheaf.map_comp (homOfLE inf_le_left).op
      (homOfLE (inf_le_inf_right _ a.unop.le)).op) r).symm).trans
      (ConcreteCategory.congr_hom (X.presheaf.map_comp a (homOfLE inf_le_left).op) r)

/-- Matching families glue. -/
theorem isSheaf_presheafAb : D.presheafAb.IsSheaf := by
  refine (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing (F := D.presheafAb)).2
    fun α V sf hsf ↦ ?_
  let W := iSup V
  have hle : ∀ i a, V a ⊓ (f i).opensRange ≤ W ⊓ (f i).opensRange := fun i a ↦
    inf_le_inf_right _ (le_iSup V a)
  have hcov : ∀ i, W ⊓ (f i).opensRange ≤ ⨆ a, V a ⊓ (f i).opensRange := fun i ↦
    (iSup_inf_eq V _).le
  have hglue : ∀ i, ∃! s : Γ(D.obj i, W ⊓ (f i).opensRange), ∀ a,
      (D.obj i).res (hle i a) s = (show D.sections (V a) from sf a).1 i := fun i ↦
    TopCat.Sheaf.existsUnique_gluing' (⟨(D.obj i).presheaf, (D.obj i).isSheaf⟩ : TopCat.Sheaf Ab X)
      _ _ (fun a ↦ homOfLE (hle i a)) (hcov i) _ fun a b ↦ by
        have h : (D.obj i).res
              (inf_le_inf_right _ inf_le_left : (V a ⊓ V b) ⊓ _ ≤ V a ⊓ (f i).opensRange)
              ((show D.sections (V a) from sf a).1 i) =
            (D.obj i).res (inf_le_inf_right _ inf_le_right)
              ((show D.sections (V b) from sf b).1 i) :=
          congrFun (congrArg Subtype.val (hsf a b)) i
        have hle' : (V a ⊓ (f i).opensRange) ⊓ (V b ⊓ (f i).opensRange) ≤
            (V a ⊓ V b) ⊓ (f i).opensRange :=
          le_inf (inf_le_inf inf_le_left inf_le_left) (inf_le_left.trans inf_le_right)
        have := congr((D.obj i).res hle' $h)
        rw [res_res, res_res] at this
        exact this
  choose s hs hsu using hglue
  refine ⟨(⟨s, fun i j V' hi hj ↦ ?_⟩ : D.sections W),
    fun a ↦ Subtype.ext (funext fun i ↦ hs i a),
    fun t ht ↦ Subtype.ext (funext fun i ↦ hsu i ((show D.sections W from t).1 i)
      fun a ↦ congrFun (congrArg Subtype.val (ht a)) i)⟩
  refine eq_of_forall_res_eq (fun a ↦ V' ⊓ V a) (fun a ↦ inf_le_left) ?_ fun a ↦ ?_
  · rw [← inf_iSup_eq]
    exact le_inf le_rfl (hi.trans inf_le_left)
  · rw [D.map_res, res_res, res_res]
    have hi' : V' ⊓ V a ≤ V a ⊓ (f i).opensRange :=
      le_inf inf_le_right (inf_le_left.trans (hi.trans inf_le_right))
    have hj' : V' ⊓ V a ≤ V a ⊓ (f j).opensRange :=
      le_inf inf_le_right (inf_le_left.trans (hj.trans inf_le_right))
    rw [← res_res (hle i a) hi', ← res_res (hle j a) hj', hs, hs]
    exact (show D.sections (V a) from sf a).2 i j _ hi' hj'

/-- The glued sheaf of modules. -/
def glued : X.Modules where
  val := D.modulePresheaf
  isSheaf := D.isSheaf_presheafAb

/-- A section of the glued module over an open inside the `i`-th range, seen in the `i`-th
module. -/
def proj (i : ι) (W : X.Opens) (hW : W ≤ (f i).opensRange) :
    Γ(D.glued, W) →ₗ[Γ(X, W)] Γ(D.obj i, W) where
  toFun s := (D.obj i).res (le_inf le_rfl hW) ((show D.sections W from s).1 i)
  map_add' _ _ := res_add _ _ _
  map_smul' r s := by
    refine (res_smul _ _ _).trans ?_
    simp only [RingHom.id_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
      homOfLE_comp]
    simp

lemma res_proj {i : ι} {W W' : X.Opens} (hW : W ≤ (f i).opensRange) (h : W' ≤ W)
    (s : Γ(D.glued, W)) :
    (D.obj i).res h (D.proj i W hW s) = D.proj i W' (h.trans hW) (D.glued.res h s) := by
  change (D.obj i).res h ((D.obj i).res _ _) = (D.obj i).res _ ((D.obj i).res _ _)
  rw [res_res, res_res]

lemma map_proj {i j : ι} {W : X.Opens} (hi : W ≤ (f i).opensRange) (hj : W ≤ (f j).opensRange)
    (s : Γ(D.glued, W)) : D.map i j W hi hj (D.proj i W hi s) = D.proj j W hj s :=
  (show D.sections W from s).2 i j W (le_inf le_rfl hi) (le_inf le_rfl hj)

/-- The section of the glued module with the given component. -/
def lift (i : ι) (W : X.Opens) (hW : W ≤ (f i).opensRange) :
    Γ(D.obj i, W) →ₗ[Γ(X, W)] Γ(D.glued, W) where
  toFun x := show D.sections W from
    ⟨fun j ↦ D.map i j _ (inf_le_left.trans hW) inf_le_right ((D.obj i).res inf_le_left x),
      fun j l V hj hl ↦ by
        rw [D.map_res, D.map_res, D.map_map, res_res, res_res]⟩
  map_add' x y := Subtype.ext (funext fun j ↦ by
    change D.map i j _ _ _ _ = _
    rw [res_add, map_add]; rfl)
  map_smul' r x := Subtype.ext (funext fun j ↦ by
    change D.map i j _ _ _ _ = X.presheaf.map (homOfLE inf_le_left).op r • _
    rw [res_smul, LinearMap.map_smul])

lemma proj_lift {i : ι} {W : X.Opens} (hW : W ≤ (f i).opensRange) (x : Γ(D.obj i, W)) :
    D.proj i W hW (D.lift i W hW x) = x := by
  change (D.obj i).res _ (D.map i i _ _ _ _) = x
  rw [D.map_self, res_res, res_self]

lemma lift_proj {i : ι} {W : X.Opens} (hW : W ≤ (f i).opensRange) (s : Γ(D.glued, W)) :
    D.lift i W hW (D.proj i W hW s) = s := by
  refine Subtype.ext (funext fun j ↦ ?_)
  change D.map i j _ _ _ ((D.obj i).res inf_le_left ((D.obj i).res _ _)) = _
  rw [res_res]
  exact ((show D.sections W from s).2 i j _ (le_inf inf_le_left (inf_le_left.trans hW))
    le_rfl).trans (res_self _)

lemma res_lift {i : ι} {W W' : X.Opens} (hW : W ≤ (f i).opensRange) (h : W' ≤ W)
    (x : Γ(D.obj i, W)) :
    D.glued.res h (D.lift i W hW x) = D.lift i W' (h.trans hW) ((D.obj i).res h x) := by
  refine Subtype.ext (funext fun j ↦ ?_)
  change (D.obj j).res _ (D.map i j _ _ _ _) = D.map i j _ _ _ _
  rw [D.map_res, res_res, res_res]

/-- Over the `i`-th range the glued module is the `i`-th module. -/
def gluedIso (i : ι) : D.glued.restrict (f i) ≅ (D.obj i).restrict (f i) where
  hom := (exists_hom_appOn (D.proj i) (D.res_proj)).choose
  inv := (exists_hom_appOn (D.lift i) (D.res_lift)).choose
  hom_inv_id := hom_ext_appOn fun W hW x ↦ by
    rw [appOn_comp, (exists_hom_appOn (D.proj i) D.res_proj).choose_spec,
      (exists_hom_appOn (D.lift i) D.res_lift).choose_spec, appOn_id, lift_proj]
  inv_hom_id := hom_ext_appOn fun W hW x ↦ by
    rw [appOn_comp, (exists_hom_appOn (D.lift i) D.res_lift).choose_spec,
      (exists_hom_appOn (D.proj i) D.res_proj).choose_spec, appOn_id, proj_lift]

lemma appOn_gluedIso_hom {i : ι} {W : X.Opens} (hW : W ≤ (f i).opensRange) (s : Γ(D.glued, W)) :
    appOn (D.gluedIso i).hom W hW s = D.proj i W hW s :=
  (exists_hom_appOn (D.proj i) D.res_proj).choose_spec W hW s

/-- The isomorphisms to the given modules induce the given maps on the overlaps. -/
theorem map_appOn_gluedIso {i j : ι} {W : X.Opens} (hi : W ≤ (f i).opensRange)
    (hj : W ≤ (f j).opensRange) (s : Γ(D.glued, W)) :
    D.map i j W hi hj (appOn (D.gluedIso i).hom W hi s) = appOn (D.gluedIso j).hom W hj s := by
  rw [appOn_gluedIso_hom, appOn_gluedIso_hom, map_proj]

end GlueData

section Invertible

/-- A restriction along an open immersion of an invertible module is invertible. -/
lemma IsInvertible.restrict {L : X.Modules} (h : L.IsInvertible) (f : Y ⟶ X) [IsOpenImmersion f] :
    IsInvertible (L.restrict f) :=
  (h.pullback f).of_iso ((restrictFunctorIsoPullback f).app L).symm

/-- A module whose restrictions to the members of a cover are invertible is invertible. -/
theorem IsInvertible.of_forall_restrict {L : X.Modules} {ι : Type*} {Z : ι → Scheme.{u}}
    (f : ∀ i, Z i ⟶ X) [∀ i, IsOpenImmersion (f i)] (hcov : ⨆ i, (f i).opensRange = ⊤)
    (h : ∀ i, IsInvertible (L.restrict (f i))) : L.IsInvertible := fun x ↦ by
  obtain ⟨i, y, rfl⟩ := Opens.mem_iSup.1 (hcov.ge (Opens.mem_top x))
  obtain ⟨U, hU, ⟨φ⟩⟩ := h i y
  let e := (f i).isoImage U
  refine ⟨f i ''ᵁ U, ⟨y, hU, rfl⟩, ⟨?_⟩⟩
  have he : e.inv ≫ U.ι ≫ f i = (f i ''ᵁ U).ι := (f i).isoImage_inv_ι U
  exact ((restrictFunctorCongr he.symm).app L) ≪≫
    ((restrictFunctorComp e.inv (U.ι ≫ f i)).app L) ≪≫
    (restrictFunctor e.inv).mapIso ((restrictFunctorComp U.ι (f i)).app L ≪≫ φ) ≪≫
    restrictUnitIso e.inv

theorem GlueData.isInvertible_glued {ι : Type u} {Z : ι → Scheme.{u}} {f : ∀ i, Z i ⟶ X}
    [∀ i, IsOpenImmersion (f i)] (D : GlueData f) (hcov : ⨆ i, (f i).opensRange = ⊤)
    (h : ∀ i, IsInvertible ((D.obj i).restrict (f i))) : IsInvertible D.glued :=
  IsInvertible.of_forall_restrict f hcov fun i ↦ (h i).of_iso (D.gluedIso i).symm

end Invertible

end AlgebraicGeometry.Scheme.Modules
