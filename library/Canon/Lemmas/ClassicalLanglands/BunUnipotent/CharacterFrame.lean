import Canon.ClassicalLanglands.Curve.RationalSection
import Canon.ClassicalLanglands.Representation.Character
import Canon.ClassicalLanglands.TorsorBundle
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.TwoChartTorsor
import Canon.Lemmas.ClassicalLanglands.SquareRoot.TorsorVectorBundle
import Canon.Lemmas.ClassicalLanglands.TorusTorsor.Characters
import Canon.Lemmas.ClassicalLanglands.TorusTorsor.OpenGlue
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Frames of the line of a character of a torsor of a split torus

Let `F` be a torsor of the split torus `Spec k[M]` on `Y` with a section `σ` over an open `U`.
A point `p` over `U` is `σ(π p) g(p)` for a unique `g(p)`, and `p ↦ χ(g(p))⁻¹` is a frame over `U`
of the line associated with a character `χ`. For two sections with `σ₁ = σ₀ τ` on the intersection
the frames satisfy `e₁ = χ(τ) e₀`.

## Main results

* `AlgebraicGeometry.SplitTorus.exists_characterFrames`: the two frames and their transition.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace
open ClassicalLanglands
open scoped MonObj TensorProduct

namespace AlgebraicGeometry

variable {B : Scheme.{u}} {Z Z' : Over B}

/-- A morphism over `B` restricted to opens. -/
def openRestrict (ψ : Z' ⟶ Z) {V : Z.left.Opens} {V' : Z'.left.Opens} (e : V' ≤ ψ.left ⁻¹ᵁ V) :
    openOver V' ⟶ openOver V :=
  Over.homMk (ψ.left.resLE V V' e) (by simp)

/-- A restricted morphism lies over the morphism. -/
@[reassoc (attr := simp)]
theorem openRestrict_openι (ψ : Z' ⟶ Z) {V : Z.left.Opens} {V' : Z'.left.Opens}
    (e : V' ≤ ψ.left ⁻¹ᵁ V) : openRestrict ψ e ≫ openι V = openι V' ≫ ψ :=
  Over.OverMorphism.ext (Scheme.Hom.resLE_comp_ι _ _)

/-- Restrictions of morphisms compose. -/
theorem openRestrict_comp {Z'' : Over B} (ψ : Z'' ⟶ Z') (φ : Z' ⟶ Z) {V : Z.left.Opens}
    {V' : Z'.left.Opens} {V'' : Z''.left.Opens} (e : V' ≤ φ.left ⁻¹ᵁ V)
    (e' : V'' ≤ ψ.left ⁻¹ᵁ V') :
    openRestrict ψ e' ≫ openRestrict φ e =
      openRestrict (ψ ≫ φ) (e'.trans fun _ h ↦ e h) :=
  openι_cancel (by simp [openRestrict_openι_assoc])

/-- Restrictions of equal morphisms are equal. -/
theorem openRestrict_congr {ψ φ : Z' ⟶ Z} (h : ψ = φ) {V : Z.left.Opens} {V' : Z'.left.Opens}
    (e : V' ≤ ψ.left ⁻¹ᵁ V) (e' : V' ≤ φ.left ⁻¹ᵁ V) : openRestrict ψ e = openRestrict φ e' :=
  openι_cancel (by simp [h])

/-- The inclusion of a smaller open subscheme. -/
def openRes {U V : Z.left.Opens} (h : V ≤ U) : openOver V ⟶ openOver U :=
  openRestrict (𝟙 Z) fun _ hx ↦ h hx

/-- The inclusion of a smaller open subscheme lies over the scheme. -/
@[reassoc (attr := simp)]
theorem openRes_openι {U V : Z.left.Opens} (h : V ≤ U) : openRes h ≫ openι U = openι V :=
  (openRestrict_openι _ _).trans (Category.comp_id _)

namespace SplitTorus

section Functions

variable {k : Type u} [CommRing k] {M : Type u} [AddCommGroup M]
  {Z Z' : Over (Spec (CommRingCat.of k))}

/-- The functions of a point of the torus on an open subscheme: one for each character. -/
def charFun (W : Z.left.Opens) :
    (openOver W ⟶ scheme k M) →* (Multiplicative M →* Γ(Z.left, W)) where
  toFun x := (W.topIso.hom.hom.toMonoidHom.comp
    (Units.coeHom Γ((openOver W).left, ⊤))).comp (charactersEquiv M _ x)
  map_one' := by ext m; simp
  map_mul' x y := by ext m; simp

/-- The functions of a point pull back along morphisms. -/
theorem charFun_openRestrict (ψ : Z' ⟶ Z) {V : Z.left.Opens} {V' : Z'.left.Opens}
    (e : V' ≤ ψ.left ⁻¹ᵁ V) (x : openOver V ⟶ scheme k M) (m : Multiplicative M) :
    charFun V' (openRestrict ψ e ≫ x) m = ψ.left.appLE V V' e (charFun V x m) := by
  have h : (openRestrict ψ e).left.appTop ≫ V'.topIso.hom =
      V.topIso.hom ≫ ψ.left.appLE V V' e := by
    change (ψ.left.resLE V V' e).appTop ≫ V'.topIso.hom = _
    rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE, Scheme.Hom.resLE_appLE,
      Scheme.Opens.topIso_hom, Scheme.Opens.topIso_hom]
    exact (ψ.left.appLE_map _ _).trans (ψ.left.map_appLE _ _).symm
  change V'.topIso.hom (charactersEquiv M _ (openRestrict ψ e ≫ x) m : Γ((openOver V').left, ⊤)) = _
  rw [characters_comp]
  exact congrArg (fun φ ↦ φ.hom (charactersEquiv M _ x m : Γ((openOver V).left, ⊤))) h

/-- The functions of a point given on all of `Z` are the values of its characters. -/
theorem charFun_openι (h : Z ⟶ scheme k M) (W : Z.left.Opens) (m : M) :
    charFun W (openι W ≫ h) (Multiplicative.ofAdd m) =
      h.left.appLE ⊤ W le_top
        ((Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra k M))).inv
          (AddMonoidAlgebra.single m 1)) := by
  let x : openOver W ⟶ scheme k M := openι W ≫ h
  let a := charactersEquiv M _ x
  let := globalAlgebra (openOver W)
  let φ : CommRingCat.of (AddMonoidAlgebra k M) ⟶ Γ((openOver W).left, ⊤) :=
    CommRingCat.ofHom (convEquiv k Γ((openOver W).left, ⊤) a).ofConv.toRingHom
  have hx : x.left = (openOver W).left.toSpecΓ ≫ Spec.map φ :=
    congrArg (fun f ↦ f.left) ((charactersEquiv M _).symm_apply_apply x).symm
  have ha : (a (Multiplicative.ofAdd m) : Γ((openOver W).left, ⊤)) =
      x.left.appTop ((Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra k M))).inv
        (AddMonoidAlgebra.single m 1)) := by
    rw [hx]
    refine Eq.trans ?_ (congrArg (fun f ↦ f.hom (AddMonoidAlgebra.single m 1))
      (ΓSpecIso_inv_toSpecΓ_SpecMap φ)).symm
    change _ = AddMonoidAlgebra.lift k Γ((openOver W).left, ⊤) M ((Units.coeHom _).comp a)
      (AddMonoidAlgebra.single m 1)
    rw [AddMonoidAlgebra.lift_single, one_smul]
    rfl
  have e : x.left.appTop ≫ W.topIso.hom = h.left.appLE ⊤ W le_top := by
    change (W.ι ≫ h.left).appTop ≫ _ = _
    rw [Scheme.Hom.appTop, Scheme.Hom.comp_app, Scheme.Opens.ι_app, Scheme.Opens.topIso_hom,
      Scheme.Hom.app_eq_appLE]
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (h.left.appLE ⊤ _ le_rfl ≫ ·) (Z.left.presheaf.map_comp _ _).symm).trans ?_
    exact h.left.appLE_map _ _
  change W.topIso.hom (a (Multiplicative.ofAdd m) : Γ((openOver W).left, ⊤)) = _
  rw [ha]
  exact congrArg (fun f ↦ f.hom ((Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra k M))).inv
    (AddMonoidAlgebra.single m 1))) e

/-- The functions of a point restrict. -/
theorem charFun_openRes {U V : Z.left.Opens} (h : V ≤ U) (x : openOver U ⟶ scheme k M)
    (m : Multiplicative M) :
    charFun V (openRes h ≫ x) m = Z.left.presheaf.map (homOfLE h).op (charFun U x m) :=
  (charFun_openRestrict (𝟙 Z) _ x m).trans (congrArg (fun φ ↦ φ.hom (charFun U x m))
    (show (𝟙 Z.left : Z.left ⟶ Z.left).appLE U V (fun _ hx ↦ h hx) =
      Z.left.presheaf.map (homOfLE h).op from Category.id_comp _))

end Functions

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M]
  {Y : Over (Spec (CommRingCat.of k))} (F : SchemeTorsor (scheme k M) Y)

/-- The function of a character at a point of the torus over the preimage of an open. -/
abbrev frameFun {U : Y.left.Opens} (g : openOver (W := F.tot) (F.proj.left ⁻¹ᵁ U) ⟶ scheme k M)
    (χ : M) : totalSections Y.hom F.proj.left U :=
  show Γ(F.tot.left, F.proj.left ⁻¹ᵁ U) from charFun _ g (Multiplicative.ofAdd χ)

/-- The product `P × G` over `k`. -/
abbrev productOver : Over (Spec (CommRingCat.of k)) :=
  Over.mk (pullback.fst (F.proj.left ≫ Y.hom)
    (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M)))) ≫ F.proj.left ≫ Y.hom)

/-- The projection `P × G ⟶ P` over `k`. -/
abbrev productProj : productOver F ⟶ F.tot :=
  Over.homMk (pullback.fst _ _) (congrArg (pullback.fst _ _ ≫ ·) (Over.w F.proj).symm)

/-- The projection `P × G ⟶ G` over `k`. -/
abbrev productGroup : productOver F ⟶ scheme k M :=
  Over.homMk (pullback.snd _ _) pullback.condition.symm

/-- The action `P × G ⟶ P` over `k`. -/
abbrev productAct : productOver F ⟶ F.tot :=
  Over.homMk F.schemeAct (by
    change F.schemeAct ≫ F.tot.hom = _
    rw [← Over.w F.proj, ← Category.assoc, F.schemeAct_proj, Category.assoc]
    rfl)

/-- The action read on the product over `k`. -/
theorem productAct_eq : productAct F = lift (productProj F) (productGroup F) ≫ F.act := by
  refine Over.OverMorphism.ext (congrArg (· ≫ F.act.left) ?_)
  refine Eq.trans ?_ (Over.lift_left (productProj F) (productGroup F)).symm
  exact pullback.hom_ext
    ((pullback.lift_fst _ _ _).trans ((Category.comp_id _).trans (pullback.lift_fst _ _ _).symm))
    ((pullback.lift_snd _ _ _).trans ((Category.comp_id _).trans (pullback.lift_snd _ _ _).symm))

variable {U : Y.left.Opens} (σ : openOver U ⟶ F.tot)

/-- A section gives, over the preimage of its domain, the point of the torus carrying the section
to the tautological point. -/
theorem existsUnique_translation_section (hσ : σ ≫ F.proj = openι U) :
    ∃! g : openOver (W := F.tot) (F.proj.left ⁻¹ᵁ U) ⟶ scheme k M,
      lift (openRestrict F.proj le_rfl ≫ σ) g ≫ F.act = openι (F.proj.left ⁻¹ᵁ U) :=
  F.existsUnique_translation _ _ (by rw [Category.assoc, hσ, openRestrict_openι])

variable {σ} {g : openOver (W := F.tot) (F.proj.left ⁻¹ᵁ U) ⟶ scheme k M}

/-- The point of the torus moves with the action. -/
theorem actMap_frameFun (hσ : σ ≫ F.proj = openι U)
    (hg : lift (openRestrict F.proj le_rfl ≫ σ) g ≫ F.act = openι (F.proj.left ⁻¹ᵁ U)) (χ : M) :
    actMap Y.hom F.proj.left F.schemeAct F.schemeAct_proj U (frameFun F g χ) =
      projMap (H := AddMonoidAlgebra k M) Y.hom F.proj.left U (frameFun F g χ) *
        groupMap Y.hom F.proj.left U (AddMonoidAlgebra.single χ 1) := by
  let W' : (productOver F).left.Opens := pullback.fst (F.proj.left ≫ Y.hom)
    (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M)))) ⁻¹ᵁ (F.proj.left ⁻¹ᵁ U)
  have ea : W' ≤ (productAct F).left ⁻¹ᵁ (F.proj.left ⁻¹ᵁ U) :=
    (fst_preimage_eq Y.hom F.proj.left F.schemeAct F.schemeAct_proj U).le
  let p : openOver W' ⟶ openOver (F.proj.left ⁻¹ᵁ U) := openRestrict (productProj F) le_rfl
  let a : openOver W' ⟶ openOver (F.proj.left ⁻¹ᵁ U) := openRestrict (productAct F) ea
  let x : openOver (W := F.tot) (F.proj.left ⁻¹ᵁ U) ⟶ F.tot := openRestrict F.proj le_rfl ≫ σ
  have hax : a ≫ x = p ≫ x := by
    simp only [x, ← Category.assoc]
    congr 1
    exact (openRestrict_comp _ _ _ _).trans ((openRestrict_congr (Over.OverMorphism.ext
      (f := productAct F ≫ F.proj) (g := productProj F ≫ F.proj) F.schemeAct_proj) _ _).trans
        (openRestrict_comp _ _ _ _).symm)
  have key : a ≫ g = p ≫ g * openι W' ≫ productGroup F := by
    have hp : (p ≫ x) ≫ F.proj = (a ≫ openι (F.proj.left ⁻¹ᵁ U)) ≫ F.proj := by
      rw [← hax]
      simp only [x, Category.assoc, hσ, openRestrict_openι]
    refine (F.existsUnique_translation (p ≫ x) (a ≫ openι _) hp).unique ?_ ?_
    · rw [← hax, ← hg, comp_lift_assoc]
    · have h₁ : a ≫ openι (F.proj.left ⁻¹ᵁ U) =
          lift (p ≫ openι (F.proj.left ⁻¹ᵁ U)) (openι W' ≫ productGroup F) ≫ F.act := by
        rw [openRestrict_openι (productAct F) ea,
          openRestrict_openι (productProj F) (le_rfl : W' ≤ _), productAct_eq, comp_lift_assoc]
      rw [h₁, ← hg, comp_lift_assoc]
      exact F.action.act_mul _ _ _
  have h := congrArg (fun y ↦ charFun W' y (Multiplicative.ofAdd χ)) key
  simp only [map_mul, MonoidHom.mul_apply] at h
  exact (charFun_openRestrict (productAct F) ea g _).symm.trans (h.trans (congrArg₂ (· * ·)
    (charFun_openRestrict (productProj F) (le_rfl : W' ≤ _) g _)
    (charFun_openι (productGroup F) W' χ)))

/-- The point of the torus of a translated section. -/
theorem frameFun_transition {U₀ U₁ : Y.left.Opens} {σ₀ : openOver U₀ ⟶ F.tot}
    {σ₁ : openOver U₁ ⟶ F.tot} (hσ₀ : σ₀ ≫ F.proj = openι U₀)
    {g₀ : openOver (W := F.tot) (F.proj.left ⁻¹ᵁ U₀) ⟶ scheme k M}
    {g₁ : openOver (W := F.tot) (F.proj.left ⁻¹ᵁ U₁) ⟶ scheme k M}
    (hg₀ : lift (openRestrict F.proj le_rfl ≫ σ₀) g₀ ≫ F.act = openι (F.proj.left ⁻¹ᵁ U₀))
    (hg₁ : lift (openRestrict F.proj le_rfl ≫ σ₁) g₁ ≫ F.act = openι (F.proj.left ⁻¹ᵁ U₁))
    (τ : openOver (U₀ ⊓ U₁) ⟶ scheme k M)
    (hτ : openRes (inf_le_right : U₀ ⊓ U₁ ≤ U₁) ≫ σ₁ =
      lift (openRes (inf_le_left : U₀ ⊓ U₁ ≤ U₀) ≫ σ₀) τ ≫ F.act) (χ : M) :
    totalRes Y.hom F.proj.left (inf_le_left : U₀ ⊓ U₁ ≤ U₀) (frameFun F g₀ χ) =
      (show totalSections Y.hom F.proj.left (U₀ ⊓ U₁) from
          (F.proj.left.app (U₀ ⊓ U₁)).hom (charFun _ τ (Multiplicative.ofAdd χ))) *
        totalRes Y.hom F.proj.left (inf_le_right : U₀ ⊓ U₁ ≤ U₁) (frameFun F g₁ χ) := by
  let W : F.tot.left.Opens := F.proj.left ⁻¹ᵁ (U₀ ⊓ U₁)
  let r₀ : openOver W ⟶ openOver (F.proj.left ⁻¹ᵁ U₀) :=
    openRes (show W ≤ F.proj.left ⁻¹ᵁ U₀ from fun _ h ↦ h.1)
  let r₁ : openOver W ⟶ openOver (F.proj.left ⁻¹ᵁ U₁) :=
    openRes (show W ≤ F.proj.left ⁻¹ᵁ U₁ from fun _ h ↦ h.2)
  let q : openOver W ⟶ openOver (U₀ ⊓ U₁) := openRestrict F.proj le_rfl
  have hq₀ : r₀ ≫ openRestrict F.proj le_rfl = q ≫ openRes inf_le_left :=
    openι_cancel (by simp [r₀, q])
  have hq₁ : r₁ ≫ openRestrict F.proj le_rfl = q ≫ openRes inf_le_right :=
    openι_cancel (by simp [r₁, q])
  have key : r₀ ≫ g₀ = q ≫ τ * r₁ ≫ g₁ := by
    refine (F.existsUnique_translation (q ≫ openRes inf_le_left ≫ σ₀) (openι W)
      (by rw [Category.assoc, Category.assoc, hσ₀, openRes_openι, openRestrict_openι])).unique ?_ ?_
    · have h := r₀ ≫= hg₀
      rw [comp_lift_assoc, reassoc_of% hq₀, openRes_openι] at h
      exact h
    · have h := r₁ ≫= hg₁
      rw [comp_lift_assoc, reassoc_of% hq₁, openRes_openι, hτ,
        comp_lift_assoc] at h
      exact (F.action.act_mul _ _ _).trans h
  have h := congrArg (fun y ↦ charFun W y (Multiplicative.ofAdd χ)) key
  simp only [map_mul, MonoidHom.mul_apply, r₀, r₁, q, charFun_openRes, charFun_openRestrict] at h
  refine h.trans (congrArg (· * _) ?_)
  rw [Scheme.Hom.app_eq_appLE]

omit F in
/-- Opposite characters have inverse functions. -/
theorem charFun_mul_neg {Z : Over (Spec (CommRingCat.of k))} {W : Z.left.Opens}
    (x : openOver W ⟶ scheme k M) (χ : M) :
    charFun W x (Multiplicative.ofAdd χ) * charFun W x (Multiplicative.ofAdd (-χ)) = 1 := by
  rw [← map_mul, ← ofAdd_add, add_neg_cancel, ofAdd_zero, map_one]

omit F in
/-- The basis vector of the line of a character. -/
abbrev lineVector (χ : M) : FDComod.character k χ :=
  (1 : k)

omit F in
/-- A vector of the line with coefficients in an algebra is a multiple of the basis vector. -/
theorem exists_eq_tmul_lineVector {A : Type u} [CommRing A] [Algebra k A] (χ : M)
    (x : A ⊗[k] FDComod.character k χ) : ∃ a : A, x = a ⊗ₜ lineVector (k := k) χ := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, (TensorProduct.zero_tmul _ _).symm⟩
  | tmul a c =>
    refine ⟨(show k from c) • a, ?_⟩
    rw [TensorProduct.smul_tmul]
    exact congrArg (a ⊗ₜ[k] ·) (mul_one (show k from c)).symm
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, (TensorProduct.add_tmul _ _ _).symm⟩

omit F in
/-- The coefficient of the basis vector is unique. -/
theorem tmul_lineVector_injective {A : Type u} [CommRing A] [Algebra k A] (χ : M) :
    Function.Injective fun a : A ↦ a ⊗ₜ[k] lineVector (k := k) χ := fun a b h ↦ by
  have h' := congrArg (show A ⊗[k] FDComod.character k χ →ₗ[k] A from
    (TensorProduct.rid k A).toLinearMap) h
  exact (one_smul k a).symm.trans (h'.trans (one_smul k b))

/-- A multiple of the basis vector is equivariant when its coefficient moves by the character. -/
theorem mem_equivariantSections_lineVector_iff (U : Y.left.Opens) (χ : M)
    (a : totalSections Y.hom F.proj.left U) :
    a ⊗ₜ[k] lineVector (k := k) χ ∈ equivariantSections Y.hom F.proj.left F.schemeAct F.schemeAct_proj
        (FDComod.character k χ) U ↔
      projMap (H := AddMonoidAlgebra k M) Y.hom F.proj.left U a =
        actMap Y.hom F.proj.left F.schemeAct F.schemeAct_proj U a *
          groupMap Y.hom F.proj.left U (AddMonoidAlgebra.single χ 1) := by
  have hc : evalCoact (H := AddMonoidAlgebra k M) Y.hom F.proj.left (FDComod.character k χ) U
      (lineVector (k := k) χ) = groupMap Y.hom F.proj.left U (AddMonoidAlgebra.single χ 1) ⊗ₜ lineVector (k := k) χ :=
    rfl
  change constTwist Y.hom F.proj.left (FDComod.character k χ) U _ =
    actTwist Y.hom F.proj.left F.schemeAct F.schemeAct_proj (FDComod.character k χ) U _ ↔ _
  rw [actTwist_tmul, hc, TensorProduct.smul_tmul', smul_eq_mul]
  exact (tmul_lineVector_injective χ).eq_iff

/-- The section of the line of `χ` of a point of the torus. -/
theorem frameFun_tmul_mem (hσ : σ ≫ F.proj = openι U)
    (hg : lift (openRestrict F.proj le_rfl ≫ σ) g ≫ F.act = openι (F.proj.left ⁻¹ᵁ U)) (χ : M) :
    frameFun F g (-χ) ⊗ₜ[k] lineVector (k := k) χ ∈
      equivariantSections Y.hom F.proj.left F.schemeAct F.schemeAct_proj
        (FDComod.character k χ) U := by
  rw [mem_equivariantSections_lineVector_iff, actMap_frameFun F hσ hg, mul_assoc, ← map_mul,
    AddMonoidAlgebra.single_mul_single, neg_add_cancel, one_mul]
  exact (mul_one _).symm.trans (congrArg (_ * ·) (map_one _).symm)

/-- **The frame of the line of a character given by a section.** -/
theorem isTrivializingSection_frame (hσ : σ ≫ F.proj = openι U)
    (hg : lift (openRestrict F.proj le_rfl ≫ σ) g ≫ F.act = openι (F.proj.left ⁻¹ᵁ U)) (χ : M) :
    (F.associatedBundle (FDComod.character k χ)).IsTrivializingSection (V := U)
      ⟨_, frameFun_tmul_mem F hσ hg χ⟩ := by
  have hT := isTorsorAction_of_schemeTorsor F F.schemeAct rfl F.schemeAct_proj
  intro W hW
  let a := totalRes Y.hom F.proj.left hW (frameFun F g (-χ))
  let c := totalRes Y.hom F.proj.left hW (frameFun F g χ)
  have hac : a * c = 1 := by
    rw [← map_mul, mul_comm]
    exact (congrArg _ (charFun_mul_neg g χ)).trans (map_one _)
  let pr := projMap (H := AddMonoidAlgebra k M) Y.hom F.proj.left W
  let act := actMap Y.hom F.proj.left F.schemeAct F.schemeAct_proj W
  let χG := groupMap (H := AddMonoidAlgebra k M) Y.hom F.proj.left W (AddMonoidAlgebra.single χ 1)
  have ha : pr a = act a * χG := (mem_equivariantSections_lineVector_iff F W χ a).1
    (equivariantRes Y.hom F.proj.left F.schemeAct F.schemeAct_proj _ hW
      ⟨_, frameFun_tmul_mem F hσ hg χ⟩).2
  have hc : act c = χG * pr c := by
    calc act c = act c * (pr a * pr c) := by rw [← map_mul, hac, map_one, mul_one]
      _ = (act a * act c) * (χG * pr c) := by rw [ha]; ring
      _ = χG * pr c := by rw [← map_mul, hac, map_one, one_mul]
  refine ⟨fun r r' h ↦ ?_, fun s ↦ ?_⟩
  · have h' : SquareRoot.toTotal Y.hom F.proj.left W r * a =
        SquareRoot.toTotal Y.hom F.proj.left W r' * a :=
      tmul_lineVector_injective χ (congrArg Subtype.val h)
    have h'' := congrArg (· * c) h'
    simp only [mul_assoc, hac, mul_one] at h''
    exact SquareRoot.app_injective Y.hom F.proj.left F.schemeAct F.schemeAct_proj
      hT.existsUnique_toTotal W h''
  · let s' : equivariantSections Y.hom F.proj.left F.schemeAct F.schemeAct_proj
      (FDComod.character k χ) W := s
    obtain ⟨b, hb⟩ := exists_eq_tmul_lineVector (k := k) χ s'.1
    have hbb : pr b = act b * χG :=
      (mem_equivariantSections_lineVector_iff F W χ b).1 (hb ▸ s'.2)
    obtain ⟨r, hr, -⟩ := hT.existsUnique_toTotal W (b * c)
      (show pr (b * c) = act (b * c) by rw [map_mul, map_mul, hbb, hc, mul_assoc])
    refine ⟨r, Subtype.ext (Eq.trans ?_ hb.symm)⟩
    change (SquareRoot.toTotal Y.hom F.proj.left W r * a) ⊗ₜ[k] lineVector (k := k) χ = _
    rw [hr, mul_assoc, mul_comm c, hac, mul_one]

/-- **The frames of the line of a character** given by sections on two opens. -/
theorem exists_characterFrames {U₀ U₁ : Y.left.Opens} (σ₀ : openOver U₀ ⟶ F.tot)
    (σ₁ : openOver U₁ ⟶ F.tot) (hσ₀ : σ₀ ≫ F.proj = openι U₀) (hσ₁ : σ₁ ≫ F.proj = openι U₁)
    (τ : openOver (U₀ ⊓ U₁) ⟶ scheme k M)
    (hτ : openRes (inf_le_right : U₀ ⊓ U₁ ≤ U₁) ≫ σ₁ =
      lift (openRes (inf_le_left : U₀ ⊓ U₁ ≤ U₀) ≫ σ₀) τ ≫ F.act) (χ : M) :
    let L := F.associatedBundle (FDComod.character k χ)
    ∃ (e₀ : Γ(L, U₀)) (e₁ : Γ(L, U₁)), L.IsTrivializingSection e₀ ∧ L.IsTrivializingSection e₁ ∧
      L.presheaf.map (homOfLE inf_le_right).op e₁ =
        charFun _ τ (Multiplicative.ofAdd χ) • L.presheaf.map (homOfLE inf_le_left).op e₀ := by
  obtain ⟨g₀, hg₀, -⟩ := existsUnique_translation_section F σ₀ hσ₀
  obtain ⟨g₁, hg₁, -⟩ := existsUnique_translation_section F σ₁ hσ₁
  refine ⟨⟨_, frameFun_tmul_mem F hσ₀ hg₀ χ⟩, ⟨_, frameFun_tmul_mem F hσ₁ hg₁ χ⟩,
    isTrivializingSection_frame F hσ₀ hg₀ χ, isTrivializingSection_frame F hσ₁ hg₁ χ,
    Subtype.ext ?_⟩
  change totalRes Y.hom F.proj.left inf_le_right (frameFun F g₁ (-χ)) ⊗ₜ[k] lineVector (k := k) χ =
    (SquareRoot.toTotal Y.hom F.proj.left (U₀ ⊓ U₁) (charFun _ τ (Multiplicative.ofAdd χ)) *
      totalRes Y.hom F.proj.left inf_le_left (frameFun F g₀ (-χ))) ⊗ₜ[k] lineVector (k := k) χ
  congr 1
  rw [frameFun_transition F hσ₀ hg₀ hg₁ τ hτ (-χ), ← mul_assoc]
  refine (one_mul _).symm.trans (congrArg (· * _) ?_)
  refine Eq.symm ((map_mul _ _ _).symm.trans ((congrArg _ (charFun_mul_neg τ χ)).trans ?_))
  exact map_one _

end SplitTorus

end AlgebraicGeometry
