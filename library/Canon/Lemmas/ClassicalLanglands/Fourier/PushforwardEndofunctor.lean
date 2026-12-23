import Canon.Lemmas.AlgebraicGeometry.AffineHomEndomorphism
import Canon.Lemmas.ClassicalLanglands.BunG.Cohomology.TwoAffine
import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.DerivedPushforward
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Pullback
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Supported
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.TensorHom
import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenExtensionQuasicoherent

/-!
# Functors commuting with the direct image along an affine morphism

Let `π : S ⟶ B` be affine, `B` separated, and `Φ` a functor on quasi-coherent modules of `S`
whose composite with `π_*` is `π_*`.  Over an affine open `W` the new action of the functions of
`π⁻¹ W` is the old one through an endomorphism of this ring, compatible with restriction, so all
of them form an endomorphism of `S` over `B`.  If such endomorphisms are invertible, a map from an
inverse image `π^* N` to its image under `Φ` that agrees with the isomorphism of direct images on
pulled back sections is invertible: its inverse is the linear extension of those sections for the
old action.  For the moduli of line bundles with connection over the dual abelian variety this
makes the Fourier transform of an induced D-module an induced one.

## Main results

* `AlgebraicGeometry.Scheme.Modules.sectionsIso_newFunctions_smul`: the new action is the old one
  through the endomorphism.
* `AlgebraicGeometry.Scheme.Modules.isIso_of_pushforward_endofunctor`: the map is invertible.
-/

universe u

noncomputable section

open CategoryTheory TopologicalSpace Opposite ClassicalLanglands

namespace RingHom.IsBaseChangeMap

/-- An additive endomorphism of a base change that is semilinear for an automorphism fixing the
base and fixes the generators is bijective: the inverse is the linear extension of the generators
for the action through the inverse automorphism. -/
theorem bijective_of_semilinear {R S : Type u} [CommRing R] [CommRing S] {φ : R →+* S}
    {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N] {u : M →+ N}
    (hu : φ.IsBaseChangeMap u) (θ : S ≃+* S) (hθ : ∀ r, θ (φ r) = φ r) (ψ : N →+ N)
    (hψ : ∀ a x, ψ (a • x) = θ a • ψ x) (hfix : ∀ x, ψ (u x) = u x) : Function.Bijective ψ := by
  have key : ∃ χ : N →+ N, (∀ a x, χ (a • x) = θ.symm a • χ x) ∧ ∀ x, χ (u x) = u x := by
    have h₂ : ∀ r x, u (r • x) = θ.symm (φ r) • u x := fun r x =>
      (hu.map_smul r x).trans (congrArg (· • u x) (θ.symm_apply_eq.2 (hθ r).symm).symm)
    let N' := (ModuleCat.restrictScalars θ.symm.toRingHom).obj (ModuleCat.of S N)
    let v : M →+ N' := AddMonoidHom.mk' (fun x => u x) fun x y => u.map_add x y
    obtain ⟨χ, hχ, -⟩ := hu.existsUnique N' v h₂
    exact ⟨AddMonoidHom.mk' (fun x => χ x) fun x y => χ.map_add x y,
      fun a x => χ.map_smul a x, hχ⟩
  obtain ⟨χ, hχs, hχ⟩ := key
  refine Function.bijective_iff_has_inverse.2 ⟨χ, fun x => ?_, fun x => ?_⟩
  · let w : N →ₗ[S] N :=
      { toFun := fun x => χ (ψ x)
        map_add' := fun x y => by rw [map_add, map_add]
        map_smul' := fun a x => by rw [hψ, hχs, θ.symm_apply_apply, RingHom.id_apply] }
    exact LinearMap.congr_fun (hu.hom_ext (w₁ := w) (w₂ := LinearMap.id) fun n => by
      change χ (ψ (u n)) = u n
      rw [hfix, hχ]) x
  · let w : N →ₗ[S] N :=
      { toFun := fun x => ψ (χ x)
        map_add' := fun x y => by rw [map_add, map_add]
        map_smul' := fun a x => by rw [hχs, hψ, θ.apply_symm_apply, RingHom.id_apply] }
    exact LinearMap.congr_fun (hu.hom_ext (w₁ := w) (w₂ := LinearMap.id) fun n => by
      change ψ (χ (u n)) = u n
      rw [hχ, hfix]) x

end RingHom.IsBaseChangeMap

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {S B : Scheme.{u}}

namespace PushforwardEndofunctor

/-- The structure sheaf of an open, extended to the whole scheme. -/
abbrev openPart (D : S.Opens) : S.Modules :=
  (extendFromOpen D S.ringCatSheaf).obj (SheafOfModules.unit S.ringCatSheaf)

/-- The section `1` of the structure sheaf of an open. -/
def openPartOne (D V : S.Opens) : Γ(openPart D, V) :=
  show Γ(S, D ⊓ V) from 1

/-- The map to the part of a smaller open. -/
abbrev openPartMap {D D' : S.Opens} (h : D' ≤ D) : openPart D ⟶ openPart D' :=
  (extendFromOpenMap S.ringCatSheaf h).app _

/-- Multiplication by a function on the open. -/
def openPartMul {D : S.Opens} (c : Γ(S, D)) : openPart D ⟶ openPart D :=
  homOfApp (M := openPart D) (N := openPart D)
    (fun V => AddMonoidHom.mulLeft (S.presheaf.map (homOfLE (inf_le_left : D ⊓ V ≤ D)).op c))
    (fun {W V} h x => by
      change _ * S.presheaf.map _ (show Γ(S, D ⊓ W) from x) =
        S.presheaf.map _ (_ * (show Γ(S, D ⊓ W) from x))
      rw [map_mul, ← CommRingCat.comp_apply (S.presheaf.map (homOfLE _).op), ← Functor.map_comp]
      rfl)
    (fun W r x => mul_left_comm _ (S.presheaf.map (homOfLE (inf_le_right : D ⊓ W ≤ W)).op r) _)

/-- A function restricted in two steps is restricted in one. -/
theorem map_map_le {U V W : S.Opens} (h : V ≤ U) (h' : W ≤ V) (c : Γ(S, U)) :
    S.presheaf.map (homOfLE h').op (S.presheaf.map (homOfLE h).op c) =
      S.presheaf.map (homOfLE (h'.trans h)).op c :=
  (ConcreteCategory.congr_hom (S.presheaf.map_comp (homOfLE h).op (homOfLE h').op) c).symm

/-- A function restricted to its own open is itself. -/
theorem map_self_le {U : S.Opens} (h : U ≤ U) (c : Γ(S, U)) :
    S.presheaf.map (homOfLE h).op c = c := by
  rw [Subsingleton.elim (homOfLE h).op (𝟙 _), S.presheaf.map_id]
  rfl

/-- The map out of the structure sheaf of an open given by a section over it. -/
def openPartSection {D : S.Opens} {M : S.Modules} (x : Γ(M, D)) :
    openPart D ⟶ (extendFromOpen D S.ringCatSheaf).obj M :=
  homOfApp (M := openPart D) (N := (extendFromOpen D S.ringCatSheaf).obj M)
    (fun V => AddMonoidHom.mk' (fun s => show Γ(M, D ⊓ V) from
        (show Γ(S, D ⊓ V) from s) • M.res (inf_le_left : D ⊓ V ≤ D) x)
      fun s t => add_smul (show Γ(S, D ⊓ V) from s) (show Γ(S, D ⊓ V) from t)
        (M.res (inf_le_left : D ⊓ V ≤ D) x))
    (fun {W _} h s => Eq.symm ((res_smul (inf_le_inf_left D h) (show Γ(S, D ⊓ W) from s) _).trans
      (congrArg (S.presheaf.map (homOfLE (inf_le_inf_left D h)).op (show Γ(S, D ⊓ W) from s) • ·)
        (res_res (M := M) (inf_le_left : D ⊓ W ≤ D) (inf_le_inf_left D h) x))))
    fun W r s => mul_smul (S.presheaf.map (homOfLE (inf_le_right : D ⊓ W ≤ W)).op r)
      (show Γ(S, D ⊓ W) from s) (M.res (inf_le_left : D ⊓ W ≤ D) x)

theorem res_openPartOne {D U V : S.Opens} (h : V ≤ U) :
    (openPart D).res h (openPartOne D U) = openPartOne D V :=
  map_one (S.presheaf.map (homOfLE (inf_le_inf_left D h)).op).hom

theorem openPartMap_one {D D' : S.Opens} (h : D' ≤ D) (V : S.Opens) :
    (openPartMap h).app V (openPartOne D V) = openPartOne D' V :=
  map_one (S.presheaf.map (homOfLE (inf_le_inf_right V h)).op).hom

variable (π : S ⟶ B) [IsAffineHom π] [B.IsSeparated]
  (Φ : (qcProp S).FullSubcategory ⥤ (qcProp S).FullSubcategory)
  (γ : qcPushforward π ≅ Φ ⋙ qcPushforward π)

/-- The isomorphism of direct images on sections over the preimage of an open. -/
def sectionsIso (X : (qcProp S).FullSubcategory) (U : B.Opens) :
    Γ(X.obj, π ⁻¹ᵁ U) ≃+ Γ((Φ.obj X).obj, π ⁻¹ᵁ U) :=
  AddMonoidHom.toAddEquiv ((γ.hom.app X).hom.app U).hom ((γ.inv.app X).hom.app U).hom
    (AddMonoidHom.ext fun x => congr(($(γ.hom_inv_id_app X)).hom.app U x))
    (AddMonoidHom.ext fun x => congr(($(γ.inv_hom_id_app X)).hom.app U x))

omit [B.IsSeparated] in
theorem sectionsIso_map {X Y : (qcProp S).FullSubcategory} (a : X ⟶ Y) (U : B.Opens)
    (x : Γ(X.obj, π ⁻¹ᵁ U)) :
    (Φ.map a).hom.app (π ⁻¹ᵁ U) (sectionsIso π Φ γ X U x) =
      sectionsIso π Φ γ Y U (a.hom.app (π ⁻¹ᵁ U) x) :=
  congr(($(γ.hom.naturality a)).hom.app U x).symm

omit [B.IsSeparated] in
theorem sectionsIso_res (X : (qcProp S).FullSubcategory) {U V : B.Opens} (h : V ≤ U)
    (x : Γ(X.obj, π ⁻¹ᵁ U)) :
    (Φ.obj X).obj.res (π.preimage_mono h) (sectionsIso π Φ γ X U x) =
      sectionsIso π Φ γ X V (X.obj.res (π.preimage_mono h) x) :=
  res_app (γ.hom.app X).hom h x

omit [B.IsSeparated] in
theorem sectionsIso_smul (X : (qcProp S).FullSubcategory) (U : B.Opens) (b : Γ(B, U))
    (x : Γ(X.obj, π ⁻¹ᵁ U)) :
    sectionsIso π Φ γ X U (π.app U b • x) = π.app U b • sectionsIso π Φ γ X U x :=
  (γ.hom.app X).hom.app_smul b x

omit [IsAffineHom π] in
/-- The inclusion of the preimage of an affine open is quasi-compact. -/
theorem quasiCompact_ι_preimage (W : B.affineOpens) : QuasiCompact (π ⁻¹ᵁ W.1).ι := by
  have : QuasiCompact W.1.ι := by
    have : IsAffine W.1.toScheme := W.2
    infer_instance
  exact MorphismProperty.of_isPullback (isPullback_morphismRestrict π W.1)
    (inferInstanceAs (QuasiCompact W.1.ι))

/-- A quasi-coherent module extended from the preimage of an affine open. -/
abbrev extendObj (W : B.affineOpens) (X : (qcProp S).FullSubcategory) :
    (qcProp S).FullSubcategory :=
  ⟨(extendFromOpen (π ⁻¹ᵁ W.1) S.ringCatSheaf).obj X.obj,
    have := quasiCompact_ι_preimage π W
    have : X.obj.IsQuasicoherent := X.property
    isQuasicoherent_extendFromOpen (π ⁻¹ᵁ W.1) X.obj⟩

/-- The part over the preimage of an affine open, as a quasi-coherent module. -/
abbrev partObj (W : B.affineOpens) : (qcProp S).FullSubcategory :=
  extendObj π W ⟨SheafOfModules.unit S.ringCatSheaf, isQuasicoherent_unit S⟩

/-- The new action of a function on the part over an affine open. -/
def newAction (W : B.affineOpens) (U : B.Opens) (a : Γ(S, π ⁻¹ᵁ U)) :
    Γ(openPart (π ⁻¹ᵁ W.1), π ⁻¹ᵁ U) →+ Γ(openPart (π ⁻¹ᵁ W.1), π ⁻¹ᵁ U) :=
  (sectionsIso π Φ γ (partObj π W) U).symm.toAddMonoidHom.comp
    ((DistribSMul.toAddMonoidHom Γ((Φ.obj (partObj π W)).obj, π ⁻¹ᵁ U) a).comp
      (sectionsIso π Φ γ (partObj π W) U).toAddMonoidHom)

theorem sectionsIso_newAction (W : B.affineOpens) (U : B.Opens) (a : Γ(S, π ⁻¹ᵁ U))
    (x : Γ(openPart (π ⁻¹ᵁ W.1), π ⁻¹ᵁ U)) :
    sectionsIso π Φ γ (partObj π W) U (newAction π Φ γ W U a x) =
      a • sectionsIso π Φ γ (partObj π W) U x :=
  AddEquiv.apply_symm_apply _ _

theorem newAction_map {W W' : B.affineOpens}
    (r : openPart (π ⁻¹ᵁ W.1) ⟶ openPart (π ⁻¹ᵁ W'.1)) (U : B.Opens) (a : Γ(S, π ⁻¹ᵁ U))
    (x : Γ(openPart (π ⁻¹ᵁ W.1), π ⁻¹ᵁ U)) :
    r.app (π ⁻¹ᵁ U) (newAction π Φ γ W U a x) =
      newAction π Φ γ W' U a (r.app (π ⁻¹ᵁ U) x) := by
  let r' : partObj π W ⟶ partObj π W' := ObjectProperty.homMk r
  apply (sectionsIso π Φ γ (partObj π W') U).injective
  refine (sectionsIso_map π Φ γ r' U _).symm.trans ?_
  refine ((congrArg ((Φ.map r').hom.app (π ⁻¹ᵁ U)) (sectionsIso_newAction π Φ γ W U a x)).trans
    ((Φ.map r').hom.app_smul a _)).trans ?_
  exact (congrArg (a • ·) (sectionsIso_map π Φ γ r' U x)).trans
    (sectionsIso_newAction π Φ γ W' U a _).symm

theorem newAction_res (W : B.affineOpens) {U V : B.Opens} (h : V ≤ U) (a : Γ(S, π ⁻¹ᵁ U))
    (x : Γ(openPart (π ⁻¹ᵁ W.1), π ⁻¹ᵁ U)) :
    (openPart (π ⁻¹ᵁ W.1)).res (π.preimage_mono h) (newAction π Φ γ W U a x) =
      newAction π Φ γ W V (S.presheaf.map (homOfLE (π.preimage_mono h)).op a)
        ((openPart (π ⁻¹ᵁ W.1)).res (π.preimage_mono h) x) := by
  apply (sectionsIso π Φ γ (partObj π W) V).injective
  rw [sectionsIso_newAction, ← sectionsIso_res π Φ γ (partObj π W) h,
    ← sectionsIso_res π Φ γ (partObj π W) h, sectionsIso_newAction, res_smul]

/-- Functions on the open as sections of its part. -/
def toPart {D V : S.Opens} (c : Γ(S, D)) : Γ(openPart D, V) :=
  show Γ(S, D ⊓ V) from S.presheaf.map (homOfLE inf_le_left).op c

/-- Sections of the part over the open itself as functions. -/
def ofPart {D : S.Opens} (x : Γ(openPart D, D)) : Γ(S, D) :=
  S.presheaf.map (homOfLE (le_inf le_rfl le_rfl : D ≤ D ⊓ D)).op (show Γ(S, D ⊓ D) from x)

theorem ofPart_toPart {D : S.Opens} (c : Γ(S, D)) : ofPart (toPart (V := D) c) = c :=
  (map_map_le _ _ c).trans (map_self_le _ c)

theorem toPart_ofPart {D : S.Opens} (x : Γ(openPart D, D)) : toPart (ofPart x) = x :=
  (map_map_le (U := D ⊓ D) _ _ _).trans (map_self_le _ _)

/-- The endomorphism of the functions on the preimage of an affine open. -/
def newFunctions (W : B.affineOpens) : Γ(S, π ⁻¹ᵁ W.1) ⟶ Γ(S, π ⁻¹ᵁ W.1) :=
  CommRingCat.ofHom
  { toFun := fun a => ofPart (newAction π Φ γ W W.1 a (openPartOne _ _))
    map_one' := by
      simp [newAction, ofPart, openPartOne]
    map_mul' := fun a b => by
      have key : ∀ c : Γ(S, π ⁻¹ᵁ W.1),
          newAction π Φ γ W W.1 a (toPart c) =
            (openPartMul c).app _ (newAction π Φ γ W W.1 a (openPartOne _ _)) := fun c => by
        rw [newAction_map]
        exact congrArg (newAction π Φ γ W W.1 a)
          (mul_one (show Γ(S, π ⁻¹ᵁ W.1 ⊓ π ⁻¹ᵁ W.1) from toPart c)).symm
      have e : newAction π Φ γ W W.1 (a * b) (openPartOne _ _) =
          newAction π Φ γ W W.1 a (newAction π Φ γ W W.1 b (openPartOne _ _)) := by
        apply (sectionsIso π Φ γ (partObj π W) W.1).injective
        erw [sectionsIso_newAction, sectionsIso_newAction, sectionsIso_newAction]
        exact mul_smul _ _ _
      rw [e, ← toPart_ofPart (newAction π Φ γ W W.1 b (openPartOne _ _)), key, toPart_ofPart]
      exact (map_mul _ _ _).trans ((mul_comm _ _).trans (congrArg (_ * ·) (ofPart_toPart _)))
    map_zero' := by simp [newAction, ofPart]
    map_add' := fun a b => by
      refine Eq.trans ?_ (map_add (S.presheaf.map (homOfLE (le_inf le_rfl le_rfl)).op).hom _ _)
      refine congrArg _ ?_
      apply (sectionsIso π Φ γ (partObj π W) W.1).injective
      erw [map_add]
      erw [sectionsIso_newAction, sectionsIso_newAction, sectionsIso_newAction]
      exact add_smul _ _ _ }

theorem newFunctions_res {W W' : B.affineOpens} (h : W'.1 ≤ W.1) :
    newFunctions π Φ γ W ≫ S.presheaf.map (homOfLE (π.preimage_mono h)).op =
      S.presheaf.map (homOfLE (π.preimage_mono h)).op ≫ newFunctions π Φ γ W' := by
  refine ConcreteCategory.hom_ext _ _ fun a => ?_
  let r := openPartMap (π.preimage_mono h)
  have e : (openPart (π ⁻¹ᵁ W'.1)).res (π.preimage_mono h)
      (r.app _ (newAction π Φ γ W W.1 a (openPartOne _ _))) =
      newAction π Φ γ W' W'.1 (S.presheaf.map (homOfLE (π.preimage_mono h)).op a)
        (openPartOne _ _) := by
    rw [newAction_map, openPartMap_one, newAction_res π Φ γ W' h, res_openPartOne]
  refine Eq.trans ?_ (congrArg ofPart e)
  simp only [ConcreteCategory.comp_apply, newFunctions]
  change S.presheaf.map _ (S.presheaf.map _ _) =
    S.presheaf.map _ (S.presheaf.map _ (S.presheaf.map _ _))
  simp only [← CommRingCat.comp_apply, ← Functor.map_comp]
  exact ConcreteCategory.congr_hom (congrArg S.presheaf.map (Subsingleton.elim _ _)) _

theorem app_newFunctions (W : B.affineOpens) :
    π.app W.1 ≫ newFunctions π Φ γ W = π.app W.1 := by
  refine ConcreteCategory.hom_ext _ _ fun b => ?_
  refine Eq.trans (congrArg ofPart ?_) (ofPart_toPart (π.app W.1 b))
  apply (sectionsIso π Φ γ (partObj π W) W.1).injective
  refine (sectionsIso_newAction π Φ γ W W.1 _ _).trans
    ((sectionsIso_smul π Φ γ (partObj π W) W.1 b _).symm.trans ?_)
  exact congrArg _ (mul_one (show Γ(S, π ⁻¹ᵁ W.1 ⊓ π ⁻¹ᵁ W.1) from toPart (π.app W.1 b)))

/-- **The new action is the old one through the endomorphism.** -/
theorem sectionsIso_newFunctions_smul (X : (qcProp S).FullSubcategory) (W : B.affineOpens)
    (a : Γ(S, π ⁻¹ᵁ W.1)) (x : Γ(X.obj, π ⁻¹ᵁ W.1)) :
    sectionsIso π Φ γ X W.1 (newFunctions π Φ γ W a • x) = a • sectionsIso π Φ γ X W.1 x := by
  let Y := extendObj π W X
  let e : X ⟶ Y := ObjectProperty.homMk ((extendFromOpenUnit _ S.ringCatSheaf).app X.obj)
  have he : Function.Injective (e.hom.app (π ⁻¹ᵁ W.1)) :=
    res_injective_of_le (M := X.obj) inf_le_right (le_inf le_rfl le_rfl)
  have he' : Function.Injective ((Φ.map e).hom.app (π ⁻¹ᵁ W.1)) := fun y y' h => by
    obtain ⟨z, rfl⟩ := (sectionsIso π Φ γ X W.1).surjective y
    obtain ⟨z', rfl⟩ := (sectionsIso π Φ γ X W.1).surjective y'
    rw [sectionsIso_map, sectionsIso_map] at h
    rw [he ((sectionsIso π Φ γ Y W.1).injective h)]
  refine he' ?_
  let c : partObj π W ⟶ Y := ObjectProperty.homMk (openPartSection x)
  have hc : c.hom.app (π ⁻¹ᵁ W.1) (openPartOne _ _) = e.hom.app (π ⁻¹ᵁ W.1) x :=
    one_smul Γ(S, π ⁻¹ᵁ W.1 ⊓ π ⁻¹ᵁ W.1)
      (X.obj.res (inf_le_left : π ⁻¹ᵁ W.1 ⊓ π ⁻¹ᵁ W.1 ≤ π ⁻¹ᵁ W.1) x)
  have hone : newFunctions π Φ γ W a • openPartOne (π ⁻¹ᵁ W.1) (π ⁻¹ᵁ W.1) =
      newAction π Φ γ W W.1 a (openPartOne _ _) := by
    conv_rhs => rw [← toPart_ofPart (newAction π Φ γ W W.1 a (openPartOne _ _))]
    exact mul_one (show Γ(S, π ⁻¹ᵁ W.1 ⊓ π ⁻¹ᵁ W.1) from toPart (newFunctions π Φ γ W a))
  rw [sectionsIso_map, Hom.app_smul, Hom.app_smul, sectionsIso_map, ← hc, ← sectionsIso_map,
    ← Hom.app_smul]
  exact (sectionsIso_map π Φ γ c W.1 _).symm.trans ((congrArg ((Φ.map c).hom.app (π ⁻¹ᵁ W.1))
    ((congrArg (sectionsIso π Φ γ (partObj π W) W.1) hone).trans
      (sectionsIso_newAction π Φ γ W W.1 a _))).trans (Hom.app_smul (Φ.map c).hom a _))

end PushforwardEndofunctor

open PushforwardEndofunctor

variable (π : S ⟶ B) [IsAffineHom π] [B.IsSeparated]
  (Φ : (qcProp S).FullSubcategory ⥤ (qcProp S).FullSubcategory)
  (γ : qcPushforward π ≅ Φ ⋙ qcPushforward π)

/-- **Functors over the direct image.**  If every endomorphism of `S` over `B` is invertible, a
map from an inverse image to its image under `Φ` that agrees with `γ` on pulled back sections is
invertible. -/
theorem isIso_of_pushforward_endofunctor (hend : ∀ f : S ⟶ S, f ≫ π = π → IsIso f)
    {N : B.Modules} [N.IsQuasicoherent] {X : (qcProp S).FullSubcategory}
    (e : (pullback π).obj N ≅ X.obj) (ν : X ⟶ Φ.obj X)
    (hν : ∀ (W : B.affineOpens) (n : Γ(N, W.1)),
      ν.hom.app (π ⁻¹ᵁ W.1) (e.hom.app _ (pullbackSectionHom π N le_rfl n)) =
        sectionsIso π Φ γ X W.1 (e.hom.app _ (pullbackSectionHom π N le_rfl n))) : IsIso ν := by
  obtain ⟨f, hf, hθ⟩ := exists_hom_of_affineOpen_endomorphisms π (newFunctions π Φ γ)
    (newFunctions_res π Φ γ) (app_newFunctions π Φ γ)
  have := hend f hf
  have hbij : ∀ W' : B.affineOpens, Function.Bijective (newFunctions π Φ γ W') := fun W' => by
    rw [← hθ W']
    exact (ConcreteCategory.isIso_iff_bijective _).1 (by
      rw [Scheme.Hom.appLE]
      have e : f ⁻¹ᵁ (π ⁻¹ᵁ W'.1) = π ⁻¹ᵁ W'.1 := congrArg (· ⁻¹ᵁ W'.1) hf
      have : IsIso (homOfLE e.ge) := ⟨homOfLE e.le, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
      infer_instance)
  have : X.obj.IsQuasicoherent := X.property
  have : (Φ.obj X).obj.IsQuasicoherent := (Φ.obj X).property
  suffices IsIso ν.hom from (isIso_iff_of_reflects_iso ν (qcProp S).ι).1 this
  refine isIso_of_bijective_app_affine ν.hom
    (fun V => ∃ (U : B.Opens) (g : Γ(S, π ⁻¹ᵁ U)), IsAffineOpen U ∧ V = S.basicOpen g)
    (fun x O hx => ?_) ?_
  · obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := π x) trivial
    obtain ⟨g, hg, hxg⟩ := (hU.preimage π).exists_basicOpen_le ⟨x, hx⟩ hxU
    exact ⟨_, ⟨U, g, hU, rfl⟩, hxg, hg⟩
  rintro _ ⟨U, g, hU, rfl⟩
  refine bijective_app_basicOpen ν.hom (hU.preimage π) ?_ g
  let W : B.affineOpens := ⟨U, hU⟩
  let M := Γ(X.obj, π ⁻¹ᵁ U)
  let θ : Γ(S, π ⁻¹ᵁ U) ≃+* Γ(S, π ⁻¹ᵁ U) :=
    RingEquiv.ofBijective (newFunctions π Φ γ W).hom (hbij W)
  let ψ : M →+ M :=
    (sectionsIso π Φ γ X U).symm.toAddMonoidHom.comp (ν.hom.app (π ⁻¹ᵁ U)).hom
  have hψ : ∀ a x, ψ (a • x) = θ a • ψ x := fun a x => by
    apply (sectionsIso π Φ γ X U).injective
    refine (AddEquiv.apply_symm_apply _ _).trans ((Hom.app_smul ν.hom a x).trans ?_)
    exact Eq.symm ((sectionsIso_newFunctions_smul π Φ γ X W a (ψ x)).trans
      (congrArg (a • ·) (AddEquiv.apply_symm_apply _ _)))
  let ep := (e.hom.app (π ⁻¹ᵁ U)).hom
  have hep : Function.Bijective ep := ConcreteCategory.bijective_of_isIso (e.hom.app (π ⁻¹ᵁ U))
  let u : Γ(N, U) →+ M := ep.comp (pullbackSectionHom π N (le_refl (π ⁻¹ᵁ U)))
  have hu : ∀ n, ψ (u n) = u n := fun n =>
    (sectionsIso π Φ γ X U).injective ((AddEquiv.apply_symm_apply _ _).trans (hν W n))
  have hb : (π.appLE U (π ⁻¹ᵁ U) le_rfl).hom.IsBaseChangeMap u :=
    (isBaseChangeMap_pullbackSection π N hU (hU.preimage π) le_rfl).of_addEquiv
      (RingEquiv.refl _) (RingEquiv.refl _) (fun _ => rfl) (AddEquiv.refl _)
      (AddEquiv.ofBijective ep hep) (fun _ _ => rfl) (fun a z => Hom.app_smul e.hom a z)
      fun _ => rfl
  suffices Function.Bijective ψ from
    (Function.Bijective.of_comp_iff' (sectionsIso π Φ γ X U).symm.bijective _).1 this
  exact hb.bijective_of_semilinear θ (fun b => by
    rw [Scheme.Hom.appLE_eq_app]
    exact ConcreteCategory.congr_hom (app_newFunctions π Φ γ W) b) ψ hψ hu

end AlgebraicGeometry.Scheme.Modules
