import Canon.Lemmas.ClassicalLanglands.Picard.Bridge.Frame
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.PullbackSection

/-!
# Global generators of a line bundle

A line bundle is trivial exactly when it has a global generator. Pullback keeps global generators,
and a global section whose pullback along `g` is a generator is one near the image of `g`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.IsGenerator.unit_smul`: unit multiples of generators.
* `AlgebraicGeometry.Scheme.Modules.IsGenerator.exists_iso_unit`,
  `AlgebraicGeometry.Scheme.Modules.isGenerator_of_iso_unit`.
* `AlgebraicGeometry.Scheme.Modules.IsGenerator.pullback_top`: pullback.
* `AlgebraicGeometry.Scheme.Modules.exists_isGenerator_res_of_pullback`: the converse near the
  image.
-/

universe u

open CategoryTheory TopologicalSpace Opposite

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{u}} {L : X.Modules}

/-- A unit multiple of a generator is a generator. -/
theorem IsGenerator.unit_smul {U : X.Opens} {e : Γ(L, U)} (he : IsGenerator L e)
    {a : Γ(X, U)} (ha : IsUnit a) : IsGenerator L (a • e) := fun V hV ↦ by
  have hfun : ∀ r : Γ(X, V), r • L.res hV (a • e) =
      (r * X.presheaf.map (homOfLE hV).op a) • L.res hV e := fun r ↦ by rw [res_smul, mul_smul]
  exact (congrArg Function.Bijective (funext hfun)).mpr
    ((he V hV).comp (IsUnit.isUnit_iff_mulRight_bijective.1 (ha.map _)))

/-- An isomorphism with the structure sheaf gives a global generator, the section sent to `1`. -/
theorem isGenerator_of_iso_unit (e : L ≅ SheafOfModules.unit X.ringCatSheaf) :
    IsGenerator L (e.inv.app ⊤ (1 : Γ(X, ⊤))) := fun V hV ↦ by
  have hone : L.res hV (e.inv.app ⊤ (1 : Γ(X, ⊤))) = e.inv.app V (1 : Γ(X, V)) := by
    refine
      (ConcreteCategory.congr_hom (e.inv.mapPresheaf.naturality (homOfLE hV).op) _).symm.trans ?_
    exact congrArg _ (map_one (X.presheaf.map (homOfLE hV).op).hom)
  have key : ∀ r : Γ(X, V), r • L.res hV (e.inv.app ⊤ (1 : Γ(X, ⊤))) = e.inv.app V r := fun r ↦ by
    rw [hone]
    exact ((congrArg (e.inv.app V) (mul_one r)).symm.trans
      (e.inv.app_smul r (1 : Γ(X, V)))).symm
  have : IsIso (e.inv.app V) := Hom.isIso_iff_isIso_app.1 (Iso.isIso_inv e) V
  exact (congrArg Function.Bijective (funext key)).mpr
    (ConcreteCategory.bijective_of_isIso (e.inv.app V))

/-- A global generator identifies the module with the structure sheaf. -/
theorem IsGenerator.exists_iso_unit {z : Γ(L, ⊤)} (hz : IsGenerator L z) :
    ∃ e : L ≅ SheafOfModules.unit X.ringCatSheaf, e.hom.app ⊤ z = (1 : Γ(X, ⊤)) := by
  let s : SheafOfModules.sections L :=
    ⟨fun W ↦ L.res le_top z, fun {W W'} i ↦ res_res le_top i.unop.le z⟩
  let φ : (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶ L :=
    (SheafOfModules.unitHomEquiv _).symm s
  have h1 : ∀ W : X.Opens, Hom.app φ W (1 : Γ(X, W)) = L.res le_top z := fun W ↦
    congrArg (fun t : SheafOfModules.sections L ↦ t.val (op W))
      ((SheafOfModules.unitHomEquiv _).apply_symm_apply s)
  have : IsIso φ := Hom.isIso_iff_isIso_app.2 fun W ↦ by
    rw [ConcreteCategory.isIso_iff_bijective]
    convert! hz W le_top using 1
  refine ⟨(asIso φ).symm, ?_⟩
  have : IsIso (Hom.app φ ⊤) := Hom.isIso_iff_isIso_app.1 inferInstance ⊤
  apply (ConcreteCategory.bijective_of_isIso (Hom.app φ ⊤)).1
  refine Eq.trans ?_ ((h1 ⊤).trans (res_self z)).symm
  exact congrArg (fun ψ : L ⟶ L => Hom.app ψ ⊤ z) (asIso φ).inv_hom_id

/-- A section over an open that generates near each of its points generates. -/
theorem isGenerator_of_forall_mem {U : X.Opens} {z : Γ(L, U)}
    (h : ∀ x ∈ U, ∃ (W : X.Opens) (i : W ≤ U), x ∈ W ∧ IsGenerator L (L.res i z)) :
    IsGenerator L z := by
  choose W hWU hxW hW using h
  intro V hV
  have hb : ∀ (x : V) (V' : X.Opens) (hV' : V' ≤ W x (hV x.2)),
      Function.Bijective fun r : Γ(X, V') ↦ r • L.res (hV'.trans (hWU x _)) z :=
    fun x V' hV' ↦ by simpa only [res_res] using hW x (hV x.2) V' hV'
  have hres : ∀ {V₁ V₂ : X.Opens} (j : V₁ ≤ U) (i : V₂ ≤ V₁) (r : Γ(X, V₁)),
      L.res i (r • L.res j z) = X.presheaf.map (homOfLE i).op r • L.res (i.trans j) z :=
    fun j i r ↦ by rw [res_smul, res_res]
  have hcov : ∀ {V' : X.Opens}, V' ≤ V → V' ≤ ⨆ x : V, V' ⊓ W x (hV x.2) := fun h x hx ↦
    Opens.mem_iSup.2 ⟨⟨x, h hx⟩, hx, hxW x _⟩
  have hinj : ∀ (V' : X.Opens) (h : V' ≤ V),
      Function.Injective fun r : Γ(X, V') ↦ r • L.res (h.trans hV) z := by
    intro V' h r r' hr
    refine X.sheaf.eq_of_locally_eq' (fun x : V ↦ V' ⊓ W x (hV x.2)) V'
      (fun _ ↦ homOfLE inf_le_left) (hcov h) r r' fun x ↦ ?_
    apply (hb x _ inf_le_right).1
    exact (hres _ _ r).symm.trans ((congrArg (L.res inf_le_left) hr).trans (hres _ _ r'))
  refine ⟨hinj V le_rfl, fun t ↦ ?_⟩
  choose r hr using fun x : V ↦ (hb x (V ⊓ W x (hV x.2)) inf_le_right).2 (L.res inf_le_left t)
  obtain ⟨σ, hσ, -⟩ := X.sheaf.existsUnique_gluing' (fun x : V ↦ V ⊓ W x (hV x.2)) V
    (fun _ ↦ homOfLE inf_le_left) (hcov le_rfl) r fun x y ↦ by
      apply hinj _ (inf_le_left.trans inf_le_left)
      refine (hres (inf_le_left.trans hV) _ (r x)).symm.trans
        (Eq.trans ?_ (hres (inf_le_left.trans hV) _ (r y)))
      exact (congrArg (L.res _) (hr x)).trans ((res_res _ _ _).trans ((res_res _ _ _).symm.trans
        (congrArg (L.res _) (hr y)).symm))
  refine ⟨σ, TopCat.Sheaf.eq_of_locally_eq' ⟨L.presheaf, L.isSheaf⟩
    (fun x : V ↦ V ⊓ W x (hV x.2)) V (fun _ ↦ homOfLE inf_le_left) (hcov le_rfl) _ _ fun x ↦ ?_⟩
  exact (hres _ inf_le_left σ).trans ((congrArg
    (fun a : Γ(X, V ⊓ W x (hV x.2)) ↦ a • L.res (inf_le_left.trans hV) z) (hσ x)).trans (hr x))

/-- A global section that generates near every point generates. -/
theorem isGenerator_of_locally {z : Γ(L, ⊤)}
    (h : ∀ x : X, ∃ W : X.Opens, x ∈ W ∧ IsGenerator L (L.res (le_top : W ≤ ⊤) z)) :
    IsGenerator L z :=
  isGenerator_of_forall_mem fun x _ ↦ (h x).imp fun _ hW ↦ ⟨le_top, hW⟩

/-- Pullback of a global generator. -/
theorem IsGenerator.pullback_top (g : Y ⟶ X) {z : Γ(L, ⊤)} (hz : IsGenerator L z) :
    IsGenerator ((pullback g).obj L)
      (pullbackSectionHom g L (show (⊤ : Y.Opens) ≤ g ⁻¹ᵁ ⊤ from le_rfl) z) := by
  obtain ⟨e, he⟩ := hz.exists_iso_unit
  let e' := (pullback g).mapIso e ≪≫ pullbackUnitIso g
  have h₁ : e'.hom.app ⊤ (pullbackSectionHom g L (show (⊤ : Y.Opens) ≤ g ⁻¹ᵁ ⊤ from le_rfl) z) =
      (1 : Γ(Y, ⊤)) := by
    change (pullbackUnitIso g).hom.app ⊤
      (((pullback g).map e.hom).app ⊤ (pullbackSectionHom g L _ z)) = _
    rw [pullbackSection_naturality, he]
    have h := homEquiv_pullbackUnitIso g
    rw [Adjunction.homEquiv_unit] at h
    replace h := congrArg (fun ψ : (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶
      (pushforward g).obj (SheafOfModules.unit Y.ringCatSheaf) => Hom.app ψ ⊤ (1 : Γ(X, ⊤))) h
    refine Eq.trans ?_ (h.trans (map_one (g.app ⊤).hom))
    exact congrArg ((pullbackUnitIso g).hom.app ⊤) (res_self _)
  have h₂ : pullbackSectionHom g L (show (⊤ : Y.Opens) ≤ g ⁻¹ᵁ ⊤ from le_rfl) z =
      e'.inv.app ⊤ (1 : Γ(Y, ⊤)) := by
    rw [← h₁]
    exact (congrArg (fun ψ : (pullback g).obj L ⟶ (pullback g).obj L => Hom.app ψ ⊤
      (pullbackSectionHom g L (show (⊤ : Y.Opens) ≤ g ⁻¹ᵁ ⊤ from le_rfl) z)) e'.hom_inv_id).symm
  exact h₂ ▸ isGenerator_of_iso_unit e'

/-- A global section whose pullback is a generator generates near the image. -/
theorem exists_isGenerator_res_of_pullback (hL : L.IsInvertible) (g : Y ⟶ X) {z : Γ(L, ⊤)}
    (hz : IsGenerator ((pullback g).obj L)
      (pullbackSectionHom g L (show (⊤ : Y.Opens) ≤ g ⁻¹ᵁ ⊤ from le_rfl) z)) (y : Y) :
    ∃ W : X.Opens, g y ∈ W ∧ IsGenerator L (L.res (le_top : W ≤ ⊤) z) := by
  obtain ⟨U, hyU, e, he⟩ := hL.exists_isGenerator (g y)
  obtain ⟨r, hr⟩ := (he U le_rfl).2 (L.res le_top z)
  rw [res_self] at hr
  obtain ⟨a, ha⟩ := (hz (g ⁻¹ᵁ U) le_top).2 (pullbackSectionHom g L le_rfl e)
  dsimp only at ha
  rw [res_pullbackSection] at ha
  have hrz : g.app U r • pullbackSectionHom g L le_rfl e =
      pullbackSectionHom g L (le_top : g ⁻¹ᵁ U ≤ g ⁻¹ᵁ ⊤) z := by
    rw [Scheme.Hom.app_eq_appLE, ← pullbackSection_smul]
    exact (congrArg _ hr).trans (pullbackSection_res L _ _ z)
  have hunit : IsUnit (g.app U r) := by
    refine IsUnit.of_mul_eq_one a ((hz (g ⁻¹ᵁ U) le_top).1 ?_)
    dsimp only
    rw [res_pullbackSection, one_smul, mul_smul, ha, hrz]
  have hy : g y ∈ X.basicOpen r := by
    have : y ∈ g ⁻¹ᵁ X.basicOpen r := by
      rw [Scheme.preimage_basicOpen, Scheme.basicOpen_of_isUnit _ hunit]
      exact hyU
    exact this
  refine ⟨X.basicOpen r, hy, fun V hV ↦ ?_⟩
  have hu : IsUnit (X.presheaf.map (homOfLE hV).op
      (X.presheaf.map (homOfLE (X.basicOpen_le r)).op r)) :=
    (RingedSpace.isUnit_res_basicOpen X.toRingedSpace r).map _
  have hfun : ∀ b : Γ(X, V), b • L.res hV (L.res (le_top : X.basicOpen r ≤ ⊤) z) =
      (b * X.presheaf.map (homOfLE hV).op (X.presheaf.map (homOfLE (X.basicOpen_le r)).op r)) •
        L.res (hV.trans (X.basicOpen_le r)) e := fun b ↦ by
    rw [← res_res (le_top : U ≤ ⊤) (X.basicOpen_le r), ← hr]
    simp only [res_smul, res_res, smul_smul]
  exact (congrArg Function.Bijective (funext hfun)).mpr
    ((he V (hV.trans (X.basicOpen_le r))).comp (IsUnit.isUnit_iff_mulRight_bijective.1 hu))

end AlgebraicGeometry.Scheme.Modules
