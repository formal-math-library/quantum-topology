import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.ExteriorProduct
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.IdentityPullback
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Values of the sections of an inverse image

For a morphism `p : Y ⟶ X` with a section `s`, a section over `Y` of the inverse image of a module
on `X` has a value along `s`, a section of the module.

## Main results

* `AlgebraicGeometry.Scheme.Modules.valueAtSection`: the value along a section of the morphism.
* `AlgebraicGeometry.Scheme.Modules.eq_zero_of_valueAtSection`: on a product with an affine scheme
  over a field, the values at enough points separate the sections.
-/

universe u

open CategoryTheory TensorProduct Limits

noncomputable section

/-- An element of a base change of a vector space that vanishes at enough points is zero. -/
theorem RingHom.IsBaseChangeMap.eq_zero_of_points {K H M N : Type u} [CommRing K] [CommRing H]
    (hK : IsField K) {φ : K →+* H} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module H N]
    {u : M →+ N} (hu : φ.IsBaseChangeMap u) {ι : Type*} {χ : ι → H →+* K}
    (hχ : ∀ a, (∀ i, χ i a = 0) → a = 0) {ev : ι → N →+ M}
    (hev : ∀ i a y, ev i (a • y) = χ i a • ev i y) (hid : ∀ i x, ev i (u x) = x) {y : N}
    (hy : ∀ i, ev i y = 0) : y = 0 := by
  let := hK.toField
  let := φ.toAlgebra
  let := Module.compHom N φ
  have : IsScalarTower K H N := .of_algebraMap_smul fun _ _ => rfl
  let f : M →ₗ[K] N := { u with map_smul' := hu.map_smul }
  have hf : IsBaseChange H f := hu.isBaseChange rfl f fun _ => rfl
  let b := Module.Basis.ofVectorSpace K M
  let b' := (b.baseChange H).map hf.equiv
  have hb : ∀ i, b' i = u (b i) := fun i => by simp [b', f, IsBaseChange.equiv_tmul]
  have hy' := b'.linearCombination_repr y
  rw [Finsupp.linearCombination_apply] at hy'
  have h0 : ∀ j, b'.repr y j = 0 := fun j => hχ _ fun i => by
    have h := hy i
    rw [← hy', Finsupp.sum, map_sum] at h
    simp only [hb, hev, hid] at h
    by_contra h1
    have hj : j ∈ (b'.repr y).support :=
      Finsupp.mem_support_iff.2 fun h2 => h1 (by rw [h2, map_zero])
    exact h1 (linearIndependent_iff'.1 b.linearIndependent _ _ h j hj)
  exact b'.repr.injective (Finsupp.ext fun j => by simpa using h0 j)

/-- An additive map followed by a morphism of abelian groups. -/
def AddMonoidHom.followedBy {A M N : Ab.{u}} (h : A →+ M) (f : M ⟶ N) : A →+ N :=
  f.hom.comp h

theorem AddMonoidHom.followedBy_apply {A M N : Ab.{u}} (h : A →+ M) (f : M ⟶ N) (x : A) :
    h.followedBy f x = f (h x) :=
  rfl

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {W X Y Z : Scheme.{u}} (E : X.Modules)

/-- Preimages along a composite, for opens. -/
theorem le_preimage_comp {h : W ⟶ Y} {g : Y ⟶ X} {g' : W ⟶ X} (e : h ≫ g = g') {U : X.Opens}
    {V : Y.Opens} {V' : W.Opens} (hV : V' ≤ h ⁻¹ᵁ V) (hU : V ≤ g ⁻¹ᵁ U) : V' ≤ g' ⁻¹ᵁ U := by
  subst e
  exact hV.trans (h.preimage_mono hU)

/-- The canonical map from the inverse image of an inverse image. -/
def compHom (h : W ⟶ Y) (g : Y ⟶ X) :
    (pullback h).obj ((pullback g).obj E) ⟶ (pullback (h ≫ g)).obj E :=
  (pullbackComp h g).hom.app E

theorem compHom_pullbackSection (h : W ⟶ Y) (g : Y ⟶ X) {U : X.Opens} {V : Y.Opens}
    {V' : W.Opens} (hV : V' ≤ h ⁻¹ᵁ V) (hU : V ≤ g ⁻¹ᵁ U) (hW : V' ≤ (h ≫ g) ⁻¹ᵁ U)
    (x : Γ(E, U)) :
    (compHom E h g).app V' (pullbackSectionHom h _ hV (pullbackSectionHom g E hU x)) =
      pullbackSectionHom (h ≫ g) E hW x :=
  pullbackComp_hom_pullbackSection h g E hU hV x

/-- The canonical map from the inverse image along the identity. -/
def idHom : (pullback (𝟙 X)).obj E ⟶ E :=
  (pullbackId X).hom.app E

theorem idHom_pullbackSection {U V : X.Opens} (h : V ≤ U) (h' : V ≤ 𝟙 X ⁻¹ᵁ U) (x : Γ(E, U)) :
    (idHom E).app V (pullbackSectionHom (𝟙 X) E h' x) = E.res h x :=
  pullbackId_hom_pullbackSection E h x

/-- The canonical map between the inverse images along equal morphisms. -/
def congrHom {g g' : Y ⟶ X} (e : g = g') : (pullback g).obj E ⟶ (pullback g').obj E :=
  (pullbackCongr e).hom.app E

theorem congrHom_pullbackSection {g g' : Y ⟶ X} (e : g = g') {U : X.Opens} {V : Y.Opens}
    (h : V ≤ g ⁻¹ᵁ U) (h' : V ≤ g' ⁻¹ᵁ U) (x : Γ(E, U)) :
    (congrHom E e).app V (pullbackSectionHom g E h x) = pullbackSectionHom g' E h' x :=
  pullbackCongr_hom_pullbackSection g e E h x

/-- The inverse image along `h` of a section of the inverse image of a module along `g`, as a
section of the inverse image along the composite. -/
def pullbackAlong (h : W ⟶ Y) {g : Y ⟶ X} {g' : W ⟶ X} (e : h ≫ g = g') {V : Y.Opens}
    {V' : W.Opens} (hV : V' ≤ h ⁻¹ᵁ V) :
    Γ((pullback g).obj E, V) →+ Γ((pullback g').obj E, V') :=
  ((pullbackSectionHom h _ hV).followedBy ((compHom E h g).app V')).followedBy
    ((congrHom E e).app V')

theorem pullbackAlong_apply (h : W ⟶ Y) {g : Y ⟶ X} {g' : W ⟶ X} (e : h ≫ g = g') {V : Y.Opens}
    {V' : W.Opens} (hV : V' ≤ h ⁻¹ᵁ V) (y : Γ((pullback g).obj E, V)) :
    pullbackAlong E h e hV y =
      (congrHom E e).app V' ((compHom E h g).app V' (pullbackSectionHom h _ hV y)) := by
  rw [pullbackAlong, AddMonoidHom.followedBy_apply, AddMonoidHom.followedBy_apply]

theorem pullbackAlong_pullbackSection (h : W ⟶ Y) {g : Y ⟶ X} {g' : W ⟶ X} (e : h ≫ g = g')
    {U : X.Opens} {V : Y.Opens} {V' : W.Opens} (hV : V' ≤ h ⁻¹ᵁ V) (hU : V ≤ g ⁻¹ᵁ U)
    (hW : V' ≤ g' ⁻¹ᵁ U) (x : Γ(E, U)) :
    pullbackAlong E h e hV (pullbackSectionHom g E hU x) = pullbackSectionHom g' E hW x := by
  rw [pullbackAlong_apply, compHom_pullbackSection E h g hV hU (le_preimage_comp rfl hV hU),
    congrHom_pullbackSection E e (le_preimage_comp rfl hV hU) hW]

theorem pullbackAlong_smul (h : W ⟶ Y) {g : Y ⟶ X} {g' : W ⟶ X} (e : h ≫ g = g') {V : Y.Opens}
    {V' : W.Opens} (hV : V' ≤ h ⁻¹ᵁ V) (r : Γ(Y, V)) (y : Γ((pullback g).obj E, V)) :
    pullbackAlong E h e hV (r • y) = h.appLE V V' hV r • pullbackAlong E h e hV y := by
  rw [pullbackAlong_apply, pullbackAlong_apply, pullbackSection_smul, Hom.app_smul, Hom.app_smul]

/-- The value of a section of an inverse image along a section of the morphism. -/
def valueAtSection {s : X ⟶ Y} {p : Y ⟶ X} (e : s ≫ p = 𝟙 X) {V : Y.Opens} {U : X.Opens}
    (hV : U ≤ s ⁻¹ᵁ V) : Γ((pullback p).obj E, V) →+ Γ(E, U) :=
  (pullbackAlong E s e hV).followedBy ((idHom E).app U)

theorem valueAtSection_apply {s : X ⟶ Y} {p : Y ⟶ X} (e : s ≫ p = 𝟙 X) {V : Y.Opens} {U : X.Opens}
    (hV : U ≤ s ⁻¹ᵁ V) (y : Γ((pullback p).obj E, V)) :
    valueAtSection E e hV y = (idHom E).app U (pullbackAlong E s e hV y) :=
  AddMonoidHom.followedBy_apply _ _ _

theorem valueAtSection_pullbackSection {s : X ⟶ Y} {p : Y ⟶ X} (e : s ≫ p = 𝟙 X) {V : Y.Opens}
    {U U' : X.Opens} (hV : U ≤ s ⁻¹ᵁ V) (hU : V ≤ p ⁻¹ᵁ U') (h : U ≤ U') (x : Γ(E, U')) :
    valueAtSection E e hV (pullbackSectionHom p E hU x) = E.res h x := by
  rw [valueAtSection_apply, pullbackAlong_pullbackSection E s e hV hU (le_preimage_comp e hV hU),
    idHom_pullbackSection E h]

theorem valueAtSection_smul {s : X ⟶ Y} {p : Y ⟶ X} (e : s ≫ p = 𝟙 X) {V : Y.Opens} {U : X.Opens}
    (hV : U ≤ s ⁻¹ᵁ V) (r : Γ(Y, V)) (y : Γ((pullback p).obj E, V)) :
    valueAtSection E e hV (r • y) = s.appLE V U hV r • valueAtSection E e hV y := by
  rw [valueAtSection_apply, valueAtSection_apply, pullbackAlong_smul, Hom.app_smul]


/-- **Points separate sections.** A section over `G × U` of the inverse image of a quasi-coherent
module along `G × X ⟶ X` is zero if its value at each point of a separating family of points of
the affine scheme `G` over a field is zero. -/
theorem eq_zero_of_valueAtSection [E.IsQuasicoherent] {S G : Scheme.{u}} {q : Y ⟶ G} {p : Y ⟶ X}
    {a : G ⟶ S} {b : X ⟶ S} (H : IsPullback q p a b) [IsAffine S] [IsAffine G]
    (hS : IsField Γ(S, ⊤)) {ι : Type*} {t : ι → (S ⟶ G)}
    (ht : ∀ f, (∀ i, (t i).appTop f = 0) → f = 0) {s : ι → (X ⟶ Y)} (hp : ∀ i, s i ≫ p = 𝟙 X)
    (hq : ∀ i, s i ≫ q = b ≫ t i) {U : X.Opens} (hU : IsAffineOpen U) {V : Y.Opens}
    (hV : V = p ⁻¹ᵁ U) (hs : ∀ i, U ≤ s i ⁻¹ᵁ V) {y : Γ((pullback p).obj E, V)}
    (hy : ∀ i, valueAtSection E (hp i) (hs i) y = 0) : y = 0 := by
  have hV' : V = q ⁻¹ᵁ ⊤ ⊓ p ⁻¹ᵁ U := by simp [hV]
  have hbU : U ≤ b ⁻¹ᵁ ⊤ := by simp
  have hGS : (⊤ : G.Opens) ≤ a ⁻¹ᵁ ⊤ := by simp
  have hsq := (isIso_pushoutSection_iff H hbU hGS hV').1
    (isIso_pushoutSection_of_isAffineOpen H hbU hGS hV' (isAffineOpen_top S) hU
      (isAffineOpen_top G))
  have hVa : IsAffineOpen V := by
    have : IsAffineHom p := MorphismProperty.of_isPullback H inferInstance
    exact hV ▸ hU.preimage p
  have hu := CommRingCat.isBaseChangeMap_comp_of_isPushout hsq
    (isBaseChangeMap_pullbackSection p E hU hVa hV.le)
  let := Module.compHom Γ(E, U) (b.appLE ⊤ U hbU).hom
  let := Module.compHom Γ((pullback p).obj E, V) (q.appLE ⊤ V (hV'.trans_le inf_le_left)).hom
  refine hu.eq_zero_of_points hS (χ := fun i => (t i).appTop.hom) ht
    (ev := fun i => valueAtSection E (hp i) (hs i)) (fun i r y => ?_) (fun i x => ?_) hy
  · change valueAtSection E (hp i) (hs i) (q.appLE ⊤ V _ r • y) =
      b.appLE ⊤ U hbU ((t i).appTop r) • valueAtSection E (hp i) (hs i) y
    rw [valueAtSection_smul]
    congr 1
    have h : (s i ≫ q).appLE ⊤ U (by simp) r = (b ≫ t i).appLE ⊤ U (by simp) r := by
      simp only [hq i]
    rw [← Scheme.Hom.appLE_comp_appLE (s i) q ⊤ V U (hV'.trans_le inf_le_left) (hs i),
      Scheme.Hom.comp_appLE] at h
    exact h
  · exact (valueAtSection_pullbackSection E (hp i) (hs i) hV.le le_rfl x).trans (res_self x)

/-- Semilinear maps out of the sections of an inverse image over an affine open agree if they agree
on the inverse images of sections. -/
theorem eq_of_pullbackSection [E.IsQuasicoherent] {p : Y ⟶ X} {U : X.Opens} (hU : IsAffineOpen U)
    {V : Y.Opens} (hV : IsAffineOpen V) (h : V ≤ p ⁻¹ᵁ U) {R : Type u} [CommRing R] {N : Type u}
    [AddCommGroup N] [Module R N] (ρ : Γ(Y, V) →+* R) {f g : Γ((pullback p).obj E, V) →+ N}
    (hf : ∀ r y, f (r • y) = ρ r • f y) (hg : ∀ r y, g (r • y) = ρ r • g y)
    (hfg : ∀ x, f (pullbackSectionHom p E h x) = g (pullbackSectionHom p E h x)) (y) :
    f y = g y := by
  have hy : y ∈ Submodule.span Γ(Y, V) (Set.range (pullbackSectionHom p E h)) :=
    (isBaseChangeMap_pullbackSection p E hU hV h).span_range ▸ Submodule.mem_top
  induction hy using Submodule.span_induction with
  | mem y hy => obtain ⟨x, rfl⟩ := hy; exact hfg x
  | zero => rw [map_zero, map_zero]
  | add a b _ _ ha hb => rw [map_add, map_add, ha, hb]
  | smul r a _ ha => rw [hf, hg, ha]

end AlgebraicGeometry.Scheme.Modules
