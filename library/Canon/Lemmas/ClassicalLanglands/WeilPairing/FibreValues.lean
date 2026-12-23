import Canon.Lemmas.ClassicalLanglands.WeilPairing.FibreSections

/-!
# Values of sections of line bundles at points

A section of a line bundle `E` on `X × S`, over an open set that contains the graph of a map
`x : T ⟶ X` along a map `T ⟶ S`, has a value in `x^*E`.  The values are natural and semilinear, and
those over an affine open set generate.

## Main definitions

* `ClassicalLanglands.pairLine X`: the line with fibre `x^*E` at a point `(E, x)` of `Pic × X`.
* `ClassicalLanglands.fibreValue`: the values of sections.

## Main results

* `ClassicalLanglands.pairLine_map_fibreValue`: the values are natural.
* `ClassicalLanglands.fibreValue_smul`: they are semilinear.
* `ClassicalLanglands.surjective_fibreValue`: when every function comes from the open set, all
  elements are values.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite DerivedGeometry LanglandsStatement

namespace AlgebraicGeometry.LineBundleTensor

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C : Type (u + 1)} [Category.{u} C] {D : Type (u + 1)} [Category.{u} D]
  {F : C ⥤ Scheme.{u}} {H : D ⥤ Cᵒᵖ} {a b b' c : Pseudofunctor.Grothendieck (points F H)}

/-- The map on sections of a composite. -/
theorem sectionMap_eq_of_comp {φ : a ⟶ b} {ψ : b ⟶ c} {χ : a ⟶ c} (w : φ ≫ ψ = χ)
    {U : (F.obj (H.obj a.base).unop).Opens} {V : (F.obj (H.obj b.base).unop).Opens}
    {W : (F.obj (H.obj c.base).unop).Opens} (h₁ : V ≤ baseMap φ.base ⁻¹ᵁ U)
    (h₂ : W ≤ baseMap ψ.base ⁻¹ᵁ V) (h : W ≤ baseMap χ.base ⁻¹ᵁ U)
    (x : Γ(a.fiber.of.obj, U)) : sectionMap χ h x = sectionMap ψ h₂ (sectionMap φ h₁ x) := by
  subst w
  exact sectionMap_comp φ ψ h₁ h₂ h x

/-- The maps on sections of a commutative square commute. -/
theorem sectionMap_comm {φ : a ⟶ b} {ψ : b ⟶ c} {φ' : a ⟶ b'} {ψ' : b' ⟶ c}
    (w : φ ≫ ψ = φ' ≫ ψ') {U : (F.obj (H.obj a.base).unop).Opens}
    {V : (F.obj (H.obj b.base).unop).Opens} {V' : (F.obj (H.obj b'.base).unop).Opens}
    {W : (F.obj (H.obj c.base).unop).Opens} (h₁ : V ≤ baseMap φ.base ⁻¹ᵁ U)
    (h₂ : W ≤ baseMap ψ.base ⁻¹ᵁ V)
    (h₁' : V' ≤ baseMap φ'.base ⁻¹ᵁ U)
    (h₂' : W ≤ baseMap ψ'.base ⁻¹ᵁ V') (x : Γ(a.fiber.of.obj, U)) :
    sectionMap ψ h₂ (sectionMap φ h₁ x) = sectionMap ψ' h₂' (sectionMap φ' h₁' x) := by
  have h : W ≤ baseMap (φ' ≫ ψ').base ⁻¹ᵁ U := by
    rw [← baseMap_base_comp φ' ψ']
    exact h₂'.trans ((baseMap ψ'.base).preimage_mono h₁')
  exact (sectionMap_eq_of_comp w h₁ h₂ h x).symm.trans (sectionMap_comp φ' ψ' h₁' h₂' h x)

/-- The map on sections of an idempotent morphism over the identity is the restriction. -/
theorem sectionMap_of_comp_self {i : a ⟶ a} (hi : i ≫ i = i)
    (hb : i.base = 𝟙 _) {U V : (F.obj (H.obj a.base).unop).Opens} (hU : IsAffineOpen U)
    (h : V ≤ baseMap i.base ⁻¹ᵁ U) (hV : V ≤ U) (x : Γ(a.fiber.of.obj, U)) :
    sectionMap i h x = a.fiber.of.obj.res hV x := by
  have hb : baseMap (F := F) (H := H) i.base = 𝟙 _ := by
    rw [hb]
    exact (congrArg (fun m => F.map m.unop) (H.map_id a.base)).trans (F.map_id _)
  have h₀ : U ≤ baseMap i.base ⁻¹ᵁ U := by
    rw [hb]
    exact le_rfl
  have hr : ∀ r : Γ(F.obj (H.obj a.base).unop, U), ∃ r', (baseMap i.base).appLE U U h₀ r' = r := by
    generalize baseMap (F := F) (H := H) i.base = f at hb h₀
    subst hb
    refine fun r => ⟨r, ?_⟩
    have e : (𝟙 (F.obj (H.obj a.base).unop) : _ ⟶ _).appLE U U h₀ = 𝟙 _ := by
      rw [Scheme.Hom.appLE, Scheme.Hom.id_app, Category.id_comp]
      exact (F.obj (H.obj a.base).unop).presheaf.map_id _
    exact ConcreteCategory.congr_hom e r
  have hs : Function.Surjective (sectionMap i h₀) := fun y => by
    have hy : y ∈ Submodule.span Γ(F.obj (H.obj a.base).unop, U) (Set.range (sectionMap i h₀)) :=
      span_range_sectionMap i hU hU h₀ ▸ Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem y hy => exact hy
    | zero => exact ⟨0, map_zero _⟩
    | add x y _ _ hx hy =>
      obtain ⟨⟨s, rfl⟩, t, rfl⟩ := hx, hy
      exact ⟨s + t, map_add _ _ _⟩
    | smul r x _ hx =>
      obtain ⟨⟨t, rfl⟩, r', rfl⟩ := hx, hr r
      exact ⟨r' • t, sectionMap_smul i h₀ r' t⟩
  obtain ⟨y, rfl⟩ := hs x
  refine (sectionMap_eq_of_comp hi h₀ h (hV.trans h₀) y).symm.trans ?_
  refine Eq.trans ?_ (res_sectionMap i h₀ (hV.trans h₀) le_rfl hV y).symm
  exact congrArg _ (ConcreteCategory.congr_hom (a.fiber.of.obj.presheaf.map_id (op U)) y).symm

end AlgebraicGeometry.LineBundleTensor

namespace ClassicalLanglands

open AlgebraicGeometry.LineBundleTensor (sectionMap sectionMap_comm sectionMap_smul
  span_range_sectionMap sectionMap_of_comp_self)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

variable (X) in
/-- The scheme `X × Spec R` of an algebra. -/
abbrev totalOver (R : CommAlgCat.{u} k) : Scheme.{u} :=
  (tensorLeft X ⋙ Over.forget (Spec (CommRingCat.of k))).obj
    ((algSpec (CommRingCat.of k)).rightOp.obj R).unop

variable (X) in
/-- The map `X × Spec S ⟶ X × Spec R` of a map of algebras. -/
abbrev totalBase {R S : CommAlgCat.{u} k} (f : R ⟶ S) : totalOver X S ⟶ totalOver X R :=
  LineBundleTensor.baseMap (F := tensorLeft X ⋙ Over.forget (Spec (CommRingCat.of k)))
    (H := (algSpec (CommRingCat.of k)).rightOp) f

variable (X) in
/-- The points of the Picard prestack as points of the stack of line bundles. -/
def toBundlePoints : (picardPrestack X).obj ⥤ Pseudofunctor.Grothendieck
    (LineBundleTensor.points (tensorLeft X ⋙ Over.forget (Spec (CommRingCat.of k)))
      (algSpec (CommRingCat.of k)).rightOp) :=
  show (picardPrestack X).obj ⥤ Pseudofunctor.Grothendieck (picardPoints X) from 𝟭 _

/-- The map of sections of a morphism of line bundles. -/
def bundleSectionMap {E E' : (picardPrestack X).obj} (φ : E ⟶ E')
    {U : (totalOver X E.base).Opens} {U' : (totalOver X E'.base).Opens}
    (h : U' ≤ totalBase X φ.base ⁻¹ᵁ U) : Γ(bundleAt E, U) →+ Γ(bundleAt E', U') :=
  sectionMap (F := tensorLeft X ⋙ Over.forget (Spec (CommRingCat.of k)))
    (H := (algSpec (CommRingCat.of k)).rightOp) φ h

/-- The maps of sections of a natural map commute. -/
theorem bundleSectionMap_naturality {K : Type*} [Category* K] {P Q : K ⥤ (picardPrestack X).obj}
    (α : P ⟶ Q) {i j : K} (f : i ⟶ j) {U : (totalOver X (P.obj i).base).Opens}
    {V : (totalOver X (Q.obj i).base).Opens} {U' : (totalOver X (P.obj j).base).Opens}
    {V' : (totalOver X (Q.obj j).base).Opens} (h : V ≤ totalBase X (α.app i).base ⁻¹ᵁ U)
    (hV : V' ≤ totalBase X (Q.map f).base ⁻¹ᵁ V) (hU : U' ≤ totalBase X (P.map f).base ⁻¹ᵁ U)
    (h' : V' ≤ totalBase X (α.app j).base ⁻¹ᵁ U') (t : Γ(bundleAt (P.obj i), U)) :
    bundleSectionMap (Q.map f) hV (bundleSectionMap (α.app i) h t) =
      bundleSectionMap (α.app j) h' (bundleSectionMap (P.map f) hU t) :=
  sectionMap_comm (F := tensorLeft X ⋙ Over.forget (Spec (CommRingCat.of k)))
    (H := (algSpec (CommRingCat.of k)).rightOp)
    ((Functor.whiskerRight α (toBundlePoints X)).naturality f).symm h hV hU h' t

/-- The map of sections of an idempotent morphism over the identity is the restriction. -/
theorem bundleSectionMap_of_comp_self {E : (picardPrestack X).obj} {i : E ⟶ E} (hi : i ≫ i = i)
    (hb : i.base = 𝟙 _) {U V : (totalOver X E.base).Opens} (hU : IsAffineOpen U)
    (h : V ≤ totalBase X i.base ⁻¹ᵁ U) (hV : V ≤ U) (x : Γ(bundleAt E, U)) :
    bundleSectionMap i h x = (bundleAt E).res hV x := by
  have hi : (toBundlePoints X).map i ≫ (toBundlePoints X).map i = (toBundlePoints X).map i := by
    rw [← Functor.map_comp, hi]
  exact sectionMap_of_comp_self (F := tensorLeft X ⋙ Over.forget (Spec (CommRingCat.of k)))
    (H := (algSpec (CommRingCat.of k)).rightOp) hi hb hU h hV x

/-- The map of sections of an identity is the restriction. -/
theorem bundleSectionMap_id {E : (picardPrestack X).obj} {U V : (totalOver X E.base).Opens}
    (hU : IsAffineOpen U) (h : V ≤ totalBase X (𝟙 E : E ⟶ E).base ⁻¹ᵁ U) (hV : V ≤ U)
    (x : Γ(bundleAt E, U)) : bundleSectionMap (𝟙 E) h x = (bundleAt E).res hV x :=
  bundleSectionMap_of_comp_self (Category.comp_id (𝟙 E)) rfl hU h hV x

variable (X) in
/-- The line `x^*E` at a point `(E, x)`. -/
def pairLine : StackLine (pairPrestack X) :=
  sectionLine (pairSections X) (pairFamily X) isInvertible_pairFamily

variable {E E' : (picardPrestack X).obj} {d d' : (pairPrestack X).obj} (a : E ⟶ d.fst)
  (a' : E' ⟶ d'.fst) {U : (totalOver X E.base).Opens} {V : (totalOver X d.fst.base).Opens}
  {U' : (totalOver X E'.base).Opens} {V' : (totalOver X d'.fst.base).Opens}

/-- The value at a point of a section over an open set that contains it. -/
def fibreValue (h : V ≤ totalBase X a.base ⁻¹ᵁ U) (h₁ : ⊤ ≤ (pairSections X).obj (op d) ⁻¹ᵁ V) :
    Γ(bundleAt E, U) →+ (pairLine X).module d :=
  (sectionValue (pairSections X) (pairFamily X) isInvertible_pairFamily d h₁).comp
    (bundleSectionMap a h)

/-- The values of sections are natural. -/
theorem pairLine_map_fibreValue (ψ : d ⟶ d') (h : V ≤ totalBase X a.base ⁻¹ᵁ U)
    (h₁ : ⊤ ≤ (pairSections X).obj (op d) ⁻¹ᵁ V) (h' : V' ≤ totalBase X a'.base ⁻¹ᵁ U')
    (h₁' : ⊤ ≤ (pairSections X).obj (op d') ⁻¹ᵁ V') (hV : V' ≤ totalBase X ψ.fst.base ⁻¹ᵁ V)
    {t : Γ(bundleAt E, U)} {t' : Γ(bundleAt E', U')}
    (ht : bundleSectionMap ψ.fst hV (bundleSectionMap a h t) = bundleSectionMap a' h' t') :
    (pairLine X).map ψ (fibreValue a h h₁ t) = fibreValue a' h' h₁' t' := by
  have e : totalMap X.hom ((StackLine.spectra (pairPrestack X)).map ψ.op) =
      totalBase X ψ.fst.base := Autoduality.totalMap_eq_whiskerLeft (X := X) _
  have hm : V' ≤ totalMap X.hom ((StackLine.spectra (pairPrestack X)).map ψ.op) ⁻¹ᵁ V :=
    e ▸ hV
  have e₁ := sectionLine_map (pairSections X) (pairFamily X) isInvertible_pairFamily
    ψ h₁ h₁' hm (bundleSectionMap a h t)
  have e₂ := familyMap_pairFamily ψ hm hV (bundleSectionMap a h t)
  exact e₁.trans (congrArg _ (e₂.trans ht))

variable (h : V ≤ totalBase X a.base ⁻¹ᵁ U) (h₁ : ⊤ ≤ (pairSections X).obj (op d) ⁻¹ᵁ V)

/-- The values of sections are semilinear. -/
theorem fibreValue_smul {r : Γ(totalOver X E.base, U)} {c : (pairPrestack X).p.obj d}
    (hr : ((pairSections X).obj (op d)).appLE V ⊤ h₁ ((totalBase X a.base).appLE U V h r) =
      StackLine.functions d c) (t : Γ(bundleAt E, U)) :
    fibreValue a h h₁ (r • t) = c • fibreValue a h h₁ t := by
  have e := sectionMap_smul (F := tensorLeft X ⋙ Over.forget (Spec (CommRingCat.of k)))
    (H := (algSpec (CommRingCat.of k)).rightOp) a h r t
  exact (congrArg (sectionValue (pairSections X) (pairFamily X) isInvertible_pairFamily d h₁)
    e).trans (sectionValue_smul (pairSections X) (pairFamily X) isInvertible_pairFamily h₁ hr _)

/-- The values of sections over an affine open set generate. -/
theorem span_range_fibreValue (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    Submodule.span ((pairPrestack X).p.obj d) (Set.range (fibreValue a h h₁)) = ⊤ := by
  have e₂ := span_range_sectionMap (F := tensorLeft X ⋙ Over.forget (Spec (CommRingCat.of k)))
    (H := (algSpec (CommRingCat.of k)).rightOp) a hU hV h
  refine top_unique ((span_range_sectionValue (pairSections X) (pairFamily X)
    isInvertible_pairFamily h₁ hV).ge.trans (Submodule.span_le.2 ?_))
  rintro _ ⟨x, rfl⟩
  have hx : x ∈ Submodule.span Γ(totalOver X d.fst.base, V) (Set.range (bundleSectionMap a h)) :=
    e₂ ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨t, rfl⟩ := hx
    exact Submodule.subset_span ⟨t, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    obtain ⟨c, hc⟩ := (StackLine.bijective_functions d).2
      (((pairSections X).obj (op d)).appLE V ⊤ h₁ r)
    exact (sectionValue_smul (pairSections X) (pairFamily X) isInvertible_pairFamily h₁ hc.symm x) ▸
      Submodule.smul_mem _ c hx

/-- All elements are values of sections over an affine open set that has enough functions. -/
theorem surjective_fibreValue (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hc : ∀ c : (pairPrestack X).p.obj d, ∃ r, ((pairSections X).obj (op d)).appLE V ⊤ h₁
      ((totalBase X a.base).appLE U V h r) = StackLine.functions d c) :
    Function.Surjective (fibreValue a h h₁) := fun y => by
  have hy : y ∈ Submodule.span ((pairPrestack X).p.obj d) (Set.range (fibreValue a h h₁)) :=
    span_range_fibreValue a h h₁ hU hV ▸ Submodule.mem_top
  induction hy using Submodule.span_induction with
  | mem y hy => exact hy
  | zero => exact ⟨0, map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨⟨s, rfl⟩, t, rfl⟩ := hx, hy
    exact ⟨s + t, map_add _ _ _⟩
  | smul c x _ hx =>
    obtain ⟨⟨t, rfl⟩, r, hr⟩ := hx, hc c
    exact ⟨r • t, fibreValue_smul a h h₁ hr t⟩

end ClassicalLanglands

end
