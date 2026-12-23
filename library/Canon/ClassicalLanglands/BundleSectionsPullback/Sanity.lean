import Canon.ClassicalLanglands.AssociatedDeRham.Sanity
import Canon.ClassicalLanglands.BundleSectionsPullback
import Canon.Lemmas.ClassicalLanglands.AssociatedBundle.PullbackSections
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.SectionPullback

/-!
# Tests of inverse images of sections of associated bundles

* Inverse images along an identity are the sections themselves, and along a composite they are
  taken one after the other.
* A section whose function on the torsor is constant has an inverse image with the same constant.
* Inverse images are semilinear over the map of the base rings, and in corresponding trivialisations
  of the torsors they are pullbacks of functions.
* The inverse image of a horizontal section is horizontal.
* On the multiplicative group the gauge transformation by the coordinate multiplies the constant
  section of the standard character by the inverse of the coordinate.
* Translation of a trivial torsor by a point `g` of the group takes the section that is constantly
  `v` in the trivialisation to the one that is constantly `g⁻¹ v`, so the map of base rings does not
  determine the inverse image.
* A section over the affine line restricts to every point of the line.
* For a torus over `ℚ` some section that is not zero is its own inverse image along the identity.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
  ClassicalLanglands TensorProduct

namespace ClassicalLanglands.BundleSectionsPullbackSanity

open AssociatedDeRhamSanity SchemeTorsor.AssociatedDeRhamSanity

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
  {A C E : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))}
  (V : FDComod.{u, u} k H)

/-- The function with values in the representation underlying a section. -/
abbrev value (A : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
    (s : A.bundleSections V) :=
  sectionValue (P := A.toBunPoint.torsor) (A := CommRingCat.of A.toBunPoint.algebra) (𝟙 _) V s

/-- The pullback of functions of a morphism on the total spaces of the torsors. -/
abbrev pullFn (m : A ⟶ C) :=
  totalPullback _ _ A.toBunPoint.torsor.proj.left C.toBunPoint.torsor.proj.left
    (X ◁ (algSpec (CommRingCat.of k)).map m.toBunHom.map.op).left (Over.w _)
    m.toBunHom.torsor.hom.left (congrArg CommaMorphism.left m.toBunHom.torsor.isPullback.w) ⊤

/-- The inverse image of a section is the section composed with the map of the total spaces. -/
theorem value_pullbackSection (m : A ⟶ C) (s : A.bundleSections V) :
    value V C (LocalSystemPoint.pullbackSection m V s) =
      (pullFn m).toLinearMap.rTensor V (value V A s) :=
  rfl

theorem value_injective : Function.Injective (value V A) := fun _ _ h => Subtype.ext h

/-- The inverse image along the identity is the identity. -/
theorem pullbackSection_id (s : A.bundleSections V) :
    LocalSystemPoint.pullbackSection (𝟙 A) V s = s := by
  refine value_injective V ((value_pullbackSection V (𝟙 A) s).trans ?_)
  have h : (pullFn (𝟙 A)).toLinearMap = LinearMap.id := LinearMap.ext fun a => overMap_id a
  rw [h]
  exact LinearMap.rTensor_id_apply _ _ _

/-- The inverse image along a composite is taken one after the other. -/
theorem pullbackSection_comp (m : A ⟶ C) (n : C ⟶ E) (s : A.bundleSections V) :
    LocalSystemPoint.pullbackSection (m ≫ n) V s =
      LocalSystemPoint.pullbackSection n V (LocalSystemPoint.pullbackSection m V s) := by
  refine value_injective V ((value_pullbackSection V (m ≫ n) s).trans ?_)
  have hw : ∀ {P Q : LocalSystemPoint X
      ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))} (f : P ⟶ Q),
      f.toBunHom.torsor.hom.left ≫
        P.toBunPoint.torsor.proj.left ≫ (X ⊗ (algSpec (CommRingCat.of k)).obj
          (op P.toBunPoint.algebra)).hom =
        Q.toBunPoint.torsor.proj.left ≫ (X ⊗ (algSpec (CommRingCat.of k)).obj
          (op Q.toBunPoint.algebra)).hom := fun f => by
    rw [Over.w, Over.w, Over.w]
  have h : (pullFn (m ≫ n)).toLinearMap = (pullFn n).toLinearMap ∘ₗ (pullFn m).toLinearMap :=
    LinearMap.ext fun a => by
      simp only [pullFn, totalPullback, AlgHom.toLinearMap_apply]
      exact Eq.symm (overMap_comp _ (hw m) _ (hw n) _ _ a)
  rw [h]
  exact LinearMap.rTensor_comp_apply V _ _ _

/-- Sections with a constant value have inverse images with the same value. -/
theorem value_pullbackSection_constant (m : A ⟶ C) (s : A.bundleSections V) (v : V)
    (hs : value V A s = 1 ⊗ₜ[k] v) :
    value V C (LocalSystemPoint.pullbackSection m V s) = 1 ⊗ₜ[k] v := by
  rw [value_pullbackSection, hs]
  exact (LinearMap.rTensor_tmul _ _ _ _).trans (congrArg (· ⊗ₜ[k] v) (map_one (pullFn m)))

/-- Inverse images are semilinear over the map of the base rings. -/
theorem pullbackSection_smul (m : A ⟶ C) (r : A.toBunPoint.algebra) (s : A.bundleSections V) :
    LocalSystemPoint.pullbackSection m V (r • s) =
      m.toBunHom.map.hom r • LocalSystemPoint.pullbackSection m V s :=
  LocalSystemPoint.pullbackSection_smul m V r s

/-- The pullback of functions of a morphism on the bases of the torsors. -/
abbrev pullBase (m : A ⟶ C) : overSections A.base.hom ⊤ →ₐ[k] overSections C.base.hom ⊤ :=
  overMap (LocalSystemPoint.baseMap m).left (Over.w _) le_top

/-- A section `s` of the bundle read along a section `σ` of the torsor: the function `s ∘ σ` on
`X_R` with values in the representation. -/
abbrev readAlong {σ : A.base ⟶ A.toBunPoint.torsor.tot}
    (hσ : σ ≫ A.toBunPoint.torsor.proj = 𝟙 A.base) (s : A.bundleSections V) :
    overSections A.base.hom ⊤ ⊗[k] V :=
  (SchemeTorsor.alongSection hσ ⊤).toLinearMap.rTensor V (value V A s)

/-- When the torsors have sections `σ` and `τ` that correspond, the inverse image along `m`, read
along them, is the pullback of functions along `X_{R'} ⟶ X_R`. -/
theorem pullbackSection_trivialisation (m : A ⟶ C) {σ : A.base ⟶ A.toBunPoint.torsor.tot}
    (hσ : σ ≫ A.toBunPoint.torsor.proj = 𝟙 A.base) {τ : C.base ⟶ C.toBunPoint.torsor.tot}
    (hτ : τ ≫ C.toBunPoint.torsor.proj = 𝟙 C.base)
    (h : τ ≫ m.toBunHom.torsor.hom = LocalSystemPoint.baseMap m ≫ σ) (s : A.bundleSections V) :
    readAlong V hτ (LocalSystemPoint.pullbackSection m V s) =
      (pullBase m).toLinearMap.rTensor V (readAlong V hσ s) :=
  LocalSystemPoint.valuesAlong_pullbackSection m V hσ hτ h s

/-- The pullback of functions with values in the representation along `X_{R'} ⟶ X_R`. -/
def pullValues (m : A ⟶ C) (a : overSections A.base.hom ⊤ ⊗[k] V) :
    overSections C.base.hom ⊤ ⊗[k] V :=
  (pullBase m).toLinearMap.rTensor V a

/-- In trivialisations that correspond, inverse images are pullbacks of functions. -/
theorem readAlong_comp_pullbackSection (m : A ⟶ C) {σ : A.base ⟶ A.toBunPoint.torsor.tot}
    (hσ : σ ≫ A.toBunPoint.torsor.proj = 𝟙 A.base) {τ : C.base ⟶ C.toBunPoint.torsor.tot}
    (hτ : τ ≫ C.toBunPoint.torsor.proj = 𝟙 C.base)
    (h : τ ≫ m.toBunHom.torsor.hom = LocalSystemPoint.baseMap m ≫ σ) :
    readAlong V hτ ∘ LocalSystemPoint.pullbackSection m V = pullValues V m ∘ readAlong V hσ :=
  funext (pullbackSection_trivialisation V m hσ hτ h)

/-- The inverse image of a horizontal section is horizontal. -/
theorem pullbackSection_horizontal (m : A ⟶ C) (s : A.horizontalSections V) :
    LocalSystemPoint.pullbackSection m V s.1 ∈ C.horizontalSections V :=
  LanglandsSpectral.pullbackSection_mem_horizontalSections m V s

/-- A section of a torus that is not zero is its own inverse image along the identity. -/
theorem exists_ne_zero_fixed :
    ∃ (A : LocalSystemPoint
      ((Spec (CommRingCat.of (LaurentPolynomial ℚ))).asOver (Spec (CommRingCat.of ℚ)))
      ((Spec (CommRingCat.of (LaurentPolynomial ℚ))).asOver (Spec (CommRingCat.of ℚ))))
      (s : A.bundleSections (HopfAlgebra.coadjointComodule ℚ (LaurentPolynomial ℚ))),
      s ≠ 0 ∧ LocalSystemPoint.pullbackSection (𝟙 A)
        (HopfAlgebra.coadjointComodule ℚ (LaurentPolynomial ℚ)) s = s := by
  obtain ⟨s, hs⟩ := exists_not_isNilpotentSection
  refine ⟨_, s.1, fun h => hs ?_, pullbackSection_id _ _⟩
  rw [show s = 0 from Subtype.ext h]
  exact isNilpotentSection_zero _

section GroupLike

open MonObj

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Y : Over (Spec (CommRingCat.of k))}
  (P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y)

/-- A function of a product of points of the group is given by the comultiplication. -/
theorem torsorFn_comul (u v : P.tot ⟶ (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))
    (a : H) :
    torsorFn P (u * v) ⊤ a = Algebra.TensorProduct.productMap (torsorFn P u ⊤) (torsorFn P v ⊤)
      (Coalgebra.comul (R := k) a) := by
  let w : P.tot.left ⟶ Spec (CommRingCat.of (H ⊗[k] H)) :=
    (lift u v).left ≫ (pullbackSpecIso k H H).hom
  have h1 : w ≫ Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := H) (B := H)).toRingHom) = u.left :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullbackSpecIso_hom_fst k H H)).trans
      (lift_left_fst u v))
  have h2 : w ≫ Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight (R := k) (A := H) (B := H)).toRingHom) = v.left :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullbackSpecIso_hom_snd k H H)).trans
      (lift_left_snd u v))
  have h3 : w ≫ Spec.map (CommRingCat.ofHom (Bialgebra.comulAlgHom k H).toRingHom) = (u * v).left :=
    Category.assoc _ _ _
  have hw : w ≫ Spec.map (CommRingCat.ofHom (algebraMap k (H ⊗[k] H))) = P.proj.left ≫ Y.hom := by
    rw [← specMap_comp_structure (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := H)
      (B := H)), ← Category.assoc, h1]
    exact (Over.w u).trans (Over.w P.proj).symm
  have h : affineFn w hw (P.proj.left ⁻¹ᵁ ⊤) =
      Algebra.TensorProduct.productMap (torsorFn P u ⊤) (torsorFn P v ⊤) :=
    Algebra.TensorProduct.ext
      (AlgHom.ext fun a => ((affineFn_specMap _ w hw _ a).trans (affineFn_congr h1 _ _ _ a)).trans
        (Algebra.TensorProduct.productMap_left_apply (torsorFn P u ⊤) (torsorFn P v ⊤) a).symm)
      (AlgHom.ext fun b => ((affineFn_specMap _ w hw _ b).trans (affineFn_congr h2 _ _ _ b)).trans
        (Algebra.TensorProduct.productMap_right_apply (torsorFn P u ⊤) (torsorFn P v ⊤) b).symm)
  exact ((affineFn_congr h3.symm _ _ _ a).trans
    (affineFn_specMap (Bialgebra.comulAlgHom k H) w hw _ a).symm).trans (DFunLike.congr_fun h _)

/-- A point of the group over the field, as a constant map. -/
def constantPoint (g : H →ₐ[k] k) (Y : Over (Spec (CommRingCat.of k))) :
    Y ⟶ (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)) :=
  Over.homMk (Y.hom ≫ Spec.map (CommRingCat.ofHom g.toRingHom)) (by
    refine (Category.assoc _ _ _).trans ((congrArg (Y.hom ≫ ·) (specMap_comp_structure g)).trans ?_)
    have h : CommRingCat.ofHom (algebraMap k k) = 𝟙 (CommRingCat.of k) := rfl
    rw [h, Spec.map_id, Category.comp_id])

theorem comp_constantPoint (g : H →ₐ[k] k) {Y' : Over (Spec (CommRingCat.of k))} (f : Y' ⟶ Y) :
    f ≫ constantPoint g Y = constantPoint g Y' :=
  Over.OverMorphism.ext ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ Spec.map (CommRingCat.ofHom g.toRingHom)) (Over.w f)))

/-- The functions given by a constant point are constant. -/
theorem torsorFn_constantPoint (g : H →ₐ[k] k) (a : H) :
    torsorFn P (constantPoint g P.tot) ⊤ a = algebraMap k _ (g a) := by
  have hz : P.tot.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap k k)) = P.proj.left ≫ Y.hom := by
    have h : CommRingCat.ofHom (algebraMap k k) = 𝟙 (CommRingCat.of k) := rfl
    rw [h, Spec.map_id, Category.comp_id]
    exact (Over.w P.proj).symm
  refine (affineFn_specMap g P.tot.hom hz _ a).symm.trans ?_
  exact AlgHom.commutes (affineFn P.tot.hom hz _) (g a)

/-- A group-like function is multiplicative. -/
theorem torsorFn_mul (u v : P.tot ⟶ (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))
    {a : H} (ha : IsGroupLikeElem k a) :
    torsorFn P (u * v) ⊤ a = torsorFn P u ⊤ a * torsorFn P v ⊤ a := by
  rw [torsorFn_comul, ha.comul_eq_tmul_self, Algebra.TensorProduct.productMap_apply_tmul]

end GroupLike

section Value

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
  {A C : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))}

/-- A function on the torsor of the source goes to its composite with the map of torsors. -/
theorem pullFn_torsorFn (m : A ⟶ C) (u : A.toBunPoint.torsor.tot ⟶
    (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) (a : H) :
    pullFn m (torsorFn A.toBunPoint.torsor u ⊤ a) =
      torsorFn C.toBunPoint.torsor (m.toBunHom.torsor.hom ≫ u) ⊤ a :=
  overMap_affineFn m.toBunHom.torsor.hom.left (by simp only [Over.w]) u.left _ _ a

end Value

section Scalars

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
  {A : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))}
  (V : FDComod.{u, u} k H)

/-- The scalars of the field act on the base as constants. -/
theorem baseScalars_algebraMap (c : k) : A.baseScalars (algebraMap k A.toBunPoint.algebra c) =
    algebraMap k (overSections A.base.hom ⊤) c := by
  let φ := CommRingCat.ofHom (algebraMap k A.toBunPoint.algebra)
  have h1 : (CartesianMonoidalCategory.snd X ((algSpec (CommRingCat.of k)).obj
      (op A.toBunPoint.algebra))).left ≫ Spec.map φ = A.base.hom :=
    Over.w (CartesianMonoidalCategory.snd X _)
  have h2 := congrArg (fun f => f.hom c) (Scheme.ΓSpecIso_inv_naturality φ)
  have h3 : A.base.hom.appLE ⊤ ⊤ le_top = A.base.hom.appTop := by
    rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
    rfl
  have h4 : A.base.hom.appTop = (Spec.map φ).appTop ≫
      (CartesianMonoidalCategory.snd X ((algSpec (CommRingCat.of k)).obj
        (op A.toBunPoint.algebra))).left.appTop :=
    (congrArg Scheme.Hom.appTop h1).symm.trans (Scheme.Hom.comp_appTop _ _)
  exact (congrArg (CartesianMonoidalCategory.snd X _).left.appTop.hom h2).trans
    (congrArg (fun f => f.hom ((Scheme.ΓSpecIso (.of k)).inv.hom c)) (h3.trans h4)).symm

/-- The field acts on sections through their values. -/
theorem value_algebraMap_smul (c : k) (s : A.bundleSections V) :
    value V A (algebraMap k A.toBunPoint.algebra c • s) = c • value V A s := by
  refine (congrArg (value V A) (LocalSystemPoint.bundleSections_smul _ s)).trans ?_
  rw [baseScalars_algebraMap]
  have h : (A.toBunPoint.torsor.proj.left.app ⊤).hom
      (algebraMap k (overSections A.base.hom ⊤) c) =
        algebraMap k (totalSections A.base.hom A.toBunPoint.torsor.proj.left ⊤) c := by
    refine Eq.trans ?_ (AlgHom.commutes (overMap A.toBunPoint.torsor.proj.left rfl
      (W := ⊤) (W' := A.toBunPoint.torsor.proj.left ⁻¹ᵁ ⊤) le_rfl) c)
    rw [overMap_apply, ← Scheme.Hom.app_eq_appLE]
  exact (congrArg (fun r : totalSections A.base.hom A.toBunPoint.torsor.proj.left ⊤ =>
    r • value V A s) h).trans (algebraMap_smul _ c _)

end Scalars

section Constant

open scoped MonObj
open ConnectionFamilySanity

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] (X : Over (Spec (CommRingCat.of k))) [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom] (V : FDComod.{u, u} k H)

/-- The trivial local system over an algebra. -/
abbrev trivialSystem (R : CommAlgCat.{u} (CommRingCat.of k)) :
    LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) :=
  pointOf R 1 (MonObj.comp_one _)

/-- The section of the bundle of a representation on the trivial local system that is constantly `v`
in the trivialisation: the function `x ↦ x⁻¹ v` on the group. -/
def constantSection (R : CommAlgCat.{u} (CommRingCat.of k)) (v : V) :
    (trivialSystem (H := H) X R).bundleSections V :=
  (⟨_, orbit_mem (X ⊗ (algSpec (CommRingCat.of k)).obj (op R)) V (Module.finBasis k V)
      fun j => (Module.finBasis k V).repr v j⟩ :
    equivariantSections _ (trivialTorsor (H := H) _).proj.left (trivialTorsor (H := H) _).schemeAct
      (trivialTorsor (H := H) _).schemeAct_proj V ⊤)

theorem value_constantSection (R : CommAlgCat.{u} (CommRingCat.of k)) (v : V) :
    value V (trivialSystem X R) (constantSection X V R v) =
      (groupFn (H := H) (X ⊗ (algSpec (CommRingCat.of k)).obj (op R))).toLinearMap.rTensor V
        (orbitTensor V v) := by
  change ∑ l, groupFn _ (∑ j, (Module.finBasis k V).repr v j •
    HopfAlgebra.antipode k (FDComod.coeff V (Module.finBasis k V) l j)) ⊗ₜ Module.finBasis k V l = _
  simp only [orbitTensor, map_sum, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply]

theorem constantSection_smul (R : CommAlgCat.{u} (CommRingCat.of k)) (c : k) (v : V) :
    constantSection X V R (c • v) = algebraMap k (trivialSystem (H := H) X R).toBunPoint.algebra c •
      constantSection X V R v := by
  refine value_injective V (Eq.trans ?_ (value_algebraMap_smul V c _).symm)
  rw [value_constantSection, value_constantSection, orbitTensor_eq, orbitTensor_eq]
  simp only [map_smul]
  rfl

/-- The action of a point of the group on a vector of a representation. -/
def pointAct {V : FDComod.{u, u} k H} (g : H →ₐ[k] k) (v : V) : V :=
  TensorProduct.rid k V (g.toLinearMap.lTensor V (V.coact v))

/-- Translation of functions on the group by a point. -/
def translateFn (g : H →ₐ[k] k) : H →ₐ[k] H :=
  (Algebra.TensorProduct.productMap ((Algebra.ofId k H).comp g) (AlgHom.id k H)).comp
    (Bialgebra.comulAlgHom k H)

omit [Algebra.FiniteType k H] in
/-- Translation of an orbit is the orbit of the translated vector. -/
theorem translateFn_orbitTensor (g : H →ₐ[k] k) (v : V) :
    (translateFn g).toLinearMap.rTensor V (orbitTensor V v) =
      orbitTensor V (pointAct (g.comp (HopfAlgebra.antipodeAlgHom k H)) v) := by
  have hc := (FDComod.isComatrix_coeff V (Module.finBasis k V)).transpose_antipode
  let b := Module.finBasis k V
  let L : V →ₗ[k] H ⊗[k] V := (HopfAlgebra.antipode k (A := H)).rTensor V ∘ₗ
    (TensorProduct.comm k V H).toLinearMap ∘ₗ V.coact
  let A : V →ₗ[k] V := (TensorProduct.rid k V).toLinearMap ∘ₗ
    (g.comp (HopfAlgebra.antipodeAlgHom k H)).toLinearMap.lTensor V ∘ₗ V.coact
  have hL : ∀ v, orbitTensor V v = L v := orbitTensor_eq V
  suffices h : (translateFn g).toLinearMap.rTensor V ∘ₗ L = L ∘ₗ A by
    rw [hL, hL]
    exact LinearMap.congr_fun h v
  refine b.ext fun j => ?_
  have hLb : ∀ j, L (b j) = ∑ l, HopfAlgebra.antipode k (FDComod.coeff V b l j) ⊗ₜ b l :=
    fun j => by simp [L, FDComod.coact_basis V b j]
  have hA : A (b j) = ∑ l, g (HopfAlgebra.antipode k (FDComod.coeff V b l j)) • b l := by
    simp [A, FDComod.coact_basis V b j]
  have ht : ∀ l, translateFn g (HopfAlgebra.antipode k (FDComod.coeff V b l j)) =
      ∑ i, g (HopfAlgebra.antipode k (FDComod.coeff V b i j)) •
        HopfAlgebra.antipode k (FDComod.coeff V b l i) := fun l => by
    have e : Coalgebra.comul (R := k) (HopfAlgebra.antipode k (FDComod.coeff V b l j)) =
        ∑ i, HopfAlgebra.antipode k (FDComod.coeff V b i j) ⊗ₜ[k]
          HopfAlgebra.antipode k (FDComod.coeff V b l i) := hc.1 j l
    simp [translateFn, e, Algebra.smul_def, Algebra.ofId_apply]
  change (translateFn g).toLinearMap.rTensor V (L (b j)) = L (A (b j))
  rw [hLb, hA, map_sum, map_sum]
  simp only [map_smul, hLb, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, ht,
    TensorProduct.sum_tmul, Finset.smul_sum, TensorProduct.smul_tmul']
  exact Finset.sum_comm

/-- A point `g` of the group and a map of algebras `R ⟶ R'` give a morphism of the trivial local
systems, along which the constant section of `v` has the constant section of `g⁻¹ v` as inverse
image. -/
theorem exists_pullbackSection_constant {R R' : CommAlgCat.{u} (CommRingCat.of k)} (f : R ⟶ R')
    (g : H →ₐ[k] k) :
    ∃ m : trivialSystem (H := H) X R ⟶ trivialSystem X R', m.toBunHom.map = f ∧
      ∀ v : V, LocalSystemPoint.pullbackSection m V (constantSection X V R v) =
        constantSection X V R' (pointAct (g.comp (HopfAlgebra.antipodeAlgHom k H)) v) := by
  obtain ⟨m, hm⟩ := (exists_hom_iff (X := X) f
    (constantPoint g (X ⊗ (algSpec (CommRingCat.of k)).obj (op R'))) 1 (MonObj.comp_one _) 1
      (MonObj.comp_one _)).2 (by
        rw [comp_constantPoint, comp_constantPoint, MonObj.comp_one, mul_one, one_mul])
  refine ⟨m, by rw [hm], fun v => value_injective V ?_⟩
  let Y := X ⊗ (algSpec (CommRingCat.of k)).obj (op R')
  let P := trivialTorsor (H := H) Y
  have hc : m.toBunHom.torsor.hom ≫ groupCoord _ = constantPoint g P.tot * groupCoord Y := by
    rw [hm]
    exact (congrArg (· ≫ snd _ _) (mapBase_hom _ _)).trans ((lift_snd _ _).trans
      (congrArg (· * groupCoord Y) (comp_constantPoint g (fst Y _))))
  have hp : Algebra.TensorProduct.productMap (torsorFn P (constantPoint g P.tot) ⊤) (groupFn Y) =
      (groupFn Y).comp (Algebra.TensorProduct.productMap ((Algebra.ofId k H).comp g)
        (AlgHom.id k H)) :=
    Algebra.TensorProduct.ext (AlgHom.ext fun a => by
      simp [torsorFn_constantPoint, Algebra.ofId_apply]; rfl) (AlgHom.ext fun a => by simp)
  have h : ∀ a : H, pullFn m (groupFn _ a) = groupFn Y (translateFn g a) := fun a =>
    (pullFn_torsorFn m _ _).trans ((congrArg (fun u => torsorFn P u ⊤ a) hc).trans
      ((torsorFn_comul P _ _ a).trans (DFunLike.congr_fun hp _)))
  have h' : (pullFn m).toLinearMap ∘ₗ (groupFn (H := H)
      (X ⊗ (algSpec (CommRingCat.of k)).obj (op R))).toLinearMap =
        (groupFn Y).toLinearMap ∘ₗ (translateFn g).toLinearMap := LinearMap.ext h
  rw [value_pullbackSection, value_constantSection, value_constantSection,
    ← translateFn_orbitTensor]
  refine (LinearMap.rTensor_comp_apply V _ _ _).symm.trans ?_
  refine Eq.trans ?_ (LinearMap.rTensor_comp_apply V _ _ _)
  exact LinearMap.congr_fun (congrArg (LinearMap.rTensor V) h') _

/-- Over a space with a point the constant section of a nonzero vector is not zero. -/
theorem constantSection_ne_zero {R : CommAlgCat.{u} (CommRingCat.of k)}
    (y : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X ⊗ (algSpec (CommRingCat.of k)).obj (op R)) {v : V}
    (hv : v ≠ 0) : constantSection X V R v ≠ 0 := by
  intro h
  obtain ⟨ψ, hψ⟩ := exists_value_groupFn (H := H) _ y
  have h0 := (value_constantSection X V R v).symm.trans (congrArg (value V (trivialSystem X R)) h)
  have h1 := (rTensor_groupFn_orbitTensor hψ V v).symm.trans
    ((congrArg (ψ.toLinearMap.rTensor V) h0).trans (map_zero (ψ.toLinearMap.rTensor V)))
  refine hv ((TensorProduct.lid k V).symm.injective ?_)
  rw [TensorProduct.lid_symm_apply, map_zero]
  exact h1

end Constant

section Gauge

open ConnectionFamilySanity
open LaurentPolynomial (T)

variable (k : Type u) [Field k]

/-- The multiplicative group, as a space with constants `k`. -/
abbrev gmSpace : Over (Spec (CommRingCat.of k)) :=
  SchemeTorsor.ConnectionSanity.gm k ⊗ (algSpec (CommRingCat.of k)).obj (op (ground k))

/-- The functions on the trivial torsor over the multiplicative group. -/
abbrev TorsorFunctions : Type u :=
  totalSections (gmSpace k).hom (trivialTorsor (H := LaurentPolynomial k) (gmSpace k)).proj.left ⊤

/-- The inverse of the coordinate of the group, as a function on the trivial torsor. -/
def fibreInverse : TorsorFunctions k :=
  groupFn (H := LaurentPolynomial k) (gmSpace k) (T (-1))

/-- The inverse of the coordinate of the base, as a function on the trivial torsor. -/
def baseInverse : TorsorFunctions k :=
  torsorFn (H' := LaurentPolynomial k) (trivialTorsor (H := LaurentPolynomial k) (gmSpace k))
    ((trivialTorsor (gmSpace k)).proj ≫ fst _ _) ⊤ (T (-1))

/-- The inverse image along the gauge transformation by the coordinate of the multiplicative group
is not the identity: it divides the constant section of the standard character by the
coordinate. -/
theorem exists_pullbackSection_gauge :
    ∃ (m : sysGauge k ⟶ sysOne k) (s : (sysGauge k).bundleSections (character k))
      (v : character k), v ≠ 0 ∧ value _ _ s = fibreInverse k ⊗ₜ v ∧
        value _ _ (LocalSystemPoint.pullbackSection m _ s) =
          (baseInverse k * fibreInverse k) ⊗ₜ v := by
  obtain ⟨m, hm⟩ := hom_gauge k
  refine ⟨m, (⟨_, character_mem k _⟩ : equivariantSections _ _ _ _ (character k) ⊤), _,
    one_ne_zero (α := k), rfl, ?_⟩
  refine (LinearMap.rTensor_tmul _ _ _ _).trans (congrArg (· ⊗ₜ[k] _) ?_)
  refine (pullFn_torsorFn m _ _).trans (Eq.trans ?_ (torsorFn_mul _ _ (groupCoord _)
    (AssociatedBundleSanity.isGroupLikeElem_T (k := k) (-1))))
  refine congrArg (fun u => torsorFn (sysOne k).toBunPoint.torsor u ⊤ (T (-1))) ?_
  rw [hm]
  exact (congrArg (· ≫ snd _ _) (mapBase_hom _ _)).trans (lift_snd _ _)

end Gauge

section Multiplicative

open scoped MonObj
open ConnectionFamilySanity SchemeTorsor.ConnectionSanity
open LaurentPolynomial (T)

variable (k : Type u) [Field k]

/-- The unit `c` as a point of the multiplicative group. -/
def unitPoint (c : kˣ) : LaurentPolynomial k →ₐ[k] k :=
  { LaurentPolynomial.eval₂ (RingHom.id k) c with
    commutes' := fun r => LaurentPolynomial.eval₂_C (RingHom.id k) c r }

theorem pointAct_unitPoint (c : kˣ) (v : character k) :
    pointAct ((unitPoint k c).comp (HopfAlgebra.antipodeAlgHom k _)) v = (c⁻¹ : kˣ).1 • v := by
  have h : unitPoint k c (HopfAlgebra.antipode k (T 1 : LaurentPolynomial k)) = (c⁻¹ : kˣ).1 := by
    rw [LaurentPolynomial.antipode_T]
    refine (LaurentPolynomial.eval₂_T (RingHom.id k) c (-1)).trans ?_
    rw [zpow_neg_one]
  exact (TensorProduct.rid_tmul v _).trans (congrArg (· • v) h)

/-- Every unit `c` of the field gives an automorphism of the trivial local system of the
multiplicative group over the identity of the base ring, along which the inverse image of the
constant section of the standard character is `c⁻¹` times that section. -/
theorem exists_pullbackSection_units :
    ∃ (A : LocalSystemPoint
      ((Spec (CommRingCat.of (LaurentPolynomial k))).asOver (Spec (CommRingCat.of k)))
      ((Spec (CommRingCat.of (LaurentPolynomial k))).asOver (Spec (CommRingCat.of k))))
      (V : FDComod.{u, u} k (LaurentPolynomial k)) (s : A.bundleSections V), s ≠ 0 ∧
        ∀ c : kˣ, ∃ m : A ⟶ A, m.toBunHom.map = 𝟙 _ ∧
          LocalSystemPoint.pullbackSection m V s =
            algebraMap k A.toBunPoint.algebra (c⁻¹ : kˣ) • s := by
  refine ⟨trivialSystem _ (ground k), character k, constantSection _ _ _
    (AssociatedBundleSanity.lineOne (T 1) (AssociatedBundleSanity.isGroupLikeElem_T (k := k) 1)),
    constantSection_ne_zero _ _ (CartesianMonoidalCategory.lift η[gm k] (groundPoint k))
      (one_ne_zero (α := k)), fun c => ?_⟩
  obtain ⟨m, hm, h⟩ := exists_pullbackSection_constant (gm k) (character k) (𝟙 (ground k))
    (unitPoint k c)
  refine ⟨m, hm, (h _).trans ?_⟩
  rw [pointAct_unitPoint, constantSection_smul]

/-- For the trivial local system of the multiplicative group over the affine line with coordinate
`x`, the constant section `t` of the standard character restricts to the same nonzero section `s` at
every point `x = a`, and `x t` restricts to `a s`. -/
theorem exists_pullbackSection_fibres :
    ∃ (A C : LocalSystemPoint
      ((Spec (CommRingCat.of (LaurentPolynomial k))).asOver (Spec (CommRingCat.of k)))
      ((Spec (CommRingCat.of (LaurentPolynomial k))).asOver (Spec (CommRingCat.of k))))
      (V : FDComod.{u, u} k (LaurentPolynomial k)) (x : A.toBunPoint.algebra)
      (t : A.bundleSections V) (s : C.bundleSections V), IsSMulRegular A.toBunPoint.algebra x ∧
        s ≠ 0 ∧ ∀ a : k, ∃ m : A ⟶ C, LocalSystemPoint.pullbackSection m V t = s ∧
          m.toBunHom.map.hom x = algebraMap k C.toBunPoint.algebra a ∧
          LocalSystemPoint.pullbackSection m V (x • t) =
            algebraMap k C.toBunPoint.algebra a • s := by
  let R : CommAlgCat.{u} (CommRingCat.of k) := CommAlgCat.of k (Polynomial k)
  let v := AssociatedBundleSanity.lineOne (T 1)
    (AssociatedBundleSanity.isGroupLikeElem_T (k := k) 1)
  refine ⟨trivialSystem _ R, trivialSystem _ (ground k), character k, (Polynomial.X : Polynomial k),
    constantSection _ _ _ v, constantSection _ _ _ v,
    (IsSMulRegular.of_ne_zero (Polynomial.X_ne_zero (R := k)) :
      IsSMulRegular (Polynomial k) (Polynomial.X : Polynomial k)),
    constantSection_ne_zero _ _ (CartesianMonoidalCategory.lift η[gm k] (groundPoint k))
      (one_ne_zero (α := k)), fun a => ?_⟩
  obtain ⟨m, hm, h⟩ := exists_pullbackSection_constant (gm k) (character k)
    (CommAlgCat.ofHom (Polynomial.aeval a) : R ⟶ ground k) (unitPoint k 1)
  have ht : LocalSystemPoint.pullbackSection m _ (constantSection _ _ R v) =
      constantSection _ _ (ground k) v := by
    rw [h, pointAct_unitPoint, inv_one, Units.val_one, one_smul]
  have hx : m.toBunHom.map.hom (Polynomial.X : Polynomial k) = a := by
    rw [hm]
    exact Polynomial.aeval_X a
  exact ⟨m, ht, hx, (pullbackSection_smul _ m _ _).trans (by rw [ht, hx]; rfl)⟩

end Multiplicative

end ClassicalLanglands.BundleSectionsPullbackSanity

end
