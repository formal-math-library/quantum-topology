import Canon.Lemmas.ClassicalLanglands.LocalSystemCohomology.ChartComplex
import Canon.Lemmas.ClassicalLanglands.LocalSystemCohomology.TrivialBundle
import Canon.Lemmas.LanglandsSpectral.LS.DeRhamChartCohomology
import Canon.Lemmas.LanglandsStatement.LocalSystems.DeRham.ResidueEquiv

/-!
# The trivial bundle on two charts

Over two affine charts and their overlap the sections of the bundle associated with the trivial
representation are the functions and its one-forms are the differentials, compatibly with
restrictions and derivatives.  So the first hypercohomology of the covariant derivative is the
middle cohomology of the de Rham complex of the charts, and with a residue its dimension is twice
that of the functions on the overlap modulo those of the charts.

## Main definitions

* `AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst.functionsEquiv`,
  `AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst.differentialsEquiv`.

## Main results

* `LanglandsSpectral.finrank_hypercohomology_one`.
* `AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst.covariantDerivative_functionsEquiv`.
* `AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst.finrank_hypercohomology_one`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
  AlgebraicGeometry AlgebraicGeometry.Scheme.diagonalNeighbourhood TensorProduct
  KaehlerDifferential Module
open ClassicalLanglands hiding associatedBundle
open DeRhamPairing

namespace LanglandsSpectral

variable {K : Type u} {B₀ B₁ B : Type*} [CommRing K] [CommRing B₀] [CommRing B₁] [CommRing B]
  [Algebra K B₀] [Algebra K B₁] [Algebra K B] [Algebra B₀ B] [Algebra B₁ B] [IsScalarTower K B₀ B]
  [IsScalarTower K B₁ B] {X : Scheme.{u}} {E M : TopCat.Sheaf (ModuleCat.{u} K) X.toTopCat}
  (φ : E ⟶ M) {U₀ U₁ : X.Opens} {t : Bˣ} {ρ : Ω[B⁄K] →ₗ[K] K}

/-- **The first hypercohomology of a map of sheaves that is the differential of functions on two
charts** with a residue, if only the constants are functions on both. -/
theorem finrank_hypercohomology_one (hK : IsField K) (hU₀ : IsAffineOpen U₀)
    (hU₁ : IsAffineOpen U₁) (hcover : ∀ x : X, x ∈ U₀ ∨ x ∈ U₁)
    (hsep : ∀ U V : X.Opens, IsAffineOpen U → IsAffineOpen V → IsAffineOpen (U ⊓ V))
    (hE : SplitsOnAffines (𝟙 X) (TwoChart.underlying E))
    (hM : SplitsOnAffines (𝟙 X) (TwoChart.underlying M))
    (hplus : CochainComplex.IsStrictlyGE
      (HomologicalComplex.double φ (show (ComplexShape.up ℤ).Rel 0 1 from rfl)) 0)
    (a₀ : B₀ ≃ₗ[K] E.obj.obj (op U₀)) (a₁ : B₁ ≃ₗ[K] E.obj.obj (op U₁))
    (a : B ≃ₗ[K] E.obj.obj (op (U₀ ⊓ U₁))) (e₀ : Ω[B₀⁄K] ≃ₗ[K] M.obj.obj (op U₀))
    (e₁ : Ω[B₁⁄K] ≃ₗ[K] M.obj.obj (op U₁)) (e : Ω[B⁄K] ≃ₗ[K] M.obj.obj (op (U₀ ⊓ U₁)))
    (ha₀ : ∀ b, E.obj.map (homOfLE (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).op (a₀ b) = a (algebraMap B₀ B b))
    (ha₁ : ∀ b, E.obj.map (homOfLE (inf_le_right : U₀ ⊓ U₁ ≤ U₁)).op (a₁ b) = a (algebraMap B₁ B b))
    (he₀ : ∀ w, M.obj.map (homOfLE (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).op (e₀ w) = e (map K K B₀ B w))
    (he₁ : ∀ w, M.obj.map (homOfLE (inf_le_right : U₀ ⊓ U₁ ≤ U₁)).op (e₁ w) = e (map K K B₁ B w))
    (h₀ : ∀ b, φ.hom.app (op U₀) (a₀ b) = e₀ (D K B₀ b))
    (h₁ : ∀ b, φ.hom.app (op U₁) (a₁ b) = e₁ (D K B₁ b))
    (h : ∀ b, φ.hom.app (op (U₀ ⊓ U₁)) (a b) = e (D K B b))
    (hρ : IsResidue (IsScalarTower.toAlgHom K B₀ B).range (IsScalarTower.toAlgHom K B₁ B).range
      (LinearMap.range ((map K K B₀ B).restrictScalars K))
      (LinearMap.range ((map K K B₁ B).restrictScalars K)) t (D K B) ρ)
    (hi₀ : Function.Injective (map K K B₀ B)) (hi₁ : Function.Injective (map K K B₁ B))
    {t₀ : B₀} {t₁ : B₁} [IsLocalization.Away t₀ B] [IsLocalization.Away t₁ B]
    (ht₀ : (t : B) = algebraMap B₀ B t₀) (ht₁ : ((t⁻¹ : Bˣ) : B) = algebraMap B₁ B t₁)
    (hc : ∀ b₀ b₁, algebraMap B₀ B b₀ = algebraMap B₁ B b₁ →
      ∃ r, algebraMap K B₀ r = b₀ ∧ algebraMap K B₁ r = b₁) :
    finrank K (doubleHypercohomology φ hplus 1) =
      2 * finrank K (B ⧸ LinearMap.range (functionDiff K B₀ B₁ B)) := by
  obtain ⟨f⟩ := nonempty_hypercohomology_one_equiv_chart φ hU₀ hU₁ hcover hsep hE hM hplus
  let i := a.prodCongr (e₀.prodCongr e₁)
  have hfirst : ∀ x, i ((functionDiff K B₀ B₁ B).prod (chartDifferential K B₀ B₁) x) =
      chartFirst φ U₀ U₁ (a₀.prodCongr a₁ x) := fun x => by
    refine Prod.ext ?_ (Prod.ext (h₀ x.1).symm (h₁ x.2).symm)
    refine Eq.trans ?_ (chartDiff_apply U₀ U₁ E (a₀ x.1) (a₁ x.2)).symm
    rw [ha₀, ha₁, ← map_sub]
    exact congrArg a (sub_eq_add_neg _ _).symm
  have hsecond : ∀ v, chartSecond φ U₀ U₁ (i v) =
      e ((D K B).toLinearMap.coprod (-formDiff K B₀ B₁ B) v) := fun v => by
    have h' : chartDiff U₀ U₁ M (e₀ v.2.1, e₁ v.2.2) = e (formDiff K B₀ B₁ B v.2) := by
      rw [chartDiff_apply, he₀, he₁, ← map_sub]
      exact congrArg e (sub_eq_add_neg _ _)
    exact (congrArg₂ (· + ·) (h v.1) ((congrArg Neg.neg h').trans (map_neg e _).symm)).trans
      (map_add e _ _).symm
  obtain ⟨g⟩ := nonempty_middle_equiv_of_conj (a₀.prodCongr a₁) i hfirst fun v => by
    rw [hsecond, e.map_eq_zero_iff]
  rw [(f.trans g.symm).finrank_eq]
  obtain ⟨F, rfl⟩ : ∃ F : Field K, F.toCommRing = ‹CommRing K› := ⟨hK.toField, rfl⟩
  exact hρ.finrank_chartCohomology hi₀ hi₁ ht₀ ht₁ hc

end LanglandsSpectral

namespace AlgebraicGeometry.Scheme.Modules

variable {A : CommRingCat.{u}} {Y : Scheme.{u}} (f : Y ⟶ Spec A)

/-- An identification of the sections over an open that is linear over the functions is linear over
the constants. -/
def constantsEquiv {M : Y.Modules} {W : Y.Opens} [Algebra A Γ(Y, W)]
    (hA : ∀ r, algebraMap A Γ(Y, W) r = Y.presheaf.map (homOfLE le_top).op (globalScalars f r))
    {N : Type u} [AddCommGroup N] [Module Γ(Y, W) N] [Module A N] [IsScalarTower A Γ(Y, W) N]
    (e : N ≃ₗ[Γ(Y, W)] Γ(M, W)) : N ≃ₗ[A] ((toConstantScalars f).obj M).obj.obj (op W) where
  toFun n := e n
  invFun s := e.symm s
  left_inv := e.left_inv
  right_inv := e.right_inv
  map_add' := e.map_add
  map_smul' r n := by
    refine Eq.trans ?_ (sectionOfConstants_smul f r (M := M) (U := W) (e n)).symm
    rw [← hA]
    exact (congrArg e (algebraMap_smul _ r n).symm).trans (e.map_smul _ n)

variable {f}

/-- Functions on two opens that cover the scheme and agree on their intersection are constants, if
the global functions are. -/
theorem exists_globalScalars_eq (hf : Function.Surjective (globalScalars f)) {U₀ U₁ : Y.Opens}
    (hcover : ∀ y : Y, y ∈ U₀ ∨ y ∈ U₁) {a : Γ(Y, U₀)} {b : Γ(Y, U₁)}
    (hab : Y.presheaf.map (homOfLE (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).op a =
      Y.presheaf.map (homOfLE (inf_le_right : U₀ ⊓ U₁ ≤ U₁)).op b) :
    ∃ r, Y.presheaf.map (homOfLE (le_top : U₀ ≤ ⊤)).op (globalScalars f r) = a ∧
      Y.presheaf.map (homOfLE (le_top : U₁ ≤ ⊤)).op (globalScalars f r) = b := by
  obtain ⟨s, hs⟩ := exists_glue_of_cover (M := SheafOfModules.unit Y.ringCatSheaf) hcover a b hab
  obtain ⟨r, rfl⟩ := hf s
  exact ⟨r, hs⟩

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X S : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) (X ⊗ S)}
  {A : CommRingCat.{u}} (sA : S.left ⟶ Spec A)

section Open

variable {W W' : (X ⊗ S).left.Opens} [Algebra A Γ((X ⊗ S).left, W)]
  [Algebra A Γ((X ⊗ S).left, W')]
  (hA : ∀ r, algebraMap A Γ((X ⊗ S).left, W) r = (X ⊗ S).left.presheaf.map (homOfLE le_top).op
    (Scheme.Modules.globalScalars ((CartesianMonoidalCategory.snd X S).left ≫ sA) r))
  (hA' : ∀ r, algebraMap A Γ((X ⊗ S).left, W') r = (X ⊗ S).left.presheaf.map (homOfLE le_top).op
    (Scheme.Modules.globalScalars ((CartesianMonoidalCategory.snd X S).left ≫ sA) r))

variable (P) in
/-- The functions on an open as sections of the trivial bundle. -/
def functionsEquiv : Γ((X ⊗ S).left, W) ≃ₗ[A]
    ((scalars sA).obj (P.associatedBundle (FDComod.unitObj k H))).obj.obj (op W) :=
  Scheme.Modules.constantsEquiv _ hA (LinearEquiv.ofBijective
    (LinearMap.toSpanSingleton _ _ (P.oneSection W)) (P.bijective_smul_oneSection W))

omit [IsSeparated X.hom] in
/-- The restriction of a function, as a section of the trivial bundle. -/
theorem functionsEquiv_map (h : W' ≤ W) (b : Γ((X ⊗ S).left, W)) :
    ((scalars sA).obj (P.associatedBundle (FDComod.unitObj k H))).obj.map (homOfLE h).op
        (functionsEquiv P sA hA b) =
      functionsEquiv P sA hA' ((X ⊗ S).left.presheaf.map (homOfLE h).op b) :=
  ((P.associatedBundle (FDComod.unitObj k H)).map_smul (homOfLE h) b _).trans
    (congrArg (_ • ·) (P.map_oneSection h))

variable {θ : Ω[Γ((X ⊗ S).left, W)⁄A] →+ Γ((firstOver X ⊗ S).left, (firstFst X ▷ S).left ⁻¹ᵁ W)}
  {θ' : Ω[Γ((X ⊗ S).left, W')⁄A] →+ Γ((firstOver X ⊗ S).left, (firstFst X ▷ S).left ⁻¹ᵁ W')}
  (hθ : IsFormsMap θ) (hθ' : IsFormsMap θ')

variable (P) in
/-- The differentials on an open as one-forms with values in the trivial bundle. -/
def differentialsEquiv : Ω[Γ((X ⊗ S).left, W)⁄A] ≃ₗ[A]
    (oneForms P sA (FDComod.unitObj k H)).obj.obj (op W) :=
  (Scheme.Modules.constantsEquiv _ hA hθ.exists_equiv.choose).trans
    (((sheafToPresheaf _ _).mapIso (formsIso P sA (FDComod.unitObj k H))).app (op W)).toLinearEquiv

/-- The restriction of a differential, as a one-form with values in the trivial bundle. -/
theorem differentialsEquiv_map (h : W' ≤ W) [Algebra Γ((X ⊗ S).left, W) Γ((X ⊗ S).left, W')]
    [IsScalarTower A Γ((X ⊗ S).left, W) Γ((X ⊗ S).left, W')]
    (hres : ∀ a, algebraMap Γ((X ⊗ S).left, W) Γ((X ⊗ S).left, W') a =
      (X ⊗ S).left.presheaf.map (homOfLE h).op a) (ω : Ω[Γ((X ⊗ S).left, W)⁄A]) :
    (oneForms P sA (FDComod.unitObj k H)).obj.map (homOfLE h).op (differentialsEquiv P sA hA hθ ω) =
      differentialsEquiv P sA hA' hθ'
        (KaehlerDifferential.map A A Γ((X ⊗ S).left, W) Γ((X ⊗ S).left, W') ω) := by
  have h₁ : (formsModule P (FDComod.unitObj k H)).presheaf.map (homOfLE h).op
      (hθ.exists_equiv.choose ω) = hθ'.exists_equiv.choose
        (KaehlerDifferential.map A A Γ((X ⊗ S).left, W) Γ((X ⊗ S).left, W') ω) := by
    refine formValue_injective (FDComod.unitObj k H) W' ?_
    rw [formValue_map, hθ.exists_equiv.choose_spec.1, hθ'.exists_equiv.choose_spec.1,
      hθ.map_res h hres hθ', Scheme.Modules.map_smul, map_oneSection]
  refine Eq.trans ?_ (congrArg (((sheafToPresheaf _ _).mapIso
    (formsIso P sA (FDComod.unitObj k H))).app (op W')).toLinearEquiv h₁)
  exact (ConcreteCategory.congr_hom ((formsIso P sA (FDComod.unitObj k H)).hom.hom.naturality
    (homOfLE h).op) _).symm

/-- **The covariant derivative of a function is its differential.** -/
theorem covariantDerivative_functionsEquiv (c : P.ConnectionAlongFst) (b : Γ((X ⊗ S).left, W)) :
    (c.covariantDerivative sA (FDComod.unitObj k H)).hom.app (op W) (functionsEquiv P sA hA b) =
      differentialsEquiv P sA hA hθ (D A _ b) := by
  have h : c.derivative sA (FDComod.unitObj k H) ≫ (formsIso P sA (FDComod.unitObj k H)).hom =
      c.covariantDerivative sA (FDComod.unitObj k H) := by
    rw [derivative, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← h]
  exact (congrArg (((sheafToPresheaf _ _).mapIso (formsIso P sA (FDComod.unitObj k H))).app
    (op W)).toLinearEquiv (hθ.exists_equiv.choose_spec.2 c sA b)).symm

end Open

variable (c : P.ConnectionAlongFst) {U₀ U₁ : (X ⊗ S).left.Opens}
  [Algebra A Γ((X ⊗ S).left, U₀)] [Algebra A Γ((X ⊗ S).left, U₁)]
  [Algebra A Γ((X ⊗ S).left, U₀ ⊓ U₁)]
  [Algebra Γ((X ⊗ S).left, U₀) Γ((X ⊗ S).left, U₀ ⊓ U₁)]
  [Algebra Γ((X ⊗ S).left, U₁) Γ((X ⊗ S).left, U₀ ⊓ U₁)]
  [IsScalarTower A Γ((X ⊗ S).left, U₀) Γ((X ⊗ S).left, U₀ ⊓ U₁)]
  [IsScalarTower A Γ((X ⊗ S).left, U₁) Γ((X ⊗ S).left, U₀ ⊓ U₁)]

/-- **The first hypercohomology of the trivial bundle on two charts with a residue**, if the global
functions are the constants. -/
theorem finrank_hypercohomology_one [(X ⊗ S).left.IsSeparated] (hA : IsField A)
    (hsA : Function.Surjective
      (Scheme.Modules.globalScalars ((CartesianMonoidalCategory.snd X S).left ≫ sA)))
    (hA₀ : ∀ r, algebraMap A Γ((X ⊗ S).left, U₀) r = (X ⊗ S).left.presheaf.map (homOfLE le_top).op
      (Scheme.Modules.globalScalars ((CartesianMonoidalCategory.snd X S).left ≫ sA) r))
    (hA₁ : ∀ r, algebraMap A Γ((X ⊗ S).left, U₁) r = (X ⊗ S).left.presheaf.map (homOfLE le_top).op
      (Scheme.Modules.globalScalars ((CartesianMonoidalCategory.snd X S).left ≫ sA) r))
    (hA₂ : ∀ r, algebraMap A Γ((X ⊗ S).left, U₀ ⊓ U₁) r =
      (X ⊗ S).left.presheaf.map (homOfLE le_top).op
        (Scheme.Modules.globalScalars ((CartesianMonoidalCategory.snd X S).left ≫ sA) r))
    (hres₀ : ∀ a, algebraMap Γ((X ⊗ S).left, U₀) Γ((X ⊗ S).left, U₀ ⊓ U₁) a =
      (X ⊗ S).left.presheaf.map (homOfLE inf_le_left).op a)
    (hres₁ : ∀ a, algebraMap Γ((X ⊗ S).left, U₁) Γ((X ⊗ S).left, U₀ ⊓ U₁) a =
      (X ⊗ S).left.presheaf.map (homOfLE inf_le_right).op a)
    {θ₀ : Ω[Γ((X ⊗ S).left, U₀)⁄A] →+ Γ((firstOver X ⊗ S).left, (firstFst X ▷ S).left ⁻¹ᵁ U₀)}
    {θ₁ : Ω[Γ((X ⊗ S).left, U₁)⁄A] →+ Γ((firstOver X ⊗ S).left, (firstFst X ▷ S).left ⁻¹ᵁ U₁)}
    {θ : Ω[Γ((X ⊗ S).left, U₀ ⊓ U₁)⁄A] →+
      Γ((firstOver X ⊗ S).left, (firstFst X ▷ S).left ⁻¹ᵁ (U₀ ⊓ U₁))}
    (hθ₀ : IsFormsMap θ₀) (hθ₁ : IsFormsMap θ₁) (hθ : IsFormsMap θ)
    {v : Γ((X ⊗ S).left, U₀ ⊓ U₁)ˣ} {ρ : Ω[Γ((X ⊗ S).left, U₀ ⊓ U₁)⁄A] →ₗ[A] A}
    (hρ : IsResidue (IsScalarTower.toAlgHom A Γ((X ⊗ S).left, U₀) Γ((X ⊗ S).left, U₀ ⊓ U₁)).range
      (IsScalarTower.toAlgHom A Γ((X ⊗ S).left, U₁) Γ((X ⊗ S).left, U₀ ⊓ U₁)).range
      (LinearMap.range ((KaehlerDifferential.map A A Γ((X ⊗ S).left, U₀)
        Γ((X ⊗ S).left, U₀ ⊓ U₁)).restrictScalars A))
      (LinearMap.range ((KaehlerDifferential.map A A Γ((X ⊗ S).left, U₁)
        Γ((X ⊗ S).left, U₀ ⊓ U₁)).restrictScalars A)) v (D A Γ((X ⊗ S).left, U₀ ⊓ U₁)) ρ)
    (hgood : HasFormFrames P (FDComod.unitObj k H)) (hU₀ : IsAffineOpen U₀)
    (hU₁ : IsAffineOpen U₁) (hcover : ∀ y, y ∈ U₀ ∨ y ∈ U₁)
    (hinj₀ : Function.Injective
      (KaehlerDifferential.map A A Γ((X ⊗ S).left, U₀) Γ((X ⊗ S).left, U₀ ⊓ U₁)))
    (hinj₁ : Function.Injective
      (KaehlerDifferential.map A A Γ((X ⊗ S).left, U₁) Γ((X ⊗ S).left, U₀ ⊓ U₁)))
    {t₀ : Γ((X ⊗ S).left, U₀)} {t₁ : Γ((X ⊗ S).left, U₁)}
    [IsLocalization.Away t₀ Γ((X ⊗ S).left, U₀ ⊓ U₁)]
    [IsLocalization.Away t₁ Γ((X ⊗ S).left, U₀ ⊓ U₁)]
    (hv₀ : (v : Γ((X ⊗ S).left, U₀ ⊓ U₁)) = algebraMap _ _ t₀)
    (hv₁ : ((v⁻¹ : Γ((X ⊗ S).left, U₀ ⊓ U₁)ˣ) : Γ((X ⊗ S).left, U₀ ⊓ U₁)) = algebraMap _ _ t₁)
    (hplus : CochainComplex.IsStrictlyGE (HomologicalComplex.double
      (c.covariantDerivative sA (FDComod.unitObj k H))
      (show (ComplexShape.up ℤ).Rel 0 1 from rfl)) 0) :
    finrank A (LanglandsSpectral.doubleHypercohomology
        (c.covariantDerivative sA (FDComod.unitObj k H)) hplus 1) =
      2 * finrank A (Γ((X ⊗ S).left, U₀ ⊓ U₁) ⧸ LinearMap.range
        (functionDiff A Γ((X ⊗ S).left, U₀) Γ((X ⊗ S).left, U₁) Γ((X ⊗ S).left, U₀ ⊓ U₁))) := by
  have hs := LanglandsSpectral.splitsOnAffines_deRhamTerms hgood sA
  refine LanglandsSpectral.finrank_hypercohomology_one
    (c.covariantDerivative sA (FDComod.unitObj k H)) hA hU₀ hU₁ hcover
    (fun _ _ h h' => h.inf h') hs.1 hs.2 hplus
    (functionsEquiv P sA hA₀) (functionsEquiv P sA hA₁) (functionsEquiv P sA hA₂)
    (differentialsEquiv P sA hA₀ hθ₀) (differentialsEquiv P sA hA₁ hθ₁)
    (differentialsEquiv P sA hA₂ hθ) (fun b => ?_) (fun b => ?_)
    (differentialsEquiv_map sA hA₀ hA₂ hθ₀ hθ inf_le_left hres₀)
    (differentialsEquiv_map sA hA₁ hA₂ hθ₁ hθ inf_le_right hres₁)
    (covariantDerivative_functionsEquiv sA hA₀ hθ₀ c)
    (covariantDerivative_functionsEquiv sA hA₁ hθ₁ c)
    (covariantDerivative_functionsEquiv sA hA₂ hθ c) hρ hinj₀ hinj₁ hv₀ hv₁ fun b₀ b₁ h => ?_
  · rw [functionsEquiv_map sA hA₀ hA₂, hres₀]
  · rw [functionsEquiv_map sA hA₁ hA₂, hres₁]
  · simp only [hA₀, hA₁]
    exact Scheme.Modules.exists_globalScalars_eq hsA hcover
      ((hres₀ _).symm.trans (h.trans (hres₁ _)))

end AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst

end
