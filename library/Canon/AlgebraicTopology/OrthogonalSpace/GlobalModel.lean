import Canon.AlgebraicTopology.OrthogonalSpace.LevelModel
import Canon.AlgebraicTopology.Spectrum.ChangeOfUniverse.Equivariant
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackObjObj
import Mathlib.Topology.Homotopy.Contractible

universe u

open CategoryTheory Limits HomotopicalAlgebra
open scoped Matrix
open GSpaceCat (fixedPoints)

local notation "O(" n ")" => Matrix.orthogonalGroup (Fin n) ℝ
local notation "ℒ(" n ", " k ")" => (⟨n⟩ : CoordLinearIsometryCat) ⟶ ⟨k⟩

namespace OrthogonalSpace

variable {G : Type} [Monoid G] [TopologicalSpace G] {n k : ℕ} {ρ : G →* O(n)} {σ : G →* O(k)}
/-- The `G`-space `X(V)`: the `O(n)`-space `X(ℝⁿ)` restricted along `ρ : G →* O(n)`.
See more: Schwede, Global homotopy theory, Definition 1.2.12.
Catalogue: ht-def-global-fibration. -/
def evalRep (ρ : G →* O(n)) (hρ : Continuous ρ) : OrthogonalSpace.{u} ⥤ GSpaceCat.{u} G :=
  eval n ⋙ ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ Action.res TopCat.{u} ρ)
    fun X => X.2.comp ((hρ.comp continuous_fst).prodMk continuous_snd)

/-- The structure map `X(φ) : X(V) → X(W)` of an equivariant embedding, natural in `X`.
See more: Schwede, Global homotopy theory, Definition 1.2.12.
Catalogue: ht-def-global-fibration. -/
def structureMap (hρ : Continuous ρ) (hσ : Continuous σ)
    (A : ℒ(n, k)) (hA : ∀ g, (σ g).1 * A.1 = A.1 * (ρ g).1) :
    evalRep.{u} ρ hρ ⟶ evalRep σ hσ where
  app X := ObjectProperty.homMk
    { hom := X.obj.map A
      comm := fun g => (X.obj.map_comp _ _).symm.trans
        ((congrArg X.obj.map (Subtype.ext (hA g).symm)).trans (X.obj.map_comp _ _)) }
  naturality _ _ f := ObjectProperty.hom_ext _ (Action.Hom.ext (f.hom.naturality A).symm)

variable [CategoryWithWeakEquivalences TopCat.{u}]
/-- Global fibrations: strong level fibrations `f : X → Y` such that for every compact Lie group
`G`, faithful `G`-representation `V` and equivariant embedding `φ : V → W` the map
`(f(V)^G, X(φ)^G) : X(V)^G → Y(V)^G ×_{Y(W)^G} X(W)^G` is a weak equivalence.
See more: Schwede, Global homotopy theory, Definition 1.2.12.
Catalogue: ht-def-global-fibration. -/
def globalFibrations [CategoryWithFibrations TopCat.{u}] : MorphismProperty OrthogonalSpace.{u} :=
  fun X Y f => fLevelFibrations (fun K _ _ => IsCompactLieGroup K) f ∧
    ∀ (G : Type) [Group G] [TopologicalSpace G], IsCompactLieGroup G → ∀ (n k : ℕ) (ρ : G →* O(n))
      (σ : G →* O(k)) (hρ : Continuous ρ) (hσ : Continuous σ), Function.Injective ρ →
      ∀ (A : ℒ(n, k)) (hA : ∀ g, (σ g).1 * A.1 = A.1 * (ρ g).1), weakEquivalences TopCat
        (pullback.lift
          ((fixedPoints Set.univ).map ((evalRep ρ hρ).map f))
          ((fixedPoints Set.univ).map ((structureMap hρ hσ A hA).app X))
          (f := (fixedPoints Set.univ).map ((structureMap hρ hσ A hA).app Y))
          (g := (fixedPoints Set.univ).map ((evalRep σ hσ).map f))
          (by simp only [← Functor.map_comp, NatTrans.naturality]))

/-- `X` is static: for compact Lie `G`, faithful `V` and equivariant `φ : V → W`, `X(φ)` is a
`G`-weak equivalence (`X(φ)^H` is a weak equivalence for every closed `H ≤ G`).
See more: Schwede, Global homotopy theory, Definition 1.2.12 (second paragraph, unnumbered).
Catalogue: ht-def-static-orthogonal-space. -/
def IsStatic (X : OrthogonalSpace.{u}) : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G], IsCompactLieGroup G → ∀ (n k : ℕ) (ρ : G →* O(n))
    (σ : G →* O(k)) (hρ : Continuous ρ) (hσ : Continuous σ), Function.Injective ρ → ∀ (A : ℒ(n, k))
      (hA : ∀ g, (σ g).1 * A.1 = A.1 * (ρ g).1) (H : Subgroup G), IsClosed (H : Set G) →
        weakEquivalences TopCat ((fixedPoints (H : Set G)).map ((structureMap hρ hσ A hA).app X))

/-- `X` is positively static: as for static, but only for faithful representations `V ≠ 0`.
See more: Schwede, Global homotopy theory, Definition 1.2.22.
Catalogue: ht-def-positively-static-orthogonal-space. -/
def IsPositivelyStatic (X : OrthogonalSpace.{u}) : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G], IsCompactLieGroup G → ∀ (n k : ℕ) (ρ : G →* O(n))
    (σ : G →* O(k)) (hρ : Continuous ρ) (hσ : Continuous σ), Function.Injective ρ → 0 < n →
    ∀ (A : ℒ(n, k))
      (hA : ∀ g, (σ g).1 * A.1 = A.1 * (ρ g).1) (H : Subgroup G), IsClosed (H : Set G) →
        weakEquivalences TopCat ((fixedPoints (H : Set G)).map ((structureMap hρ hσ A hA).app X))

/-- Positive cofibrations: flat cofibrations `f` with `f(0) : A(0) → B(0)` a homeomorphism.
See more: Schwede, Global homotopy theory, Definition 1.2.22.
Catalogue: ht-def-positive-cofibration-of-orthogonal-spaces. -/
def positiveCofibrations [CategoryWithFibrations TopCat.{u}]
    [∀ m : ℤ, (restrict.{u} (atMost m)).IsRightAdjoint]
    [∀ m : ℕ, HasPushouts (GSpaceCat.{u} O(m))] : MorphismProperty OrthogonalSpace.{u} :=
  fun _ _ f => fCofibrations (fun _ _ _ => True) f ∧ IsIso (f.hom.app ⟨0⟩)

end OrthogonalSpace

namespace HomotopicalAlgebra

section MappingCylinder

variable {C : Type*} [Category C] (T : C ⥤ TopCat.{u} ⥤ C)
  (e : T.flip.obj (TopCat.of PUnit.{u + 1}) ≅ 𝟭 C) {A B : C} (j : A ⟶ B)

variable [HasPushouts C]

/-- The mapping cylinder `Z(j) = (A × [0, 1]) ∪_{A × 1} B` of `j : A → B`, for the tensoring `T`.
See more: Schwede, Global homotopy theory, Construction 1.2.15.
Catalogue: ht-con-mapping-cylinder-factorization-and-the-set-z-j. -/
noncomputable abbrev mappingCylinder : C :=
  pushout (e.inv.app A ≫ (T.obj A).map (TopCat.ofHom (ContinuousMap.const PUnit.{u + 1}
    (ULift.up.{u} (1 : unitInterval))))) j

/-- The front mapping cylinder inclusion `c(j) : A → Z(j)`, `a ↦ (a, 0)`.
See more: Schwede, Global homotopy theory, Construction 1.2.15.
Catalogue: ht-con-mapping-cylinder-factorization-and-the-set-z-j. -/
noncomputable def mappingCylinderι : A ⟶ mappingCylinder T e j :=
  e.inv.app A ≫ (T.obj A).map (TopCat.ofHom (ContinuousMap.const PUnit.{u + 1}
    (ULift.up.{u} (0 : unitInterval)))) ≫ pushout.inl _ _

/-- The projection `r(j) : Z(j) → B`, `(a, t) ↦ j(a)`, `b ↦ b`; `j = c(j) ≫ r(j)`.
See more: Schwede, Global homotopy theory, Construction 1.2.15.
Catalogue: ht-con-mapping-cylinder-factorization-and-the-set-z-j. -/
noncomputable def mappingCylinderπ : mappingCylinder T e j ⟶ B :=
  pushout.desc ((T.obj A).map (TopCat.ofHom (ContinuousMap.const (ULift.{u} unitInterval)
    PUnit.unit)) ≫ e.hom.app A ≫ j) (𝟙 B) (by
      have h : (T.obj A).map (TopCat.ofHom (ContinuousMap.const PUnit.{u + 1}
        (ULift.up (1 : unitInterval))) ≫ TopCat.ofHom (ContinuousMap.const
          (ULift.{u} unitInterval) PUnit.unit)) = 𝟙 _ := (T.obj A).map_id _
      rw [Category.assoc, ← Functor.map_comp_assoc, h, Category.id_comp,
        Iso.inv_hom_id_app_assoc, Category.comp_id])

/-- `Z(j)`: the pushout products `c(j) □ i_k : A × Dᵏ ∪ Z(j) × ∂Dᵏ → Z(j) × Dᵏ`, `k ≥ 0`.
See more: Schwede, Global homotopy theory, Construction 1.2.15.
Catalogue: ht-con-mapping-cylinder-factorization-and-the-set-z-j. -/
noncomputable def mappingCylinderPushoutProducts : MorphismProperty C :=
  MorphismProperty.ofHoms fun k : ℕ => (Functor.PushoutObjObj.ofHasPushout T
    (mappingCylinderι T e j) (TopCat.diskBoundaryInclusion.{u} k)).ι

end MappingCylinder

end HomotopicalAlgebra

namespace OrthogonalSpace

variable {G : Type} [Monoid G] [TopologicalSpace G] {n k : ℕ} {ρ : G →* O(n)} {σ : G →* O(k)}

/-- The tensoring `(X ⊗ A)(V) = X(V) × A` of orthogonal spaces with spaces, with structure maps
`X(φ) × A`, functorial in `X` and in the space `A`.
See more: Schwede, Global homotopy theory, p. 41, unnumbered (introduced before Proposition 1.2.20).
Catalogue: ht-con-the-set-k-detecting-homotopy-cartesian-squares-for-global-fi. -/
def tensor : OrthogonalSpace.{u} ⥤ TopCat.{u} ⥤ OrthogonalSpace.{u} where
  obj X :=
    { obj A := ⟨
        { obj V := TopCat.of (X.obj.obj V × A)
          map φ := TopCat.ofHom ((X.obj.map φ).hom.prodMap (ContinuousMap.id A))
          map_id V := TopCat.ext fun p =>
            Prod.ext (ConcreteCategory.congr_hom (X.obj.map_id V) p.1) rfl
          map_comp φ ψ := TopCat.ext fun p =>
            Prod.ext (ConcreteCategory.congr_hom (X.obj.map_comp φ ψ) p.1) rfl },
        fun a b => ((X.2 a b).comp (continuous_fst.prodMk (continuous_fst.comp
          continuous_snd))).prodMk (continuous_snd.comp continuous_snd)⟩
      map g := ObjectProperty.homMk
        { app _ := TopCat.ofHom ((ContinuousMap.id _).prodMap g.hom)
          naturality := fun _ _ _ => rfl }
      map_id _ := rfl
      map_comp _ _ := rfl }
  map f :=
    { app A := ObjectProperty.homMk
        { app V := TopCat.ofHom ((f.hom.app V).hom.prodMap (ContinuousMap.id A))
          naturality := fun _ _ φ => TopCat.ext fun p =>
            Prod.ext (ConcreteCategory.congr_hom (f.hom.naturality φ) p.1) rfl }
      naturality := fun _ _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The unit isomorphism `X ⊗ * ≅ X`, `(x, *) ↦ x`, of the tensoring of orthogonal spaces.
See more: Schwede, Global homotopy theory, p. 41, unnumbered (introduced before Proposition 1.2.20).
Catalogue: ht-con-the-set-k-detecting-homotopy-cartesian-squares-for-global-fi. -/
def tensorUnitIso : tensor.{u}.flip.obj (TopCat.of PUnit.{u + 1}) ≅ 𝟭 _ where
  hom :=
    { app _ := ObjectProperty.homMk
        { app _ := TopCat.ofHom ⟨Prod.fst, continuous_fst⟩
          naturality := fun _ _ _ => rfl }
      naturality := fun _ _ _ => rfl }
  inv :=
    { app _ := ObjectProperty.homMk
        { app _ := TopCat.ofHom ⟨fun x => (x, PUnit.unit), continuous_id.prodMk continuous_const⟩
          naturality := fun _ _ _ => rfl }
      naturality := fun _ _ _ => rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- `ρ_φ : L_{G,W} → L_{G,V}` for an equivariant `φ : V → W` (`ρ_{G,V,W}` for `φ = i_{V,W}`): the
morphism between objects corepresenting `X(V)^G` and `X(W)^G` that corepresents `X(φ)^G`.
See more: Schwede, Global homotopy theory, p. 41, unnumbered (introduced before Proposition 1.2.20).
Catalogue: ht-con-restriction-morphism-g-v-w. -/
def restrictionMorphism (hρ : Continuous ρ) (hσ : Continuous σ) (A : ℒ(n, k))
    (hA : ∀ g, (σ g).1 * A.1 = A.1 * (ρ g).1) {LV LW : OrthogonalSpace.{u}}
    (eV : (evalRep ρ hρ ⋙ fixedPoints Set.univ ⋙ forget TopCat).CorepresentableBy LV)
    (eW : (evalRep σ hσ ⋙ fixedPoints Set.univ ⋙ forget TopCat).CorepresentableBy LW) :
    LW ⟶ LV :=
  eW.homEquiv.symm ((fixedPoints Set.univ ⋙ forget TopCat).map
    ((structureMap hρ hσ A hA).app LV) (eV.homEquiv (𝟙 LV)))

/-- `K`: the union of the sets `Z(ρ_φ)` over compact Lie `G`, faithful `V` and equivariant
embeddings `φ : V → W`, for the tensoring `(X ⊗ A)(V) = X(V) × A` of orthogonal spaces.
See more: Schwede, Global homotopy theory, p. 41, unnumbered (introduced before Proposition 1.2.20).
Catalogue: ht-con-the-set-k-detecting-homotopy-cartesian-squares-for-global-fi. -/
noncomputable def globalTestMaps [HasPushouts OrthogonalSpace.{u}]
    [∀ (G : Type) [Group G] [TopologicalSpace G] (n : ℕ) (ρ : G →* O(n)) (hρ : Continuous ρ),
      (evalRep.{u} ρ hρ ⋙ fixedPoints Set.univ ⋙ forget TopCat).IsCorepresentable] :
    MorphismProperty OrthogonalSpace.{u} := fun _ _ f =>
  ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (n k : ℕ) (ρ : G →* O(n)) (σ : G →* O(k))
    (hρ : Continuous ρ) (hσ : Continuous σ) (A : ℒ(n, k))
    (hA : ∀ g, (σ g).1 * A.1 = A.1 * (ρ g).1), IsCompactLieGroup G ∧ Function.Injective ρ ∧
      mappingCylinderPushoutProducts tensor tensorUnitIso (restrictionMorphism hρ hσ A hA
        (Functor.corepresentableBy _) (Functor.corepresentableBy _)) f

/-- A complete `K`-universe `U_K` in coordinates: an exhaustion of a complete `K`-universe `𝒰`
(`CoordinateFree.GUniverse` with `IsComplete`) by stages `ℝ^{d_0} → ℝ^{d_1} → ⋯`, each a
`K`-representation embedded equivariantly and isometrically in `𝒰`, compatibly with the steps.
See more: Schwede, Global homotopy theory, Definition 1.1.12.
See more: Schwede, Global homotopy theory, Construction 1.2.25.
Catalogue: ht-def-g-universe.
Catalogue: ht-con-cofree-orthogonal-space-functor. -/
structure CompleteUniverse {K : Type} [Group K] [TopologicalSpace K] {𝕌 : Type*}
    [NormedAddCommGroup 𝕌] [InnerProductSpace ℝ 𝕌] (𝒰 : CoordinateFree.GUniverse K 𝕌) where
  /-- The universe `𝒰` is complete. -/
  isComplete : 𝒰.IsComplete
  /-- The dimension `d_m` of the `m`th stage. -/
  dim : ℕ → ℕ
  /-- The `K`-representation on the `m`th stage. -/
  rep (m : ℕ) : K →* O(dim m)
  continuous_rep (m : ℕ) : Continuous (rep m)
  /-- The equivariant embedding of the `m`th stage into the next. -/
  step (m : ℕ) : ℒ(dim m, dim (m + 1))
  step_comm (m : ℕ) (g : K) : (rep (m + 1) g).1 * (step m).1 = (step m).1 * (rep m g).1
  /-- The isometric inclusion of the `m`th stage into `𝒰`. -/
  incl (m : ℕ) : EuclideanSpace ℝ (Fin (dim m)) →ₗᵢ[ℝ] 𝕌
  incl_rep (m : ℕ) (g : K) (x : EuclideanSpace ℝ (Fin (dim m))) :
    incl m (Matrix.toEuclideanLin (rep m g).1 x) = 𝒰.act g (incl m x)
  incl_step (m : ℕ) (x : EuclideanSpace ℝ (Fin (dim m))) :
    incl (m + 1) (Matrix.toEuclideanLin (step m).1 x) = incl m x
  /-- The stages exhaust `𝒰`. -/
  exhaustive (u : 𝕌) : ∃ m x, incl m x = u

variable {K : Type} [Group K] [TopologicalSpace K] [HasColimitsOfShape ℕ (GSpaceCat.{u} K)]
  {𝕌 : Type*} [NormedAddCommGroup 𝕌] [InnerProductSpace ℝ 𝕌] {𝒰 : CoordinateFree.GUniverse K 𝕌}

/-- The underlying `K`-space `Y(U_K) = colim_m Y(ℝ^{d_m})` of an orthogonal space `Y`.
See more: Schwede, Global homotopy theory, Construction 1.2.25.
Catalogue: ht-con-cofree-orthogonal-space-functor. -/
noncomputable def CompleteUniverse.underlying (U : CompleteUniverse 𝒰) :
    OrthogonalSpace.{u} ⥤ GSpaceCat.{u} K :=
  (Functor.ofSequence fun m => structureMap (U.continuous_rep m) (U.continuous_rep (m + 1))
    (U.step m) (U.step_comm m)).flip ⋙ colim

/-- The cofree functor `R_K : KT → spc`, right adjoint to `Y ↦ Y(U_K)`, so that
`R_K(A)(V) ≅ map_K(L(V, U_K), A)`; for `K` trivial it is `R`.
See more: Schwede, Global homotopy theory, Construction 1.2.25.
Catalogue: ht-con-cofree-orthogonal-space-functor. -/
noncomputable def cofreeFunctor (U : CompleteUniverse 𝒰) [U.underlying.IsLeftAdjoint] :
    GSpaceCat.{u} K ⥤ OrthogonalSpace.{u} :=
  U.underlying.rightAdjoint

end OrthogonalSpace

/-- A `K`-space `A` is cofree relative to a universal free `K`-space `E` (free: `E^H = ∅` for
closed `H ≠ 1`; cofibrant: every `K`-map `E → B` lifts through every `q : A' → B` with each `q^H`
a weak equivalence and a fibration; contractible): `const : A → map(E, A)` is a `K`-weak
equivalence, i.e. `A^H → map(E, A)^H = map_H(E, A)` is one for each closed `H ≤ K`.
See more: Schwede, Global homotopy theory, p. 49, prose (before Proposition 1.2.31).
Catalogue: ht-def-cofree-k-space. -/
def GSpaceCat.IsCofree [CategoryWithWeakEquivalences TopCat.{u}]
    [CategoryWithFibrations TopCat.{u}] {K : Type} [Group K] [TopologicalSpace K]
    (E : GSpaceCat.{u} K)
    (_hfree : ∀ H : Subgroup K, IsClosed (H : Set K) → H ≠ ⊥ →
      IsEmpty ((GSpaceCat.fixedPoints (H : Set K)).obj E))
    (_hcof : ∀ ⦃A' B : GSpaceCat.{u} K⦄ (q : A' ⟶ B), (∀ H : Subgroup K, IsClosed (H : Set K) →
      weakEquivalences TopCat ((GSpaceCat.fixedPoints (H : Set K)).map q) ∧
        fibrations TopCat ((GSpaceCat.fixedPoints (H : Set K)).map q)) →
      ∀ f : E ⟶ B, ∃ l : E ⟶ A', l ≫ q = f)
    [ContractibleSpace E.obj.V] (A : GSpaceCat.{u} K) : Prop :=
  ∀ H : Subgroup K, IsClosed (H : Set K) → weakEquivalences TopCat (TopCat.ofHom
    (X := (GSpaceCat.fixedPoints (H : Set K)).obj A)
    (Y := {f : C(E.obj.V, A.obj.V) // ∀ h ∈ H, f.comp (E.obj.ρ h).hom = (A.obj.ρ h).hom.comp f})
    ⟨fun x => ⟨ContinuousMap.const _ x.1, fun h hh => ContinuousMap.ext fun _ => (x.2 h hh).symm⟩,
      (ContinuousMap.continuous_const'.comp continuous_subtype_val).subtype_mk _⟩)
