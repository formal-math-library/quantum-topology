import Canon.AlgebraicGeometry.RanSpace.Basic
import Mathlib.CategoryTheory.Comma.Presheaf.Basic
import Mathlib.CategoryTheory.Subfunctor.Image
import Mathlib.RingTheory.PowerSeries.Basic

universe w v v' u' u₁ u₂ v₁ v₂ u
open CategoryTheory Limits Opposite MonoidalCategory
noncomputable section

/-- `C_Z = Γ(Z, f^* 𝒮)`, the sections over `f : Z → Y` of a sheaf of categories `𝒮` over `Y`
(a pseudofunctor on affines over `Y`): the pseudo-limit of `𝒮(S, f ∘ z)` over `z ∈ Z(S)`. For
`Y = Ran`: `C_Ran = C_{𝟙}`, and `C_x` is `C_Z` for `Z = S` mapping by `x`.
See more: GLC II (Kac–Moody localization and the FLE), §0.4.6, p. 13.
Catalogue: rt-not-sheaf-categories-notation-factorization-category. -/
abbrev CategoryTheory.Pseudofunctor.SectionsOver {C : Type u₁} [Category.{v} C]
    {Y Z : Cᵒᵖ ⥤ Type v}
    (𝒮 : Pseudofunctor (LocallyDiscrete (CostructuredArrow yoneda Y)ᵒᵖ) Cat.{v', u'})
    (f : Z ⟶ Y) : Type _ :=
  𝒮.PresheafLimit ((overEquivPresheafCostructuredArrow Y).functor.obj (Over.mk f))

namespace AlgebraicGeometry.Prestack

open AffineScheme

variable {X B : Scheme.{u}}

/-- The *disjoint locus* `(Ran × Ran)_disj ⊆ Ran X × Ran X`, the open subpresheaf of pairs
`(x, y)` such that for all `a ∈ x` and `b ∈ y`, the image of the induced map
`(a, b) : S → X ×_B X` misses the diagonal.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence, p. 46,
prose, unnumbered.
See more: GLC II (Kac–Moody localization and the FLE), B.1.5(ii), p. 257.
Catalogue: rt-def-disjoint-locus-product-ran-spaces. -/
def ranDisj (p : X ⟶ B) : Subfunctor (ran p ⊗ ran p) where
  obj _ := {q | ∀ a ∈ q.1.1, ∀ b ∈ q.2.1, Disjoint
    (Set.range (pullback.lift a.1 b.1 (a.2.trans b.2.symm))) (Set.range (pullback.diagonal p))}
  map g q hq := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    refine Disjoint.mono_left ?_ (hq a ha b hb)
    rintro _ ⟨s, rfl⟩
    have e : forgetToScheme.map (reduction.map g.unop.left) ≫
        pullback.lift a.1 b.1 (a.2.trans b.2.symm) =
          pullback.lift ((redPointsOver p).map g a).1 ((redPointsOver p).map g b).1
            ((((redPointsOver p).map g a).2).trans (((redPointsOver p).map g b).2).symm) :=
      pullback.hom_ext
        ((Category.assoc _ _ _).trans ((congrArg _ (pullback.lift_fst _ _ _)).trans
          (pullback.lift_fst _ _ _).symm))
        ((Category.assoc _ _ _).trans ((congrArg _ (pullback.lift_snd _ _ _)).trans
          (pullback.lift_snd _ _ _).symm))
    exact ⟨_, (Scheme.Hom.comp_apply _ _ _).symm.trans (congrArg (fun φ => φ s) e)⟩

/-- The *disjoint locus* `(Ran × Ran × Ran)_disj ⊆ Ran X³` of pairwise disjoint triples.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence, p. 46,
prose, unnumbered.
See more: GLC II (Kac–Moody localization and the FLE), B.1.5(ii), p. 257.
Catalogue: rt-def-disjoint-locus-product-ran-spaces. -/
def ranDisjTriple (p : X ⟶ B) : Subfunctor (ran p ⊗ ran p ⊗ ran p) where
  obj S := {q | (q.1, q.2.1) ∈ (ranDisj p).obj S ∧ (q.1, q.2.2) ∈ (ranDisj p).obj S ∧
    (q.2.1, q.2.2) ∈ (ranDisj p).obj S}
  map g _ hq := ⟨(ranDisj p).map g hq.1, (ranDisj p).map g hq.2.1, (ranDisj p).map g hq.2.2⟩

variable {Z : (AffineOver B)ᵒᵖ ⥤ Type u}

/-- The *union map* `union : Ran × Z^⊆ → Z^⊆`, `(x, (z, x')) ↦ (z, x ∪ x')`, for `π : Z → Ran`
and `Z^⊆ = Z ×_{Ran} Ran^⊆` (pairs `(z, x')` with `π z ⊆ x'`).
See more: GLC II (Kac–Moody localization and the FLE), B.2.3, p. 258.
Catalogue: rt-con-union-map-disjoint-locus-z. -/
def ranUnionSubset (p : X ⟶ B) (π : Z ⟶ ran p) :
    ran p ⊗ ((ranSubset p).preimage (π ▷ ran p)).toFunctor ⟶
      ((ranSubset p).preimage (π ▷ ran p)).toFunctor where
  app S := TypeCat.ofHom fun q => ⟨(q.2.1.1, (ranUnion p).app S (q.1, q.2.1.2)),
    fun _ h => Or.inr (q.2.2 h)⟩
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ =>
    Subtype.ext (Prod.ext (by exact rfl) (Subtype.ext (by exact (Set.image_union _ _ _).symm)))

/-- The *disjoint locus* `(Ran × Z^⊆)_disj ⊆ Ran × Z^⊆`: the preimage of `(Ran × Ran)_disj` under
`id × pr_big : Ran × Z^⊆ → Ran × Ran`, `(x, (z, x')) ↦ (x, x')`.
See more: GLC II (Kac–Moody localization and the FLE), B.2.3, p. 258.
Catalogue: rt-con-union-map-disjoint-locus-z. -/
def ranDisjSubset (p : X ⟶ B) (π : Z ⟶ ran p) :
    Subfunctor (ran p ⊗ ((ranSubset p).preimage (π ▷ ran p)).toFunctor) :=
  (ranDisj p).preimage
    (ran p ◁ (((ranSubset p).preimage (π ▷ ran p)).ι ≫ CartesianMonoidalCategory.snd _ _))

/-- *Crystalline objects* of a crystal of categories `𝒮 ∈ CrystCat(Y) = ShvCat(Y_dR)` (a
pseudofunctor on affines over `Y_dR`) restricted along `f : Z → Y`:
`C_Z = Γ(Z_dR, (f_dR)^* 𝒮)`; for `f = 𝟙` these are the crystalline objects of `𝒮`.
See more: GLC II (Kac–Moody localization and the FLE), §B.8.17, p. 274.
Catalogue: rt-not-crystal-categories. -/
abbrev CrystallineSections {Y Z : AffineScheme.{u}ᵒᵖ ⥤ Type u}
    (𝒮 : Pseudofunctor (LocallyDiscrete (CostructuredArrow yoneda ((deRham (Type u)).obj Y))ᵒᵖ)
      Cat.{v', u'}) (f : Z ⟶ Y) : Type _ :=
  𝒮.SectionsOver ((deRham (Type u)).map f)

end AlgebraicGeometry.Prestack
namespace AlgebraicGeometry.Scheme

/-- The *jet scheme* `JX` of a `k`-scheme `π : X → Spec k`, by its points:
`JX(R) = Hom_k(Spec R⟦t⟧, X)`, functorial in the `k`-algebra `R` by `R⟦t⟧ → R'⟦t⟧`.
See more: Frenkel, Langlands correspondence for loop groups, §3.4.2, p. 84, prose, unnumbered.
Catalogue: rt-con-jet-scheme. -/
def jetScheme {k : Type u} [CommRing k] {X : Scheme.{u}} (π : X ⟶ Spec (.of k)) :
    CommAlgCat.{u} k ⥤ Type u where
  obj R := {f : Spec (.of (PowerSeries R)) ⟶ X //
    f ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k (PowerSeries R)))}
  map φ := TypeCat.ofHom fun f =>
    ⟨Spec.map (CommRingCat.ofHom (PowerSeries.mapAlgHom φ.hom : _ →+* _)) ≫ f.1, by
      rw [Category.assoc, f.2, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
        AlgHom.comp_algebraMap]⟩
  map_id R := ConcreteCategory.hom_ext _ _ fun f => Subtype.ext <|
    (congrArg (fun g => Spec.map (CommRingCat.ofHom g) ≫ f.1)
      (RingHom.ext fun g => PowerSeries.ext fun n => by
        simp only [CommAlgCat.hom_id, RingHom.coe_coe, PowerSeries.mapAlgHom_apply,
          AlgHom.id_toRingHom, PowerSeries.map_id, id_eq, RingHom.id_apply] :
        _ = RingHom.id _)).trans
      (by rw [CommRingCat.ofHom_id, Spec.map_id, Category.id_comp] : _ = f.1)
  map_comp φ ψ := ConcreteCategory.hom_ext _ _ fun f => Subtype.ext <|
    (congrArg (fun g => Spec.map (CommRingCat.ofHom g) ≫ f.1)
      (RingHom.ext fun g => PowerSeries.ext fun n => by
        simp only [CommAlgCat.hom_comp, RingHom.coe_coe, PowerSeries.mapAlgHom_apply,
          PowerSeries.coeff_map, AlgHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
          RingHom.coe_comp] :
        _ = (PowerSeries.mapAlgHom ψ.hom).toRingHom.comp
          (PowerSeries.mapAlgHom φ.hom).toRingHom)).trans
      (by rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc] :
        _ = Spec.map (CommRingCat.ofHom (PowerSeries.mapAlgHom ψ.hom).toRingHom) ≫
          Spec.map (CommRingCat.ofHom (PowerSeries.mapAlgHom φ.hom).toRingHom) ≫ f.1)

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry

/-- The affine singular-support data of a quasi-smooth `Z` with `IndCoh(Z) = 𝒞` and
`Sing(Z) = Sing`, all fixed by `Z`: affine opens `U ⊆ Z`, the open embeddings
`Sing(U) ≃ Sing(Z)_U ⊆ Sing(Z)`, `j_U^{IndCoh,*} : 𝒞 → IndCoh(U)` and the affine `SingSupp` on
each `U` (Def. 4.1.4), agreeing at common points for ANY two affine opens `U, V`
(`SingSupp(F|_U)` and `SingSupp(F|_V)` contain the same points of `Sing(Z)_{U ∩ V}`, Cor. 4.5.7).
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §4.5.11, p. 39.
Catalogue: rt-def-singular-support-indcoh-y-non-affine-quasi-smooth-z. -/
structure SingularSupportData (𝒞 : Type u₁) [Category.{v₁} 𝒞] (Sing : Type w) where
  /-- The affine opens `U` of `Z`. -/
  Aff : Type w
  /-- The points of `Sing(U)`. -/
  SingLocal : Aff → Type w
  /-- `Sing(U) ≃ Sing(Z)_U ⊆ Sing(Z)`. -/
  incl (U : Aff) : SingLocal U → Sing
  incl_injective (U : Aff) : Function.Injective (incl U)
  /-- `IndCoh(U)`. -/
  localCat : Aff → Cat.{v₁, u₁}
  /-- `j_U^{IndCoh,*}`. -/
  restrict (U : Aff) : 𝒞 ⥤ localCat U
  /-- `SingSupp` on the affine `U`. -/
  singSuppLocal (U : Aff) : localCat U → Set (SingLocal U)
  /-- The affine singular supports agree at common points of any two affine opens (affine
  `SingSupp` commutes with restriction to `U ∩ V`). -/
  singSuppLocal_compat (F : 𝒞) (U V : Aff) (x : SingLocal U) (y : SingLocal V)
    (h : incl U x = incl V y) :
    x ∈ singSuppLocal U ((restrict U).obj F) ↔ y ∈ singSuppLocal V ((restrict V).obj F)

/-- An affine cover `{U_α}` of `Z` for the data `D`: a family of affine opens whose
`Sing(U_α)` jointly cover `Sing(Z)`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §4.5.11, p. 39.
Catalogue: rt-def-singular-support-indcoh-y-non-affine-quasi-smooth-z. -/
structure SingularSupportAtlas {𝒞 : Type u₁} [Category.{v₁} 𝒞] {Sing : Type w}
    (D : SingularSupportData 𝒞 Sing) where
  /-- The index set of the affine cover `{U_α}`. -/
  ι : Type w
  /-- The affine open `U_α`. -/
  chart : ι → D.Aff
  covers (s : Sing) : ∃ α x, D.incl (chart α) x = s

namespace SingularSupportAtlas

variable {𝒞 : Type u₁} [Category.{v₁} 𝒞] {Sing : Type w} {D : SingularSupportData 𝒞 Sing}

/-- `SingSupp(F) ⊆ Sing(Z)`, glued: `SingSupp(F) ∩ Sing(Z)_{U_α} = SingSupp(F|_{U_α})`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §4.5.11, p. 39.
Catalogue: rt-def-singular-support-indcoh-y-non-affine-quasi-smooth-z. -/
def singSupp (A : SingularSupportAtlas D) (F : 𝒞) : Set Sing :=
  ⋃ α, D.incl (A.chart α) '' D.singSuppLocal (A.chart α) ((D.restrict (A.chart α)).obj F)

/-- `IndCoh_Y(Z)` for `Y ⊆ Sing(Z)`: `F|_{U_α} ∈ IndCoh_{Y_{U_α}}(U_α)` for every `α`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §4.5.11, p. 39.
Catalogue: rt-def-singular-support-indcoh-y-non-affine-quasi-smooth-z. -/
def indCohWithSupport (A : SingularSupportAtlas D) (Y : Set Sing) : ObjectProperty 𝒞 :=
  fun F => ∀ α, D.singSuppLocal (A.chart α) ((D.restrict (A.chart α)).obj F) ⊆
    D.incl (A.chart α) ⁻¹' Y

end SingularSupportAtlas

/-- `QCoh(LSǦ)^restr`: the objects `F` set-theoretically supported on `R = LS^restr`, i.e. whose
fibres `i_σ F` vanish at every point `σ ∉ R`; `ι_spec` is its `ObjectProperty.ι`, `(ι_spec)_R`
the `Functor.rightAdjoint` of that.
See more: GLC I (Construction of the functor), §2.3.5, p. 20.
Catalogue: rt-con-restricted-support-subcategory-qcoh-restr-inclusion. -/
def fibreSupportedOn {𝒬 : Type u₁} [Category.{v₁} 𝒬] {P : Type w} {𝒱 : P → Type u₂}
    [∀ σ, Category.{v₂} (𝒱 σ)] (fib : ∀ σ, 𝒬 ⥤ 𝒱 σ) (R : Set P) : ObjectProperty 𝒬 :=
  fun F => ∀ σ ∉ R, IsZero ((fib σ).obj F)

end AlgebraicGeometry
