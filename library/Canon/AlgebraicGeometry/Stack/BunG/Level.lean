import Canon.AlgebraicGeometry.Stack.BunG.BruhatTits
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Stalk

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj

namespace AlgebraicGeometry

variable {X S : Scheme.{u}}

/-- A parahoric (Bruhat–Tits) model over the curve `X` of a group `G` over the function field
`F = κ(η)`: a smooth affine group scheme `𝒢 → X` with generic fibre `G`, all of whose geometric
fibres are connected, reductive over a nonempty open `U` (geometric fibres have split reductive
models), and of parahoric type at every point of `X ∖ U` (`IsParahoric`, the Bruhat–Tits condition
on the localisation `𝒢 ×_X Spec 𝒪_{X,x}`, supplied by the caller).
See more: lafforgue-v-chtoucas, §12.1, p. 147-148, prose, citing §5.1.9 and 4.6 of [BT84].
Catalogue: nt-con-parahoric-group-scheme-bruhat-tits. -/
structure ParahoricModel (X : Scheme.{u}) [IrreducibleSpace X]
    (G : Over (Spec (X.residueField (genericPoint X)))) [GrpObj G]
    (IsParahoric : ∀ (x : X) (H : Over (Spec (X.presheaf.stalk x))) [GrpObj H], Prop) where
  /-- The group scheme `𝒢 → X`. -/
  grp : Grp (Over X)
  smooth : Smooth grp.X.hom
  isAffineHom : IsAffineHom grp.X.hom
  /-- The open `U ⊆ X` over which `𝒢` is reductive. -/
  reductiveLocus : X.Opens
  reductiveLocus_nonempty : (reductiveLocus : Set X).Nonempty
  reductive : ∀ x ∈ reductiveLocus, Nonempty (SplitReductiveModel (geometricFibre grp.X x))
  parahoric : ∀ x ∉ reductiveLocus, IsParahoric x ((Over.pullback (X.fromSpecStalk x)).obj grp.X)
  connected : ∀ x : X, ConnectedSpace (geometricFibre grp.X x).left
  /-- The identification `𝒢_η ≅ G` of the generic fibre. -/
  genericIso : (Over.pullback (X.fromSpecResidueField (genericPoint X))).obj grp.X ≅ G
  isMonHom_genericIso : IsMonHom genericIso.hom

/-- `Bun_{𝒢,N}`: a point `(T, P)` of `Bun_𝒢` with a trivialisation of `P` on `N ×_S T`, i.e. a
section of `P → X ×_S T` over the closed subscheme `N ×_S T`.
See more: lafforgue-v-chtoucas, p. 149, prose.
Catalogue: nt-def-moduli-stack-of-g-bundles-bun-g-with-level-structure. -/
structure Bun.WithLevel (p : X ⟶ S) (𝒢 : Over X) [GrpObj 𝒢] (N : X.IdealSheafData) where
  /-- The underlying point `(T, P)` of `Bun_𝒢`. -/
  toBun : Bun p 𝒢
  /-- The trivialisation of `P` on `N ×_S T`. -/
  triv : Over.mk N.subschemeι ⊗ (Over.pullback p).obj toBun.base ⟶ toBun.torsor.tot
  triv_proj : triv ≫ toBun.torsor.proj = snd _ _

/-- Morphisms of `Bun_{𝒢,N}`: morphisms of `Bun_𝒢` carrying the trivialisations to each other.
See more: lafforgue-v-chtoucas, p. 149, prose.
Catalogue: nt-def-moduli-stack-of-g-bundles-bun-g-with-level-structure. -/
instance (p : X ⟶ S) (𝒢 : Over X) [GrpObj 𝒢] (N : X.IdealSheafData) :
    Category (Bun.WithLevel p 𝒢 N) where
  Hom a b := {f : a.toBun ⟶ b.toBun // a.triv ≫ Bun.Hom.tot f =
    (_ ◁ (Over.pullback p).map (Bun.Hom.base f)) ≫ b.triv}
  id a := ⟨𝟙 a.toBun, by
    change a.triv ≫ 𝟙 _ = (_ ◁ (Over.pullback p).map (𝟙 _)) ≫ a.triv
    simp only [Category.comp_id, CategoryTheory.Functor.map_id, whiskerLeft_id,
      Category.id_comp]⟩
  comp {a b c} f g := ⟨f.1 ≫ g.1, by
    change a.triv ≫ (Bun.Hom.tot f.1 ≫ Bun.Hom.tot g.1) =
      (_ ◁ (Over.pullback p).map (Bun.Hom.base f.1 ≫ Bun.Hom.base g.1)) ≫ c.triv
    rw [Functor.map_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc, ← g.2,
      reassoc_of% f.2]⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

/-- The preimage `(χ_*)⁻¹ Z ⊆ Bun_𝒢` of a family `Z ⊆ Bun_{𝒢'}` under pushforward along
`χ : 𝒢 → 𝒢'`: the `(T, P)` with some `(T', Q) ∈ Z`, an isomorphism `T ≅ T'` and a `χ`-equivariant
map `P → Q` over it (so that `χ_* P ≅ Q`).
See more: lafforgue-v-chtoucas, p. 149, prose.
Catalogue: nt-con-finite-type-truncations-bun-g-via-the-adjoint-group. -/
def Bun.comapPush (p : X ⟶ S) {𝒢 𝒢' : Over X} [GrpObj 𝒢] [GrpObj 𝒢'] (χ : 𝒢 ⟶ 𝒢')
    (Z : Set (Bun p 𝒢')) : Set (Bun p 𝒢) :=
  {a | ∃ b ∈ Z, ∃ (e : a.base ≅ b.base) (f : a.torsor.tot ⟶ b.torsor.tot),
    f ≫ b.torsor.proj = a.torsor.proj ≫ (Over.pullback p).map e.hom ∧
      ModObj.smul (M := 𝒢) (X := a.torsor.tot) ≫ f =
        (χ ⊗ₘ f) ≫ ModObj.smul (M := 𝒢') (X := b.torsor.tot)}

/-- `Bun_𝒢^{≤µ}`: for `ad : 𝒢 → 𝒢^ad`, an embedding `ρ : 𝒢^ad → ℋ = SL(V)` (Lemme 12.1 applied to
`G^ad`) and `Z = Bun^{0,≤µ}_{GL_r}` (the Harder–Narasimhan truncation, read through `SL(V)`), the
preimage under `ad_*` of `Bun_{𝒢^ad}^{≤µ} = (ρ_*)⁻¹ Z`.
See more: lafforgue-v-chtoucas, p. 149, prose.
Catalogue: nt-con-finite-type-truncations-bun-g-via-the-adjoint-group. -/
def Bun.adjointTruncation (p : X ⟶ S) {𝒢 𝒢ad ℋ : Over X} [GrpObj 𝒢] [GrpObj 𝒢ad] [GrpObj ℋ]
    (ad : 𝒢 ⟶ 𝒢ad) (ρ : 𝒢ad ⟶ ℋ) (Z : Set (Bun p ℋ)) : Set (Bun p 𝒢) :=
  Bun.comapPush p ad (Bun.comapPush p ρ Z)

/-- `X̌ = X ∖ (N ∪ v)`, for a level `N` and a place `v` of `X`: the complement of the support of
`N` and of the closure of `v`.
See more: lafforgue-v-chtoucas, §6.3, unnumbered, p. 77.
Catalogue: nt-not-notation-x-for-x-minus-the-level-and-the-fixed-place. -/
def Scheme.IdealSheafData.levelPlaceCompl (N : X.IdealSheafData) (v : X) : X.Opens :=
  (N.support ⊔ TopologicalSpace.Closeds.closure {v}).compl

end AlgebraicGeometry
