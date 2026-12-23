/-
Fibre products with an object of a stack can be constructed locally on the test scheme.
-/
import Canon.Lemmas.AlgebraicGeometry.RepresentableLocal.Local
import Canon.Lemmas.ClassicalLanglands.BunG.StackAtlas.FibreProduct
import Canon.Lemmas.ClassicalLanglands.BunG.StackAtlas.Sheaf
import Mathlib.AlgebraicGeometry.AffineScheme

/-!
# Fibre products are tested on affine schemes, Zariski locally

For an object `x` of a stack for a topology finer than the Zariski topology the morphism given by
`x` is representable by schemes with a property local at the target as soon as the fibre products
exist over an open cover of every affine test scheme.
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry Opposite

namespace CategoryTheory.Functor

open IsFiberedInGroupoids

variable {B : Scheme.{u}} {𝒳 : Type w} [Category.{u} 𝒳] {p : 𝒳 ⥤ Over B}
  [p.IsFiberedInGroupoids] {J : GrothendieckTopology (Over B)}
  {P : MorphismProperty Scheme.{u}} [IsZariskiLocalAtTarget P]

/-- If the presheaf of a fibre product is representable with the property `P` over the members of
an open cover of the test scheme, then the product exists with `P`. -/
theorem exists_product_of_representableBy_openCover (hp : p.IsStackInGroupoids J)
    (hJ : Scheme.zariskiTopology.over B ≤ J) {x t : 𝒳} (𝒰 : (p.obj t).left.OpenCover)
    [Small.{u} 𝒰.I₀]
    (h : ∀ i, ∃ W : Over (𝒰.X i), P W.hom ∧
      Nonempty (((Over.map (𝒰.f i)).op ⋙ homPresheaf p x t).RepresentableBy W)) :
    ∃ (c : 𝒳) (φ : c ⟶ x) (ψ : c ⟶ t),
      Nonempty (IsLimit (BinaryFan.mk φ ψ)) ∧ P (p.map ψ).left := by
  choose W hW e using h
  obtain ⟨V, ⟨eV⟩, hV⟩ := RepresentableLocal.exists_representableBy_of_openCover
    (homPresheaf p x t) (isSheaf_homPresheaf hp hJ x t) 𝒰 W (fun i => (e i).some) P hW
  exact exists_product_of_representableBy eV hV

/-- If products of `x` with the restrictions of `t` to the members of an open cover exist with
the property `P`, then the product of `x` and `t` exists with `P`. -/
theorem exists_product_of_openCover (hp : p.IsStackInGroupoids J)
    (hJ : Scheme.zariskiTopology.over B ≤ J) {x t : 𝒳} (𝒰 : (p.obj t).left.OpenCover)
    [Small.{u} 𝒰.I₀]
    (h : ∀ i, ∃ (c : 𝒳) (φ : c ⟶ x) (ψ : c ⟶ baseRestrict p t (Over.mk (𝒰.f i))),
      Nonempty (IsLimit (BinaryFan.mk φ ψ)) ∧ P (p.map ψ).left) :
    ∃ (c : 𝒳) (φ : c ⟶ x) (ψ : c ⟶ t),
      Nonempty (IsLimit (BinaryFan.mk φ ψ)) ∧ P (p.map ψ).left := by
  refine exists_product_of_representableBy_openCover hp hJ 𝒰 fun i => ?_
  obtain ⟨c, φ, ψ, ⟨hc⟩, hψ⟩ := h i
  exact ⟨_, (P.cancel_right_of_respectsIso _ _).2 hψ,
    nonempty_representableBy_of_isLimit (baseRestrictMap p t (Over.mk (𝒰.f i)))
      (@asIso _ _ _ _ (pullBase p t (Over.mk (𝒰.f i))).left _)
      (map_baseRestrictMap_left t (Over.mk (𝒰.f i))).symm hc⟩

/-- **Affine test schemes suffice**: if the products with all objects over affine schemes exist
with `P`, then the morphism given by `x` is representable with `P`. -/
theorem isSchematicAt_of_isAffine (hp : p.IsStackInGroupoids J)
    (hJ : Scheme.zariskiTopology.over B ≤ J) {x : 𝒳}
    (h : ∀ t : 𝒳, IsAffine (p.obj t).left → ∃ (c : 𝒳) (φ : c ⟶ x) (ψ : c ⟶ t),
      Nonempty (IsLimit (BinaryFan.mk φ ψ)) ∧ P (p.map ψ).left) :
    p.IsSchematicAt P x := fun t =>
  exists_product_of_openCover hp hJ (p.obj t).left.affineCover fun i => h _ <| by
    have : IsAffine ((Over.map (p.obj t).hom).obj
        (Over.mk ((p.obj t).left.affineCover.f i))).left :=
      inferInstanceAs (IsAffine ((p.obj t).left.affineCover.X i))
    exact .of_isIso (pullBase p t (Over.mk ((p.obj t).left.affineCover.f i))).left

end CategoryTheory.Functor
