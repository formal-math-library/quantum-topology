/-
Fibre products with an object of a stack, tested on affine schemes.
-/
import Canon.Lemmas.AlgebraicGeometry.RepresentableLocal.AffineTest
import Canon.Lemmas.ClassicalLanglands.BunG.StackAtlas.Local

/-!
# Products tested on affine schemes

A pair of maps to `x` and `t` that is universal among the pairs from objects over affine schemes
gives the fibre product of `x` and `t` over the part of the base of `t` it lies over.  So the
product exists as soon as such pairs exist locally on the base of `t`.
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry Opposite

namespace CategoryTheory.Functor

open IsFiberedInGroupoids

variable {B : Scheme.{u}} {𝒳 : Type w} [Category.{u} 𝒳] {p : 𝒳 ⥤ Over B}
  {J : GrothendieckTopology (Over B)}

/-- A pair universal among pairs from objects over affine schemes whose maps to the base of `t`
factor through `j` represents the presheaf of the fibre product over the source of `j`. -/
theorem nonempty_representableBy_of_affineTest (hp : p.IsStackInGroupoids J)
    (hJ : Scheme.zariskiTopology.over B ≤ J) {x t c : 𝒳} (φ : c ⟶ x) (ψ : c ⟶ t)
    {U : Scheme.{u}} (j : U ⟶ (p.obj t).left) [Mono j] (q : (p.obj c).left ⟶ U)
    (hq : q ≫ j = (p.map ψ).left)
    (h : ∀ (z : 𝒳) (f : z ⟶ x) (g : z ⟶ t), IsAffine (p.obj z).left →
      (∃ r, r ≫ j = (p.map g).left) → ∃! χ : z ⟶ c, χ ≫ φ = f ∧ χ ≫ ψ = g) :
    have := hp.toIsFiberedInGroupoids
    Nonempty (((Over.map j).op ⋙ homPresheaf p x t).RepresentableBy (Over.mk q)) := by
  have := hp.toIsFiberedInGroupoids
  let Y₀ : Over (p.obj t).left := (Over.map j).obj (Over.mk q)
  let n : c ⟶ baseRestrict p t Y₀ := toPull ψ Y₀ (𝟙 _) ((Category.id_comp _).trans hq)
  have : IsIso n := isIso_toPull ψ Y₀ (𝟙 _) ((Category.id_comp _).trans hq)
  have hn : (p.map n).left ≫ (pullBase p t Y₀).left = 𝟙 _ := map_toPull_left _ _ _ _
  have hnψ : CategoryTheory.inv n ≫ ψ = baseRestrictMap p t Y₀ :=
    (IsIso.inv_comp_eq n).2 (toPull_baseRestrictMap _ _ _ _).symm
  refine RepresentableLocal.representableBy_of_affine
    ((Over.map j).op_comp_isSheaf_of_types (Scheme.zariskiTopology.over U)
      (Scheme.zariskiTopology.over (p.obj t).left)
      ⟨_, (isSheaf_iff_isSheaf_of_type _ _).mpr (isSheaf_homPresheaf hp hJ x t)⟩)
    (CategoryTheory.inv n ≫ φ : baseRestrict p t Y₀ ⟶ x) fun Y hY => ?_
  let Y' : Over (p.obj t).left := (Over.map j).obj Y
  have hz : IsAffine (p.obj (baseRestrict p t Y')).left := by
    have : IsAffine ((Over.map (p.obj t).hom).obj Y').left := hY
    exact .of_isIso (pullBase p t Y').left
  have hu (f : baseRestrict p t Y' ⟶ x) :
      ∃! χ : baseRestrict p t Y' ⟶ c, χ ≫ φ = f ∧ χ ≫ ψ = baseRestrictMap p t Y' :=
    h _ f _ hz ⟨(pullBase p t Y').left ≫ Y.hom,
      (Category.assoc _ _ _).trans (map_baseRestrictMap_left t Y').symm⟩
  refine ⟨fun g g' e => ?_, fun s => ?_⟩
  · have hψ (g : Y ⟶ Over.mk q) :
        (trans t ((Over.map j).map g) ≫ CategoryTheory.inv n) ≫ ψ = baseRestrictMap p t Y' := by
      rw [Category.assoc, hnψ, trans_baseRestrictMap]
    have he : trans t ((Over.map j).map g) ≫ CategoryTheory.inv n ≫ φ =
        trans t ((Over.map j).map g') ≫ CategoryTheory.inv n ≫ φ := e
    have : trans t ((Over.map j).map g) = trans t ((Over.map j).map g') :=
      (cancel_mono (CategoryTheory.inv n)).1 ((hu _).unique ⟨(Category.assoc _ _ _).trans he, hψ g⟩
        ⟨Category.assoc _ _ _, hψ g'⟩)
    refine Over.OverMorphism.ext ((cancel_epi (pullBase p t Y').left).1 ?_)
    have e₁ := map_trans_left t ((Over.map j).map g)
    rw [this, map_trans_left] at e₁
    exact e₁.symm
  · obtain ⟨χ, ⟨hφ, hψ⟩, -⟩ := hu s
    let g : Y ⟶ Over.mk q :=
      Over.homMk (CategoryTheory.inv (pullBase p t Y').left ≫ (p.map χ).left) (by
        rw [← cancel_mono j, Category.assoc, Category.assoc]
        change CategoryTheory.inv (pullBase p t Y').left ≫ (p.map χ).left ≫ q ≫ j = Y.hom ≫ j
        rw [hq, ← Over.comp_left, ← Functor.map_comp, hψ, map_baseRestrictMap_left, IsIso.inv_hom_id_assoc]
        rfl)
    refine ⟨g, ?_⟩
    have hg : χ ≫ n = trans t ((Over.map j).map g) := by
      refine pull_hom_ext ?_ (by rw [Category.assoc, toPull_baseRestrictMap, hψ, trans_baseRestrictMap])
      rw [map_trans_left, Functor.map_comp, Over.comp_left, Category.assoc, hn, Category.comp_id]
      exact (IsIso.hom_inv_id_assoc _ _).symm
    change trans t ((Over.map j).map g) ≫ CategoryTheory.inv n ≫ φ = s
    rw [← hg, Category.assoc, IsIso.hom_inv_id_assoc, hφ]

/-- The product of `x` and `t` exists with a property `P` local at the target if over the members
of an open cover of the base of `t` there are pairs universal for affine test schemes with `P`. -/
theorem exists_product_of_affineTest {P : MorphismProperty Scheme.{u}} [IsZariskiLocalAtTarget P]
    (hp : p.IsStackInGroupoids J) (hJ : Scheme.zariskiTopology.over B ≤ J) {x t : 𝒳}
    (𝒰 : (p.obj t).left.OpenCover) [Small.{u} 𝒰.I₀]
    (h : ∀ i, ∃ (c : 𝒳) (φ : c ⟶ x) (ψ : c ⟶ t) (q : (p.obj c).left ⟶ 𝒰.X i),
      q ≫ 𝒰.f i = (p.map ψ).left ∧ P q ∧
        ∀ (z : 𝒳) (f : z ⟶ x) (g : z ⟶ t), IsAffine (p.obj z).left →
          (∃ r, r ≫ 𝒰.f i = (p.map g).left) → ∃! χ : z ⟶ c, χ ≫ φ = f ∧ χ ≫ ψ = g) :
    ∃ (c : 𝒳) (φ : c ⟶ x) (ψ : c ⟶ t),
      Nonempty (IsLimit (BinaryFan.mk φ ψ)) ∧ P (p.map ψ).left := by
  have := hp.toIsFiberedInGroupoids
  refine exists_product_of_representableBy_openCover hp hJ 𝒰 fun i => ?_
  obtain ⟨c, φ, ψ, q, hq, hP, hu⟩ := h i
  exact ⟨Over.mk q, hP, nonempty_representableBy_of_affineTest hp hJ φ ψ (𝒰.f i) q hq hu⟩

end CategoryTheory.Functor
