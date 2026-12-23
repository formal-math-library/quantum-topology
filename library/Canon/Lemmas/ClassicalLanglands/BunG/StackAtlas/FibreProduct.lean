/-
Products in a stack from representing schemes, and conversely.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.StackAtlas.Presheaf

/-!
# Fibre products are representable presheaves

A scheme that represents the presheaf of the fibre product of `x` and `t` gives a product of `x`
and `t`, and a product of `x` with the restriction of `t` to an open part of its base represents
the presheaf over that part.
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry Opposite

namespace CategoryTheory.Functor

open IsFiberedInGroupoids

variable {B : Scheme.{u}} {𝒳 : Type w} [Category.{u} 𝒳] {p : 𝒳 ⥤ Over B}
  [p.IsFiberedInGroupoids]

/-- A scheme representing the presheaf of the fibre product gives a product. -/
theorem nonempty_isLimit_of_representableBy {x t : 𝒳} {W : Over (p.obj t).left}
    (e : (homPresheaf p x t).RepresentableBy W) :
    Nonempty (IsLimit (BinaryFan.mk (e.homEquiv (𝟙 W) : baseRestrict p t W ⟶ x) (baseRestrictMap p t W))) := by
  let φ₀ : baseRestrict p t W ⟶ x := e.homEquiv (𝟙 W)
  have key {Y : Over (p.obj t).left} (g : Y ⟶ W) :
      trans t g ≫ φ₀ = (e.homEquiv g : baseRestrict p t Y ⟶ x) :=
    (e.homEquiv_eq g).symm
  refine ⟨BinaryFan.IsLimit.mk _ (fun {c} φ ψ => ?_) ?_ ?_ ?_⟩
  · have := isIso_toPull ψ (Over.mk (p.map ψ).left) (𝟙 _) (Category.id_comp _)
    exact toPull ψ (Over.mk (p.map ψ).left) (𝟙 _) (Category.id_comp _) ≫
      trans t (e.homEquiv.symm
        (CategoryTheory.inv (toPull ψ (Over.mk (p.map ψ).left) (𝟙 _) (Category.id_comp _)) ≫ φ))
  · intro c φ ψ
    have := isIso_toPull ψ (Over.mk (p.map ψ).left) (𝟙 _) (Category.id_comp _)
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((key _).trans
      (e.homEquiv.apply_symm_apply _))).trans (IsIso.hom_inv_id_assoc _ _))
  · intro c φ ψ
    change (_ ≫ _) ≫ baseRestrictMap p t W = ψ
    rw [Category.assoc, trans_baseRestrictMap, toPull_baseRestrictMap]
  · intro c φ ψ χ hφ hψ
    replace hψ : χ ≫ baseRestrictMap p t W = ψ := hψ
    let Y : Over (p.obj t).left := Over.mk (p.map ψ).left
    let n := toPull ψ Y (𝟙 _) (Category.id_comp _)
    have := isIso_toPull ψ Y (𝟙 _) (Category.id_comp _)
    let g : Y ⟶ W := Over.homMk ((p.map χ).left ≫ (pullBase p t W).left) (by
      rw [Category.assoc, ← map_baseRestrictMap_left, ← Over.comp_left, ← Functor.map_comp, hψ]
      rfl)
    have hg : χ = n ≫ trans t g := by
      refine pull_hom_ext ?_ ((hψ.trans (toPull_baseRestrictMap ψ Y _ _).symm).trans
        ((congrArg (n ≫ ·) (trans_baseRestrictMap t g).symm).trans (Category.assoc _ _ _).symm))
      rw [Functor.map_comp, Over.comp_left, Category.assoc, map_trans_left,
        reassoc_of% map_toPull_left]
      exact (Category.id_comp _).symm
    refine hg.trans (congrArg (fun g => n ≫ trans t g) ?_)
    refine e.homEquiv.injective (Eq.trans ?_ (e.homEquiv.apply_symm_apply _).symm)
    refine (key g).symm.trans ((IsIso.eq_inv_comp n).2 ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ φ₀) hg.symm).trans hφ)

/-- If the presheaf of the fibre product is representable by a scheme with the property `P`, the
product exists with `P`. -/
theorem exists_product_of_representableBy {P : MorphismProperty Scheme.{u}} [P.RespectsIso]
    {x t : 𝒳} {W : Over (p.obj t).left} (e : (homPresheaf p x t).RepresentableBy W)
    (hW : P W.hom) :
    ∃ (c : 𝒳) (φ : c ⟶ x) (ψ : c ⟶ t),
      Nonempty (IsLimit (BinaryFan.mk φ ψ)) ∧ P (p.map ψ).left :=
  ⟨_, _, _, nonempty_isLimit_of_representableBy e, by
    rw [map_baseRestrictMap_left]
    exact (P.cancel_left_of_respectsIso _ _).2 hW⟩

/-- A product of `x` with an object over an open part, or any scheme `U`, over the base of `t`
represents the presheaf of the fibre product over `U`. -/
theorem nonempty_representableBy_of_isLimit {x t t' c : 𝒳} (m : t' ⟶ t) {U : Scheme.{u}}
    {j : U ⟶ (p.obj t).left} (a : (p.obj t').left ≅ U) (ha : a.hom ≫ j = (p.map m).left)
    {φ : c ⟶ x} {ψ : c ⟶ t'} (hc : IsLimit (BinaryFan.mk φ ψ)) :
    Nonempty (((Over.map j).op ⋙ homPresheaf p x t).RepresentableBy
      (Over.mk ((p.map ψ).left ≫ a.hom))) := by
  let Y' (Y : Over U) : Over (p.obj t).left := (Over.map j).obj Y
  have hY' (Y : Over U) : (p.map (baseRestrictMap p t (Y' Y))).left =
      ((pullBase p t (Y' Y)).left ≫ Y.hom ≫ a.inv) ≫ (p.map m).left := by
    rw [map_baseRestrictMap_left, ← ha]
    simp [Y']
  have hbase (Y : Over U) : ((pullBase p t (Y' Y)).left ≫ Y.hom ≫ a.inv) ≫ (p.obj t').hom =
      (p.obj (baseRestrict p t (Y' Y))).hom := by
    rw [← Over.w (p.map m), ← Category.assoc, ← hY', Over.w]
  choose k hk hkm using fun Y : Over U => (existsUnique_lift m (baseRestrictMap p t (Y' Y))
    (Over.homMk ((pullBase p t (Y' Y)).left ≫ Y.hom ≫ a.inv) (hbase Y))
    (Over.OverMorphism.ext (hY' Y).symm)).exists
  replace hk (Y : Over U) :
      (p.map (k Y)).left = (pullBase p t (Y' Y)).left ≫ Y.hom ≫ a.inv := by rw [hk]; rfl
  have knat {Y Z : Over U} (h : Y ⟶ Z) :
      trans t ((Over.map j).map h) ≫ k Z = k Y := by
    refine hom_ext (p := p) m (Over.OverMorphism.ext ?_)
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hkm Z)).trans
        ((trans_baseRestrictMap t _).trans (hkm Y).symm)))
    rw [Functor.map_comp, Over.comp_left, hk, hk, reassoc_of% map_trans_left]
    simp [Y']
  let W : Over U := Over.mk ((p.map ψ).left ≫ a.hom)
  have hψ {Y : Over U} (g : Y ⟶ W) :
      (g.left ≫ (p.map ψ).left) = Y.hom ≫ a.inv := by
    simpa [W, ← cancel_mono a.hom] using Over.w g
  have hbc {Y : Over U} (g : Y ⟶ W) : ((pullBase p t (Y' Y)).left ≫ g.left) ≫ (p.obj c).hom =
      (p.obj (baseRestrict p t (Y' Y))).hom := by
    rw [← Over.w (p.map ψ), ← Category.assoc, Category.assoc _ g.left, hψ, hbase]
  choose χ hχ hχψ using fun (Y : Over U) (g : Y ⟶ W) => (existsUnique_lift ψ (k Y)
    (Over.homMk ((pullBase p t (Y' Y)).left ≫ g.left) (hbc g))
    (Over.OverMorphism.ext (by
      rw [Over.comp_left, hk]; exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (hψ g))))).exists
  replace hχ {Y : Over U} (g : Y ⟶ W) :
      (p.map (χ Y g)).left = (pullBase p t (Y' Y)).left ≫ g.left := by rw [hχ]; rfl
  have hinj {Y : Over U} : Function.Injective fun g : Y ⟶ W => χ Y g ≫ φ := by
    intro g g' h
    have : χ Y g = χ Y g' := BinaryFan.IsLimit.hom_ext hc h ((hχψ Y g).trans (hχψ Y g').symm)
    refine Over.OverMorphism.ext ((cancel_epi (pullBase p t (Y' Y)).left).1 ?_)
    rw [← hχ, this, hχ]
  have hsurj {Y : Over U} : Function.Surjective fun g : Y ⟶ W => χ Y g ≫ φ := by
    intro s
    obtain ⟨l, hl₁, hl₂⟩ := BinaryFan.IsLimit.lift' hc s (k Y)
    replace hl₁ : l ≫ φ = s := hl₁
    replace hl₂ : l ≫ ψ = k Y := hl₂
    let g : Y ⟶ W := Over.homMk (CategoryTheory.inv (pullBase p t (Y' Y)).left ≫ (p.map l).left) (by
      rw [Category.assoc, IsIso.inv_comp_eq]
      change (p.map l).left ≫ (p.map ψ).left ≫ a.hom = _
      rw [← Over.comp_left_assoc, ← Functor.map_comp, hl₂, hk]
      simp)
    refine ⟨g, ?_⟩
    have : χ Y g = l := hom_ext (p := p) ψ (Over.OverMorphism.ext (by rw [hχ]; simp [g]))
      ((hχψ Y g).trans hl₂.symm)
    exact (congrArg (· ≫ φ) this).trans hl₁
  exact ⟨{
    homEquiv := fun {Y} => Equiv.ofBijective (fun g : Y ⟶ W => χ Y g ≫ φ) ⟨hinj, hsurj⟩
    homEquiv_comp := fun {Y Z} h g => by
      change χ Y (h ≫ g) ≫ φ = trans t ((Over.map j).map h) ≫ χ Z g ≫ φ
      rw [← Category.assoc]
      refine congrArg (· ≫ φ) (hom_ext (p := p) ψ (Over.OverMorphism.ext ?_) ?_)
      · rw [Functor.map_comp, Over.comp_left, hχ, hχ, reassoc_of% map_trans_left]
        simp
      · rw [Category.assoc, hχψ, hχψ, knat] }⟩

end CategoryTheory.Functor
