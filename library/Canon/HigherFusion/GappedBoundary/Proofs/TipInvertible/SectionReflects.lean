/-
Whiskering by an arrow with a section reflects invertible 2-morphisms that have partners.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.Partners
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.WhiskerReflects

/-!
# Arrows with sections

An arrow `f : u ⟶ x` has a section with `g : x ⟶ u` when the identity between identity arrows of
`x` is a retract of a composite of an arrow into the composite of `g` and `f` with one back. Then
whiskering by `f` before, or by `g` after, reflects invertibility of 2-morphisms with partners.

* `HigherFusion.HasSection`: the property.
* `HigherFusion.HasSection.isIso_of_whiskerLeft`, `HasSection.isIso_of_whiskerRight`: reflection.
-/

universe v

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading
  BraidedDualizability.ThreeCells
open scoped Bicategory

noncomputable section

namespace HigherFusion

variable {n : ℕ} {X : NUpleSimplicialSpace.{v} (n + 3)} {hX : IsCompleteNFoldSegal X}
  {u x y : X.Obj}

/-- An arrow `f` has a section with `g`: the identity between identity arrows is a retract of an
arrow into a composite of `g` and `f` followed by one back. -/
def HasSection (hX : IsCompleteNFoldSegal X) {u x : X.Obj} (f : (X.homSpace u x).Obj)
    (g : (X.homSpace x u).Obj) : Prop :=
  ∃ (g₀ : (X.homSpace x u).Obj) (f₀ : (X.homSpace u x).Obj) (c : (X.homSpace x x).Obj)
    (_ : (arrowSpan hX x u x).Point g₀ f₀ c)
    (a : hoCat ((X.homSpace x x).homSpace (X.idHom x) c))
    (b : hoCat ((X.homSpace x x).homSpace c (X.idHom x))),
    Nonempty (hoCat.mk g₀ ≅ hoCat.mk g) ∧ Nonempty (hoCat.mk f₀ ≅ hoCat.mk f) ∧
      Nonempty (Retract (hoCat.mk ((X.homSpace x x).idHom (X.idHom x)))
        ((compFunctor (isCompleteNFoldSegal_homSpace hX x x) _ c _).obj (a, b)))

/-- An arrow at a based path is joined to the identity arrow by invertible arrows. -/
theorem exists_isIso_pathArrow_idHom (hX : IsCompleteNFoldSegal X) (x : X.Obj)
    (p : (pathsTo X x).Obj) :
    ∃ (j : hoCat ((X.homSpace x x).homSpace (objMap (pathArrow X x) p) (X.idHom x)))
      (j' : hoCat ((X.homSpace x x).homSpace (X.idHom x) (objMap (pathArrow X x) p))),
      IsIso (hoCat.homMk j.as) ∧ IsIso (hoCat.homMk j'.as) := by
  have hL := isNFoldSegal_pathsTo hX.1 x
  have hw := isWeakEquivalence_toPoint_pathsTo (X := X) x
  have hU := isCompleteNFoldSegal_homSpace hX x x
  obtain ⟨-, -, ⟨c⟩, -⟩ := trivial_homSpace_of_contractible (n := n) hL hw p
    (objMap (startPath X x x) (X.idHom x))
  have := isIso_homMk_of_contractible (n := n) hL hw c.as
  let i : hoCat.mk (objMap (pathArrow X x) p) ≅ hoCat.mk (X.idHom x) :=
    (hoCat.map (pathArrow X x)).mapIso (@asIso _ _ _ _ (hoCat.homMk c.as) this) ≪≫
      eqToIso (congrArg hoCat.mk (objMap_pathArrow_idHom x))
  obtain ⟨j, hj⟩ := hoCat.exists_homMk_eq hU.1.isSegalSpace_zeroSlice i.hom
  obtain ⟨j', hj'⟩ := hoCat.exists_homMk_eq hU.1.isSegalSpace_zeroSlice i.inv
  refine ⟨hoCat.mk j, hoCat.mk j', ?_, ?_⟩
  · exact show IsIso (hoCat.homMk j) from hj ▸ i.isIso_hom
  · exact show IsIso (hoCat.homMk j') from hj' ▸ i.isIso_inv

/-- A composite along witnesses is invertible when its reading is. -/
theorem isIso_homMk_comp_of_arrowHom {a a' : (X.homSpace u x).Obj} {b b' : (X.homSpace x y).Obj}
    {d d' : (X.homSpace u y).Obj} (τ : (arrowSpan hX u x y).Point a b d)
    (τ' : (arrowSpan hX u x y).Point a' b' d') (k : hoCat ((X.homSpace u x).homSpace a a'))
    (l : hoCat ((X.homSpace x y).homSpace b b'))
    (h : IsIso ((arrowHom hX u x).map (hoCat.homMk k.as) ▷ (arrowHom hX x y).obj (hoCat.mk b) ≫
      (arrowHom hX u x).obj (hoCat.mk a') ◁ (arrowHom hX x y).map (hoCat.homMk l.as))) :
    IsIso (hoCat.homMk (((arrowSpan hX u x y).comp τ τ').obj (k, l)).as) := by
  have : IsIso ((arrowHom hX u y).map
      (hoCat.homMk (((arrowSpan hX u x y).comp τ τ').obj (k, l)).as)) := by
    rw [(arrowFrame hX u x y).map_comp τ τ' k l]
    infer_instance
  exact isIso_of_reflects_iso _ (arrowHom hX u y)

variable {f : (X.homSpace u x).Obj} {g : (X.homSpace x u).Obj} (hf : HasSection hX f g)

include hf in
/-- The data for whiskering before. -/
theorem HasSection.hasUnitSection :
    CompSpan.HasUnitSection (arrowSpan hX x u x) (arrowSpan hX x x y) (X.idHom x) f where
  section_retract := by
    obtain ⟨g₀, f₀, c, τ, a, b, -, hi, hr⟩ := hf
    exact ⟨g₀, f₀, c, τ, a, b, hi, hr⟩
  unit h h' := by
    obtain ⟨e, he, hi⟩ := exists_whiskerFst_leftUnitPoint hX x y h h'
    obtain ⟨j, -, hj, -⟩ := exists_isIso_pathArrow_idHom hX x (objMap (startPath X x y) h)
    obtain ⟨-, j', -, hj'⟩ := exists_isIso_pathArrow_idHom hX x (objMap (startPath X x y) h')
    exact ⟨_, _, leftUnitPoint hX x y h, leftUnitPoint hX x y h', j, j', e, hj, hj', he, hi⟩

include hf in
/-- The data for whiskering after. -/
theorem HasSection.hasUnitSection_swap :
    CompSpan.HasUnitSection (arrowSpan hX x u x).swap (arrowSpan hX y x x).swap (X.idHom x) g where
  section_retract := by
    obtain ⟨g₀, f₀, c, τ, a, b, hi, -, hr⟩ := hf
    exact ⟨f₀, g₀, c, τ.swap, a, b, hi, hr⟩
  unit h h' := by
    obtain ⟨e, he, hi⟩ := exists_whiskerFst_rightUnitPoint hX y x h h'
    obtain ⟨j, -, hj, -⟩ := exists_isIso_pathArrow_idHom hX x (objMap (endPath X y x) h)
    obtain ⟨-, j', -, hj'⟩ := exists_isIso_pathArrow_idHom hX x (objMap (endPath X y x) h')
    exact ⟨_, _, rightUnitPoint hX y x h, rightUnitPoint hX y x h', j, j', e, hj, hj', he, hi⟩

include hf in
/-- **Whiskering by an arrow with a section before reflects invertible 2-morphisms with
partners.** -/
theorem HasSection.isIso_of_whiskerLeft
    {F G : markedObj (n := n + 1) hX x ⟶ markedObj (n := n + 1) hX y} {θ : F ⟶ G}
    (hθ : HasPartner hX θ) (h : IsIso ((arrowHom hX u x).obj (hoCat.mk f) ◁ θ)) : IsIso θ := by
  obtain ⟨p, q, i, j, φ, ψ, rfl, hφ⟩ := hθ
  have hA := isCompleteNFoldSegal_homSpace hX u x
  have hB := isCompleteNFoldSegal_homSpace hX x y
  have hD := isCompleteNFoldSegal_homSpace hX u y
  let s := arrowSpan hX u x y
  obtain ⟨a₁, p₁, d, τ, ⟨ia⟩, ⟨ip⟩⟩ := s.exists_point f p
  obtain ⟨a₂, q₁, d', τ', ⟨ia'⟩, ⟨iq⟩⟩ := s.exists_point f q
  obtain ⟨k, hk⟩ := hoCat.exists_homMk_eq hA.1.isSegalSpace_zeroSlice (ia ≪≫ ia'.symm).hom
  obtain ⟨l, hl⟩ := hoCat.exists_homMk_eq hB.1.isSegalSpace_zeroSlice (ip.hom ≫ φ ≫ iq.inv)
  have hid : ∀ a : (X.homSpace u x).Obj,
      IsIso (hoCat.homMk (hoCat.mk ((X.homSpace u x).idHom a)).as) :=
    fun a => (hoCat.homMk_idHom a).symm ▸ (inferInstance : IsIso (𝟙 (hoCat.mk a)))
  have hk₀ : IsIso (hoCat.homMk (hoCat.mk k).as) := hk.symm ▸ Iso.isIso_hom _
  have : IsIso ((arrowHom hX u x).obj (hoCat.mk f) ◁ (arrowHom hX x y).map φ) := by
    have e : (arrowHom hX u x).obj (hoCat.mk f) ◁ (arrowHom hX x y).map φ =
        _ ◁ i.inv ≫ _ ◁ (i.hom ≫ (arrowHom hX x y).map φ ≫ j.inv) ≫ _ ◁ j.hom := by
      simp [← Bicategory.whiskerLeft_comp]
    rw [e]
    infer_instance
  have : IsIso ((arrowHom hX u x).obj (hoCat.mk a₂) ◁ (arrowHom hX x y).map φ) := by
    have e : (arrowHom hX u x).obj (hoCat.mk a₂) ◁ (arrowHom hX x y).map φ =
        ((arrowHom hX u x).mapIso ia').hom ▷ _ ≫ _ ◁ (arrowHom hX x y).map φ ≫
          ((arrowHom hX u x).mapIso ia').inv ▷ _ := by
      simp [← Bicategory.whisker_exchange_assoc]
    rw [e]
    infer_instance
  have hc := isIso_homMk_comp_of_arrowHom τ τ' (hoCat.mk k) (hoCat.mk l) (by
    change IsIso ((arrowHom hX u x).map (hoCat.homMk k) ▷ _ ≫
      _ ◁ (arrowHom hX x y).map (hoCat.homMk l))
    rw [hk, hl, Functor.map_comp, Functor.map_comp, Bicategory.whiskerLeft_comp,
      Bicategory.whiskerLeft_comp]
    infer_instance)
  have hl₀ := CompSpan.isIso_homMk_of_isIso_comp hD τ τ'
    ((hf.hasUnitSection (y := y)).reflectsIsomorphisms ia hB hD (tripleAssoc hX x u x y) τ τ
      (hid _))
    ((hf.hasUnitSection (y := y)).reflectsIsomorphisms ia' hB hD (tripleAssoc hX x u x y) τ' τ'
      (hid _))
    hk₀ (isAdjointPair_congr hl rfl (hφ.conj ip iq))
    hc
  change IsIso (hoCat.homMk l) at hl₀
  rw [hl] at hl₀
  have := IsIso.of_isIso_comp_left ip.hom (φ ≫ iq.inv)
  have := IsIso.of_isIso_comp_right φ iq.inv
  infer_instance

include hf in
/-- **Whiskering by the partner of an arrow with a section after reflects invertible 2-morphisms
with partners.** -/
theorem HasSection.isIso_of_whiskerRight
    {F G : markedObj (n := n + 1) hX y ⟶ markedObj (n := n + 1) hX x} {θ : F ⟶ G}
    (hθ : HasPartner hX θ) (h : IsIso (θ ▷ (arrowHom hX x u).obj (hoCat.mk g))) : IsIso θ := by
  obtain ⟨p, q, i, j, φ, ψ, rfl, hφ⟩ := hθ
  have hA := isCompleteNFoldSegal_homSpace hX x u
  have hB := isCompleteNFoldSegal_homSpace hX y x
  have hD := isCompleteNFoldSegal_homSpace hX y u
  let s := arrowSpan hX y x u
  obtain ⟨p₁, a₁, d, τ, ⟨ip⟩, ⟨ia⟩⟩ := s.exists_point p g
  obtain ⟨q₁, a₂, d', τ', ⟨iq⟩, ⟨ia'⟩⟩ := s.exists_point q g
  obtain ⟨k, hk⟩ := hoCat.exists_homMk_eq hA.1.isSegalSpace_zeroSlice (ia ≪≫ ia'.symm).hom
  obtain ⟨l, hl⟩ := hoCat.exists_homMk_eq hB.1.isSegalSpace_zeroSlice (ip.hom ≫ φ ≫ iq.inv)
  have hid : ∀ a : (X.homSpace x u).Obj,
      IsIso (hoCat.homMk (hoCat.mk ((X.homSpace x u).idHom a)).as) :=
    fun a => (hoCat.homMk_idHom a).symm ▸ (inferInstance : IsIso (𝟙 (hoCat.mk a)))
  have hk₀ : IsIso (hoCat.homMk (hoCat.mk k).as) := hk.symm ▸ Iso.isIso_hom _
  have : IsIso ((arrowHom hX y x).map φ ▷ (arrowHom hX x u).obj (hoCat.mk g)) := by
    have e : (arrowHom hX y x).map φ ▷ (arrowHom hX x u).obj (hoCat.mk g) =
        i.inv ▷ _ ≫ (i.hom ≫ (arrowHom hX y x).map φ ≫ j.inv) ▷ _ ≫ j.hom ▷ _ := by
      simp [← Bicategory.comp_whiskerRight]
    rw [e]
    infer_instance
  have : IsIso ((arrowHom hX y x).map φ ▷ (arrowHom hX x u).obj (hoCat.mk a₁)) := by
    have e : (arrowHom hX y x).map φ ▷ (arrowHom hX x u).obj (hoCat.mk a₁) =
        _ ◁ ((arrowHom hX x u).mapIso ia).hom ≫ (arrowHom hX y x).map φ ▷ _ ≫
          _ ◁ ((arrowHom hX x u).mapIso ia).inv := by
      simp [Bicategory.whisker_exchange_assoc]
    rw [e]
    infer_instance
  have hc := isIso_homMk_comp_of_arrowHom τ τ' (hoCat.mk l) (hoCat.mk k) (by
    change IsIso ((arrowHom hX y x).map (hoCat.homMk l) ▷ _ ≫
      _ ◁ (arrowHom hX x u).map (hoCat.homMk k))
    rw [hk, hl, Functor.map_comp, Functor.map_comp, Bicategory.comp_whiskerRight,
      Bicategory.comp_whiskerRight]
    infer_instance)
  obtain ⟨I⟩ := s.nonempty_comp_swap τ τ'
  have es : hoCat.homMk ((s.swap.comp τ.swap τ'.swap).obj (hoCat.mk k, hoCat.mk l)).as =
      hoCat.homMk ((s.comp τ τ').obj (hoCat.mk l, hoCat.mk k)).as :=
    homMk_eq_of_iso hD (I.app (hoCat.mk k, hoCat.mk l))
  have hc' : IsIso (hoCat.homMk
      ((s.swap.comp τ.swap τ'.swap).obj (hoCat.mk k, hoCat.mk l)).as) := by
    rw [es]
    exact hc
  have hl₀ := CompSpan.isIso_homMk_of_isIso_comp (s := s.swap) hD τ.swap τ'.swap
    ((hf.hasUnitSection_swap (y := y)).reflectsIsomorphisms ia hB hD
      (tripleAssoc hX y x u x).swap τ.swap τ.swap (hid _))
    ((hf.hasUnitSection_swap (y := y)).reflectsIsomorphisms ia' hB hD
      (tripleAssoc hX y x u x).swap τ'.swap τ'.swap (hid _))
    hk₀ (isAdjointPair_congr hl rfl (hφ.conj ip iq))
    hc'
  change IsIso (hoCat.homMk l) at hl₀
  rw [hl] at hl₀
  have := IsIso.of_isIso_comp_left ip.hom (φ ≫ iq.inv)
  have := IsIso.of_isIso_comp_right φ iq.inv
  infer_instance

end HigherFusion

end
