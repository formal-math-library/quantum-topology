/-
2-morphisms of the homotopy bicategory of a complete space whose classes of arrows have adjoints.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.Transposition.ArrowFrames

/-!
# 2-morphisms with adjoints

A 2-morphism of the homotopy bicategory of a complete fold Segal space has a partner when it is,
up to isomorphism of its ends, read from a class of arrows between arrows that has an adjoint
class. These 2-morphisms contain the isomorphisms and are closed under composition and whiskering.

* `HigherFusion.HasPartner`: the property, with `HasPartner.comp`, `HasPartner.whiskerLeft`,
  `HasPartner.whiskerRight`.
-/

universe v

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading
open scoped Bicategory

noncomputable section

namespace HigherFusion

namespace CompSpan

variable {n : ℕ} {A B D : NUpleSimplicialSpace.{v} (n + 2)} {s : CompSpan A B D}

/-- An arrow with an adjoint composes with an invertible one to an arrow with the composite of
the adjoint and the inverse as adjoint. -/
theorem isAdjointPair_comp (hD : IsCompleteNFoldSegal D) {a a' : A.Obj} {b b' : B.Obj}
    {d d' : D.Obj} (τ : s.Point a b d) (τ' : s.Point a' b' d') {k : hoCat (A.homSpace a a')}
    {l : hoCat (B.homSpace b b')} [IsIso (hoCat.homMk k.as)] {k' : hoCat (A.homSpace a' a)}
    {l' : hoCat (B.homSpace b' b)} (hk' : hoCat.homMk k'.as = inv (hoCat.homMk k.as))
    (hl : IsAdjointPair s.isPairSpan.snd_complete (hoCat.homMk l.as) (hoCat.homMk l'.as)) :
    IsAdjointPair hD (hoCat.homMk ((s.comp τ τ').obj (k, l)).as)
      (hoCat.homMk ((s.comp τ' τ).obj (k', l')).as) := by
  have hA := s.isPairSpan.fst_complete
  obtain ⟨u, hu₁, hu₂, hu₃⟩ := exists_witness_arrowComp s.isPairSpan τ τ' k l
  obtain ⟨w, hw₁, hw₂, hw₃⟩ := exists_witness_arrowComp s.isPairSpan τ' τ k' l'
  obtain ⟨t, rfl, rfl, rfl⟩ := τ
  obtain ⟨t', rfl, rfl, rfl⟩ := τ'
  rw [homSpaceMapOfEq_rfl] at hu₁ hu₂ hu₃ hw₁ hw₂ hw₃
  exact hu₃ ▸ hw₃ ▸
    (s.isPairSpan.isAdjointPair_third (isCompleteNFoldSegal_apex s.isPairSpan) hD
      s.third u w (isAdjointPair_congr hu₁ (hw₁.trans hk')
        (isAdjointPair_of_isIso hA (hoCat.homMk k.as)))
      (isAdjointPair_congr hu₂ hw₂ hl))

/-- An arrow with an adjoint composes with an invertible one to an arrow with an adjoint. -/
theorem exists_isAdjointPair_comp (hD : IsCompleteNFoldSegal D) {a a' : A.Obj} {b b' : B.Obj}
    {d d' : D.Obj} (τ : s.Point a b d) (τ' : s.Point a' b' d') {k : hoCat (A.homSpace a a')}
    {l : hoCat (B.homSpace b b')} (hk : IsIso (hoCat.homMk k.as))
    {ψ : hoCat.mk b' ⟶ hoCat.mk b}
    (hl : IsAdjointPair s.isPairSpan.snd_complete (hoCat.homMk l.as) ψ) :
    ∃ χ, IsAdjointPair hD (hoCat.homMk ((s.comp τ τ').obj (k, l)).as) χ := by
  obtain ⟨k', hk'⟩ := hoCat.exists_homMk_eq
    s.isPairSpan.fst_complete.1.isSegalSpace_zeroSlice (inv (hoCat.homMk k.as))
  obtain ⟨l', rfl⟩ := hoCat.exists_homMk_eq s.isPairSpan.snd_complete.1.isSegalSpace_zeroSlice ψ
  exact ⟨_, isAdjointPair_comp hD τ τ' (k' := hoCat.mk k') (l' := hoCat.mk l') hk' hl⟩

/-- Near any pair of objects there is a pair of the span. -/
theorem exists_point (s : CompSpan A B D) (a : A.Obj) (b : B.Obj) :
    ∃ (a₁ : A.Obj) (b₁ : B.Obj) (d : D.Obj) (_ : s.Point a₁ b₁ d),
      Nonempty (hoCat.mk a₁ ≅ hoCat.mk a) ∧ Nonempty (hoCat.mk b₁ ≅ hoCat.mk b) := by
  obtain ⟨t, ha, hb⟩ := exists_obj_prod _ _ s.isPairSpan.isEquivalence (hoCat.mk a) (hoCat.mk b)
  obtain ⟨t, rfl⟩ := hoCat.mk_bijective.2 t
  exact ⟨_, _, _, ⟨t, rfl, rfl, rfl⟩, ha, hb⟩

end CompSpan

variable {n : ℕ} {X : NUpleSimplicialSpace.{v} (n + 3)} {hX : IsCompleteNFoldSegal X}
  {x y z : X.Obj}

/-- A 2-morphism read, up to isomorphisms of its ends, from a class with an adjoint class. -/
def HasPartner (hX : IsCompleteNFoldSegal X) {x y : X.Obj}
    {F G : markedObj (n := n + 1) hX x ⟶ markedObj (n := n + 1) hX y} (θ : F ⟶ G) : Prop :=
  ∃ (p q : (X.homSpace x y).Obj) (i : F ≅ (arrowHom hX x y).obj (hoCat.mk p))
    (j : G ≅ (arrowHom hX x y).obj (hoCat.mk q)) (φ : hoCat.mk p ⟶ hoCat.mk q)
    (ψ : hoCat.mk q ⟶ hoCat.mk p), θ = i.hom ≫ (arrowHom hX x y).map φ ≫ j.inv ∧
      IsAdjointPair (isCompleteNFoldSegal_homSpace hX x y) φ ψ

variable {F G H : markedObj (n := n + 1) hX x ⟶ markedObj (n := n + 1) hX y}

/-- The reading of a class with an adjoint has a partner. -/
theorem hasPartner_map {p q : (X.homSpace x y).Obj} {φ : hoCat.mk p ⟶ hoCat.mk q}
    {ψ : hoCat.mk q ⟶ hoCat.mk p}
    (h : IsAdjointPair (isCompleteNFoldSegal_homSpace hX x y) φ ψ) :
    HasPartner hX ((arrowHom hX x y).map φ) :=
  ⟨p, q, Iso.refl _, Iso.refl _, φ, ψ, by simp, h⟩

/-- The ends of a 2-morphism with a partner may be changed by isomorphisms. -/
theorem HasPartner.conj {θ : F ⟶ G} (h : HasPartner hX θ)
    {F' G' : markedObj (n := n + 1) hX x ⟶ markedObj (n := n + 1) hX y} (i : F' ≅ F)
    (j : G' ≅ G) : HasPartner hX (i.hom ≫ θ ≫ j.inv) := by
  obtain ⟨p, q, i₀, j₀, φ, ψ, rfl, hφ⟩ := h
  exact ⟨p, q, i ≪≫ i₀, j ≪≫ j₀, φ, ψ, by simp, hφ⟩

/-- Every 1-morphism is read from an arrow. -/
theorem exists_arrowHom_iso (hX : IsCompleteNFoldSegal X)
    (F : markedObj (n := n + 1) hX x ⟶ markedObj (n := n + 1) hX y) :
    ∃ p : (X.homSpace x y).Obj, Nonempty (F ≅ (arrowHom hX x y).obj (hoCat.mk p)) := by
  have := essSurj_markedHom (n := n + 1) hX x y
  obtain ⟨p, hp⟩ := hoCat.mk_bijective.2 ((arrowHom hX x y).objPreimage F)
  exact ⟨p, ⟨((arrowHom hX x y).objObjPreimageIso F).symm ≪≫
    (arrowHom hX x y).mapIso (eqToIso hp.symm)⟩⟩

/-- Isomorphisms have partners. -/
theorem hasPartner_of_isIso (θ : F ⟶ G) [IsIso θ] : HasPartner hX θ := by
  obtain ⟨p, ⟨i⟩⟩ := exists_arrowHom_iso hX F
  exact ⟨p, p, i, (asIso θ).symm ≪≫ i, 𝟙 _, inv (𝟙 _), by simp, isAdjointPair_of_isIso _ _⟩

/-- Composites of 2-morphisms with partners have partners. -/
theorem HasPartner.comp {θ : F ⟶ G} {θ' : G ⟶ H} (h : HasPartner hX θ)
    (h' : HasPartner hX θ') : HasPartner hX (θ ≫ θ') := by
  obtain ⟨p, q, i, j, φ, ψ, rfl, hφ⟩ := h
  obtain ⟨p', q', i', j', φ', ψ', rfl, hφ'⟩ := h'
  let e := (arrowHom hX x y).preimageIso (j.symm ≪≫ i')
  refine ⟨p, q', i, j', φ ≫ e.hom ≫ φ', _, ?_, hφ.comp ((isAdjointPair_of_isIso _ e.hom).comp hφ')⟩
  simp [e]

/-- A 2-morphism with a partner keeps one when whiskered on the left. -/
theorem HasPartner.whiskerLeft (F : markedObj (n := n + 1) hX x ⟶ markedObj (n := n + 1) hX y)
    {G G' : markedObj (n := n + 1) hX y ⟶ markedObj (n := n + 1) hX z} {θ : G ⟶ G'}
    (h : HasPartner hX θ) : HasPartner hX (F ◁ θ) := by
  obtain ⟨p, q, i, j, φ, ψ, rfl, hφ⟩ := h
  obtain ⟨a, ⟨iF⟩⟩ := exists_arrowHom_iso hX F
  let s := arrowSpan hX x y z
  obtain ⟨a₁, p₁, d, τ, ⟨ia⟩, ⟨ip⟩⟩ := s.exists_point a p
  obtain ⟨a₂, q₁, d', τ', ⟨ia'⟩, ⟨iq⟩⟩ := s.exists_point a q
  obtain ⟨k, hk⟩ := hoCat.exists_homMk_eq
    (isCompleteNFoldSegal_homSpace hX x y).1.isSegalSpace_zeroSlice
    (ia ≪≫ ia'.symm).hom
  obtain ⟨l, hl⟩ := hoCat.exists_homMk_eq
    (isCompleteNFoldSegal_homSpace hX y z).1.isSegalSpace_zeroSlice
    (ip.hom ≫ φ ≫ iq.inv)
  have hk₀ : IsIso (hoCat.homMk (hoCat.mk k).as) := hk.symm ▸ Iso.isIso_hom _
  obtain ⟨χ, hχ⟩ := CompSpan.exists_isAdjointPair_comp (isCompleteNFoldSegal_homSpace hX x z) τ τ'
    (k := hoCat.mk k) (l := hoCat.mk l) hk₀ (isAdjointPair_congr hl rfl (hφ.conj ip iq))
  let J := (arrowHom hX x y).mapIso ia
  let J' := (arrowHom hX x y).mapIso ia'
  have e := (arrowFrame hX x y z).map_comp τ τ' (hoCat.mk k) (hoCat.mk l)
  change _ = _ ≫ ((arrowHom hX x y).map (hoCat.homMk k) ▷ _ ≫
    _ ◁ (arrowHom hX y z).map (hoCat.homMk l)) ≫ _ at e
  rw [hk, hl] at e
  have hc := (hasPartner_map hχ).conj
    (Bicategory.whiskerRightIso (iF ≪≫ J.symm) _ ≪≫
      Bicategory.whiskerLeftIso _ (i ≪≫ ((arrowHom hX y z).mapIso ip).symm) ≪≫
        ((arrowFrame hX x y z).iso τ).symm)
    (Bicategory.whiskerRightIso (iF ≪≫ J'.symm) _ ≪≫
      Bicategory.whiskerLeftIso _ (j ≪≫ ((arrowHom hX y z).mapIso iq).symm) ≪≫
        ((arrowFrame hX x y z).iso τ').symm)
  convert hc using 1
  rw [e]
  simp [J, J', ← Bicategory.whisker_exchange_assoc]

/-- A 2-morphism with a partner keeps one when whiskered on the right. -/
theorem HasPartner.whiskerRight {F F' : markedObj (n := n + 1) hX x ⟶ markedObj (n := n + 1) hX y}
    {θ : F ⟶ F'} (h : HasPartner hX θ)
    (G : markedObj (n := n + 1) hX y ⟶ markedObj (n := n + 1) hX z) : HasPartner hX (θ ▷ G) := by
  obtain ⟨p, q, i, j, φ, ψ, rfl, hφ⟩ := h
  obtain ⟨a, ⟨iG⟩⟩ := exists_arrowHom_iso hX G
  let s := arrowSpan hX x y z
  obtain ⟨p₁, a₁, d, τ, ⟨ip⟩, ⟨ia⟩⟩ := s.exists_point p a
  obtain ⟨q₁, a₂, d', τ', ⟨iq⟩, ⟨ia'⟩⟩ := s.exists_point q a
  obtain ⟨k, hk⟩ := hoCat.exists_homMk_eq
    (isCompleteNFoldSegal_homSpace hX y z).1.isSegalSpace_zeroSlice
    (ia ≪≫ ia'.symm).hom
  obtain ⟨l, hl⟩ := hoCat.exists_homMk_eq
    (isCompleteNFoldSegal_homSpace hX x y).1.isSegalSpace_zeroSlice
    (ip.hom ≫ φ ≫ iq.inv)
  have hk₀ : IsIso (hoCat.homMk (hoCat.mk k).as) := hk.symm ▸ Iso.isIso_hom _
  obtain ⟨χ, hχ⟩ := CompSpan.exists_isAdjointPair_comp (s := s.swap)
    (isCompleteNFoldSegal_homSpace hX x z) τ.swap τ'.swap
    (k := hoCat.mk k) (l := hoCat.mk l) hk₀ (isAdjointPair_congr hl rfl (hφ.conj ip iq))
  obtain ⟨I⟩ := s.nonempty_comp_swap τ τ'
  have es : hoCat.homMk ((s.swap.comp τ.swap τ'.swap).obj (hoCat.mk k, hoCat.mk l)).as =
      hoCat.homMk ((s.comp τ τ').obj (hoCat.mk l, hoCat.mk k)).as :=
    homMk_eq_of_iso (isCompleteNFoldSegal_homSpace hX x z) (I.app (hoCat.mk k, hoCat.mk l))
  rw [es] at hχ
  have e := (arrowFrame hX x y z).map_comp τ τ' (hoCat.mk l) (hoCat.mk k)
  change _ = _ ≫ ((arrowHom hX x y).map (hoCat.homMk l) ▷ _ ≫
    _ ◁ (arrowHom hX y z).map (hoCat.homMk k)) ≫ _ at e
  rw [hk, hl] at e
  let J := (arrowHom hX y z).mapIso ia
  let J' := (arrowHom hX y z).mapIso ia'
  have hc := (hasPartner_map hχ).conj
    (Bicategory.whiskerRightIso (i ≪≫ ((arrowHom hX x y).mapIso ip).symm) _ ≪≫
      Bicategory.whiskerLeftIso _ (iG ≪≫ J.symm) ≪≫ ((arrowFrame hX x y z).iso τ).symm)
    (Bicategory.whiskerRightIso (j ≪≫ ((arrowHom hX x y).mapIso iq).symm) _ ≪≫
      Bicategory.whiskerLeftIso _ (iG ≪≫ J'.symm) ≪≫ ((arrowFrame hX x y z).iso τ').symm)
  convert hc using 1
  rw [e]
  simp [J, J', Bicategory.whisker_exchange_assoc]

end HigherFusion

end
