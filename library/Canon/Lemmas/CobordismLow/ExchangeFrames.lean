import Canon.CobordismLow.Framed.Bicategory
import Mathlib.CategoryTheory.Bicategory.Product

/-!
# Exchange of the two vector fields of a framing

Exchanging the vectors of every basis, which reverses the orientation it gives, is a strict
pseudofunctor of the framed bordism bicategory to itself: it commutes with gluing, with the
translations and with isotopies of framings.

## Main definitions

* `CobordismLow.FramedPoints.exchangeFunctor`: the exchange as a pseudofunctor.
* `CobordismLow.FramedPoints.exchangeSecond`: the exchange on the second of two arguments.
-/

open CategoryTheory Bicategory

noncomputable section

namespace CobordismLow.FramedPoints

variable {X Y Z : FramedPoints}

/-- The two vectors of a framing in the other order. -/
def exchange {α : Type*} (v : Fin 2 → α) : Fin 2 → α := v ∘ Fin.rev

/-- Points with the vectors of each basis exchanged. -/
def exchangePoints (X : FramedPoints) : FramedPoints where
  carrier := X.carrier
  frame u := exchange (X.frame u)
  linearIndependent u hu := (X.linearIndependent u hu).comp _ Fin.rev_injective
  frame_eq_zero u hu := by funext i; simp [exchange, X.frame_eq_zero u hu]

/-- A surface with the two vector fields exchanged. -/
def exchangeSurface (S : FramedSurface) : FramedSurface where
  carrier := S.carrier
  frame p := exchange (S.frame p)
  isSubmanifold := S.isSubmanifold
  contDiffOn_frame := contDiffOn_pi.2 fun i ↦ contDiffOn_pi.1 S.contDiffOn_frame (Fin.rev i)
  isTangentFrame p hp := ⟨(S.isTangentFrame p hp).1,
    (S.isTangentFrame p hp).2.1.comp _ Fin.rev_injective,
    fun i ↦ (S.isTangentFrame p hp).2.2 (Fin.rev i)⟩
  frame_eq_zero p hp := by funext i; simp [exchange, S.frame_eq_zero p hp]

/-- Exchange keeps agreement on a set. -/
theorem exchange_agreeOn {U : Set SurfaceSpace} {S T : FramedSurface}
    (h : FramedSurface.AgreeOn U S T) :
    FramedSurface.AgreeOn U (exchangeSurface S) (exchangeSurface T) :=
  fun q hq ↦ ⟨(h q hq).1, congrArg exchange (h q hq).2⟩

/-- Exchange keeps isomorphism-isotopy. -/
theorem exchange_isEquivalent {S T : FramedSurface} (h : S.IsEquivalent T) :
    (exchangeSurface S).IsEquivalent (exchangeSurface T) := by
  obtain ⟨K, hK, f, g, h₁, h₂, h₃, H, ⟨hc, hs, ht, hf⟩, h₀, h₁'⟩ := h
  refine ⟨K, hK, f, g, h₁, h₂, h₃, fun τ p ↦ exchange (H τ p),
    ⟨?_, fun τ ↦ ?_, fun τ p hp ↦ ?_, fun τ p hp hpK ↦ congrArg exchange (hf τ p hp hpK)⟩,
    fun p hp ↦ congrArg exchange (h₀ p hp), fun p hp ↦ congrArg exchange (h₁' p hp)⟩
  · exact continuousOn_pi.2 fun i ↦ continuousOn_pi.1 hc (Fin.rev i)
  · exact contDiffOn_pi.2 fun i ↦ contDiffOn_pi.1 (hs τ) (Fin.rev i)
  · exact ⟨(ht τ p hp).1, (ht τ p hp).2.1.comp _ Fin.rev_injective,
      fun i ↦ (ht τ p hp).2.2 (Fin.rev i)⟩

/-- A bordism with the two vector fields exchanged. -/
def exchangeBordism (M : X ⟶ Y) : exchangePoints X ⟶ exchangePoints Y :=
  let M' : FramedBordism X Y := M
  { length := M'.length
    toSurface := exchangeSurface M'.toSurface
    length_nonneg := M'.length_nonneg
    isHeightInvariant := fun a ↦ congrArg exchangeSurface (M'.isHeightInvariant a)
    isCompact_slab := M'.isCompact_slab
    exists_collar :=
      let ⟨δ, hδ, hX, hY⟩ := M'.exists_collar
      ⟨δ, hδ, exchange_agreeOn hX, exchange_agreeOn hY⟩ }

/-- Exchange keeps identity bordisms. -/
theorem exchangeBordism_id (X : FramedPoints) : exchangeBordism (𝟙 X) = 𝟙 (exchangePoints X) :=
  rfl

/-- Exchange commutes with gluing of bordisms. -/
theorem exchangeBordism_comp (M : X ⟶ Y) (N : Y ⟶ Z) :
    exchangeBordism (M ≫ N) = exchangeBordism M ≫ exchangeBordism N := by
  refine FramedBordism.ext rfl (FramedSurface.eq_of_agreeOn_univ fun q _ ↦ ?_)
  rcases le_or_gt q.2.1 (FramedBordism.length M) with h | h
  · exact ((exchange_agreeOn (FramedBordism.agreeOn_comp_of_le M N)).trans
      (FramedBordism.agreeOn_comp_of_le (exchangeBordism M) (exchangeBordism N)).symm) q h
  · exact ((exchange_agreeOn (FramedBordism.agreeOn_comp_of_gt M N)).trans
      (FramedBordism.agreeOn_comp_of_gt (exchangeBordism M) (exchangeBordism N)).symm) q h

/-- A 2-bordism with the two vector fields exchanged. -/
def exchangeTwoBordism {M N : X ⟶ Y} (S : FramedTwoBordism M N) :
    FramedTwoBordism (exchangeBordism M) (exchangeBordism N) where
  toSurface := exchangeSurface S.toSurface
  isCompact_inter := S.isCompact_inter
  exists_bottom := let ⟨a, h⟩ := S.exists_bottom; ⟨a, exchange_agreeOn h⟩
  exists_top := let ⟨a, h⟩ := S.exists_top; ⟨a, exchange_agreeOn h⟩
  exists_left := let ⟨a, ha, h⟩ := S.exists_left; ⟨a, ha, exchange_agreeOn h⟩
  exists_right := let ⟨a, h⟩ := S.exists_right; ⟨a, exchange_agreeOn h⟩

/-- The class of a 2-bordism with the two vector fields exchanged. -/
def exchangeCell {M N : X ⟶ Y} (x : M ⟶ N) : exchangeBordism M ⟶ exchangeBordism N :=
  Quotient.liftOn x (fun S ↦ FramedTwoCell.mk (exchangeTwoBordism S)) fun _ _ h ↦
    FramedTwoCell.mk_eq_mk_iff.2 (exchange_isEquivalent h)

/-- Exchange keeps identity classes. -/
theorem exchangeCell_id (M : X ⟶ Y) : exchangeCell (𝟙 M) = 𝟙 (exchangeBordism M) :=
  rfl

/-- Exchange commutes with vertical composition. -/
theorem exchangeCell_comp {M N P : X ⟶ Y} (x : M ⟶ N) (y : N ⟶ P) :
    exchangeCell (x ≫ y) = exchangeCell x ≫ exchangeCell y := by
  obtain ⟨S, rfl⟩ := FramedTwoCell.exists_rep x
  obtain ⟨T, rfl⟩ := FramedTwoCell.exists_rep y
  obtain ⟨U, hU⟩ := FramedTwoBordism.exists_isVertComp S T
  obtain ⟨c, k₁, k₂, hk, h₁, h₂, h₃, h₄⟩ := id hU
  exact (congrArg exchangeCell (FramedTwoCell.vcomp_mk hU)).trans
    (FramedTwoCell.vcomp_mk (S := exchangeTwoBordism S) (T := exchangeTwoBordism T)
      (U := exchangeTwoBordism U) ⟨c, k₁, k₂, hk, exchange_agreeOn h₁, exchange_agreeOn h₂,
        exchange_agreeOn h₃, exchange_agreeOn h₄⟩).symm

/-- Exchange commutes with whiskering on the left. -/
theorem exchangeCell_whiskerLeft (M : X ⟶ Y) {N N' : Y ⟶ Z} (x : N ⟶ N') :
    exchangeCell (M ◁ x) = eqToHom (exchangeBordism_comp M N) ≫
      exchangeBordism M ◁ exchangeCell x ≫ eqToHom (exchangeBordism_comp M N').symm := by
  obtain ⟨S, rfl⟩ := FramedTwoCell.exists_rep x
  obtain ⟨U, hU⟩ := FramedTwoBordism.exists_isWhiskerLeft M S
  obtain ⟨η, hη, h₁, h₂⟩ := id hU
  have hV : FramedTwoBordism.IsWhiskerLeft (exchangeBordism M) (exchangeTwoBordism S)
      ((exchangeTwoBordism U).copy (exchangeBordism_comp M N) (exchangeBordism_comp M N')) := by
    refine ⟨η, hη, ?_, ?_⟩ <;> rw [FramedTwoBordism.copy_toSurface]
    exacts [exchange_agreeOn h₁, exchange_agreeOn h₂]
  show exchangeCell (FramedTwoCell.whiskerLeft M (FramedTwoCell.mk S)) = _ ≫
    FramedTwoCell.whiskerLeft (exchangeBordism M) (FramedTwoCell.mk (exchangeTwoBordism S)) ≫ _
  rw [FramedTwoCell.whiskerLeft_mk hU, FramedTwoCell.whiskerLeft_mk hV]
  exact FramedTwoCell.mk_eq_eqToHom_comp _ _
    (by rw [FramedTwoBordism.copy_toSurface]; exact .refl _)

/-- Exchange commutes with whiskering on the right. -/
theorem exchangeCell_whiskerRight {M M' : X ⟶ Y} (x : M ⟶ M') (N : Y ⟶ Z) :
    exchangeCell (x ▷ N) = eqToHom (exchangeBordism_comp M N) ≫
      exchangeCell x ▷ exchangeBordism N ≫ eqToHom (exchangeBordism_comp M' N).symm := by
  obtain ⟨S, rfl⟩ := FramedTwoCell.exists_rep x
  obtain ⟨U, hU⟩ := FramedTwoBordism.exists_isWhiskerRight S N
  obtain ⟨c, μ, η, hη, hc, hμ, hμ₀, h₁, h₂, h₃⟩ := id hU
  have hV : FramedTwoBordism.IsWhiskerRight (exchangeTwoBordism S) (exchangeBordism N)
      ((exchangeTwoBordism U).copy (exchangeBordism_comp M N) (exchangeBordism_comp M' N)) := by
    refine ⟨c, μ, η, hη, hc, hμ, hμ₀, exchange_agreeOn h₁, ?_, fun q hq ↦ ?_⟩ <;>
      rw [FramedTwoBordism.copy_toSurface]
    · exact exchange_agreeOn h₂
    · exact ⟨(h₃ q hq).1, congrArg exchange (h₃ q hq).2⟩
  show exchangeCell (FramedTwoCell.whiskerRight (FramedTwoCell.mk S) N) = _ ≫
    FramedTwoCell.whiskerRight (FramedTwoCell.mk (exchangeTwoBordism S)) (exchangeBordism N) ≫ _
  rw [FramedTwoCell.whiskerRight_mk hU, FramedTwoCell.whiskerRight_mk hV]
  exact FramedTwoCell.mk_eq_eqToHom_comp _ _
    (by rw [FramedTwoBordism.copy_toSurface]; exact .refl _)

/-- Exchange keeps identifications. -/
theorem exchangeCell_eqToHom {M N : X ⟶ Y} (h : M = N) :
    exchangeCell (eqToHom h) = eqToHom (congrArg exchangeBordism h) := by
  subst h
  rfl

/-- Exchange of the two vector fields, as a pseudofunctor. -/
def exchangeFunctor : Pseudofunctor FramedPoints FramedPoints where
  obj := exchangePoints
  map := exchangeBordism
  map₂ := exchangeCell
  map₂_id := exchangeCell_id
  map₂_comp := exchangeCell_comp
  mapId X := eqToIso (exchangeBordism_id X)
  mapComp f g := eqToIso (exchangeBordism_comp f g)
  map₂_whisker_left f g h η := exchangeCell_whiskerLeft f η
  map₂_whisker_right η h := exchangeCell_whiskerRight η h
  map₂_associator f g h := by
    simp [Strict.associator_eqToIso, exchangeCell_eqToHom, eqToHom_whiskerRight,
      whiskerLeft_eqToHom]
  map₂_left_unitor f := by
    simp [Strict.leftUnitor_eqToIso, exchangeCell_eqToHom, eqToHom_whiskerRight]
  map₂_right_unitor f := by
    simp [Strict.rightUnitor_eqToIso, exchangeCell_eqToHom, whiskerLeft_eqToHom]

/-- The second argument with its vector fields exchanged. -/
def exchangeSecond : Pseudofunctor (FramedPoints × FramedPoints) (FramedPoints × FramedPoints) where
  obj X := (X.1, exchangeFunctor.obj X.2)
  map f := (f.1, exchangeFunctor.map f.2)
  map₂ η := Prod.mkHom η.1 (exchangeFunctor.map₂ η.2)
  map₂_id f := Prod.ext rfl (exchangeFunctor.map₂_id f.2)
  map₂_comp η θ := Prod.ext rfl (exchangeFunctor.map₂_comp η.2 θ.2)
  mapId X := Iso.prod (Iso.refl _) (exchangeFunctor.mapId X.2)
  mapComp f g := Iso.prod (Iso.refl _) (exchangeFunctor.mapComp f.2 g.2)
  map₂_whisker_left f g h η :=
    Prod.ext (by simp) (exchangeFunctor.map₂_whisker_left f.2 η.2)
  map₂_whisker_right η h := Prod.ext (by simp) (exchangeFunctor.map₂_whisker_right η.2 h.2)
  map₂_associator f g h := Prod.ext (by simp) (exchangeFunctor.map₂_associator f.2 g.2 h.2)
  map₂_left_unitor f := Prod.ext (by simp) (exchangeFunctor.map₂_left_unitor f.2)
  map₂_right_unitor f := Prod.ext (by simp) (exchangeFunctor.map₂_right_unitor f.2)

end CobordismLow.FramedPoints
