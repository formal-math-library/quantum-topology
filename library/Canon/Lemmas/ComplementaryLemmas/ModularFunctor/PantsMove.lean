import Canon.Lemmas.ComplementaryLemmas.ModularFunctor.PantsPairGluing

/-!
# The move between the two decompositions of the sphere with four holes

## Main definitions

* `ComplementaryLemmas.pantsMove`: the move `F`, for the sphere with four holes glued from two pairs of
  pants: a rotation that takes every hole to the one before it.
-/

open Set Topology ExtendedSurface ModularFunctor StandardSurfaceConstruction
open ModularFunctor.LabelSet

noncomputable section

namespace ComplementaryLemmas

variable {L : Type} [ModularFunctor.LabelSet L] {P : StdS 3} {ρ : Auto P} (T : TwoPants P)
  (hρ : IsRot P ρ) (W : StdS 4) (a b c d : L)

/-- The two pairs of pants in the sphere with four holes. -/
theorem incl_pantsPairGluing (y : P.Q.carrier ⊕ P.Q.carrier) :
    (pantsPairGluing T hρ W a b c d).incl y = pantsGlue P ρ W y :=
  (T.glueEquiv_symm_gluingMap W hρ _).trans
    (congrArg (pantsGlue P ρ W) (T.split.apply_symm_apply y))

/-- The seams of the two pairs of pants make up those of the sphere with four holes. -/
theorem seamSet_pantsPairGluing {S : P.Q.Seams} (hS : ∀ j, range (S.seam j) = seamSet P j) :
    (pantsPairGluing T hρ W a b c d).seamSet S S = ⋃ j, seamSet W j := by
  have h : S.support = ⋃ j, seamSet P j := iUnion_congr hS
  ext w
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [incl_pantsPairGluing]
    refine mem_iUnion.2 ((exists_pantsGlue_mem_seamSet_iff P W hρ y).2 (mem_iUnion.1 ?_))
    rw [← h]
    rcases hy with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;> exact hx
  · intro hw
    obtain ⟨y, rfl⟩ := pantsGlue_surjective P ρ W w
    have hy := (exists_pantsGlue_mem_seamSet_iff P W hρ y).1 (mem_iUnion.1 hw)
    rw [← mem_iUnion, ← h] at hy
    refine ⟨y, ?_, incl_pantsPairGluing ..⟩
    rcases y with y | y
    exacts [.inl ⟨y, hy, rfl⟩, .inr ⟨y, hy, rfl⟩]

variable {W} {σ : Auto W} (hσ : IsRot W σ)

/-- The rotation of the sphere with four holes backwards. -/
abbrev backRotation (σ : Auto W) : Auto W := σ.trans (σ.trans σ)

include hσ

/-- The rotation takes every hole to the one before it. -/
theorem backRotation_param (k : Fin 4) (t : stdPLCircle) :
    (backRotation σ).toHomeomorph (W.Q.param (W.Q.numbering k) t) =
      W.Q.param (W.Q.numbering ((finRotate 4).symm k)) t := by
  have h : (finRotate 4).symm k = finRotate 4 (finRotate 4 (finRotate 4 k)) := by
    fin_cases k <;> rfl
  rw [h, ← hσ.boundary, ← hσ.boundary, ← hσ.boundary]
  rfl

/-- The rotation preserves the seams. -/
theorem backRotation_image_iUnion_seamSet :
    (backRotation σ).toHomeomorph '' ⋃ j, seamSet W j = ⋃ j, seamSet W j := by
  have h : σ.toHomeomorph '' ⋃ j, seamSet W j = ⋃ j, seamSet W j := by
    rw [image_iUnion]
    exact (iUnion_congr hσ.seam).trans ((finRotate 4).surjective.iUnion_comp (seamSet W))
  refine (image_comp (σ.toHomeomorph ∘ σ.toHomeomorph) σ.toHomeomorph _).trans ?_
  rw [h, image_comp, h, h]

omit hσ in
/-- The circles of the two decompositions. -/
theorem pantsOuterCircle_fMoveCircle {k : Fin 3 ⊕ Fin 3} (h1 : k ≠ .inl 0) (h2 : k ≠ .inr 0) :
    fMoveCircle k ≠ .inl 0 ∧ fMoveCircle k ≠ .inr 0 ∧
      pantsOuterCircle (fMoveCircle k) = (finRotate 4).symm (pantsOuterCircle k) := by
  revert k
  decide

include hρ in
/-- The rotation takes the circles of the first decomposition to those of the second. -/
theorem backRotation_pantsGlue {k : Fin 3 ⊕ Fin 3} (h1 : k ≠ .inl 0) (h2 : k ≠ .inr 0)
    (t : stdPLCircle) : (backRotation σ).toHomeomorph (pantsGlue P ρ W (k.map
      (fun j => P.Q.param (P.Q.numbering j) t) fun j => P.Q.param (P.Q.numbering j) t)) =
    pantsGlue P ρ W ((fMoveCircle k).map
      (fun j => P.Q.param (P.Q.numbering j) t) fun j => P.Q.param (P.Q.numbering j) t) := by
  obtain ⟨h3, h4, h⟩ := pantsOuterCircle_fMoveCircle h1 h2
  rw [pantsGlue_param P W hρ k h1 h2, pantsGlue_param P W hρ _ h3 h4, h, backRotation_param hσ]

/-- **The move `F`** of the sphere with four holes glued from two pairs of pants: the rotation that
takes every hole to the one before it. -/
def pantsMove : FMove P.Q a b c d where
  source := pantsPairGluing T hρ W a b c d
  target := pantsPairGluing T hρ W b c d a
  move := ⟨⟨Quot.mk _ (backRotation σ), 0⟩, backRotation σ, rfl, fun i => by
    obtain ⟨k, rfl⟩ := W.Q.numbering.surjective i
    refine ⟨_, backRotation_param hσ k, ?_⟩
    refine (congrArg ![b, c, d, a] (W.Q.numbering.symm_apply_apply _)).trans
      (.trans ?_ (congrArg ![a, b, c, d] (W.Q.numbering.symm_apply_apply k)).symm)
    fin_cases k <;> rfl⟩
  framing_eq_zero := rfl
  map_param := by
    refine ⟨backRotation σ, rfl, fun k h1 h2 t => ?_⟩
    rw [incl_pantsPairGluing, incl_pantsPairGluing]
    exact backRotation_pantsGlue hρ hσ h1 h2 t
  map_seams := by
    obtain ⟨S, -, hS⟩ := seamsEx RealFacts_h KnGood_h CircLaws_h Raw.ModelCover_h 3 P three_pos
    refine ⟨S, backRotation σ, rfl, fun k h1 h2 t => ?_, ?_⟩
    · rw [incl_pantsPairGluing, incl_pantsPairGluing]
      exact backRotation_pantsGlue hρ hσ h1 h2 t
    · rw [seamSet_pantsPairGluing T hρ W a b c d hS, seamSet_pantsPairGluing T hρ W b c d a hS]
      exact backRotation_image_iUnion_seamSet hσ

end ComplementaryLemmas
