import Canon.AlgebraicGeometry.Spectral.AffineLine.TensorPowers
import Canon.Lemmas.ComplementaryLemmas.Spectral.Corepresented

/-!
# The underlying functor of maps out of powers

The functor `(B, ⟨n⟩) ↦ Map(M⟨n⟩, B)` has the underlying functor `B ↦ Map(M⟨1⟩, B)`.

## Main results

* `ComplementaryLemmas.isFiberHomotopyEquiv_of_isPullback`
* `ComplementaryLemmas.exists_isFiberHomotopyEquiv_underlyingFunctor`
* `ComplementaryLemmas.exists_isFiberHomotopyEquiv_mapsFrom`
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory Simplicial SSet

namespace ComplementaryLemmas

/-- An equivalence over a base restricts to an equivalence over another base. -/
theorem isFiberHomotopyEquiv_of_isPullback {B Q T T' U U' : SSet.{u}} {p : T ⟶ B} {p' : T' ⟶ B}
    {f : T ⟶ T'} (h : IsFiberHomotopyEquiv p p' f) {a : Q ⟶ B} {i : U ⟶ T} {π : U ⟶ Q}
    {i' : U' ⟶ T'} {π' : U' ⟶ Q} (hU : IsPullback i π p a) (hU' : IsPullback i' π' p' a) :
    IsFiberHomotopyEquiv π π' (hU'.lift (i ≫ f) π (by rw [Category.assoc, h.1, hU.w])) := by
  obtain ⟨hf, g, hg, ⟨H, hH⟩, K, hK⟩ := h
  refine ⟨hU'.lift_snd _ _ _, hU.lift (i' ≫ g) π' (by rw [Category.assoc, hg, hU'.w]),
    hU.lift_snd _ _ _, ⟨InfinityCat.homotopyOfCylinder (hU.lift (i ▷ Δ[1] ≫ H.h) (fst _ _ ≫ π)
      (by rw [Category.assoc, hH, whiskerRight_fst_assoc, hU.w, Category.assoc])) ?_ ?_,
        hU.lift_snd _ _ _⟩,
    InfinityCat.homotopyOfCylinder (hU'.lift (i' ▷ Δ[1] ≫ K.h) (fst _ _ ≫ π')
      (by rw [Category.assoc, hK, whiskerRight_fst_assoc, hU'.w, Category.assoc])) ?_ ?_,
    hU'.lift_snd _ _ _⟩
  · apply hU.hom_ext
    · rw [Category.assoc, hU.lift_fst, ι₀_comp_assoc, H.h₀, Category.assoc, hU.lift_fst,
        hU'.lift_fst_assoc, Category.assoc]
    · rw [Category.assoc, hU.lift_snd, ι₀_fst_assoc, Category.assoc, hU.lift_snd, hU'.lift_snd]
  · apply hU.hom_ext
    · rw [Category.assoc, hU.lift_fst, ι₁_comp_assoc, H.h₁, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, hU.lift_snd, ι₁_fst_assoc, Category.id_comp]
  · apply hU'.hom_ext
    · rw [Category.assoc, hU'.lift_fst, ι₀_comp_assoc, K.h₀, Category.assoc, hU'.lift_fst,
        hU.lift_fst_assoc, Category.assoc]
    · rw [Category.assoc, hU'.lift_snd, ι₀_fst_assoc, Category.assoc, hU'.lift_snd, hU.lift_snd]
  · apply hU'.hom_ext
    · rw [Category.assoc, hU'.lift_fst, ι₁_comp_assoc, K.h₁, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, hU'.lift_snd, ι₁_fst_assoc, Category.id_comp]

variable {Q T T' : SSet.{u}}

/-- The underlying functor is the restriction to `Q × {⟨1⟩}`. -/
theorem isPullback_underlyingFunctor (p : T ⟶ Q ⊗ nerve (AsSmall.{u} FinBasedSet.Skel)) :
    IsPullback (pullback.fst _ _ : underlyingSpace p ⟶ T) (underlyingFunctor p) p
      (lift (𝟙 Q) (SSet.const (finPointedVertex 1))) := by
  have h : (pullback.fst _ _ : underlyingSpace p ⟶ T) ≫ p ≫ snd _ _ =
      SSet.const (finPointedVertex 1) := by
    rw [pullback.condition, comp_const]
  have hs {W : SSet.{u}} (a : W ⟶ T) (b : W ⟶ Q)
      (w : a ≫ p = b ≫ lift (𝟙 Q) (SSet.const (finPointedVertex 1))) :
      a ≫ p ≫ snd _ _ =
        stdSimplex.isTerminalObj₀.from W ≫ SSet.const (X := Δ[0]) (finPointedVertex 1) := by
    rw [reassoc_of% w, lift_snd, comp_const, comp_const]
  refine ⟨⟨CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s => pullback.lift s.fst (stdSimplex.isTerminalObj₀.from _) (hs _ _ s.condition))
    (fun s => pullback.lift_fst _ _ _) (fun s => ?_) (fun s m h₁ h₂ => ?_)⟩⟩
  · simp only [underlyingFunctor, Category.assoc, lift_fst, Category.comp_id]
  · simp only [Category.assoc, lift_snd, comp_const, h]
  · have w := s.condition =≫ fst _ _
    simp only [Category.assoc, lift_fst, Category.comp_id] at w
    exact (pullback.lift_fst_assoc _ _ _ _).trans w
  · exact pullback.hom_ext (h₁.trans (pullback.lift_fst _ _ _).symm)
      (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- An equivalence over `Q × N(Fin∗)` gives an equivalence of underlying functors. -/
theorem exists_isFiberHomotopyEquiv_underlyingFunctor
    {p : T ⟶ Q ⊗ nerve (AsSmall.{u} FinBasedSet.Skel)}
    {p' : T' ⟶ Q ⊗ nerve (AsSmall.{u} FinBasedSet.Skel)} {f : T ⟶ T'}
    (h : IsFiberHomotopyEquiv p p' f) : ∃ g : underlyingSpace p ⟶ underlyingSpace p',
      IsFiberHomotopyEquiv (underlyingFunctor p) (underlyingFunctor p') g :=
  ⟨_, isFiberHomotopyEquiv_of_isPullback h (isPullback_underlyingFunctor p)
    (isPullback_underlyingFunctor p')⟩

/-- The underlying functor of `(B, ⟨n⟩) ↦ Map(M⟨n⟩, B)` is corepresented by `M⟨1⟩`. -/
theorem exists_isFiberHomotopyEquiv_mapsFrom [Quasicategory Q]
    (M : nerve (AsSmall.{u} FinBasedSet.Skel)ᵒᵖ ⟶ Q) :
    ∃ g : underlyingSpace (mapsFrom M) ⟶ underSpace Q (M.app _ (finPointedOpVertex 1)),
      IsFiberHomotopyEquiv (underlyingFunctor (mapsFrom M)) (corepresented Q _) g := by
  refine exists_isFiberHomotopyEquiv_twistedArrows (i := pullback.fst _ _ ≫ pullback.fst _ _) ?_
  have h := (isPullback_underlyingFunctor (mapsFrom M)).paste_horiz
    (IsPullback.of_hasPullback (twistedDiagonal Q) (lift (snd Q
      (nerve (AsSmall.{u} FinBasedSet.Skel)) ≫ nerveReverse _ ≫ opFunctor.map M) (fst _ _)))
  have e : lift (𝟙 Q) (SSet.const (finPointedVertex 1)) ≫ lift (snd Q
      (nerve (AsSmall.{u} FinBasedSet.Skel)) ≫ nerveReverse _ ≫ opFunctor.map M) (fst _ _) =
      lift (SSet.const (opObjEquiv.symm (M.app _ (finPointedOpVertex 1)))) (𝟙 Q) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, lift_snd_assoc, lift_fst, const_comp]
      refine congrArg SSet.const (congrArg (fun v => opObjEquiv.symm (M.app _ v)) ?_)
      exact ComposableArrows.ext₀ rfl
    · rw [Category.assoc, lift_snd, lift_fst, lift_snd]
  exact e ▸ h

end ComplementaryLemmas

end
