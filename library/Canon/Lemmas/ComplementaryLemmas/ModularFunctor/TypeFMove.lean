import Canon.Lemmas.ComplementaryLemmas.ModularFunctor.PantsMove
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Reconstruction

/-!
# An elementary move of type `F`

## Main results

* `ComplementaryLemmas.isTypeF_rotationHom`: the rotation of the sphere with four holes, decomposed into
  two pairs of pants, is a move of type `F`.
* `ComplementaryLemmas.exists_isTypeF`: there is a move of type `F` of a sphere with four holes, and it
  takes every hole to the one before it.
-/

open Set Topology ExtendedSurface ModularFunctor StandardSurfaceConstruction
open ModularFunctor.LabelSet

noncomputable section

namespace ComplementaryLemmas

/-- The two components of `Q₀₀₂`. -/
abbrev pantsIndex (i : Fin 2) : QIndex ![0, 0, 2] := ⟨2, i⟩

/-- There are no other components. -/
theorem eq_pantsIndex (c : QIndex ![0, 0, 2]) : c = pantsIndex 0 ∨ c = pantsIndex 1 := by
  obtain ⟨t, i⟩ := c
  fin_cases t
  · exact (i : Fin 0).elim0
  · exact (i : Fin 0).elim0
  · change Fin 2 at i
    fin_cases i
    exacts [.inl rfl, .inr rfl]

/-- Two copies of a space, mapped to the union over the components of `Q₀₀₂`. -/
abbrev sumToSigma (X : Fin 3 → Type) : X 2 ⊕ X 2 → Σ c : QIndex ![0, 0, 2], X c.1 :=
  Sum.elim (fun x => ⟨pantsIndex 0, x⟩) fun x => ⟨pantsIndex 1, x⟩

/-- The two copies make up the union over the components of `Q₀₀₂`. -/
theorem bijective_sumToSigma (X : Fin 3 → Type) : Function.Bijective (sumToSigma X) := by
  constructor
  · rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
    · exact absurd (congrArg (fun c => (c.1.2 : ℕ)) h) (by simp)
    · exact absurd (congrArg (fun c => (c.1.2 : ℕ)) h) (by simp)
    · exact congrArg Sum.inr (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
  · rintro ⟨c, x⟩
    rcases eq_pantsIndex c with rfl | rfl
    exacts [⟨.inl x, rfl⟩, ⟨.inr x, rfl⟩]

/-- The union over the components of `Q₀₀₂` is two copies of a space. -/
def sumHomeoSigma (X : Fin 3 → Type) [∀ t, TopologicalSpace (X t)] :
    X 2 ⊕ X 2 ≃ₜ Σ c : QIndex ![0, 0, 2], X c.1 :=
  (Equiv.ofBijective _ (bijective_sumToSigma X)).toHomeomorphOfContinuousOpen
    (continuous_sumElim.2
      ⟨continuous_sigmaMk (σ := fun c : QIndex ![0, 0, 2] => X c.1) (i := pantsIndex 0),
        continuous_sigmaMk (σ := fun c : QIndex ![0, 0, 2] => X c.1) (i := pantsIndex 1)⟩)
    (isOpenMap_sum.2
      ⟨isOpenMap_sigmaMk (σ := fun c : QIndex ![0, 0, 2] => X c.1) (i := pantsIndex 0),
        isOpenMap_sigmaMk (σ := fun c : QIndex ![0, 0, 2] => X c.1) (i := pantsIndex 1)⟩)

/-- The first part. -/
theorem sumHomeoSigma_symm_zero (X : Fin 3 → Type) [∀ t, TopologicalSpace (X t)] (x : X 2) :
    (sumHomeoSigma X).symm ⟨pantsIndex 0, x⟩ = .inl x :=
  (Homeomorph.symm_apply_eq _).2 rfl

/-- The second part. -/
theorem sumHomeoSigma_symm_one (X : Fin 3 → Type) [∀ t, TopologicalSpace (X t)] (x : X 2) :
    (sumHomeoSigma X).symm ⟨pantsIndex 1, x⟩ = .inr x :=
  (Homeomorph.symm_apply_eq _).2 rfl

/-- The disc, the annulus and the pair of pants. -/
abbrev stdPiece (t : Fin 3) : StandardSurface ((t : ℕ) + 1) := (family t).Q

/-- The chosen pair of pants. -/
abbrev stdPants : StdS 3 := family 2

variable (T : TwoPants stdPants)

include T in
/-- The homology of two pairs of pants is that of the two parts. -/
theorem iSup_range_realH1Map_sigmaMk : ⨆ c : QIndex ![0, 0, 2], LinearMap.range (realH1Map
    (ContinuousMap.sigmaMk (X := fun c : QIndex ![0, 0, 2] => (stdPiece c.1).carrier) c)) = ⊤ := by
  let _ : ModularFunctor.LabelSet Unit := ⟨id, fun _ => rfl, (), rfl⟩
  have h1 := (T.isDisjointUnionVia Unit ()).1.1
  unfold realH1MapHomeomorph at h1
  erw [T.lagrangian_eq_top, Submodule.map_top, CapGlue.range_homeo, disjointUnionLagrangian,
    stdPants.lag, Submodule.map_top, Submodule.map_top] at h1
  replace h1 : (⊤ : Submodule ℝ (realH1 ((stdPiece 2).carrier ⊕ (stdPiece 2).carrier))) =
      LinearMap.range (realH1Map ⟨Sum.inl, continuous_inl⟩) ⊔
        LinearMap.range (realH1Map ⟨Sum.inr, continuous_inr⟩) := h1
  have h2 := CapGlue.range_homeo (sumHomeoSigma fun t => (stdPiece t).carrier)
  rw [← Submodule.map_top, h1, Submodule.map_sup, ← LinearMap.range_comp, ← LinearMap.range_comp,
    ← realH1Map_comp, ← realH1Map_comp] at h2
  exact top_unique (h2.symm.trans_le (sup_le (le_iSup_of_le (pantsIndex 0) le_rfl)
    (le_iSup_of_le (pantsIndex 1) le_rfl)))

/-- The circles of two pairs of pants, over the components of `Q₀₀₂`. -/
def sigmaCircle :
    (Σ c : QIndex ![0, 0, 2], (stdPiece c.1).boundaryIndex) ≃ T.surface.boundaryIndex :=
  (Equiv.ofBijective _ (bijective_sumToSigma fun t => (stdPiece t).boundaryIndex)).symm.trans
    T.circle

/-- The circles of the first pair of pants. -/
theorem sigmaCircle_zero (b : (stdPiece 2).boundaryIndex) :
    sigmaCircle T ⟨pantsIndex 0, b⟩ = T.circle (.inl b) :=
  congrArg T.circle ((Equiv.symm_apply_eq _).2 rfl)

/-- The circles of the second pair of pants. -/
theorem sigmaCircle_one (b : (stdPiece 2).boundaryIndex) :
    sigmaCircle T ⟨pantsIndex 1, b⟩ = T.circle (.inr b) :=
  congrArg T.circle ((Equiv.symm_apply_eq _).2 rfl)

/-- Two pairs of pants, as a surface `Q₀₀₂`. -/
def twoPantsQSurface : QSurface stdPiece ![0, 0, 2] where
  toExtendedSurface := T.surface
  split := T.split.trans (sumHomeoSigma fun t => (stdPiece t).carrier)
  circle := sigmaCircle T
  isSigmaUnionVia := by
    let _ : ModularFunctor.LabelSet Unit := ⟨id, fun _ => rfl, (), rfl⟩
    refine ⟨fun c b t => ?_, ?_, fun c => ?_, fun c x y => ?_, fun c c' _ x y => ?_⟩
    · rcases eq_pantsIndex c with rfl | rfl
      · rw [sigmaCircle_zero]
        exact congrArg (sumHomeoSigma fun t => (stdPiece t).carrier) (T.split_param (.inl b) t)
      · rw [sigmaCircle_one]
        exact congrArg (sumHomeoSigma fun t => (stdPiece t).carrier) (T.split_param (.inr b) t)
    · unfold realH1MapHomeomorph
      rw [T.lagrangian_eq_top, Submodule.map_top, CapGlue.range_homeo,
        ← iSup_range_realH1Map_sigmaMk T]
      refine iSup_congr fun c => ?_
      rw [(family c.1).lag, Submodule.map_top]
    · obtain ⟨-, -, -, -, h0, h1, -⟩ := (T.isDisjointUnionVia Unit ()).1
      rcases eq_pantsIndex c with rfl | rfl
      · exact (congrArg (IsOrientationPreserving stdPants.Q.toExtendedSurface T.surface)
          (ContinuousMap.ext fun x => congrArg T.split.symm
            (sumHomeoSigma_symm_zero (fun t => (stdPiece t).carrier) x))).mpr h0
      · exact (congrArg (IsOrientationPreserving stdPants.Q.toExtendedSurface T.surface)
          (ContinuousMap.ext fun x => congrArg T.split.symm
            (sumHomeoSigma_symm_one (fun t => (stdPiece t).carrier) x))).mpr h1
    · erw [T.form_eq_zero, (stdPiece c.1).form_eq_zero]
      rfl
    · erw [T.form_eq_zero]
      rfl

open scoped Classical in
/-- The first circles of the two pairs of pants are glued. -/
theorem glueSwap_pieceCircle : T.glueSwap ((twoPantsQSurface T).pieceCircle (pantsIndex 0) 0) =
    (twoPantsQSurface T).pieceCircle (pantsIndex 1) 0 := by
  refine (congrArg T.glueSwap (sigmaCircle_zero T _)).trans (.trans ?_ (sigmaCircle_one T _).symm)
  exact Equiv.swap_apply_left _ _

variable {L : Type} [ModularFunctor.LabelSet L] {ρ : Auto stdPants} (hρ : IsRot stdPants ρ)
  (W : StdS 4)

/-- The sphere with four holes, as a gluing of two pairs of pants. -/
def twoPantsQGluing : QGluing (twoPantsQSurface T) W.Q.toExtendedSurface where
  perm := T.glueSwap
  equiv := T.glueEquiv W hρ
  isGluingVia := T.isGluingVia W hρ

/-- The two pairs of pants in the sphere with four holes. -/
theorem piece_twoPantsQGluing (y : (stdPiece 2).carrier ⊕ (stdPiece 2).carrier) :
    Sum.elim ((twoPantsQGluing T hρ W).piece (pantsIndex 0))
      ((twoPantsQGluing T hρ W).piece (pantsIndex 1)) y = pantsGlue stdPants ρ W y := by
  have h := (T.glueEquiv_symm_gluingMap W hρ (T.split.symm y)).trans
    (congrArg (pantsGlue stdPants ρ W) (T.split.apply_symm_apply y))
  refine .trans ?_ h
  rcases y with y | y
  exacts [congrArg (fun z => (T.glueEquiv W hρ).symm (T.surface.gluingMap T.glueSwap
      (T.split.symm z))) (sumHomeoSigma_symm_zero (fun t => (stdPiece t).carrier) y),
    congrArg (fun z => (T.glueEquiv W hρ).symm (T.surface.gluingMap T.glueSwap
      (T.split.symm z))) (sumHomeoSigma_symm_one (fun t => (stdPiece t).carrier) y)]

variable {W} {σ : Auto W} (hσ : IsRot W σ)

variable (L) in
/-- The rotation of the sphere with four holes, all of whose circles have the label `1`. -/
def rotationHom : (W.Q.labeled fun _ => (one : L)).Hom (W.Q.labeled fun _ => one) :=
  ⟨⟨Quot.mk _ (backRotation σ), 0⟩, backRotation σ, rfl, fun i => by
    obtain ⟨k, rfl⟩ := W.Q.numbering.surjective i
    exact ⟨_, backRotation_param hσ k, rfl⟩⟩

/-- **A move of type `F`**: the rotation of the sphere with four holes. -/
theorem isTypeF_rotationHom : Reconstruction.IsTypeF (twoPantsQGluing T hρ W)
    (twoPantsQGluing T hρ W) (rotationHom L hσ) := by
  refine ⟨rfl, backRotation σ, rfl, (0 : Fin 2), (1 : Fin 2), ⟨?_, ?_⟩, ?_, ?_, ?_,
    pantsMove T hρ one one one one hσ, backRotation σ, rfl, fun y z h => ?_⟩
  · rintro ⟨c, hc⟩
    rcases eq_pantsIndex c with rfl | rfl
    exacts [absurd (.inl rfl) hc, absurd (.inr rfl) hc]
  · rintro ⟨c, hc⟩
    rcases eq_pantsIndex c with rfl | rfl
    exacts [absurd (.inl rfl) hc, absurd (.inr rfl) hc]
  · exact (by decide : (0 : Fin 2) ≠ 1)
  · exact glueSwap_pieceCircle T
  · exact glueSwap_pieceCircle T
  · erw [piece_twoPantsQGluing T hρ W y, piece_twoPantsQGluing T hρ W z]
    refine (congrArg (backRotation σ).toHomeomorph ?_).trans (h.trans ?_)
    exacts [(incl_pantsPairGluing T hρ W one one one one y).symm,
      incl_pantsPairGluing T hρ W one one one one z]

variable (L) in
/-- There is a move of type `F` of a sphere with four holes, and it takes every hole to the one
before it. -/
theorem exists_isTypeF : ∃ (Q : QSurface stdPiece ![0, 0, 2]) (W : StandardSurface 4)
    (p : QGluing Q (W.labeled fun _ => (one : L)).toExtendedSurface)
    (g : (W.labeled fun _ => (one : L)).Hom (W.labeled fun _ => one)),
    Reconstruction.IsTypeF p p g ∧
      ∃ h : Homeo W.toExtendedSurface W.toExtendedSurface,
        (Quot.mk _ h : MappingClass _ _) = g.toExtendedMorphism.mappingClass ∧
          W.PermutesBoundary (finRotate 4).symm h := by
  have hrot := rotEx (simpPos RealFacts_h) RealFacts_h KnGood_h Raw.ModelCover_h
  obtain ⟨T⟩ := nonempty_twoPants stdPants
  obtain ⟨ρ, hρ⟩ := hrot 3 stdPants three_pos
  obtain ⟨σ, hσ⟩ := hrot 4 (family 3) four_pos
  exact ⟨twoPantsQSurface T, (family 3).Q, twoPantsQGluing T hρ (family 3), rotationHom L hσ,
    isTypeF_rotationHom T hρ hσ, backRotation σ, rfl, backRotation_param hσ⟩

end ComplementaryLemmas
