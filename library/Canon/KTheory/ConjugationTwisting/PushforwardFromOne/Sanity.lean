/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ConjugationTwisting.PushforwardFromOne
import Canon.Lemmas.KTheory.FHT.CirclePushforward
import Canon.Lemmas.KTheory.FHT.FinitePushforward
import Canon.Lemmas.KTheory.FHT.FixedPointCharacters
import Canon.Lemmas.KTheory.FHT.PushforwardOfRepresentation
import Canon.Lemmas.KTheory.PushForward.Opposite

/-!
# Tests for `Canon.KTheory.ConjugationTwisting.PushforwardFromOne`

The push-forward of a class: it is unique for every compact group, a homomorphism, and changes its
sign with the orientation; each class has one without a twisting and, on a simply connected group,
for the twistings of all non-zero levels.  For a finite group it is carried by the identity element,
where its rank is that of the class up to the sign of the spinors.  For the circle it is the Thom
homomorphism of the plane, in polar coordinates.

The push-forward of a representation: it is unique for every compact group and depends only on the
character; without a twisting, and for the twistings of all non-zero levels of a simply connected
group, the continuous representations have one and no others.  It is a homomorphism of the
representation ring, and changes its sign with the orientation.  Its value at the identity element
has the character of the representation times that of the even minus the odd spinors, and for a
finite group it vanishes elsewhere.
-/

noncomputable section

open KTheory ConjugationTwisting CompactOperatorBundle FurtherNotions.RepresentationClass
open scoped Matrix.Norms.L2Operator

namespace KTheory.PushforwardFromOneTests

section tube

variable {G V X Y Z H H' P Q : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [MulAction G V]
  [ContinuousSMul G V] {q : V → ℝ} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] [TopologicalSpace Z] [T2Space Z]
  [MulAction G Z] [ContinuousSMul G Z] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P] [NormedAddCommGroup H']
  [InnerProductSpace ℂ H'] [CompleteSpace H'] [Nontrivial H'] [TopologicalSpace Q] [MulAction G Q]
  {τ : CompactOperatorBundle G X H P} {σ : CompactOperatorBundle G Y H' Q}

/-- Opposite spinors give the opposite push-forward along a tube. -/
theorem tubularPushforward_opposite (b : EquivariantMap G Z X) (j : EquivariantMap G (Y × V) Z)
    (hj : Topology.IsOpenEmbedding j.1)
    (κ : Pairing σ (trivialTwisting G V ℂ)
      (τ.pullback (⟨b.1.comp j.1, fun g y => (congrArg b.1 (j.2 g y)).trans (b.2 g (j.1 y))⟩ :
        EquivariantMap G (Y × V) X))
      (⟨ContinuousMap.id _, fun _ _ => rfl⟩ : EquivariantMap G (Y × V) (Y × V)))
    (S : SpinorModule G V q) (c : σ.twistedK) :
    τ.tubularPushforward b j hj κ S.opposite c = -τ.tubularPushforward b j hj κ S c := by
  have e : S.opposite.compactThomClass = -S.compactThomClass := Subtype.ext S.thomClass_opposite
  have h := (congrArg (κ.exteriorProduct IsHomeomorph.id c) e).trans
    ((κ.exteriorProduct IsHomeomorph.id c).map_neg S.compactThomClass)
  exact (congrArg (τ.twistedPushOpen _ b j (fun _ => rfl) hj) h).trans (map_neg _ _)

end tube

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

/-! ### The push-forward of a class -/

section compact

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G] {d : ℕ} {H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G (Conjugation G) H P} {S : SpinorModule G (ThomSpace G d) thomForm}
  {c : (fibreTwisting τ).twistedK} {x y : τ.TwistedKDegree d}

/-- **The push-forward does not depend on the tube and the identification along it**: each class at
the identity element of a compact group has at most one. -/
theorem isFibrePushforward_unique (hx : IsFibrePushforward S c x)
    (hy : IsFibrePushforward S c y) : x = y :=
  hx.unique hy

/-- **Without a twisting each class has exactly one push-forward.** -/
theorem existsUnique_isFibrePushforward_trivialTwisting
    (S : SpinorModule G (ThomSpace G d) thomForm)
    (c : (fibreTwisting (trivialTwisting G (Conjugation G) H)).twistedK) :
    ∃! x, IsFibrePushforward S c x :=
  ConjugationTwisting.existsUnique_isFibrePushforward_trivialTwisting S c

/-- **The push-forward is a homomorphism**, which is defined as soon as one class has a
push-forward. -/
theorem exists_addMonoidHom (h : IsFibrePushforward S c x) :
    ∃ Ψ : (fibreTwisting τ).twistedK →+ τ.TwistedKDegree d,
      ∀ c y, IsFibrePushforward S c y ↔ y = Ψ c :=
  h.exists_addMonoidHom

/-- **Opposite spinors give the opposite class.** -/
theorem isFibrePushforward_opposite (h : IsFibrePushforward S c x) :
    IsFibrePushforward S.opposite c (-x) :=
  h.elim fun j h => h.elim fun hj h => h.elim fun κ h =>
    ⟨j, hj, κ, h.1, h.2.1, (tubularPushforward_opposite (EquivariantMap.fst :
      EquivariantMap G (Suspended G (Conjugation G) d) (Conjugation G)) j hj κ S c).trans
        (congrArg Neg.neg h.2.2)⟩

end compact

section circle

variable {S : SpinorModule CircleMatrices (ThomSpace CircleMatrices 1) thomForm}
  {c : (fibreTwisting (trivialTwisting CircleMatrices (Conjugation CircleMatrices) ℂ)).twistedK}
  {x : (trivialTwisting CircleMatrices (Conjugation CircleMatrices) ℂ).TwistedKDegree 1}

/-- **For the circle the push-forward is the Thom homomorphism of the plane**, which the circle
times a line fills but for the origin, in polar coordinates. -/
theorem isThomImage_polar (h : IsFibrePushforward S c x) :
    (trivialTwisting CircleMatrices (Conjugation CircleMatrices) ℂ).IsThomImage
      (Conjugation.oneMap (FixedPoint CircleMatrices)) S c.1
      (isBundleMap_polar.push isOpenEmbedding_polarMap x.val) := by
  have hκ := exists_circleIso (ρ := Homeomorph.refl _) rfl
  refine hκ.elim fun κ hκ => exists_arctan_eq.elim fun f hf => ?_
  have hy : IsFibrePushforward S c ((trivialTwisting CircleMatrices (Conjugation CircleMatrices)
      ℂ).tubularPushforward (EquivariantMap.fst : EquivariantMap CircleMatrices (Suspended
        CircleMatrices (Conjugation CircleMatrices) 1) (Conjugation CircleMatrices))
      (circleTube (Homeomorph.refl _)) (isOpenEmbedding_circleTube _) κ S c) :=
    ⟨circleTube (Homeomorph.refl _), isOpenEmbedding_circleTube _, κ,
      ⟨fun A => f (A.out.out 0 0).im, hf.1.comp (Complex.continuous_im.comp
        ((continuous_out_out (G := CircleMatrices)).matrix_elem 0 0)), fun y =>
          ⟨(hf.2 _).1, rfl, toMatrix_circleTube (fun t => (hf.2 t).2) _ y⟩⟩, hκ, rfl⟩
  rw [h.unique hy]
  have hid : IsBundleMap (trivialTwisting CircleMatrices (ThomSpace CircleMatrices 1) ℂ)
      (trivialTwisting CircleMatrices (ThomSpace CircleMatrices 1) ℂ) (Homeomorph.refl _) id :=
    ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  exact ConjugationTwisting.isThomImage_polar hid (push_id hid _) c
    ⟨κ, isTubularPushforward_tubularPushforward _ κ S c⟩

end circle

section finite

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [Finite G] {P : Type*} [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G (Conjugation G) ℂ P}

set_option synthInstance.maxHeartbeats 100000 in
-- the frames of the pull-backs carry their actions through several layers of products
/-- **The push-forward from the identity element of a finite group is carried by this element**: for
a twisting by `ℂ` its rank there is that of the class, up to the sign of the spinors, and zero at
the other elements. -/
theorem exists_isFibrePushforward_rankAt (S : SpinorModule G (ThomSpace G 0) thomForm)
    (i : Fin (2 ^ S.m)) {c : (fibreTwisting τ).twistedK} {k : ℂ}
    (hc : ∀ p, (fibreTwisting τ).rankAt p c.1 = k) :
    ∃ x, IsFibrePushforward S c x ∧ ∀ q : τ.PullbackFrames (EquivariantMap.fst :
      EquivariantMap G (Suspended G (Conjugation G) 0) (Conjugation G)),
        (τ.suspension 0).rankAt q x.1 =
          if q.1.1.1.out = 1 then k * (if S.even i then 1 else -1) else 0 := by
  refine (exists_tube_of_finite τ 0).elim fun j h => h.elim fun hj h => h.elim fun κ h => ?_
  refine ⟨_, ⟨j, hj, κ, h.1, h.2, rfl⟩, fun q =>
    rankAt_tubularPushforward_of_finite hj (fun y => ?_) i q hc rfl⟩
  exact h.1.elim fun f hf => eq_one_of_toMatrix_eq_exp (hf.2 y).2.2

end finite

/-! ### The push-forward of a representation -/

section representation

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G] {d : ℕ} {H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G (Conjugation G) H P} {μ : MultiplicationIso τ}
  {S : SpinOrientation G d} {k l m : ℕ} {V : G →* Matrix (Fin k) (Fin k) ℂ}
  {W : G →* Matrix (Fin l) (Fin l) ℂ} {U : G →* Matrix (Fin m) (Fin m) ℂ} {x y : τ.TwistedKDegree d}

/-- **The push-forward is a homomorphism of the representation ring**, which is defined as soon as
one representation has a push-forward. -/
theorem exists_representationRing (h : IsPushforwardFromOne μ S V x) :
    ∃ Ψ : equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ)) →+ τ.TwistedKDegree d,
      ∀ {l : ℕ} (W : G →* Matrix (Fin l) (Fin l) ℂ) (hW : Continuous W) (y : τ.TwistedKDegree d),
        IsPushforwardFromOne μ S W y ↔
          y = Ψ (equivariantK0.of (EquivariantIdempotent.ofRep 1 W hW)) :=
  h.exists_representationRing

/-- A representation that has a push-forward is continuous. -/
theorem continuous_of_isPushforwardFromOne (h : IsPushforwardFromOne μ S V x) : Continuous V :=
  h.continuous

/-- **A representation has at most one push-forward**, and it depends only on the character. -/
theorem isPushforwardFromOne_unique (hx : IsPushforwardFromOne μ S V x)
    (hy : IsPushforwardFromOne μ S W y) (h : ∀ g, (V g).trace = (W g).trace) : x = y :=
  hx.unique hy h

/-- **The push-forward of a direct sum is the sum of the push-forwards.** -/
theorem isPushforwardFromOne_add (hx : IsPushforwardFromOne μ S V x)
    (hy : IsPushforwardFromOne μ S W y) (hU : Continuous U)
    (h : ∀ g, (U g).trace = (V g).trace + (W g).trace) : IsPushforwardFromOne μ S U (x + y) := by
  have hV := continuous_of_isPushforwardFromOne hx
  have hW := continuous_of_isPushforwardFromOne hy
  refine (exists_representationRing hx).elim fun Ψ hΨ => (hΨ U hU _).2 ?_
  rw [(hΨ V hV x).1 hx, (hΨ W hW y).1 hy, ← map_add]
  refine congrArg Ψ (equivariantK0.eq_of_character_eq fun g => ?_)
  rw [map_add, equivariantK0.character_of_ofRep, equivariantK0.character_of_ofRep,
    equivariantK0.character_of_ofRep, h]

/-- **Opposite spinors give the opposite class.** -/
theorem isPushforwardFromOne_opposite (h : IsPushforwardFromOne μ S V x) :
    IsPushforwardFromOne μ { S with lie := S.lie.opposite } V (-x) :=
  (isPushforwardFromOne_iff_isFibreClass.1 h).elim fun c h =>
    isPushforwardFromOne_iff_isFibreClass.2 ⟨c, h.1, isFibrePushforward_opposite h.2⟩

/-- **Without a twisting the continuous representations have exactly one push-forward**, and no
others have one. -/
theorem existsUnique_isPushforwardFromOne_trivialTwisting
    (μ : MultiplicationIso (trivialTwisting G (Conjugation G) H)) (S : SpinOrientation G d) :
    (∃! x, IsPushforwardFromOne μ S V x) ↔ Continuous V :=
  existsUnique_isPushforwardFromOne_iff (existsUnique_isFibrePushforward_trivialTwisting S.lie)

/-- **The value at the identity element** of the push-forward of a representation has its character
times that of the even minus the odd spinors. -/
theorem character_restrictPoint {τ : CompactOperatorBundle G (Conjugation G) ℂ P}
    {μ : MultiplicationIso τ} {x : τ.TwistedKDegree d} (h : IsPushforwardFromOne μ S V x)
    {q : τ.PullbackFrames (EquivariantMap.fst :
      EquivariantMap G (Suspended G (Conjugation G) d) (Conjugation G))}
    (hq : q.1.1 = (Conjugation.mk 1, 0)) (hG : ∀ g : G, g • q.1.1 = q.1.1) (g : G) :
    equivariantK0.character g ((τ.suspension d).restrictPoint q hG x.val) =
      (V g).trace * ∑ i, if S.lie.even i then S.lie.rep g i i else -S.lie.rep g i i := by
  refine (isPushforwardFromOne_iff_isFibreClass.1 h).elim fun c h => h.2.elim fun j h' =>
    h'.elim fun hj h' => h'.elim fun κ h' =>
      ((fibreTwisting τ).surjective_proj default).elim fun p _ => ?_
  have h1 := character_restrictPoint_tubularPushforward (b := (EquivariantMap.fst :
    EquivariantMap G (Suspended G (Conjugation G) d) (Conjugation G))) hj κ S.lie c (p := p)
    (fun _ => Subsingleton.elim _ _) smul_zero_thomSpace hG
    ((apply_zero_of_exp (h'.1.elim fun f hf => ⟨f, fun y => (hf.2 y).2⟩) _).trans hq.symm) g
  have h2 := (trace_eq_character_restrictPoint h.1 p g).symm
  exact (congrArg (fun x : τ.TwistedKDegree d => equivariantK0.character g
    ((τ.suspension d).restrictPoint q hG x.val)) h'.2.2.symm).trans (h1.trans (congrArg (· * _) h2))

end representation

section finite

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [Finite G] {P : Type*} [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G (Conjugation G) ℂ P}

set_option synthInstance.maxHeartbeats 100000 in
-- the frames of the pull-backs carry their actions through several layers of products
/-- **The push-forward of a representation of a finite group is carried by the identity element**,
where its rank is the dimension of the representation up to the sign of the spinors. -/
theorem exists_isPushforwardFromOne_rankAt (μ : MultiplicationIso τ) (S : SpinOrientation G 0)
    (i : Fin (2 ^ S.lie.m)) {k : ℕ} (V : G →* Matrix (Fin k) (Fin k) ℂ) :
    ∃ x, IsPushforwardFromOne μ S V x ∧ ∀ q : τ.PullbackFrames (EquivariantMap.fst :
      EquivariantMap G (Suspended G (Conjugation G) 0) (Conjugation G)),
        (τ.suspension 0).rankAt q x.1 =
          if q.1.1.1.out = 1 then (k : ℂ) * (if S.lie.even i then 1 else -1) else 0 := by
  refine (existsUnique_isFibreClass (V := V) μ continuous_of_discreteTopology).exists.elim
    fun c hc => ?_
  have hr : ∀ p, (fibreTwisting τ).rankAt p c.1 = k := hc.elim fun p h => h.elim fun π h =>
    h.elim fun w h => h.elim fun W h => h.2.2.2.2.2.rankAt_eq
  exact (exists_isFibrePushforward_rankAt S.lie i hr).elim fun x hx =>
    ⟨x, isPushforwardFromOne_iff_isFibreClass.2 ⟨c, hc, hx.1⟩, hx.2⟩

end finite

section simplyConnected

open LieAlgebra LieAlgebra.IsKilling QuantumGroup

variable {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G] {L : Type} [LieRing L] [LieAlgebra ℂ L] [LieAlgebra.IsKilling ℂ L]
  [FiniteDimensional ℂ L] {φ : L →ₗ[ℂ] Matrix n n ℂ} {H : LieSubalgebra ℂ L}
  [H.IsCartanSubalgebra] [LieModule.IsTriangularizable ℂ H L] {b : (rootSystem H).Base} {r : ℕ}
  {N : Fin r → ℕ} {C : ∀ j, CartanDatum (Fin (N j))} {e : (Σ j, Fin (N j)) ≃ ↥b.support}
  {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
  {P : Type} [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G (Conjugation G) K P}

/-- **On a simply connected group every class at the identity element has exactly one
push-forward**, for a multiplicative twisting of a level that is nowhere zero. -/
theorem existsUnique_isFibrePushforward (h : IsAdaptedDecomposition G φ H b C e)
    (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ) {ℓ : Fin r → ℤ} (hℓ : ∀ j, ℓ j ≠ 0)
    (hτ : HasLevel φ H C e τ ℓ) (μ : MultiplicationIso τ) {d : ℕ}
    (S : SpinorModule G (ThomSpace G d) thomForm) (c : (fibreTwisting τ).twistedK) :
    ∃! x, IsFibrePushforward S c x :=
  ConjugationTwisting.existsUnique_isFibrePushforward h hG hℓ hτ μ S c

/-- **On a simply connected group the continuous representations have exactly one push-forward**,
for a multiplicative twisting of a level that is nowhere zero, and no others have one. -/
theorem existsUnique_isPushforwardFromOne (h : IsAdaptedDecomposition G φ H b C e)
    (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ) {ℓ : Fin r → ℤ} (hℓ : ∀ j, ℓ j ≠ 0)
    (hτ : HasLevel φ H C e τ ℓ) (μ : MultiplicationIso τ) {d k : ℕ} (S : SpinOrientation G d)
    (V : G →* Matrix (Fin k) (Fin k) ℂ) :
    (∃! x, IsPushforwardFromOne μ S V x) ↔ Continuous V :=
  ConjugationTwisting.existsUnique_isPushforwardFromOne h hG hℓ hτ μ S V

end simplyConnected

end KTheory.PushforwardFromOneTests

end
