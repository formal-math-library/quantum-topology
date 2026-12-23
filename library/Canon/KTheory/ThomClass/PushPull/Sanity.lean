/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ThomClass.PushPull
import Canon.KTheory.ThomClass.Pushforward.Sanity
import Canon.KTheory.TwistedPairing.MoritaEquivalence.Sanity
import Canon.Lemmas.KTheory.HomotopyInvariance.Identification
import Canon.Lemmas.KTheory.PushForward.CopiesPullback
import Canon.Lemmas.KTheory.PushForward.IdentityOrientation
import Canon.Lemmas.KTheory.PushForward.MoritaPullback

/-!
# Tests for `Canon.KTheory.ThomClass.PushPull`

The twistings of a correspondence are identified exactly when their pull-backs to the middle space
are Morita equivalent.  Trivial twistings are identified, whatever the dimensions of their fibres;
the twisting of a point by the Pauli matrices is not identified with a trivial one.  The map of a
correspondence is pull-back when the second map is the identity, pull-back and extension by zero
when it is an open embedding, and pull-back and the Thom homomorphism when it is a zero section.
The identity correspondence acts as the identity, and that of two copies of a space multiplies by
two.
-/

noncomputable section

open Topology

namespace KTheory.PushPullSanity

open CompactOperatorBundle KOrientation PushforwardSanity TwoCopies

section identification

variable {G K X Y Z H₁ H₂ P₁ P₂ : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [Group K] [TopologicalSpace K] [TopologicalSpace X]
  [T2Space X] [CompactSpace X] [MulAction G X] [ContinuousSMul G X] [TopologicalSpace Y]
  [MulAction G Y] [ContinuousSMul G Y] [TopologicalSpace Z] [MulAction K Z] [ContinuousSMul K Z]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [TopologicalSpace P₁] [MulAction K P₁] [TopologicalSpace P₂] [MulAction G P₂]
  {f : EquivariantMap G X Y} {a b : ℕ} (O : KOrientation f a b)
  {φ : G →ₜ* K} (h : EquivariantMap G X (Along φ Z))
  (σ : CompactOperatorBundle K Z H₁ P₁) (τ : CompactOperatorBundle G Y H₂ P₂)

/-- **The two twistings are identified exactly when their pull-backs to `X` are Morita equivalent**,
for every `K`-orientation. -/
theorem nonempty_identification_iff :
    Nonempty (O.Identification h σ τ) ↔
      Nonempty (MoritaEquivalence ((σ.along φ).pullback h) (τ.pullback f)) :=
  KOrientation.nonempty_identification_iff O h σ τ

variable (H₁) in
/-- **Trivial twistings are identified** for every correspondence, also when their fibres have
different dimensions. -/
theorem nonempty_identification_trivialTwisting :
    Nonempty (O.Identification h (trivialTwisting K Z ℂ) (trivialTwisting G Y H₁)) := by
  let T := Suspended G O.normal.Total a
  obtain ⟨e⟩ := MoritaEquivalenceTests.nonempty_moritaEquivalence_trivialTwisting G T H₁
  let F (p : (((trivialTwisting K Z ℂ).along φ).pullback h).PullbackFrames (O.normal.toBase a)) :
      (trivialProjectiveRep G ℂ).Frames T := (p.1.1, p.1.2.1.2.out.2)
  let F₂ (q : (trivialTwisting G Y H₁).PullbackFrames O.tubeToBase) :
      (trivialProjectiveRep G H₁).Frames T := (q.1.1, q.1.2.2)
  have hF : IsBundleMap ((((trivialTwisting K Z ℂ).along φ).pullback h).pullback
      (O.normal.toBase a)) (trivialTwisting G T ℂ)
      (⟨.id T, fun _ _ => rfl⟩ : EquivariantMap G T T).1 F :=
    { continuous_map := (continuous_fst.comp continuous_subtype_val).prodMk
        (continuous_snd.comp ((((trivialTwisting K Z ℂ).along φ).isBundleMap_pullback
          h).continuous_map.comp ((((trivialTwisting K Z ℂ).along φ).pullback
            h).isBundleMap_pullback (O.normal.toBase a)).continuous_map))
      proj_map := fun _ => rfl
      map_act := fun _ _ => rfl
      map_smul := fun g p => by
        have h₁ : (φ g • p.1.2.1.2.out).2 = p.1.2.1.2.out.2 :=
          (congrArg Prod.snd (smul_trivialTwisting (φ g) p.1.2.1.2.out) :)
        have h₂ : F (g • p) = (g • p.1.1, (φ g • p.1.2.1.2.out).2) := rfl
        rw [h₂, h₁]
        exact (smul_trivialTwisting g (F p)).symm }
  have hF₂ : IsBundleMap ((trivialTwisting G Y H₁).pullback O.tubeToBase) (trivialTwisting G T H₁)
      (⟨.id T, fun _ _ => rfl⟩ : EquivariantMap G T T).1 F₂ :=
    { continuous_map := (continuous_fst.comp continuous_subtype_val).prodMk (continuous_snd.comp
        (continuous_snd.comp continuous_subtype_val))
      proj_map := fun _ => rfl
      map_act := fun _ _ => rfl
      map_smul := fun g q => by
        have h₁ : (g • q.1.2).2 = q.1.2.2 := (congrArg Prod.snd (smul_trivialTwisting g q.1.2) :)
        have h₂ : F₂ (g • q) = (g • q.1.1, (g • q.1.2).2) := rfl
        rw [h₂, h₁]
        exact (smul_trivialTwisting g (F₂ q)).symm }
  exact ⟨e.pullbackAlong hF hF₂⟩

end identification

section openEmbedding

variable {G K V X Y Z : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [TopologicalSpace X] [T2Space X] [CompactSpace X] [MulAction G X]
  [ContinuousSMul G X] [TopologicalSpace Y] [T2Space Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace Z] [T2Space Z] [CompactSpace Z] [MulAction K Z] [ContinuousSMul K Z]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [T2Space V] [IsTopologicalAddGroup V]
  [ContinuousSMul ℝ V] [MulAction G V] [ContinuousSMul G V] {q : V → ℝ} (S : SpinorModule G V q)
  {H P Q : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction K P] [TopologicalSpace Q] [MulAction G Q]
  {σ : CompactOperatorBundle K Z H P} {τ : CompactOperatorBundle G Y H Q}
  {φ : G →ₜ* K} (h : EquivariantMap G X (Along φ Z))
  {i : EquivariantMap G X Y} (hi : IsOpenEmbedding i.1) (a : ℕ)
  {F : ((σ.along φ).PullbackFrames h) → Q} (hF : IsBundleMap ((σ.along φ).pullback h) τ i.1 F)

/-- The identification of the twistings that a map of twistings over the embedding gives. -/
def openIdentification : (openOrientation S hi a).Identification h σ τ :=
  openMorita S hi a hF

/-- **Along an open embedding** the map is pull-back followed by extension by zero. -/
theorem pushPull_openEmbedding (x : σ.TwistedKDegree a) :
    (openOrientation S hi a).pushPull h (openIdentification S h hi a hF) x =
      ⟨(isBundleMap_pullbackFrames hF EquivariantMap.fst EquivariantMap.fst
        (timesMap i (WithTrivialAction G (EuclideanSpace ℝ (Fin a)))) fun _ => rfl).push
          (hi.prodMap .id) (σ.pullbackClass φ h a x).1,
            IsBundleMap.push_mem_twistedK _ _ (Subtype.prop _)⟩ := by
  have e := pushforward_openEmbedding S hi a hF (σ.pullbackClass φ h a x)
  delta pushPull openIdentification
  with_reducible_and_instances exact (AddMonoidHom.comp_apply _ _ x).trans e

/-- **Along the identity** the map is pull-back. -/
theorem pushPull_eq_pullbackClass (x : σ.TwistedKDegree a) :
    (openOrientation (i := (⟨.id X, fun _ _ => rfl⟩ : EquivariantMap G X X)) S .id a).pushPull h
      (openIdentification (τ := (σ.along φ).pullback h) S h .id a (F := id)
        ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩) x =
      σ.pullbackClass φ h a x := by
  refine (pushPull_openEmbedding S h .id a
    ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩ x).trans (Subtype.ext ?_)
  exact IsBundleMap.push_eq_self _ _ (fun _ => rfl) _

end openEmbedding

section zeroSection

variable {G K N W X Z : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [TopologicalSpace X] [T2Space X] [CompactSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Z] [T2Space Z] [CompactSpace Z] [MulAction K Z] [ContinuousSMul K Z]
  [AddCommGroup N] [Module ℝ N] [TopologicalSpace N] [T2Space N] [IsTopologicalAddGroup N]
  [ContinuousSMul ℝ N] [LocallyCompactSpace N] [MulAction G N] [ContinuousSMul G N]
  [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [T2Space W] [IsTopologicalAddGroup W]
  [ContinuousSMul ℝ W] [LocallyCompactSpace W] [MulAction G W] [ContinuousSMul G W]
  {q : N → ℝ} {r : W → ℝ} (S : SpinorModule G N q) (T : SpinorModule G W r) (a : ℕ) {H P : Type}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction K P] (σ : CompactOperatorBundle K Z H P)
  {φ : G →ₜ* K} (h : EquivariantMap G X (Along φ Z))

/-- The zero section of the product with a representation is `K`-oriented by its spinors. -/
def zeroOrientation : KOrientation (zeroSection X S) a a :=
  ofEmbedding (S.prod T) T (exchange G N W X a) (isHomeomorph_exchange G N W X a).isOpenEmbedding
    fun _ _ => rfl

/-- A twisting pulled back to the product is identified with its pull-back to the zero section. -/
def zeroIdentification : (zeroOrientation (X := X) S T a).Identification h σ
    (pulled N ((σ.along φ).pullback h)) :=
  .ofIsBundleMap (isBundleMap_tubeFrames _ (KOrientedBundle.productCoordinate (S.prod T))
    (exchange G N W X a) (fun _ => rfl) ((σ.along φ).pullback h)
    (pulled N ((σ.along φ).pullback h)) (isBundleMap_exchange N W a ((σ.along φ).pullback h)))

/-- **Along the zero section** of a bundle with spinors the map is pull-back followed by the Thom
homomorphism. -/
theorem pushPull_zeroSection (x : σ.TwistedKDegree a) :
    (zeroOrientation (X := X) S T a).pushPull h (zeroIdentification S T a σ h) x =
      ⟨(isBundleMap_swap N a ((σ.along φ).pullback h)).push
        EquivariantMap.isHomeomorph_swapRight.isOpenEmbedding
        (((σ.along φ).pullback h).thomHom (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X)
          S (σ.pullbackClass φ h a x)).1, IsBundleMap.push_mem_twistedK _ _ (Subtype.prop _)⟩ := by
  have e := pushforward_zeroSection S T a ((σ.along φ).pullback h) (σ.pullbackClass φ h a x)
  delta pushPull zeroIdentification zeroOrientation
  with_reducible_and_instances exact (AddMonoidHom.comp_apply _ _ x).trans e

end zeroSection

section identity

variable {G V X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace X] [T2Space X] [CompactSpace X] [MulAction G X]
  [ContinuousSMul G X] [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [T2Space V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [MulAction G V] [ContinuousSMul G V] {q : V → ℝ}
  (S : SpinorModule G V q) {H P : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G X H P} (a : ℕ)

/-- The identity, as a map to the quotient by the group along its identity. -/
def idMap : EquivariantMap G X (Along (.id G) X) :=
  ⟨⟨Along.mk _, continuous_id⟩, fun _ _ => rfl⟩

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space X] [CompactSpace X] in
/-- The frames of the pull-back along the identity. -/
theorem isBundleMap_idMap : IsBundleMap ((τ.along (.id G)).pullback idMap) τ
    (⟨.id X, fun _ _ => rfl⟩ : EquivariantMap G X X).1 (fun q => q.1.2.out) where
  continuous_map := continuous_snd.comp continuous_subtype_val
  proj_map q := q.2.symm
  map_act _ _ := rfl
  map_smul _ _ := rfl

/-- **The identity correspondence** acts as the identity. -/
theorem pushPull_id (x : τ.TwistedKDegree a) :
    (openOrientation (i := (⟨.id X, fun _ _ => rfl⟩ : EquivariantMap G X X)) S .id a).pushPull
      idMap (openIdentification S idMap .id a isBundleMap_idMap) x = x := by
  refine (pushPull_openEmbedding S idMap .id a isBundleMap_idMap x).trans (Subtype.ext ?_)
  exact IsBundleMap.push_k0Map _ (IsHomeomorph.id.prodMap .id) _ _ (fun _ => rfl) _

end identity

section twoCopies

variable (G : Type) {Y : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [MulAction G Y]
  [ContinuousSMul G Y] (a : ℕ) {H P : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  (τ : CompactOperatorBundle G Y H P)

/-- The pull-backs of a twisting along both maps are the same. -/
def foldIdentification : (foldOrientation G Y a).Identification (foldAlong G Y) τ τ :=
  foldMorita G a (isBundleMap_foldAlong G τ)

/-- **The correspondence of two copies of a space**, both maps of which are the projection,
multiplies by two. -/
theorem pushPull_foldAlong (x : τ.TwistedKDegree a) :
    (foldOrientation G Y a).pushPull (foldAlong G Y) (foldIdentification G a τ) x = x + x := by
  have h (k : Bool) := pushforward_pushCopy G a (isBundleMap_foldAlong G τ)
    (isBundleMap_copyFrame G τ k) (fun _ => rfl) x
  have e : (foldOrientation G Y a).pushforward ((τ.along (.id G)).pullback (foldAlong G Y)) τ
      (foldMorita G a (isBundleMap_foldAlong G τ))
        (τ.pullbackClass (.id G) (foldAlong G Y) a x) = x + x := by
    rw [pullbackClass_eq_add, map_add]
    with_reducible_and_instances exact congrArg₂ (fun y z => y + z) (h true) (h false)
  delta pushPull foldIdentification
  with_reducible_and_instances exact (AddMonoidHom.comp_apply _ _ x).trans e

end twoCopies

section pauli

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]

/-- **Non-example.**  The twisting of a point by the Pauli matrices is not identified with a trivial
one by the identity of the point, whatever its orientation. -/
theorem isEmpty_identification_pauli {a b : ℕ}
    (O : KOrientation (⟨.id _, fun _ _ => rfl⟩ : EquivariantMap (ℤˣ × ℤˣ)
      (WithTrivialAction (ℤˣ × ℤˣ) PUnit.{1}) (WithTrivialAction (ℤˣ × ℤˣ) PUnit.{1})) a b) :
    IsEmpty (O.Identification idMap (pauliTwisting (WithTrivialAction (ℤˣ × ℤˣ) PUnit.{1}))
      (trivialTwisting (ℤˣ × ℤˣ) (WithTrivialAction (ℤˣ × ℤˣ) PUnit.{1}) H)) := by
  refine ⟨fun θ => ?_⟩
  obtain ⟨e⟩ := (KOrientation.nonempty_identification_iff O idMap _ _).1 ⟨θ⟩
  let σ := pauliTwisting (WithTrivialAction (ℤˣ × ℤˣ) PUnit.{1})
  let τ := trivialTwisting (ℤˣ × ℤˣ) (WithTrivialAction (ℤˣ × ℤˣ) PUnit.{1}) H
  exact (MoritaEquivalenceTests.isEmpty_moritaEquivalence_pauli (H := H)).false
    (e.pullbackAlong (f := ⟨.id _, fun _ _ => rfl⟩)
      (F := fun q => ⟨(σ.proj q, Along.mk _ q), rfl⟩) (F₂ := fun q => ⟨(τ.proj q, q), rfl⟩)
      { continuous_map := (σ.continuous_proj.prodMk continuous_id).subtype_mk _
        proj_map := fun _ => rfl
        map_act := fun q u => Subtype.ext (Prod.ext (σ.proj_act q u) rfl)
        map_smul := fun g q => Subtype.ext (Prod.ext (σ.proj_smul g q) rfl) }
      { continuous_map := (τ.continuous_proj.prodMk continuous_id).subtype_mk _
        proj_map := fun _ => rfl
        map_act := fun q u => Subtype.ext (Prod.ext (τ.proj_act q u) rfl)
        map_smul := fun g q => Subtype.ext (Prod.ext (τ.proj_smul g q) rfl) })

end pauli

end KTheory.PushPullSanity

end
