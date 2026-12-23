/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Span.Contraction
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Span.GluingData
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Span.GluedCobordism
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Span.Tensor

/-!
# Relations between intertwiners from pairings with test fillings

The elbows pair the carried intertwiner of a filling with that of a test filling of the reverse
surface by the scalar of the closed composite.  So linear relations between intertwiners are read
from these scalars, and they survive gluing once gluing twice is gluing the composite, closed
gluings of the same pieces have one scalar and a cobordism into the empty surface is the pairing
with some test filling.

## Main definitions

* `ShortProofs.SurgeryHQFT.closedScalar`: the scalar of a closed filling.
* `ShortProofs.SurgeryHQFT.IsPaired`: a closed composite of a filling and a test filling.
* `ShortProofs.SurgeryHQFT.KeepsFillings`: intertwining, unions and spanning images.

## Main results

* `ShortProofs.SurgeryHQFT.KeepsFillings.sum_carried_eq_zero`: relations from scalars.
* `ShortProofs.SurgeryHQFT.KeepsFillings.sum_closedScalar_eq_zero`: scalars from relations.
* `ShortProofs.SurgeryHQFT.KeepsFillings.sum_glued_eq_zero`: relations survive gluing.
* `ShortProofs.SurgeryHQFT.KeepsFillings.isIntertwiningFamily`: the family.
-/

open CategoryTheory MonoidalCategory TensorCat HQFT DefectTQFT FieldTheoryResults.SurgeryHQFT
open FieldTheoryResults.HQFTUnique (capUnion)
open scoped TensorProduct Manifold

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

variable {V H : ExtendedHQFT X x k}
  (Φ : ∀ P : ExtendedFilling S φ, V.space P.surface →ₗ[k] H.space P.surface)

/-- The scalar of the intertwiner of a closed filling. -/
def closedScalar (Z : ExtendedFilling S φ) (h : IsEmpty Z.surface.toXManifold.M) : k :=
  H.unitIso Z.surface h (Φ Z ((V.unitIso Z.surface h).symm 1))

/-- The closed filling `Z` is a union of `Q` and the test filling `T` capped off. -/
def IsPaired {M : ExtendedXSurface X x} (Q : ExtendedFilling S φ) (e : Q.surface.Iso M)
    (T : ExtendedFilling S φ) (e' : T.surface.Iso (revSurface M)) (n : ℤ)
    (Z : ExtendedFilling S φ) : Prop :=
  ∃ (U : ExtendedFilling S φ) (h : U.surface.Iso (capW M n).base₀)
    (a : (capW M n).base₁.Iso Z.surface),
    IsGlued U (capW M n) h Z a ∧
      conjIso V H h (Φ U) = unionHom Φ (unionData M (revSurface M) (capUnion M.toXManifold))
        (⟨_, conjIso_mem Q e⟩ ⊗ₜ ⟨_, conjIso_mem T e'⟩)

/-- What carries outgoing surfaces onto one another keeps emptiness. -/
theorem isEmpty_of_iso {M N : ExtendedXSurface X x} (a : M.Iso N)
    (h : IsEmpty M.toXManifold.M) : IsEmpty N.toXManifold.M :=
  a.toXHomeomorph.toDiffeomorph.toEquiv.symm.isEmpty

variable {Φ} in
/-- A closed composite has no points on its surface. -/
theorem IsPaired.isEmpty {M : ExtendedXSurface X x} {Q : ExtendedFilling S φ}
    {e : Q.surface.Iso M} {T : ExtendedFilling S φ} {e' : T.surface.Iso (revSurface M)} {n : ℤ}
    {Z : ExtendedFilling S φ} (h : IsPaired Φ Q e T e' n Z) : IsEmpty Z.surface.toXManifold.M :=
  let ⟨_, _, a, _⟩ := h
  isEmpty_of_iso a (isEmpty_capW₁ M n)

/-- The intertwiner of a closed filling is its scalar. -/
theorem unitIso_apply_closed (Z : ExtendedFilling S φ) (h : IsEmpty Z.surface.toXManifold.M)
    (y : V.space Z.surface) :
    H.unitIso Z.surface h (Φ Z y) = closedScalar Φ Z h * V.unitIso Z.surface h y := by
  obtain ⟨r, rfl⟩ := (V.unitIso Z.surface h).symm.surjective y
  conv_lhs => rw [← mul_one r, ← smul_eq_mul, map_smul, map_smul, map_smul]
  rw [LinearEquiv.apply_symm_apply, smul_eq_mul, closedScalar, mul_comm]

/-- A carried intertwiner on an empty surface is the scalar. -/
theorem unitIso_conjIso_closed {M : ExtendedXSurface X x} (Z : ExtendedFilling S φ)
    (a : Z.surface.Iso M) (hZ : IsEmpty Z.surface.toXManifold.M)
    (hM : IsEmpty M.toXManifold.M) (y : V.space M) :
    H.unitIso M hM (conjIso V H a (Φ Z) y) = closedScalar Φ Z hZ * V.unitIso M hM y := by
  obtain ⟨y, rfl⟩ := (V.act a).surjective y
  simp [conjIso, LinearEquiv.arrowCongr_apply, unitIso_act H a hZ hM, unitIso_act V a hZ hM,
    unitIso_apply_closed]

/-- The family intertwines gluings, keeps disjoint unions and its images span. -/
structure KeepsFillings : Prop where
  /-- The intertwiner of a glued filling intertwines the operators of the cobordism. -/
  glue : ∀ P W f Q e, IsGlued P W f Q e → ∀ y,
    H.act e (H.τ W (H.act f (Φ P y))) = Φ Q (V.act e (V.τ W (V.act f y)))
  /-- The intertwiner of a disjoint union is the tensor product. -/
  union : ∀ (P P' Q : ExtendedFilling S φ)
    (D₀ : XCobordism.DisjointUnion P.toFilling.bare P'.toFilling.bare Q.toFilling.bare)
    (D₁ : P.surface.DisjointUnion P'.surface Q.surface)
    (F : P.toFilling.GraphImage Q.toFilling D₀.i) (F' : P'.toFilling.GraphImage Q.toFilling D₀.j),
    (∀ m, D₁.toDisjointUnion.i m = D₀.base₁.i m) →
    (∀ m, D₁.toDisjointUnion.j m = D₀.base₁.j m) →
    IsCompl (Set.range F.index) (Set.range F'.index) →
    Q.weight = P.weight + P'.weight →
    ∀ y, H.tensorIso D₁ (Φ Q y) = TensorProduct.map (Φ P) (Φ P') (V.tensorIso D₁ y)
  /-- The images span. -/
  span_eq_top : ∀ M : ExtendedXSurface X x, Submodule.span k
    {z | ∃ (P : ExtendedFilling S φ) (e : P.surface.Iso M) (y : V.space P.surface),
      z = H.act e (Φ P y)} = ⊤

variable {Φ} (hK : KeepsFillings Φ)
include hK

/-- **The elbow pairs two carried intertwiners by the scalar of the composite.** -/
theorem KeepsFillings.capPair_carried {M : ExtendedXSurface X x} {Q : ExtendedFilling S φ}
    {e : Q.surface.Iso M} {T : ExtendedFilling S φ} {e' : T.surface.Iso (revSurface M)} {n : ℤ}
    {Z : ExtendedFilling S φ} (hp : IsPaired Φ Q e T e' n Z) (y : V.space M)
    (z : V.space (revSurface M)) :
    capPair H M n (conjIso V H e' (Φ T) z) (conjIso V H e (Φ Q) y) =
      closedScalar Φ Z hp.isEmpty * capPair V M n z y := by
  have hZ := hp.isEmpty
  obtain ⟨U, h, a, hg, hU⟩ := hp
  let D := unionData M (revSurface M) (capUnion M.toXManifold)
  let s := (V.tensorIso D).symm (y ⊗ₜ z)
  have hs : (H.tensorIso D).symm (conjIso V H e (Φ Q) y ⊗ₜ conjIso V H e' (Φ T) z) =
      conjIso V H h (Φ U) s := by
    rw [hU]
    refine (LinearEquiv.symm_apply_eq _).2 ?_
    refine Eq.trans ?_ (tensorIso_unionHom Φ D _ _ s).symm
    simp [s]
  show H.unitIso (capW M n).base₁ (isEmpty_capW₁ M n) (H.τ (capW M n)
    ((H.tensorIso D).symm (conjIso V H e (Φ Q) y ⊗ₜ conjIso V H e' (Φ T) z))) =
      closedScalar Φ Z hZ * V.unitIso (capW M n).base₁ (isEmpty_capW₁ M n) (V.τ (capW M n) s)
  rw [hs, ← unitIso_act H a (isEmpty_capW₁ M n) hZ, ← unitIso_act V a (isEmpty_capW₁ M n) hZ]
  have := (hK.glue U (capW M n) h Z a hg ((V.act h).symm s)).trans
    (congrArg (fun t => Φ Z (V.act a (V.τ (capW M n) t))) ((V.act h).apply_symm_apply s))
  exact (congrArg (H.unitIso Z.surface hZ) this).trans (unitIso_apply_closed Φ Z hZ _)

/-- **Relations between carried intertwiners follow from the scalars.** -/
theorem KeepsFillings.sum_carried_eq_zero {ι : Type*} [Fintype ι] {M : ExtendedXSurface X x}
    (Q : ι → ExtendedFilling S φ) (e : ∀ i, (Q i).surface.Iso M) (c : ι → k)
    (h : ∀ (n : ℤ) (T : ExtendedFilling S φ) (e' : T.surface.Iso (revSurface M)),
      ∃ (Z : ι → ExtendedFilling S φ) (hZ : ∀ i, IsPaired Φ (Q i) (e i) T e' n (Z i)),
        ∑ i, c i * closedScalar Φ (Z i) (hZ i).isEmpty = 0) :
    ∑ i, c i • conjIso V H (e i) (Φ (Q i)) = 0 := by
  refine LinearMap.ext fun y => eq_zero_of_capPairing M H _ fun n z => ?_
  refine (H.unitIso (capW M n).base₁ (isEmpty_capW₁ M n)).map_eq_zero_iff.1 ?_
  show capPair H M n z ((∑ i, c i • conjIso V H (e i) (Φ (Q i))) y) = 0
  have hz : z ∈ Submodule.span k {z | ∃ (T : ExtendedFilling S φ)
      (e' : T.surface.Iso (revSurface M)) (w : V.space T.surface), z = H.act e' (Φ T w)} :=
    hK.span_eq_top (revSurface M) ▸ Submodule.mem_top
  induction hz using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨T, e', w, rfl⟩ := hm
    obtain ⟨Z, hZ, hsum⟩ := h n T e'
    have hw : H.act e' (Φ T w) = conjIso V H e' (Φ T) (V.act e' w) := by
      simp [conjIso, LinearEquiv.arrowCongr_apply]
    simp only [LinearMap.sum_apply, map_sum, LinearMap.smul_apply, map_smul, hw,
      hK.capPair_carried (hZ _), smul_eq_mul, ← mul_assoc, ← Finset.sum_mul, hsum, zero_mul]
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
  | smul r a _ ha => rw [map_smul, LinearMap.smul_apply, ha, smul_zero]

/-- **Relations between carried intertwiners give relations between scalars**, if the elbow
pairing of `V` does not vanish. -/
theorem KeepsFillings.sum_closedScalar_eq_zero {ι : Type*} [Fintype ι]
    {M : ExtendedXSurface X x} (Q : ι → ExtendedFilling S φ) (e : ∀ i, (Q i).surface.Iso M)
    (c : ι → k) (h : ∑ i, c i • conjIso V H (e i) (Φ (Q i)) = 0) {n : ℤ}
    (hV : capPair V M n ≠ 0) {T : ExtendedFilling S φ} {e' : T.surface.Iso (revSurface M)}
    {Z : ι → ExtendedFilling S φ} (hZ : ∀ i, IsPaired Φ (Q i) (e i) T e' n (Z i)) :
    ∑ i, c i * closedScalar Φ (Z i) (hZ i).isEmpty = 0 := by
  obtain ⟨z, hz⟩ : ∃ z, capPair V M n z ≠ 0 := by
    by_contra! h'
    exact hV (LinearMap.ext h')
  obtain ⟨y, hy⟩ : ∃ y, capPair V M n z y ≠ 0 := by
    by_contra! h'
    exact hz (LinearMap.ext h')
  refine (mul_eq_zero.1 (?_ : _ * capPair V M n z y = 0)).resolve_right hy
  rw [Finset.sum_mul]
  have := congrArg (fun t => capPair H M n (conjIso V H e' (Φ T) z) (t y)) h
  simpa [hK.capPair_carried (hZ _), mul_assoc] using this

/-- A filling with a cylinder of weight zero glued has the same carried intertwiner. -/
theorem KeepsFillings.conjIso_glued_cylinder {M : ExtendedXSurface X x}
    {T T' : ExtendedFilling S φ} {f : T.surface.Iso (cylW M 0).base₀}
    {a : (cylW M 0).base₁.Iso T'.surface} (h : IsGlued T (cylW M 0) f T' a) :
    conjIso V H (isoSymm a) (Φ T') = conjIso V H f (Φ T) := by
  refine LinearMap.ext fun y => ?_
  obtain ⟨y, rfl⟩ := (V.act f).surjective y
  have h' := ((congrArg (H.act a) (τ_cylW M H _)).symm.trans
    (hK.glue T (cylW M 0) f T' a h y)).trans
      (congrArg (fun t => Φ T' (V.act a t)) (τ_cylW M V _))
  show H.act (isoSymm a) (Φ T' ((V.act (isoSymm a)).symm (V.act f y))) =
    H.act f (Φ T ((V.act f).symm (V.act f y)))
  rw [act_isoSymm, act_isoSymm, (V.act f).symm_apply_apply]
  exact (H.act a).symm_apply_eq.2 h'.symm

section Gluing

variable
  (hassoc : ∀ (W₀ W₁ W : WeightedXCobordism X x) (f : W₀.base₁.Iso W₁.base₀)
    (g : XCobordism.Gluing W₀.toXCobordism W₁.toXCobordism W.toXCobordism f.toXHomeomorph)
    (e₀ : W₀.base₀.Iso W.base₀) (e₁ : W₁.base₁.Iso W.base₁),
    e₀.toXHomeomorph = g.base₀ → e₁.toXHomeomorph = g.base₁ →
    WeightedXCobordism.IsGluing W₀ W₁ W f g →
    ∀ (P : ExtendedFilling S φ) (h : P.surface.Iso W₀.base₀)
      (Q₀ : ExtendedFilling S φ) (a₀ : W₀.base₁.Iso Q₀.surface) (b₁ : Q₀.surface.Iso W₁.base₀)
      (Q₁ : ExtendedFilling S φ) (a₁ : W₁.base₁.Iso Q₁.surface) (b : P.surface.Iso W.base₀),
      (∀ m, b₁.toXHomeomorph.toDiffeomorph m = f.toXHomeomorph.toDiffeomorph
        (a₀.toXHomeomorph.toDiffeomorph.symm m)) →
      (∀ m, b.toXHomeomorph.toDiffeomorph m = e₀.toXHomeomorph.toDiffeomorph
        (h.toXHomeomorph.toDiffeomorph m)) →
      IsGlued P W₀ h Q₀ a₀ → IsGlued Q₀ W₁ b₁ Q₁ a₁ →
      ∃ (Q : ExtendedFilling S φ) (a : W.base₁.Iso Q.surface), IsGlued P W b Q a ∧
        conjIso V H (isoSymm a) (Φ Q) = conjIso V H e₁ (conjIso V H (isoSymm a₁) (Φ Q₁)))
  (huniq : ∀ (W : WeightedXCobordism X x) (_ : IsEmpty W.base₁.toXManifold.M)
    (P : ExtendedFilling S φ) (f : P.surface.Iso W.base₀) (Z Z' : ExtendedFilling S φ)
    (a : W.base₁.Iso Z.surface) (a' : W.base₁.Iso Z'.surface) (h : IsEmpty Z.surface.toXManifold.M)
    (h' : IsEmpty Z'.surface.toXManifold.M), IsGlued P W f Z a → IsGlued P W f Z' a' →
    closedScalar Φ Z h = closedScalar Φ Z' h')
  (hcap : ∀ (W : WeightedXCobordism X x) (_ : IsEmpty W.base₁.toXManifold.M),
    ∃ (n : ℤ) (T : ExtendedFilling S φ) (eT : T.surface.Iso (revSurface W.base₀)),
      ∀ (P : ExtendedFilling S φ) (f : P.surface.Iso W.base₀),
        ∃ (Z : ExtendedFilling S φ) (hZ : IsPaired Φ P f T eT n Z) (Z' : ExtendedFilling S φ)
          (a : W.base₁.Iso Z'.surface) (h' : IsEmpty Z'.surface.toXManifold.M),
          IsGlued P W f Z' a ∧ closedScalar Φ Z' h' = closedScalar Φ Z hZ.isEmpty)
  (hV : ∀ (M : ExtendedXSurface X x) (n : ℤ), capPair V M n ≠ 0)

include huniq hcap hV in
/-- Relations survive gluing of a cobordism into an empty surface. -/
theorem KeepsFillings.sum_glued_empty_eq_zero {ι : Type*} [Fintype ι]
    (W : WeightedXCobordism X x) (hW : IsEmpty W.base₁.toXManifold.M)
    (P : ι → ExtendedFilling S φ) (f : ∀ i, (P i).surface.Iso W.base₀)
    (Q : ι → ExtendedFilling S φ) (e : ∀ i, W.base₁.Iso (Q i).surface) (c : ι → k)
    (hg : ∀ i, IsGlued (P i) W (f i) (Q i) (e i))
    (h : ∑ i, c i • conjIso V H (f i) (Φ (P i)) = 0) :
    ∑ i, c i • conjIso V H (isoSymm (e i)) (Φ (Q i)) = 0 := by
  obtain ⟨n, T, eT, hT⟩ := hcap W hW
  choose Z hZ Z' a h' hg' heq using fun i => hT (P i) (f i)
  have hsum := hK.sum_closedScalar_eq_zero P f c h (hV _ n) hZ
  refine LinearMap.ext fun y => (H.unitIso W.base₁ hW).injective ?_
  simp only [LinearMap.sum_apply, map_sum, LinearMap.smul_apply, map_smul, LinearMap.zero_apply,
    map_zero, unitIso_conjIso_closed Φ _ _ (isEmpty_of_iso (e _) hW) hW, smul_eq_mul,
    ← mul_assoc, ← Finset.sum_mul]
  rw [Finset.sum_congr rfl fun i _ => congrArg (c i * ·)
    ((huniq W hW _ _ _ _ _ _ (isEmpty_of_iso (e i) hW) (h' i) (hg i) (hg' i)).trans (heq i)),
    hsum, zero_mul]

include hassoc huniq hcap hV in
/-- **Relations survive gluing.** -/
theorem KeepsFillings.sum_glued_eq_zero {ι : Type*} [Fintype ι] (W : WeightedXCobordism X x)
    (P : ι → ExtendedFilling S φ) (f : ∀ i, (P i).surface.Iso W.base₀)
    (Q : ι → ExtendedFilling S φ) (e : ∀ i, W.base₁.Iso (Q i).surface) (c : ι → k)
    (hg : ∀ i, IsGlued (P i) W (f i) (Q i) (e i))
    (h : ∑ i, c i • conjIso V H (f i) (Φ (P i)) = 0) :
    ∑ i, c i • conjIso V H (isoSymm (e i)) (Φ (Q i)) = 0 := by
  refine hK.sum_carried_eq_zero Q (fun i => isoSymm (e i)) c fun n T e' => ?_
  let R := revSurface W.base₁
  let WS := sumW W (cylW R 0)
  -- the test filling padded by a cylinder
  obtain ⟨T', u, hu⟩ := exists_isGlued T (cylW R 0) e'
  choose P' C₀ C₁ F₁ F₂ hCi hCj hF hwP using fun i => exists_extendedFilling_sum (P i) T
  choose U D₀ D₁ G₁ G₂ hDi hDj hG hwU using fun i => exists_extendedFilling_sum (Q i) T'
  choose f' hfi hfj using fun i =>
    exists_iso_of_unions (C₁ i) (sumW₀ W (cylW R 0)) (f i) e'
  choose u' hui huj using fun i => exists_iso_of_unions (sumW₁ W (cylW R 0)) (D₁ i) (e i) u
  have hWS : ∀ i, IsGlued (P' i) WS (f' i) (U i) (u' i) := fun i =>
    isGlued_union (C₀ i) (C₁ i) (F₁ i) (F₂ i) (hCi i) (hCj i) (hF i) (hwP i) (D₀ i) (D₁ i) (G₁ i)
      (G₂ i) (hDi i) (hDj i) (hG i) (hwU i)
      (FieldTheoryResults.HQFTUnique.sumCobordismUnion W.toXCobordism (cylW R 0).toXCobordism)
      (sumW₀ W (cylW R 0)) (sumW₁ W (cylW R 0)) rfl rfl rfl (hg i) hu (f' i) (hfi i) (hfj i)
      (u' i) (hui i) (huj i)
  obtain ⟨m, hmi, hmj⟩ := exists_iso_of_unions (sumW₁ W (cylW R 0))
    (unionData W.base₁ R (capUnion W.base₁.toXManifold)) (isoRefl W.base₁) (isoRefl R)
  -- the composites with the elbow
  choose Z a₁ hcapg using fun i =>
    exists_isGlued (U i) (capW W.base₁ n) (isoTrans (isoSymm (u' i)) m)
  have hpair : ∀ i, IsPaired Φ (Q i) (isoSymm (e i)) T e' n (Z i) := fun i => by
    refine ⟨U i, isoTrans (isoSymm (u' i)) m, a₁ i, hcapg i, ?_⟩
    have hT : (⟨_, conjIso_mem T e'⟩ : intertwiners Φ R) = ⟨_, conjIso_mem T' (isoSymm u)⟩ :=
      Subtype.ext (hK.conjIso_glued_cylinder hu).symm
    rw [hT]
    refine (unionHom_eq_conjIso _ _ _ _ (fun p => ?_) (fun p => ?_)
      (hK.union _ _ _ (D₀ i) (D₁ i) (G₁ i) (G₂ i) (hDi i) (hDj i) (hG i) (hwU i))).symm
    · show m.toXHomeomorph.toDiffeomorph ((u' i).toXHomeomorph.toDiffeomorph.symm _) = _
      obtain ⟨p, rfl⟩ := (e i).toXHomeomorph.toDiffeomorph.surjective p
      refine (congrArg m.toXHomeomorph.toDiffeomorph
        ((congrArg (u' i).toXHomeomorph.toDiffeomorph.symm (hui i p).symm).trans
          ((u' i).toXHomeomorph.toDiffeomorph.symm_apply_apply _))).trans ((hmi p).trans ?_)
      exact congrArg _ ((e i).toXHomeomorph.toDiffeomorph.symm_apply_apply p).symm
    · show m.toXHomeomorph.toDiffeomorph ((u' i).toXHomeomorph.toDiffeomorph.symm _) = _
      obtain ⟨p, rfl⟩ := u.toXHomeomorph.toDiffeomorph.surjective p
      refine (congrArg m.toXHomeomorph.toDiffeomorph
        ((congrArg (u' i).toXHomeomorph.toDiffeomorph.symm (huj i p).symm).trans
          ((u' i).toXHomeomorph.toDiffeomorph.symm_apply_apply _))).trans ((hmj p).trans ?_)
      exact congrArg _ (u.toXHomeomorph.toDiffeomorph.symm_apply_apply p).symm
  refine ⟨Z, hpair, ?_⟩
  -- the composite cobordism into the empty surface
  obtain ⟨Wc, g, e₀, e₁, h₀, h₁, hgl⟩ := exists_weightedGluing WS (capW W.base₁ n) m
  have hE : IsEmpty Wc.base₁.toXManifold.M := isEmpty_of_iso e₁ (isEmpty_capW₁ W.base₁ n)
  choose Q'' a'' hg'' heq using fun i => hassoc WS (capW W.base₁ n) Wc m g e₀ e₁ h₀ h₁ hgl
    (P' i) (f' i) (U i) (u' i) (isoTrans (isoSymm (u' i)) m) (Z i) (a₁ i) (isoTrans (f' i) e₀)
    (fun _ => rfl) (fun _ => rfl) (hWS i) (hcapg i)
  have hP' : ∑ i, c i • conjIso V H (isoTrans (f' i) e₀) (Φ (P' i)) = 0 := by
    simp only [conjIso_isoTrans, ← map_smul, ← map_sum]
    have h' : ∀ i, conjIso V H (f' i) (Φ (P' i)) = unionHom Φ (sumW₀ W (cylW R 0))
        (⟨_, conjIso_mem (P i) (f i)⟩ ⊗ₜ ⟨_, conjIso_mem T e'⟩) := fun i =>
      (unionHom_eq_conjIso _ _ _ _ (hfi i) (hfj i)
        (hK.union _ _ _ (C₀ i) (C₁ i) (F₁ i) (F₂ i) (hCi i) (hCj i) (hF i) (hwP i))).symm
    have hs : ∑ i, c i • (⟨_, conjIso_mem (P i) (f i)⟩ : intertwiners Φ W.base₀) = 0 :=
      Subtype.ext (by simpa using h)
    simp only [map_smul, h', ← LinearMap.map_smul, TensorProduct.smul_tmul', ← map_sum,
      ← TensorProduct.sum_tmul, hs, TensorProduct.zero_tmul, map_zero]
  have hQ'' := hK.sum_glued_empty_eq_zero huniq hcap hV Wc hE P' _ Q'' a'' c hg'' hP'
  simp only [heq, ← map_smul, ← map_sum, LinearEquiv.map_eq_zero_iff] at hQ''
  have hc := congrArg (fun t => H.unitIso (capW W.base₁ n).base₁ (isEmpty_capW₁ W.base₁ n)
    (t ((V.unitIso (capW W.base₁ n).base₁ (isEmpty_capW₁ W.base₁ n)).symm 1))) hQ''
  simpa [unitIso_conjIso_closed Φ _ _ (hpair _).isEmpty (isEmpty_capW₁ W.base₁ n)] using hc

variable [RightRigidCategory C] [PivotalCategoryB C] {D : k}

include hassoc huniq hcap hV in
/-- **A family that keeps fillings is intertwining**, if gluing twice is gluing the composite,
closed gluings of the same pieces have one scalar, cobordisms into empty surfaces are pairings
with test fillings and the elbows of `V` pair non-trivially. -/
theorem KeepsFillings.isIntertwiningFamily
    (hclosed : ∀ (P : ExtendedFilling S φ) (h : IsEmpty P.surface.toXManifold.M),
      ConnectedSpace P.toFilling.bare.W →
      ∀ (Q : SurgeryPresentation P.toFilling) (N : G → ℕ) (R : ∀ a, Fin (N a) → C)
        (hR : ∀ a, S.grading.IsRepresentativeSimples k a (R a)) (y : V.space P.surface),
        H.unitIso P.surface h (Φ P y) =
          P.presentedValue Q D N R (fun a => (hR a).mem) * V.unitIso P.surface h y)
    (hne : ∃ P : ExtendedFilling S φ, IsEmpty P.surface.toXManifold.M ∧ Φ P ≠ 0)
    (hhom : ∀ (W : WeightedXCobordism X x) (g : C(W.toXCobordism.W, X))
      (h₀ : ∀ p ∈ W.toXCobordism.base₀.basepoints, g (W.toXCobordism.incl₀ p) = x)
      (h₁ : ∀ p ∈ W.toXCobordism.base₁.basepoints, g (W.toXCobordism.incl₁ p) = x),
      W.toXCobordism.charMap.HomotopicRel g ((𝓡∂ 3).boundary W.toXCobordism.W) →
      ∀ (e₀ : W.base₀.Iso (WeightedXCobordism.mk
            (HQFT.XCobordism.mk W.toXCobordism.toCobordism g h₀ h₁) W.lagrangian₀ W.isLagrangian₀
            W.lagrangian₁ W.isLagrangian₁ W.weight).base₀)
        (e₁ : W.base₁.Iso (WeightedXCobordism.mk
            (HQFT.XCobordism.mk W.toXCobordism.toCobordism g h₀ h₁) W.lagrangian₀ W.isLagrangian₀
            W.lagrangian₁ W.isLagrangian₁ W.weight).base₁),
      (∀ m, e₀.toXHomeomorph.toDiffeomorph m = m) →
      (∀ m, e₁.toXHomeomorph.toDiffeomorph m = m) →
      ∀ (P : ExtendedFilling S φ) (f : P.surface.Iso W.base₀),
        ∃ (Q : ExtendedFilling S φ) (a : W.base₁.Iso Q.surface)
          (f' : P.surface.Iso (WeightedXCobordism.mk
            (HQFT.XCobordism.mk W.toXCobordism.toCobordism g h₀ h₁) W.lagrangian₀ W.isLagrangian₀
            W.lagrangian₁ W.isLagrangian₁ W.weight).base₀)
          (Q' : ExtendedFilling S φ) (a' : (WeightedXCobordism.mk
            (HQFT.XCobordism.mk W.toXCobordism.toCobordism g h₀ h₁) W.lagrangian₀ W.isLagrangian₀
            W.lagrangian₁ W.isLagrangian₁ W.weight).base₁.Iso Q'.surface),
          (∀ m, f'.toXHomeomorph.toDiffeomorph m =
            e₀.toXHomeomorph.toDiffeomorph (f.toXHomeomorph.toDiffeomorph m)) ∧
          IsGlued P W f Q a ∧ IsGlued P _ f' Q' a' ∧
          conjIso V H (isoSymm a') (Φ Q') = conjIso V H e₁ (conjIso V H (isoSymm a) (Φ Q))) :
    IsIntertwiningFamily V H D Φ where
  glue := hK.glue
  union := hK.union
  span_eq_top := hK.span_eq_top
  closed := hclosed
  exists_ne_zero := hne
  glue_relation W _ P f Q e c hg h :=
    hK.sum_glued_eq_zero hassoc huniq hcap hV W P f Q e c hg h
  glue_glue W₀ W₁ W f g e₀ e₁ h₀ h₁ hg P h := by
    obtain ⟨Q₀, a₀, hg₀⟩ := exists_isGlued P W₀ h
    obtain ⟨Q₁, a₁, hg₁⟩ := exists_isGlued Q₀ W₁ (isoTrans (isoSymm a₀) f)
    obtain ⟨Q, a, hQ, heq⟩ := hassoc W₀ W₁ W f g e₀ e₁ h₀ h₁ hg P h Q₀ a₀
      (isoTrans (isoSymm a₀) f) Q₁ a₁ (isoTrans h e₀) (fun _ => rfl) (fun _ => rfl) hg₀ hg₁
    exact ⟨Q₀, a₀, _, Q₁, a₁, _, Q, a, fun _ => rfl, fun _ => rfl, hg₀, hg₁, hQ, heq⟩
  glue_homotopy := hhom

end Gluing

end ShortProofs.SurgeryHQFT

end
