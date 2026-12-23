/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.GaugeValue
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Relative.BoundaryTriples
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Relative.CompletedValue
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Relative.TopOrientation
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Relative.Transfer
import Canon.Lemmas.SimplicialComplex.CollaredManifold

/-!
# Fillings that are homotopic relative to the boundary agree between collars

A filling between the collars of its bases is completed to an oriented singular manifold with the
filling at the top.  A piecewise-linear homeomorphism of two fillings relative to the boundary
gives a common subdivision of the tops; along it the completed sums agree, and the orientations
agree at the top by the fundamental cycle, hence everywhere.

## Main results

* `HQFT.StateSum.Filling.collar_mul_value_eq`: the values agree between collars.
-/

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex
open PreAbstractSimplicialComplex.CollarVertex
open Canon.Stellar (Label carrier baseLabel baseFaces labelledFaces IsComplex push)
open StateSum (gaugeDeg IsFlatOn)
open scoped Manifold

universe u w w' v₁ u₁ v'

noncomputable section

namespace HQFT.StateSum

/-- A composite of maps of the top. -/
theorem mapTopTop_comp {U V V' V'' : Type*} (f : V → V') (g : V' → V'') :
    (mapTopTop g ∘ mapTopTop f :
      WithTop (CollarVertex U V) → WithTop (CollarVertex U V'')) = mapTopTop (g ∘ f) := by
  funext a
  induction a with
  | top => rfl
  | coe a => cases a <;> rfl

/-- The identity of the top. -/
theorem mapTopTop_id {U V : Type*} :
    (mapTopTop (fun v => v) : WithTop (CollarVertex U V) → WithTop (CollarVertex U V)) = id := by
  funext a
  induction a with
  | top => rfl
  | coe a => cases a <;> rfl

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {X : Type v'} [TopologicalSpace X] {x : X} (φ : FundamentalGroup.Concat X x ≃* G)
  (R : Reps k γ)

namespace Filling

variable {W : XCobordism.{u} X x 2} {m₀ : Mark x W.xBase₀} {m₁ : Mark x W.xBase₁}
  (F : Filling W m₀ m₁)

/-- The collared complex of a filling stands on a manifold with boundary. -/
theorem isManifoldPair_baseUnion :
    IsManifoldPair F.T.complex.toPreAbstractSimplicialComplex
      ((baseUnion m₀ m₁).map F.baseMap) := by
  have e : (baseUnion m₀ m₁).map F.baseMap = F.baseComplex := SetLike.ext fun t => by
    constructor
    · rintro ⟨s, ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩, rfl⟩
      · exact Or.inl ⟨r, hr, by simp only [Finset.image_image]; rfl⟩
      · exact Or.inr ⟨r, hr, by simp only [Finset.image_image]; rfl⟩
    · rintro (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
      · exact ⟨_, Or.inl ⟨r, hr, rfl⟩, by simp only [Finset.image_image]; rfl⟩
      · exact ⟨_, Or.inr ⟨r, hr, rfl⟩, by simp only [Finset.image_image]; rfl⟩
  exact e ▸ F.isManifoldPair

/-- The completion of a filling is oriented by its signs. -/
theorem exists_orientation_completion :
    ∃ P, (collaredCompletion (baseUnion m₀ m₁) F.T.complex.toPreAbstractSimplicialComplex
        singleton F.baseMap).IsOrientation P ∧
      ∀ v, Finset.univ.image v ∈ F.collaredComplex.faces → ((↑) ∘ v ∈ P ↔
        v ∈ collaredOrderings (baseUnion m₀ m₁) F.baseMap
          (F.T.signedOrderings fun s => -F.sign s)) := by
  refine ⟨_, isOrientation_collaredCompletion F.baseMap_injective F.isManifoldPair_baseUnion
    F.isOrientation_signedOrderings_neg, fun v _ => ?_⟩
  rw [IsManifoldPair.mem_coneOrientation_of_notMem (by simp)]
  refine ⟨?_, fun h => ⟨v, h, rfl⟩⟩
  rintro ⟨w, hw, he⟩
  obtain rfl : w = v := funext fun i => WithTop.coe_injective (congrFun he i)
  exact hw

/-- An orientation of the completion that is that of the signs at the top is that of the signs
away from the new vertex. -/
theorem mem_collaredOrderings_of_top
    {Q : Set (Fin 4 → WithTop (CollarVertex (BaseVertex m₀ m₁) (Fin F.T.numVertices)))}
    (hQ : (collaredCompletion (baseUnion m₀ m₁) F.T.complex.toPreAbstractSimplicialComplex
      singleton F.baseMap).IsOrientation Q)
    (htop : ∀ s : Fin 4 → Fin F.T.numVertices,
      (fun i => ((top (s i) : CollarVertex (BaseVertex m₀ m₁) _) : WithTop _)) ∈ Q ↔
        s ∈ F.T.signedOrderings fun t => -F.sign t)
    (v : Fin 4 → CollarVertex (BaseVertex m₀ m₁) (Fin F.T.numVertices))
    (hv : Finset.univ.image v ∈ F.collaredComplex.faces) :
    (↑) ∘ v ∈ Q ↔ v ∈ collaredOrderings (baseUnion m₀ m₁) F.baseMap
      (F.T.signedOrderings fun t => -F.sign t) := by
  classical
  set N := collaredCompletion (baseUnion m₀ m₁) F.T.complex.toPreAbstractSimplicialComplex
    singleton F.baseMap
  let Qc := {v : Fin 4 → CollarVertex (BaseVertex m₀ m₁) (Fin F.T.numVertices) |
    Finset.univ.image v ∈ F.collaredComplex.faces ∧ (↑) ∘ v ∈ Q}
  have hup : ∀ {v : Fin 4 → CollarVertex (BaseVertex m₀ m₁) (Fin F.T.numVertices)},
      Finset.univ.image v ∈ F.collaredComplex.faces →
        Finset.univ.image (((↑) : CollarVertex (BaseVertex m₀ m₁) _ → WithTop _) ∘ v) ∈ N.faces :=
    fun h => by
      rw [← Finset.image_image]
      exact mem_collaredCompletion_image.2 h
  have hpair := isManifoldPair_collared F.baseMap_injective F.isManifoldPair_baseUnion
  have hQc : F.collaredComplex.IsOrientation Qc := by
    refine ⟨fun v hv => ⟨(hQ.1 _ hv.2).1.of_comp, hv.1⟩, fun v hv hvf π => ?_,
      fun v w hv hvf hw hwf h0 hoff => ?_, hpair.finite, hpair.card_le⟩
    · have hπ : Finset.univ.image (v ∘ π) ∈ F.collaredComplex.faces := by
        rwa [image_comp_perm]
      simp only [Qc, Set.mem_ofPred_eq, hπ, hvf, true_and]
      exact hQ.2.1 _ (WithTop.coe_injective.comp hv) (hup hvf) π
    · simp only [Qc, Set.mem_ofPred_eq, hvf, hwf, true_and]
      exact hQ.2.2.1 _ _ (WithTop.coe_injective.comp hv) (hup hvf)
        (WithTop.coe_injective.comp hw) (hup hwf) (fun e => h0 (WithTop.coe_injective e))
        fun i hi => congrArg _ (hoff i hi)
  have heq : Qc = collaredOrderings (baseUnion m₀ m₁) F.baseMap
      (F.T.signedOrderings fun t => -F.sign t) :=
    eq_of_isOrientation_collared F.baseMap_injective F.isManifoldPair_baseUnion
      F.isOrientation_signedOrderings_neg hQc fun s hs hsf => by
        refine Iff.trans ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩ (htop s)
        rw [← Finset.image_image]
        exact Or.inl ⟨_, hsf, rfl⟩
  rw [← heq]
  exact ⟨fun h => ⟨hv, h⟩, fun h => h.2⟩

/-- At the top the chain of an orientation of the completion that is that of the signs is the
chain of the signs. -/
theorem orientationChain_top_eq
    {P : Set (Fin 4 → WithTop (CollarVertex (BaseVertex m₀ m₁) (Fin F.T.numVertices)))}
    (hP : (collaredCompletion (baseUnion m₀ m₁) F.T.complex.toPreAbstractSimplicialComplex
      singleton F.baseMap).IsOrientation P)
    (hagree : ∀ v, Finset.univ.image v ∈ F.collaredComplex.faces → ((↑) ∘ v ∈ P ↔
      v ∈ collaredOrderings (baseUnion m₀ m₁) F.baseMap
        (F.T.signedOrderings fun s => -F.sign s)))
    (s : Fin 4 → Fin F.T.numVertices) :
    orientationChain P
        (fun i => ((top (s i) : CollarVertex (BaseVertex m₀ m₁) _) : WithTop _)) =
      orientationChain (F.T.signedOrderings fun t => -F.sign t) s := by
  classical
  have key : ∀ r : Fin 4 → Fin F.T.numVertices,
      (fun i => ((top (r i) : CollarVertex (BaseVertex m₀ m₁) _) : WithTop _)) ∈ P ↔
        r ∈ F.T.signedOrderings fun t => -F.sign t := by
    intro r
    constructor
    · intro h
      have hf : Finset.univ.image (top ∘ r) ∈ F.collaredComplex.faces := by
        refine mem_collaredCompletion_image.1 ?_
        rw [Finset.image_image]
        exact (hP.1 _ h).2
      rcases (hagree (top ∘ r) hf).1 h with ⟨r', hr', he⟩ | hw
      · obtain rfl : r' = r := funext fun i => top_injective (congrFun he i)
        exact hr'
      · obtain ⟨a, b, c, π, -, -, Z, Zab, Za, Zb, -, -, -, -, hw⟩ := hw
        rcases hw with hw | hw | hw | hw | hw | hw | hw | hw <;>
          exact absurd (congrFun hw (π.symm 3)) (by simp)
    · intro h
      refine (hagree (top ∘ r) ?_).2 (Or.inl ⟨r, h, rfl⟩)
      rw [← Finset.image_image]
      exact Or.inl ⟨_, (F.isOrientation_signedOrderings_neg.1 r h).2, rfl⟩
  have h2 := key (s ∘ Equiv.swap (0 : Fin 4) 1)
  rw [orientationChain_apply hP.finite,
    orientationChain_apply F.isOrientation_signedOrderings_neg.finite]
  simp only [Function.comp_def] at h2 ⊢
  rw [if_congr (key s) rfl rfl, if_congr h2 rfl rfl]

variable {φ R}

/-- The completed sum at a gauge trivial on the bases is the value between the collars. -/
theorem completedSum_eq_collar_mul_value (hγ : γ.IsGFusion k)
    (hdim : ∀ (n : ℕ) (I : Fin n → C), γ.IsRepresentativeSimples k 1 I →
      ∑ i, _root_.StateSum.sphericalTrace k (I i) (𝟙 _) ^ 2 ≠ 0)
    {κ : WithTop (CollarVertex (BaseVertex m₀ m₁) (Fin F.T.numVertices)) → ℕ} (hκ : StrictMono κ)
    {l : Fin F.T.numVertices → G} (hl : ∀ u, l (F.baseMap u) = 1)
    {P : Set (Fin 4 → WithTop (CollarVertex (BaseVertex m₀ m₁) (Fin F.T.numVertices)))}
    (hP : ∀ v, Finset.univ.image v ∈ F.collaredComplex.faces → ((↑) ∘ v ∈ P ↔
      v ∈ collaredOrderings (baseUnion m₀ m₁) F.baseMap
        (F.T.signedOrderings fun s => -F.sign s)))
    (c₀ : m₀.Col φ R) (c₁ : m₁.Col φ R) :
    completedSum φ R F.baseMap (F.deg φ) id singleton κ c₀ c₁
        F.T.complex.toPreAbstractSimplicialComplex l P =
      (PivotalCategoryB.categoryDim k (R.S 1))⁻¹ ^ (1 + m₀.T.numVertices) *
        (m₁.collarValue φ R * F.value φ R * m₀.collarValue φ R) c₁ c₀ := by
  classical
  rw [F.completedSum_eq φ R hκ (F.deg φ) hl hP c₀ c₁]
  refine congrArg _ ?_
  have hl₀ : ∀ v, l (F.ι₀ v) = 1 := fun v => by simpa using hl (toLex (Sum.inl v))
  have hl₁ : ∀ v, l (F.ι₁ v) = 1 := fun v => by simpa using hl (toLex (Sum.inr v))
  have hflat : ∀ f ∈ F.T.faces, IsFlatOn (F.deg φ) f := fun f hf => F.isFlatOn_deg φ hf
  have hval : (Matrix.of fun b a => (PivotalCategoryB.categoryDim k (R.S 1))⁻¹ ^
      (F.T.numVertices - m₀.T.numVertices) * F.degSum φ R a b (gaugeDeg l (F.deg φ))) =
      F.value φ R := by
    ext b a
    rw [Matrix.of_apply, F.value_eq_degSum φ R a b]
    refine congrArg _ (F.degSum_gaugeDeg φ R hl₀ hl₁
      (fun v h₀ h₁ h hh hbase g => ?_) hflat)
    exact F.degSum_gaugeDeg_update φ R hγ hdim a b h₀ h₁ hh hbase g
  rw [← hval]
  refine F.collaredSum_eq_mul φ R c₀ c₁ (gaugeDeg l (F.deg φ))
    (fun f hf => (hflat f hf).gaugeDeg l) (fun u v h => ?_) (fun u v h => ?_)
    (fun r => ?_) (fun r => ?_)
  · rw [_root_.StateSum.gaugeDeg_of_eq_one _ (hl₀ u) (hl₀ v), F.deg_ι₀ φ h]
  · rw [_root_.StateSum.gaugeDeg_of_eq_one _ (hl₁ u) (hl₁ v), F.deg_ι₁ φ h]
  · rw [← F.mem_negativeTriangles₀_iff r]
    refine and_congr ?_ Iff.rfl
    rw [show (fun i => inBase₀ m₀ m₁ (r i)) = inBase₀ m₀ m₁ ∘ r from rfl, ← Finset.image_image]
    refine ⟨?_, fun h => Or.inl ⟨_, h, rfl⟩⟩
    rintro (⟨s, hs, he⟩ | ⟨s, hs, he⟩)
    · exact Finset.image_injective (inBase₀_injective m₀ m₁) he ▸ hs
    · have := he ▸ Finset.mem_image_of_mem (inBase₀ m₀ m₁)
        (Finset.mem_image_of_mem r (Finset.mem_univ 0))
      simp [inBase₀] at this
  · rw [← F.mem_negativeTriangles₁_iff r]
    refine and_congr ?_ Iff.rfl
    rw [show (fun i => inBase₁ m₀ m₁ (r i)) = inBase₁ m₀ m₁ ∘ r from rfl, ← Finset.image_image]
    refine ⟨?_, fun h => Or.inr ⟨_, h, rfl⟩⟩
    rintro (⟨s, hs, he⟩ | ⟨s, hs, he⟩)
    · have := he ▸ Finset.mem_image_of_mem (inBase₁ m₀ m₁)
        (Finset.mem_image_of_mem r (Finset.mem_univ 0))
      simp [inBase₁] at this
    · exact Finset.image_injective (inBase₁_injective m₀ m₁) he ▸ hs

variable {F}

/-- **Fillings that are homotopic relative to the boundary agree between collars.** -/
theorem collar_mul_value_eq (hγ : γ.IsGFusion k)
    (hdim : ∀ (n : ℕ) (I : Fin n → C), γ.IsRepresentativeSimples k 1 I →
      ∑ i, _root_.StateSum.sphericalTrace k (I i) (𝟙 _) ^ 2 ≠ 0)
    (F F' : Filling W m₀ m₁) (g : Canon.PLHomeomorph F.T.complex F'.T.complex)
    (c : C(F.T.complex.stdRealization, F'.T.complex.stdRealization))
    (hc : ∀ y, (c y : Fin F'.T.numVertices → ℝ) = g.toFun y)
    (hH : ContinuousMap.HomotopicRel (F.T.toHomeomorph : C(F.T.complex.stdRealization, W.W))
      ((F'.T.toHomeomorph : C(F'.T.complex.stdRealization, W.W)).comp c)
      (F.T.toHomeomorph ⁻¹' (𝓡∂ 3).boundary W.W)) :
    m₁.collarValue φ R * F.value φ R * m₀.collarValue φ R =
      m₁.collarValue φ R * F'.value φ R * m₀.collarValue φ R := by
  classical
  have hD : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0 := R.categoryDim_ne_zero hdim
  obtain ⟨A, e, p, hA, he, hA', hpos, haff, hsupp⟩ := Canon.Stellar.exists_common_subdivision g
  have hcA := hA.carried_of_base
  have hcA' := hA'.carried_of_base
  have hcx : IsComplex A := (isComplex_iff_of_linked hA).1
    (isComplex_image (isComplex_baseFaces F.T.complex) _)
  obtain ⟨κ, hκ⟩ := exists_isCollarCode m₀ m₁ (Label (Fin F.T.numVertices))
  obtain ⟨κ', hκ'⟩ := exists_isCollarCode m₀ m₁ (Label (Fin F'.T.numVertices))
  have hcode : ∀ n, ∃ ν : WithTop (CollarVertex (BaseVertex m₀ m₁) (Fin n)) → ℕ, StrictMono ν :=
    fun n => ⟨_, (Fin.val_strictMono).comp
      (Fintype.orderIsoFinOfCardEq (WithTop (CollarVertex (BaseVertex m₀ m₁) (Fin n)))
        rfl).symm.strictMono⟩
  obtain ⟨ν, hν⟩ := hcode F.T.numVertices
  obtain ⟨ν', hν'⟩ := hcode F'.T.numVertices
  refine Matrix.ext fun c₁ c₀ => ?_
  -- the second filling, its names and the subdivision
  have hK0' := isSingularManifold_collaredCompletion F'.baseMap_injective
    F'.isManifoldPair_baseUnion
  obtain ⟨P', hP', hagree'⟩ := F'.exists_orientation_completion
  have hlab' : Set.InjOn (mapTopTop baseLabel) (collaredCompletion (baseUnion m₀ m₁)
      F'.T.complex.toPreAbstractSimplicialComplex singleton F'.baseMap).vertices :=
    injOn_mapTopTop Canon.Stellar.baseLabel_injective.injOn
  have hs' := hasSameSums_of_linked hγ hD hκ' (F'.hasBaseDegrees φ) minVertex_mem
    (fun _ _ => minVertex_congr) (fun _ _ _ => minVertex_eq_or_eq) hA'
  rw [generated_labelledFaces, generated_image hcx] at hs'
  obtain ⟨hK2, hQ2⟩ := hs'.1 (by
    rw [F'.collaredCompletion_baseLabel]
    exact hK0'.map_of_injOn hlab')
  obtain ⟨Q', hQ', hpush', hsum'⟩ := hQ2 _ (by
    rw [F'.collaredCompletion_baseLabel]
    exact hP'.map_of_injOn hlab')
  have heA : Set.InjOn e (generated A).vertices :=
    he.mono Canon.Stellar.vertices_generated_subset
  have hmatch : ∀ a ∈ (generated A).faces, ∀ σ ∈ (baseUnion m₀ m₁).faces,
      (a.image e).biUnion carrier ⊆ σ.image F'.baseMap ↔
        a.biUnion carrier ⊆ σ.image F.baseMap := fun a ha σ hσ =>
    biUnion_carrier_subset_iff hH hc hcA hpos hsupp ((mem_generated hcx).1 ha).2 hσ
  rw [collaredCompletion_map hmatch] at hK2 hQ'
  have hinj : Set.InjOn (mapTopTop e) (collaredCompletion (baseUnion m₀ m₁) (generated A) carrier
      F.baseMap).vertices := injOn_mapTopTop heA
  have hKA := IsSingularManifold.of_map hinj hK2
  obtain ⟨PA, hPA, rfl⟩ := hQ'.exists_image_eq hinj
  -- the sum travels to the first filling
  have hS : completedSum φ R F'.baseMap (F'.deg φ) id singleton ν' c₀ c₁
      F'.T.complex.toPreAbstractSimplicialComplex 1 P' ∈
        completedSums φ R F.baseMap (F.deg φ) minVertex carrier κ c₀ c₁ (generated A) PA := by
    refine exists_completedSum_subdivision φ R hH hc hcA hpos hsupp hcx hcA' haff hD he hκ hκ' hKA
      hPA ?_
    rw [← hsum' c₀ c₁]
    exact ⟨1, fun _ _ _ _ => rfl,
      F'.completedSum_baseLabel φ R hD (.of_strictMono hν') hκ' (fun _ => rfl) hK0' hP' c₀ c₁⟩
  have hs := hasSameSums_of_linked hγ hD hκ (F.hasBaseDegrees φ) minVertex_mem
    (fun _ _ => minVertex_congr) (fun _ _ _ => minVertex_eq_or_eq) hA
  rw [generated_labelledFaces] at hs
  obtain ⟨hKlab, hQlab⟩ := hs.2 hKA
  obtain ⟨Q, hQ, hpush, hsum⟩ := hQlab PA hPA
  rw [hsum c₀ c₁] at hS
  obtain ⟨l, hl, hSl⟩ := hS
  have hlab : Set.InjOn (mapTopTop baseLabel) (collaredCompletion (baseUnion m₀ m₁)
      F.T.complex.toPreAbstractSimplicialComplex singleton F.baseMap).vertices :=
    injOn_mapTopTop Canon.Stellar.baseLabel_injective.injOn
  have hK0 := isSingularManifold_collaredCompletion F.baseMap_injective
    F.isManifoldPair_baseUnion
  rw [F.collaredCompletion_baseLabel] at hQ
  obtain ⟨QF, hQF, rfl⟩ := hQ.exists_image_eq hlab
  -- the orientations agree at the top
  have hpushF' : push (mapTopTop (minVertex (N := Fin F'.T.numVertices)))
      (orientationChain ((mapTopTop baseLabel ∘ ·) '' P')) = orientationChain P' := by
    rw [hP'.orientationChain_image hlab', Canon.Stellar.push_push, mapTopTop_comp]
    simp only [Function.comp_def, minVertex_baseLabel, mapTopTop_id]
    exact Finsupp.mapDomain_id
  have hpushF : push (mapTopTop (minVertex (N := Fin F.T.numVertices)))
      (orientationChain ((mapTopTop baseLabel ∘ ·) '' QF)) = orientationChain QF := by
    rw [hQF.orientationChain_image hlab, Canon.Stellar.push_push, mapTopTop_comp]
    simp only [Function.comp_def, minVertex_baseLabel, mapTopTop_id]
    exact Finsupp.mapDomain_id
  have hψ : push (mapTopTop (minVertex ∘ e)) (orientationChain PA) = orientationChain P' := by
    rw [← hpushF', hpush', hPA.orientationChain_image hinj, Canon.Stellar.push_push,
      mapTopTop_comp]
  have htop : ∀ s : Fin 4 → Fin F.T.numVertices,
      (fun i => ((top (s i) : CollarVertex (BaseVertex m₀ m₁) _) : WithTop _)) ∈ QF ↔
        s ∈ F.T.signedOrderings fun t => -F.sign t := fun s => by
    rw [← hQF.orientationChain_eq_one_iff,
      ← F.isOrientation_signedOrderings_neg.orientationChain_eq_one_iff, ← hpushF, ← hpush]
    refine Iff.of_eq (congrArg (· = 1) ?_)
    exact push_mapTopTop_top_eq hH hc hcA hcA' hcx hpos hsupp haff minVertex_mem minVertex_mem
      (hPA.isCycle_orientationChain hKA)
      (fun r => hψ.symm ▸ F'.orientationChain_top_eq hP' hagree' r) s
  have hlF : ∀ u, (fun v => l (baseLabel v)) (F.baseMap u) = 1 := fun u =>
    hl _ {u} (by
      rcases (vertices_baseUnion m₀ m₁).ge (Set.mem_univ u) with h | h
      exacts [Or.inl h, Or.inr h]) (by rw [Canon.Stellar.carrier_baseLabel]; simp)
  refine mul_left_cancel₀ (pow_ne_zero (1 + m₀.T.numVertices) (inv_ne_zero hD)) ?_
  rw [← F.completedSum_eq_collar_mul_value hγ hdim hν (l := fun v => l (baseLabel v)) hlF
      (F.mem_collaredOrderings_of_top hQF htop) c₀ c₁,
    ← F'.completedSum_eq_collar_mul_value hγ hdim hν' (l := 1) (fun _ => rfl) hagree' c₀ c₁,
    ← hSl]
  exact (F.completedSum_baseLabel φ R hD (.of_strictMono hν) hκ (fun _ => rfl) hK0 hQF c₀ c₁).symm

end Filling

end HQFT.StateSum

end
