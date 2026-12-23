/-
The operator of a Morse decomposition is the state sum of the bordism.
-/
import Canon.Lemmas.Bordism.MorseNormalise
import Canon.Lemmas.Bordism.MorsePeel
import Canon.Lemmas.Bordism.MorseSlicing
import Canon.Lemmas.Bordism.SlabStateSum
import Canon.Lemmas.Bordism.StateSumFunctor

/-!
# The operator of a Morse decomposition is the state sum of the bordism

Let `C` be a commutative Frobenius algebra and let `s` be a slicing of an adapted Morse function
`f` on a two-dimensional bordism `W`.  This file shows that the operator
`BordismB.morseOperator s k C` of Moore and Segal, the composite of the operators of the slabs of
`s`, is the state sum `BordismB.stateSumMap G k C W` of the bordism: the linear map computed from
the components of `W`, the components of its two ends which they contain, and their genera.  In
particular the operator depends neither on the Morse function nor on the slicing.

The proof never moves the slicing.  For every level `tᵢ` of `s` one considers the bordisms `V`
that are embedded in `W` as the part above this level (`IsUpperPart`).  By downward induction on
the level, the composite of the operators of the slabs above `tᵢ` is the state sum of `V`: the
slab between `tᵢ` and `tᵢ₊₁` is peeled off `V` as an elementary bordism `E`, whose state sum is
the operator of the slab because its components have genus zero and meet its ends
(`morseOperator.cospan_eq_stateSumMap`), and state sums compose under gluing.

## Main definitions

* `BordismB.AdaptedMorseFunction.Slicing.upperOperator`: the operator of the slabs above a level.
* `BordismB.AdaptedMorseFunction.Slicing.IsUpperPart`: a bordism embedded as the part above a
  level.

## Main results

* `BordismB.morseOperator.cospan_eq_stateSumMap`: the operator of one slab is a state sum.
* `BordismB.AdaptedMorseFunction.Slicing.IsUpperPart.exists_isGluing`: peeling a slab off an
  upper part.
* `BordismB.AdaptedMorseFunction.Slicing.exists_isUpperPart`: the part above a level is the
  image of a bordism.
* `BordismB.AdaptedMorseFunction.Slicing.IsUpperPart.upperOperator_eq`: the induction.
* `BordismB.morseOperator_eq_stateSumMap`: the operator of a slicing is the state sum of the
  bordism.
* `BordismB.morseOperator_eq_morseOperator`: the operator does not depend on the function.
-/

open scoped Manifold ContDiff TensorProduct
open Set Function PiTensorProduct

noncomputable section

namespace BordismB

section Helpers

/-- Two injective families with the same range differ by a bijection of their index types. -/
theorem exists_equiv_of_range_eq {α β γ : Type*} {u : α → γ} {v : β → γ} (hu : Injective u)
    (hv : Injective v) (h : range u = range v) : ∃ σ : α ≃ β, ∀ a, u a = v (σ a) := by
  refine ⟨(_root_.Equiv.ofInjective u hu).trans
    ((_root_.Equiv.setCongr h).trans (_root_.Equiv.ofInjective v hv).symm), fun a => ?_⟩
  simp [_root_.Equiv.apply_ofInjective_symm]

/-- If a map carries the end of one collar to the end of another, it carries the part of the
first end over a subset of the base to the part of the second end over that subset. -/
theorem image_image_collar_zero {Y X X' : Type*} {A : EuclideanHalfSpace 1 × Y → X}
    {B : EuclideanHalfSpace 1 × Y → X'} {φ : X → X'}
    (h : ∀ y, φ (A (Manifold.halfLineMk 0, y)) = B (Manifold.halfLineMk 0, y)) (P : Y → Prop) :
    φ '' (A '' {z | z.1.1 0 = 0 ∧ P z.2}) = B '' {z | z.1.1 0 = 0 ∧ P z.2} := by
  ext x
  constructor
  · rintro ⟨_, ⟨⟨t, y⟩, ⟨hz0, hzP⟩, rfl⟩, rfl⟩
    obtain rfl : t = Manifold.halfLineMk 0 := (halfLine_coord_eq_zero_iff t).1 hz0
    exact ⟨(Manifold.halfLineMk 0, y), ⟨hz0, hzP⟩, (h y).symm⟩
  · rintro ⟨⟨t, y⟩, ⟨hz0, hzP⟩, rfl⟩
    obtain rfl : t = Manifold.halfLineMk 0 := (halfLine_coord_eq_zero_iff t).1 hz0
    exact ⟨A (Manifold.halfLineMk 0, y), ⟨(Manifold.halfLineMk 0, y), ⟨hz0, hzP⟩, rfl⟩, h y⟩

/-- Reindexing a tensor power along a composite of bijections. -/
theorem reindex_trans_toLinearMap (k : Type*) [CommSemiring k] (C : Type*) [AddCommMonoid C]
    [Module k C] {ι₁ ι₂ ι₃ : Type*} (e : ι₁ ≃ ι₂) (e' : ι₂ ≃ ι₃) :
    (reindex k (fun _ : ι₁ => C) (e.trans e')).toLinearMap =
      (reindex k (fun _ : ι₂ => C) e').toLinearMap ∘ₗ
        (reindex k (fun _ : ι₁ => C) e).toLinearMap := by
  rw [← PiTensorProduct.reindex_trans]
  rfl

/-- The inverse of the reindexing of a tensor power along a composite of bijections. -/
theorem reindex_trans_symm_toLinearMap (k : Type*) [CommSemiring k] (C : Type*)
    [AddCommMonoid C] [Module k C] {ι₁ ι₂ ι₃ : Type*} (e : ι₁ ≃ ι₂) (e' : ι₂ ≃ ι₃) :
    (reindex k (fun _ : ι₁ => C) (e.trans e')).symm.toLinearMap =
      (reindex k (fun _ : ι₁ => C) e).symm.toLinearMap ∘ₗ
        (reindex k (fun _ : ι₂ => C) e').symm.toLinearMap := by
  rw [← PiTensorProduct.reindex_trans]
  rfl

end Helpers

section OneSlab

/-- The union of the components of the range of an inducing map that meet the image of a
nonempty subset of one connected component of the source is the image of that component. -/
theorem morseOperator.componentsMeeting_range_image {E X : Type*} [TopologicalSpace E]
    [TopologicalSpace X] {κ : E → X} (hκ : Topology.IsInducing κ) {A : Set E}
    {K : ConnectedComponents E} (hA : A.Nonempty)
    (hAK : ∀ w ∈ A, ConnectedComponents.mk w = K) :
    morseOperator.componentsMeeting (range κ) (κ '' A) =
      κ '' (ConnectedComponents.mk ⁻¹' {K}) := by
  ext x
  constructor
  · intro hx
    obtain ⟨_, ⟨w, hw, rfl⟩, hx⟩ := mem_iUnion₂.1 hx
    rw [← Manifold.image_connectedComponent_eq_connectedComponentIn hκ w] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    exact ⟨z, (ConnectedComponents.coe_eq_coe'.2 hz).trans (hAK w hw), rfl⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨w, hw⟩ := hA
    refine mem_iUnion₂.2 ⟨κ w, mem_image_of_mem _ hw, ?_⟩
    rw [← Manifold.image_connectedComponent_eq_connectedComponentIn hκ w]
    have hz' : ConnectedComponents.mk z = K := hz
    exact ⟨z, ConnectedComponents.coe_eq_coe'.1 (hz'.trans (hAK w hw).symm), rfl⟩

/-- The images of the connected components of a space under an injective map are pairwise
distinct. -/
theorem injective_image_preimage_mk {E X : Type*} [TopologicalSpace E] {κ : E → X}
    (hκ : Injective κ) :
    Injective fun K : ConnectedComponents E => κ '' (ConnectedComponents.mk ⁻¹' {K}) := by
  intro K K' h
  have h' : ConnectedComponents.mk ⁻¹' {K} = ConnectedComponents.mk ⁻¹' {K'} :=
    hκ.image_injective h
  obtain ⟨z, hz⟩ := ConnectedComponents.surjective_coe K
  have h1 : z ∈ ConnectedComponents.mk ⁻¹' {K} := hz
  rw [h'] at h1
  exact hz.symm.trans h1

universe u

variable (G : GenusData) (k : Type u) [CommRing k] (C : Type u) [CommRing C] [Algebra k C]
  [Coalgebra k C] [FrobeniusAlgebra k C]

/-- **The operator of one slab is a state sum.**  Let `E` be a two-dimensional bordism all of
whose components have genus zero and meet an end, embedded in a Hausdorff space by `κ`, and let
the components of its two ends be enumerated by `e` and `e'`.  The operator of the slab `κ E`,
for the circles `κ (E.inCollar ({0} × K))` and `κ (E.outCollar ({0} × K'))` in the order of the
enumerations, is the state sum of `E`, conjugated by the reindexings along `e` and `e'`. -/
theorem morseOperator.cospan_eq_stateSumMap {L L' : ClosedOrientedManifold 1} (E : BordismB L L')
    {X : Type} [TopologicalSpace X] [T2Space X] {κ : E.carrier → X} (hκ : Continuous κ)
    (hκi : Injective κ) {m m' : ℕ} (e : Fin m ≃ ConnectedComponents L.carrier)
    (e' : Fin m' ≃ ConnectedComponents L'.carrier) {circ : Fin m → Set X}
    {circ' : Fin m' → Set X}
    (hcirc : ∀ a, circ a =
      κ '' (E.inCollar '' {z | z.1.1 0 = 0 ∧ ConnectedComponents.mk z.2 = e a}))
    (hcirc' : ∀ b, circ' b =
      κ '' (E.outCollar '' {z | z.1.1 0 = 0 ∧ ConnectedComponents.mk z.2 = e' b}))
    (hgenus : ∀ K, G.genus E K = 0)
    (hcover : ∀ K : ConnectedComponents E.carrier, K ∈ range E.compIn ∪ range E.compOut) :
    morseOperator.cospan k C (fun a => morseOperator.componentsMeeting (range κ) (circ a))
        (fun b => morseOperator.componentsMeeting (range κ) (circ' b)) =
      (reindex k (fun _ => C) e').symm.toLinearMap ∘ₗ stateSumMap G k C E ∘ₗ
        (reindex k (fun _ => C) e).toLinearMap := by
  have hind : Topology.IsInducing κ := (hκ.isClosedEmbedding hκi).isInducing
  have h1 : ∀ a, morseOperator.componentsMeeting (range κ) (circ a) =
      κ '' (ConnectedComponents.mk ⁻¹' {E.compIn (e a)}) := by
    intro a
    rw [hcirc]
    obtain ⟨y, hy⟩ := ConnectedComponents.surjective_coe (e a)
    refine morseOperator.componentsMeeting_range_image hind
      ⟨E.inCollar (Manifold.halfLineMk 0, y), (Manifold.halfLineMk 0, y),
        ⟨(halfLine_coord_eq_zero_iff _).2 rfl, hy⟩, rfl⟩ ?_
    rintro _ ⟨z, ⟨hz0, hzK⟩, rfl⟩
    have hz : z = (Manifold.halfLineMk 0, z.2) :=
      Prod.ext ((halfLine_coord_eq_zero_iff _).1 hz0) rfl
    rw [← hzK, hz]
    rfl
  have h2 : ∀ b, morseOperator.componentsMeeting (range κ) (circ' b) =
      κ '' (ConnectedComponents.mk ⁻¹' {E.compOut (e' b)}) := by
    intro b
    rw [hcirc']
    obtain ⟨y, hy⟩ := ConnectedComponents.surjective_coe (e' b)
    refine morseOperator.componentsMeeting_range_image hind
      ⟨E.outCollar (Manifold.halfLineMk 0, y), (Manifold.halfLineMk 0, y),
        ⟨(halfLine_coord_eq_zero_iff _).2 rfl, hy⟩, rfl⟩ ?_
    rintro _ ⟨z, ⟨hz0, hzK⟩, rfl⟩
    have hz : z = (Manifold.halfLineMk 0, z.2) :=
      Prod.ext ((halfLine_coord_eq_zero_iff _).1 hz0) rfl
    rw [← hzK, hz]
    rfl
  have h3 : morseOperator.cospan k C
      (fun a => morseOperator.componentsMeeting (range κ) (circ a))
      (fun b => morseOperator.componentsMeeting (range κ) (circ' b)) =
      FrobeniusAlgebra.stateSum k C (fun a => E.compIn (e a)) (fun b => E.compOut (e' b)) 0 := by
    refine morseOperator.cospan_eq_stateSum_of_injective k C (injective_image_preimage_mk hκi)
      _ _ _ _ (fun a => (h1 a).symm) (fun b => (h2 b).symm) fun K => ?_
    rcases hcover K with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact Or.inl ⟨e.symm a, by simp⟩
    · exact Or.inr ⟨e'.symm b, by simp⟩
  have h5 : stateSumMap G k C E = FrobeniusAlgebra.stateSum k C E.compIn E.compOut 0 := by
    unfold stateSumMap
    rw [show G.genus E = 0 from funext hgenus]
  rw [h3, h5, PiTensorProduct.reindex_symm, FrobeniusAlgebra.stateSum_comp_reindex,
    FrobeniusAlgebra.reindex_comp_stateSum]
  rfl

end OneSlab

variable {M N : ClosedOrientedManifold 1} {W : BordismB M N}

namespace AdaptedMorseFunction.Slicing

variable {f : AdaptedMorseFunction W} {p q : ℕ} {oin : Fin p ≃ ConnectedComponents M.carrier}
  {oout : Fin q ≃ ConnectedComponents N.carrier} (s : f.Slicing oin oout)

section Operators

variable (k : Type*) (C : Type*) [CommSemiring k] [CommSemiring C] [Algebra k C] [Coalgebra k C]

/-- The operator of the slabs above the level `tᵢ` of a slicing, from the tensor power of `C`
indexed by the circles of the level `tᵢ` to the one indexed by the circles of the last level:
the composite of the operators of these slabs, the lowest slab acting first. -/
def upperOperator (i : Fin (s.slabs + 1)) :
    ⨂[k]^(s.count i) C →ₗ[k] ⨂[k]^(s.count (Fin.last s.slabs)) C :=
  Fin.reverseInduction
    (motive := fun i => ⨂[k]^(s.count i) C →ₗ[k] ⨂[k]^(s.count (Fin.last s.slabs)) C)
    LinearMap.id
    (fun i V => V.comp (morseOperator.cospan k C (s.incoming i) (s.outgoing i))) i

/-- Above the last level there is no slab. -/
theorem upperOperator_last : s.upperOperator k C (Fin.last s.slabs) = LinearMap.id :=
  Fin.reverseInduction_last ..

/-- The operator of the slabs above a level is the operator of the slabs above the next level
after the operator of the slab between the two levels. -/
theorem upperOperator_castSucc (i : Fin s.slabs) :
    s.upperOperator k C i.castSucc =
      (s.upperOperator k C i.succ).comp (morseOperator.cospan k C (s.incoming i) (s.outgoing i)) :=
  Fin.reverseInduction_castSucc ..

/-- The operator of no slab is the identity. -/
theorem partialOperator_zero : s.partialOperator k C 0 = LinearMap.id :=
  Fin.induction_zero ..

/-- The operator of the first `i + 1` slabs is the operator of the slab `i` after the operator
of the first `i` slabs. -/
theorem partialOperator_succ (i : Fin s.slabs) :
    s.partialOperator k C i.succ =
      (morseOperator.cospan k C (s.incoming i) (s.outgoing i)).comp
        (s.partialOperator k C i.castSucc) :=
  Fin.induction_succ ..

/-- The operator of all slabs is the operator of the slabs above a level after the operator of
the slabs below it. -/
theorem upperOperator_comp_partialOperator (i : Fin (s.slabs + 1)) :
    (s.upperOperator k C i).comp (s.partialOperator k C i) =
      s.partialOperator k C (Fin.last s.slabs) := by
  induction i using Fin.reverseInduction with
  | last => rw [upperOperator_last, LinearMap.id_comp]
  | cast i ih =>
    rw [upperOperator_castSucc, LinearMap.comp_assoc, ← partialOperator_succ, ih]

/-- The operator of all slabs is the operator of the slabs above the level `t₀`. -/
theorem partialOperator_last :
    s.partialOperator k C (Fin.last s.slabs) = s.upperOperator k C 0 := by
  rw [← s.upperOperator_comp_partialOperator k C 0, partialOperator_zero, LinearMap.comp_id]

end Operators

/-- The part of the bordism above the level `tᵢ` of a slicing, as a bordism `V` from a closed
one-manifold `L` with a map `ι` into the ambient bordism: `ι` is continuous and injective onto
the set where the function is at least `tᵢ`, a local diffeomorphism off the incoming end of `V`,
the function pulled back by `ι` is an adapted Morse function on `V` normalised along the collars,
the circles of the level `tᵢ` are the images of the components of `L` in the order of the
enumeration `e`, and `ι` respects the outgoing ends. -/
structure IsUpperPart (i : Fin (s.slabs + 1)) {L : ClosedOrientedManifold 1} (V : BordismB L N)
    (ι : V.carrier → W.carrier) (e : Fin (s.count i) ≃ ConnectedComponents L.carrier) : Prop where
  /-- The map is continuous. -/
  continuous : Continuous ι
  /-- The map is injective. -/
  injective : Injective ι
  /-- The image is the part of the bordism above the level. -/
  range_eq : range ι = {x | s.level i ≤ f.toFun x}
  /-- The map is a local diffeomorphism off the incoming end. -/
  isLocalDiffeomorphAt : ∀ w, w ∉ V.inCollar '' {z | z.1.1 0 = 0} →
    IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ ι w
  /-- The function is an adapted Morse function on the part, normalised along the collars. -/
  isMorseOn : IsMorseOn V (f.toFun ∘ ι) (s.level i) 1
  /-- The circles of the level are the components of the incoming end, in the given order. -/
  circle_eq : ∀ a, s.circle i a =
    ι '' (V.inCollar '' {z | z.1.1 0 = 0 ∧ ConnectedComponents.mk z.2 = e a})
  /-- The map respects the outgoing ends. -/
  apply_outCollar : ∀ y : N.carrier,
    ι (V.outCollar (Manifold.halfLineMk 0, y)) = W.outCollar (Manifold.halfLineMk 0, y)

namespace IsUpperPart

variable {s} {i : Fin (s.slabs + 1)} {L : ClosedOrientedManifold 1} {V : BordismB L N}
  {ι : V.carrier → W.carrier} {e : Fin (s.count i) ≃ ConnectedComponents L.carrier}

/-- The function is at least the level on the upper part. -/
theorem level_le (h : s.IsUpperPart i V ι e) (x : V.carrier) : s.level i ≤ f.toFun (ι x) := by
  have h1 : ι x ∈ range ι := mem_range_self x
  rw [h.range_eq] at h1
  exact h1

/-- A critical point of the pulled back function goes to a critical point of the function. -/
theorem isCriticalPoint_apply (h : s.IsUpperPart i V ι e) {x : V.carrier}
    (hx : x ∈ criticalSet V (f.toFun ∘ ι)) : Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun (ι x) := by
  have hnb := h.isMorseOn.not_mem_boundary_of_mem_criticalSet hx
  rw [V.boundary_eq] at hnb
  exact (Manifold.isCriticalPoint_comp_iff_of_isLocalDiffeomorphAt
    (h.isLocalDiffeomorphAt x fun hin => hnb (Or.inl hin))
    (f.contMDiff_toFun.contMDiffAt.mdifferentiableAt (by simp))).1 hx

/-- A point which goes to a critical point of the function off the level is a critical point of
the pulled back function. -/
theorem mem_criticalSet (h : s.IsUpperPart i V ι e) {x : V.carrier}
    (hx : Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun (ι x)) (hne : f.toFun (ι x) ≠ s.level i) :
    x ∈ criticalSet V (f.toFun ∘ ι) := by
  refine (Manifold.isCriticalPoint_comp_iff_of_isLocalDiffeomorphAt
    (h.isLocalDiffeomorphAt x fun hin => hne ?_)
    (f.contMDiff_toFun.contMDiffAt.mdifferentiableAt (by simp))).2 hx
  obtain ⟨z, hz, rfl⟩ := hin
  exact h.isMorseOn.apply_inCollar_of_eq_zero hz

end IsUpperPart

/-- The enumeration of the components of the outgoing end by the circles of the last level of a
slicing. -/
def outEquiv : Fin (s.count (Fin.last s.slabs)) ≃ ConnectedComponents N.carrier :=
  (finCongr s.count_last).trans oout

/-- The enumeration of the components of the incoming end by the circles of the level `t₀` of a
slicing. -/
def inEquiv : Fin (s.count 0) ≃ ConnectedComponents M.carrier :=
  (finCongr s.count_zero).trans oin

/-- The circles of the last level are the components of the outgoing end. -/
theorem circle_eq_of_eq_last (j : Fin (s.slabs + 1)) (h : j = Fin.last s.slabs)
    (b : Fin (s.count j)) :
    s.circle j b = W.outCollar '' {z | z.1.1 0 = 0 ∧
      ConnectedComponents.mk z.2 = ((finCongr (congrArg s.count h)).trans s.outEquiv) b} := by
  subst h
  have h1 := s.circle_last (Fin.cast s.count_last b)
  rw [show Fin.cast s.count_last.symm (Fin.cast s.count_last b) = b from by simp] at h1
  exact h1

section Peel

variable {s}

/-- **Peeling a slab.**  Let `V` be an upper part of the bordism at the level `tᵢ` of a slicing,
the level `tᵢ₊₁` not being the last.  Then `V` is the gluing of a bordism `E` of genus zero,
generated by the elementary bordisms, with an upper part `V'` at the level `tᵢ₊₁`; the slab
between the two levels is the image of `E`, and the circles of the two levels are the images of
the components of the two ends of `E`. -/
theorem IsUpperPart.exists_isGluing {i : Fin s.slabs} (htop : i.succ ≠ Fin.last s.slabs)
    {L : ClosedOrientedManifold 1} {V : BordismB L N} {ι : V.carrier → W.carrier}
    {e : Fin (s.count i.castSucc) ≃ ConnectedComponents L.carrier}
    (h : s.IsUpperPart i.castSucc V ι e) :
    ∃ (L' : ClosedOrientedManifold 1) (E : BordismB L L') (V' : BordismB L' N)
      (j₁ : E.carrier → V.carrier) (j₂ : V'.carrier → V.carrier)
      (e' : Fin (s.count i.succ) ≃ ConnectedComponents L'.carrier),
      IsGluing E V' V j₁ j₂ ∧ Generated E ∧ IsGenusZero E ∧
        s.IsUpperPart i.succ V' (ι ∘ j₂) e' ∧ s.slab i = range (ι ∘ j₁) ∧
        (∀ a, s.circle i.castSucc a = (ι ∘ j₁) ''
          (E.inCollar '' {z | z.1.1 0 = 0 ∧ ConnectedComponents.mk z.2 = e a})) ∧
        ∀ b, s.circle i.succ b = (ι ∘ j₁) ''
          (E.outCollar '' {z | z.1.1 0 = 0 ∧ ConnectedComponents.mk z.2 = e' b}) := by
  have ht1 : s.level i.succ < 1 := by
    rw [← s.level_last]
    exact s.strictMono_level (lt_of_le_of_ne (Fin.le_last _) htop)
  have hlt : s.level i.castSucc < s.level i.succ := s.strictMono_level i.castSucc_lt_succ
  -- the critical point of the slab
  obtain ⟨x₀, ⟨hx₀c, hx₀I⟩, hx₀u⟩ : ∃! x, Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x ∧
      f.toFun x ∈ Ioo (s.level i.castSucc) (s.level i.succ) := by
    rcases s.existsUnique_critical i with hu | ⟨h1, -⟩
    · exact hu
    · exfalso
      refine htop (Fin.ext ?_)
      have h2 := i.2
      simp only [Fin.val_succ, Fin.val_last]
      exact Nat.le_antisymm (Nat.succ_le_of_lt h2) (Nat.le_add_left_of_le h1.le)
  obtain ⟨p, rfl⟩ : x₀ ∈ range ι := by
    rw [h.range_eq]
    exact hx₀I.1.le
  have hp : p ∈ criticalSet V (f.toFun ∘ ι) := h.mem_criticalSet hx₀c hx₀I.1.ne'
  have huniq : ∀ x ∈ criticalSet V (f.toFun ∘ ι), (f.toFun ∘ ι) x ≤ s.level i.succ → x = p := by
    intro x hx hxt
    have hx' := h.isCriticalPoint_apply hx
    exact h.injective (hx₀u (ι x) ⟨hx', lt_of_le_of_ne (h.level_le x) (s.regular _ hx' _).symm,
      lt_of_le_of_ne hxt (s.regular _ hx' _)⟩)
  obtain ⟨L', E, V', j₁, j₂, hglue, hgenerated, hzero, hr₁, hr₂, hV', -⟩ :=
    h.isMorseOn.exists_isGluing_of_level hp hx₀I.2 ht1 huniq
  -- the incoming end of the part above the next level is the level set
  have hlevelset : (ι ∘ j₂ ∘ V'.inCollar) '' {z | z.1.1 0 = 0} =
      f.toFun ⁻¹' {s.level i.succ} := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hV'.apply_inCollar_of_eq_zero hz
    · intro hx
      have hx' : f.toFun x = s.level i.succ := hx
      obtain ⟨v, rfl⟩ : x ∈ range ι := by
        rw [h.range_eq]
        exact hlt.le.trans hx'.ge
      obtain ⟨w, rfl⟩ : v ∈ range j₂ := by
        rw [hr₂]
        exact hx'.ge
      obtain ⟨z, hz, rfl⟩ := hV'.mem_image_inCollar_of_apply_eq hx'
      exact ⟨z, hz, rfl⟩
  -- the enumeration of the components of the new end by the circles of the level
  obtain ⟨e', he'⟩ : ∃ e' : Fin (s.count i.succ) ≃ ConnectedComponents L'.carrier,
      ∀ b, s.circle i.succ b = (ι ∘ j₂ ∘ V'.inCollar) ''
        {z | z.1.1 0 = 0 ∧ ConnectedComponents.mk z.2 = e' b} := by
    have hc : Continuous (ι ∘ j₂ ∘ V'.inCollar) :=
      h.continuous.comp (hglue.continuous_right.comp V'.continuous_inCollar)
    have hi : Injective (ι ∘ j₂ ∘ V'.inCollar) :=
      h.injective.comp (hglue.injective_right.comp V'.injective_inCollar)
    obtain ⟨hinj, hrange⟩ := Manifold.injective_and_range_image_collar_zero hc hi
      (Fintype.equivFin (ConnectedComponents L'.carrier)).symm
    have hr : range (s.circle i.succ) = range
        (fun a : Fin (Fintype.card (ConnectedComponents L'.carrier)) =>
          (ι ∘ j₂ ∘ V'.inCollar) '' {z | z.1.1 0 = 0 ∧ ConnectedComponents.mk z.2 =
            (Fintype.equivFin (ConnectedComponents L'.carrier)).symm a}) := by
      rw [hrange, s.range_circle, hlevelset]
      ext S
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, rfl⟩
    obtain ⟨σ, hσ⟩ := exists_equiv_of_range_eq (s.injective_circle i.succ) hinj hr
    exact ⟨σ.trans (Fintype.equivFin (ConnectedComponents L'.carrier)).symm, fun b => hσ b⟩
  -- the part above the next level
  have hup : s.IsUpperPart i.succ V' (ι ∘ j₂) e' :=
    { continuous := h.continuous.comp hglue.continuous_right
      injective := h.injective.comp hglue.injective_right
      range_eq := by
        rw [range_comp, hr₂]
        ext x
        constructor
        · rintro ⟨v, hv, rfl⟩
          exact hv
        · intro hx
          obtain ⟨v, rfl⟩ : x ∈ range ι := by
            rw [h.range_eq]
            exact hlt.le.trans hx
          exact ⟨v, hx, rfl⟩
      isLocalDiffeomorphAt := by
        intro w hw
        have h1 : IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ j₂ w :=
          hglue.isLocalDiffeomorphAt_right w hw
        have h2 : j₂ w ∉ V.inCollar '' {z | z.1.1 0 = 0} := by
          rintro ⟨z, hz, hzw⟩
          have h3 := h.isMorseOn.apply_inCollar_of_eq_zero hz
          rw [hzw] at h3
          have h4 : s.level i.succ ≤ (f.toFun ∘ ι) (j₂ w) := (hV'.apply_mem_Icc w).1
          linarith
        exact IsLocalDiffeomorphAt.comp (𝓡∂ 2) W.carrier h1 (h.isLocalDiffeomorphAt _ h2)
      isMorseOn := hV'
      circle_eq := fun b => by rw [he' b, ← image_comp]; rfl
      apply_outCollar := fun y => by
        obtain ⟨ε, hε, hout⟩ := hglue.exists_outCollar
        change ι (j₂ (V'.outCollar (Manifold.halfLineMk 0, y))) = _
        rw [hout _ (by rw [(halfLine_coord_eq_zero_iff _).2 rfl]; exact hε), h.apply_outCollar] }
  -- the slab
  have hslab : s.slab i = range (ι ∘ j₁) := by
    rw [range_comp, hr₁]
    ext x
    constructor
    · intro hx
      obtain ⟨v, rfl⟩ : x ∈ range ι := by
        rw [h.range_eq]
        exact hx.1
      exact ⟨v, hx.2, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨h.level_le v, hv⟩
  have hcirc : ∀ a, s.circle i.castSucc a = (ι ∘ j₁) ''
      (E.inCollar '' {z | z.1.1 0 = 0 ∧ ConnectedComponents.mk z.2 = e a}) := by
    intro a
    obtain ⟨ε, hε, hin⟩ := hglue.exists_inCollar
    rw [h.circle_eq a, image_comp]
    congr 1
    exact (image_image_collar_zero (φ := j₁) (A := E.inCollar) (B := V.inCollar)
      (fun y => hin _ (by rw [(halfLine_coord_eq_zero_iff _).2 rfl]; exact hε))
      fun y => ConnectedComponents.mk y = e a).symm
  have hcirc' : ∀ b, s.circle i.succ b = (ι ∘ j₁) ''
      (E.outCollar '' {z | z.1.1 0 = 0 ∧ ConnectedComponents.mk z.2 = e' b}) := by
    intro b
    rw [he' b, image_comp ι, image_comp ι]
    congr 1
    exact (image_image_collar_zero (φ := j₁) (A := E.outCollar) (B := j₂ ∘ V'.inCollar)
      (fun y => (hglue.eq_iff _ _).2 ⟨y, rfl, rfl⟩)
      fun y => ConnectedComponents.mk y = e' b).symm
  exact ⟨L', E, V', j₁, j₂, e', hglue, hgenerated, hzero, hup, hslab, hcirc, hcirc'⟩

end Peel

section Induction

universe u

variable (G : GenusData) (k : Type u) [CommRing k] (C : Type u) [CommRing C] [Algebra k C]
  [Coalgebra k C] [FrobeniusAlgebra k C]

omit [FrobeniusAlgebra k C] in
/-- At the last level the operator of the slabs above is the identity, written with the
enumerations of the components of the outgoing end. -/
theorem upperOperator_eq_of_eq_last (j : Fin (s.slabs + 1)) (h : j = Fin.last s.slabs) :
    s.upperOperator k C j = (reindex k (fun _ => C) s.outEquiv).symm.toLinearMap ∘ₗ
      (reindex k (fun _ => C) ((finCongr (congrArg s.count h)).trans s.outEquiv)).toLinearMap := by
  subst h
  rw [upperOperator_last]
  exact LinearMap.ext fun x => (LinearEquiv.symm_apply_apply _ x).symm

variable {s}

/-- **The top slab.**  The operator of the last slab of a slicing is the state sum of the part
of the bordism above the level below it. -/
theorem IsUpperPart.upperOperator_eq_of_succ_eq_last {i : Fin s.slabs}
    (htop : i.succ = Fin.last s.slabs) {L : ClosedOrientedManifold 1} {V : BordismB L N}
    {ι : V.carrier → W.carrier} {e : Fin (s.count i.castSucc) ≃ ConnectedComponents L.carrier}
    (h : s.IsUpperPart i.castSucc V ι e) :
    s.upperOperator k C i.castSucc = (reindex k (fun _ => C) s.outEquiv).symm.toLinearMap ∘ₗ
      stateSumMap G k C V ∘ₗ (reindex k (fun _ => C) e).toLinearMap := by
  have hlev : s.level i.succ = 1 := by
    rw [htop]
    exact s.level_last
  have hslab : s.slab i = range ι := by
    rw [h.range_eq]
    ext x
    exact ⟨fun hx => hx.1, fun hx => ⟨hx, hlev ▸ (f.mem_Icc x).2⟩⟩
  have hIoo : ∀ z : V.carrier, Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun (ι z) →
      f.toFun (ι z) ∈ Ioo (s.level i.castSucc) (s.level i.succ) := fun z hz =>
    ⟨lt_of_le_of_ne (h.level_le z) (s.regular _ hz _).symm,
      lt_of_le_of_ne (hlev ▸ (f.mem_Icc _).2) (s.regular _ hz _)⟩
  have hsub : (criticalSet V (f.toFun ∘ ι)).Subsingleton := by
    intro x hx y hy
    have hx' := h.isCriticalPoint_apply hx
    have hy' := h.isCriticalPoint_apply hy
    rcases s.existsUnique_critical i with hu | ⟨-, hnone⟩
    · exact h.injective (hu.unique ⟨hx', hIoo x hx'⟩ ⟨hy', hIoo y hy'⟩)
    · exact absurd hx' (hnone _)
  obtain ⟨hgen, hcov⟩ := h.isMorseOn.isGenusZero_of_subsingleton hsub
  have hcirc' : ∀ b, s.circle i.succ b = ι '' (V.outCollar '' {z | z.1.1 0 = 0 ∧
      ConnectedComponents.mk z.2 = ((finCongr (congrArg s.count htop)).trans s.outEquiv) b}) := by
    intro b
    rw [s.circle_eq_of_eq_last _ htop b]
    exact (image_image_collar_zero h.apply_outCollar fun y => ConnectedComponents.mk y =
      ((finCongr (congrArg s.count htop)).trans s.outEquiv) b).symm
  have hone := morseOperator.cospan_eq_stateSumMap G k C V h.continuous h.injective e
    ((finCongr (congrArg s.count htop)).trans s.outEquiv) (circ := s.circle i.castSucc)
    (circ' := s.circle i.succ) h.circle_eq hcirc' (hgen G) hcov
  have hcos : morseOperator.cospan k C (s.incoming i) (s.outgoing i) =
      morseOperator.cospan k C
        (fun a => morseOperator.componentsMeeting (range ι) (s.circle i.castSucc a))
        (fun b => morseOperator.componentsMeeting (range ι) (s.circle i.succ b)) := by
    rw [← hslab]
    rfl
  rw [upperOperator_castSucc, s.upperOperator_eq_of_eq_last k C _ htop, hcos, hone]
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]

/-- **The step.**  If the operator of the slabs above the level `tᵢ₊₁` is the state sum of
every upper part at that level, then the operator of the slabs above the level `tᵢ` is the state
sum of every upper part at the level `tᵢ`: the slab between the two levels is peeled off. -/
theorem IsUpperPart.upperOperator_eq_of_succ_ne_last {i : Fin s.slabs}
    (htop : i.succ ≠ Fin.last s.slabs) {L : ClosedOrientedManifold 1} {V : BordismB L N}
    {ι : V.carrier → W.carrier} {e : Fin (s.count i.castSucc) ≃ ConnectedComponents L.carrier}
    (h : s.IsUpperPart i.castSucc V ι e)
    (ih : ∀ {L' : ClosedOrientedManifold 1} {V' : BordismB L' N} {ι' : V'.carrier → W.carrier}
      {e' : Fin (s.count i.succ) ≃ ConnectedComponents L'.carrier},
      s.IsUpperPart i.succ V' ι' e' →
      s.upperOperator k C i.succ = (reindex k (fun _ => C) s.outEquiv).symm.toLinearMap ∘ₗ
        stateSumMap G k C V' ∘ₗ (reindex k (fun _ => C) e').toLinearMap) :
    s.upperOperator k C i.castSucc = (reindex k (fun _ => C) s.outEquiv).symm.toLinearMap ∘ₗ
      stateSumMap G k C V ∘ₗ (reindex k (fun _ => C) e).toLinearMap := by
  obtain ⟨L', E, V', j₁, j₂, e', hglue, -, ⟨hgen, hcov⟩, hup, hslab, hcirc, hcirc'⟩ :=
    h.exists_isGluing htop
  have hih := ih hup
  have hone := morseOperator.cospan_eq_stateSumMap G k C E
    (h.continuous.comp hglue.continuous_left) (h.injective.comp hglue.injective_left) e e'
    (circ := s.circle i.castSucc) (circ' := s.circle i.succ) hcirc hcirc' (hgen G) hcov
  have hcos : morseOperator.cospan k C (s.incoming i) (s.outgoing i) =
      morseOperator.cospan k C
        (fun a => morseOperator.componentsMeeting (range (ι ∘ j₁)) (s.circle i.castSucc a))
        (fun b => morseOperator.componentsMeeting (range (ι ∘ j₁)) (s.circle i.succ b)) := by
    rw [← hslab]
    rfl
  rw [upperOperator_castSucc, hih, hcos, hone, ← stateSumMap_comp G k C hglue]
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]

/-- **The operator of the slabs above a level is a state sum.**  For every upper part `V` of
the bordism at the level `tᵢ` of a slicing, the operator of the slabs above this level is the
state sum of `V`, conjugated by the reindexings along the enumerations of the circles of the
level `tᵢ` and of the last level. -/
theorem IsUpperPart.upperOperator_eq {i : Fin (s.slabs + 1)} (hi : i ≠ Fin.last s.slabs)
    {L : ClosedOrientedManifold 1} {V : BordismB L N} {ι : V.carrier → W.carrier}
    {e : Fin (s.count i) ≃ ConnectedComponents L.carrier} (h : s.IsUpperPart i V ι e) :
    s.upperOperator k C i = (reindex k (fun _ => C) s.outEquiv).symm.toLinearMap ∘ₗ
      stateSumMap G k C V ∘ₗ (reindex k (fun _ => C) e).toLinearMap := by
  induction i using Fin.reverseInduction generalizing L with
  | last => exact absurd rfl hi
  | cast i ih =>
    by_cases htop : i.succ = Fin.last s.slabs
    · exact h.upperOperator_eq_of_succ_eq_last G k C htop
    · exact h.upperOperator_eq_of_succ_ne_last G k C htop fun h' => ih htop h'

end Induction

/-- A slicing has at least one slab. -/
theorem zero_ne_last : (0 : Fin (s.slabs + 1)) ≠ Fin.last s.slabs := by
  intro h
  have h1 := s.level_last
  rw [← h, s.level_zero] at h1
  exact zero_ne_one h1

/-- The whole bordism is its upper part at the level `t₀`, if the function is normalised along
the collars. -/
theorem isUpperPart_zero (h : IsMorseOn W f.toFun 0 1) : s.IsUpperPart 0 W id s.inEquiv :=
  { continuous := continuous_id
    injective := injective_id
    range_eq := by
      rw [range_id, s.level_zero]
      exact (eq_univ_of_forall fun x => (f.mem_Icc x).1).symm
    isLocalDiffeomorphAt := fun w _ =>
      (Diffeomorph.refl (𝓡∂ 2) W.carrier ∞).isLocalDiffeomorph w
    isMorseOn := by
      rw [s.level_zero]
      exact h
    circle_eq := fun a => by
      rw [image_id]
      have h1 := s.circle_zero (Fin.cast s.count_zero a)
      rw [show Fin.cast s.count_zero.symm (Fin.cast s.count_zero a) = a from by simp] at h1
      exact h1
    apply_outCollar := fun y => rfl }

/-- **Upper parts exist.**  For a function which is normalised along the collars, the part of
the bordism above every level of a slicing but the last is the image of a bordism, embedded as
an upper part: the slabs below the level are peeled off one at a time. -/
theorem exists_isUpperPart (hf : IsMorseOn W f.toFun 0 1) (i : Fin (s.slabs + 1))
    (hi : i ≠ Fin.last s.slabs) :
    ∃ (L : ClosedOrientedManifold 1) (V : BordismB L N) (ι : V.carrier → W.carrier)
      (e : Fin (s.count i) ≃ ConnectedComponents L.carrier), s.IsUpperPart i V ι e := by
  induction i using Fin.induction with
  | zero => exact ⟨M, W, id, s.inEquiv, s.isUpperPart_zero hf⟩
  | succ i ih =>
    obtain ⟨L, V, ι, e, h⟩ := ih (Fin.castSucc_lt_last i).ne
    obtain ⟨L', E, V', j₁, j₂, e', -, -, -, hup, -⟩ := h.exists_isGluing hi
    exact ⟨L', V', ι ∘ j₂, e', hup⟩

end AdaptedMorseFunction.Slicing

section Main

universe u

variable (G : GenusData) (k : Type u) [CommRing k] (C : Type u) [CommRing C] [Algebra k C]
  [Coalgebra k C] [FrobeniusAlgebra k C] {f : AdaptedMorseFunction W} {p q : ℕ}
  {oin : Fin p ≃ ConnectedComponents M.carrier} {oout : Fin q ≃ ConnectedComponents N.carrier}

/-- The operator of a Morse decomposition is the state sum of the bordism, for a function which
is normalised along the collars. -/
theorem morseOperator_eq_stateSumMap_of_isMorseOn (s : f.Slicing oin oout)
    (h : IsMorseOn W f.toFun 0 1) :
    morseOperator s k C = (reindex k (fun _ => C) oout).symm.toLinearMap ∘ₗ
      stateSumMap G k C W ∘ₗ (reindex k (fun _ => C) oin).toLinearMap := by
  have h1 := (s.isUpperPart_zero h).upperOperator_eq G k C s.zero_ne_last
  unfold morseOperator
  rw [s.partialOperator_last, h1]
  unfold AdaptedMorseFunction.Slicing.outEquiv AdaptedMorseFunction.Slicing.inEquiv
  rw [reindex_trans_toLinearMap, reindex_trans_symm_toLinearMap]
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]

/-- **The operator of a Morse decomposition is the state sum of the bordism.**  For every
slicing of every adapted Morse function on a two-dimensional bordism `W`, the operator
`U_{W,f} : C^{⊗p} → C^{⊗q}` is the state sum of `W` for the commutative Frobenius algebra `C`,
conjugated by the reindexings of the tensor factors along the given enumerations of the
components of the two ends. -/
theorem morseOperator_eq_stateSumMap (s : f.Slicing oin oout) :
    morseOperator s k C = (reindex k (fun _ => C) oout).symm.toLinearMap ∘ₗ
      stateSumMap G k C W ∘ₗ (reindex k (fun _ => C) oin).toLinearMap := by
  obtain ⟨g, s', hg, -, hs'⟩ := s.exists_isMorseOn k C
  rw [← hs']
  exact morseOperator_eq_stateSumMap_of_isMorseOn G k C s' hg

include G in
/-- **The operator of a Morse decomposition does not depend on the Morse function.**  Any two
slicings of any two adapted Morse functions on a two-dimensional bordism have the same
operator. -/
theorem morseOperator_eq_morseOperator {f₀ f₁ : AdaptedMorseFunction W}
    (s₀ : f₀.Slicing oin oout) (s₁ : f₁.Slicing oin oout) :
    morseOperator s₀ k C = morseOperator s₁ k C := by
  rw [morseOperator_eq_stateSumMap G k C s₀, morseOperator_eq_stateSumMap G k C s₁]

end Main

end BordismB
