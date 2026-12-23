/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Relative.CompletedSum
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Relative.OrientationChain
import Canon.Bridge.Proofs.Stellar.LinkedOrientation

/-!
# The sums on completed cone cylinders along linked complexes

The normalised sums on the completion of the cone cylinder below a carried complex, for the
gauges of the top that are trivial over the bottom, do not change along starrings of edges and
renamings within carried complexes; neither does the push-forward of the chain of the orientation
to the vertices of the base.

## Main definitions

* `HQFT.StateSum.completedSums`: the sums for the gauges that are trivial over the bottom.

## Main results

* `HQFT.StateSum.hasSameSums_of_linked`: they are kept along linked complexes.
* `HQFT.StateSum.exists_isCollarCode`: a code of the vertices.
-/

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex
open PreAbstractSimplicialComplex.CollarVertex
open Canon.Stellar (Linked EdgeStep IsComplex starEdge verts push)

universe u w w' v₁ u₁ v'

noncomputable section

namespace HQFT.StateSum

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {X : Type v'} [TopologicalSpace X] {x : X} {M₀ M₁ : XManifold.{u} X x 2}
  {m₀ : Mark x M₀} {m₁ : Mark x M₁}

variable (m₀ m₁) in
/-- A code of the vertices of a completed cone cylinder over a countable top. -/
theorem exists_isCollarCode (V : Type*) [Countable V] :
    ∃ κ : WithTop (CollarVertex (BaseVertex m₀ m₁) V) → ℕ, IsCollarCode κ := by
  classical
  obtain ⟨g, hg⟩ := Countable.exists_injective_nat (V ⊕ Finset (BaseVertex m₀ m₁))
  let N := Fintype.card (BaseVertex m₀ m₁)
  let r : BaseVertex m₀ m₁ ≃o Fin N := (Fintype.orderIsoFinOfCardEq _ rfl).symm
  let κ : WithTop (CollarVertex (BaseVertex m₀ m₁) V) → ℕ := fun z => match z with
    | none => N
    | some (bottom u) => r u
    | some (top v) => N + 1 + g (.inl v)
    | some (centre σ) => N + 1 + g (.inr σ.1)
  refine ⟨κ, ⟨?_, fun u v huv => r.strictMono huv, fun u => (r u).isLt⟩⟩
  rintro (_ | v | u | σ) (_ | v' | u' | σ') h <;> simp only [κ] at h
  all_goals first
    | rfl
    | exact absurd h (by omega)
    | (have := (r u).isLt; omega)
    | (have := (r u').isLt; omega)
    | (obtain rfl := r.injective (Fin.ext h); rfl)
    | (have h' := hg (Nat.add_left_cancel h)
       simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h'
       all_goals first | (subst h'; rfl) | (obtain rfl := Subtype.ext h'; rfl))

variable (φ : FundamentalGroup.Concat X x ≃* G) (R : Reps k γ) {W₀ : Type*} [DecidableEq W₀]
  {V : Type*} [DecidableEq V] (ι : BaseVertex m₀ m₁ → W₀) (h : W₀ → W₀ → G) (π : V → W₀)
  (car : V → Finset W₀) (κ : WithTop (CollarVertex (BaseVertex m₀ m₁) V) → ℕ)

/-- The normalised sums for the gauges of the top that are trivial over the bottom. -/
def completedSums (c₀ : m₀.Col φ R) (c₁ : m₁.Col φ R) (A : PreAbstractSimplicialComplex V)
    (P : Set (Fin 4 → WithTop (CollarVertex (BaseVertex m₀ m₁) V))) : Set k :=
  (fun l => completedSum φ R ι h π car κ c₀ c₁ A l P) ''
    {l | ∀ v, ∀ σ ∈ (baseUnion m₀ m₁).faces, car v ⊆ σ.image ι → l v = 1}

/-- If the completion below `A` is a singular manifold then so is the one below `B`, and every
orientation of the first has an orientation of the second with the same push-forward to the base
and the same sums. -/
def HasSameSums (A B : PreAbstractSimplicialComplex V) : Prop :=
  (collaredCompletion (baseUnion m₀ m₁) A car ι).IsSingularManifold →
    (collaredCompletion (baseUnion m₀ m₁) B car ι).IsSingularManifold ∧
      ∀ P, (collaredCompletion (baseUnion m₀ m₁) A car ι).IsOrientation P →
        ∃ Q, (collaredCompletion (baseUnion m₀ m₁) B car ι).IsOrientation Q ∧
          push (mapTopTop π) (orientationChain P) = push (mapTopTop π) (orientationChain Q) ∧
          ∀ c₀ c₁, completedSums φ R ι h π car κ c₀ c₁ A P =
            completedSums φ R ι h π car κ c₀ c₁ B Q

variable {ι h π car κ} {K : Set (Finset W₀)} {φ R}

/-- The relation is reflexive. -/
theorem HasSameSums.refl (A : PreAbstractSimplicialComplex V) :
    HasSameSums φ R ι h π car κ A A :=
  fun hA => ⟨hA, fun P hP => ⟨P, hP, rfl, fun _ _ => rfl⟩⟩

/-- The relation is transitive. -/
theorem HasSameSums.trans {A B D : PreAbstractSimplicialComplex V}
    (hAB : HasSameSums φ R ι h π car κ A B) (hBD : HasSameSums φ R ι h π car κ B D) :
    HasSameSums φ R ι h π car κ A D := fun hA => by
  obtain ⟨hB, hQ⟩ := hAB hA
  refine ⟨(hBD hB).1, fun P hP => ?_⟩
  obtain ⟨Q, hQ', hpush, hsum⟩ := hQ P hP
  obtain ⟨S, hS, hpush', hsum'⟩ := (hBD hB).2 Q hQ'
  exact ⟨S, hS, hpush.trans hpush', fun c₀ c₁ => (hsum c₀ c₁).trans (hsum' c₀ c₁)⟩

variable (hγ : γ.IsGFusion k) (hD : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0)
  (hκ : IsCollarCode κ) (hh : HasBaseDegrees φ ι K h) (hπ : ∀ v, π v ∈ car v)
include hD hκ hh hπ

include hγ in
/-- Starring an edge of the top. -/
theorem hasSameSums_stellarSubdivisionB {A : PreAbstractSimplicialComplex V}
    (hcar : ∀ a ∈ A.faces, ∃ M ∈ K, a.biUnion car ⊆ M) {u v w : V} (huv : u ≠ v)
    (he : ({u, v} : Finset V) ∈ A.faces) (hw : w ∉ A.vertices) (hcw : car w = car u ∪ car v)
    (hπw : π w = π u ∨ π w = π v) :
    HasSameSums φ R ι h π car κ A (A.stellarSubdivisionB {u, v} w) ∧
      HasSameSums φ R ι h π car κ (A.stellarSubdivisionB {u, v} w) A := by
  set N := collaredCompletion (baseUnion m₀ m₁) A car ι
  let T : V → WithTop (CollarVertex (BaseVertex m₀ m₁) V) := fun z =>
    ((top z : CollarVertex (BaseVertex m₀ m₁) V) : WithTop _)
  have hwN : T w ∉ N.vertices := fun h' => hw (mem_vertices_of_top_mem h')
  have heN : ({T u, T v} : Finset _) ∈ N.faces := by
    have hr : ({top u, top v} : Finset (CollarVertex (BaseVertex m₀ m₁) V)) ∈
        (collared (baseUnion m₀ m₁) A car ι).faces :=
      Or.inl ⟨_, he, by simp [Finset.image_insert]⟩
    simpa [Finset.image_insert, T] using mem_collaredCompletion_image.2 hr
  have huv' : T u ≠ T v := fun h' => huv (top_injective (WithTop.coe_injective h'))
  have hN' : collaredCompletion (baseUnion m₀ m₁) (A.stellarSubdivisionB {u, v} w) car ι =
      N.stellarSubdivisionB {T u, T v} (T w) :=
    collaredCompletion_stellarSubdivisionB hcw hw
  have hφw : mapTopTop π (T w) = mapTopTop π (T u) ∨ mapTopTop π (T w) = mapTopTop π (T v) :=
    hπw.imp (fun e => by simp [T, mapTopTop, mapTop, e]) fun e => by simp [T, mapTopTop, mapTop, e]
  have hsums : N.IsSingularManifold → ∀ P, N.IsOrientation P → ∀ c₀ c₁,
      completedSums φ R ι h π car κ c₀ c₁ A P = completedSums φ R ι h π car κ c₀ c₁
        (A.stellarSubdivisionB {u, v} w) (stellarOrientation P {T u, T v} (T w)) :=
    fun hK P hP c₀ c₁ => Set.image_congr fun l _ =>
      (completedSum_stellar φ R hκ hγ hD hh hπ hcar huv he hw hcw hK hP c₀ c₁ l).symm
  constructor <;> intro hK <;> rw [hN'] at *
  · refine ⟨hK.stellarSubdivisionB heN hwN, fun P hP => ⟨_,
      hP.stellarOrientation hK heN hwN, ?_, hsums hK P hP⟩⟩
    exact (hP.push_orientationChain_stellarOrientation hK huv' hwN hφw).symm
  · have hK₀ := IsSingularManifold.of_stellarSubdivision heN hwN hK
    refine ⟨hK₀, fun Q hQ => ?_⟩
    obtain ⟨P, hP, rfl⟩ := hQ.exists_stellarOrientation_eq hK₀.2.1 heN hwN
    exact ⟨P, hP, hP.push_orientationChain_stellarOrientation hK₀ huv' hwN hφw,
      fun c₀ c₁ => (hsums hK₀ P hP c₀ c₁).symm⟩

/-- Renaming the top with the same carriers. -/
theorem hasSameSums_map {A : PreAbstractSimplicialComplex V}
    (hcar : ∀ a ∈ A.faces, ∃ M ∈ K, a.biUnion car ⊆ M) {e : V → V}
    (he : Set.InjOn e A.vertices) (hce : ∀ v ∈ A.vertices, car (e v) = car v)
    (hπe : ∀ v ∈ A.vertices, π (e v) = π v) :
    HasSameSums φ R ι h π car κ A (A.map e) ∧ HasSameSums φ R ι h π car κ (A.map e) A := by
  classical
  set N := collaredCompletion (baseUnion m₀ m₁) A car ι
  have hmatch : ∀ a ∈ A.faces, ∀ σ ∈ (baseUnion m₀ m₁).faces,
      (a.image e).biUnion car ⊆ σ.image ι ↔ a.biUnion car ⊆ σ.image ι := fun a ha σ _ => by
    rw [Finset.image_biUnion, Finset.biUnion_congr rfl fun v hv =>
      hce v (subset_vertices_of_mem ha hv)]
  have hN' : collaredCompletion (baseUnion m₀ m₁) (A.map e) car ι = N.map (mapTopTop e) :=
    collaredCompletion_map hmatch
  have hinj : Set.InjOn (mapTopTop e) N.vertices := injOn_mapTopTop he
  have hpush : N.IsSingularManifold → ∀ P, N.IsOrientation P →
      push (mapTopTop π) (orientationChain P) =
        push (mapTopTop π) (orientationChain ((mapTopTop e ∘ ·) '' P)) := by
    intro hK P hP
    rw [hP.orientationChain_image hinj, Canon.Stellar.push_push]
    refine Canon.Stellar.push_congr fun s hs => funext fun i => ?_
    have hsi : s i ∈ N.vertices := subset_vertices_of_mem
      ((hP.isCycle_orientationChain hK).image_mem s hs)
      (Finset.mem_image_of_mem s (Finset.mem_univ i))
    simp only [Function.comp_apply]
    revert hsi
    rcases s i with _ | z | u | σ <;> intro hsi
    exacts [rfl, congrArg (fun z => (((top z : CollarVertex (BaseVertex m₀ m₁) W₀)) :
      WithTop (CollarVertex (BaseVertex m₀ m₁) W₀))) (hπe z (mem_vertices_of_top_mem hsi)).symm,
      rfl, rfl]
  have hdeg : ∀ l l' : V → G, (∀ v ∈ A.vertices, l' (e v) = l v) → ∀ a b,
      ({a, b} : Finset _) ∈ (collared (baseUnion m₀ m₁) A car ι).faces →
        liftDeg ι h π l' (mapTop e a) (mapTop e b) = liftDeg ι h π l a b := by
    intro l l' hl a b hab
    have hone : ∀ z ∈ ({a, b} : Finset (CollarVertex (BaseVertex m₀ m₁) V)),
        topGauge l' (mapTop e z) = topGauge l z ∧
          project ι (mapTop π (mapTop e z)) = project ι (mapTop π z) := by
      intro z hz
      rcases z with v | u | σ
      · have hv : v ∈ A.vertices := subset_vertices_of_mem
          ((mem_collared.1 hab).2.1.resolve_left (Finset.ne_empty_of_mem (mem_topPart.2 hz)))
          (mem_topPart.2 hz)
        exact ⟨hl v hv, hπe v hv⟩
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
    simp only [liftDeg, StateSum.gaugeDeg, (hone a (by simp)).1, (hone a (by simp)).2,
      (hone b (by simp)).1, (hone b (by simp)).2]
  have hsums : N.IsSingularManifold → ∀ P, N.IsOrientation P → ∀ c₀ c₁,
      completedSums φ R ι h π car κ c₀ c₁ A P =
        completedSums φ R ι h π car κ c₀ c₁ (A.map e) ((mapTopTop e ∘ ·) '' P) := by
    intro hK P hP c₀ c₁
    have hsum : ∀ l l' : V → G, (∀ v ∈ A.vertices, l' (e v) = l v) →
        completedSum φ R ι h π car κ c₀ c₁ (A.map e) l' ((mapTopTop e ∘ ·) '' P) =
          completedSum φ R ι h π car κ c₀ c₁ A l P := fun l l' hl =>
      completedSum_map φ R hκ hD hh hπ hcar hκ he hmatch (hdeg l l' hl) hK hP c₀ c₁
    refine Set.Subset.antisymm ?_ ?_ <;> rintro _ ⟨l, hl, rfl⟩
    · let f : A.vertices → V := fun z => e z
      have hf : Function.Injective f := fun a b hab => Subtype.ext (he a.2 b.2 hab)
      refine ⟨Function.extend f (fun z => l z) 1, fun y σ hσ hy => ?_,
        hsum l _ fun v hv => hf.extend_apply _ _ ⟨v, hv⟩⟩
      by_cases hex : ∃ z, f z = y
      · obtain ⟨z, rfl⟩ := hex
        rw [hf.extend_apply]
        exact hl _ σ hσ (hce z z.2 ▸ hy)
      · rw [Function.extend_apply' _ _ _ hex]
        rfl
    · refine ⟨fun v => if v ∈ A.vertices then l (e v) else 1, fun y σ hσ hy => ?_,
        (hsum _ l fun v hv => (if_pos hv).symm).symm⟩
      dsimp only
      split_ifs with hyA
      exacts [hl _ σ hσ (hce y hyA ▸ hy), rfl]
  constructor <;> intro hK <;> rw [hN'] at *
  · exact ⟨hK.map_of_injOn hinj, fun P hP => ⟨_, hP.map_of_injOn hinj, hpush hK P hP,
      hsums hK P hP⟩⟩
  · have hK₀ := IsSingularManifold.of_map hinj hK
    refine ⟨hK₀, fun Q hQ => ?_⟩
    obtain ⟨P, hP, rfl⟩ := hQ.exists_image_eq hinj
    exact ⟨P, hP, (hpush hK₀ P hP).symm, fun c₀ c₁ => (hsums hK₀ P hP c₀ c₁).symm⟩

include hγ in
/-- **Linked complexes have completions with the same sums.** -/
theorem hasSameSums_of_linked (hπcar : ∀ x y, car x = car y → π x = π y)
    (hπun : ∀ u v w, car w = car u ∪ car v → π w = π u ∨ π w = π v) {A B : Set (Finset V)}
    (hAB : Linked car K A B) :
    HasSameSums φ R ι h π car κ (generated A) (generated B) ∧
      HasSameSums φ R ι h π car κ (generated B) (generated A) := by
  induction hAB with
  | rel A B hstep =>
    have hcarA : ∀ {A : Set (Finset V)}, IsComplex A → Canon.Stellar.Carried car K A →
        ∀ f ∈ (generated A).faces, ∃ M ∈ K, f.biUnion car ⊆ M := fun hA hc f hf =>
      ⟨_, hc f ((mem_generated hA).1 hf).2, subset_rfl⟩
    cases hstep with
    | edge u v w hA huv hwu hwv hw hcw hc hc' =>
      by_cases hedge : {u, v} ∈ A
      swap
      · rw [Canon.Stellar.starEdge_eq_self (fun s hs hsub => hedge (hA.mono hs hsub)) hw]
        exact ⟨.refl _, .refl _⟩
      rw [Canon.Stellar.generated_starEdge hA hwu hwv hw]
      exact hasSameSums_stellarSubdivisionB hγ hD hκ hh hπ (hcarA hA hc) huv
        ((mem_generated hA).2 ⟨Finset.insert_nonempty _ _, hedge⟩)
        (fun h' => hw (Canon.Stellar.vertices_generated_subset h')) hcw (hπun u v w hcw)
    | rename e hA he hcar' hc hc' =>
      rw [generated_image hA e]
      exact hasSameSums_map hD hκ hh hπ (hcarA hA hc)
        (he.mono Canon.Stellar.vertices_generated_subset)
        (fun v hv => hcar' v (Canon.Stellar.vertices_generated_subset hv))
        fun v hv => hπcar _ _ (hcar' v (Canon.Stellar.vertices_generated_subset hv))
  | refl => exact ⟨.refl _, .refl _⟩
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ⟨ih.1.trans ih'.1, ih'.2.trans ih.2⟩

end HQFT.StateSum

end
