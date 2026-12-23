/-
Orientations transported by a piecewise linear homeomorphism that fixes the boundary.
-/
import Canon.DefectTQFT.Proofs.PL.Degree
import Canon.DefectTQFT.Proofs.PL.Main
import Canon.DefectTQFT.Proofs.PL.Chains.CarrierCycles
import Canon.Lemmas.Triangulation.Amalgam

/-!
# Transporting orientations along a common subdivision

Two complexes joined by a piecewise linear homeomorphism that keeps the names over `P`, with
coneable links at the vertices in `P`, are joined by moves of their completions that take each
cycle to one read off the same chain on a common subdivision: one chain, placed in both complexes,
which the homeomorphism carries affinely and whose boundary lies over `P`.

* `DefectTQFT.Away.baseChain`: a chain read off the apex.
* `DefectTQFT.IsCarriedChain`: a chain placed in both complexes.
* `DefectTQFT.isCarriedChain_of_cycle`: the chain of a cycle on a collared subdivision.
* `DefectTQFT.exists_isCarriedChain`: the chain and the moves.
-/

open Finset Function Pachner DefectTQFT.Away
open Canon.Stellar (IsCycle baseFaces push push_push push_congr exists_of_mem_support_push)
open AbstractSimplicialComplex (closedFace)

noncomputable section

namespace DefectTQFT

variable {V : Type*}

/-- A chain of the completion read at the tuples off the apex. -/
def Away.baseChain {k : ℕ} (c : (Fin k → Option V) →₀ ℤ) : (Fin k → V) →₀ ℤ :=
  c.comapDomain (fun s => some ∘ s) (Option.some_injective V).comp_left.injOn

/-- The value of the chain off the apex. -/
theorem Away.baseChain_apply {k : ℕ} (c : (Fin k → Option V) →₀ ℤ) (s : Fin k → V) :
    baseChain c s = c (some ∘ s) :=
  Finsupp.comapDomain_apply _ _ _ _

/-- Chains off the apex are read back. -/
theorem Away.baseChain_push_some {k : ℕ} (z : (Fin k → V) →₀ ℤ) :
    baseChain (push (some : V → Option V) z) = z :=
  Finsupp.ext fun s => by
    rw [baseChain_apply, push, Finsupp.mapDomain_apply (Option.some_injective V).comp_left]

variable [DecidableEq V] {P : Finset V} {N N' : ℕ}

/-- The chain `z` is placed by `φ` and `p` in `L`, by `ψ` and the image of `p` in `K`, the map `g`
is affine on it and its boundary lies over the names in `P`. -/
structure IsCarriedChain {n : ℕ} {L : AbstractSimplicialComplex (Fin N)}
    {K : AbstractSimplicialComplex (Fin N')} (P : Finset V) (θ : Fin N ↪ V) (θ' : Fin N' ↪ V)
    (g : Canon.PLHomeomorph L K) (z : (Fin (n + 1) → V) →₀ ℤ) (φ : V → Fin N) (ψ : V → Fin N')
    (p : V → Fin N → ℝ) : Prop where
  /-- The chain alternates. -/
  mapDomain_swap : ∀ i j, i ≠ j → z.mapDomain (· ∘ Equiv.swap i j) = -z
  /-- The placement in the first complex. -/
  placed : ∀ s ∈ z.support, ∃ M ∈ L.faces, ∀ i, φ (s i) ∈ M ∧ p (s i) ∈ closedFace M
  /-- The placement in the second complex. -/
  placed' : ∀ s ∈ z.support, ∃ M ∈ K.faces, ∀ i, ψ (s i) ∈ M ∧ g.toFun (p (s i)) ∈ closedFace M
  /-- The boundary in the first complex. -/
  boundary : ∀ r ∈ (z.mapDomain Fin.tail).support, ∃ b : Finset (Fin N),
    b.image θ ⊆ P ∧ ∀ i, φ (r i) ∈ b ∧ p (r i) ∈ closedFace b
  /-- The boundary in the second complex. -/
  boundary' : ∀ r ∈ (z.mapDomain Fin.tail).support, ∃ b : Finset (Fin N'),
    b.image θ' ⊆ P ∧ ∀ i, ψ (r i) ∈ b ∧ g.toFun (p (r i)) ∈ closedFace b
  /-- The map is affine. -/
  linear : ∀ s ∈ z.support, ∀ x : stdSimplex ℝ (Fin (n + 1)),
    g.toFun (∑ i, x i • p (s i)) = ∑ i, x i • g.toFun (p (s i))

/-- The part off `P` of a cycle on a staircase collar pushes along the choice in the carriers to
the part off the apex of the push-forward of the cycle. -/
theorem baseChain_push_carrierMap {n : ℕ} {B A : Set (Finset V)} {car : V → Finset V} {r : V → ℕ}
    {gch : Finset V → V} (hgch : ∀ S : Finset V, S.Nonempty → gch S ∈ S)
    (hBn : ∀ b ∈ B, b.card ≤ n) (hBdown : IsFiniteComplex B) (hA : IsFiniteComplex A)
    (hne : ∀ x ∈ vertexSet A, (car x).Nonempty)
    {c : (Fin (n + 1) → Option V) →₀ ℤ} (hc : IsCycle (coned P (staircase P B car r A)) c) :
    baseChain (push (Option.map (carrierMap P gch car)) c) =
      push (carrierMap P gch car) ((baseChain c).filter fun s => ∀ i, s i ∉ P) := by
  classical
  set ψ := carrierMap P gch car
  set z := (baseChain c).filter fun s => ∀ i, s i ∉ P
  refine Finsupp.ext fun t => ?_
  rw [← baseChain_push_some (push ψ z), baseChain_apply, baseChain_apply, push_push,
    show some ∘ ψ = Option.map ψ ∘ some from rfl, ← push_push, ← sub_eq_zero,
    ← Finsupp.sub_apply, ← Canon.Stellar.push_sub]
  by_cases ht : Injective t
  swap
  · have hswap : ∀ i j, i ≠ j →
        (push ψ z).mapDomain (· ∘ Equiv.swap i j) = -push ψ z := by
      refine Canon.Stellar.push_swap (fun i j hij => Finsupp.ext fun s => ?_) ψ
      obtain ⟨s, rfl⟩ : ∃ s', s' ∘ Equiv.swap i j = s :=
        ⟨s ∘ Equiv.swap i j, funext fun x => by simp⟩
      rw [Finsupp.mapDomain_apply (Equiv.swap i j).surjective.injective_comp_right,
        Finsupp.neg_apply]
      have e : (∀ k, (s ∘ Equiv.swap i j) k ∉ P) ↔ ∀ k, s k ∉ P :=
        ⟨fun h k => by simpa using h (Equiv.swap i j k), fun h k => h _⟩
      simp only [z, Finsupp.filter_apply, e, baseChain_apply]
      rw [← comp_assoc, hc.apply_swap hij]
      split_ifs <;> simp
    have h0 : ¬Injective ((some : V → Option V) ∘ t) := fun h => ht h.of_comp
    rw [Canon.Stellar.push_sub, Finsupp.sub_apply, (hc.push _ (K := Set.univ)
      fun _ _ => trivial).eq_zero_of_not_injective h0, push_push,
      show Option.map ψ ∘ some = some ∘ ψ from rfl, ← push_push, push,
      Finsupp.mapDomain_apply (Option.some_injective V).comp_left,
      Canon.Stellar.apply_eq_zero_of_swap hswap ht, sub_zero]
  by_contra hne'
  obtain ⟨h, hh, he⟩ := exists_of_mem_support_push (Finsupp.mem_support_iff.2 hne')
  have hsome : ∀ i, ∃ x, h i = some x := fun i => by
    have := congrFun he i
    cases hi : h i with
    | none => simp [hi] at this
    | some x => exact ⟨x, rfl⟩
  choose s hs using hsome
  obtain rfl : h = some ∘ s := funext hs
  rw [Finsupp.mem_support_iff, Finsupp.sub_apply, sub_ne_zero, push,
    Finsupp.mapDomain_apply (Option.some_injective V).comp_left] at hh
  obtain ⟨hcs, i₀, hi₀⟩ : c (some ∘ s) ≠ 0 ∧ ∃ i, s i ∈ P := by
    by_cases hsP : ∀ i, s i ∉ P
    · exact absurd (Finsupp.filter_apply_pos _ _ hsP |>.trans (baseChain_apply c s)).symm hh
    · have hz0 : z s = 0 := Finsupp.filter_apply_neg (fun s : Fin (n + 1) → V => ∀ i, s i ∉ P) _ hsP
      rw [hz0] at hh
      exact ⟨hh, by simpa using hsP⟩
  set S := univ.image s
  have hS : S ∈ staircase P B car r A := by
    have := (hc.image_mem _ (Finsupp.mem_support_iff.2 hcs)).1
    rwa [← image_image, eraseNone_image_some] at this
  obtain ⟨hSA, hor⟩ := hS
  obtain ⟨hmem, -⟩ := hor.resolve_left (ne_empty_of_mem
    (mem_inter.2 ⟨mem_image_of_mem s (mem_univ i₀), hi₀⟩))
  have hsub : univ.image t ⊆ S ∩ P ∪ (S \ P).biUnion car := by
    intro y hy
    obtain ⟨i, -, rfl⟩ := mem_image.1 hy
    have hti : ψ (s i) = t i := Option.some_injective V (congrFun he i)
    rw [← hti]
    by_cases hiP : s i ∈ P
    · simp only [ψ, carrierMap, if_pos hiP]
      exact mem_union_left _ (mem_inter.2 ⟨mem_image_of_mem s (mem_univ i), hiP⟩)
    · simp only [ψ, carrierMap, if_neg hiP]
      have hm : s i ∈ S \ P := mem_sdiff.2 ⟨mem_image_of_mem s (mem_univ i), hiP⟩
      exact mem_union_right _ (mem_biUnion.2
        ⟨s i, hm, hgch _ (hne _ (hA.subset_vertexSet hSA hm))⟩)
  have := hBn _ (hBdown.mem_of_subset hmem hsub)
  rw [card_image_of_injective _ ht, card_univ, Fintype.card_fin] at this
  omega

/-- The starting collar folds onto the complex along the choice in the carriers. -/
theorem IsStart.folds [Infinite V] {K : Set (Finset V)} {car : V → Finset V} {ι : Equiv.Perm V}
    {r : V → ℕ} {gch : Finset V → V} (h : IsStart P K car ι) (hK : IsFiniteComplex K)
    (hr : Set.InjOn r P) (hgch : ∀ S : Finset V, S.Nonempty → gch S ∈ S)
    (hlink : ∀ u ∈ P, {u} ∈ K → IsConeable P (Pachner.link K {u})) :
    Folds P (staircase P (boundaryPart P K) car r (rename ι K)) (carrierMap P gch car) ∧
      rename (carrierMap P gch car) (staircase P (boundaryPart P K) car r (rename ι K)) = K := by
  obtain ⟨hf, e⟩ := folds_staircase_self hK h.1 (fun x hx => (h.2 x hx).1) hr hlink
  rw [← h.staircase_eq hK r] at hf e
  have hfin : IsFiniteComplex (staircase P (boundaryPart P K) car r (rename ι K)) :=
    isFiniteComplex_staircase (hK.rename ι) (isFiniteComplex_boundaryPart hK P) r car
  have heq : ∀ y ∈ vertexSet (staircase P (boundaryPart P K) car r (rename ι K)),
      (if y ∈ P then y else ι.symm y) = carrierMap P gch car y := by
    intro y hy
    by_cases hyP : y ∈ P
    · rw [carrierMap, if_pos hyP, if_pos hyP]
    rw [carrierMap, if_neg hyP, if_neg hyP]
    obtain ⟨s, hs, hsy⟩ := hy.1
    rw [sdiff_eq_self_of_disjoint (disjoint_singleton_left.2 hyP)] at hsy
    obtain ⟨z, hz, rfl⟩ := mem_image.1 (hsy.symm ▸ mem_singleton_self y)
    rw [Equiv.symm_apply_apply, (h.2 z (hK.subset_vertexSet hs hz)).2]
    exact (mem_singleton.1 (hgch _ (singleton_nonempty z))).symm
  exact ⟨hf.congr heq, (rename_congr hfin heq).symm.trans e⟩

omit [DecidableEq V] in
/-- An injective map read backwards. -/
theorem exists_leftInverse [Nonempty (Fin N)] (θ : Fin N ↪ V) :
    ∃ τ : V → Fin N, ∀ a, τ (θ a) = a :=
  ⟨Function.invFun θ, leftInverse_invFun θ.injective⟩

/-- A cycle on the collar of a positioned subdivision is read off the apex, in both complexes,
from one chain placed in both. -/
theorem isCarriedChain_of_cycle [Infinite V] [Nonempty (Fin N)] [Nonempty (Fin N')] {n : ℕ}
    {L : AbstractSimplicialComplex (Fin N)} {K : AbstractSimplicialComplex (Fin N')}
    {θ : Fin N ↪ V} {θ' : Fin N' ↪ V} {g : Canon.PLHomeomorph L K} {A : Set (Finset V)}
    {car car' : V → Finset V} {p : V → Fin N → ℝ}
    (hpos : IsPositionedSubdivision P θ θ' g A car car' p) (hAfin : IsFiniteComplex A)
    (hagree : ∀ x ∈ Canon.geometricRealization L,
      (univ.filter (x · ≠ 0)).image θ ⊆ P ∨ (univ.filter (g.toFun x · ≠ 0)).image θ' ⊆ P →
        (univ.filter (x · ≠ 0)).image θ = (univ.filter (g.toFun x · ≠ 0)).image θ')
    (hBn : ∀ b ∈ boundaryPart P (rename θ (baseFaces L)), b.card ≤ n) {gch : Finset V → V}
    (hgch : ∀ S : Finset V, S.Nonempty → gch S ∈ S) {r : V → ℕ}
    {cA : (Fin (n + 1) → Option V) →₀ ℤ}
    (hcA : IsCycle (coned P (staircase P (boundaryPart P (rename θ (baseFaces L))) car r A)) cA) :
    ∃ (z : (Fin (n + 1) → V) →₀ ℤ) (φ : V → Fin N) (ψ : V → Fin N'),
      IsCarriedChain P θ θ' g z φ ψ p ∧
      push θ (push φ z) = baseChain (push (Option.map (carrierMap P gch car)) cA) ∧
      push θ' (push ψ z) = baseChain (push (Option.map (carrierMap P gch car')) cA) := by
  classical
  set B := boundaryPart P (rename θ (baseFaces L))
  have hB : IsFiniteComplex B := isFiniteComplex_boundaryPart
    ((isFiniteComplex_of_isComplex (PreAbstractSimplicialComplex.isComplex_baseFaces L)).rename θ) P
  have hcongr : staircase P B car r A = staircase P B car' r A :=
    staircase_congr hAfin (fun b hb => hb.2) fun x hx => by
      rw [hpos.car_eq x hx, hpos.car'_eq x hx]
      exact hagree _ (hpos.mem_realization x hx)
  have hagreeA : ∀ x ∈ vertexSet A, car x ⊆ P ∨ car' x ⊆ P → car x = car' x := fun x hx => by
    rw [hpos.car_eq x hx, hpos.car'_eq x hx]
    exact hagree _ (hpos.mem_realization x hx)
  set z := (baseChain cA).filter fun s => ∀ i, s i ∉ P
  -- the vertices of the subdivision
  have hreal : ∀ {k : ℕ} {X : AbstractSimplicialComplex (Fin k)} {w : Fin k → ℝ},
      w ∈ Canon.geometricRealization X → (univ.filter (w · ≠ 0)).Nonempty :=
    fun {_} {X} {_} hw => (X.isRelLowerSet_faces (support_mem_faces hw)).1
  have hcar : ∀ x ∈ vertexSet A, (car x).Nonempty ∧ (car' x).Nonempty := fun x hx => by
    rw [hpos.car_eq x hx, hpos.car'_eq x hx]
    exact ⟨(hreal (hpos.mem_realization x hx)).image _,
      (hreal (g.mapsTo (hpos.mem_realization x hx))).image _⟩
  have hbase := baseChain_push_carrierMap hgch hBn hB hAfin (fun x hx => (hcar x hx).1) hcA
  have hbase' := baseChain_push_carrierMap hgch hBn hB hAfin (fun x hx => (hcar x hx).2)
    (hcongr ▸ hcA : IsCycle (coned (P : Set V) (staircase P B car' r A)) cA)
  have hz : ∀ s ∈ z.support, Injective s ∧ univ.image s ∈ A ∧ ∀ i, s i ∉ P := fun s hs => by
    rw [Finsupp.support_filter, mem_filter, Finsupp.mem_support_iff, baseChain_apply] at hs
    obtain ⟨hs0, hsP⟩ := hs
    refine ⟨(hcA.injective_of_mem_support (Finsupp.mem_support_iff.2 hs0)).of_comp, ?_, hsP⟩
    have h := (hcA.image_mem _ (Finsupp.mem_support_iff.2 hs0)).1
    rw [← image_image, eraseNone_image_some] at h
    refine (mem_staircase_of_disjoint (disjoint_right.2 fun y hy => ?_)).1 h
    obtain ⟨i, -, rfl⟩ := mem_image.1 hy
    exact hsP i
  obtain ⟨τ, hτ⟩ := exists_leftInverse θ
  obtain ⟨τ', hτ'⟩ := exists_leftInverse θ'
  -- placing a vertex in a face that contains its carrier
  have hplace : ∀ {x : V}, x ∈ vertexSet A → ∀ {F : Finset (Fin N)}, car x ⊆ F.image θ →
      θ (τ (gch (car x))) = gch (car x) ∧ τ (gch (car x)) ∈ F ∧ p x ∈ closedFace F := by
    intro x hx F hF
    obtain ⟨a, ha, he⟩ := mem_image.1 (hF (hgch _ (hcar x hx).1))
    refine ⟨by rw [← he, hτ], by rwa [← he, hτ], ?_⟩
    obtain ⟨t, -, hst, hsupp⟩ := Set.mem_iUnion₂.1 (hpos.mem_realization x hx)
    refine ⟨hst, fun w hw => by_contra fun h => hw ?_⟩
    rw [hpos.car_eq x hx] at hF
    exact (θ.injective.mem_finset_image).1
      (hF (mem_image_of_mem θ (mem_filter.2 ⟨mem_univ w, h⟩)))
  have hplace' : ∀ {x : V}, x ∈ vertexSet A → ∀ {F : Finset (Fin N')}, car' x ⊆ F.image θ' →
      θ' (τ' (gch (car' x))) = gch (car' x) ∧ τ' (gch (car' x)) ∈ F ∧
        g.toFun (p x) ∈ closedFace F := by
    intro x hx F hF
    obtain ⟨a, ha, he⟩ := mem_image.1 (hF (hgch _ (hcar x hx).2))
    refine ⟨by rw [← he, hτ'], by rwa [← he, hτ'], ?_⟩
    obtain ⟨t, -, hst, hsupp⟩ := Set.mem_iUnion₂.1 (g.mapsTo (hpos.mem_realization x hx))
    refine ⟨hst, fun w hw => by_contra fun h => hw ?_⟩
    rw [hpos.car'_eq x hx] at hF
    exact (θ'.injective.mem_finset_image).1
      (hF (mem_image_of_mem θ' (mem_filter.2 ⟨mem_univ w, h⟩)))
  have hverts : ∀ s ∈ z.support, ∀ i, s i ∈ vertexSet A := fun s hs i =>
    hAfin.subset_vertexSet (hz s hs).2.1 (mem_image_of_mem s (mem_univ i))
  have hbd : ∀ u ∈ (z.mapDomain Fin.tail).support, ∃ s ∈ z.support, Fin.tail s = u ∧
      ∀ i, car (u i) ⊆ P := by
    intro u hu
    obtain ⟨s, hs, hsu⟩ := mem_image.1 (Finsupp.mapDomain_support hu)
    refine ⟨s, hs, hsu, fun i => ?_⟩
    have huP : ∀ i, u i ∉ P := fun i => hsu ▸ (hz s hs).2.2 i.succ
    obtain ⟨x, hxP, hx⟩ : ∃ x ∈ P, cA (some ∘ Fin.cons x u) ≠ 0 := by
      by_contra hno
      push Not at hno
      refine Finsupp.mem_support_iff.1 hu ?_
      have h0 := (isTopCycle_coe hcA).boundary (some ∘ u)
      have hsupp : Function.support (fun o => cA (Fin.cons o (some ∘ u))) ⊆ Set.range some := by
        intro o ho
        cases o with
        | some v => exact ⟨v, rfl⟩
        | none =>
          exfalso
          have hm := hcA.image_mem _ (Finsupp.mem_support_iff.2 ho)
          exact huP i (hm.2 (mem_image.2 ⟨0, mem_univ 0, rfl⟩) (mem_coe.2 (mem_eraseNone.2
            (mem_image.2 ⟨i.succ, mem_univ _, by simp⟩))))
      rw [← finsum_mem_univ, finsum_mem_inter_support_eq' _ Set.univ (Set.range some)
        (fun o ho => ⟨fun _ => hsupp ho, fun _ => trivial⟩), finsum_mem_range
        (Option.some_injective V)] at h0
      rw [tailSum, ← h0]
      refine finsum_congr fun v => ?_
      have e : (some ∘ Fin.cons v u : Fin (n + 1) → Option V) = Fin.cons (some v) (some ∘ u) :=
        funext (Fin.cases rfl fun _ => rfl)
      by_cases hv : v ∈ P
      · rw [Finsupp.filter_apply_neg (fun s : Fin (n + 1) → V => ∀ i, s i ∉ P) _
          fun h => h 0 (by simpa using hv), ← e, hno v hv]
      · rw [Finsupp.filter_apply_pos (fun s : Fin (n + 1) → V => ∀ i, s i ∉ P) _
          (Fin.cases (by simpa using hv) fun j => by simpa using huP j), baseChain_apply, e]
    have h := (hcA.image_mem _ (Finsupp.mem_support_iff.2 hx)).1
    rw [← image_image, eraseNone_image_some] at h
    obtain ⟨hmem, -⟩ := h.2.resolve_left (ne_empty_of_mem
      (mem_inter.2 ⟨mem_image.2 ⟨0, mem_univ 0, Fin.cons_zero _ _⟩, hxP⟩))
    exact (subset_biUnion_of_mem car (mem_sdiff.2
      ⟨mem_image.2 ⟨i.succ, mem_univ _, Fin.cons_succ _ _ _⟩, huP i⟩)).trans
        (subset_union_right.trans hmem.2)
  refine ⟨z, fun x => τ (gch (car x)), fun x => τ' (gch (car' x)),
    ⟨fun i j hij => Finsupp.ext fun s => ?_, fun s hs => ?_, fun s hs => ?_, fun u hu => ?_,
      fun u hu => ?_, fun s hs x => ?_⟩, ?_, ?_⟩
  · obtain ⟨s, rfl⟩ : ∃ s', s' ∘ Equiv.swap i j = s :=
      ⟨s ∘ Equiv.swap i j, funext fun x => by simp⟩
    rw [Finsupp.mapDomain_apply (Equiv.swap i j).surjective.injective_comp_right,
      Finsupp.neg_apply]
    have e : (∀ k, (s ∘ Equiv.swap i j) k ∉ P) ↔ ∀ k, s k ∉ P :=
      ⟨fun h k => by simpa using h (Equiv.swap i j k), fun h k => h _⟩
    simp only [z, Finsupp.filter_apply, e, baseChain_apply]
    rw [← comp_assoc, hcA.apply_swap hij]
    split_ifs <;> simp
  · obtain ⟨F, hF, he⟩ := hpos.carried _ (hz s hs).2.1
    have hsub : ∀ i, car (s i) ⊆ F.image θ := fun i =>
      (show F.image θ = _ from he).symm ▸ subset_biUnion_of_mem car
        (mem_image_of_mem s (mem_univ i))
    refine ⟨F, hF.resolve_left fun h => ?_, fun i => (hplace (hverts s hs i) (hsub i)).2⟩
    obtain ⟨a, ha⟩ := (hcar _ (hverts s hs 0)).1
    simpa [h] using hsub 0 ha
  · obtain ⟨F, hF, he⟩ := hpos.carried' _ (hz s hs).2.1
    have hsub : ∀ i, car' (s i) ⊆ F.image θ' := fun i =>
      (show F.image θ' = _ from he).symm ▸
        subset_biUnion_of_mem car' (mem_image_of_mem s (mem_univ i))
    refine ⟨F, hF.resolve_left fun h => ?_, fun i => (hplace' (hverts s hs i) (hsub i)).2⟩
    obtain ⟨a, ha⟩ := (hcar _ (hverts s hs 0)).2
    simpa [h] using hsub 0 ha
  · obtain ⟨s, hs, rfl, hP⟩ := hbd u hu
    obtain ⟨F, -, he⟩ := hpos.carried _ (hz s hs).2.1
    refine ⟨F.filter fun a => θ a ∈ P, image_subset_iff.2 fun a ha => (mem_filter.1 ha).2,
      fun i => (hplace (hverts s hs i.succ) fun v hv => ?_).2⟩
    have : v ∈ F.image θ := (show F.image θ = _ from he).symm ▸
      mem_biUnion.2 ⟨s i.succ, mem_image_of_mem s (mem_univ _), hv⟩
    obtain ⟨a, ha, rfl⟩ := mem_image.1 this
    exact mem_image_of_mem θ (mem_filter.2 ⟨ha, hP i hv⟩)
  · obtain ⟨s, hs, rfl, hP⟩ := hbd u hu
    obtain ⟨F, -, he⟩ := hpos.carried' _ (hz s hs).2.1
    refine ⟨F.filter fun a => θ' a ∈ P, image_subset_iff.2 fun a ha => (mem_filter.1 ha).2,
      fun i => (hplace' (hverts s hs i.succ) fun v hv => ?_).2⟩
    have : v ∈ F.image θ' := (show F.image θ' = _ from he).symm ▸
      mem_biUnion.2 ⟨s i.succ, mem_image_of_mem s (mem_univ _), hv⟩
    obtain ⟨a, ha, rfl⟩ := mem_image.1 this
    have hP' : car' (s i.succ) ⊆ P :=
      hagreeA _ (hverts s hs i.succ) (Or.inl (hP i)) ▸ (show car (s i.succ) ⊆ P from hP i)
    exact mem_image_of_mem θ' (mem_filter.2 ⟨ha, hP' hv⟩)
  · obtain ⟨hinj, hmem, -⟩ := hz s hs
    let a : V → ℝ := Function.extend s x 0
    have ha : ∀ i, a (s i) = x i := fun i => hinj.extend_apply _ _ i
    have h := hpos.linear _ hmem a (fun y hy => by
      obtain ⟨i, -, rfl⟩ := mem_image.1 hy
      exact (ha i).symm ▸ x.2.1 i) (by
      rw [sum_image hinj.injOn]
      exact (sum_congr rfl fun i _ => ha i).trans x.2.2)
    simpa only [sum_image hinj.injOn, ha] using h
  · rw [hbase, push_push]
    refine push_congr fun s hs => funext fun i => ?_
    obtain ⟨F, -, he⟩ := hpos.carried _ (hz s hs).2.1
    simp only [comp_apply, carrierMap, if_neg ((hz s hs).2.2 i)]
    exact (hplace (hverts s hs i) (F := F)
      ((show F.image θ = _ from he).symm ▸ subset_biUnion_of_mem car
        (mem_image_of_mem s (mem_univ i)))).1
  · rw [hbase', push_push]
    refine push_congr fun s hs => funext fun i => ?_
    obtain ⟨F, -, he⟩ := hpos.carried' _ (hz s hs).2.1
    simp only [comp_apply, carrierMap, if_neg ((hz s hs).2.2 i)]
    exact (hplace' (hverts s hs i) (F := F)
      ((show F.image θ' = _ from he).symm ▸ subset_biUnion_of_mem car'
        (mem_image_of_mem s (mem_univ i)))).1

/-- **Transport.** The completions are joined by moves taking each cycle to one read off the same
chain on a common subdivision. -/
theorem exists_isCarriedChain [Infinite V] [Nonempty (Fin N)] [Nonempty (Fin N')] {n : ℕ}
    (hn : 1 ≤ n) {L : AbstractSimplicialComplex (Fin N)} {K : AbstractSimplicialComplex (Fin N')}
    (θ : Fin N ↪ V) (θ' : Fin N' ↪ V) (g : Canon.PLHomeomorph L K)
    (hagree : ∀ x ∈ Canon.geometricRealization L,
      (univ.filter (x · ≠ 0)).image θ ⊆ P ∨ (univ.filter (g.toFun x · ≠ 0)).image θ' ⊆ P →
        (univ.filter (x · ≠ 0)).image θ = (univ.filter (g.toFun x · ≠ 0)).image θ')
    (hlink : ∀ u ∈ P, {u} ∈ rename θ (baseFaces L) →
      IsConeable P (Pachner.link (rename θ (baseFaces L)) {u}))
    (hlink' : ∀ u ∈ P, {u} ∈ rename θ' (baseFaces K) →
      IsConeable P (Pachner.link (rename θ' (baseFaces K)) {u}))
    (hBn : ∀ b ∈ boundaryPart P (rename θ (baseFaces L)), b.card ≤ n)
    (hspheres : SphereLinks none (n + 1) (coned (P : Set V) (rename θ (baseFaces L))))
    {c : (Fin (n + 1) → Option V) →₀ ℤ} (hc : IsCycle (coned P (rename θ (baseFaces L))) c) :
    ∃ (z : (Fin (n + 1) → V) →₀ ℤ) (φ : V → Fin N) (ψ : V → Fin N') (p : V → Fin N → ℝ)
      (c' : (Fin (n + 1) → Option V) →₀ ℤ),
      IsCarriedChain P θ θ' g z φ ψ p ∧ push θ (push φ z) = baseChain c ∧
      push θ' (push ψ z) = baseChain c' ∧ IsCycle (coned P (rename θ' (baseFaces K))) c' ∧
      SignedMoves none n (coned (P : Set V) (rename θ (baseFaces L)), c)
        (coned (P : Set V) (rename θ' (baseFaces K)), c') := by
  classical
  obtain ⟨A, car, car', ι, ι', p, hι, hι', hA, hA', hpos⟩ :=
    exists_positionedSubdivision (P := P) θ θ' g
  obtain ⟨r, hr⟩ := exists_injOn_nat P
  obtain ⟨gch, hgch, hgU⟩ := exists_carrierChoice (V := V)
  have hfinC : ∀ {k : ℕ} (X : AbstractSimplicialComplex (Fin k)) (η : Fin k ↪ V),
      IsFiniteComplex (rename η (baseFaces X)) := fun X η =>
    (isFiniteComplex_of_isComplex (PreAbstractSimplicialComplex.isComplex_baseFaces X)).rename η
  have hKL := hfinC L θ
  have hKK := hfinC K θ'
  have hAfin : IsFiniteComplex A := hA.isFiniteComplex (hKL.rename ι)
  have hagreeA : ∀ x ∈ vertexSet A, car x ⊆ P ∨ car' x ⊆ P → car x = car' x := fun x hx => by
    rw [hpos.car_eq x hx, hpos.car'_eq x hx]
    exact hagree _ (hpos.mem_realization x hx)
  have hBeq := boundaryPart_eq_of_plHomeomorph θ θ' g hagree
  set B := boundaryPart P (rename θ (baseFaces L))
  have hB : IsFiniteComplex B := isFiniteComplex_boundaryPart hKL P
  -- down from the first complex to the subdivision
  obtain ⟨hF, eF⟩ := hι.folds hKL hr hgch hlink
  set S₀ := staircase P B car r (rename ι (rename θ (baseFaces L)))
  have hS₀ : IsFiniteComplex S₀ := isFiniteComplex_staircase (hKL.rename ι) hB r car
  have hch : RelChain P (rename θ (baseFaces L)) S₀ := (eF ▸ hF.relChain hS₀ : _).symm
  have hl₀ := (hch.moves hKL hn hspheres).sphereLinks hspheres
  obtain ⟨-, hfwd, hbwd⟩ := hF.carriesPush hS₀ hn hl₀
  rw [eF] at hfwd hbwd
  obtain ⟨c₀, hc₀, hpush₀⟩ := hbwd c hc
  have hm₀ := hfwd c₀ hc₀
  rw [hpush₀] at hm₀
  obtain ⟨cA, hcA, hmA, hpushA⟩ :=
    ((hA.keepsPush hB r hgU hn (hKL.rename ι)) hl₀).1 c₀ hc₀
  have hlA := ((hA.relChain_staircase hB r).moves hS₀ hn hl₀).sphereLinks hl₀
  -- and up to the second
  have hcongr : staircase P B car r A = staircase P B car' r A :=
    staircase_congr hAfin (fun b hb => hb.2) hagreeA
  rw [hcongr] at hcA hmA hlA
  obtain ⟨hF', eF'⟩ := hι'.folds hKK hr hgch hlink'
  rw [← hBeq] at hF' eF'
  have hS₀' : IsFiniteComplex (staircase P B car' r (rename ι' (rename θ' (baseFaces K)))) :=
    isFiniteComplex_staircase (hKK.rename ι') hB r car'
  have hl₀' := ((hA'.relChain_staircase hB r).symm.moves
    (isFiniteComplex_staircase hAfin hB r car') hn hlA).sphereLinks hlA
  obtain ⟨c₁, hc₁, hm₁, hpush₁⟩ :=
    ((hA'.keepsPush hB r hgU hn (hKK.rename ι')) hl₀').2 cA hcA
  obtain ⟨-, hfwd', -⟩ := hF'.carriesPush hS₀' hn hl₀'
  have hc' := hF'.isCycle_push hS₀' hc₁
  have hm' := hfwd' c₁ hc₁
  rw [eF'] at hm' hc'
  rw [← hcongr] at hcA
  obtain ⟨z, φ, ψ, hz, e, e'⟩ := isCarriedChain_of_cycle hpos hAfin hagree hBn hgch hcA
  rw [hpushA, hpush₀] at e
  rw [hpush₁] at e'
  exact ⟨z, φ, ψ, p, _, hz, e, e', hc', hm₀.symm.trans (hmA.trans (hm₁.symm.trans hm'))⟩

end DefectTQFT
