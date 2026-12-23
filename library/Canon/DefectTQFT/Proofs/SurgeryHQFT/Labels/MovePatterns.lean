/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Labels.MoveSigns
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Labels.PatternChain

/-!
# Three patterns of moves give all

A move on five vertices is a chain of five moves through a new last vertex: two at that vertex
alone and three on two and three tetrahedra, of other patterns.  So a quantity kept by the moves
with a new last vertex and by the moves of the patterns `{0, 1}`, `{1, 4}` and `{3, 4}` is kept
by all moves.

## Main definitions

* `DefectTQFT.ChainPatterns`: the patterns in the chain of a pattern.

## Main results

* `DefectTQFT.KeepsPattern.of_chain`: one pattern from those of its chain.
* `DefectTQFT.keepsPattern_of_three`: all patterns of two tetrahedra from three.
-/

open Finset Function
open DefectTQFT.Away (Agree InFaces)
open Canon.Stellar (push)
open StateSum (IsFlatOn)
open Pachner (IsModel IsModelExchange modelExchange starModel starModelBoundary)
open scoped Manifold ContDiff

noncomputable section

namespace DefectTQFT

open NamedTriangulation

/-- The triangle of the move, inside the model of the chain. -/
private abbrev triangle : Finset (Fin 6) := {2, 3, 4}

/-- Its partners. -/
private abbrev partners : Finset (Fin 6) := {0, 1}

/-- The boundary of the star in the model. -/
private abbrev outer : Finset (Finset (Fin 6)) := starModelBoundary triangle partners

/-- The model at the start of the chain. -/
private abbrev stage₀ : Finset (Finset (Fin 6)) := starModel triangle partners

/-- The model after one move. -/
private abbrev stage₁ : Finset (Finset (Fin 6)) := modelExchange stage₀ {1, 2, 3, 4} {5}

/-- The model after two moves. -/
private abbrev stage₂ : Finset (Finset (Fin 6)) := modelExchange stage₁ {2, 3, 4} {0, 5}

/-- The model after three moves. -/
private abbrev stage₃ : Finset (Finset (Fin 6)) := modelExchange stage₂ {2, 3, 5} {0, 1}

/-- The model after four moves. -/
private abbrev stage₄ : Finset (Finset (Fin 6)) := modelExchange stage₃ {2, 5} {0, 1, 4}

/-- The model at the end of the chain. -/
private abbrev stage₅ : Finset (Finset (Fin 6)) := modelExchange stage₄ {5} {0, 1, 3, 4}

/-! ### Sets of vertices as numbers

The statements on the models are checked on the numbers whose binary digits are the vertices. -/

/-- The number whose binary digits are the elements of a set. -/
private def code (s : Finset (Fin 6)) : ℕ :=
  Nat.ofBits fun i => decide (i ∈ s)

private theorem code_lt (s : Finset (Fin 6)) : code s < 64 :=
  Nat.ofBits_lt_two_pow _

private theorem testBit_code (s : Finset (Fin 6)) (j : ℕ) :
    (code s).testBit j = if h : j < 6 then decide (⟨j, h⟩ ∈ s) else false :=
  Nat.testBit_ofBits _

private theorem subset_iff_code {s t : Finset (Fin 6)} : s ⊆ t ↔ code s &&& code t = code s := by
  refine ⟨fun h => Nat.eq_of_testBit_eq fun j => ?_, fun h i hi => ?_⟩
  · rw [Nat.testBit_and, testBit_code, testBit_code]
    split_ifs with hj
    · simpa using @h ⟨j, hj⟩
    · rfl
  · simpa [testBit_code, hi] using congrArg (Nat.testBit · i) h

private theorem code_union (s t : Finset (Fin 6)) : code (s ∪ t) = code s ||| code t := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [Nat.testBit_or, testBit_code, testBit_code, testBit_code]
  split_ifs <;> simp

private theorem code_sdiff (s t : Finset (Fin 6)) :
    code (s \ t) = code s ^^^ (code s &&& code t) := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [Nat.testBit_xor, Nat.testBit_and, testBit_code, testBit_code, testBit_code]
  split_ifs with hj
  · by_cases h : (⟨j, hj⟩ : Fin 6) ∈ s <;> simp [h]
  · rfl

/-- The sets whose numbers have a property. -/
private def coded (m : ℕ → Bool) : Finset (Finset (Fin 6)) :=
  univ.filter fun s => m (code s)

private theorem mem_coded {m : ℕ → Bool} {s : Finset (Fin 6)} : s ∈ coded m ↔ m (code s) := by
  simp [coded]

/-- The numbers of the faces after an exchange. -/
private def exchanged (m : ℕ → Bool) (a q n : ℕ) : Bool :=
  !(a &&& n == a) && (m n || m (a ||| (n ^^^ (n &&& q))))

private theorem modelExchange_coded {m : ℕ → Bool} {A Q : Finset (Fin 6)} (a q : ℕ)
    (ha : code A = a) (hq : code Q = q) :
    modelExchange (coded m) A Q = coded (exchanged m a q) := by
  subst ha hq
  ext s
  simp [modelExchange, exchanged, mem_coded, subset_iff_code, code_union, code_sdiff]

private theorem isModelExchange_coded {b m : ℕ → Bool} {A Q : Finset (Fin 6)} (a q : ℕ)
    (ha : code A = a) (hq : code Q = q) (hA : A.Nonempty ∧ Q.Nonempty)
    (hd : Disjoint A Q ∧ A.card + Q.card = 2 + 2 + 1) (hb : b a = false ∧ m q = false)
    (h : ∀ n < 64, a &&& n = a → m n = (n &&& (a ||| q) == n && !(q &&& n == q)) ∧ b n = false) :
    IsModelExchange (2 + 2) (coded b) (coded m) A Q := by
  subst ha hq
  refine ⟨hA.1, hA.2, hd.1, hd.2, fun h' => ?_, fun h' => ?_, fun s hs => ?_, fun s hs hA => ?_⟩
  · simpa [hb.1] using mem_coded.1 h'
  · simpa [hb.2] using mem_coded.1 h'
  · rw [mem_coded, (h _ (code_lt s) (subset_iff_code.1 hs)).1, subset_iff_code, subset_iff_code,
      code_union]
    simp
  · simpa [(h _ (code_lt s) (subset_iff_code.1 hA)).2] using mem_coded.1 hs

/-- The numbers of the faces of the star. -/
private def starCode (n : ℕ) : Bool :=
  n &&& 31 == n && !(3 &&& n == 3)

private theorem stage₀_eq : stage₀ = coded starCode := by
  ext s
  rw [mem_coded, stage₀, starModel, mem_filter, subset_iff_code, subset_iff_code,
    show code (triangle ∪ partners) = 31 from rfl, show code partners = 3 from rfl]
  simp [starCode]

private theorem outer_eq : outer = coded fun n => starCode n && !(28 &&& n == 28) := by
  ext s
  rw [mem_coded, outer, starModelBoundary, mem_filter, subset_iff_code, subset_iff_code,
    subset_iff_code, show code (triangle ∪ partners) = 31 from rfl, show code partners = 3 from rfl,
    show code triangle = 28 from rfl]
  simp [starCode, and_assoc]

private theorem stage_spec :
    IsModelExchange (2 + 2) outer stage₀ triangle partners ∧
    IsModelExchange (2 + 2) outer stage₀ {1, 2, 3, 4} {5} ∧
    IsModelExchange (2 + 2) outer stage₁ {2, 3, 4} {0, 5} ∧
    IsModelExchange (2 + 2) outer stage₂ {2, 3, 5} {0, 1} ∧
    IsModelExchange (2 + 2) outer stage₃ {2, 5} {0, 1, 4} ∧
    IsModelExchange (2 + 2) outer stage₄ {5} {0, 1, 3, 4} ∧
    stage₅ = modelExchange stage₀ triangle partners ∧
    (∀ s ∈ stage₅, ¬triangle ⊆ s → ¬partners ⊆ s → s ∈ outer) ∧
    (∀ s ∈ stage₅, s.card ≤ 2 → s ∉ outer → s = partners) ∧
    (∀ s ∈ stage₅, s.card = 1 → s ∈ outer) ∧
    ({0, 1, 2} : Finset (Fin 6)) ∈ stage₅ ∧ ({0, 2} : Finset (Fin 6)) ∈ outer ∧
    ({1, 2} : Finset (Fin 6)) ∈ outer := by
  have e₁ : stage₁ = coded (exchanged starCode 30 32) := by
    rw [stage₁, stage₀_eq, modelExchange_coded 30 32 rfl rfl]
  have e₂ : stage₂ = coded (exchanged (exchanged starCode 30 32) 28 33) := by
    rw [stage₂, e₁, modelExchange_coded 28 33 rfl rfl]
  have e₃ : stage₃ = coded (exchanged (exchanged (exchanged starCode 30 32) 28 33) 44 3) := by
    rw [stage₃, e₂, modelExchange_coded 44 3 rfl rfl]
  have e₄ : stage₄ =
      coded (exchanged (exchanged (exchanged (exchanged starCode 30 32) 28 33) 44 3) 36 19) := by
    rw [stage₄, e₃, modelExchange_coded 36 19 rfl rfl]
  have e₅ : stage₅ = coded (exchanged starCode 28 3) := by
    rw [stage₅, e₄, modelExchange_coded 32 27 rfl rfl]
    ext s
    rw [mem_coded, mem_coded]
    exact iff_of_eq (congrArg (· = true) ((by decide +kernel : ∀ n < 64,
      exchanged (exchanged (exchanged (exchanged (exchanged starCode 30 32) 28 33) 44 3) 36 19)
        32 27 n = exchanged starCode 28 3 n) _ (code_lt s)))
  have hbdry : ∀ s ∈ stage₅, ¬triangle ⊆ s → ¬partners ⊆ s → s ∈ outer := fun s => by
    rw [e₅, outer_eq, mem_coded, mem_coded, subset_iff_code, subset_iff_code,
      show code partners = 3 from rfl, show code triangle = 28 from rfl]
    exact (by decide +kernel : ∀ n < 64, exchanged starCode 28 3 n → ¬28 &&& n = 28 →
      ¬3 &&& n = 3 → starCode n && !(28 &&& n == 28)) _ (code_lt s)
  have hcard : ∀ s : Finset (Fin 6), s.card ≤ 2 → ¬triangle ⊆ s := fun s hs h =>
    absurd (card_le_card h) (by rw [show triangle.card = 3 from rfl]; omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hbdry, fun s hs h₂ ho => ?_, fun s hs h₁ => ?_, ?_, ?_, ?_⟩
  · rw [outer_eq, stage₀_eq]
    exact isModelExchange_coded 28 3 rfl rfl (by simp) (by decide) (by decide) (by decide +kernel)
  · rw [outer_eq, stage₀_eq]
    exact isModelExchange_coded 30 32 rfl rfl (by simp) (by decide) (by decide) (by decide +kernel)
  · rw [outer_eq, e₁]
    exact isModelExchange_coded 28 33 rfl rfl (by simp) (by decide) (by decide) (by decide +kernel)
  · rw [outer_eq, e₂]
    exact isModelExchange_coded 44 3 rfl rfl (by simp) (by decide) (by decide) (by decide +kernel)
  · rw [outer_eq, e₃]
    exact isModelExchange_coded 36 19 rfl rfl (by simp) (by decide) (by decide) (by decide +kernel)
  · rw [outer_eq, e₄]
    exact isModelExchange_coded 32 27 rfl rfl (by simp) (by decide) (by decide) (by decide +kernel)
  · rw [e₅, stage₀_eq, modelExchange_coded 28 3 rfl rfl]
  · have h : partners ⊆ s := by_contra fun h => ho (hbdry s hs (hcard s h₂) h)
    exact (eq_of_subset_of_card_le h h₂).symm
  · exact hbdry s hs (hcard s (h₁.trans_le one_le_two)) fun h =>
      absurd (card_le_card h) (by rw [h₁]; decide)
  · rw [e₅, mem_coded]
    rfl
  · rw [outer_eq, mem_coded]
    rfl
  · rw [outer_eq, mem_coded]
    rfl

/-- The places of the vertices of the chain of a pattern `P`, its triangle, its partners and the
new last one, and the patterns of the moves on two and three tetrahedra in the chain. -/
structure ChainPatterns (π : Equiv.Perm (Fin 6)) (P P₁ P₂ P₃ : Finset (Fin 5)) : Prop where
  /-- The new vertex is last. -/
  last : π 5 = 5
  /-- The partners take the places of the pattern. -/
  pattern : P.map Fin.castSuccEmb = ({0, 1} : Finset (Fin 6)).map π.toEmbedding
  /-- The first move puts in the last vertex. -/
  first : ({4} : Finset (Fin 5)).map (π 0).succAboveEmb = ({5} : Finset (Fin 6)).map π.toEmbedding
  /-- The second move. -/
  second : P₁.map (π 1).succAboveEmb = ({0, 5} : Finset (Fin 6)).map π.toEmbedding
  /-- The third move. -/
  third : P₂.map (π 4).succAboveEmb = ({0, 1} : Finset (Fin 6)).map π.toEmbedding
  /-- The fourth move. -/
  fourth : P₃.map (π 3).succAboveEmb = ({0, 1, 4} : Finset (Fin 6)).map π.toEmbedding
  /-- The last move takes out the last vertex. -/
  fifth : ({0, 1, 2, 3} : Finset (Fin 5)).map (π 2).succAboveEmb =
    ({0, 1, 3, 4} : Finset (Fin 6)).map π.toEmbedding

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [IsManifold (𝓡∂ 3) 1 M]
  {G : Type*} [Group G] {α : Sort*} {o : Manifold.Orientation (𝓡∂ 3) M}
  {v : ∀ T : TriangulationB M, (T.Simplex (2 + 1) → ℤˣ) →
    (Fin T.numVertices → Fin T.numVertices → G) → α}

/-- **One pattern from those of its chain.** -/
theorem KeepsPattern.of_chain
    (hv : IsRenumberingInvariant o v)
    {π : Equiv.Perm (Fin 6)} {P P₁ P₂ P₃ : Finset (Fin 5)} (hπ : ChainPatterns π P P₁ P₂ P₃)
    (hnew : KeepsPattern o v {4}) (hold : KeepsPattern o v {0, 1, 2, 3})
    (h₁ : KeepsPattern o v P₁) (h₂ : KeepsPattern o v P₂) (h₃ : KeepsPattern o v P₃) :
    KeepsPattern o v P := by
  classical
  intro p q A₀ Q₀ v₅ ε ε' D D' hex hadm hAQ hPQ hsp _ _ hbd hε hε' hag hD hD' hage
  obtain ⟨hc, hc₁, hc₂, hc₃, hc₄, hc₅, hfinal, hbdry, hedge, hvertex, htri, h02, h12⟩ := stage_spec
  have hK := p.isFiniteComplex_faces
  obtain ⟨w, hw₅, hw⟩ := hK.exists_fresh (A₀ ∪ Q₀)
  -- the six vertices in their order, and as the model names them
  let u : Fin (5 + 1) ↪ ℕ := ⟨Fin.snoc v₅ w,
    Fin.snoc_injective_iff.2 ⟨v₅.injective, fun ⟨i, hi⟩ => hw₅ (hAQ ▸ hi ▸ mem_map_of_mem v₅
      (mem_univ i))⟩⟩
  have hu : ∀ i, u i.castSucc = v₅ i := fun i => Fin.snoc_castSucc (α := fun _ => ℕ) w v₅ i
  have hul : u (Fin.last 5) = w := Fin.snoc_last (α := fun _ => ℕ) w v₅
  let e : Fin (5 + 1) ↪ ℕ := π.toEmbedding.trans u
  have hmap : ∀ S : Finset (Fin (5 + 1)), S.map e = (S.map π.toEmbedding).map u :=
    fun S => (map_map _ _ _).symm
  have hcast : ∀ S : Finset (Fin 5), (S.map Fin.castSuccEmb).map u = S.map v₅ := fun S => by
    rw [map_map]
    exact congrArg (fun f => S.map f) (Embedding.ext hu)
  have he5 : e 5 = w := (congrArg u hπ.last).trans hul
  have hQe : partners.map e = Q₀ := by rw [hmap, ← hπ.pattern, hcast, hPQ]
  have hall : (triangle ∪ partners).map e = A₀ ∪ Q₀ := by
    rw [hAQ, hmap, ← hcast univ]
    refine congrArg (fun S : Finset (Fin (5 + 1)) => S.map u) ?_
    rw [show triangle ∪ partners = univ.erase 5 by decide, map_eq_image (f := π.toEmbedding),
      Equiv.coe_toEmbedding, image_erase π.injective, image_univ_equiv, hπ.last]
    decide
  have hAe : triangle.map e = A₀ := by
    rw [map_union, hQe] at hall
    have h' := congrArg (· \ Q₀) hall
    simp only [union_sdiff_right] at h'
    rwa [sdiff_eq_self_of_disjoint, sdiff_eq_self_of_disjoint hex.exchange.disjoint] at h'
    rw [← hQe]
    exact (disjoint_map e).2 (by decide)
  have hnew5 : ∀ i, i ∉ triangle ∪ partners → ∀ t ∈ p.faces, e i ∉ t := by
    intro i hi
    obtain rfl : i = 5 := by revert hi; revert i; decide
    rw [he5]
    exact hw
  -- the part off the star
  set B : Set (Finset ℕ) := {t | t ∈ p.faces ∧ ¬A₀ ⊆ t} with hB
  have hm₀ : IsModel B p.faces e outer stage₀ := by
    have := (show Pachner.IsExchange p.faces (triangle.map e) (partners.map e) by
      rw [hAe, hQe]; exact hex.exchange).isModel hK
        (by rw [hAe, hQe]; exact hadm) hnew5
    rwa [hAe] at this
  have hA₀ : A₀ ∉ B := fun h => h.2 subset_rfl
  have hQ₀ : Q₀ ∉ B := fun h => hex.exchange.not_mem h.1
  have htwin : IsTwin o B p p ε ε := IsTwin.refl hm₀.isFiniteComplex (fun _ ht => ht.1)
    (fun z hz => by
      obtain ⟨t, ht, hiff, h0, hsum⟩ := (p.inFaces_coord z).exists_support hK
      exact ⟨t, ⟨ht, fun hA => hbd z (fun a ha => (hiff a).1 (hA ha)) hz⟩, h0,
        fun x hx => not_not.1 (mt (hiff x).2 hx), hsum⟩) hε
  have hR₀ : Reached o v B u p ε D p ε D :=
    ⟨htwin, hD, fun i j a b hi hj hab => by
      have hname : ∀ l c, p.name l = u c → c ≠ Fin.last 5 := fun l c hl e' =>
        hw _ (singleton_mem_faces_iff.2 ⟨l, rfl⟩) (by rw [hl, e', hul, mem_singleton])
      obtain ⟨a', rfl⟩ := Fin.exists_castSucc_eq.2 (hname i a hi)
      obtain ⟨b', rfl⟩ := Fin.exists_castSucc_eq.2 (hname j b hj)
      exact hsp i j a' b' (hi.trans (hu a')) (hj.trans (hu b'))
        (Fin.castSucc_lt_castSucc_iff.1 hab),
      fun _ _ _ _ => Iff.rfl,
      fun y => fun ⟨i, _, hi, _⟩ => hw _ (singleton_mem_faces_iff.2 ⟨i, rfl⟩)
        (by rw [hi, hul, mem_singleton]),
      fun _ _ _ => rfl, fun _ _ => rfl, fun _ => rfl,
      fun x z _ e' => congrArg p.T.toHomeomorph (p.coord_injective e'), rfl⟩
  -- the five vertices of each move
  have hfive : ∀ (m : Fin 6) (S : Finset (Fin 6)), S = univ.erase m →
      S.map e = (univ.map (π m).succAboveEmb).map u := fun m S hS => by
    rw [hS, hmap]
    refine congrArg (fun S : Finset (Fin (5 + 1)) => S.map u) ?_
    rw [map_eq_image (f := π.toEmbedding), Equiv.coe_toEmbedding, image_erase π.injective,
      image_univ_equiv]
    ext x
    simp only [mem_erase, mem_univ, and_true, mem_map, true_and, Fin.coe_succAboveEmb]
    exact (Fin.exists_succAbove_eq_iff).symm
  have hlast : ({5} : Finset (Fin 6)).map e = {u (Fin.last 5)} := by
    rw [map_singleton, he5, hul]
  have hmono : ∀ i : Fin 6, StrictMono (i.succAboveEmb : Fin 5 ↪ Fin 6) :=
    fun i => Fin.strictMono_succAbove i
  have hpat : ∀ {R : Finset (Fin 5)} {i : Fin 6} {S : Finset (Fin 6)},
      R.map i.succAboveEmb = S.map π.toEmbedding → (R.map i.succAboveEmb).map u = S.map e :=
    fun {R i S} h => by rw [h, hmap]
  -- the chain
  obtain ⟨p₁, ε₁, D₁, hR₁, hm₁⟩ := hR₀.exchange hm₀ hc₁ hnew (hmono (π 0))
    (hfive 0 _ (by decide)) (hpat hπ.first) (by simp) (Or.inl hlast)
  obtain ⟨p₂, ε₂, D₂, hR₂, hm₂⟩ := hR₁.exchange hm₁ hc₂ h₁ (hmono (π 1))
    (hfive 1 _ (by decide)) (hpat hπ.second) (by simp) (Or.inr (by simp))
  obtain ⟨p₃, ε₃, D₃, hR₃, hm₃⟩ := hR₂.exchange hm₂ hc₃ h₂ (hmono (π 4))
    (hfive 4 _ (by decide)) (hpat hπ.third) (by simp) (Or.inr (by simp))
  obtain ⟨p₄, ε₄, D₄, hR₄, hm₄⟩ := hR₃.exchange hm₃ hc₄ h₃ (hmono (π 3))
    (hfive 3 _ (by decide)) (hpat hπ.fourth) (by simp) (Or.inr (by simp))
  obtain ⟨p₅, ε₅, D₅, hR, hm₅⟩ := hR₄.exchange hm₄ hc₅ hold (hmono (π 2))
    (hfive 2 _ (by decide)) (hpat hπ.fifth) (fun _ => hlast) (Or.inr (by simp))
  change IsModel B p₅.faces e outer stage₅ at hm₅
  -- its end has the faces of the move
  have hmq : IsModel B q.faces e outer stage₅ := by
    rw [hfinal, hex.faces_eq, ← hAe, ← hQe]
    exact hm₀.exchange hc
  have hf : p₅.faces = q.faces := Set.ext fun t => (hm₅.mem_iff t).trans (hmq.mem_iff t).symm
  have hor := hR.twin.isOrientation
  have hBq : B ⊆ q.faces := fun t ht => (hmq.mem_iff t).2 (Or.inl ht)
  -- the signs of the move are those at the end of the chain
  set ψ : (Fin (2 + 1 + 1) → ℕ) → ℤ := ⇑(push p₅.name (signedTuples p₅.T ε₅))
  have hagψ : Agree A₀ Q₀ (push p.name (signedTuples p.T ε)) ψ := fun g hgA hgQ => by
    by_cases hgB : univ.image g ∈ B
    · exact hR.signs_eq g hgB
    have h0 : push p.name (signedTuples p.T ε) g = 0 := by_contra fun h =>
      hgB ⟨(htwin.isOrientation.mem_of_ne_zero g h).2, hgA⟩
    rw [h0]
    by_contra h
    obtain hmem | ⟨s, hs, hse⟩ := (hm₅.mem_iff _).1 (hor.mem_of_ne_zero g h).2
    · exact hgB hmem
    · rw [← hse, ← hAe, map_subset_map] at hgA
      rw [← hse, ← hQe, map_subset_map] at hgQ
      exact hgB (hse ▸ (hm₅.map_mem_iff s).2 (hbdry s hs hgA hgQ))
  have hzero : ∀ {S : Finset ℕ}, S ∉ B → ∀ f : Fin (2 + 1) → ℕ, S ⊆ univ.image f →
      ∑ᶠ x, push p.name (signedTuples p.T ε) (Fin.cons x f) = 0 := fun hS f hf' =>
    htwin.isOrientation.boundary f fun hm => hS (hm₀.isFiniteComplex.mem_of_subset hm hf')
  obtain ⟨η, hη, hψ⟩ := hex.agreeOff.exists_signs hex.exchange.nonempty_left hε
    (hf ▸ hor.mem_of_ne_zero) (hf ▸ hor.natAbs_eq) hor.alternating hagψ hR.boundary_eq
    (hzero hA₀) (hzero hQ₀)
  obtain rfl : η = ε' := signs_eq_of_isFundamentalCycle hη hε'
  -- a homeomorphism off the star carries the one triangulation to the other
  obtain ⟨Φ, hΦ⟩ := exists_homeomorph_coord_eq (p := p₅) (q := q) hf.symm
  set h : M ≃ₜ M := p₅.T.toHomeomorph.symm.trans (Φ.trans q.T.toHomeomorph)
  have hfix : ∀ x ∈ (𝓡∂ 3).boundary M, h x = x := fun x hx => by
    obtain ⟨y, rfl⟩ := p.T.toHomeomorph.surjective x
    have hy := htwin.boundary y hx
    obtain ⟨s, hs, hrest⟩ := id hy
    obtain ⟨z, hz⟩ := p₅.exists_coord_eq (x := p.coord y) ⟨s, hR.twin.bound_subset hs, hrest⟩
    rw [hR.apply_eq y z hy hz.symm]
    show q.T.toHomeomorph (Φ (p₅.T.toHomeomorph.symm (p₅.T.toHomeomorph z))) = _
    rw [Homeomorph.symm_apply_apply, ← hR.apply_eq y z hy hz.symm]
    exact (hex.coincide y (Φ z) (by rw [hΦ, hz])).symm
  let q' : NamedTriangulation M ℕ :=
    ⟨TriangulationB.ofHomeomorph p₅.T.complex (p₅.T.toHomeomorph.trans h), p₅.name⟩
  have hf' : q'.faces = q.faces := hf
  have hco : Coincide q q' := fun z z' e' => by
    show _ = q.T.toHomeomorph (Φ (p₅.T.toHomeomorph.symm (p₅.T.toHomeomorph z')))
    rw [Homeomorph.symm_apply_apply]
    exact congrArg _ (q.coord_injective (e'.trans (hΦ z').symm))
  have hvert : ∀ {x}, {x} ∈ q.faces → {x} ∈ B := fun {x} hx => by
    rcases (hmq.mem_iff _).1 hx with hxB | ⟨s, hs, hse⟩
    · exact hxB
    · exact hse ▸ (hmq.map_mem_iff s).2
        (hvertex s hs (by rw [← card_map e, hse, card_singleton]))
  have hord : ∀ x y, q.Before x y → q'.Before x y := fun x y hlt => by
    obtain ⟨i, j, hi, hj, -⟩ := id hlt
    have hx := hvert (singleton_mem_faces_iff.2 ⟨i, hi⟩)
    have hy := hvert (singleton_mem_faces_iff.2 ⟨j, hj⟩)
    exact (hR.before_iff x y hx hy).2
      ((hex.before_iff_of_mem (hBq hx) (hBq hy) (htwin.bound_subset hy)).1 hlt)
  have hsum : ∀ f : Fin (2 + 1) → ℕ, Q₀ ⊆ univ.image f →
      ∑ᶠ x, push q.name (signedTuples q.T η) (Fin.cons x f) = 0 := fun f hf'' => by
    rw [← hψ]
    exact (hR.boundary_eq f).trans (hzero hQ₀ f hf'')
  obtain ⟨η', hη', hψ'⟩ := ((SameOrderOff.agreeOff (A := Q₀) (E := ∅)
      (fun x y _ => hord x y) hf' hco fun _ he => absurd he (Set.notMem_empty _))).exists_signs
    hex.exchange.nonempty_right hη (hf' ▸ hor.mem_of_ne_zero)
    (hf' ▸ hor.natAbs_eq) hor.alternating (fun g _ _ => congrFun hψ g)
    (fun f => by rw [hψ]) hsum hsum
  obtain rfl : η' = ε₅ := IsChangeInvariant.signs_eq_of_push_eq (p := q') hψ'.symm
  -- the degrees
  have hflat : ∀ s ∈ q.faces, IsFlatOn D₅ (s : Set ℕ) := fun s hs => hR.flat s (hf ▸ hs)
  have hdeg : ∀ x y, {x, y} ∈ q.faces → D' x y = D₅ x y := by
    have hoff : ∀ x y, {x, y} ∈ B → D' x y = D₅ x y := fun x y hxy =>
      (hage x y (htwin.bound_subset hxy) (hBq hxy)).trans (hR.degrees_eq x y hxy).symm
    intro x y hxy
    rcases (hmq.mem_iff _).1 hxy with hxB | ⟨s, hs, hse⟩
    · exact hoff x y hxB
    by_cases hbd' : s ∈ outer
    · exact hoff x y (hse ▸ (hmq.map_mem_iff s).2 hbd')
    obtain rfl := hedge s hs (by rw [← card_map e, hse]; exact card_le_two) hbd'
    have hT : (({0, 1, 2} : Finset (Fin 6))).map e ∈ q.faces :=
      (hmq.map_mem_complex_iff _).2 htri
    have hmemT : ∀ {z}, z ∈ ({x, y} : Finset ℕ) → z ∈ (({0, 1, 2} : Finset (Fin 6))).map e :=
      fun hz => map_subset_map.2 (by decide) (hse ▸ hz)
    have hoffe : ∀ z ∈ ({x, y} : Finset ℕ), D' z (e 2) = D₅ z (e 2) ∧
        D' (e 2) z = D₅ (e 2) z := fun z hz => by
      obtain ⟨i, hi, rfl⟩ := mem_map.1 (hse.symm ▸ hz : z ∈ partners.map e)
      have hpair : ({i, 2} : Finset (Fin 6)).map e ∈ B := (hmq.map_mem_iff _).2 (by
        simp only [partners, mem_insert, mem_singleton] at hi
        rcases hi with rfl | rfl
        · exact h02
        · exact h12)
      rw [map_insert, map_singleton] at hpair
      exact ⟨hoff _ _ hpair, hoff _ _ (pair_comm (e i) (e 2) ▸ hpair)⟩
    have h2 : e 2 ∈ (({0, 1, 2} : Finset (Fin 6))).map e := mem_map_of_mem e (by decide)
    rw [hD' _ hT x (hmemT (mem_insert_self x _)) (e 2) h2 y
        (hmemT (mem_insert_of_mem (mem_singleton_self y))),
      hflat _ hT x (hmemT (mem_insert_self x _)) (e 2) h2 y
        (hmemT (mem_insert_of_mem (mem_singleton_self y))),
      (hoffe x (mem_insert_self x _)).1, (hoffe y (mem_insert_of_mem (mem_singleton_self y))).2]
  rw [← hR.value_eq,
    show v p₅.T η' (p₅.degrees D₅) = v q'.T η' (q'.degrees D₅) from
      (hv.homeo p₅.T h η' _ hfix hR.twin.cycle hη').symm]
  refine (hv.congr q q' η η' D' D₅ hf' hco (fun x y _ => hord x y) hη hη' ?_ hD'
    fun x y hxy => (hdeg x y hxy).symm).symm
  exact DFunLike.coe_injective (hψ.symm.trans hψ')

/-- **All patterns of two tetrahedra from three.** -/
theorem keepsPattern_of_three
    (hv : IsRenumberingInvariant o v)
    (h₄ : KeepsPattern o v {4}) (h01 : KeepsPattern o v {0, 1}) (h14 : KeepsPattern o v {1, 4})
    (h34 : KeepsPattern o v {3, 4}) {P : Finset (Fin 5)} (hP : P.card = 2 ∨ P.card = 3) :
    KeepsPattern o v P := by
  have hold : KeepsPattern o v {0, 1, 2, 3} := KeepsPattern.compl
    (by rwa [show ({0, 1, 2, 3} : Finset (Fin 5))ᶜ = {4} by decide]) (by decide)
  have three : ∀ {R : Finset (Fin 5)}, R.card = 2 → KeepsPattern o v R →
      KeepsPattern o v Rᶜ := fun {R} hR h => KeepsPattern.compl (by rwa [compl_compl])
    (by rw [card_compl, hR, Fintype.card_fin]; decide)
  have step : ∀ (π : Equiv.Perm (Fin 6)) {R R₁ R₂ R₃ : Finset (Fin 5)},
      ChainPatterns π R R₁ R₂ R₃ᶜ → R₃.card = 2 → KeepsPattern o v R₁ → KeepsPattern o v R₂ →
      KeepsPattern o v R₃ → KeepsPattern o v R :=
    fun π {R R₁ R₂ R₃} hπ hR h₁ h₂ h₃ =>
      KeepsPattern.of_chain hv hπ h₄ hold h₁ h₂ (three hR h₃)
  have h02 : KeepsPattern o v {0, 2} :=
    step ⟨![2, 0, 3, 4, 1, 5], ![1, 4, 0, 2, 3, 5], by decide, by decide⟩
      (R₁ := {1, 4}) (R₂ := {0, 1}) (R₃ := {3, 4})
      ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩ rfl h14 h01 h34
  have h12 : KeepsPattern o v {1, 2} :=
    step ⟨![1, 2, 3, 4, 0, 5], ![4, 0, 1, 2, 3, 5], by decide, by decide⟩
      (R₁ := {1, 4}) (R₂ := {0, 1}) (R₃ := {3, 4})
      ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩ rfl h14 h01 h34
  have h13 : KeepsPattern o v {1, 3} :=
    step ⟨![1, 3, 4, 0, 2, 5], ![3, 0, 4, 1, 2, 5], by decide, by decide⟩
      (R₁ := {1, 4}) (R₂ := {1, 2}) (R₃ := {3, 4})
      ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩ rfl h14 h12 h34
  have h24 : KeepsPattern o v {2, 4} :=
    step ⟨![4, 2, 1, 3, 0, 5], ![4, 2, 1, 3, 0, 5], by decide, by decide⟩
      (R₁ := {3, 4}) (R₂ := {1, 3}) (R₃ := {1, 4})
      ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩ rfl h34 h13 h14
  have h03 : KeepsPattern o v {0, 3} :=
    step ⟨![3, 0, 1, 4, 2, 5], ![1, 2, 4, 0, 3, 5], by decide, by decide⟩
      (R₁ := {2, 4}) (R₂ := {0, 2}) (R₃ := {1, 4})
      ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩ rfl h24 h02 h14
  have h04 : KeepsPattern o v {0, 4} :=
    step ⟨![4, 0, 1, 2, 3, 5], ![1, 2, 3, 4, 0, 5], by decide, by decide⟩
      (R₁ := {3, 4}) (R₂ := {0, 3}) (R₃ := {1, 4})
      ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩ rfl h34 h03 h14
  have h23 : KeepsPattern o v {2, 3} :=
    step ⟨![2, 3, 0, 4, 1, 5], ![2, 4, 0, 1, 3, 5], by decide, by decide⟩
      (R₁ := {2, 4}) (R₂ := {1, 2}) (R₃ := {0, 4})
      ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩ rfl h24 h12 h04
  have two : ∀ R : Finset (Fin 5), R.card = 2 → KeepsPattern o v R := by
    intro R hR
    have : R = {0, 1} ∨ R = {0, 2} ∨ R = {0, 3} ∨ R = {0, 4} ∨ R = {1, 2} ∨ R = {1, 3} ∨
        R = {1, 4} ∨ R = {2, 3} ∨ R = {2, 4} ∨ R = {3, 4} := by revert R; decide
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  rcases hP with h | h
  · exact two P h
  · have := three (R := Pᶜ) (by rw [card_compl, h, Fintype.card_fin]) (two _ (by
      rw [card_compl, h, Fintype.card_fin]))
    rwa [compl_compl] at this

end DefectTQFT

end
