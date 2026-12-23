/-
The parity of the ends from the degenerations of strips to east infinity.
-/
import Canon.Lemmas.BorderedFloer.CountModule.CountedFinite
import Canon.Lemmas.BorderedFloer.EmbeddedCurve.Link

/-!
# The relations from the ends of moduli spaces

If the moduli spaces of index one are finite and those of index two have finitely many ends of
the four kinds, evenly many in all, then the ends summed over all classes are even in number.
The classes are finitely many, and an end determines its class.

## Main results

* `BorderedFloer.endsEven_of_moduli`: the parity of the ends.
* `BorderedFloer.holdsForGenericStructure_isTypeAModule`: type A modules for generic structures.
-/

open scoped Manifold Topology
open Set

noncomputable section

namespace BorderedFloer

open AnalyticBorderedDiagram MatchedAlgebra HeegaardFloer

/-- A set fibred over a finite set is finite, of the sum of the cardinalities of its fibres. -/
theorem ncard_fibred {ι O : Type*} (s : Finset ι) (S : ι → Set O)
    (hfin : ∀ i ∈ s, (S i).Finite) :
    {e : ι × O | e.1 ∈ s ∧ e.2 ∈ S e.1}.Finite ∧
      {e : ι × O | e.1 ∈ s ∧ e.2 ∈ S e.1}.ncard = ∑ i ∈ s, (S i).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    obtain ⟨hf, hn⟩ := ih fun j hj => hfin j (Finset.mem_insert_of_mem hj)
    have hfi := (hfin i (Finset.mem_insert_self i s)).image (Prod.mk i)
    have he : {e : ι × O | e.1 ∈ insert i s ∧ e.2 ∈ S e.1} =
        Prod.mk i '' S i ∪ {e : ι × O | e.1 ∈ s ∧ e.2 ∈ S e.1} := by
      ext ⟨j, o⟩
      simp only [mem_ofPred_eq, Finset.mem_insert, mem_union, mem_image, Prod.mk.injEq]
      grind
    rw [he]
    refine ⟨hfi.union hf, ?_⟩
    rw [ncard_union_eq ?_ hfi hf, hn, Finset.sum_insert hi,
      ncard_image_of_injective _ (fun a b h => congrArg Prod.snd h)]
    rw [disjoint_left]
    rintro _ ⟨o, -, rfl⟩ ⟨h, -⟩
    exact hi h

/-- A finite set is made of the fibres of a map to a finite set. -/
theorem ncard_eq_sum_fibres {δ κ : Type*} {D : Set δ} (hD : D.Finite) (φ : δ → κ) (K : Finset κ)
    (hφ : ∀ d ∈ D, φ d ∈ K) : D.ncard = ∑ c ∈ K, {d ∈ D | φ d = c}.ncard := by
  classical
  rw [ncard_eq_toFinset_card D hD,
    Finset.card_eq_sum_card_fiberwise fun d hd => hφ d (hD.mem_toFinset.1 hd)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← ncard_coe_finset]
  congr 1
  ext d
  simp

/-- Three finite sets over one index have an even sum if the sums of their fibres are even. -/
theorem even_of_fibres {α β γ κ : Type*} {A : Set α} {B : Set β} {C : Set γ} (hA : A.Finite)
    (hB : B.Finite) (hC : C.Finite) (f : α → κ) (g : β → κ) (h : γ → κ)
    (heven : ∀ c ∈ f '' A ∪ g '' B ∪ h '' C,
      Even ({a ∈ A | f a = c}.ncard + {b ∈ B | g b = c}.ncard + {d ∈ C | h d = c}.ncard)) :
    Even (A.ncard + B.ncard + C.ncard) := by
  classical
  set K := (((hA.image f).union (hB.image g)).union (hC.image h)).toFinset
  rw [ncard_eq_sum_fibres hA f K (fun a ha => by simpa [K] using .inl (.inl ⟨a, ha, rfl⟩)),
    ncard_eq_sum_fibres hB g K (fun a ha => by simpa [K] using .inl (.inr ⟨a, ha, rfl⟩)),
    ncard_eq_sum_fibres hC h K (fun a ha => by simpa [K] using .inr ⟨a, ha, rfl⟩),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.even_sum _ fun c hc => heven c (by simpa [K] using hc)

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface}

/-- The index after changing one level for a set of the same multiplicities. -/
theorem embeddedIndex_set {x y : H.Generator} {n : H.Surface → ℤ}
    {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} (hup : ∀ ρ ∈ ρs, ∀ c ∈ ρ, c.1 < c.2)
    {l : ℕ} (hl : l < ρs.length) {τ : Finset (Fin (4 * k) × Fin (4 * k))}
    (hτ : ∀ c ∈ τ, c.1 < c.2) (hm : ChordIota.mult τ = ChordIota.mult ρs[l]) :
    H.embeddedIndex x y n (ρs.set l τ) =
      H.embeddedIndex x y n ρs + ((twiceIota τ : ℚ) - twiceIota ρs[l]) / 2 := by
  have h0 : ρs = ρs.take l ++ ρs[l] :: ρs.drop (l + 1) := by
    rw [← List.drop_eq_getElem_cons hl, List.take_append_drop]
  have h1 : ρs.set l τ = ρs.take l ++ τ :: ρs.drop (l + 1) := by
    rw [List.set_eq_take_append_cons_drop, if_pos hl]
  have h := ChordIota.twiceIotaSequence_replace (l := ρs.take l) (r := ρs.drop (l + 1))
    (fun σ hσ => hup σ (List.mem_of_mem_drop hσ)) (hup _ (List.getElem_mem hl)) hτ hm
  rw [← h0, ← h1] at h
  have h' := congrArg (fun z : ℤ => (z : ℚ)) h
  simp only [embeddedIndex, List.length_set]
  push_cast at h'
  linarith

/-- The index after replacing two levels by a set of their total multiplicities. -/
theorem embeddedIndex_collide {x y : H.Generator} {n : H.Surface → ℤ}
    {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} (hup : ∀ ρ ∈ ρs, ∀ c ∈ ρ, c.1 < c.2)
    {l : ℕ} (hl : l + 1 < ρs.length) {τ : Finset (Fin (4 * k) × Fin (4 * k))}
    (hτ : ∀ c ∈ τ, c.1 < c.2)
    (hm : ChordIota.mult τ = ChordIota.mult (ρs[l]'(by omega)) + ChordIota.mult ρs[l + 1]) :
    H.embeddedIndex x y n (ρs.take l ++ τ :: ρs.drop (l + 2)) =
      H.embeddedIndex x y n ρs - 1 + ((twiceIota τ : ℚ) - twiceIota (ρs[l]'(by omega)) -
        twiceIota ρs[l + 1] - twiceLink (ρs[l]'(by omega)) ρs[l + 1]) / 2 := by
  have h0 : ρs = ρs.take l ++ ρs[l]'(by omega) :: ρs[l + 1] :: ρs.drop (l + 2) := by
    rw [← List.drop_eq_getElem_cons hl, ← List.drop_eq_getElem_cons (by omega : l < ρs.length),
      List.take_append_drop]
  have h := ChordIota.twiceIotaSequence_collide (l := ρs.take l) (r := ρs.drop (l + 2))
    (fun σ hσ => hup σ (List.mem_of_mem_drop hσ)) (hup _ (List.getElem_mem _))
    (hup _ (List.getElem_mem hl)) hτ hm
  rw [← h0] at h
  have hlen : (ρs.take l ++ τ :: ρs.drop (l + 2)).length + 1 = ρs.length := by
    simp only [List.length_append, List.length_cons, List.length_take, List.length_drop]
    omega
  have h' := congrArg (fun z : ℤ => (z : ℚ)) h
  have hlen' := congrArg (fun z : ℕ => (z : ℚ)) hlen
  simp only [embeddedIndex]
  push_cast at h' hlen'
  linarith

variable {V : Set H.Surface} (hadm : H.IsProvinciallyAdmissible) (hV : V ∈ 𝓝 H.puncture)
  (hJ : J ∈ H.structuresSplitOver V)
  (h : ∀ (x y : {a : Set H.Surface // H.IsGenerator a}) (n : H.Surface → ℤ)
    (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))),
    (∀ ρ ∈ ρs, ρ.Nonempty) → IsStronglyBoundaryMonotone Z (H.occupied x) ρs →
      (H.embeddedIndex x y n ρs = 1 → (H.imageModuliSpace J x y n ρs).Finite) ∧
      (H.embeddedIndex x y n ρs = 2 →
        ((H.imageStoryEnds J x y n ρs).Finite ∧ (H.imageJoinEnds J x y n ρs).Finite ∧
          (H.imageShuffleEnds J x y n ρs).Finite ∧ (H.imageCollisionEnds J x y n ρs).Finite) ∧
        Even ((H.imageStoryEnds J x y n ρs).ncard + (H.imageJoinEnds J x y n ρs).ncard +
          (H.imageShuffleEnds J x y n ρs).ncard + (H.imageCollisionEnds J x y n ρs).ncard)))
include hadm hV hJ h

open Classical in
/-- **The ends are even in number.** -/
theorem endsEven_of_moduli [Fintype H.Generator] : EndsEven H (J : H.StructureFamily) := by
  intro x z ρs hne hc
  have hspec := fun m (hm : m < ρs.length) => levelSpec_of_hasSection (hc.hasSection m hm)
  have hup : ∀ ρ ∈ ρs, ∀ c ∈ ρ, c.1 < c.2 := fun ρ hρ => by
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hρ
    exact (hspec m hm).1
  have hinj₁ : ∀ m (hm : m < ρs.length), InjOn Prod.fst (ρs[m] : Set (Fin (4 * k) × Fin (4 * k))) :=
    fun m hm c hc d hd e => (hspec m hm).2.1 hc hd (congrArg Z.matching e)
  have hinj₂ : ∀ m (hm : m < ρs.length), InjOn Prod.snd (ρs[m] : Set (Fin (4 * k) × Fin (4 * k))) :=
    fun m hm c hc d hd e => (hspec m hm).2.2.1 hc hd (congrArg Z.matching e)
  have hmono := isStronglyBoundaryMonotone_of_isChordChain hc
  let c : H.Generator → H.Generator → List (Finset (Fin (4 * k) × Fin (4 * k))) →
      Set (Set (Set (H.Surface × ℂ))) :=
    fun a b r => {O | ∃ n, H.embeddedIndex a b n r = 1 ∧ O ∈ H.imageModuliSpace J a b n r}
  have hcount : ∀ a b r, H.curveCount (J : H.StructureFamily) a b r = ((c a b r).ncard : ZMod 2) :=
    fun _ _ _ => curveCount_eq_imageCount ⟨V, hV, hJ⟩ _ _ _
  have hcfin : ∀ a b r, (c a b r).Finite :=
    finite_counted hadm hV hJ fun x y n ρs hne hm => (h x y n ρs hne hm).1
  let cl : H.Generator → H.Generator → List (Finset (Fin (4 * k) × Fin (4 * k))) →
      Set (Set (H.Surface × ℂ)) → H.Surface → ℤ :=
    fun a b r O => if hO : O ∈ c a b r then hO.choose else 0
  have hcl : ∀ {a b r O}, O ∈ c a b r →
      H.embeddedIndex a b (cl a b r O) r = 1 ∧ O ∈ H.imageModuliSpace J a b (cl a b r O) r ∧
        ∀ p ∉ H.alphaSet ∪ H.betaSet,
          ∀ q ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ p,
            cl a b r O q = cl a b r O p := fun {a b r O} hO => by
    obtain ⟨h₁, h₂⟩ := hO.choose_spec
    simp only [cl, dif_pos hO]
    refine ⟨h₁, h₂, ?_⟩
    obtain ⟨C, ⟨X, _, _, Pm, Pp, E, u, v, -, hd, -⟩, -⟩ := h₂
    exact hd.1
  let res : (H.Surface → ℤ) → ↥((H.alphaSet ∪ H.betaSet)ᶜ) → ℤ := fun n p => n p
  have hres : ∀ {n n'}, res n = res n' ↔ EqOn n n' (H.alphaSet ∪ H.betaSet)ᶜ := fun {n n'} =>
    ⟨fun e p hp => congrFun e ⟨p, hp⟩, fun e => funext fun p => e p.2⟩
  have huniq : ∀ {a b r O n}, O ∈ c a b r → O ∈ H.imageModuliSpace J a b n r →
      res (cl a b r O) = res n := fun hO hn => hres.2 (eqOn_of_mem_moduliSpace (hcl hO).2.1 hn)
  -- two stories
  let sA : Finset (H.Generator × ℕ) := Finset.univ ×ˢ Finset.range (ρs.length + 1)
  let SA : H.Generator × ℕ → Set (Set (Set (H.Surface × ℂ)) × Set (Set (H.Surface × ℂ))) :=
    fun i => c x i.1 (ρs.take i.2) ×ˢ c i.1 z (ρs.drop i.2)
  obtain ⟨hAfin, hAcard⟩ := ncard_fibred sA SA fun i _ => (hcfin _ _ _).prod (hcfin _ _ _)
  set A := {e : (H.Generator × ℕ) × _ | e.1 ∈ sA ∧ e.2 ∈ SA e.1}
  -- resolved levels
  let sB : Finset ((_ : Fin ρs.length) × Finset (Fin (4 * k) × Fin (4 * k))) :=
    Finset.univ.sigma fun l => Finset.univ.filter fun τ =>
      IsResolution ρs[(l : ℕ)] τ ∧ twiceIota τ = twiceIota ρs[(l : ℕ)] - 2
  obtain ⟨hBfin, hBcard⟩ := ncard_fibred sB (fun i => c x z (ρs.set i.1 i.2))
    fun i _ => hcfin _ _ _
  set B := {e : ((_ : Fin ρs.length) × Finset (Fin (4 * k) × Fin (4 * k))) × _ |
    e.1 ∈ sB ∧ e.2 ∈ c x z (ρs.set e.1.1 e.1.2)}
  -- collided levels
  let sC : Finset ((_ : Fin (ρs.length - 1)) × Finset (Fin (4 * k) × Fin (4 * k))) :=
    Finset.univ.sigma fun l => Finset.univ.filter fun τ =>
      IsCollision (ρs[(l : ℕ)]'(by omega)) (ρs[(l : ℕ) + 1]'(by omega)) τ ∧
        twiceIota τ = twiceIota (ρs[(l : ℕ)]'(by omega)) +
          twiceIota (ρs[(l : ℕ) + 1]'(by omega)) +
          twiceLink (ρs[(l : ℕ)]'(by omega)) (ρs[(l : ℕ) + 1]'(by omega))
  obtain ⟨hCfin, hCcard⟩ := ncard_fibred sC
    (fun i => c x z (ρs.take i.1 ++ i.2 :: ρs.drop ((i.1 : ℕ) + 2))) fun i _ => hcfin _ _ _
  set C := {e : ((_ : Fin (ρs.length - 1)) × Finset (Fin (4 * k) × Fin (4 * k))) × _ |
    e.1 ∈ sC ∧ e.2 ∈ c x z (ρs.take e.1.1 ++ e.1.2 :: ρs.drop ((e.1.1 : ℕ) + 2))}
  suffices key : Even (A.ncard + B.ncard + C.ncard) by
    have h2 := (ZMod.natCast_eq_zero_iff_even).2 key
    simp only [Nat.cast_add, hAcard, hBcard, hCcard, Nat.cast_sum, sA, sB, sC, SA,
      Finset.sum_product, Finset.sum_sigma, ncard_prod, Nat.cast_mul, ← hcount] at h2
    exact h2
  -- facts on the levels
  have hres' : ∀ (l : Fin ρs.length) τ, IsResolution ρs[(l : ℕ)] τ →
      ChordIota.mult τ = ChordIota.mult ρs[(l : ℕ)] ∧ ∀ c ∈ τ, c.1 < c.2 := fun l τ hr =>
    mult_of_isWeak (hup _ (List.getElem_mem _))
      ((isResolution_iff_isWeak (hup _ (List.getElem_mem _)) (hinj₁ l l.2) (hinj₂ l l.2)).1 hr)
  have hcol' : ∀ (l : ℕ) (hl : l + 1 < ρs.length),
      ((joinChordSets (ρs[l]'(by omega)) ρs[l + 1]).card +
          (composablePairs (ρs[l]'(by omega)) ρs[l + 1]).card =
        (ρs[l]'(by omega)).card + (ρs[l + 1]).card ↔
        IsCollision (ρs[l]'(by omega)) ρs[l + 1]
          (joinChordSets (ρs[l]'(by omega)) ρs[l + 1])) ∧
      ∀ τ, IsCollision (ρs[l]'(by omega)) ρs[l + 1] τ →
        τ = joinChordSets (ρs[l]'(by omega)) ρs[l + 1] ∧
        ChordIota.mult τ =
          ChordIota.mult (ρs[l]'(by omega)) + ChordIota.mult ρs[l + 1] ∧
        ∀ c ∈ τ, c.1 < c.2 := fun l hl => by
    refine ⟨(card_joinChordSets_eq_iff (hinj₁ l _) (hinj₂ l _) (hinj₁ _ hl)
      (hinj₂ _ hl)).trans ⟨fun hd => ⟨hd, joinChordSets_eq _ _⟩, And.left⟩, fun τ hτ => ?_⟩
    obtain ⟨hd, rfl⟩ := hτ
    rw [← joinChordSets_eq]
    exact ⟨rfl, mult_joinChordSets (hinj₁ l _) (hinj₂ l _) (hinj₁ _ hl) (hinj₂ _ hl)
      (hup _ (List.getElem_mem _)) (hup _ (List.getElem_mem _)) hd⟩
  refine even_of_fibres hAfin hBfin hCfin
    (fun e => res (cl x e.1.1 (ρs.take e.1.2) e.2.1 + cl e.1.1 z (ρs.drop e.1.2) e.2.2))
    (fun e => res (cl x z (ρs.set e.1.1 e.1.2) e.2))
    (fun e => res (cl x z (ρs.take e.1.1 ++ e.1.2 :: ρs.drop ((e.1.1 : ℕ) + 2)) e.2))
    fun κ hκ => ?_
  obtain ⟨n, hn, rfl, hindex⟩ : ∃ n : H.Surface → ℤ,
      (∀ p ∉ H.alphaSet ∪ H.betaSet,
        ∀ q ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ p, n q = n p) ∧
        res n = κ ∧ H.embeddedIndex x z n ρs = 2 := by
    rcases hκ with (⟨e, ⟨hi, hO⟩, rfl⟩ | ⟨e, ⟨hi, hO⟩, rfl⟩) | ⟨e, ⟨hi, hO⟩, rfl⟩
    · obtain ⟨i₁, m₁, d₁⟩ := hcl hO.1
      obtain ⟨i₂, m₂, d₂⟩ := hcl hO.2
      obtain ⟨C₁, hC₁, -⟩ := m₁
      obtain ⟨C₂, hC₂, -⟩ := m₂
      refine ⟨_, fun p hp q hq => ?_, rfl, ?_⟩
      · simp [d₁ p hp q hq, d₂ p hp q hq]
      · have he := embeddedIndex_add hV hJ hC₁ hC₂
        rw [List.take_append_drop, i₁, i₂] at he
        rw [he]
        norm_num
    · obtain ⟨i, -, d⟩ := hcl hO
      refine ⟨_, d, rfl, ?_⟩
      simp only [sB, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [embeddedIndex_set hup e.1.1.2 (hres' _ _ hi.1).2 (hres' _ _ hi.1).1, hi.2] at i
      push_cast at i
      linarith
    · obtain ⟨i, -, d⟩ := hcl hO
      refine ⟨_, d, rfl, ?_⟩
      simp only [sC, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      obtain ⟨-, hm, hu⟩ := (hcol' e.1.1 (by omega)).2 _ hi.1
      rw [embeddedIndex_collide hup (by omega) hu hm, hi.2] at i
      push_cast at i
      linarith
  obtain ⟨⟨f₁, f₂, f₃, f₄⟩, heven⟩ := (h x z n ρs hne hmono).2 hindex
  have eA : {e ∈ A | res (cl x e.1.1 (ρs.take e.1.2) e.2.1 + cl e.1.1 z (ρs.drop e.1.2) e.2.2) =
      res n}.ncard = (H.imageStoryEnds J x z n ρs).ncard := by
    refine ncard_congr (fun e _ => (e.1.1, e.1.2, e.2.1, e.2.2)) ?_ ?_ ?_
    · rintro ⟨⟨y, j⟩, O₁, O₂⟩ ⟨⟨hi, hO₁, hO₂⟩, he⟩
      simp only [sA, Finset.mem_product, Finset.mem_range, Finset.mem_univ, true_and] at hi
      exact ⟨by simpa using (by omega : j ≤ ρs.length), cl x y (ρs.take j) O₁,
        cl y z (ρs.drop j) O₂, fun p hp => hres.1 he hp, (hcl hO₁).1, (hcl hO₂).1,
        (hcl hO₁).2.1, (hcl hO₂).2.1⟩
    · rintro ⟨⟨y, j⟩, O₁, O₂⟩ ⟨⟨y', j'⟩, O₁', O₂'⟩ - - he
      simp only [Prod.ext_iff] at he ⊢
      tauto
    · rintro ⟨y, j, O₁, O₂⟩ ⟨hj, n₁, n₂, hsum, i₁, i₂, m₁, m₂⟩
      have hO₁ : O₁ ∈ c x y (ρs.take j) := ⟨n₁, i₁, m₁⟩
      have hO₂ : O₂ ∈ c y z (ρs.drop j) := ⟨n₂, i₂, m₂⟩
      refine ⟨((y, j), O₁, O₂), ⟨⟨?_, hO₁, hO₂⟩, hres.2 fun p hp => ?_⟩, rfl⟩
      · exact Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 (Nat.lt_succ_of_le hj)⟩
      · show cl x y _ O₁ p + cl y z _ O₂ p = n p
        rw [hres.1 (huniq hO₁ m₁) hp, hres.1 (huniq hO₂ m₂) hp, hsum p hp]
  have eB : {e ∈ B | res (cl x z (ρs.set e.1.1 e.1.2) e.2) = res n}.ncard =
      (H.imageJoinEnds J x z n ρs).ncard + (H.imageShuffleEnds J x z n ρs).ncard := by
    rw [← ncard_union_eq ?_ f₂ f₃]
    swap
    · rw [disjoint_left]
      rintro e ⟨hl, hs, -⟩ ⟨_, hs', -⟩
      exact not_isWeakShuffle_of_isWeakSplitting hs hs'
    refine ncard_congr (fun e _ => ((e.1.1 : ℕ), e.1.2, e.2)) ?_ ?_ ?_
    · rintro ⟨⟨l, τ⟩, O⟩ ⟨⟨hi, hO⟩, he⟩
      simp only [sB, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hm := moduliSpace_congr hn (hres.1 he) (hcl hO).2.1
      have hi' : H.embeddedIndex x z n (ρs.set l τ) = 1 :=
        (embeddedIndex_congr (hres.1 he)).symm.trans (hcl hO).1
      exact ((isResolution_iff_isWeak (hup _ (List.getElem_mem _)) (hinj₁ l l.2)
        (hinj₂ l l.2)).1 hi.1).imp (fun hw => ⟨l.2, hw, hi', hm⟩) fun hw => ⟨l.2, hw, hi', hm⟩
    · rintro ⟨⟨l, τ⟩, O⟩ ⟨⟨l', τ'⟩, O'⟩ - - he
      simp only [Prod.mk.injEq] at he
      obtain ⟨hl, rfl, rfl⟩ := he
      obtain rfl : l = l' := Fin.ext hl
      rfl
    · intro e he
      obtain ⟨hl, hr, hi', hm⟩ : ∃ hl : e.1 < ρs.length, IsResolution ρs[e.1] e.2.1 ∧
          H.embeddedIndex x z n (ρs.set e.1 e.2.1) = 1 ∧
            e.2.2 ∈ H.imageModuliSpace J x z n (ρs.set e.1 e.2.1) := by
        rcases he with ⟨hl, hw, hi', hm⟩ | ⟨hl, hw, hi', hm⟩
        exacts [⟨hl, (isResolution_iff_isWeak (hup _ (List.getElem_mem _)) (hinj₁ _ hl)
          (hinj₂ _ hl)).2 (.inl hw), hi', hm⟩, ⟨hl, (isResolution_iff_isWeak
            (hup _ (List.getElem_mem _)) (hinj₁ _ hl) (hinj₂ _ hl)).2 (.inr hw), hi', hm⟩]
      have hO : e.2.2 ∈ c x z (ρs.set e.1 e.2.1) := ⟨n, hi', hm⟩
      refine ⟨(⟨⟨e.1, hl⟩, e.2.1⟩, e.2.2), ⟨⟨?_, hO⟩, huniq hO hm⟩, rfl⟩
      simp only [sB, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hr, ?_⟩
      obtain ⟨hmu, hu⟩ := hres' ⟨e.1, hl⟩ _ hr
      rw [embeddedIndex_set hup hl hu hmu, hindex] at hi'
      exact_mod_cast (by linarith : (twiceIota e.2.1 : ℚ) = twiceIota ρs[e.1] - 2)
  have eC : {e ∈ C | res (cl x z (ρs.take e.1.1 ++ e.1.2 :: ρs.drop ((e.1.1 : ℕ) + 2)) e.2) =
      res n}.ncard = (H.imageCollisionEnds J x z n ρs).ncard := by
    refine ncard_congr (fun e _ => ((e.1.1 : ℕ), e.2)) ?_ ?_ ?_
    · rintro ⟨⟨l, τ⟩, O⟩ ⟨⟨hi, hO⟩, he⟩
      simp only [sC, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hl : (l : ℕ) + 1 < ρs.length := by omega
      obtain ⟨rfl, -, -⟩ := (hcol' l hl).2 τ hi.1
      exact ⟨hl, (hcol' l hl).1.2 hi.1, (embeddedIndex_congr (hres.1 he)).symm.trans (hcl hO).1,
        moduliSpace_congr hn (hres.1 he) (hcl hO).2.1⟩
    · rintro ⟨⟨l, τ⟩, O⟩ ⟨⟨l', τ'⟩, O'⟩ ⟨⟨hi, -⟩, -⟩ ⟨⟨hi', -⟩, -⟩ he
      simp only [Prod.mk.injEq] at he
      obtain ⟨hl, rfl⟩ := he
      obtain rfl : l = l' := Fin.ext hl
      simp only [sC, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
      have hl' : (l : ℕ) + 1 < ρs.length := by omega
      rw [((hcol' l hl').2 τ hi.1).1, ((hcol' l hl').2 τ' hi'.1).1]
    · rintro ⟨l, O⟩ ⟨hl, hcard, hi', hm⟩
      have hcl' := (hcol' l hl).1.1 hcard
      obtain ⟨-, hmu, hu⟩ := (hcol' l hl).2 _ hcl'
      have hO : O ∈ c x z (ρs.take l ++ joinChordSets (ρs[l]'(by omega)) ρs[l + 1] ::
          ρs.drop (l + 2)) := ⟨n, hi', hm⟩
      refine ⟨(⟨⟨l, by omega⟩, joinChordSets (ρs[l]'(by omega)) ρs[l + 1]⟩, O),
        ⟨⟨?_, hO⟩, huniq hO hm⟩, rfl⟩
      simp only [sC, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hcl', ?_⟩
      replace hi' : H.embeddedIndex x z n _ = 1 := hi'
      rw [embeddedIndex_collide hup hl hu hmu, hindex] at hi'
      exact_mod_cast (by linarith : (twiceIota (joinChordSets ρs[l] ρs[l + 1]) : ℚ) =
        twiceIota ρs[l] + twiceIota ρs[l + 1] +
          twiceLink ρs[l] ρs[l + 1])
  rw [eA, eB, eC, ← add_assoc]
  exact heven

omit hadm hV hJ h in
/-- **Clause two of the invariance theorem from the degenerations theorem**: on a provincially
admissible diagram whose moduli spaces have the stated finiteness and parity for a generic
structure, the counts of a generic structure form a type A module. -/
theorem holdsForGenericStructure_isTypeAModule (hadm : H.IsProvinciallyAdmissible)
    (h : H.HoldsForGenericStructure fun J : H.StructureFamily =>
      ∀ (x y : {a : Set H.Surface // H.IsGenerator a}) (n : H.Surface → ℤ)
      (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))),
      (∀ ρ ∈ ρs, ρ.Nonempty) → IsStronglyBoundaryMonotone Z (H.occupied x) ρs →
        (H.embeddedIndex x y n ρs = 1 → (H.imageModuliSpace J x y n ρs).Finite) ∧
        (H.embeddedIndex x y n ρs = 2 →
          ((H.imageStoryEnds J x y n ρs).Finite ∧ (H.imageJoinEnds J x y n ρs).Finite ∧
            (H.imageShuffleEnds J x y n ρs).Finite ∧ (H.imageCollisionEnds J x y n ρs).Finite) ∧
          Even ((H.imageStoryEnds J x y n ρs).ncard + (H.imageJoinEnds J x y n ρs).ncard +
            (H.imageShuffleEnds J x y n ρs).ncard + (H.imageCollisionEnds J x y n ρs).ncard))) :
    H.HoldsForGenericStructure fun J : H.StructureFamily =>
      ∃ M : AInfinityModule (borderedDGA Z), H.IsTypeAModule J M := by
  intro V hVo hp hVc
  obtain ⟨G, hG, hGd, hGP⟩ := h V hVo hp hVc
  have := finite_generators (H := H)
  have := Fintype.ofFinite H.Generator
  exact ⟨G, hG, hGd, fun J hJ => exists_isTypeAModule_of_endsEven hVo hp J.2
    (endsEven_of_moduli hadm (hVo.mem_nhds hp) J.2 (hGP J hJ))⟩

end BorderedFloer
