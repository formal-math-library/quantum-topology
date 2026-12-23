/-
The sheets of a listed double cover.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.CompressingDisc.Sheets
import Canon.Manifold3.TopologicalHaken.Proofs.CoverTest.CoverSpace
import Canon.Manifold3.TopologicalHaken.Proofs.CoverTest.ListTriangulation
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.Realization

/-!
# The sheets of a listed double cover

The used labels of a listed double cover lie over those of the list, two over each, and the
covering map of the listed cover adds the weights over each label.

## Main results

* `LowDimensionalTopology.Tower.exists_isSheeted`: the sheets and the map.
-/

open Set
open Canon Canon.TetraComplex SmithConjecture.Engine Manifold3
open NormalSurface NormalSurfaces NormalSurfaces.Haken

noncomputable section

namespace LowDimensionalTopology.Tower

variable {d : ℕ × List (List ℕ)} {s : List ℕ}

/-- A label of a lifted member halves to one of the member, in the sheet of the bit from the
head. -/
theorem exists_of_mem_liftMember {i k : ℕ} {l : List ℕ} (h : k ∈ liftMember d s i l) :
    k / 2 ∈ l ∧ (k : ZMod 2) = i + edgeBit (d.1 + 1) s l.headI (k / 2) := by
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 h
  rw [show (2 * u + (i + edgeBit (d.1 + 1) s l.headI u) % 2) / 2 = u by omega]
  refine ⟨hu, ?_⟩
  rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff']
  omega

/-- The lift of a member in the other sheet has the other label over each. -/
theorem mem_liftMember_flip {i k : ℕ} {l : List ℕ} (h : k ∈ liftMember d s i l) :
    2 * (k / 2) + (1 - k % 2) ∈ liftMember d s ((i + 1) % 2) l := by
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 h
  exact List.mem_map.2 ⟨u, hu, by omega⟩

/-- Two labels of a lifted member over one label are one. -/
theorem eq_of_mem_liftMember {i k k' : ℕ} {l : List ℕ} (h : k ∈ liftMember d s i l)
    (h' : k' ∈ liftMember d s i l) (e : k / 2 = k' / 2) : k = k' := by
  obtain ⟨u, -, rfl⟩ := List.mem_map.1 h
  obtain ⟨u', -, rfl⟩ := List.mem_map.1 h'
  obtain rfl : u = u' := by omega
  rfl

/-- **The sheets of a listed cover**, and its covering map in the coordinates of the two
triangulations. -/
theorem exists_isSheeted (hd : IsTetrahedronList d) (hs : isCocycleList d s = true) :
    ∃ (σ : Equiv.Perm (Fin (usedLabels (coverList d s)).length))
      (b : Fin (usedLabels (coverList d s)).length → Fin (usedLabels d).length)
      (sheet : Fin (usedLabels (coverList d s)).length → ZMod 2)
      (c : Fin (usedLabels d).length → Fin (usedLabels d).length → ZMod 2),
      IsSheeted (listTriangulation (coverList d s)).tetraComplex (listTriangulation d).tetraComplex
        σ b sheet c ∧
      (∀ i, (labelAt (b i) : ℕ) = labelAt i / 2) ∧
      ∃ p : tetrahedraSpace (coverList d s) → tetrahedraSpace d, IsCoveringMap p ∧
        ∀ y, ((listTriangulation d).spaceHomeo.symm (p y)).1 =
          sheetSum b ((listTriangulation (coverList d s)).spaceHomeo.symm y).1 := by
  classical
  have hd' := isTetrahedronList_coverList hd s
  have hbase : ∀ i : Fin (usedLabels (coverList d s)).length,
      ∃ j : Fin (usedLabels d).length, (labelAt j : ℕ) = labelAt i / 2 := fun i => by
    obtain ⟨l', hl', hi⟩ := exists_mem_labelAt i
    obtain ⟨l, hl, k, -, rfl⟩ := mem_coverList.1 hl'
    obtain ⟨hu, -⟩ := exists_of_mem_liftMember hi
    obtain ⟨j, hj⟩ := exists_labelAt_eq
      (v := ⟨_, Nat.lt_succ_of_le ((hd l hl).2.2 _ hu).2⟩) hl hu
    exact ⟨j, congrArg Fin.val hj⟩
  have hflip : ∀ i : Fin (usedLabels (coverList d s)).length,
      ∃ j : Fin (usedLabels (coverList d s)).length,
        (labelAt j : ℕ) = 2 * (labelAt i / 2) + (1 - labelAt i % 2) := fun i => by
    obtain ⟨l', hl', hi⟩ := exists_mem_labelAt i
    obtain ⟨l, hl, k, -, rfl⟩ := mem_coverList.1 hl'
    have hl'' : liftMember d s ((k + 1) % 2) l ∈ (coverList d s).2 :=
      mem_coverList.2 ⟨l, hl, _, Nat.mod_lt _ two_pos, rfl⟩
    obtain ⟨j, hj⟩ := exists_labelAt_eq
      (v := ⟨_, Nat.lt_succ_of_le ((hd' _ hl'').2.2 _ (mem_liftMember_flip hi)).2⟩) hl''
        (mem_liftMember_flip hi)
    exact ⟨j, congrArg Fin.val hj⟩
  choose b hb using hbase
  choose fl hfl using hflip
  have hinv : Function.Involutive fl := fun i =>
    strictMono_labelAt.injective (Fin.ext (by rw [hfl, hfl]; omega))
  let σ : Equiv.Perm (Fin (usedLabels (coverList d s)).length) := hinv.toPerm
  have hσ : ∀ i, (labelAt (σ i) : ℕ) = 2 * (labelAt i / 2) + (1 - labelAt i % 2) := hfl
  have hbσ : ∀ i, b (σ i) = b i := fun i =>
    strictMono_labelAt.injective (Fin.ext (by rw [hb, hb, hσ]; omega))
  have hlift : ∀ {q : Finset (Fin (usedLabels (coverList d s)).length)},
      q ∈ (listTriangulation (coverList d s)).tetraComplex.tets →
        ∃ l ∈ d.2, ∃ k < 2, memberNumbers (liftMember d s k l) = q := fun hq => by
    obtain ⟨l', hl', rfl⟩ := (mem_tets_listTriangulation hd').1 hq
    obtain ⟨l, hl, k, hk, rfl⟩ := mem_coverList.1 hl'
    exact ⟨l, hl, k, hk, rfl⟩
  have hmono : ∀ q ∈ (listTriangulation (coverList d s)).tetraComplex.tets, StrictMonoOn b q := by
    intro q hq i hi j hj hij
    obtain ⟨l, hl, k, -, rfl⟩ := hlift hq
    have hk : ∀ {i}, i ∈ memberNumbers (d := coverList d s) (liftMember d s k l) →
        (labelAt i : ℕ) ∈ liftMember d s k l := fun h => (Finset.mem_filter.1 h).2
    have hlt : (labelAt i : ℕ) < labelAt j := strictMono_labelAt hij
    have hne : (labelAt i : ℕ) / 2 ≠ labelAt j / 2 :=
      fun e => hlt.ne (eq_of_mem_liftMember (hk (Finset.mem_coe.1 hi)) (hk (Finset.mem_coe.1 hj)) e)
    refine strictMono_labelAt.lt_iff_lt.1 (Fin.lt_def.2 ?_)
    rw [hb, hb]
    omega
  have himg : ∀ {l : List ℕ} (hl : l ∈ d.2) {k : ℕ}, k < 2 →
      (memberNumbers (d := coverList d s) (liftMember d s k l)).image b = memberNumbers l := by
    intro l hl k hk
    have hl' : liftMember d s k l ∈ (coverList d s).2 := mem_coverList.2 ⟨l, hl, k, hk, rfl⟩
    have hq := (mem_tets_listTriangulation hd').2 ⟨_, hl', rfl⟩
    refine Finset.eq_of_subset_of_card_le (fun j hj => ?_) ?_
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
        hb i ▸ (exists_of_mem_liftMember (Finset.mem_filter.1 hi).2).1⟩
    · rw [Finset.card_image_of_injOn (hmono _ hq).injOn, card_memberNumbers hd hl,
        card_memberNumbers hd' hl']
  have hmap : ∀ q ∈ (listTriangulation (coverList d s)).tetraComplex.tets,
      q.image σ ∈ (listTriangulation (coverList d s)).tetraComplex.tets := by
    intro q hq
    obtain ⟨l, hl, k, hk, rfl⟩ := hlift hq
    have hl' : liftMember d s ((k + 1) % 2) l ∈ (coverList d s).2 :=
      mem_coverList.2 ⟨l, hl, _, Nat.mod_lt _ two_pos, rfl⟩
    refine (mem_tets_listTriangulation hd').2 ⟨_, hl', (Finset.eq_of_subset_of_card_le ?_ ?_).symm⟩
    · intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
        hσ i ▸ mem_liftMember_flip (Finset.mem_filter.1 hi).2⟩
    · rw [Finset.card_image_of_injective _ σ.injective, card_memberNumbers hd' hl',
        card_memberNumbers hd' (mem_coverList.2 ⟨l, hl, k, hk, rfl⟩)]
  have hσmono : ∀ q ∈ (listTriangulation (coverList d s)).tetraComplex.tets,
      StrictMonoOn σ q := fun q hq i hi j hj hij => by
    by_contra hle
    have hσq : ∀ {i}, i ∈ q → σ i ∈ (q.image σ : Finset _) := fun h => Finset.mem_image_of_mem _ h
    have := (hmono _ (hmap q hq)).monotoneOn (hσq (Finset.mem_coe.1 hj)) (hσq (Finset.mem_coe.1 hi))
      (not_lt.1 hle)
    rw [hbσ, hbσ] at this
    exact (hmono q hq hi hj hij).not_ge this
  refine ⟨σ, b, fun i => ((labelAt i : ℕ) : ZMod 2),
    fun u v => bitFun (d.1 + 1) s (labelAt u) (labelAt v),
    ⟨fun i j e e' => strictMono_labelAt.injective (Fin.ext ?_), hbσ, fun i => ?_, ?_,
      fun q hq => ?_, fun t ht => ?_, hmono, ⟨hmap, hσmono⟩⟩, hb, ?_⟩
  · have := congrArg (fun v : Fin (usedLabels d).length => (labelAt v : ℕ)) e
    simp only [hb] at this
    rw [ZMod.natCast_eq_natCast_iff'] at e'
    omega
  · show ((labelAt (σ i) : ℕ) : ZMod 2) = ((labelAt i : ℕ) : ZMod 2) + 1
    rw [hσ]
    generalize (labelAt i : ℕ) = n
    rw [← Nat.cast_succ, ZMod.natCast_eq_natCast_iff']
    omega
  · intro q hq i hi j hj
    obtain ⟨l, hl, k, -, rfl⟩ := hlift hq
    obtain ⟨hiu, hip⟩ := exists_of_mem_liftMember (Finset.mem_filter.1 hi).2
    obtain ⟨hju, hjp⟩ := exists_of_mem_liftMember (Finset.mem_filter.1 hj).2
    obtain ⟨a, m, rfl⟩ := List.exists_cons_of_length_pos
      (show 0 < l.length by rw [(hd l hl).1]; norm_num)
    let u₀ : Fin (d.1 + 1) :=
      ⟨a, Nat.lt_succ_of_le ((hd _ hl).2.2 a List.mem_cons_self).2⟩
    have hu₀ : (u₀ : ℕ) ∈ a :: m := List.mem_cons_self
    rw [← hb] at hiu hju hip hjp
    have h₁ := bitFun_add_of_mem hs hl hiu hu₀ hju
    have h₂ := bitFun_add_of_mem hs hl hu₀ hiu hu₀
    have h₃ := bitFun_add_of_mem hs hl hu₀ hu₀ hu₀
    simp only [bitFun] at h₁ h₂ h₃ ⊢
    rw [hip, hjp, List.headI_cons]
    simp only [u₀] at h₁ h₂ h₃
    generalize ((edgeBit (d.1 + 1) s a (labelAt (b i) : ℕ) : ℕ) : ZMod 2) = p at *
    generalize ((edgeBit (d.1 + 1) s a (labelAt (b j) : ℕ) : ℕ) : ZMod 2) = r at *
    generalize ((edgeBit (d.1 + 1) s (labelAt (b i) : ℕ) a : ℕ) : ZMod 2) = p' at *
    generalize ((edgeBit (d.1 + 1) s a a : ℕ) : ZMod 2) = o at *
    generalize ((edgeBit (d.1 + 1) s (labelAt (b i) : ℕ) (labelAt (b j) : ℕ) : ℕ) : ZMod 2) = e
      at *
    generalize (k : ZMod 2) = k₂
    revert p r p' o e k₂
    decide
  · obtain ⟨l, hl, k, hk, rfl⟩ := hlift hq
    rw [himg hl hk]
    exact (mem_tets_listTriangulation hd).2 ⟨l, hl, rfl⟩
  · obtain ⟨l, hl, rfl⟩ := (mem_tets_listTriangulation hd).1 ht
    exact ⟨_, (mem_tets_listTriangulation hd').2
      ⟨_, mem_coverList.2 ⟨l, hl, 0, two_pos, rfl⟩, rfl⟩, himg hl two_pos⟩
  obtain ⟨p, hp, -, hval⟩ := exists_isCoveringMap_coverList hd hs
  refine ⟨p, hp, fun y => funext fun j => ?_⟩
  have hy := (comp_labelAt_mem y.2).2
  show (p y : Fin (d.1 + 1) → ℝ) (labelAt j) = ∑ i with b i = j, (y : _ → ℝ) (labelAt i)
  have hfib : ({i | b i = j} : Finset (Fin (usedLabels (coverList d s)).length)) =
      ({i | labelAt i = coverLabel d s (labelAt j) 0} : Finset _) ∪
        ({i | labelAt i = coverLabel d s (labelAt j) 1} : Finset _) := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff,
      coverLabel, show (0 : ZMod 2).val = 0 from rfl, show (1 : ZMod 2).val = 1 from rfl]
    rw [← Fin.ext_iff, ← strictMono_labelAt.injective.eq_iff (a := b i), Fin.ext_iff, hb]
    omega
  rw [hval, hfib, Finset.sum_union]
  · conv_lhs => rw [← hy]
    rfl
  · refine Finset.disjoint_filter.2 fun i _ e e' => ?_
    exact zero_ne_one (coverLabel_injective (e.symm.trans e')).2

end LowDimensionalTopology.Tower
