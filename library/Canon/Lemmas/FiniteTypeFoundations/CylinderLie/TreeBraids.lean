/-
Classes of conjugated and grown tree braids.
-/
import Canon.Lemmas.Braid.PureInclusion
import Canon.Lemmas.Braid.Combing.Generation
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.BraidNaturality
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.ChordCabling
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.ChordMonomials

/-!
# Classes of conjugated and grown tree braids

Conjugating a deep pure braid by any braid permutes the strands of its class, and straight
strands rename them. Growing a tree at the strand `i` by a commutator with the clasp of `i` and a
new last strand gives a tree. So elements of trees are kept by these operations.

## Main definitions

* `ChordRoot.treeElements`: the elements of trees with `k` vertices on some of the strands.

## Main results

* `ChordRoot.exists_tree_fromRoot_eq`: a tree for a bracketing of all other strands.
* `DeepBraid.infinitesimalClass_conjNormal`: classes of conjugates.
* `DeepBraid.infinitesimalClass_conjNormal_mem_treeElements`,
  `DeepBraid.infinitesimalClass_inclLE_mem_treeElements`: trees are kept.
* `DeepBraid.commutator_mem_treeElements`: a grown tree.
-/

open scoped commutatorElement

noncomputable section

namespace FiniteTypeFoundations.ChordRoot

open ChordDiagram ChordDiagram.DrinfeldKohnoLieAlgebra

variable {R : Type*} [CommRing R] {m n k : ℕ}

/-- The elements of the trees with `k` vertices whose legs lie on distinct strands. -/
def treeElements (R : Type*) [CommRing R] (m k : ℕ) : Set (DrinfeldKohnoLieAlgebra R m) :=
  {y | ∃ (D : Jacobi.Diagram (Fin k) (Fin (k + 2))) (s : Fin (k + 2) → Fin m) (i : Fin (k + 2)),
    D.Connected ∧ ¬ D.HasCycle ∧ Function.Injective s ∧
      y = fromRoot (genFamily R) (s i) (D.word R s (Sum.inr i))}

/-- Renaming the strands by an injection keeps elements of trees. -/
theorem rename_mem_treeElements {f : Fin m → Fin n} (hf : Function.Injective f)
    {φ : DrinfeldKohnoLieAlgebra R m →ₗ⁅R⁆ DrinfeldKohnoLieAlgebra R n}
    (hφ : ∀ (v : Fin m) (K : FreeLieAlgebra R (Fin m)), φ (fromRoot (genFamily R) v K) =
      fromRoot (genFamily R) (f v) (FreeLieAlgebra.lift R (fun p => FreeLieAlgebra.of R (f p)) K))
    {y : DrinfeldKohnoLieAlgebra R m} (hy : y ∈ treeElements R m k) :
    φ y ∈ treeElements R n k := by
  obtain ⟨D, s, i, hc, hD, hs, rfl⟩ := hy
  exact ⟨D, f ∘ s, i, hc, hD, hf.comp hs, by rw [hφ, word_comp_eq_lift]; rfl⟩

/-- The element of a tree with one leg on each strand is read from each strand as a bracketing
of the others. -/
theorem exists_bracketing_of_tree {D : Jacobi.Diagram (Fin k) (Fin (k + 2))}
    (hc : D.Connected) (hD : ¬ D.HasCycle) {s : Fin (k + 2) → Fin (k + 2)}
    (hs : Function.Injective s) (i : Fin (k + 2)) (v : Fin (k + 2)) :
    ∃ K : FreeLieAlgebra R (Fin (k + 2)), Bracketing (Finset.univ.erase v) K ∧
      fromRoot (genFamily R) (s i) (D.word R s (Sum.inr i)) = fromRoot (genFamily R) v K := by
  classical
  obtain ⟨l, rfl⟩ := (Finite.injective_iff_surjective.mp hs) v
  have hr := Jacobi.Diagram.reads_card hD (Sum.inr l : Jacobi.HalfEdge (Fin k) (Fin (k + 2)))
  obtain ⟨-, hb⟩ := bracketing_word (R := R) hc hD hs _ _ hr
  have hl := Jacobi.Diagram.notMem_leaves_inr hD
    (Fintype.card (Jacobi.HalfEdge (Fin k) (Fin (k + 2)))) l
  refine ⟨_, ?_, lift_word_eq_lift_word isInfinitesimalBraid_genFamily hc hD hs i l⟩
  rw [Jacobi.Diagram.word]
  convert hb using 1
  ext p
  obtain ⟨x, rfl⟩ := (Finite.injective_iff_surjective.mp hs) p
  rw [Multiset.mem_toFinset, Multiset.mem_map_of_injective hs]
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, hs.eq_iff]
  constructor
  · intro hne
    have h := Jacobi.Diagram.edgeLeaves_eq_univ hc hD
      (Sum.inr l : Jacobi.HalfEdge (Fin k) (Fin (k + 2)))
    have hmem : x ∈ D.edgeLeaves (Sum.inr l) := h ▸ Finset.mem_univ x
    rw [Jacobi.Diagram.edgeLeaves, Multiset.mem_add,
      Jacobi.Diagram.card_halfEdge_eq_succ (Sum.inr l : Jacobi.HalfEdge (Fin k) (Fin (k + 2))),
      Jacobi.Diagram.leaves_succ_of_inr D _ (D.pair_pair (Sum.inr l)),
      Multiset.mem_singleton, or_iff_left hne] at hmem
    rwa [Jacobi.Diagram.card_halfEdge_eq_succ
      (Sum.inr l : Jacobi.HalfEdge (Fin k) (Fin (k + 2)))]
  · exact fun hx e => hl (e ▸ hx)

open Jacobi Jacobi.Diagram in
/-- A bracketing of all strands but one, read from that one, is the element of a tree with `k`
vertices. -/
theorem exists_tree_fromRoot_eq {R : Type*} [CommRing R] (j : Fin (k + 2))
    {K : FreeLieAlgebra R (Fin (k + 2))} (hK : Bracketing (Finset.univ.erase j) K) :
    ∃ D : Jacobi.Diagram (Fin k) (Fin (k + 2)), D.Connected ∧ ¬ D.HasCycle ∧
      fromRoot (genFamily R) j K = fromRoot (genFamily R) j (D.word R id (Sum.inr j)) := by
  obtain ⟨E, l, hE, hl, hinj, hrange, hw⟩ := exists_tree_word_eq hK (Finset.notMem_erase j _)
  rw [Finset.insert_erase (Finset.mem_univ j), Finset.coe_univ] at hrange
  let eL : E.L ≃ Fin (k + 2) := Equiv.ofBijective E.site ⟨hinj, Set.range_eq_univ.mp hrange⟩
  have hV : Fintype.card E.V = k := by
    have := card_add_two_eq_card hE.1 hE.2
    rw [Fintype.card_congr eL, Fintype.card_fin] at this
    omega
  let eV : E.V ≃ Fin k := (Fintype.equivFin _).trans (finCongr hV)
  refine ⟨E.graph.map (isoEquiv eV eL), hE.1.map_isoEquiv _ _,
    fun h => hE.2 ((hasCycle_map_isoEquiv_iff E.graph _ _).mp h), ?_⟩
  rw [← hw, word, word, show Fintype.card (HalfEdge E.V E.L) =
    Fintype.card (HalfEdge (Fin k) (Fin (k + 2))) from Fintype.card_congr (isoEquiv eV eL)]
  refine congrArg _ ?_
  rw [show j = eL l from hl.symm]
  exact (lieWord_map_isoEquiv R E.graph eV eL E.site id (fun _ => rfl) _ (Sum.inr l)).symm

end FiniteTypeFoundations.ChordRoot

namespace FiniteTypeFoundations.DeepBraid

open ChordDiagram ChordDiagram.DrinfeldKohnoLieAlgebra ChordRoot Braid

variable {F : Type*} [Field F] [CharZero F] {m n k a : ℕ}

/-- **Conjugation by a braid permutes the strands of a class.** -/
theorem infinitesimalClass_conjNormal (β : BraidGroup n)
    (φ : DrinfeldKohnoLieAlgebra F n →ₗ⁅F⁆ DrinfeldKohnoLieAlgebra F n)
    (hφ : ∀ p q, φ (genFamily F p q) =
      genFamily F (BraidGroup.toPerm n β p) (BraidGroup.toPerm n β q))
    {g : ↥(PureBraidGroup n)} (hg : g ∈ pureLCS n a) :
    infinitesimalClass F a (MulAut.conjNormal β g) = φ (infinitesimalClass F a g) := by
  refine infinitesimalClass_map (MulAut.conjNormal β).toMonoidHom φ (fun s t hst => ?_) a g hg
  obtain ⟨q, hq, e⟩ := Combing.exists_conj_A β s t
  have hne : BraidGroup.toPerm n β s ≠ BraidGroup.toPerm n β t :=
    fun h => hst.ne ((BraidGroup.toPerm n β).injective h)
  have h : MulAut.conjNormal β (pureA s t) =
      ⟨q, hq⟩ * pureA (BraidGroup.toPerm n β s) (BraidGroup.toPerm n β t) *
        (⟨q, hq⟩ : ↥(PureBraidGroup n))⁻¹ :=
    Subtype.ext ((MulAut.conjNormal_apply β (pureA s t)).trans e)
  rw [MulEquiv.coe_toMonoidHom, h, infinitesimalClass_conj (Subgroup.mem_top _),
    infinitesimalClass_pureA hne, infinitesimalClass_pureA hst.ne, ← genFamily_of_ne F hst.ne,
    hφ, genFamily_of_ne F hne]

/-- Conjugation by a braid keeps classes of trees. -/
theorem infinitesimalClass_conjNormal_mem_treeElements (β : BraidGroup n)
    {g : ↥(PureBraidGroup n)} (hg : g ∈ pureLCS n a)
    (h : infinitesimalClass F a g ∈ treeElements F n k) :
    infinitesimalClass F a (MulAut.conjNormal β g) ∈ treeElements F n k := by
  obtain ⟨φ, hgen, hroot⟩ := exists_rename (R := F) (BraidGroup.toPerm n β).injective
  rw [infinitesimalClass_conjNormal β φ hgen hg]
  exact rename_mem_treeElements (BraidGroup.toPerm n β).injective hroot h

/-- Straight strands keep classes of trees. -/
theorem infinitesimalClass_inclLE_mem_treeElements (hnm : n ≤ m)
    {g : ↥(PureBraidGroup n)} (hg : g ∈ pureLCS n a)
    (h : infinitesimalClass F a g ∈ treeElements F n k) :
    infinitesimalClass F a (PureBraidGroup.inclLE hnm g) ∈ treeElements F m k := by
  have hinj : Function.Injective (Fin.castLE hnm) := Fin.castLE_injective hnm
  obtain ⟨φ, hgen, hroot⟩ := exists_rename (R := F) hinj
  rw [infinitesimalClass_map (PureBraidGroup.inclLE hnm) φ (fun s t hst => ?_) a g hg]
  · exact rename_mem_treeElements hinj hroot h
  rw [show PureBraidGroup.inclLE hnm (pureA s t) = pureA (Fin.castLE hnm s) (Fin.castLE hnm t) from
      PureBraidGroup.inclLE_mk_A hnm s t,
    infinitesimalClass_pureA (hinj.ne hst.ne), infinitesimalClass_pureA hst.ne,
    ← genFamily_of_ne F hst.ne, hgen, genFamily_of_ne F (hinj.ne hst.ne)]

/-- **A grown tree**: the commutator of the braid of a tree with the clasp of a strand and a new
last strand is the braid of a tree. -/
theorem commutator_mem_treeElements {g : ↥(PureBraidGroup (k + 2))}
    (hg : g ∈ pureLCS (k + 2) k)
    (h : infinitesimalClass F k g ∈ treeElements F (k + 2) k) (i : Fin (k + 2)) :
    ⁅PureBraidGroup.inclSucc (k + 2) g, pureA i.castSucc (Fin.last (k + 2))⁆ ∈
        pureLCS (k + 2 + 1) (k + 1) ∧
      infinitesimalClass F (k + 1)
          ⁅PureBraidGroup.inclSucc (k + 2) g, pureA i.castSucc (Fin.last (k + 2))⁆ ∈
        treeElements F (k + 2 + 1) (k + 1) := by
  obtain ⟨D, s, l, hc, hD, hs, hcls⟩ := h
  obtain ⟨K, hK, e⟩ := exists_bracketing_of_tree (R := F) hc hD hs l i
  obtain ⟨φ, hgen, hroot⟩ := exists_rename (R := F) (Fin.castSucc_injective (k + 2))
  set q := PureBraidGroup.inclSucc (k + 2) g with hq
  have hqmem : q ∈ pureLCS (k + 2 + 1) k := Subgroup.map_mem_lowerCentralSeries _ le_top hg
  have hqcls : infinitesimalClass F k q = fromRoot (genFamily F) i.castSucc
      (FreeLieAlgebra.lift F (fun p => FreeLieAlgebra.of F p.castSucc) K) := by
    rw [hq, infinitesimalClass_map (PureBraidGroup.inclSucc (k + 2)) φ (fun s t hst => ?_) k g
      hg, hcls, e, hroot]
    rw [show PureBraidGroup.inclSucc (k + 2) (pureA s t) = pureA s.castSucc t.castSucc from
        PureBraidGroup.inclSucc_mk_A s t,
      infinitesimalClass_pureA (fun e => hst.ne (Fin.castSucc_injective _ e)),
      infinitesimalClass_pureA hst.ne, ← genFamily_of_ne F hst.ne, hgen,
      genFamily_of_ne F (fun e => hst.ne (Fin.castSucc_injective _ e))]
  set v : Fin (k + 2 + 1) := i.castSucc with hv
  set w : Fin (k + 2 + 1) := Fin.last (k + 2) with hw
  have hvw : v ≠ w := (Fin.castSucc_lt_last _).ne
  have hK' := bracketing_map (f := Fin.castSucc) (Fin.castSucc_injective (k + 2)) hK
  obtain ⟨K', hK'', he⟩ := exists_bracketing_lie_gen hvw hK'
    (by simp [hv])
    (by simp [hw, (Fin.castSucc_lt_last _).ne])
  have hc' : ⁅q, pureA v w⁆ ∈ pureLCS (k + 2 + 1) (k + 1) :=
    Subgroup.commutator_mem_commutator hqmem (Subgroup.mem_top _)
  refine ⟨hc', ?_⟩
  rw [infinitesimalClass_commutator (b := 0) hqmem (Subgroup.mem_top _) hc', hqcls,
    infinitesimalClass_pureA hvw, ← genFamily_of_ne F hvw, he]
  have hS : insert v ((Finset.univ.erase i).image Fin.castSucc) = Finset.univ.erase w := by
    ext p
    refine Fin.lastCases ?_ (fun j => ?_) p
    · simp [hv, hw, (Fin.castSucc_lt_last _).ne, (Fin.castSucc_lt_last _).ne']
    · simp [hv, hw, (Fin.castSucc_lt_last _).ne, Fin.castSucc_inj, em]
  rw [hS] at hK''
  obtain ⟨E, hE, hE', eE⟩ := exists_tree_fromRoot_eq w hK''
  exact ⟨E, id, w, hE, hE', Function.injective_id, eE⟩

end FiniteTypeFoundations.DeepBraid
