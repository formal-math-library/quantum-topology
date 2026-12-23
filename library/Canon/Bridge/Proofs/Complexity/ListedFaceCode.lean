/-
The word of a triangulation computed from an unordered list of its faces.
-/
import Canon.Bridge.Proofs.Diagram.Code
import Canon.Lemmas.Diagram.CodeWord
import Canon.Lemmas.Complexity.NatListCode
import Canon.Lemmas.Complexity.PolyFun.Forward
import Canon.Other.Proofs.Lemmas.Complexity.LayoutProgram.FaceList
import Canon.Other.Proofs.Lemmas.Manifold.ListedTetrahedra.Triangulation
import Canon.Triangulation.Code

/-!
# The word of a triangulation from a list of its faces

The exterior of the runs of a diagram comes as a number of vertices and a list of faces in which
faces may repeat and stand in any order. The word `TriangulationB.code` needs each face once, in
lexicographic order. As the faces have at most four vertices, it is obtained without sorting: all
increasing lists of at most four numbers below the number of vertices are run through in
lexicographic order, and those which occur in the list are kept. The word is written with two
bits for each symbol by a program on bit strings and translated back to the alphabet
`Computability.Γ'` by a transducer.

## Main results

* `TriangulationB.codeList_eq_listedCodeList`: a triangulation whose faces are listed has that
  code list.
* `Complexity.inFP_listedFaceCode`: for the faces of the exterior of the runs of a diagram the
  word is computed in polynomial time from the word of the diagram, if the code on bit strings is.
-/

open Computability

namespace Canon.Complexity

/-- The nonempty increasing lists of at most `k` numbers from `lo` to below `n`, in lexicographic
order. -/
def increasingLists : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _ => []
  | k + 1, n, lo => (List.range n).flatMap fun a =>
      bif decide (a < lo) then []
      else [a] :: (increasingLists k n (a + 1)).map fun l => a :: l

/-- The lists of `increasingLists`. -/
theorem mem_increasingLists {k n lo : ℕ} {l : List ℕ} :
    l ∈ increasingLists k n lo ↔
      l ≠ [] ∧ l.length ≤ k ∧ l.Pairwise (· < ·) ∧ ∀ x ∈ l, lo ≤ x ∧ x < n := by
  induction k generalizing lo l with
  | zero => cases l <;> simp [increasingLists]
  | succ k ih =>
    simp only [increasingLists, List.mem_flatMap, List.mem_range]
    constructor
    · rintro ⟨a, ha, hl⟩
      by_cases h : a < lo
      · simp [h] at hl
      · simp only [h, decide_false, cond_false, List.mem_cons, List.mem_map] at hl
        rcases hl with rfl | ⟨m, hm, rfl⟩
        · exact ⟨by simp, by simp, by simp, by simp; omega⟩
        · obtain ⟨-, hlen, hp, hx⟩ := ih.1 hm
          refine ⟨by simp, by simpa using hlen,
            List.pairwise_cons.2 ⟨fun x hx' => by have := hx x hx'; omega, hp⟩, fun x hx' => ?_⟩
          rcases List.mem_cons.1 hx' with rfl | hx'
          · omega
          · have := hx x hx'
            omega
    · rintro ⟨hne, hlen, hp, hx⟩
      obtain ⟨a, m, rfl⟩ := List.exists_cons_of_ne_nil hne
      have ha := hx a List.mem_cons_self
      refine ⟨a, ha.2, ?_⟩
      simp only [Nat.not_lt.2 ha.1, decide_false, cond_false, List.mem_cons, List.mem_map]
      rcases eq_or_ne m [] with rfl | hm
      · exact .inl rfl
      · obtain ⟨hp₁, hp₂⟩ := List.pairwise_cons.1 hp
        exact .inr ⟨m, ih.2 ⟨hm, by simpa using hlen, hp₂, fun x hx' =>
          ⟨hp₁ x hx', (hx x (List.mem_cons_of_mem _ hx')).2⟩⟩, rfl⟩

/-- The lists of `increasingLists` stand in lexicographic order. -/
theorem pairwise_increasingLists (k n lo : ℕ) :
    (increasingLists k n lo).Pairwise (· < ·) := by
  induction k generalizing lo with
  | zero => simp [increasingLists]
  | succ k ih =>
    refine List.pairwise_flatMap.2 ⟨fun a _ => ?_, List.pairwise_lt_range.imp ?_⟩
    · by_cases h : a < lo
      · simp [h]
      · simp only [h, decide_false, cond_false, List.pairwise_cons, List.mem_map]
        refine ⟨?_, List.pairwise_map.2 ((ih (a + 1)).imp fun h => List.Lex.cons h)⟩
        rintro _ ⟨m, hm, rfl⟩
        obtain ⟨b, m', rfl⟩ := List.exists_cons_of_ne_nil (mem_increasingLists.1 hm).1
        exact List.Lex.cons List.Lex.nil
    · intro a b hab x hx y hy
      have key : ∀ c : ℕ, ∀ z ∈ (bif decide (c < lo) then []
          else [c] :: (increasingLists k n (c + 1)).map fun l => c :: l), ∃ t, z = c :: t := by
        intro c z hz
        by_cases h : c < lo
        · simp [h] at hz
        · simp only [h, decide_false, cond_false, List.mem_cons, List.mem_map] at hz
          rcases hz with rfl | ⟨t, -, rfl⟩
          exacts [⟨[], rfl⟩, ⟨t, rfl⟩]
      obtain ⟨t, rfl⟩ := key a x hx
      obtain ⟨t', rfl⟩ := key b y hy
      exact List.Lex.rel hab

/-- The increasing lists of at most four numbers which occur among the listed faces, in
lexicographic order. -/
def orderedFaces (x : ℕ × List (List ℕ)) : List (List ℕ) :=
  (increasingLists 4 x.1 0).flatMap fun l =>
    bif x.2.any fun m => decide (m = l) then [l] else []

/-- The number of vertices, then each face once in lexicographic order, by the number of its
vertices followed by them. -/
def listedCodeList (x : ℕ × List (List ℕ)) : List ℕ :=
  x.1 :: (orderedFaces x).flatMap fun l => l.length :: l

/-- The faces which are kept. -/
theorem mem_orderedFaces {x : ℕ × List (List ℕ)} {l : List ℕ} :
    l ∈ orderedFaces x ↔ l ∈ increasingLists 4 x.1 0 ∧ l ∈ x.2 := by
  simp only [orderedFaces, List.mem_flatMap]
  have hany : ∀ m, (x.2.any fun m' => decide (m' = m)) = decide (m ∈ x.2) := fun m => by
    rw [Bool.eq_iff_iff]
    simp
  constructor
  · rintro ⟨m, hm, hl⟩
    by_cases h : m ∈ x.2
    · rw [hany, decide_eq_true h, cond_true, List.mem_singleton] at hl
      exact hl ▸ ⟨hm, h⟩
    · rw [hany, decide_eq_false h, cond_false] at hl
      cases hl
  · rintro ⟨h₁, h₂⟩
    exact ⟨l, h₁, by rw [hany, decide_eq_true h₂, cond_true]; exact List.mem_singleton_self l⟩

/-- The faces which are kept stand in lexicographic order. -/
theorem pairwise_orderedFaces (x : ℕ × List (List ℕ)) :
    (orderedFaces x).Pairwise (· < ·) := by
  have h : orderedFaces x = (increasingLists 4 x.1 0).filter fun l =>
      x.2.any fun m => decide (m = l) := by
    unfold orderedFaces
    induction increasingLists 4 x.1 0 with
    | nil => rfl
    | cons a L ih =>
      rw [List.flatMap_cons, ih, List.filter_cons]
      cases x.2.any fun m => decide (m = a) <;> simp
  exact h ▸ (pairwise_increasingLists _ _ _).filter _

/-- The faces of the exterior of runs have at most four vertices. -/
theorem length_le_four_of_mem_faceList {R : List RunTube.Run} {l : List ℕ}
    (hl : l ∈ (RunTube.faceList R).2) : l.length ≤ 4 := by
  simp only [RunTube.faceList, compactFaceList, List.mem_map, List.mem_filter,
    List.mem_flatMap, List.mem_sublists] at hl
  obtain ⟨m, ⟨⟨t, ht, hmt⟩, -⟩, rfl⟩ := hl
  have h4 : t.length = 4 := by
    simp only [RunTube.tetrahedra, RunTube.prismTetrahedra, RunTube.capCone, RunTube.sideCone,
      RunTube.prism, List.mem_append, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false] at ht
    rcases ht with (⟨_, _, _, _, _, _, rfl | rfl | rfl⟩ | ⟨_, _, _, _, rfl | rfl⟩) |
      ⟨_, _, _, _, rfl | rfl⟩ <;> rfl
  simpa [h4] using hmt.length_le

/-- The blocks of the binary digits, most significant first, of a number, and of the comma after
them: a digit `b` is written `[false, b]`, the comma `[true, false]`. -/
def numeralBlocks (n : ℕ) : List Bool :=
  ((if n = 0 then [false] else (encodeNat n).reverse).flatMap fun b => [false, b]) ++
    [true, false]

/-- Reading blocks of two bits: a block beginning with `false` is a digit, any other a comma. -/
def readBlock : Option Bool → Bool → Option Bool × List Γ'
  | none, a => (some a, [])
  | some h, a => (none, [bif h then Γ'.comma else Γ'.bit a])

/-- Reading back the blocks of numbers gives their word. -/
theorem fwdRun_readBlock (l : List ℕ) :
    _root_.Complexity.fwdRun readBlock (fun _ => []) none (l.flatMap numeralBlocks) =
      _root_.Complexity.natListCode l := by
  have hd : ∀ (d rest : List Bool), _root_.Complexity.fwdRun readBlock (fun _ => []) none
      ((d.flatMap fun b => [false, b]) ++ [true, false] ++ rest) = d.map Γ'.bit ++ [Γ'.comma] ++
        _root_.Complexity.fwdRun readBlock (fun _ => []) none rest := by
    intro d rest
    induction d with
    | nil => simp [readBlock]
    | cons b d ih => simpa [readBlock] using ih
  induction l with
  | nil => rfl
  | cons n l ih =>
    rw [List.flatMap_cons, numeralBlocks, hd, ih]
    have : (if n = 0 then [false] else (encodeNat n).reverse).map Γ'.bit =
        _root_.Complexity.binaryNat n := by
      unfold _root_.Complexity.binaryNat
      split_ifs <;> simp [encodeNat_eq_bits, List.map_reverse]
    rw [this]
    rfl

/-- The increasing lists are listed in polynomial time. -/
theorem isPolyTimeFun_increasingLists :
    ∀ k, IsPolyTimeFun fun p : ℕ × ℕ => increasingLists k p.1 p.2
  | 0 => .const []
  | k + 1 =>
    have hrec := (isPolyTimeFun_increasingLists k).comp
      ((IsPolyTimeFun.id (α := (ℕ × ℕ) × ℕ)).fst.fst.pair IsPolyTimeFun.id.snd.succ)
    IsPolyTimeFun.flatMap (g := fun (p : ℕ × ℕ) a => bif decide (a < p.2) then []
        else [a] :: (increasingLists k p.1 (a + 1)).map fun l => a :: l)
      (IsPolyTimeFun.id.fst.listRange)
      (.bite (IsPolyTimeFun.id.snd.decideLt IsPolyTimeFun.id.fst.snd) (.const [])
        ((IsPolyTimeFun.id.snd.cons (.const [])).cons
          (IsPolyTimeFun.map (g := fun (q : (ℕ × ℕ) × ℕ) l => q.2 :: l) hrec
            (IsPolyTimeFun.id.fst.snd.cons IsPolyTimeFun.id.snd))))

/-- The code list is computed in polynomial time from the listed faces. -/
theorem isPolyTimeFun_listedCodeList : IsPolyTimeFun listedCodeList := by
  have hsel : IsPolyTimeFun orderedFaces :=
    IsPolyTimeFun.flatMap (g := fun (x : ℕ × List (List ℕ)) l =>
        bif x.2.any fun m => decide (m = l) then [l] else [])
      ((isPolyTimeFun_increasingLists 4).comp (IsPolyTimeFun.id.fst.pair (.const 0)))
      (.bite
        (IsPolyTimeFun.any (p := fun (q : (ℕ × List (List ℕ)) × List ℕ) m => decide (m = q.2))
          IsPolyTimeFun.id.fst.snd (IsPolyTimeFun.id.snd.beq IsPolyTimeFun.id.fst.snd))
        (IsPolyTimeFun.id.snd.cons (.const [])) (.const []))
  exact IsPolyTimeFun.id.fst.cons
    (IsPolyTimeFun.flatMap (g := fun (_ : ℕ × List (List ℕ)) (l : List ℕ) => l.length :: l) hsel
      (IsPolyTimeFun.id.snd.listLength.cons IsPolyTimeFun.id.snd))

/-- The blocks of a list of numbers are computed in polynomial time. -/
theorem isPolyTimeFun_blocks :
    IsPolyTimeFun fun l : List ℕ => Word.mk (l.flatMap numeralBlocks) := by
  have hbin : IsPolyTimeFun fun n : ℕ => Word.mk (encodeNat n).reverse :=
    (IsPolyTimeFun.id (α := ℕ)).unaryToBinary.reverseBits
  have hpairs : IsPolyTimeFun fun w : Word => Word.mk (w.bits.flatMap fun b => [false, b]) := by
    have hF : IsPolyTimeFun fun p : ℕ × Word =>
        bif decide (p.2.bits[p.1]? = some true) then Word.mk [false, true]
        else Word.mk [false, false] :=
      .bite (IsPolyTimeFun.id.snd.bitAt IsPolyTimeFun.id.fst) (.const _) (.const _)
    refine ((IsPolyTimeFun.id (α := Word)).length_code.flatMapRange hF).congr fun w => ?_
    have he : (List.range w.bits.length).map (fun i => decide (w.bits[i]? = some true)) =
        w.bits :=
      List.ext_getElem (by simp) fun i h₁ h₂ => by simp [List.getElem?_eq_getElem h₂]
    refine Word.ext ?_
    conv_rhs => rw [← he, List.flatMap_map]
    refine List.flatMap_congr fun i _ => ?_
    cases decide (w.bits[i]? = some true) <;> rfl
  have hnum : IsPolyTimeFun fun n : ℕ => Word.mk (numeralBlocks n) :=
    ((IsPolyTimeFun.id.beq (.const 0)).bite (.const (Word.mk (numeralBlocks 0)))
      ((hpairs.comp hbin).wordAppend (.const ⟨[true, false]⟩))).congr fun n => by
        by_cases h : n = 0 <;> simp [numeralBlocks, h]
  refine ((IsPolyTimeFun.id (α := List ℕ)).listLength.flatMapRange
    (hnum.comp ((IsPolyTimeFun.id.snd.getElem? IsPolyTimeFun.id.fst).getD (.const 0)))).congr
    fun l => ?_
  have he : (List.range l.length).map (fun i => l[i]?.getD 0) = l :=
    List.ext_getElem (by simp) fun i h₁ h₂ => by simp [List.getElem?_eq_getElem h₂]
  refine Word.ext ?_
  conv_rhs => rw [← he, List.flatMap_map]

/-- From any bit string, the word of the ordered faces of the exterior of the runs it gives is
computed in polynomial time. -/
theorem polyFun_listedFaceCode :
    _root_.Complexity.PolyFun fun x : List Bool =>
      _root_.Complexity.natListCode (listedCodeList (RunTube.faceList (runsIn ⟨x⟩))) := by
  obtain ⟨g, hg, hgF⟩ := isPolyTimeFun_blocks.comp (isPolyTimeFun_listedCodeList.comp
    (isPolyTimeFun_runsIn.runTubeFaceList isPolyTimeFun_runsBound coordBound_runsIn_le))
  obtain ⟨⟨M, time, hout⟩⟩ := hg.polyTimeComputable
  have hP : _root_.Complexity.PolyFun g :=
    _root_.Complexity.polyFun_iff.2 ⟨M, time, fun x => ⟨hout x⟩⟩
  refine ((_root_.Complexity.polyFun_fwdRun readBlock (fun _ => []) none).comp hP).congr
    fun x => ?_
  rw [show g x = _ from hgF ⟨x⟩, code_word, fwdRun_readBlock]

end Canon.Complexity

namespace TriangulationB

/-- A triangulation whose faces are exactly the increasing lists of at most four vertices in a
list has, as its code list, those lists once each in lexicographic order. -/
theorem codeList_eq_listedCodeList {X : Type*} [TopologicalSpace X] (T : TriangulationB X)
    {x : ℕ × List (List ℕ)} (hn : x.1 = T.numVertices)
    (hf : ∀ l : List ℕ, l ∈ x.2 ↔ ∃ s ∈ T.faces, s.sort.map Fin.val = l)
    (hlen : ∀ l ∈ x.2, l.length ≤ 4) :
    T.codeList = Canon.Complexity.listedCodeList x := by
  have key : faceLists T.faces = Canon.Complexity.orderedFaces x := by
    refine Canon.eq_of_pairwise_lt_of_mem_iff
      (((Finset.pairwise_sort _ _).and (Finset.sort_nodup _ _)).imp fun h =>
        lt_of_le_of_ne h.1 h.2) (Canon.Complexity.pairwise_orderedFaces x) fun l => ?_
    simp only [faceLists, Finset.mem_sort, Finset.mem_image, Set.Finite.mem_toFinset,
      Canon.Complexity.mem_orderedFaces, hf]
    refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
    obtain ⟨s, hs, rfl⟩ := h
    refine Canon.Complexity.mem_increasingLists.2 ⟨?_, hlen _ ((hf _).2 ⟨s, hs, rfl⟩), ?_, ?_⟩
    · simp [← List.length_pos_iff, (T.nonempty_of_mem s hs).card_pos]
    · exact List.pairwise_map.2 ((((Finset.pairwise_sort _ _).and (Finset.sort_nodup _ _))).imp
        fun h => lt_of_le_of_ne h.1 fun hne => h.2 (Fin.ext hne))
    · intro v hv
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hv
      exact ⟨Nat.zero_le _, by rw [hn]; exact i.isLt⟩
  rw [codeList, key, Canon.Complexity.listedCodeList, hn]

end TriangulationB

namespace Complexity

/-- If the word of a diagram is translated to its code on bit strings in polynomial time, then the
word of the ordered faces of the exterior of its runs is computed in polynomial time. -/
theorem inFP_listedFaceCode
    (htr : ∃ g, PolyFunOn (Set.range Diagram.PD.code) g ∧
      ∀ P : Diagram.PD, g P.code = P.toUnoriented.code) :
    InFP Diagram.PD.code id fun P : Diagram.PD => natListCode
      (Canon.Complexity.listedCodeList (Canon.RunTube.faceList P.toUnoriented.layoutRuns)) := by
  obtain ⟨g, hg, hgP⟩ := htr
  obtain ⟨M, p, hM⟩ := Canon.Complexity.polyFun_listedFaceCode.comp_polyFunOn hg
  refine ⟨Diagram.PD.CodeWord.code_injective, Function.injective_id, M, p, fun P => ?_⟩
  have h := hM P.code ⟨P, rfl⟩
  dsimp only at h ⊢
  rw [hgP, Canon.Complexity.runsIn_code] at h
  rw [id_eq]
  exact h

end Complexity
