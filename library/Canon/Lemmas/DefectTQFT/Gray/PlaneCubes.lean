/-
Words of surface labels are cubes with parallel planes up to linear isotopy.
-/
import Canon.DefectTQFT.Gray.Diagram
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.AffineSpace.Ordered

/-!
# Cubes with parallel planes

The 1-morphisms of the Gray category of a defect theory are cubes with finitely many parallel
planes, labelled by the defect data, up to the isotopies that keep the planes parallel and in their
order.  These classes are the words of surface labels.

## Main definitions and results

* `DefectTQFT.PlaneCube D a b`: the cubes, with `DefectTQFT.PlaneCube.IsLinearIsotopic`.
* `DefectTQFT.PlaneCube.exists_quot_equiv_surfaceWord`: reading the labels from bottom to top is a
  bijection from the classes onto the words.
* `DefectTQFT.PlaneCube.word_stack` and `DefectTQFT.PlaneCube.word_turn`: the words of a stack of
  two cubes and of a cube turned upside down.

See more: Carqueville, Meusburger and Schaumann, *3-dimensional defect TQFTs and their
tricategories*, Sections 3.1.1 and 3.3.
-/

universe u

open Set

namespace DefectTQFT

variable {D : DefectData₃.{u}} {a b : D.D3}

/-- A cube with finitely many parallel planes: the planes have oriented surface labels, the regions
between them bulk labels, which are the source and the target of each plane between them. -/
structure PlaneCube (D : DefectData₃.{u}) (a b : D.D3) where
  /-- The number of planes. -/
  size : ℕ
  /-- The heights of the planes, from bottom to top. -/
  height : Fin size → ℝ
  height_mem : ∀ i, height i ∈ Ioo 0 1
  strictMono : StrictMono height
  /-- The labels of the planes, with their orientations. -/
  plane : Fin size → D.D2 × ℤˣ
  /-- The labels of the regions. -/
  region : Fin (size + 1) → D.D3
  region_zero : region 0 = a
  region_last : region (Fin.last size) = b
  source_plane : ∀ i, DefectData₃.signedEnd D.source D.target (plane i) = region i.castSucc
  target_plane : ∀ i, DefectData₃.signedEnd D.target D.source (plane i) = region i.succ

namespace PlaneCube

/-- The cube with its planes moved to other heights, in the same order. -/
def move (c : PlaneCube D a b) (x : Fin c.size → ℝ) (hx : ∀ i, x i ∈ Ioo 0 1) (h : StrictMono x) :
    PlaneCube D a b :=
  { c with height := x, height_mem := hx, strictMono := h }

/-- A **linear isotopy**: the planes move, but stay parallel and keep their order. -/
def IsLinearIsotopic (c c' : PlaneCube D a b) : Prop :=
  ∃ (x : unitInterval → Fin c.size → ℝ) (hx : ∀ t i, x t i ∈ Ioo 0 1) (h : ∀ t, StrictMono (x t)),
    Continuous x ∧ c.move (x 0) (hx 0) (h 0) = c ∧ c.move (x 1) (hx 1) (h 1) = c'

theorem isChainFrom_ofFn : ∀ {n : ℕ} (p : Fin n → D.D2 × ℤˣ) (r : Fin (n + 1) → D.D3),
    (∀ i, DefectData₃.signedEnd D.source D.target (p i) = r i.castSucc) →
      (∀ i, DefectData₃.signedEnd D.target D.source (p i) = r i.succ) →
        IsChainFrom D (r 0) (List.ofFn p) (r (Fin.last n))
  | 0, _, _, _, _ => rfl
  | n + 1, p, r, hs, ht => by
    rw [List.ofFn_succ]
    refine ⟨hs 0, ?_⟩
    rw [ht 0]
    exact isChainFrom_ofFn (fun i => p i.succ) (fun i => r i.succ) (fun i => hs i.succ)
      fun i => ht i.succ

/-- The labels of the planes from bottom to top. -/
def word (c : PlaneCube D a b) : SurfaceWord D a b where
  letters := List.ofFn c.plane
  isChain := by
    have h := isChainFrom_ofFn c.plane c.region c.source_plane c.target_plane
    rwa [c.region_zero, c.region_last] at h

theorem exists_region : ∀ {a b : D.D3} (l : List (D.D2 × ℤˣ)), IsChainFrom D a l b →
    ∃ r : Fin (l.length + 1) → D.D3, r 0 = a ∧ r (Fin.last _) = b ∧
      (∀ i, DefectData₃.signedEnd D.source D.target (l.get i) = r i.castSucc) ∧
        ∀ i, DefectData₃.signedEnd D.target D.source (l.get i) = r i.succ
  | a, _, [], h => ⟨fun _ => a, rfl, h, fun i => i.elim0, fun i => i.elim0⟩
  | a, b, x :: l, h => by
    obtain ⟨r, h₀, h₁, hs, ht⟩ := exists_region l h.2
    refine ⟨Fin.cons a r, rfl, ?_, fun i => ?_, fun i => ?_⟩
    · exact h₁
    · refine i.cases h.1 fun j => ?_
      exact hs j
    · refine i.cases h₀.symm fun j => ?_
      exact ht j

/-- Every word is read off a cube with parallel planes. -/
theorem word_surjective : Function.Surjective (word : PlaneCube D a b → SurfaceWord D a b) := by
  rintro ⟨l, hl⟩
  obtain ⟨r, h₀, h₁, hs, ht⟩ := exists_region l hl
  refine ⟨⟨l.length, fun i => (i + 1) / (l.length + 1), fun i => ⟨by positivity, ?_⟩, ?_,
    l.get, r, h₀, h₁, hs, ht⟩, SurfaceWord.ext' (List.ofFn_get l)⟩
  · rw [div_lt_one (by positivity)]
    exact_mod_cast Nat.succ_lt_succ i.2
  · intro i j h
    have : (i : ℝ) < j := by exact_mod_cast h
    dsimp only
    gcongr

/-- The planes of a cube determine its regions. -/
theorem region_ext {n : ℕ} {p : Fin n → D.D2 × ℤˣ} {r r' : Fin (n + 1) → D.D3} (h₀ : r 0 = r' 0)
    (h : ∀ i, DefectData₃.signedEnd D.target D.source (p i) = r i.succ)
    (h' : ∀ i, DefectData₃.signedEnd D.target D.source (p i) = r' i.succ) : r = r' :=
  funext fun i => i.cases h₀ fun j => (h j).symm.trans (h' j)

/-- **Words are cubes with parallel planes up to linear isotopy.** -/
theorem isLinearIsotopic_iff {c c' : PlaneCube D a b} :
    c.IsLinearIsotopic c' ↔ c.word = c'.word := by
  refine ⟨fun ⟨x, hx, h, _, _, h₁⟩ => h₁ ▸ rfl, fun h => ?_⟩
  obtain ⟨n, x, hx, hm, p, r, h₀, h₁, hs, ht⟩ := c
  obtain ⟨n', x', hx', hm', p', r', h₀', h₁', hs', ht'⟩ := c'
  have h' := List.ofFn_inj'.1 (congrArg SurfaceWord.letters h)
  obtain rfl : n = n' := congrArg Sigma.fst h'
  obtain rfl : p = p' := eq_of_heq (Sigma.mk.inj h').2
  obtain rfl : r = r' := region_ext (h₀.trans h₀'.symm) ht ht'
  refine ⟨fun t i => AffineMap.lineMap (x i) (x' i) (t : ℝ), fun t i =>
    (convex_Ioo 0 1).lineMap_mem (hx i) (hx' i) t.2, fun t i j hij => ?_, ?_, ?_, ?_⟩
  · exact lineMap_strict_mono_endpoints (hm hij) (hm' hij) t.2.1 t.2.2
  · exact continuous_pi fun i => by fun_prop
  · simp [move]
  · simp [move]

/-- `DefectTQFT.SurfaceWord D a b` consists of the cubes with parallel planes from `a` to `b` up to
linear isotopy. -/
theorem exists_quot_equiv_surfaceWord (D : DefectData₃.{u}) (a b : D.D3) :
    ∃ e : Quot (IsLinearIsotopic (D := D) (a := a) (b := b)) ≃ SurfaceWord D a b,
      ∀ c, e (Quot.mk _ c) = c.word := by
  refine ⟨.ofBijective (Quot.lift word fun _ _ => isLinearIsotopic_iff.1) ⟨?_, fun w => ?_⟩,
    fun _ => rfl⟩
  · rintro ⟨c⟩ ⟨c'⟩ h
    exact Quot.sound (isLinearIsotopic_iff.2 h)
  · obtain ⟨c, rfl⟩ := word_surjective w
    exact ⟨Quot.mk _ c, rfl⟩

/-- The cube `c'` on top of the cube `c`, both compressed to half of their height. -/
noncomputable def stack {d : D.D3} (c : PlaneCube D a b) (c' : PlaneCube D b d) :
    PlaneCube D a d where
  size := c.size + c'.size
  height := Fin.append (fun i => c.height i / 2) fun i => (c'.height i + 1) / 2
  height_mem i := by
    refine i.addCases (fun i => ?_) fun i => ?_
    · rw [Fin.append_left]
      constructor <;> linarith [(c.height_mem i).1, (c.height_mem i).2]
    · rw [Fin.append_right]
      constructor <;> linarith [(c'.height_mem i).1, (c'.height_mem i).2]
  strictMono i j h := by
    induction i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      induction j using Fin.addCases with
      | left j =>
        rw [Fin.append_left]
        linarith [c.strictMono (show i < j from h)]
      | right j =>
        rw [Fin.append_right]
        linarith [(c.height_mem i).2, (c'.height_mem j).1]
    | right i =>
      rw [Fin.append_right]
      induction j using Fin.addCases with
      | left j => exact absurd (Fin.lt_def.1 h) (by simp; omega)
      | right j =>
        rw [Fin.append_right]
        linarith [c'.strictMono ((Fin.natAdd_lt_natAdd_iff _).1 h)]
  plane := Fin.append c.plane c'.plane
  region := Fin.append (n := c'.size + 1) (fun i : Fin c.size => c.region i.castSucc) c'.region
  region_zero := by
    obtain ⟨n, x, hx, hm, p, r, rfl, rfl, hs, ht⟩ := c
    cases n with
    | zero => exact (Fin.append_right _ _ 0).trans c'.region_zero
    | succ n => exact Fin.append_left _ _ 0
  region_last := (Fin.append_right _ _ (Fin.last _)).trans c'.region_last
  source_plane i := by
    induction i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      exact (c.source_plane i).trans
        (Fin.append_left (fun i : Fin c.size => c.region i.castSucc) c'.region i).symm
    | right i =>
      rw [Fin.append_right]
      exact (c'.source_plane i).trans (Fin.append_right _ _ i.castSucc).symm
  target_plane i := by
    induction i using Fin.addCases with
    | left i =>
      rw [Fin.append_left, c.target_plane]
      obtain h | h := Nat.lt_or_ge (i + 1) c.size
      · exact (Fin.append_left (fun i : Fin c.size => c.region i.castSucc) c'.region
          ⟨i + 1, h⟩).symm
      · have hi : (Fin.castAdd c'.size i).succ = Fin.natAdd c.size (0 : Fin (c'.size + 1)) :=
          Fin.ext (le_antisymm i.2 h)
        have hl : i.succ = Fin.last _ := Fin.ext (le_antisymm i.2 h)
        rw [hi, hl, c.region_last]
        exact c'.region_zero.symm.trans (Fin.append_right _ _ 0).symm
    | right i =>
      rw [Fin.append_right]
      exact (c'.target_plane i).trans (Fin.append_right _ _ i.succ).symm

/-- **Stacking cubes concatenates their words.** -/
theorem word_stack {d : D.D3} (c : PlaneCube D a b) (c' : PlaneCube D b d) :
    (c.stack c').word = c.word.comp c'.word :=
  SurfaceWord.ext' (List.ofFn_fin_append _ _)

/-- The cube turned upside down. -/
noncomputable def turn (c : PlaneCube D a b) : PlaneCube D b a where
  size := c.size
  height i := 1 - c.height i.rev
  height_mem i := by constructor <;> linarith [(c.height_mem i.rev).1, (c.height_mem i.rev).2]
  strictMono i j h := by linarith [c.strictMono (Fin.rev_lt_rev.2 h)]
  plane i := ((c.plane i.rev).1, -(c.plane i.rev).2)
  region i := c.region i.rev
  region_zero := by rw [Fin.rev_zero, c.region_last]
  region_last := by rw [Fin.rev_last, c.region_zero]
  source_plane i := by
    rw [signedEnd_neg, Fin.rev_castSucc]
    exact c.target_plane _
  target_plane i := by
    rw [signedEnd_neg, Fin.rev_succ]
    exact c.source_plane _

/-- **Turning a cube upside down reverses its word** and every orientation. -/
theorem word_turn (c : PlaneCube D a b) : c.turn.word = c.word.reverse :=
  SurfaceWord.ext' <| by
    refine List.ext_getElem (by simp [word, turn, SurfaceWord.reverse]) fun i h h' => ?_
    simp [word, turn, SurfaceWord.reverse, Fin.rev, Nat.sub_sub, Nat.add_comm]

end PlaneCube

end DefectTQFT
