/-
The canonical map from the Temperley–Lieb planar algebra, after V. F. R. Jones, S. Morrison and
N. Snyder.
-/
import Canon.Lemmas.Checks.PrincipalGraph.RandomWalks
import Canon.Lemmas.PlanarAlgebra.ShadedTemperleyLieb.PathGraph
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Official
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Strings
import Canon.Lemmas.TemperleyLieb.Count
import Mathlib.Combinatorics.Enumerative.Catalan.Tree

/-!
# The canonical map from the Temperley–Lieb planar algebra

A tangle without discs has a value in each planar algebra. This gives the map of Jones, Morrison and
Snyder (p. 14) from `TL(δ)`, the Temperley–Lieb planar algebra, to any other one in which closed
strings have the value `δ`. Up to isotopy such a tangle consists of closed strings and of arcs, and
the arcs are those of a binary tree; as there are as many trees as the dimension of `TL(δ)`, they
form a basis.

* `hasLoopValue_iff`: the loop value may be read off one closed string for each shading;
* `existsUnique_map`, `existsUnique_isStarHom`: the canonical map, for planar algebras and for
  planar ∗-algebras;
* `hasLoopValue_iff_exists_map`: only the planar algebras with loop value `δ` have such a map;
* `injective_iff`: to a subfactor planar algebra it is injective exactly if `δ ≥ 2`.
-/

open ShadedPlanar FurtherNotions.PlanarIsotopy TemperleyLiebB

noncomputable section

namespace Checks.ShadedAlgebra

universe u

variable {ι : Type} {X : ι → Colour} {Y : Colour} {a b l : ℕ} {w w' : List (Slice ι)}

/-- The list `w'` is obtained from `w` by isotopies and by taking away `l` closed strings. -/
inductive Sheds (X : ι → Colour) (a b : ℕ) : ℕ → List (Slice ι) → List (Slice ι) → Prop
  | isoIn {w w' : List (Slice ι)} (h : IsoIn X a b w w') : Sheds X a b 0 w w'
  | loop {u v : List (Slice ι)} {c p : ℕ} (hu : Runs X a u c) (hp : p ≤ c) (hv : Runs X c v b) :
    Sheds X a b 1 (u ++ [Slice.min p, Slice.max p] ++ v) (u ++ v)
  | trans {k l : ℕ} {w w' w'' : List (Slice ι)} (h : Sheds X a b k w w')
    (h' : Sheds X a b l w' w'') : Sheds X a b (k + l) w w''

/-- After isotopies and the removal of closed strings the slices still fit one above the other,
between the same numbers of strands. -/
theorem Sheds.runs (h : Sheds X a b l w w') (hw : Runs X a w b) : Runs X a w' b := by
  induction h with
  | isoIn h => exact h.runs_iff.1 hw
  | loop hu _ hv => exact hu.append hv
  | trans _ _ ih₁ ih₂ => exact ih₂ (ih₁ hw)

/-- Isotopies and removals of closed strings may take place between two other lists of slices. -/
theorem Sheds.context (h : Sheds X a b l w w') {a' b' : ℕ} {u v : List (Slice ι)}
    (hu : Runs X a' u a) (hv : Runs X b v b') : Sheds X a' b' l (u ++ w ++ v) (u ++ w' ++ v) := by
  induction h with
  | isoIn h => exact .isoIn (h.context hu hv)
  | loop hu' hp hv' => simpa using Sheds.loop (hu.append hu') hp (hv'.append hv)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Isotopies and removals of closed strings may take place between further strands on the left and
on the right. -/
theorem Sheds.shift (h : Sheds X a b l w w') (p r : ℕ) :
    Sheds X (p + a + r) (p + b + r) l (sh p w) (sh p w') := by
  induction h with
  | isoIn h => exact .isoIn (h.shift p r)
  | @loop u v c q hu hq hv =>
    simpa using Sheds.loop (p := p + q) (hu.shift p r) (by omega) (hv.shift p r)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The arcs of a tree: those of its left part, and one arc over those of its right part. -/
def arcs : BinaryTree Unit → List (Slice ι)
  | .nil => []
  | .node _ s t => arcs s ++ arc (arcs t)

/-- The arcs of a tree with `n` nodes start from no strand and end with `2 n` strands. -/
theorem runs_arcs (X : ι → Colour) (t : BinaryTree Unit) : Runs X 0 (arcs t) (2 * t.numNodes) := by
  induction t with
  | nil => rfl
  | node _ s t hs ht =>
    have h := (runs_arc ht).sh_of (p := 0) (a' := 2 * s.numNodes)
      (b' := 2 * (s.numNodes + t.numNodes + 1)) (by omega) (by omega)
    exact hs.append (by rwa [sh_zero] at h)

/-- A minimum adds two strands. -/
theorem runs_min (X : ι → Colour) {p : ℕ} (hp : p ≤ a) : Runs X a [Slice.min p] (a + 2) :=
  ⟨hp, rfl⟩

/-- A tangle without discs consists of arcs and closed strings. -/
theorem exists_sheds_arcs [IsEmpty ι] (hw : Runs X 0 w b) :
    ∃ (t : BinaryTree Unit) (l : ℕ), 2 * t.numNodes = b ∧ Sheds X 0 b l w (arcs t) := by
  induction hN : w.length using Nat.strong_induction_on generalizing w b with
  | _ N ih =>
  subst hN
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · obtain rfl | ⟨u, s, rfl⟩ := w.eq_nil_or_concat'
    · exact ⟨.nil, 0, rfl, .isoIn (IsoIn.refl ..)⟩
    obtain ⟨c, hu, hs, hs'⟩ := hw.of_append
    have hs' : c - s.inp + s.out X = 0 := hs'
    cases s with
    | min p => exact absurd hs' (by simp [Slice.out])
    | disc p i => exact isEmptyElim i
    | max p =>
      obtain ⟨rfl, rfl⟩ : c = 2 ∧ p = 0 := by
        have : p + 2 ≤ c := hs
        simp only [Slice.inp, Slice.out] at hs'
        omega
      have hmax : Runs X 2 [.max 0] 0 := ⟨le_rfl, rfl⟩
      rcases hasArc_or_hasDisc hu Nat.zero_lt_two with
        ⟨x, y, m, n, q₀, hx, hy, -, hmn, hq, hlen, h⟩ | ⟨i, -⟩
      · obtain ⟨rfl, rfl, rfl⟩ : m = 0 ∧ n = 0 ∧ q₀ = 0 := by omega
        rw [sh_zero] at h
        obtain ⟨t, k, ht, hx'⟩ := ih _ (by simp; omega) hx rfl
        obtain ⟨t', k', ht', hy'⟩ := ih _ (by simp; omega) hy rfl
        obtain rfl : t' = .nil := by
          cases t' with
          | nil => rfl
          | node => exact absurd ht' (by simp [BinaryTree.numNodes])
        have h₁ := (hy'.shift 1 1).context (u := x ++ [.min 0]) (v := [.max 0])
          (hx.append (runs_min X le_rfl)) hmax
        have h₂ := (Sheds.loop hx le_rfl (show Runs X 0 [] 0 from rfl)).trans
          (by simpa using hx')
        refine ⟨t, 0 + (k' + (1 + k)), ht, (Sheds.isoIn (h.append_right hmax)).trans ?_⟩
        simpa [arc, arcs] using h₁.trans (by simpa [arcs] using h₂)
      · exact isEmptyElim i
  · rcases hasArc_or_hasDisc hw hb with
      ⟨x, y, m, n, q₀, hx, hy, -, hmn, hq, hlen, h⟩ | ⟨i, -⟩
    · obtain rfl : q₀ = 0 := by omega
      rw [sh_zero] at h
      obtain ⟨t, k, ht, hx'⟩ := ih _ (by omega) hx rfl
      obtain ⟨t', k', ht', hy'⟩ := ih _ (by omega) hy rfl
      have h₁ := hx'.context (u := []) (v := arc y) rfl
        (by simpa using (runs_arc hy).sh_of (p := 0) (a' := m) (b' := b) (by omega) (by omega))
      have h₂ := (hy'.shift 1 (m + 1)).context (u := arcs t ++ [.min 0]) (v := [])
        ((hx'.runs hx).append (by convert runs_min X (Nat.zero_le m) using 1; omega)) rfl
      refine ⟨.node () t t', 0 + (k + k'), by simp [BinaryTree.numNodes]; omega,
        (Sheds.isoIn h).trans (Sheds.trans (w' := arcs t ++ arc y) ?_ ?_)⟩
      · simpa using h₁
      · rw [show b = 1 + n + (m + 1) by omega]
        simpa [arc, arcs] using h₂
    · exact isEmptyElim i

/-! ### Tangles without discs -/

/-- A tangle without discs. -/
abbrev Plain (Y : Colour) : Type :=
  Picture (Empty.elim : Empty → Colour) Y

/-- The tangle without discs that has a given list of slices. -/
def Plain.mk {w : List (Slice Empty)} (hw : Runs Empty.elim 0 w (2 * Y.2)) : Plain Y where
  word := w
  valid := valid_iff.2 ⟨hw, nofun⟩
  nodup := by
    rw [List.eq_nil_iff_forall_not_mem (l := discs w) |>.2 nofun]
    exact List.nodup_nil
  mem := nofun

variable {P : Colour → Type u} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)] {O : Operations P}

/-- A tangle whose set of discs is empty, as a tangle without discs. -/
def toPlain [IsEmpty ι] (T : Picture X Y) : Plain Y :=
  cast (congrArg (fun X' => Picture X' Y) (Subsingleton.elim _ _))
    (T.relabel (Equiv.equivOfIsEmpty Empty ι))

/-- A tangle whose set of discs is empty has the same value as a tangle without discs. -/
theorem act_toPlain [IsEmpty ι] (hO : IsPlanarAlgebra O) (T : Picture X Y) (x : ∀ i, P (X i)) :
    O.act (toPlain T) nofun = O.act T x := by
  rw [← hO.act_relabel T (Equiv.equivOfIsEmpty Empty ι) x]
  have h : ∀ {X' : Empty → Colour} (e : X' = Empty.elim) (T' : Picture X' Y) (x' : ∀ i, P (X' i)),
      O.act (cast (congrArg (fun X' => Picture X' Y) e) T' : Plain Y) nofun = O.act T' x' := by
    rintro _ rfl T' x'
    exact congrArg _ (funext nofun)
  exact h (Subsingleton.elim _ _) _ _

/-- A tangle filled with tangles without discs. -/
def fill (T : Picture X Y) (S : ∀ i, Plain (X i)) : Plain Y :=
  have : IsEmpty (Σ _ : ι, Empty) := ⟨fun q => q.2.elim⟩
  toPlain (T.glue S)

/-- A tangle filled with tangles without discs has the value of its operation on their values. -/
theorem act_fill (hO : IsPlanarAlgebra O) (T : Picture X Y) (S : ∀ i, Plain (X i)) :
    O.act (fill T S) nofun = O.act T fun i => O.act (S i) nofun := by
  have : IsEmpty (Σ _ : ι, Empty) := ⟨fun q => q.2.elim⟩
  refine (act_toPlain hO (T.glue S) fun q => q.2.elim).trans ?_
  rw [hO.act_glue]
  exact congrArg _ (funext fun i => congrArg _ (funext nofun))

/-- Taking away `l` closed strings divides the value of a tangle by the `l`-th power of the loop
value. -/
theorem Sheds.act_eq (hO : IsPlanarAlgebra O) {δ : ℂ} (hδ : HasLoopValue O δ) {T T' : Plain Y}
    (h : Sheds Empty.elim 0 (2 * Y.2) l T.word T'.word) :
    O.act T nofun = δ ^ l • O.act T' nofun := by
  obtain ⟨w, hw⟩ : ∃ w, T.word = w := ⟨_, rfl⟩
  obtain ⟨w', hw'⟩ : ∃ w, T'.word = w := ⟨_, rfl⟩
  rw [hw, hw'] at h
  induction h generalizing T T' with
  | isoIn h =>
    subst hw hw'
    rw [pow_zero, one_smul, hO.isotopic (isotopic_iff.2 h)]
  | loop hu hp hv => rw [pow_one, hδ T' T _ _ _ hw hw']
  | @trans k l w₁ w₂ w₃ h₁ h₂ ih₁ ih₂ =>
    subst hw
    rw [ih₁ (T' := Plain.mk (h₁.runs (valid_iff.1 T.valid).1)) rfl rfl, ih₂ rfl hw', pow_add,
      mul_smul]

/-- The tangle without discs whose strings are the arcs of a tree. -/
def arcTangle (c : Colour) (t : BinaryTree.treesOfNumNodesEq c.2) : Plain c :=
  Plain.mk (w := arcs t.1) (by
    have h := runs_arcs (Empty.elim : Empty → Colour) t.1
    rwa [BinaryTree.mem_treesOfNumNodesEq.1 t.2] at h)

/-- A tangle without discs becomes the tangle of the arcs of a tree by isotopies and the removal of
closed strings. -/
theorem exists_sheds_arcTangle (T : Plain Y) : ∃ (t : BinaryTree.treesOfNumNodesEq Y.2) (l : ℕ),
    Sheds Empty.elim 0 (2 * Y.2) l T.word (arcTangle Y t).word := by
  obtain ⟨t, l, ht, h⟩ := exists_sheds_arcs (valid_iff.1 T.valid).1
  exact ⟨⟨t, BinaryTree.mem_treesOfNumNodesEq.2 (by omega)⟩, l, h⟩

/-! ### The Temperley–Lieb planar algebra -/

/-- A tangle filled with values of tangles without discs has such a value. -/
theorem exists_act_plain (hO : IsPlanarAlgebra O) (T : Picture X Y) {x : ∀ i, P (X i)}
    (h : ∀ i, ∃ S : Plain (X i), O.act S nofun = x i) :
    ∃ S : Plain Y, O.act S nofun = O.act T x := by
  choose S hS using h
  exact ⟨fill T S, (act_fill hO T S).trans (congrArg _ (funext hS))⟩

/-- The Temperley–Lieb planar algebra `TL(δ)` is a planar ∗-algebra with loop value `δ`. -/
theorem isPlanarStarAlgebra_temperleyLieb (δ : ℝ) :
    IsPlanarStarAlgebra (temperleyLieb δ) ∧ HasLoopValue (temperleyLieb δ) (δ : ℂ) :=
  (starCalculus δ).isPlanarStarAlgebra (temperleyLieb δ) (fun c => boxEmb (2 * c.2))
    (fun _ => boxEmb_injective _) (fun _ => boxEmb_mem)
    (fun T z => boxEmb_stackWord δ z T.word T.valid _) fun _ => boxEmb_star δ

/-- The shading plays no role for the value of a list of slices. -/
theorem stackWord_shading (δ : ℝ) (x : ∀ i, TemperleyLiebSpace (X i)) {s s' : Bool}
    (h : Valid X s a w b) (h' : Valid X s' a w b) (v : Diagram 0 a →₀ ℂ) :
    stackWord δ x a w b h v = stackWord δ x a w b h' v := by
  induction w generalizing a with
  | nil => rfl
  | cons g w ih => exact ih h.2 h'.2 _

/-- The Temperley–Lieb planar algebra is spanned by the values of tangles without discs. -/
theorem span_plain (δ : ℝ) (c : Colour) :
    Submodule.span ℂ (Set.range fun T : Plain c => (temperleyLieb δ).act T nofun) = ⊤ := by
  obtain ⟨s, n⟩ := c
  have hO := (isPlanarStarAlgebra_temperleyLieb δ).1.toIsPlanarAlgebra
  have M := boxModel_temperleyLieb δ
  have hgen : ∀ (d i n : ℕ) (hi : i + 1 < n), i + 2 + d = n → ∃ T : Plain (false, n),
      (temperleyLieb δ).act T nofun = (M.toTL n).symm (TL.gen ℂ (δ : ℂ) i hi) := by
    intro d
    induction d with
    | zero =>
      rintro i _ hi rfl
      exact ⟨_, (LinearEquiv.symm_apply_eq _).2 (M.toTL_capCup i nofun).symm |>.symm⟩
    | succ d ih =>
      rintro i _ hi rfl
      have h := M.toTL_incl ((M.toTL _).symm (TL.gen ℂ (δ : ℂ) i (by omega : i + 1 < i + 2 + d)))
      rw [LinearEquiv.apply_symm_apply, TL.addStrand_gen] at h
      obtain ⟨T, hT⟩ := exists_act_plain hO (Picture.incl false (i + 2 + d)) fun _ =>
        ih i _ (by omega) rfl
      exact ⟨T, hT.trans ((LinearEquiv.symm_apply_eq _).2 h.symm).symm⟩
  have hbasis : ∀ D : Diagram n n, ∃ T : Plain (false, n),
      (temperleyLieb δ).act T nofun = (M.toTL n).symm (TL.basis ℂ (δ : ℂ) n D) := by
    intro D
    induction D using Diagram.induction_cupCap with
    | hid =>
      rw [TL.basis_id]
      exact ⟨_, (LinearEquiv.symm_apply_eq _).2 (M.toTL_unit n).symm |>.symm⟩
    | hstep d i hi ih hloop =>
      have e : TL.gen ℂ (δ : ℂ) i hi * TL.basis ℂ (δ : ℂ) n d =
          TL.basis ℂ (δ : ℂ) n (d.comp (Diagram.cupCap i hi)) := by
        rw [TL.gen_eq, TL.basis_mul_basis, hloop, pow_zero, one_smul]
      have h := M.toTL_mul ((M.toTL n).symm (TL.gen ℂ (δ : ℂ) i hi))
        ((M.toTL n).symm (TL.basis ℂ (δ : ℂ) n d))
      rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, e] at h
      rw [(LinearEquiv.symm_apply_eq _).2 h.symm]
      refine exists_act_plain hO _ fun b => ?_
      cases b
      · exact hgen _ _ _ _ (by omega : i + 2 + (n - (i + 2)) = n)
      · exact ih
  refine top_le_iff.1 fun x _ => ?_
  rw [← (M.toTL n).symm_apply_apply x]
  refine TL.induction_on (P := fun y => (M.toTL n).symm y ∈ Submodule.span ℂ _) (M.toTL n x) ?_
    (fun D => ?_) ?_ ?_
  · rw [map_zero]
    exact zero_mem _
  · obtain ⟨T, hT⟩ := hbasis D
    refine Submodule.subset_span ⟨Plain.mk (valid_iff.1 T.valid).1, Eq.trans ?_ hT⟩
    exact stackWord_shading δ _ _ _ _
  · intro x y hx hy
    rw [map_add]
    exact add_mem hx hy
  · intro r x hx
    rw [map_smul]
    exact Submodule.smul_mem _ r hx

/-- The arcs of trees are a basis of the Temperley–Lieb planar algebra. -/
def arcBasis (δ : ℝ) (c : Colour) :
    Module.Basis (BinaryTree.treesOfNumNodesEq c.2) ℂ (TemperleyLiebSpace c) :=
  basisOfTopLeSpanOfCardEqFinrank (fun t => (temperleyLieb δ).act (arcTangle c t) nofun)
    (by
      rw [← span_plain δ c, Submodule.span_le]
      rintro _ ⟨T, rfl⟩
      obtain ⟨t, l, h⟩ := exists_sheds_arcTangle T
      have hO := isPlanarStarAlgebra_temperleyLieb δ
      rw [SetLike.mem_coe]
      beta_reduce
      rw [h.act_eq hO.1.toIsPlanarAlgebra hO.2]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩))
    (by
      rw [Module.finrank_finsupp_self, card_diagram, if_pos ⟨c.2, by omega⟩, Fintype.card_coe,
        BinaryTree.treesOfNumNodesEq_card_eq_catalan]
      congr 1
      omega)

/-- The basis vector of a tree is the value of the tangle of its arcs. -/
@[simp]
theorem arcBasis_apply (δ : ℝ) (c : Colour) (t : BinaryTree.treesOfNumNodesEq c.2) :
    arcBasis δ c t = (temperleyLieb δ).act (arcTangle c t) nofun := by
  simp [arcBasis]

/-! ### The canonical map -/

variable {δ : ℝ}

/-- The canonical map: a tangle which consists of arcs goes to the value of this tangle. -/
def canonicalMap (O : Operations P) (δ : ℝ) (c : Colour) : TemperleyLiebSpace c →ₗ[ℂ] P c :=
  (arcBasis δ c).constr ℂ fun t => O.act (arcTangle c t) nofun

/-- The canonical map takes the value of the tangle of the arcs of a tree to the value of the same
tangle. -/
theorem canonicalMap_arcTangle (c : Colour) (t : BinaryTree.treesOfNumNodesEq c.2) :
    canonicalMap O δ c ((temperleyLieb δ).act (arcTangle c t) nofun) =
      O.act (arcTangle c t) nofun := by
  rw [← arcBasis_apply, canonicalMap, Module.Basis.constr_basis]

/-- The canonical map takes the value of every tangle without discs to the value of the same
tangle. -/
theorem canonicalMap_plain (hO : IsPlanarAlgebra O) (hδ : HasLoopValue O (δ : ℂ)) (T : Plain Y) :
    canonicalMap O δ Y ((temperleyLieb δ).act T nofun) = O.act T nofun := by
  obtain ⟨t, l, h⟩ := exists_sheds_arcTangle T
  have hTL := isPlanarStarAlgebra_temperleyLieb δ
  rw [h.act_eq hTL.1.toIsPlanarAlgebra hTL.2, h.act_eq hO hδ, map_smul, canonicalMap_arcTangle]

/-- The canonical map is compatible with the operations of all tangles. -/
theorem canonicalMap_act (hO : IsPlanarAlgebra O) (hδ : HasLoopValue O (δ : ℂ)) (T : Picture X Y)
    (x : ∀ i, TemperleyLiebSpace (X i)) :
    canonicalMap O δ Y ((temperleyLieb δ).act T x) =
      O.act T fun i => canonicalMap O δ (X i) (x i) := by
  have : Finite ι :=
    Set.finite_univ_iff.1 ((discs T.word).finite_toSet.subset fun i _ => T.mem i)
  have hTL := (isPlanarStarAlgebra_temperleyLieb δ).1.toIsPlanarAlgebra
  obtain ⟨f, hf⟩ := hTL.multilinear T
  obtain ⟨g, hg⟩ := hO.multilinear T
  have key : (canonicalMap O δ Y).compMultilinearMap f =
      g.compLinearMap fun i => canonicalMap O δ (X i) := by
    refine Module.Basis.ext_multilinear (fun i => arcBasis δ (X i)) fun t => ?_
    simp only [LinearMap.compMultilinearMap_apply, MultilinearMap.compLinearMap_apply, hf, hg,
      arcBasis_apply, canonicalMap_arcTangle]
    rw [← act_fill hTL, canonicalMap_plain hO hδ, act_fill hO]
  simpa [hf, hg] using DFunLike.congr_fun key x

/-- The canonical map to a planar ∗-algebra is compatible with the involutions. -/
theorem canonicalMap_star (hO : IsPlanarStarAlgebra O) (hδ : HasLoopValue O (δ : ℂ))
    (x : TemperleyLiebSpace Y) :
    canonicalMap O δ Y ((temperleyLieb δ).star x) = O.star (canonicalMap O δ Y x) := by
  have hTL := (isPlanarStarAlgebra_temperleyLieb δ).1
  have hx : x ∈ Submodule.span ℂ (Set.range fun T : Plain Y => (temperleyLieb δ).act T nofun) := by
    rw [span_plain]
    trivial
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨T, rfl⟩ := h
    beta_reduce
    rw [canonicalMap_plain hO.toIsPlanarAlgebra hδ, ← hTL.act_mirror, ← hO.act_mirror,
      canonicalMap_act hO.toIsPlanarAlgebra hδ]
    exact congrArg _ (funext nofun)
  | zero =>
    rw [PlanarEmbedding.star_zero_eq hTL, map_zero, PlanarEmbedding.star_zero_eq hO]
  | add x y _ _ hx hy => rw [hTL.star_add, map_add, hx, hy, map_add, hO.star_add]
  | smul r x _ hx => rw [hTL.star_smul, map_smul, hx, map_smul, hO.star_smul]

/-- **The canonical map.** To every planar algebra with loop value `δ` there is exactly one map of
planar algebras from the Temperley–Lieb planar algebra. -/
theorem existsUnique_map (hO : IsPlanarAlgebra O) (hδ : HasLoopValue O (δ : ℂ)) :
    ∃! Φ : ∀ c, TemperleyLiebSpace c →ₗ[ℂ] P c, ∀ {ι : Type} {X : ι → Colour} {Y : Colour}
      (T : Picture X Y) (x : ∀ i, TemperleyLiebSpace (X i)),
      Φ Y ((temperleyLieb δ).act T x) = O.act T fun i => Φ (X i) (x i) := by
  refine ⟨canonicalMap O δ, canonicalMap_act hO hδ, fun Φ h => funext fun c => ?_⟩
  refine (arcBasis δ c).ext fun t => ?_
  rw [arcBasis_apply, canonicalMap_arcTangle, h]
  exact congrArg _ (funext nofun)

/-- To every planar ∗-algebra with loop value `δ` there is exactly one homomorphism of planar
∗-algebras from the Temperley–Lieb planar algebra. -/
theorem existsUnique_isStarHom (hO : IsPlanarStarAlgebra O) (hδ : HasLoopValue O (δ : ℂ)) :
    ∃! Φ : ∀ c, TemperleyLiebSpace c →ₗ[ℂ] P c, IsStarHom (temperleyLieb δ) O Φ :=
  ⟨canonicalMap O δ, ⟨canonicalMap_act hO.toIsPlanarAlgebra hδ, canonicalMap_star hO hδ⟩,
    fun _ hΦ => (existsUnique_map hO.toIsPlanarAlgebra hδ).unique hΦ.1
      (canonicalMap_act hO.toIsPlanarAlgebra hδ)⟩

/-! ### The value of one circle -/

/-- One closed string in a region of shading `s`. -/
def circle (s : Bool) : Plain (s, 0) :=
  Plain.mk (w := [Slice.min 0, Slice.max 0]) ⟨le_rfl, le_rfl, rfl⟩

open PlanarEmbedding

/-- When one closed string is `d` times the empty diagram, so is one next to other strands. -/
theorem towerCap_towerCup (hO : IsPlanarAlgebra O) {d : ℂ}
    (h : ∀ s, O.act (circle s) nofun = d • O.empty s) {s : Bool} {k p : ℕ} (hp : p ≤ 2 * k)
    (z : P (s, k)) :
    towerCap hO p (towerCup hO p (towerSingle (c := (s, k)) z)) =
      d • towerSingle (c := (s, k)) z := by
  have h₁ := towerIns_act hO hp rfl (circle _) (Picture.one (s, k)) nofun fun _ => z
  have h₂ := towerIns_act hO hp rfl (Picture.empty _) (Picture.one (s, k)) nofun fun _ => z
  rw [h, map_smul, map_smul, LinearMap.smul_apply] at h₁
  have h₃ := (congrArg (d • ·) h₂).symm.trans h₁
  have e : towerIns hO 0 (towerSingle z) (towerUnit O s) = towerSingle (c := (s, k)) z :=
    towerIns_unit hO z
  refine Eq.symm (Eq.trans ?_ (h₃.trans ?_))
  · exact congrArg (d • ·) e.symm
  · exact congrArg (fun y => towerCap hO p (towerCup hO p y)) e

/-- A slice takes elements on the points below it to elements on the points above it. -/
theorem towerStep_mem (hO : IsPlanarAlgebra O) (x : ∀ i, P (X i)) {s : Bool} {g : Slice ι}
    (hg : g.Fits X s a) {y : Tower P s} (hy : y ∈ towerGr P s a) :
    towerStep hO x y g ∈ towerGr P s (a - g.inp + g.out X) := by
  rcases tower_cases hy with rfl | ⟨k, z, rfl, rfl⟩
  · have : towerStep hO x (0 : Tower P s) g = 0 := by cases g <;> simp [towerStep]
    rw [this]
    exact zero_mem _
  cases g with
  | min p =>
    show towerCup hO p _ ∈ _
    rw [towerCup_single hO hg]
    exact towerSingle_mem (c := (s, k + 1)) _
  | max p =>
    have hp : p + 2 ≤ 2 * k := hg
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    show towerCap hO p _ ∈ _
    rw [towerCap_single hO (by omega : p ≤ 2 * k)]
    exact towerSingle_mem (c := (s, k)) _
  | disc p i =>
    have hp : p ≤ 2 * k ∧ ShadedPlanar.shade s p = (X i).1 := hg
    have h₁ : towerStep hO x (towerSingle z) (Slice.disc p i) = _ :=
      towerIns_single hO hp.1 hp.2.symm (x i) z
    have h₂ := towerSingle_mem (P := P) (c := (s, k + (X i).2))
    rw [h₁, show 2 * k - (Slice.disc p i).inp + (Slice.disc p i).out X = 2 * (k + (X i).2) from
      (mul_add _ _ _).symm]
    exact h₂ _

/-- A list of slices takes elements on the points below it to elements on the points above it. -/
theorem foldl_mem (hO : IsPlanarAlgebra O) (x : ∀ i, P (X i)) {s : Bool} (hw : Valid X s a w b)
    {y : Tower P s} (hy : y ∈ towerGr P s a) : w.foldl (towerStep hO x) y ∈ towerGr P s b := by
  induction w generalizing a y with
  | nil => cases hw; exact hy
  | cons g w ih => exact ih hw.2 (towerStep_mem hO x hw.1 hy)

/-- The operation of a list of slices commutes with scalars. -/
theorem foldl_smul (hO : IsPlanarAlgebra O) (x : ∀ i, P (X i)) {s : Bool} (d : ℂ) (y : Tower P s) :
    w.foldl (towerStep hO x) (d • y) = d • w.foldl (towerStep hO x) y := by
  induction w generalizing y with
  | nil => rfl
  | cons g w ih =>
    have : towerStep hO x (d • y) g = d • towerStep hO x y g := by cases g <;> simp [towerStep]
    rw [List.foldl_cons, this, ih, List.foldl_cons]

/-- The loop value may be read off one closed string in the plane, for both shadings. -/
theorem hasLoopValue_iff (hO : IsPlanarAlgebra O) (d : ℂ) :
    HasLoopValue O d ↔ ∀ s, O.act (circle s) nofun = d • O.empty s := by
  refine ⟨fun h s => h (Picture.empty s) (circle s) [] [] 0 rfl rfl nofun,
    fun h ι X Y T T' u v p hT' hT x => ?_⟩
  have hv := T'.valid
  rw [hT', List.append_assoc] at hv
  obtain ⟨b, hu, hp, -⟩ := valid_of_append hv
  have key : ∀ y ∈ towerGr P Y.1 b, towerCap hO p (towerCup hO p y) = d • y := by
    intro y hy
    rcases tower_cases hy with rfl | ⟨k, z, rfl, rfl⟩
    · simp
    · exact towerCap_towerCup hO h hp z
  refine towerSingle_injective ?_
  rw [map_smul, single_act_eq_towerWord hO, single_act_eq_towerWord hO, hT, hT', towerWord,
    towerWord, List.foldl_append, List.foldl_append, List.foldl_append, ← foldl_smul]
  exact congrArg (v.foldl (towerStep hO x))
    (key _ (foldl_mem hO x hu (towerSingle_mem (c := (Y.1, 0)) (O.empty Y.1))))

/-- **The universal property is the loop value.** A planar algebra has the loop value `δ` exactly
when the Temperley–Lieb planar algebra at `δ` maps to it. -/
theorem hasLoopValue_iff_exists_map (hO : IsPlanarAlgebra O) (δ : ℝ) : HasLoopValue O (δ : ℂ) ↔
    ∃ Φ : ∀ c, TemperleyLiebSpace c →ₗ[ℂ] P c, ∀ {ι : Type} {X : ι → Colour} {Y : Colour}
      (T : Picture X Y) (x : ∀ i, TemperleyLiebSpace (X i)),
      Φ Y ((temperleyLieb δ).act T x) = O.act T fun i => Φ (X i) (x i) := by
  refine ⟨fun h => (existsUnique_map hO h).exists, fun ⟨Φ, h⟩ => ?_⟩
  have hTL := isPlanarStarAlgebra_temperleyLieb δ
  have key : ∀ {Y : Colour} (T : Plain Y), Φ Y ((temperleyLieb δ).act T nofun) = O.act T nofun :=
    fun T => (h T nofun).trans (congrArg _ (funext nofun))
  refine (hasLoopValue_iff hO _).2 fun s => ?_
  rw [← key, (hasLoopValue_iff hTL.1.toIsPlanarAlgebra _).1 hTL.2 s, map_smul]
  exact congrArg _ (key _)

/-! ### Subfactor planar algebras -/

section Subfactor

open Checks.PrincipalGraph Module SubfactorCalculus BipartiteMultigraph
open DartWalk (endV endV_cons endV_nil)

/-- The weights of the ends of the walks of length `n` from a vertex add up to the `n`-th power of
the loop value times its weight. -/
theorem sum_walks_lam {W : Bool → Type*} [∀ s, AddCommGroup (W s)] [∀ s, Module ℂ (W s)]
    {K : SubfactorCalculus W} {Vtx : ℕ → Type*} (S : VertexSystem K Vtx) (v : Σ n, Vtx n) (n : ℕ) :
    ∑ l ∈ walks S v n, S.lam (endV S.tgt v l) = K.δ ^ n * S.lam v := by
  induction n generalizing v with
  | zero => simp [walks]
  | succ n ih =>
    rw [sum_walks_succ]
    simp only [endV_cons, ih]
    rw [← Finset.mul_sum, sum_darts_lam, pow_succ, mul_assoc]

/-- The dimension of `P (+, n)` is at most the `2 n`-th power of the loop value. -/
theorem finrank_le (h : IsSubfactor O δ) (n : ℕ) :
    (finrank ℂ (P (false, n)) : ℝ) ≤ δ ^ (2 * n) := by
  classical
  let S := graphVertexSystem h
  let v := (O.principalGraph h).2
  let f := (graphDartEquiv h).listEquivOfEquiv
  let D := (walks S v (2 * n)).filter fun l => endV S.tgt v l = v
  have hpos : ∀ w, 0 < S.lam w := S.lam_pos
  have hle : finrank ℂ (P (false, n)) ≤ D.card := by
    have hf : ∀ l : {l : (O.principalGraph h).1.Loop (false, n) // l.1.1 = v},
        f.symm l.1.1.2 ∈ D := by
      rintro ⟨⟨⟨w, l⟩, h₀, h₁, h₂⟩, hw⟩
      obtain rfl : w = v := hw
      have h₃ : (f.symm l).map (toGraphDart h) = l := f.apply_symm_apply l
      obtain ⟨h₄, h₅⟩ := (isPath_map_iff h (v := v) (w := v)).1 (h₃.symm ▸ h₂)
      refine Finset.mem_filter.2 ⟨mem_walks.2 ⟨?_, h₄⟩, h₅⟩
      rw [← List.length_map (toGraphDart h), h₃]
      exact h₁
    rw [finrank_eq_natCard_loop h, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    refine Nat.card_le_card_of_injective (fun l => (⟨_, hf l⟩ : D)) fun l l' e => ?_
    have h₁ := f.symm.injective (congrArg Subtype.val e)
    exact Subtype.ext (Subtype.ext (Prod.ext (l.2.trans l'.2.symm) h₁))
  have h₁ : (D.card : ℝ) * S.lam v ≤ δ ^ (2 * n) * S.lam v :=
    calc (D.card : ℝ) * S.lam v = ∑ l ∈ D, S.lam (endV S.tgt v l) := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_congr rfl fun l hl => by rw [(Finset.mem_filter.1 hl).2]
      _ ≤ ∑ l ∈ walks S v (2 * n), S.lam (endV S.tgt v l) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun l _ _ => (hpos _).le
      _ = δ ^ (2 * n) * S.lam v := sum_walks_lam S v (2 * n)
  exact (Nat.cast_le.2 hle).trans (le_of_mul_le_mul_right h₁ (hpos v))

/-- **The canonical map to a subfactor planar algebra is injective exactly if `δ ≥ 2`.** -/
theorem injective_iff (h : IsSubfactor O δ) {Φ : ∀ c, TemperleyLiebSpace c →ₗ[ℂ] P c}
    (hΦ : IsStarHom (temperleyLieb δ) O Φ) : (∀ c, Function.Injective (Φ c)) ↔ 2 ≤ δ := by
  constructor
  · intro hinj
    by_contra! hδ
    have hδ₀ : 0 < δ ^ 2 := by have := h.pos_delta; positivity
    have h₁ : ∀ n : ℕ, 0 < n → (4 / δ ^ 2) ^ n ≤ 4 * (n : ℝ) ^ 2 := by
      intro n hn
      have : FiniteDimensional ℂ (P (false, n)) := h.finiteDimensional _
      have h₂ := LinearMap.finrank_le_finrank_of_injective (hinj (false, n))
      rw [finrank_eq_card_basis (arcBasis δ (false, n)), Fintype.card_coe,
        BinaryTree.treesOfNumNodesEq_card_eq_catalan] at h₂
      have h₃ : (catalan n : ℝ) ≤ (δ ^ 2) ^ n := by
        rw [← pow_mul]
        exact (Nat.cast_le.2 h₂).trans (finrank_le h n)
      have h₄ : (4 : ℝ) ^ n ≤ 2 * n * ((n + 1) * catalan n) := by
        have := Nat.four_pow_le_two_mul_self_mul_centralBinom n hn
        rw [← succ_mul_catalan_eq_centralBinom] at this
        exact_mod_cast this
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      rw [div_pow, div_le_iff₀ (by positivity)]
      rw [← mul_assoc] at h₄
      exact h₄.trans (mul_le_mul (by nlinarith) h₃ (by positivity) (by positivity))
    have h₂ : 1 < 4 / δ ^ 2 := by
      rw [one_lt_div hδ₀]
      nlinarith [h.pos_delta]
    obtain ⟨n, h₃, hn⟩ := (((tendsto_pow_const_div_const_pow_of_one_lt 2 h₂).eventually_lt_const
      (by norm_num : (0 : ℝ) < 1 / 4)).and (Filter.eventually_gt_atTop 0)).exists
    rw [div_lt_iff₀ (by positivity)] at h₃
    linarith [h₁ n hn]
  · intro hδ c
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    by_contra! hne
    obtain ⟨s, n⟩ := c
    obtain ⟨r, hr, e⟩ := rightTrace_star_mul_self_pos hδ s n x hne
    have hTL := isSubfactor_temperleyLieb hδ
    obtain ⟨a, ha⟩ := hTL.exists_smul_empty s ((temperleyLieb δ).act (Picture.closeRight s n)
      fun _ => (temperleyLieb δ).mul ((temperleyLieb δ).star x) x)
    obtain rfl : a = r := (scalar_eq hTL ha).symm.trans e
    have h₁ := congrArg (Φ (s, 0)) ha
    have h₂ : Φ (s, n) ((temperleyLieb δ).mul ((temperleyLieb δ).star x) x) = 0 := by
      obtain ⟨f, hf⟩ := h.multilinear (Picture.mul s n)
      rw [Operations.mul, hΦ.1, ← hf]
      exact f.map_coord_zero true hx
    obtain ⟨f, hf⟩ := h.multilinear (Picture.closeRight s n)
    rw [map_smul, hΦ.1, ← hf, f.map_coord_zero () h₂, Operations.empty, hΦ.1] at h₁
    rcases smul_eq_zero.1 h₁ with h₃ | h₃
    · exact hr.ne' (by exact_mod_cast h₃)
    · exact h.empty_ne_zero s ((congrArg _ (funext nofun)).trans h₃)

end Subfactor

end Checks.ShadedAlgebra
