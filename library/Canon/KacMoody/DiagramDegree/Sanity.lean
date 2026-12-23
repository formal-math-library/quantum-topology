/-
Tests for the degree of Khovanov–Lauda diagrams.
-/
import Canon.KacMoody.DiagramDegree
import Canon.KacMoody.Grading
import Canon.Lemmas.Bicategory.PresentedCharacter
import Canon.RepresentationTheory.Categorification.KLR.Diagram
import Mathlib.Tactic.FieldSimp

/-!
# Tests for the degree of Khovanov–Lauda diagrams

* The free 2-category `Ũ`: its objects are the weights, its 1-morphisms are the words, the
  elementary diagrams are 2-morphisms between the expected words, and no relation holds: a dot
  is not a scalar, and a zigzag is not an identity.
* The degrees of the elementary diagrams, as the only degrees in which they are homogeneous;
  the values for `sl₂`; the degrees in terms of a bilinear form on the weights.
* The degree of a diagram is the sum of the degrees of its pieces, and its only degree: bubbles,
  the zigzag.
* A crossing of an upward and a downward strand is a diagram without critical points. The rotated
  crossing of two upward strands, between a cup and a cap, is a different diagram of the same
  degree.
* The generators of the 2-category `KacMoody.U` of Khovanov and Lauda are elementary diagrams,
  with the degrees that the grading of `U` gives them.
* Reflection in a vertical line carries the elementary diagrams, each exactly once, to the pieces
  and left-hand weights of the 2-category `KLR.UTilde`, and keeps their degrees.
-/

namespace KacMoody.UTilde.Sanity

universe u v w

open CategoryTheory PresentedBicategory
open scoped Bicategory

variable {I : Type u} {X : Type v} [AddCommGroup X] (k : Type w) [CommRing k] (α : I → X)
  (C : QuantumGroup.CartanDatum I) (h : I → X →+ ℤ) (hα : ∀ i j, h i (α j) = C.cartan i j)

/-! ### The free 2-category -/

/-- The objects of `Ũ` are the weights, each exactly once. -/
theorem as_bijective : Function.Bijective (as : UTilde k α → X) :=
  ⟨fun a b hab => show mk a.as = mk b.as from congrArg mk hab, fun x => ⟨mk x, rfl⟩⟩

/-- A word in the letters `E_i`, `F_i` carries the weight `μ` to `μ` plus the sum of the roots
`α_i` of its letters `E_i` minus the sum of the roots of its letters `F_i`. -/
theorem wordAct_eq (w : List (Letter I)) (mu : X) :
    wordAct (act α) w mu = mu + (w.map fun l => ((l.1 : ℤˣ) : ℤ) • α l.2).sum := by
  induction w with
  | nil => simp
  | cons l w ih =>
    rw [wordAct_cons, ih, List.map_cons, List.sum_cons]
    simp only [act]
    abel

/-- The 1-morphisms of `Ũ` from `μ` to `ν` are the words `w` with
`ν = μ + ∑ ± α_i`, the sum over the letters of `w`. -/
theorem exists_hom_val_eq_iff (mu nu : X) (w : List (Letter I)) :
    (∃ f : (mk mu : UTilde k α) ⟶ mk nu, f.1 = w) ↔
      nu = mu + (w.map fun l => ((l.1 : ℤˣ) : ℤ) • α l.2).sum := by
  rw [← wordAct_eq]
  exact ⟨fun ⟨f, hf⟩ => hf ▸ f.2.symm, fun hw => ⟨homMk w hw.symm, rfl⟩⟩

/-- The region outside a cup or a cap: for the cup `∅ → E_i F_i` and the cap `E_i F_i → ∅` that
enclose the weight `λ` it has weight `λ + α_i`, and for the cup `∅ → F_i E_i` and the cap
`F_i E_i → ∅` that enclose the weight `λ` it has weight `λ - α_i`. -/
theorem reg_cup_cap (i : I) (lam : X) :
    KLPiece.reg α (Sum.inr (Sum.inr (Sum.inl (1, i, lam)))) = lam + α i ∧
      KLPiece.reg α (Sum.inr (Sum.inr (Sum.inr (1, i, lam)))) = lam + α i ∧
      KLPiece.reg α (Sum.inr (Sum.inr (Sum.inl (-1, i, lam)))) = lam - α i ∧
      KLPiece.reg α (Sum.inr (Sum.inr (Sum.inr (-1, i, lam)))) = lam - α i := by
  simp [KLPiece.reg, act, sub_eq_add_neg]

/-- In the word `(s, i) (-s, i)` at which a cup ends and a cap starts, read over the weight of
the region outside, the region between the two strands has the weight `λ` that labels the cup
or the cap: this is the region that it encloses. -/
theorem act_neg_reg (s : ℤˣ) (i : I) (lam : X) :
    act α (-s, i) (KLPiece.reg α (Sum.inr (Sum.inr (Sum.inl (s, i, lam))))) = lam ∧
      act α (-s, i) (KLPiece.reg α (Sum.inr (Sum.inr (Sum.inr (s, i, lam))))) = lam := by
  simp [KLPiece.reg, act]

/-- The word `(s, i) (-s, i)` carries every weight to itself. -/
theorem wordAct_pair (s : ℤˣ) (i : I) (mu : X) :
    wordAct (act α) [(s, i), (-s, i)] mu = mu := by
  simp [wordAct, act]

/-- The words `a b` and `b a` of two letters carry a weight to the same weight. -/
theorem wordAct_swap (a b : Letter I) (mu : X) :
    wordAct (act α) [b, a] mu = wordAct (act α) [a, b] mu := by
  simp only [wordAct, List.foldr_cons, List.foldr_nil, act]
  abel

/-- A dot is a diagram from the one-letter word `(s, i)` to itself, over the weight on its
right. -/
theorem isDiag_dot (s : ℤˣ) (i : I) (mu : X) :
    IsDiag (act α) (KLPiece.reg α) KLPiece.dom KLPiece.cod mu [(s, i)] [(s, i)]
      [([], Sum.inl (s, i, mu), [])] :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- A crossing of any two strands `a` and `b` is a diagram from the word `a b` to the word `b a`,
over the weight on its right. -/
theorem isDiag_cross (a b : Letter I) (mu : X) :
    IsDiag (act α) (KLPiece.reg α) KLPiece.dom KLPiece.cod mu [a, b] [b, a]
      [([], Sum.inr (Sum.inl (a, b, mu)), [])] :=
  ⟨rfl, (wordAct_swap α a b mu).symm, rfl, rfl⟩

/-- The cup that encloses the weight `λ` is a diagram from the empty word to the word
`(s, i) (-s, i)`, over the weight `λ + s α_i` of the region outside. -/
theorem isDiag_cup (s : ℤˣ) (i : I) (lam : X) :
    IsDiag (act α) (KLPiece.reg α) KLPiece.dom KLPiece.cod (act α (s, i) lam) []
      [(s, i), (-s, i)] [([], Sum.inr (Sum.inr (Sum.inl (s, i, lam))), [])] :=
  ⟨rfl, (wordAct_pair α s i _).symm, rfl, rfl⟩

/-- The cap that encloses the weight `λ` is a diagram from the word `(s, i) (-s, i)` to the
empty word, over the weight `λ + s α_i` of the region outside. -/
theorem isDiag_cap (s : ℤˣ) (i : I) (lam : X) :
    IsDiag (act α) (KLPiece.reg α) KLPiece.dom KLPiece.cod (act α (s, i) lam)
      [(s, i), (-s, i)] [] [([], Sum.inr (Sum.inr (Sum.inr (s, i, lam))), [])] :=
  ⟨rfl, wordAct_pair α s i _, rfl, rfl⟩

/-- The 1-morphism of `Ũ` given by a word, starting at the weight `mu`. -/
def word (w : List (Letter I)) (mu : X) :
    (mk mu : UTilde k α) ⟶ mk (wordAct (act α) w mu) :=
  homMk w rfl

/-- The dot on the strand `(s, i)` with the weight `mu` on its right, as a 2-morphism of `Ũ`
from the one-letter word `(s, i)` at `mu` to itself. -/
def dot (s : ℤˣ) (i : I) (mu : X) : word k α [(s, i)] mu ⟶ word k α [(s, i)] mu :=
  cell _ _ (FreeAlgebra.ι k ([], Sum.inl (s, i, mu), [])) (ι_mem_cells (isDiag_dot α s i mu))

/-- The crossing of the strands `a` and `b` with the weight `mu` on its right, as a 2-morphism of
`Ũ` from the word `a b` at `mu` to the word `b a`. -/
def cross (a b : Letter I) (mu : X) :
    word k α [a, b] mu ⟶ homMk [b, a] (wordAct_swap α a b mu) :=
  cell _ _ (FreeAlgebra.ι k ([], Sum.inr (Sum.inl (a, b, mu)), []))
    (ι_mem_cells (isDiag_cross α a b mu))

/-- The cup that encloses the weight `lam`, as a 2-morphism of `Ũ` from the empty word at the
weight `λ + s α_i` of the region outside to the word `(s, i) (-s, i)`. -/
def cup (s : ℤˣ) (i : I) (lam : X) :
    𝟙 (mk (act α (s, i) lam) : UTilde k α) ⟶ homMk [(s, i), (-s, i)] (wordAct_pair α s i _) :=
  cell _ _ (FreeAlgebra.ι k ([], Sum.inr (Sum.inr (Sum.inl (s, i, lam))), []))
    (ι_mem_cells (isDiag_cup α s i lam))

/-- The cap that encloses the weight `lam`, as a 2-morphism of `Ũ` from the word
`(s, i) (-s, i)` at the weight `λ + s α_i` of the region outside to the empty word. -/
def cap (s : ℤˣ) (i : I) (lam : X) :
    (homMk [(s, i), (-s, i)] (wordAct_pair α s i _) :
      (mk (act α (s, i) lam) : UTilde k α) ⟶ mk (act α (s, i) lam)) ⟶ 𝟙 _ :=
  cell _ _ (FreeAlgebra.ι k ([], Sum.inr (Sum.inr (Sum.inr (s, i, lam))), []))
    (ι_mem_cells (isDiag_cap α s i lam))

/-- The 2-morphisms of `Ũ` from `f` to `g` that are homogeneous of degree `n` for the grading
`KacMoody.UTilde.grading` by the degree of diagrams. -/
def degreePart {a b : UTilde k α} (f g : a ⟶ b) (n : ℤ) : AddSubgroup (f ⟶ g) :=
  (UTilde.grading k α C h hα).deg f g n

/-! ### Diagrams are homogeneous of one degree only -/

/-- In `Ũ`, a 2-morphism that is not zero is homogeneous of at most one degree. -/
theorem eq_of_mem_deg_of_mem_deg {a b : UTilde k α} {f g : a ⟶ b} {η : f ⟶ g} (hη : η ≠ 0)
    {m n : ℤ} (hm : η ∈ degreePart k α C h hα f g m)
    (hn : η ∈ degreePart k α C h hα f g n) : m = n := by
  by_contra hne
  exact hη (AddSubgroup.disjoint_def.1
    (((UTilde.grading k α C h hα).isInternal f g).addSubgroup_iSupIndep.pairwiseDisjoint hne)
    hm hn)

/-- There are linear forms on the 2-morphisms of `Ũ` that are multiplicative for vertical
composition, send identities to `1`, and send every elementary diagram, with any words on its
two sides, to a prescribed scalar: no relation holds in `Ũ`. -/
theorem exists_multiplicative (val : KLPiece I X → k) :
    ∃ ev : ∀ {a b : UTilde k α} (f g : a ⟶ b), (f ⟶ g) →ₗ[k] k,
      (∀ {a b : UTilde k α} {f g g' : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ g'),
        ev f g' (η ≫ θ) = ev f g η * ev g g' θ) ∧
      (∀ {a b : UTilde k α} (f : a ⟶ b), ev f f (𝟙 f) = 1) ∧
      ∀ {a b : UTilde k α} (f g : a ⟶ b) (l : Layer (Letter I) (KLPiece I X))
        (hl : IsDiag (act α) (KLPiece.reg α) KLPiece.dom KLPiece.cod a.as f.1 g.1 [l]),
        ev f g (cell f g (FreeAlgebra.ι k l) (ι_mem_cells hl)) = val l.2.1 := by
  have hR : ∀ (b : X) (x y : List (Letter I)) (ρ : PreCell k (Letter I) (KLPiece I X)),
      ρ ∈ (∅ : Set (PreCell k (Letter I) (KLPiece I X))) →
      ρ ∈ cells k (act α) (KLPiece.reg α) KLPiece.dom KLPiece.cod b x y →
      Supported (act α) Set.univ b x → Supported (act α) Set.univ b y →
      charHom (act α) KLPiece.dom KLPiece.cod Set.univ val b ρ = 0 :=
    fun _ _ _ _ hρ => hρ.elim
  exact ⟨fun f g => character hR f g, fun η θ => character_comp hR η θ,
    fun _ => character_id hR (supported_univ _ _),
    fun _ _ _ hl => character_cell_ι hR (supported_univ _ _) (supported_univ _ _) hl⟩

/-- Over a non-trivial ring, the class of a diagram, a list of elementary diagrams with words on
both sides, each starting where the previous one ends, is not zero in `Ũ`. -/
theorem diagram_ne_zero [Nontrivial k] {a b : UTilde k α} (f g : a ⟶ b)
    (d : List (Layer (Letter I) (KLPiece I X)))
    (hd : IsDiag (act α) (KLPiece.reg α) KLPiece.dom KLPiece.cod a.as f.1 g.1 d) :
    cell f g (d.map (FreeAlgebra.ι k)).prod (prod_mem_cells hd) ≠ 0 := by
  have hR : ∀ (b : X) (x y : List (Letter I)) (ρ : PreCell k (Letter I) (KLPiece I X)),
      ρ ∈ (∅ : Set (PreCell k (Letter I) (KLPiece I X))) →
      ρ ∈ cells k (act α) (KLPiece.reg α) KLPiece.dom KLPiece.cod b x y →
      Supported (act α) Set.univ b x → Supported (act α) Set.univ b y →
      charHom (act α) KLPiece.dom KLPiece.cod Set.univ (fun _ => (1 : k)) b ρ = 0 :=
    fun _ _ _ _ hρ => hρ.elim
  intro h0
  have h1 := character_cell hR (supported_univ _ _) (supported_univ _ _) (prod_mem_cells hd)
  rw [h0, map_zero, map_list_prod, List.map_map] at h1
  have h2 : (d.map (charHom (act α) KLPiece.dom KLPiece.cod Set.univ (fun _ => (1 : k)) a.as ∘
      FreeAlgebra.ι k)).prod = 1 := by
    refine List.prod_eq_one fun x hx => ?_
    obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx
    simp [layerVal, supported_univ]
  rw [h2] at h1
  exact zero_ne_one h1

/-- Every diagram is homogeneous, of the degree that is the sum of the degrees of its elementary
pieces. -/
theorem diagram_mem_deg {a b : UTilde k α} (f g : a ⟶ b)
    (d : List (Layer (Letter I) (KLPiece I X)))
    (hd : IsDiag (act α) (KLPiece.reg α) KLPiece.dom KLPiece.cod a.as f.1 g.1 d) :
    cell f g (d.map (FreeAlgebra.ι k)).prod (prod_mem_cells hd) ∈
      degreePart k α C h hα f g (d.map fun l => KLPiece.deg C α h l.2.1).sum :=
  mk_mem_grading_deg _ _ _ (prod_mem_homogeneousPart d)

/-- Over a non-trivial ring, a diagram is homogeneous of degree `n` exactly when `n` is the sum
of the degrees of its elementary pieces. -/
theorem diagram_mem_deg_iff [Nontrivial k] {a b : UTilde k α} (f g : a ⟶ b)
    (d : List (Layer (Letter I) (KLPiece I X)))
    (hd : IsDiag (act α) (KLPiece.reg α) KLPiece.dom KLPiece.cod a.as f.1 g.1 d) (n : ℤ) :
    cell f g (d.map (FreeAlgebra.ι k)).prod (prod_mem_cells hd) ∈
        degreePart k α C h hα f g n ↔
      n = (d.map fun l => KLPiece.deg C α h l.2.1).sum :=
  ⟨fun hn => eq_of_mem_deg_of_mem_deg k α C h hα (diagram_ne_zero k α f g d hd) hn
    (diagram_mem_deg k α C h hα f g d hd), fun hn => hn ▸ diagram_mem_deg k α C h hα f g d hd⟩

/-- Over a non-trivial ring, one elementary diagram with words on both sides is homogeneous of
degree `n` exactly when `n` is its degree. -/
theorem layer_mem_deg_iff [Nontrivial k] {a b : UTilde k α} (f g : a ⟶ b)
    (l : Layer (Letter I) (KLPiece I X))
    (hl : IsDiag (act α) (KLPiece.reg α) KLPiece.dom KLPiece.cod a.as f.1 g.1 [l]) (n : ℤ) :
    cell f g (FreeAlgebra.ι k l) (ι_mem_cells hl) ∈ degreePart k α C h hα f g n ↔
      n = KLPiece.deg C α h l.2.1 := by
  have h1 : cell f g (FreeAlgebra.ι k l) (ι_mem_cells hl) =
      cell f g ([l].map (FreeAlgebra.ι k)).prod (prod_mem_cells hl) := cell_congr (by simp)
  rw [h1, diagram_mem_deg_iff k α C h hα f g [l] hl n]
  simp

/-! ### The degrees of the elementary diagrams -/

/-- A dot on a strand labelled `i`, of either orientation, is homogeneous of degree `n` exactly
when `n = ⟨α_i, α_i⟩ = 2 d_i`. -/
theorem dot_mem_deg_iff [Nontrivial k] (s : ℤˣ) (i : I) (mu : X) (n : ℤ) :
    dot k α s i mu ∈ degreePart k α C h hα _ _ n ↔ n = 2 * (C.d i : ℤ) := by
  refine (layer_mem_deg_iff k α C h hα _ _ _ (isDiag_dot α s i mu) n).trans ?_
  simp only [KLPiece.deg, rootPairing, hα, C.cartan_diag, mul_comm]

/-- A crossing of two strands labelled `i` and `j`, both upward or both downward, is homogeneous
of degree `n` exactly when `n = -⟨α_i, α_j⟩ = -d_i a_ij`. -/
theorem cross_mem_deg_iff [Nontrivial k] (s : ℤˣ) (i j : I) (mu : X) (n : ℤ) :
    cross k α (s, i) (s, j) mu ∈ degreePart k α C h hα _ _ n ↔
      n = -((C.d i : ℤ) * C.cartan i j) := by
  refine (layer_mem_deg_iff k α C h hα _ _ _ (isDiag_cross α (s, i) (s, j) mu) n).trans ?_
  simp only [KLPiece.deg, rootPairing, hα, if_true]

/-- A crossing of two strands labelled `i` and `j`, of which one is oriented upward and the other
downward, is homogeneous of degree `n` exactly when `n = 0`. -/
theorem cross_neg_mem_deg_iff [Nontrivial k] (s : ℤˣ) (i j : I) (mu : X) (n : ℤ) :
    cross k α (s, i) (-s, j) mu ∈ degreePart k α C h hα _ _ n ↔ n = 0 := by
  refine (layer_mem_deg_iff k α C h hα _ _ _ (isDiag_cross α (s, i) (-s, j) mu) n).trans ?_
  rw [KLPiece.deg, if_neg (units_ne_neg_self s)]

/-- A crossing of two strands with the same label `i` is homogeneous of degree `n` exactly when
`n = -⟨α_i, α_i⟩ = -2 d_i`. -/
theorem cross_self_mem_deg_iff [Nontrivial k] (s : ℤˣ) (i : I) (mu : X) (n : ℤ) :
    cross k α (s, i) (s, i) mu ∈ degreePart k α C h hα _ _ n ↔ n = -(2 * (C.d i : ℤ)) := by
  rw [cross_mem_deg_iff, C.cartan_diag, mul_comm]

/-- The degree of a crossing does not depend on the order of the two labels: it is also
`-⟨α_j, α_i⟩ = -d_j a_ji`. -/
theorem cross_mem_deg_iff_symm [Nontrivial k] (s : ℤˣ) (i j : I) (mu : X) (n : ℤ) :
    cross k α (s, i) (s, j) mu ∈ degreePart k α C h hα _ _ n ↔
      n = -((C.d j : ℤ) * C.cartan j i) := by
  rw [cross_mem_deg_iff, C.symm i j]

/-- A cup of the strands `(s, i) (-s, i)` that encloses the weight `λ` is homogeneous of degree
`n` exactly when `n = -s ⟨α_i, λ⟩ - d_i`, where `⟨α_i, λ⟩ = d_i ⟨h_i, λ⟩`. -/
theorem cup_mem_deg_iff [Nontrivial k] (s : ℤˣ) (i : I) (lam : X) (n : ℤ) :
    cup k α s i lam ∈ degreePart k α C h hα _ _ n ↔
      n = -(((s : ℤˣ) : ℤ) * ((C.d i : ℤ) * h i lam)) - (C.d i : ℤ) :=
  layer_mem_deg_iff k α C h hα _ _ _ (isDiag_cup α s i lam) n

/-- A cap of the strands `(s, i) (-s, i)` that encloses the weight `λ` is homogeneous of degree
`n` exactly when `n = -s ⟨α_i, λ⟩ - d_i`, where `⟨α_i, λ⟩ = d_i ⟨h_i, λ⟩`. -/
theorem cap_mem_deg_iff [Nontrivial k] (s : ℤˣ) (i : I) (lam : X) (n : ℤ) :
    cap k α s i lam ∈ degreePart k α C h hα _ _ n ↔
      n = -(((s : ℤˣ) : ℤ) * ((C.d i : ℤ) * h i lam)) - (C.d i : ℤ) :=
  layer_mem_deg_iff k α C h hα _ _ _ (isDiag_cap α s i lam) n

/-- The cup that encloses the weight `λ`, with no strand beside it, is a diagram only over the
weight `λ + s α_i` of the region outside, and only from the empty word to the word
`(s, i) (-s, i)`; over a non-trivial ring it is there homogeneous of degree `n` exactly when
`n = -s ⟨α_i, λ⟩ - d_i`. -/
theorem cup_alone_mem_deg_iff [Nontrivial k] (s : ℤˣ) (i : I) (lam : X) {a b : UTilde k α}
    (f g : a ⟶ b)
    (hl : IsDiag (act α) (KLPiece.reg α) KLPiece.dom KLPiece.cod a.as f.1 g.1
      [([], Sum.inr (Sum.inr (Sum.inl (s, i, lam))), [])]) (n : ℤ) :
    a.as = act α (s, i) lam ∧ f.1 = [] ∧ g.1 = [(s, i), (-s, i)] ∧
      (cell f g (FreeAlgebra.ι k ([], Sum.inr (Sum.inr (Sum.inl (s, i, lam))), []))
          (ι_mem_cells hl) ∈ degreePart k α C h hα f g n ↔
        n = -(((s : ℤˣ) : ℤ) * ((C.d i : ℤ) * h i lam)) - (C.d i : ℤ)) := by
  obtain ⟨h1, -, h3, h4⟩ := id hl
  exact ⟨h1.symm, h3, (isDiag_nil_iff.1 h4).symm, layer_mem_deg_iff k α C h hα f g _ hl n⟩

/-- The cap that encloses the weight `λ`, with no strand beside it, is a diagram only over the
weight `λ + s α_i` of the region outside, and only from the word `(s, i) (-s, i)` to the empty
word; over a non-trivial ring it is there homogeneous of degree `n` exactly when
`n = -s ⟨α_i, λ⟩ - d_i`. -/
theorem cap_alone_mem_deg_iff [Nontrivial k] (s : ℤˣ) (i : I) (lam : X) {a b : UTilde k α}
    (f g : a ⟶ b)
    (hl : IsDiag (act α) (KLPiece.reg α) KLPiece.dom KLPiece.cod a.as f.1 g.1
      [([], Sum.inr (Sum.inr (Sum.inr (s, i, lam))), [])]) (n : ℤ) :
    a.as = act α (s, i) lam ∧ f.1 = [(s, i), (-s, i)] ∧ g.1 = [] ∧
      (cell f g (FreeAlgebra.ι k ([], Sum.inr (Sum.inr (Sum.inr (s, i, lam))), []))
          (ι_mem_cells hl) ∈ degreePart k α C h hα f g n ↔
        n = -(((s : ℤˣ) : ℤ) * ((C.d i : ℤ) * h i lam)) - (C.d i : ℤ)) := by
  obtain ⟨h1, -, h3, h4⟩ := id hl
  exact ⟨h1.symm, h3, (isDiag_nil_iff.1 h4).symm, layer_mem_deg_iff k α C h hα f g _ hl n⟩

/-- The cup `∅ → E_i F_i` and the cap `E_i F_i → ∅` that enclose the weight `λ` have degree
`-⟨λ, α_i⟩ - d_i`, over every ring. -/
theorem cup_cap_EF_mem_deg (i : I) (lam : X) :
    cup k α 1 i lam ∈ degreePart k α C h hα _ _
        (-((C.d i : ℤ) * h i lam) - (C.d i : ℤ)) ∧
      cap k α 1 i lam ∈ degreePart k α C h hα _ _
        (-((C.d i : ℤ) * h i lam) - (C.d i : ℤ)) := by
  have h1 : KLPiece.deg C α h (Sum.inr (Sum.inr (Sum.inl (1, i, lam)))) =
      -((C.d i : ℤ) * h i lam) - (C.d i : ℤ) := by
    simp [KLPiece.deg, rootPairing]
  have h2 : KLPiece.deg C α h (Sum.inr (Sum.inr (Sum.inr (1, i, lam)))) =
      -((C.d i : ℤ) * h i lam) - (C.d i : ℤ) := by
    simp [KLPiece.deg, rootPairing]
  exact ⟨mk_mem_grading_deg _ _ _ (mem_homogeneousPart_of_eq (ι_mem_homogeneousPart _) h1),
    mk_mem_grading_deg _ _ _ (mem_homogeneousPart_of_eq (ι_mem_homogeneousPart _) h2)⟩

/-- The cup `∅ → F_i E_i` and the cap `F_i E_i → ∅` that enclose the weight `λ` have degree
`⟨λ, α_i⟩ - d_i`, over every ring. -/
theorem cup_cap_FE_mem_deg (i : I) (lam : X) :
    cup k α (-1) i lam ∈ degreePart k α C h hα _ _
        ((C.d i : ℤ) * h i lam - (C.d i : ℤ)) ∧
      cap k α (-1) i lam ∈ degreePart k α C h hα _ _
        ((C.d i : ℤ) * h i lam - (C.d i : ℤ)) := by
  have h1 : KLPiece.deg C α h (Sum.inr (Sum.inr (Sum.inl (-1, i, lam)))) =
      (C.d i : ℤ) * h i lam - (C.d i : ℤ) := by
    simp [KLPiece.deg, rootPairing]
  have h2 : KLPiece.deg C α h (Sum.inr (Sum.inr (Sum.inr (-1, i, lam)))) =
      (C.d i : ℤ) * h i lam - (C.d i : ℤ) := by
    simp [KLPiece.deg, rootPairing]
  exact ⟨mk_mem_grading_deg _ _ _ (mem_homogeneousPart_of_eq (ι_mem_homogeneousPart _) h1),
    mk_mem_grading_deg _ _ _ (mem_homogeneousPart_of_eq (ι_mem_homogeneousPart _) h2)⟩

/-- In terms of the weight `μ` of the region outside, the cup `∅ → E_i F_i` has degree
`d_i (1 - ⟨h_i, μ⟩)` and the cup `∅ → F_i E_i` has degree `d_i (1 + ⟨h_i, μ⟩)`, as in the
2-category of Khovanov and Lauda. -/
theorem cup_mem_deg_outside (i : I) (lam : X) :
    cup k α 1 i lam ∈ degreePart k α C h hα _ _
        ((C.d i : ℤ) * (1 - h i (lam + α i))) ∧
      cup k α (-1) i lam ∈ degreePart k α C h hα _ _
        ((C.d i : ℤ) * (1 + h i (lam - α i))) := by
  have h1 : -((C.d i : ℤ) * h i lam) - (C.d i : ℤ) = (C.d i : ℤ) * (1 - h i (lam + α i)) := by
    rw [map_add, hα, C.cartan_diag]
    ring
  have h2 : (C.d i : ℤ) * h i lam - (C.d i : ℤ) = (C.d i : ℤ) * (1 + h i (lam - α i)) := by
    rw [map_sub, hα, C.cartan_diag]
    ring
  rw [← h1, ← h2]
  exact ⟨(cup_cap_EF_mem_deg k α C h hα i lam).1, (cup_cap_FE_mem_deg k α C h hα i lam).1⟩

/-- The degree of a cup is read off the weight that it encloses, not the weight outside: over a
non-trivial ring the cup `∅ → E_i F_i` that encloses `λ` does not have the degree
`-⟨λ + α_i, α_i⟩ - d_i`. -/
theorem cup_notMem_deg_outside [Nontrivial k] (i : I) (lam : X) :
    cup k α 1 i lam ∉ degreePart k α C h hα _ _
      (-((C.d i : ℤ) * h i (lam + α i)) - (C.d i : ℤ)) := by
  rw [cup_mem_deg_iff, map_add, hα, C.cartan_diag]
  have hd : (0 : ℤ) < C.d i := by exact_mod_cast C.d_pos i
  intro h1
  simp only [Units.val_one, one_mul] at h1
  linarith

/-! ### The values for `sl₂` and for type `B₂` -/

/-- The Cartan datum of `sl₂`: one index, Cartan matrix `(2)`, symmetrizer `1`. -/
def sl2Datum : QuantumGroup.CartanDatum Unit where
  cartan := fun _ _ => 2
  d := fun _ => 1
  cartan_diag := fun _ => rfl
  cartan_nonpos := fun i j hij => absurd (Subsingleton.elim i j) hij
  d_pos := fun _ => Nat.one_pos
  symm := fun _ _ => rfl

/-- The homogeneous 2-morphisms of degree `n` of `Ũ` for `sl₂` over the rational numbers, with
weights `ℤ`, simple root `2` and simple coroot the identity. -/
def sl2Part {a b : UTilde ℚ (fun _ : Unit => (2 : ℤ))} (f g : a ⟶ b) (n : ℤ) :
    AddSubgroup (f ⟶ g) :=
  degreePart ℚ (fun _ : Unit => (2 : ℤ)) sl2Datum (fun _ => AddMonoidHom.id ℤ) (fun _ _ => rfl)
    f g n

/-- For `sl₂`, a dot has degree `2` and a crossing of two parallel strands has degree `-2`, for
both orientations, and these are their only degrees. -/
theorem sl2_dot_cross_mem_deg_iff (s : ℤˣ) (mu n : ℤ) :
    (dot ℚ (fun _ : Unit => (2 : ℤ)) s () mu ∈ sl2Part _ _ n ↔ n = 2) ∧
      (cross ℚ (fun _ : Unit => (2 : ℤ)) (s, ()) (s, ()) mu ∈ sl2Part _ _ n ↔ n = -2) := by
  refine ⟨?_, ?_⟩
  · refine (dot_mem_deg_iff ℚ _ sl2Datum _ (fun _ _ => rfl) s () mu n).trans ?_
    simp [sl2Datum]
  · refine (cross_mem_deg_iff ℚ _ sl2Datum _ (fun _ _ => rfl) s () () mu n).trans ?_
    simp [sl2Datum]

/-- For `sl₂`, the cup `∅ → E F` and the cap `E F → ∅` that enclose the weight `λ` have degree
`-λ - 1`, and this is their only degree. -/
theorem sl2_cup_cap_EF_mem_deg_iff (lam n : ℤ) :
    (cup ℚ (fun _ : Unit => (2 : ℤ)) 1 () lam ∈ sl2Part _ _ n ↔ n = -lam - 1) ∧
      (cap ℚ (fun _ : Unit => (2 : ℤ)) 1 () lam ∈ sl2Part _ _ n ↔ n = -lam - 1) := by
  refine ⟨?_, ?_⟩
  · refine (cup_mem_deg_iff ℚ _ sl2Datum _ (fun _ _ => rfl) 1 () lam n).trans ?_
    simp [sl2Datum]
  · refine (cap_mem_deg_iff ℚ _ sl2Datum _ (fun _ _ => rfl) 1 () lam n).trans ?_
    simp [sl2Datum]

/-- For `sl₂`, the cup `∅ → F E` and the cap `F E → ∅` that enclose the weight `λ` have degree
`λ - 1`, and this is their only degree. -/
theorem sl2_cup_cap_FE_mem_deg_iff (lam n : ℤ) :
    (cup ℚ (fun _ : Unit => (2 : ℤ)) (-1) () lam ∈ sl2Part _ _ n ↔ n = lam - 1) ∧
      (cap ℚ (fun _ : Unit => (2 : ℤ)) (-1) () lam ∈ sl2Part _ _ n ↔ n = lam - 1) := by
  refine ⟨?_, ?_⟩
  · refine (cup_mem_deg_iff ℚ _ sl2Datum _ (fun _ _ => rfl) (-1) () lam n).trans ?_
    simp [sl2Datum, sub_eq_add_neg]
  · refine (cap_mem_deg_iff ℚ _ sl2Datum _ (fun _ _ => rfl) (-1) () lam n).trans ?_
    simp [sl2Datum, sub_eq_add_neg]

/-- The Cartan datum of type `B₂`: Cartan matrix with rows `(2, -2)` and `(-1, 2)`, symmetrizers
`1` and `2`. -/
def b2Datum : QuantumGroup.CartanDatum (Fin 2) where
  cartan := fun i j => if i = j then 2 else if i = 0 then -2 else -1
  d := fun i => if i = 0 then 1 else 2
  cartan_diag := by decide
  cartan_nonpos := by decide
  d_pos := by decide
  symm := by decide

/-- The simple roots of type `B₂` in the weights `ℤ²`: the columns of the Cartan matrix. -/
def b2Root (j : Fin 2) : Fin 2 → ℤ := fun i => b2Datum.cartan i j

/-- The homogeneous 2-morphisms of degree `n` of `Ũ` for type `B₂` over the rational numbers,
with weights `ℤ²`, the simple roots the columns of the Cartan matrix and the simple coroots the
two coordinates. -/
def b2Part {a b : UTilde ℚ b2Root} (f g : a ⟶ b) (n : ℤ) : AddSubgroup (f ⟶ g) :=
  degreePart ℚ b2Root b2Datum (fun i => Pi.evalAddMonoidHom (fun _ : Fin 2 => ℤ) i)
    (fun _ _ => rfl) f g n

/-- For type `B₂`, a dot on a strand labelled `0` has degree `2` and a dot on a strand labelled
`1` has degree `4`, and these are their only degrees. -/
theorem b2_dot_mem_deg_iff (s : ℤˣ) (mu : Fin 2 → ℤ) (n : ℤ) :
    (dot ℚ b2Root s 0 mu ∈ b2Part _ _ n ↔ n = 2) ∧
      (dot ℚ b2Root s 1 mu ∈ b2Part _ _ n ↔ n = 4) := by
  refine ⟨?_, ?_⟩
  · refine (dot_mem_deg_iff ℚ _ b2Datum _ (fun _ _ => rfl) s 0 mu n).trans ?_
    simp [b2Datum]
  · refine (dot_mem_deg_iff ℚ _ b2Datum _ (fun _ _ => rfl) s 1 mu n).trans ?_
    simp [b2Datum]

/-- For type `B₂`, a crossing of two parallel strands with the two different labels has degree
`2`, in either order, and this is its only degree. -/
theorem b2_cross_mem_deg_iff (s : ℤˣ) (mu : Fin 2 → ℤ) (n : ℤ) :
    (cross ℚ b2Root (s, 0) (s, 1) mu ∈ b2Part _ _ n ↔ n = 2) ∧
      (cross ℚ b2Root (s, 1) (s, 0) mu ∈ b2Part _ _ n ↔ n = 2) := by
  refine ⟨?_, ?_⟩
  · refine (cross_mem_deg_iff ℚ _ b2Datum _ (fun _ _ => rfl) s 0 1 mu n).trans ?_
    simp [b2Datum]
  · refine (cross_mem_deg_iff ℚ _ b2Datum _ (fun _ _ => rfl) s 1 0 mu n).trans ?_
    simp [b2Datum]

/-- For type `B₂`, the cup `∅ → E_1 F_1` that encloses the weight `λ` has degree `-2 λ_1 - 2`,
and the cup `∅ → F_0 E_0` that encloses `λ` has degree `λ_0 - 1`; these are their only
degrees. -/
theorem b2_cup_mem_deg_iff (lam : Fin 2 → ℤ) (n : ℤ) :
    (cup ℚ b2Root 1 1 lam ∈ b2Part _ _ n ↔ n = -2 * lam 1 - 2) ∧
      (cup ℚ b2Root (-1) 0 lam ∈ b2Part _ _ n ↔ n = lam 0 - 1) := by
  refine ⟨?_, ?_⟩
  · refine (cup_mem_deg_iff ℚ _ b2Datum _ (fun _ _ => rfl) 1 1 lam n).trans ?_
    simp [b2Datum]
  · refine (cup_mem_deg_iff ℚ _ b2Datum _ (fun _ _ => rfl) (-1) 0 lam n).trans ?_
    simp [b2Datum, sub_eq_add_neg]

/-! ### Composites: bubbles and the zigzag -/

/-- The bubble made of the cup and the cap of the strands `(s, i) (-s, i)` that enclose the
weight `λ` is homogeneous of degree `n` exactly when `n` is twice the degree of the cup: the
degrees of the pieces add up. -/
theorem bubble_mem_deg_iff [Nontrivial k] (s : ℤˣ) (i : I) (lam : X) (n : ℤ) :
    cup k α s i lam ≫ cap k α s i lam ∈ degreePart k α C h hα _ _ n ↔
      n = 2 * (-(((s : ℤˣ) : ℤ) * ((C.d i : ℤ) * h i lam)) - (C.d i : ℤ)) := by
  have hd : IsDiag (act α) (KLPiece.reg α) KLPiece.dom KLPiece.cod (act α (s, i) lam) [] []
      [([], Sum.inr (Sum.inr (Sum.inl (s, i, lam))), []),
        ([], Sum.inr (Sum.inr (Sum.inr (s, i, lam))), [])] :=
    (isDiag_cup α s i lam).append (isDiag_cap α s i lam)
  have h1 : cup k α s i lam ≫ cap k α s i lam =
      cell _ _ (([([], Sum.inr (Sum.inr (Sum.inl (s, i, lam))), []),
        ([], Sum.inr (Sum.inr (Sum.inr (s, i, lam))), [])] :
          List (Layer (Letter I) (KLPiece I X))).map (FreeAlgebra.ι k)).prod
        (prod_mem_cells hd) := by
    rw [cup, cap, cell_comp_cell]
    exact cell_congr (by simp)
  rw [h1, diagram_mem_deg_iff k α C h hα _ _ _ hd n]
  have h2 : (([([], Sum.inr (Sum.inr (Sum.inl (s, i, lam))), []),
      ([], Sum.inr (Sum.inr (Sum.inr (s, i, lam))), [])] :
        List (Layer (Letter I) (KLPiece I X))).map fun l => KLPiece.deg C α h l.2.1).sum =
      2 * (-(((s : ℤˣ) : ℤ) * ((C.d i : ℤ) * h i lam)) - (C.d i : ℤ)) := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, KLPiece.deg,
      rootPairing]
    ring
  rw [h2]

/-- The zigzag on the strand `E_i` with the weight `μ` on its right is a diagram: the cup
`∅ → E_i F_i` on the left of the strand, which encloses the weight `μ`, followed by the cap
`F_i E_i → ∅` on the two strands on the right, which encloses the weight `μ + α_i`. -/
theorem isDiag_zigzag (i : I) (mu : X) :
    IsDiag (act α) (KLPiece.reg α) KLPiece.dom KLPiece.cod mu [(1, i)] [(1, i)]
      [([], Sum.inr (Sum.inr (Sum.inl (1, i, mu))), [(1, i)]),
        ([(1, i)], Sum.inr (Sum.inr (Sum.inr (-1, i, act α (1, i) mu))), [])] := by
  refine ⟨rfl, (wordAct_pair α 1 i _).symm, rfl, ?_, ?_, ?_, ?_⟩
  · simp [KLPiece.reg, act]
  · exact wordAct_pair α (-1) i _
  · simp [KLPiece.dom, KLPiece.cod]
  · simp [KLPiece.cod, isDiag_nil_iff]

/-- The zigzag on the strand `E_i` with the weight `mu` on its right, as a 2-morphism of `Ũ`
from the one-letter word `E_i` at `mu` to itself. -/
def zigzag (i : I) (mu : X) : word k α [(1, i)] mu ⟶ word k α [(1, i)] mu :=
  cell _ _ (([([], Sum.inr (Sum.inr (Sum.inl (1, i, mu))), [(1, i)]),
    ([(1, i)], Sum.inr (Sum.inr (Sum.inr (-1, i, act α (1, i) mu))), [])] :
      List (Layer (Letter I) (KLPiece I X))).map (FreeAlgebra.ι k)).prod
    (prod_mem_cells (isDiag_zigzag α i mu))

/-- The zigzag is homogeneous of degree `n` exactly when `n = 0`: the degrees
`-⟨μ, α_i⟩ - d_i` of its cup and `⟨μ + α_i, α_i⟩ - d_i` of its cap cancel. -/
theorem zigzag_mem_deg_iff [Nontrivial k] (i : I) (mu : X) (n : ℤ) :
    zigzag k α i mu ∈ degreePart k α C h hα _ _ n ↔ n = 0 := by
  rw [zigzag, diagram_mem_deg_iff k α C h hα _ _ _ (isDiag_zigzag α i mu) n]
  have h2 : (([([], Sum.inr (Sum.inr (Sum.inl (1, i, mu))), [(1, i)]),
      ([(1, i)], Sum.inr (Sum.inr (Sum.inr (-1, i, act α (1, i) mu))), [])] :
        List (Layer (Letter I) (KLPiece I X))).map fun l => KLPiece.deg C α h l.2.1).sum = 0 := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, KLPiece.deg,
      rootPairing, act, map_add, map_zsmul, hα, C.cartan_diag, Units.val_one, Units.val_neg]
    simp only [smul_eq_mul]
    ring
  rw [h2]

/-- The rotated crossing of the strands `E_i` and `F_j` with the weight `μ` on its right is a
diagram from the word `E_i F_j` to the word `F_j E_i`: the cup `∅ → F_j E_j` on the left, which
encloses the weight `μ + α_i`, the crossing of the upward strands `E_j` and `E_i` in the middle,
and the cap `E_j F_j → ∅` on the right, which encloses the weight `μ - α_j`. -/
theorem isDiag_sideways (i j : I) (mu : X) :
    IsDiag (act α) (KLPiece.reg α) KLPiece.dom KLPiece.cod mu [(1, i), (-1, j)] [(-1, j), (1, i)]
      [([], Sum.inr (Sum.inr (Sum.inl (-1, j, act α (1, i) mu))), [(1, i), (-1, j)]),
        ([(-1, j)], Sum.inr (Sum.inl ((1, j), (1, i), act α (-1, j) mu)), [(-1, j)]),
        ([(-1, j), (1, i)], Sum.inr (Sum.inr (Sum.inr (1, j, act α (-1, j) mu))), [])] := by
  refine ⟨?_, (wordAct_pair α (-1) j _).symm, rfl, rfl,
    (wordAct_swap α (1, j) (1, i) _).symm, ?_, ?_, wordAct_pair α 1 j _, ?_, ?_⟩
  · simp only [KLPiece.reg, act, wordAct, List.foldr_cons, List.foldr_nil, Units.val_one,
      Units.val_neg]
    abel
  · simp [KLPiece.dom, KLPiece.cod]
  · simp [KLPiece.reg, act]
  · simp [KLPiece.dom, KLPiece.cod]
  · simp [KLPiece.cod, isDiag_nil_iff]

/-- The rotated crossing of the strands `E_i` and `F_j` with the weight `mu` on its right, as
a 2-morphism of `Ũ` from the word `E_i F_j` at `mu` to the word `F_j E_i`. -/
def sideways (i j : I) (mu : X) :
    word k α [(1, i), (-1, j)] mu ⟶
      homMk [(-1, j), (1, i)] (wordAct_swap α (1, i) (-1, j) mu) :=
  cell _ _ (([([], Sum.inr (Sum.inr (Sum.inl (-1, j, act α (1, i) mu))), [(1, i), (-1, j)]),
    ([(-1, j)], Sum.inr (Sum.inl ((1, j), (1, i), act α (-1, j) mu)), [(-1, j)]),
    ([(-1, j), (1, i)], Sum.inr (Sum.inr (Sum.inr (1, j, act α (-1, j) mu))), [])] :
      List (Layer (Letter I) (KLPiece I X))).map (FreeAlgebra.ι k)).prod
    (prod_mem_cells (isDiag_sideways α i j mu))

/-- The rotated crossing of `E_i` and `F_j` is homogeneous of degree `n` exactly when `n = 0`, as
the plain crossing of these strands is: the degrees `⟨μ + α_i, α_j⟩ - d_j` of the cup,
`-⟨α_j, α_i⟩` of the crossing and `-⟨μ - α_j, α_j⟩ - d_j` of the cap cancel. -/
theorem sideways_mem_deg_iff [Nontrivial k] (i j : I) (mu : X) (n : ℤ) :
    sideways k α i j mu ∈ degreePart k α C h hα _ _ n ↔ n = 0 := by
  rw [sideways, diagram_mem_deg_iff k α C h hα _ _ _ (isDiag_sideways α i j mu) n]
  have h2 : (([([], Sum.inr (Sum.inr (Sum.inl (-1, j, act α (1, i) mu))), [(1, i), (-1, j)]),
      ([(-1, j)], Sum.inr (Sum.inl ((1, j), (1, i), act α (-1, j) mu)), [(-1, j)]),
      ([(-1, j), (1, i)], Sum.inr (Sum.inr (Sum.inr (1, j, act α (-1, j) mu))), [])] :
        List (Layer (Letter I) (KLPiece I X))).map fun l => KLPiece.deg C α h l.2.1).sum = 0 := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, KLPiece.deg, if_true,
      rootPairing, act, map_add, map_zsmul, hα, C.cartan_diag, Units.val_one, Units.val_neg]
    simp only [smul_eq_mul]
    ring
  rw [h2]

/-- No isotopy cancels critical points in `Ũ`: over a non-trivial ring the plain crossing of the
strands `E_i` and `F_j`, which has no cup and no cap, is not the rotated crossing. -/
theorem cross_ne_sideways [Nontrivial k] (i j : I) (mu : X) :
    cross k α (1, i) (-1, j) mu ≠ sideways k α i j mu := by
  let val : KLPiece I X → k := Sum.elim 1 (Sum.elim 1 0)
  have hR : ∀ (b : X) (x y : List (Letter I)) (ρ : PreCell k (Letter I) (KLPiece I X)),
      ρ ∈ (∅ : Set (PreCell k (Letter I) (KLPiece I X))) →
      ρ ∈ cells k (act α) (KLPiece.reg α) KLPiece.dom KLPiece.cod b x y →
      Supported (act α) Set.univ b x → Supported (act α) Set.univ b y →
      charHom (act α) KLPiece.dom KLPiece.cod Set.univ val b ρ = 0 :=
    fun _ _ _ _ hρ => hρ.elim
  intro h0
  have h1 := character_cell hR (f := word k α [(1, i), (-1, j)] mu)
    (g := homMk [(-1, j), (1, i)] (wordAct_swap α (1, i) (-1, j) mu))
    (supported_univ _ _) (supported_univ _ _) (ι_mem_cells (isDiag_cross α (1, i) (-1, j) mu))
  have h2 := character_cell hR (f := word k α [(1, i), (-1, j)] mu)
    (g := homMk [(-1, j), (1, i)] (wordAct_swap α (1, i) (-1, j) mu))
    (supported_univ _ _) (supported_univ _ _) (prod_mem_cells (isDiag_sideways α i j mu))
  rw [← sideways, ← h0, cross, h1] at h2
  simp [layerVal, val, supported_univ] at h2

/-- No relation holds in `Ũ`: over a non-trivial ring the zigzag is not the identity of the
strand, although both have degree zero. -/
theorem zigzag_ne_id [Nontrivial k] (i : I) (mu : X) :
    zigzag k α i mu ≠ 𝟙 (word k α [(1, i)] mu) := by
  have hR : ∀ (b : X) (x y : List (Letter I)) (ρ : PreCell k (Letter I) (KLPiece I X)),
      ρ ∈ (∅ : Set (PreCell k (Letter I) (KLPiece I X))) →
      ρ ∈ cells k (act α) (KLPiece.reg α) KLPiece.dom KLPiece.cod b x y →
      Supported (act α) Set.univ b x → Supported (act α) Set.univ b y →
      charHom (act α) KLPiece.dom KLPiece.cod Set.univ (fun _ => (0 : k)) b ρ = 0 :=
    fun _ _ _ _ hρ => hρ.elim
  intro h0
  have h1 := character_cell hR (f := word k α [(1, i)] mu) (g := word k α [(1, i)] mu)
    (supported_univ _ _) (supported_univ _ _) (prod_mem_cells (isDiag_zigzag α i mu))
  have h2 := character_id hR (supported_univ (act := act α) mu [(1, i)])
    (f := word k α [(1, i)] mu)
  rw [← h0, zigzag, h1] at h2
  simp [layerVal] at h2

/-- The zigzag and the identity of the strand are both homogeneous of degree zero, and over a
non-trivial ring they are different 2-morphisms of `Ũ`: the grading does not come from any
relation between diagrams. -/
theorem zigzag_mem_deg_zero_ne_id [Nontrivial k] (i : I) (mu : X) :
    zigzag k α i mu ∈ degreePart k α C h hα _ _ 0 ∧
      𝟙 (word k α [(1, i)] mu) ∈ degreePart k α C h hα _ _ 0 ∧
      zigzag k α i mu ≠ 𝟙 (word k α [(1, i)] mu) :=
  ⟨(zigzag_mem_deg_iff k α C h hα i mu 0).2 rfl, (UTilde.grading k α C h hα).id_mem _,
    zigzag_ne_id k α i mu⟩

/-- Over a non-trivial ring a dot is not a scalar multiple of the identity of its strand. -/
theorem dot_ne_smul_id [Nontrivial k] (s : ℤˣ) (i : I) (mu : X) (r : k) :
    dot k α s i mu ≠ r • 𝟙 (word k α [(s, i)] mu) := by
  intro h0
  obtain ⟨ev, -, hid, hev⟩ := exists_multiplicative k α (fun _ => (0 : k))
  obtain ⟨ev', -, -, hev'⟩ := exists_multiplicative k α (fun _ => (1 : k))
  have h1 := hev (word k α [(s, i)] mu) (word k α [(s, i)] mu) _ (isDiag_dot α s i mu)
  have h2 := hev' (word k α [(s, i)] mu) (word k α [(s, i)] mu) _ (isDiag_dot α s i mu)
  have hr : r = 0 := by
    have h3 := congrArg (ev (word k α [(s, i)] mu) (word k α [(s, i)] mu)) h0
    rw [dot, h1, map_smul, hid, smul_eq_mul, mul_one] at h3
    exact h3.symm
  have h4 := congrArg (ev' (word k α [(s, i)] mu) (word k α [(s, i)] mu)) h0
  rw [dot, h2, hr, zero_smul, map_zero] at h4
  exact one_ne_zero h4

/-! ### The degrees in terms of a bilinear form on the weights -/

/-- Let `B` be a symmetric bilinear form on the weights with rational values such that
`B(α_i, α_i) / 2 = d_i` and `2 B(α_i, λ) / B(α_i, α_i) = ⟨h_i, λ⟩` for all `i` and `λ`. Then
the pairing `⟨α_i, λ⟩` is `B(α_i, λ) = B(λ, α_i)`. -/
theorem rootPairing_eq_form (B : X →+ X →+ ℚ) (hsymm : ∀ x y, B x y = B y x)
    (hd : ∀ i, B (α i) (α i) / 2 = C.d i)
    (hB : ∀ i lam, 2 * B (α i) lam / B (α i) (α i) = h i lam) (i : I) (lam : X) :
    (rootPairing C h i lam : ℚ) = B (α i) lam ∧ (rootPairing C h i lam : ℚ) = B lam (α i) := by
  have hdi : (C.d i : ℚ) ≠ 0 := by exact_mod_cast (C.d_pos i).ne'
  have hBi : B (α i) (α i) = 2 * C.d i := by
    have h1 := hd i
    linarith
  have key : (rootPairing C h i lam : ℚ) = B (α i) lam := by
    rw [rootPairing]
    push_cast
    rw [← hB i lam, hBi]
    field_simp
  exact ⟨key, key.trans (hsymm _ _)⟩

/-- With such a form `B`, a dot on a strand labelled `i` has degree `B(α_i, α_i)` and a
crossing of parallel strands labelled `i` and `j` has degree `-B(α_i, α_j)`. -/
theorem deg_dot_cross_eq_form (B : X →+ X →+ ℚ) (hsymm : ∀ x y, B x y = B y x)
    (hd : ∀ i, B (α i) (α i) / 2 = C.d i)
    (hB : ∀ i lam, 2 * B (α i) lam / B (α i) (α i) = h i lam) (s : ℤˣ) (i j : I) (mu : X) :
    (KLPiece.deg C α h (Sum.inl (s, i, mu)) : ℚ) = B (α i) (α i) ∧
      (KLPiece.deg C α h (Sum.inr (Sum.inl ((s, i), (s, j), mu))) : ℚ) = -B (α i) (α j) := by
  have h1 := (rootPairing_eq_form α C h B hsymm hd hB i (α i)).1
  have h2 := (rootPairing_eq_form α C h B hsymm hd hB i (α j)).1
  simp only [KLPiece.deg, if_true]
  push_cast
  exact ⟨h1, congrArg Neg.neg h2⟩

/-- With such a form `B`, the cup `∅ → E_i F_i` and the cap `E_i F_i → ∅` that enclose `λ` have
degree `-B(λ, α_i) - d_i`, and the cup `∅ → F_i E_i` and the cap `F_i E_i → ∅` that enclose `λ`
have degree `B(λ, α_i) - d_i`. -/
theorem deg_cup_cap_eq_form (B : X →+ X →+ ℚ) (hsymm : ∀ x y, B x y = B y x)
    (hd : ∀ i, B (α i) (α i) / 2 = C.d i)
    (hB : ∀ i lam, 2 * B (α i) lam / B (α i) (α i) = h i lam) (i : I) (lam : X) :
    (KLPiece.deg C α h (Sum.inr (Sum.inr (Sum.inl (1, i, lam)))) : ℚ) = -B lam (α i) - C.d i ∧
      (KLPiece.deg C α h (Sum.inr (Sum.inr (Sum.inr (1, i, lam)))) : ℚ) = -B lam (α i) - C.d i ∧
      (KLPiece.deg C α h (Sum.inr (Sum.inr (Sum.inl (-1, i, lam)))) : ℚ) = B lam (α i) - C.d i ∧
      (KLPiece.deg C α h (Sum.inr (Sum.inr (Sum.inr (-1, i, lam)))) : ℚ) = B lam (α i) - C.d i := by
  have h1 := (rootPairing_eq_form α C h B hsymm hd hB i lam).2
  simp only [KLPiece.deg, Units.val_one, Units.val_neg]
  push_cast
  rw [h1]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- With such a form, the cup `∅ → E_i F_i` that encloses the weight `λ` is homogeneous of
every integer degree `n` with `n = -B(λ, α_i) - d_i`, and the cup `∅ → F_i E_i` that encloses
`λ` of every integer degree `n` with `n = B(λ, α_i) - d_i`. -/
theorem cup_mem_deg_of_form (B : X →+ X →+ ℚ) (hsymm : ∀ x y, B x y = B y x)
    (hd : ∀ i, B (α i) (α i) / 2 = C.d i)
    (hB : ∀ i lam, 2 * B (α i) lam / B (α i) (α i) = h i lam) (i : I) (lam : X) (n : ℤ) :
    ((n : ℚ) = -B lam (α i) - C.d i →
        cup k α 1 i lam ∈ degreePart k α C h hα _ _ n) ∧
      ((n : ℚ) = B lam (α i) - C.d i →
        cup k α (-1) i lam ∈ degreePart k α C h hα _ _ n) := by
  obtain ⟨h1, -, h2, -⟩ := deg_cup_cap_eq_form α C h B hsymm hd hB i lam
  refine ⟨fun hn => ?_, fun hn => ?_⟩
  · have h3 : KLPiece.deg C α h (Sum.inr (Sum.inr (Sum.inl (1, i, lam)))) = n := by
      exact_mod_cast h1.trans hn.symm
    exact mk_mem_grading_deg _ _ _ (mem_homogeneousPart_of_eq (ι_mem_homogeneousPart _) h3)
  · have h3 : KLPiece.deg C α h (Sum.inr (Sum.inr (Sum.inl (-1, i, lam)))) = n := by
      exact_mod_cast h2.trans hn.symm
    exact mk_mem_grading_deg _ _ _ (mem_homogeneousPart_of_eq (ι_mem_homogeneousPart _) h3)

/-- With such a form `B`, over a non-trivial ring: a dot on a strand labelled `i` is homogeneous
of the integer degree `n` exactly when `n = B(α_i, α_i)`, and a crossing of parallel strands
labelled `i` and `j` exactly when `n = -B(α_i, α_j)`. -/
theorem dot_cross_mem_deg_iff_form [Nontrivial k] (B : X →+ X →+ ℚ)
    (hsymm : ∀ x y, B x y = B y x) (hd : ∀ i, B (α i) (α i) / 2 = C.d i)
    (hB : ∀ i lam, 2 * B (α i) lam / B (α i) (α i) = h i lam) (s : ℤˣ) (i j : I) (mu : X)
    (n : ℤ) :
    (dot k α s i mu ∈ degreePart k α C h hα _ _ n ↔ (n : ℚ) = B (α i) (α i)) ∧
      (cross k α (s, i) (s, j) mu ∈ degreePart k α C h hα _ _ n ↔ (n : ℚ) = -B (α i) (α j)) := by
  obtain ⟨h1, h2⟩ := deg_dot_cross_eq_form α C h B hsymm hd hB s i j mu
  refine ⟨(layer_mem_deg_iff k α C h hα _ _ _ (isDiag_dot α s i mu) n).trans ?_,
    (layer_mem_deg_iff k α C h hα _ _ _ (isDiag_cross α (s, i) (s, j) mu) n).trans ?_⟩
  · rw [← h1]
    norm_cast
  · rw [← h2]
    norm_cast

/-- With such a form `B`, over a non-trivial ring: the cup `∅ → E_i F_i` and the cap
`E_i F_i → ∅` that enclose the weight `λ` are homogeneous of the integer degree `n` exactly when
`n = -B(λ, α_i) - d_i`. -/
theorem cup_cap_EF_mem_deg_iff_form [Nontrivial k] (B : X →+ X →+ ℚ)
    (hsymm : ∀ x y, B x y = B y x) (hd : ∀ i, B (α i) (α i) / 2 = C.d i)
    (hB : ∀ i lam, 2 * B (α i) lam / B (α i) (α i) = h i lam) (i : I) (lam : X) (n : ℤ) :
    (cup k α 1 i lam ∈ degreePart k α C h hα _ _ n ↔ (n : ℚ) = -B lam (α i) - C.d i) ∧
      (cap k α 1 i lam ∈ degreePart k α C h hα _ _ n ↔ (n : ℚ) = -B lam (α i) - C.d i) := by
  obtain ⟨h1, h2, -, -⟩ := deg_cup_cap_eq_form α C h B hsymm hd hB i lam
  refine ⟨(layer_mem_deg_iff k α C h hα _ _ _ (isDiag_cup α 1 i lam) n).trans ?_,
    (layer_mem_deg_iff k α C h hα _ _ _ (isDiag_cap α 1 i lam) n).trans ?_⟩
  · rw [← h1]
    norm_cast
  · rw [← h2]
    norm_cast

/-- With such a form `B`, over a non-trivial ring: the cup `∅ → F_i E_i` and the cap
`F_i E_i → ∅` that enclose the weight `λ` are homogeneous of the integer degree `n` exactly when
`n = B(λ, α_i) - d_i`. -/
theorem cup_cap_FE_mem_deg_iff_form [Nontrivial k] (B : X →+ X →+ ℚ)
    (hsymm : ∀ x y, B x y = B y x) (hd : ∀ i, B (α i) (α i) / 2 = C.d i)
    (hB : ∀ i lam, 2 * B (α i) lam / B (α i) (α i) = h i lam) (i : I) (lam : X) (n : ℤ) :
    (cup k α (-1) i lam ∈ degreePart k α C h hα _ _ n ↔ (n : ℚ) = B lam (α i) - C.d i) ∧
      (cap k α (-1) i lam ∈ degreePart k α C h hα _ _ n ↔ (n : ℚ) = B lam (α i) - C.d i) := by
  obtain ⟨-, -, h3, h4⟩ := deg_cup_cap_eq_form α C h B hsymm hd hB i lam
  refine ⟨(layer_mem_deg_iff k α C h hα _ _ _ (isDiag_cup α (-1) i lam) n).trans ?_,
    (layer_mem_deg_iff k α C h hα _ _ _ (isDiag_cap α (-1) i lam) n).trans ?_⟩
  · rw [← h3]
    norm_cast
  · rw [← h4]
    norm_cast

/-! ### The generators of the 2-category of Khovanov and Lauda -/

/-- The generators of the 2-category `KacMoody.U` of Khovanov and Lauda as elementary diagrams:
the dot and the crossing on upward strands; the unit `η_{i,μ}`, the cup `∅ → F_i E_i` below the
weight `μ`, which encloses `μ + α_i`; the counit `ε_{i,μ}`, the cap `E_i F_i → ∅` above the
weight `μ`, which encloses `μ - α_i`; the unit `η'_{i,μ}`, the cup `∅ → E_i F_i`, which encloses
`μ - α_i`; the counit `ε'_{i,μ}`, the cap `F_i E_i → ∅`, which encloses `μ + α_i`. -/
def ofGen (α : I → X) : Gen I X (LeftGen I X) → KLPiece I X
  | Sum.inl (i, mu) => Sum.inl (1, i, mu)
  | Sum.inr (Sum.inl (i, j, mu)) => Sum.inr (Sum.inl ((1, i), (1, j), mu))
  | Sum.inr (Sum.inr (Sum.inl (i, mu))) => Sum.inr (Sum.inr (Sum.inl (-1, i, act α (1, i) mu)))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, mu)))) =>
      Sum.inr (Sum.inr (Sum.inr (1, i, act α (-1, i) mu)))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, mu))))) =>
      Sum.inr (Sum.inr (Sum.inl (1, i, act α (-1, i) mu)))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, mu))))) =>
      Sum.inr (Sum.inr (Sum.inr (-1, i, act α (1, i) mu)))

/-- A generator of `KacMoody.U` and its elementary diagram have the same weight on the right,
start at the same word and end at the same word. -/
theorem reg_dom_cod_ofGen (g : Gen I X (LeftGen I X)) :
    KLPiece.reg α (ofGen α g) = Gen.reg leftReg g ∧
      KLPiece.dom (ofGen α g) = Gen.dom leftDom g ∧
      KLPiece.cod (ofGen α g) = Gen.cod leftCod g := by
  rcases g with ⟨i, mu⟩ | ⟨i, j, mu⟩ | ⟨i, mu⟩ | ⟨i, mu⟩ | ⟨i, mu⟩ | ⟨i, mu⟩ <;>
    simp [ofGen, KLPiece.reg, KLPiece.dom, KLPiece.cod, Gen.reg, Gen.dom, Gen.cod, leftReg,
      leftDom, leftCod, act]

include hα in
/-- The degree of the elementary diagram of a generator of `KacMoody.U` is the degree that the
grading `KacMoody.U.grading` gives to the generator. -/
theorem deg_ofGen (g : Gen I X (LeftGen I X)) :
    KLPiece.deg C α h (ofGen α g) = Gen.deg C h (leftDeg C h) g := by
  rcases g with ⟨i, mu⟩ | ⟨i, j, mu⟩ | ⟨i, mu⟩ | ⟨i, mu⟩ | ⟨i, mu⟩ | ⟨i, mu⟩ <;>
    simp only [ofGen, KLPiece.deg, rootPairing, Gen.deg, leftDeg, act, map_add, map_zsmul, hα,
      C.cartan_diag, Units.val_one, Units.val_neg, smul_eq_mul, if_true] <;>
    ring

/-- In `Ũ`, the elementary diagram of a generator of `KacMoody.U`, with any words on its two
sides, is homogeneous of the degree that the grading of `KacMoody.U` gives to the generator. -/
theorem ofGen_mem_deg {a b : UTilde k α} (f f' : a ⟶ b) (u v : List (Letter I))
    (g : Gen I X (LeftGen I X))
    (hl : IsDiag (act α) (KLPiece.reg α) KLPiece.dom KLPiece.cod a.as f.1 f'.1
      [(u, ofGen α g, v)]) :
    cell f f' (FreeAlgebra.ι k (u, ofGen α g, v)) (ι_mem_cells hl) ∈
      degreePart k α C h hα f f' (Gen.deg C h (leftDeg C h) g) :=
  mk_mem_grading_deg _ _ _
    (mem_homogeneousPart_of_eq (ι_mem_homogeneousPart _) (deg_ofGen α C h hα g))

/-! ### The diagrams reflected in a vertical line -/

/-- The elementary diagram `g` reflected in a vertical line, as a piece of the diagrams of
`KLR.UTilde`, and the weight of the region on the left of this piece. -/
def reflect (α : I → X) : KLPiece I X → KLR.Generator I × X
  | Sum.inl (s, i, mu) => (.dot (i, s), mu)
  | Sum.inr (Sum.inl (a, b, mu)) => (.crossing b.swap a.swap, mu)
  | Sum.inr (Sum.inr (Sum.inl (s, i, lam))) => (.cup i (-s), act α (s, i) lam)
  | Sum.inr (Sum.inr (Sum.inr (s, i, lam))) => (.cap i (-s), act α (s, i) lam)

/-- Reflection carries the elementary diagrams, each exactly once, to the pieces of the diagrams of
`KLR.UTilde` with a weight on their left. -/
theorem reflect_bijective : Function.Bijective (reflect α) := by
  refine Function.bijective_iff_has_inverse.2 ⟨fun
    | (.dot a, mu) => Sum.inl (a.2, a.1, mu)
    | (.crossing a b, mu) => Sum.inr (Sum.inl (b.swap, a.swap, mu))
    | (.cup i s, mu) => Sum.inr (Sum.inr (Sum.inl (-s, i, act α (s, i) mu)))
    | (.cap i s, mu) => Sum.inr (Sum.inr (Sum.inr (-s, i, act α (s, i) mu))), ?_, ?_⟩
  · rintro (⟨s, i, mu⟩ | ⟨a, b, mu⟩ | ⟨s, i, mu⟩ | ⟨s, i, mu⟩) <;> simp [reflect, act]
  · rintro ⟨a | ⟨a, b⟩ | ⟨i, s⟩ | ⟨i, s⟩, mu⟩ <;> simp [reflect, act]

/-- The reflected piece has the weight on its left that was on the right, and it starts and ends at
the words read backwards. -/
theorem reflect_eq (g : KLPiece I X) :
    (reflect α g).2 = KLPiece.reg α g ∧
      (reflect α g).1.bottom = ((KLPiece.dom g).map Prod.swap).reverse ∧
      (reflect α g).1.top = ((KLPiece.cod g).map Prod.swap).reverse := by
  rcases g with ⟨s, i, mu⟩ | ⟨a, b, mu⟩ | ⟨s, i, mu⟩ | ⟨s, i, mu⟩ <;>
    simp [reflect, KLPiece.reg, KLPiece.dom, KLPiece.cod, KLR.Generator.bottom, KLR.Generator.top]

/-- Reflection keeps the degree: for a root datum with a form of square lengths `2 d_i`, an
elementary diagram has the degree of its reflection in `KLR.UTilde`. -/
theorem degree_reflect {Y : Type*} [AddCommGroup Y] (D : C.cartan.RootDatum X Y)
    (S : D.SymmetrizedForm)
    (hS : ∀ i, S.form (D.simpleRoot i) (D.simpleRoot i) = 2 * (C.d i : ℚ)) (g : KLPiece I X) :
    (reflect D.simpleRoot g).1.degree S (reflect D.simpleRoot g).2 =
      KLPiece.deg C D.simpleRoot (fun i => (D.pairing (D.simpleCoroot i)).toAddMonoidHom) g := by
  have hp : ∀ i mu, S.form mu (D.simpleRoot i) =
      (C.d i : ℚ) * D.pairing (D.simpleCoroot i) mu := fun i mu => by
    rw [S.symm, S.form_simpleRoot, hS]
    ring
  rcases g with ⟨s, i, mu⟩ | ⟨⟨s, i⟩, ⟨t, j⟩, mu⟩ | ⟨s, i, mu⟩ | ⟨s, i, mu⟩
  · simp [reflect, KLR.Generator.degree, KLPiece.deg, rootPairing, hp]
  · by_cases hst : s = t
    · simp [reflect, KLR.Generator.degree, KLPiece.deg, rootPairing, hp, hst]
    · simp [reflect, KLR.Generator.degree, KLPiece.deg, hst, Ne.symm hst]
  · simp [reflect, KLR.Generator.degree, KLPiece.deg, rootPairing, hp, act,
      D.pairing_simpleCoroot_simpleRoot, C.cartan_diag]
  · simp [reflect, KLR.Generator.degree, KLPiece.deg, rootPairing, hp, act,
      D.pairing_simpleCoroot_simpleRoot, C.cartan_diag]

end KacMoody.UTilde.Sanity
