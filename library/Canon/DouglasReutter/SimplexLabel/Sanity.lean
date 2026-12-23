import Canon.DouglasReutter.SimplexLabel
import Canon.Lemmas.Bicategory.GradedWords.CopiesPrefusion
import Canon.Lemmas.Bicategory.GradedWords.Lines
import Canon.Lemmas.DouglasReutter.LineState

/-!
# Tests for the semisimplicial set of labelled simplices and for state labels

* `ΔC` has one 0-simplex; its 1-simplices are exactly the simple objects; a 2-simplex is
  determined by its three objects and its 1-morphism, every such quadruple occurs, and the
  three coface maps read off `A`, `X` and `Y`.
* For the 2-vector spaces graded by `ℤ/2` the quadruple `(1, 1, 0, ℚ)` is a 2-simplex and no
  2-simplex has the object `1` on all three edges.
* The labels of a state at a 4-simplex are the values of the state on its edges and triangles,
  and the faces of the labelling are the labellings of the faces.
-/

namespace DouglasReutter.SimplexLabelSanity

open CategoryTheory Bicategory SemistrictMonoidal PreAbstractSimplicialComplex Opposite
open GradedWords

universe w v u

section General

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)] (M : SemistrictMonoidal B)

/-- The ordinal `[n]` of the truncated semisimplex category. -/
abbrev ordinal (n : ℕ) (hn : n ≤ 2) :
    (ObjectProperty.FullSubcategory fun m : SemiSimplexCategory => m.len ≤ 2)ᵒᵖ :=
  op ⟨⟨n⟩, hn⟩

/-- The increasing map of `[1]` to `[2]` with the image `{a, b}`. -/
def coface (a b : Fin 3) (h : a < b) : ordinal 2 le_rfl ⟶ ordinal 1 (by omega) :=
  (ObjectProperty.homMk (SemiSimplexCategory.homEquiv.symm
    (OrderEmbedding.ofStrictMono ![a, b] (by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all)))).op

/-- There is no pair of vertices `a < b` in `[0]`. -/
theorem not_lt_fin_one (a b : Fin 1) : ¬a < b := by
  revert a b
  decide

/-- `ΔC` has exactly one 0-simplex. -/
theorem existsUnique_zero_simplex :
    ∃! _σ : (truncatedSimplexSet M).obj (ordinal 0 (by omega)), True := by
  let σ₀ : SimplexLabel M 0 :=
    ⟨fun a b h => absurd h (not_lt_fin_one a b), fun a b _ h _ => absurd h (not_lt_fin_one a b)⟩
  have key : ∀ σ : SimplexLabel M 0, σ = σ₀ := by
    rintro ⟨o, m⟩
    obtain rfl : o = fun a b h => absurd h (not_lt_fin_one a b) := by
      funext a b h
      exact absurd h (not_lt_fin_one a b)
    obtain rfl : m = fun a b _ h _ => absurd h (not_lt_fin_one a b) := by
      funext a b c h
      exact absurd h (not_lt_fin_one a b)
    rfl
  exact ⟨σ₀, trivial, fun σ _ => key σ⟩

/-- `ΔC` has a value at the ordinal `[0]`, and it is inhabited. -/
theorem nonempty_zero_simplices :
    Nonempty ((truncatedSimplexSet M).obj (op ⟨⟨0⟩, Nat.zero_le 2⟩)) :=
  ⟨(existsUnique_zero_simplex M).exists.choose⟩

/-- The 1-simplices of `ΔC` are the simple objects. -/
theorem one_simplex_bijective :
    Function.Bijective fun σ : (truncatedSimplexSet M).obj (ordinal 1 (by omega)) =>
      (σ : SimplexLabel M 1).obj 0 1 Fin.zero_lt_one := by
  constructor
  · rintro ⟨o, m⟩ ⟨o', m'⟩ e
    obtain rfl : o = o' := by
      funext a b hab
      obtain rfl : a = 0 := by revert a b; decide
      obtain rfl : b = 1 := by revert b; decide
      exact e
    congr 1
    funext a b c hab hbc
    exact absurd hbc (by revert a b c; decide)
  · intro A
    exact ⟨⟨fun _ _ _ => A, fun a b c hab hbc => absurd (hab.trans hbc)
      (by revert a b c; decide)⟩, rfl⟩

/-- The 2-simplex `(A, X, Y, f)`. -/
def quadruple {A X Y : B} (hA : IsSimple A) (hX : IsSimple X) (hY : IsSimple Y)
    (f : M.tensorObj A X ⟶ Y) (hf : Simple f) : SimplexLabel M 2 :=
  ⟨fun a b _ => if a = 1 then ⟨X, hX⟩ else if b = 1 then ⟨A, hA⟩ else ⟨Y, hY⟩,
    fun a b c hab hbc =>
    match a, b, c, hab, hbc with
    | 0, 1, 2, _, _ => ⟨f, hf⟩
    | ⟨0, _⟩, ⟨0, _⟩, _, h, _ => absurd h (by simp)
    | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩, _, h => absurd h (by simp)
    | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩, _, h => absurd h (by simp)
    | ⟨0, _⟩, ⟨2, _⟩, ⟨_, _⟩, _, h => absurd h (by simp; omega)
    | ⟨1, _⟩, ⟨0, _⟩, _, h, _ => absurd h (by simp)
    | ⟨1, _⟩, ⟨1, _⟩, _, h, _ => absurd h (by simp)
    | ⟨1, _⟩, ⟨2, _⟩, ⟨_, _⟩, _, h => absurd h (by simp; omega)
    | ⟨2, _⟩, ⟨_, _⟩, _, h, _ => absurd h (by simp; omega)⟩

/-- Every quadruple `(A, X, Y, f)` is a 2-simplex of `ΔC`; its face with the image `{0, 1}` is
`A`, the one with the image `{1, 2}` is `X` and the one with the image `{0, 2}` is `Y`. -/
theorem faces_quadruple {A X Y : B} (hA : IsSimple A) (hX : IsSimple X) (hY : IsSimple Y)
    (f : M.tensorObj A X ⟶ Y) (hf : Simple f) :
    let q : (truncatedSimplexSet M).obj (ordinal 2 le_rfl) := quadruple M hA hX hY f hf
    ((((truncatedSimplexSet M).map (coface 0 1 (by decide))) q : SimplexLabel M 1).obj 0 1
        Fin.zero_lt_one).1 = A ∧
      ((((truncatedSimplexSet M).map (coface 1 2 (by decide))) q : SimplexLabel M 1).obj 0 1
        Fin.zero_lt_one).1 = X ∧
      ((((truncatedSimplexSet M).map (coface 0 2 (by decide))) q : SimplexLabel M 1).obj 0 1
        Fin.zero_lt_one).1 = Y :=
  ⟨rfl, rfl, rfl⟩

/-- A 2-simplex of `ΔC` is determined by its three objects and its 1-morphism. -/
theorem two_simplex_ext (σ τ : (truncatedSimplexSet M).obj (ordinal 2 le_rfl))
    (h₀ : (σ : SimplexLabel M 2).obj = (τ : SimplexLabel M 2).obj)
    (h : HEq ((σ : SimplexLabel M 2).hom 0 1 2 (by decide) (by decide))
      ((τ : SimplexLabel M 2).hom 0 1 2 (by decide) (by decide))) : σ = τ := by
  obtain ⟨o, m⟩ := σ
  obtain ⟨o', m'⟩ := τ
  change o = o' at h₀
  subst h₀
  congr 1
  funext a b c hab hbc
  obtain rfl : a = 0 := by revert a b c; decide
  obtain rfl : b = 1 := by revert b c; decide
  obtain rfl : c = 2 := by revert c; decide
  exact eq_of_heq h

/-- The 1-morphism of a 2-simplex of `ΔC` is simple. -/
theorem two_simplex_simple (σ : (truncatedSimplexSet M).obj (ordinal 2 le_rfl)) :
    Simple ((σ : SimplexLabel M 2).hom 0 1 2 (by decide) (by decide)).1 :=
  ((σ : SimplexLabel M 2).hom 0 1 2 _ _).2

/-- A labelling of the standard simplex is the same thing as a state of the complex of all its
faces: taking the labels of a state at the whole simplex is a bijection. -/
theorem states_standard_simplex_bijective (n : ℕ) :
    Function.Bijective fun Γ : State M (⊤ : PreAbstractSimplicialComplex (Fin (n + 1))) =>
      Γ.simplexLabel (OrderIso.refl _).toOrderEmbedding
        (Finset.map_nonempty.2 Finset.univ_nonempty) := by
  constructor
  · rintro ⟨o, m, ho, hm⟩ ⟨o', m', ho', hm'⟩ e
    obtain rfl : o = o' := by
      funext ⟨⟨a, b⟩, hab, hf⟩
      exact congrArg (fun σ : SimplexLabel M n => (σ.obj a b hab).1) e
    obtain rfl : m = m' := by
      funext ⟨⟨a, b, c⟩, hab, hbc, hf⟩
      simp only [State.simplexLabel, SimplexLabel.mk.injEq, heq_eq_eq, true_and] at e
      exact congrArg Subtype.val
        (congrFun (congrFun (congrFun (congrFun (congrFun e a) b) c) hab) hbc)
    rfl
  · intro σ
    exact ⟨⟨fun x => (σ.obj x.1.1 x.1.2 x.2.1).1,
      fun t => (σ.hom t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2.1).1,
      fun x => (σ.obj _ _ _).2, fun t => (σ.hom _ _ _ _ _).2⟩, rfl⟩

variable {V : Type} [LinearOrder V] {K : PreAbstractSimplicialComplex V} (Γ : State M K)

/-- The object label of a state at an edge of a simplex is the object of that edge. -/
theorem simplexLabel_obj {p : ℕ} (τ : Fin (p + 1) ↪o V)
    (hτ : Finset.univ.map τ.toEmbedding ∈ K.faces) (a b : Fin (p + 1)) (h : a < b)
    (H : {τ a, τ b} ∈ K.faces) :
    ((Γ.simplexLabel τ hτ).obj a b h).1 = Γ.obj ⟨(τ a, τ b), τ.lt_iff_lt.2 h, H⟩ :=
  rfl

/-- The labels of a state at the tetrahedra of a complex compose to its two state labels. -/
theorem assocLeft_simplexLabel (κ : K.OrdTetrahedron) (τ : Fin 4 ↪o V)
    (hτ : Finset.univ.map τ.toEmbedding ∈ K.faces)
    (e : (τ 0, τ 1, τ 2, τ 3) = κ.1) :
    let σ := Γ.simplexLabel τ hτ
    HEq (assocLeft M (σ.hom 0 1 2 (by decide) (by decide)).1
      (σ.hom 0 2 3 (by decide) (by decide)).1) (Γ.assocLabels κ).1 ∧
    HEq (assocRight M (σ.hom 1 2 3 (by decide) (by decide)).1
      (σ.hom 0 1 3 (by decide) (by decide)).1) (Γ.assocLabels κ).2 := by
  obtain ⟨p, hp⟩ := κ
  change _ = p at e
  subst e
  exact ⟨HEq.rfl, HEq.rfl⟩

end General

section GradedVectorSpaces

/-- The 2-vector spaces graded by `ℤ/2`. -/
abbrev twoVec :=
  Copies.semistrict (MonoidHom.id (Multiplicative (ZMod 2))) (Bichar.trivial PUnit ℚ)

attribute [local instance] MonoidalSingleObj.preadditiveHom MonoidalSingleObj.linearHom

/-- The quadruple `(1, 1, 0, ℚ)` is a 2-simplex of `ΔC` for the 2-vector spaces graded by
`ℤ/2`. -/
theorem exists_one_one_zero :
    ∃ σ : (truncatedSimplexSet twoVec).obj (ordinal 2 le_rfl),
      ((σ : SimplexLabel twoVec 2).obj 0 1 (by decide)).1.as = Multiplicative.ofAdd 1 ∧
      ((σ : SimplexLabel twoVec 2).obj 1 2 (by decide)).1.as = Multiplicative.ofAdd 1 ∧
      ((σ : SimplexLabel twoVec 2).obj 0 2 (by decide)).1.as = Multiplicative.ofAdd 0 :=
  ⟨quadruple twoVec (A := ⟨Multiplicative.ofAdd 1⟩) (X := ⟨Multiplicative.ofAdd 1⟩)
    (Y := ⟨Multiplicative.ofAdd 0⟩) (Copies.isSimple _) (Copies.isSimple _) (Copies.isSimple _)
    (Copies.ofEq (by decide) (line PUnit.unit)) (Copies.simple_ofEq_line _ _), rfl, rfl, rfl⟩

/-- No 2-simplex of `ΔC` for the 2-vector spaces graded by `ℤ/2` has the object `1` on all
three edges. -/
theorem not_one_one_one (σ : (truncatedSimplexSet twoVec).obj (ordinal 2 le_rfl)) :
    ¬(((σ : SimplexLabel twoVec 2).obj 0 1 (by decide)).1.as = Multiplicative.ofAdd 1 ∧
      ((σ : SimplexLabel twoVec 2).obj 1 2 (by decide)).1.as = Multiplicative.ofAdd 1 ∧
      ((σ : SimplexLabel twoVec 2).obj 0 2 (by decide)).1.as = Multiplicative.ofAdd 1) := by
  rintro ⟨h₁, h₂, h₃⟩
  have := ((σ : SimplexLabel twoVec 2).hom 0 1 2 (by decide) (by decide)).2
  have e := Copies.eq_of_not_isZero (Simple.not_isZero
    ((σ : SimplexLabel twoVec 2).hom 0 1 2 _ _).1)
  simp only [MonoidHom.id_apply] at e
  change _ * _ = _ at e
  rw [h₁, h₂, h₃] at e
  revert e
  decide

/-- For the 2-vector spaces graded by `ℤ/2` the face of a 2-simplex with the image `{1, 2}` has
the object on the edge `12`. -/
theorem face_one_two (σ : (truncatedSimplexSet twoVec).obj (ordinal 2 le_rfl)) :
    ((((truncatedSimplexSet twoVec).map (coface 1 2 (by decide))) σ : SimplexLabel twoVec 1).obj 0 1
        Fin.zero_lt_one).1.as = ((σ : SimplexLabel twoVec 2).obj 1 2 (by decide)).1.as :=
  rfl

end GradedVectorSpaces

section Values

attribute [local instance] MonoidalSingleObj.preadditiveHom MonoidalSingleObj.linearHom

variable {k : Type} [Field k] (c : Bichar (ZMod 7) k)

/-- The 4-simplex `1 < 2 < 4 < 5 < 6` of natural numbers. -/
def quint : Fin 5 ↪o ℕ :=
  OrderEmbedding.ofStrictMono ![1, 2, 4, 5, 6] (by
    intro i j h; fin_cases i <;> fin_cases j <;> simp_all)

/-- The state of lines of the function `(x, y, z) ↦ x + 3 y + 5 z` labels the triangle `(abc)`
of the 4-simplex `1 < 2 < 4 < 5 < 6` by the line of `τ a + 3 τ b + 5 τ c`: for `(024)`, the
vertices `1, 4, 6`, by the line of degree `1`. -/
theorem simplexLabel_hom_line :
    ((((DouglasReutter.lineState c (⊤ : PreAbstractSimplicialComplex ℕ)
        fun t => (t.1.1 : ZMod 7) + 3 * t.1.2.1 + 5 * t.1.2.2).simplexLabel quint
          ⟨1, Finset.mem_map.2 ⟨0, Finset.mem_univ _, rfl⟩⟩).hom 0 2 4 (by decide) (by decide)).1 : Word (ZMod 7) k) =
      line 1 := by
  change (line ((1 : ZMod 7) + 3 * 4 + 5 * 6) : Word (ZMod 7) k) = line 1
  congr 1

end Values

end DouglasReutter.SimplexLabelSanity
