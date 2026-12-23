import Canon.Lemmas.BraidRep.CablePlace

/-!
# The braiding of two cables as a word of crossings of strands

Under the isomorphism `BraidRep.cableIso V m n : (V^{⊗m})^{⊗n} ≅ V^{⊗(m n)}`, the braiding of the
cables `k`, `k + 1` of `n + 1` cables of `m` strands each is the composite of `m²` braidings of
adjacent strands of `V^{⊗(m (n + 1))}`, at the positions listed by `Braid.cableWord m k`.

* `Braid.blockWord a b`: the positions of the `a b` crossings by which a block of `a` strands
  crosses a block of `b` strands.
* `BraidRep.strandCross_hom`, `BraidRep.blockCross_hom`: a strand, or a block of strands,
  crossing a block of strands, as a word of crossings.
* `BraidRep.cableIso_inv_gen_hom`: the braid generator of the cables as the word of crossings.
-/

namespace Braid

/-- The positions of the `a b` crossings by which a block of `a` strands, at the positions
`0, …, a - 1`, crosses a block of `b` strands to its right, in the order in which the crossings
are made: the last strand of the block crosses first. For `s = a - 1, …, 0` the positions
`s, s + 1, …, s + b - 1`. -/
def blockWord (a b : ℕ) : List ℕ :=
  (List.range a).reverse.flatMap fun s => (List.range b).map fun t => s + t

/-- A block of `a + 1` strands crosses by the crossings of its last `a` strands, which lie one
position to the right, and then by those of its first strand. -/
theorem blockWord_succ (a b : ℕ) :
    blockWord (a + 1) b = (blockWord a b).map (· + 1) ++ List.range b := by
  simp only [blockWord, List.range_succ_eq_map, List.reverse_cons, List.flatMap_append,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_flatMap, List.map_map,
    ← List.map_reverse, List.flatMap_map]
  congr 1
  · refine List.flatMap_congr fun s _ => List.map_congr_left fun t _ => ?_
    simp only [Function.comp_apply]
    omega
  · simp

/-- The first two cables cross as two blocks of `m` strands. -/
theorem cableWord_zero (m : ℕ) : cableWord m 0 = blockWord m m := by
  simp only [cableWord, blockWord, Nat.mul_zero, Nat.zero_add]

/-- The crossings of the cables `k + 1`, `k + 2` lie `m` positions to the right of those of the
cables `k`, `k + 1`. -/
theorem cableWord_succ (m k : ℕ) : cableWord m (k + 1) = (cableWord m k).map (· + m) := by
  simp only [cableWord, List.map_flatMap, List.map_map]
  refine List.flatMap_congr fun s _ => List.map_congr_left fun t _ => ?_
  simp only [Function.comp_apply, Nat.mul_succ]
  omega

end Braid

namespace BraidRep

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Cast

variable (V : C)

/-- The identification of two tensor powers of `V` with equal numbers of factors. -/
def castPow {N N' : ℕ} (h : N = N') : tensorPow V N ⟶ tensorPow V N' :=
  eqToHom (congrArg (tensorPow V) h)

/-- The identification of a tensor power with itself is the identity. -/
theorem castPow_rfl (N : ℕ) : castPow V (rfl : N = N) = 𝟙 _ := rfl

/-- The identifications of tensor powers compose. -/
theorem castPow_trans {N N' N'' : ℕ} (h : N = N') (h' : N' = N'') :
    castPow V h ≫ castPow V h' = castPow V (h.trans h') := by
  subst h h'
  exact Category.id_comp _

/-- One more strand on the left of a morphism between tensor powers of `V`. -/
def shiftHom {N N' : ℕ} (f : tensorPow V N ⟶ tensorPow V N') :
    tensorPow V (N + 1) ⟶ tensorPow V (N' + 1) :=
  V ◁ f

/-- Adding a strand on the left is compatible with composition. -/
theorem shiftHom_comp {N N' N'' : ℕ} (f : tensorPow V N ⟶ tensorPow V N')
    (g : tensorPow V N' ⟶ tensorPow V N'') :
    shiftHom V (f ≫ g) = shiftHom V f ≫ shiftHom V g :=
  MonoidalCategory.whiskerLeft_comp V f g

/-- One more strand on the left of an identification of tensor powers. -/
theorem shiftHom_castPow {N N' : ℕ} (h : N = N') :
    shiftHom V (castPow V h) = castPow V (congrArg (· + 1) h) := by
  subst h
  exact MonoidalCategory.whiskerLeft_id _ _

end Cast

variable [BraidedCategory C] (V : C)

/-- One more strand on the left shifts the position of a crossing by one. -/
theorem shiftHom_genNat (M i : ℕ) : shiftHom V (genNat V M i) = genNat V (M + 1) (i + 1) := by
  rw [genNat_eq_placeNat, genNat_eq_placeNat, placeNat_succ]
  rfl

/-- One more strand on the left shifts the positions of a word by one. -/
theorem shiftHom_genWord (M : ℕ) (w : List ℕ) :
    shiftHom V (genWord V M w) = genWord V (M + 1) (w.map (· + 1)) := by
  induction w with
  | nil => exact MonoidalCategory.whiskerLeft_id _ _
  | cons i w ih =>
    rw [List.map_cons, genWord_cons, genWord_cons, shiftHom_comp, ih, shiftHom_genNat]

/-- A word of crossings commutes with the identification of equal tensor powers. -/
theorem castPow_comp_genWord {N N' : ℕ} (h : N = N') (w : List ℕ) :
    castPow V h ≫ genWord V N' w = genWord V N w ≫ castPow V h := by
  subst h
  rw [castPow_rfl, Category.id_comp, Category.comp_id]

/-- A strand crosses `b + 1` strands by crossing the first one and then the remaining `b`. -/
theorem strandCross_succ_hom (c b : ℕ) : (strandCross V c (b + 1)).hom =
    genNat V (c + b + 1 + 1) 0 ≫ shiftHom V (strandCross V c b).hom := by
  rw [strandCross_succ]
  rfl

/-- A block of `a + 1` strands crosses a block of `b` strands by letting its last `a` strands
cross first and then its first strand. -/
theorem blockCross_succ_hom (a b n : ℕ) : (blockCross V (a + 1) b n).hom =
    shiftHom V (blockCross V a b n).hom ≫ (strandCross V (n + a) b).hom := by
  rw [blockCross_succ]
  rfl

/-- One strand crosses a block of `b` strands by the crossings at the positions
`0, 1, …, b - 1`, in this order. -/
theorem strandCross_hom (c : ℕ) : ∀ b : ℕ, (strandCross V c b).hom =
    genWord V (c + b + 1) (List.range b) ≫ castPow V (by omega : c + b + 1 = c + 1 + b)
  | 0 => by
    rw [strandCross_zero]
    exact (Category.id_comp _).symm
  | b + 1 => by
    have e1 : shiftHom V (strandCross V c b).hom =
        genWord V (c + b + 1 + 1) ((List.range b).map (· + 1)) ≫
          castPow V (by omega : c + b + 1 + 1 = c + 1 + b + 1) := by
      rw [strandCross_hom c b, shiftHom_comp, shiftHom_genWord, shiftHom_castPow]
    have e2 : genWord V (c + b + 1 + 1) (List.range (b + 1)) =
        genNat V (c + b + 1 + 1) 0 ≫ genWord V (c + b + 1 + 1) ((List.range b).map (· + 1)) := by
      rw [List.range_succ_eq_map, genWord_cons]
    have e3 := strandCross_succ_hom V c b
    rw [e1, ← Category.assoc, ← e2] at e3
    exact e3

/-- A block of `a` strands crosses a block of `b` strands by the crossings at the positions
listed by `Braid.blockWord a b`. -/
theorem blockCross_hom (b n : ℕ) : ∀ a : ℕ, (blockCross V a b n).hom =
    genWord V (n + b + a) (Braid.blockWord a b) ≫
      castPow V (by omega : n + b + a = n + a + b)
  | 0 => by
    rw [blockCross_zero]
    exact (Category.id_comp _).symm
  | a + 1 => by
    have e1 : shiftHom V (blockCross V a b n).hom =
        genWord V (n + b + a + 1) ((Braid.blockWord a b).map (· + 1)) ≫
          castPow V (by omega : n + b + a + 1 = n + a + b + 1) := by
      rw [blockCross_hom b n a, shiftHom_comp, shiftHom_genWord, shiftHom_castPow]
    have e3 := blockCross_succ_hom V a b n
    rw [e1, strandCross_hom, Category.assoc, ← Category.assoc (castPow V _),
      castPow_comp_genWord, Category.assoc, castPow_trans, ← Category.assoc, ← genWord_append,
      ← Braid.blockWord_succ] at e3
    exact e3

/-- **The braiding of two adjacent cables is a word of crossings of strands.** Under the
isomorphism `(V^{⊗m})^{⊗(n + 1)} ≅ V^{⊗(m (n + 1))}`, the braid generator that crosses the
cables `k`, `k + 1` of `n + 1` cables of `m` strands is the composite of the braidings of
adjacent strands at the positions listed by `Braid.cableWord m k`. -/
theorem cableIso_inv_gen_hom (m : ℕ) : ∀ (n : ℕ) (k : Fin n),
    (cableIso V m (n + 1)).inv ≫ (gen (tensorPow V m) n k).hom ≫ (cableIso V m (n + 1)).hom =
      genWord V (m * (n + 1)) (Braid.cableWord m k)
  | 0, k => k.elim0
  | n + 1, k => by
    induction k using Fin.cases with
    | zero =>
      have h := flatIso_swap_aux (A := tensorPow V m) (B := tensorPow V m) (cableIso V m n)
        (tensorPowMul V m (m * n + m)).inv (tensorPowMul V m (m * n)).inv
        (tensorPowMul V m (m * n)).hom (tensorPowMul V m (m * n + m)).hom
      have h2 := blockCross_hom V m (m * n) m
      rw [Fin.val_zero, Braid.cableWord_zero]
      refine Eq.trans ?_ (h2.trans (Category.comp_id _))
      exact h
    | succ j =>
      have ih := cableIso_inv_gen_hom m n j
      have h2 := tensorPowMul_conj_whiskerLeft_genWord V (m * (n + 1)) m (Braid.cableWord m j)
      rw [Fin.val_succ, Braid.cableWord_succ]
      refine Eq.trans ?_ h2
      rw [← ih]
      change ((tensorPowMul V m (m * (n + 1))).inv ≫
          tensorPow V m ◁ (cableIso V m (n + 1)).inv) ≫
        tensorPow V m ◁ (gen (tensorPow V m) n j).hom ≫
          tensorPow V m ◁ (cableIso V m (n + 1)).hom ≫ (tensorPowMul V m (m * (n + 1))).hom = _
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]

end BraidRep
