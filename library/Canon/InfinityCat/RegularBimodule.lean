/-
The bimodule of an algebra over itself, as a left module over the algebra tensor its opposite.
-/
import Canon.InfinityCat.DeltaCut
import Canon.InfinityCat.LeftModuleObject
import Canon.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.InfinityCat.CutBaseChange
import Canon.Lemmas.InfinityCat.DeltaCut

/-!
# An algebra as a bimodule over itself

Let `A` be an algebra in a symmetric monoidal infinity-category `q : V ⟶ N(Fin_*)`, seen in the
monoidal infinity-category that comes from `q`.  The doubling of `[n]` is the interval
`[2 n + 1]` made of `[n]`, a middle interval and the mirror image of `[n]`.  The value of `A` at
the doubling is a family `(A, …, A, A, A, …, A)` of `2 n + 1` copies of `A`, and the map of pointed
sets that puts the `i`th interval from the left together with the `i`th interval from the right
carries it to a family `(A ⊗ A, …, A ⊗ A, A)` of `n` pairs and one marked entry.  In each pair
the multiplication runs forwards in the first factor and backwards in the second one.  So the
pairs form the algebra `A ⊗ A^op`, and the marked entry is its left module `A`, on which the
first factor multiplies from the left and the second from the right.

## Main definitions

* `InfinityCat.DeltaN.double`, `InfinityCat.DeltaN.pairing`: the doubling and the pairing of
  mirrored intervals.
* `InfinityCat.IsRegularBimodule q A M`: the left module `M` is `A` as a bimodule over itself.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

namespace DeltaN

/-- The double of a map `f : [m] → [n]` of intervals: `f` on the first half of `[2 m + 1]` and
its mirror image on the second half. -/
def doubleMap {a b : SimplexCategory} (f : a ⟶ b) :
    (⦋2 * a.len + 1⦌ : SimplexCategory) ⟶ ⦋2 * b.len + 1⦌ :=
  SimplexCategory.mkHom
    { toFun := fun i : Fin (2 * a.len + 1 + 1) =>
        if h : (i : ℕ) ≤ a.len then
          ⟨f.toOrderHom ⟨i, Nat.lt_succ_of_le h⟩,
            (f.toOrderHom ⟨i, Nat.lt_succ_of_le h⟩).is_lt.trans_le (by omega)⟩
        else
          ⟨2 * b.len + 1 - f.toOrderHom ⟨2 * a.len + 1 - i, by omega⟩, by omega⟩
      monotone' := fun i j hij => by
        have hij' : (i : ℕ) ≤ j := hij
        dsimp only
        split_ifs with hi hj hj
        · exact f.toOrderHom.monotone (show (i : ℕ) ≤ j from hij')
        · rw [Fin.mk_le_mk]
          have h₁ := (f.toOrderHom ⟨i, Nat.lt_succ_of_le hi⟩).is_lt
          have h₂ := (f.toOrderHom ⟨2 * a.len + 1 - j, by omega⟩).is_lt
          omega
        · omega
        · rw [Fin.mk_le_mk]
          have h : (f.toOrderHom ⟨2 * a.len + 1 - j, by omega⟩ : ℕ) ≤
              f.toOrderHom ⟨2 * a.len + 1 - i, by omega⟩ :=
            f.toOrderHom.monotone (show 2 * a.len + 1 - (j : ℕ) ≤ 2 * a.len + 1 - i by omega)
          omega }

/-- On the first half the double of a map is the map. -/
theorem doubleMap_val_of_le {a b : SimplexCategory} (f : a ⟶ b)
    {i : Fin (2 * a.len + 1 + 1)} (h : (i : ℕ) ≤ a.len) :
    ((doubleMap f).toOrderHom i : ℕ) = f.toOrderHom ⟨i, Nat.lt_succ_of_le h⟩ :=
  congrArg Fin.val (dif_pos h)

/-- On the second half the double of a map is its mirror image. -/
theorem doubleMap_val_of_lt {a b : SimplexCategory} (f : a ⟶ b)
    {i : Fin (2 * a.len + 1 + 1)} (h : a.len < (i : ℕ)) :
    ((doubleMap f).toOrderHom i : ℕ) =
      2 * b.len + 1 - f.toOrderHom ⟨2 * a.len + 1 - i, by omega⟩ :=
  congrArg Fin.val (dif_neg (Nat.not_le.2 h))

/-- The double of an identity is the identity. -/
theorem doubleMap_id (a : SimplexCategory) : doubleMap (𝟙 a) = 𝟙 _ := by
  ext i : 3
  refine Fin.ext ?_
  change ((doubleMap (𝟙 a)).toOrderHom i : ℕ) = (i : ℕ)
  have hi : (i : ℕ) < 2 * a.len + 1 + 1 := i.2
  rcases le_or_gt (i : ℕ) a.len with h | h
  · exact doubleMap_val_of_le (𝟙 a) h
  · refine (doubleMap_val_of_lt (𝟙 a) h).trans ?_
    change 2 * a.len + 1 - (2 * a.len + 1 - (i : ℕ)) = i
    omega

/-- The double of a composite is the composite of the doubles. -/
theorem doubleMap_comp {a b c : SimplexCategory} (f : a ⟶ b) (g : b ⟶ c) :
    doubleMap (f ≫ g) = doubleMap f ≫ doubleMap g := by
  ext i : 3
  refine Fin.ext ?_
  change ((doubleMap (f ≫ g)).toOrderHom i : ℕ) =
    ((doubleMap g).toOrderHom ((doubleMap f).toOrderHom i) : ℕ)
  rcases le_or_gt (i : ℕ) a.len with h | h
  · have hb : ((doubleMap f).toOrderHom i : ℕ) ≤ b.len :=
      (doubleMap_val_of_le f h).trans_le (Fin.is_le _)
    refine (doubleMap_val_of_le (f ≫ g) h).trans
      (Eq.trans ?_ (doubleMap_val_of_le g hb).symm)
    exact congrArg (fun j => (g.toOrderHom j : ℕ)) (Fin.ext (doubleMap_val_of_le f h).symm)
  · have hv := doubleMap_val_of_lt f h
    have hl := (f.toOrderHom ⟨2 * a.len + 1 - i, by omega⟩).is_lt
    have hb : b.len < ((doubleMap f).toOrderHom i : ℕ) := by omega
    refine (doubleMap_val_of_lt (f ≫ g) h).trans
      (Eq.trans ?_ (doubleMap_val_of_lt g hb).symm)
    refine congrArg (fun j => 2 * c.len + 1 - (g.toOrderHom j : ℕ)) (Fin.ext ?_)
    change (f.toOrderHom ⟨2 * a.len + 1 - i, by omega⟩ : ℕ) =
      2 * b.len + 1 - ((doubleMap f).toOrderHom i : ℕ)
    omega

/-- The doubling of the intervals: `[n]` goes to `[2 n + 1]`, made of `[n]` followed by its
mirror image. -/
def double : DeltaN.{u} 1 ⥤ DeltaN.{u} 1 where
  obj X := of fun k => ⦋2 * (X.shape k).len + 1⦌
  map f := fun k => doubleMap (f k)
  map_id X := funext fun k => doubleMap_id (X.shape k)
  map_comp f g := funext fun k => doubleMap_comp (f k) (g k)

/-- The cell `i` of `[2 n + 1]` is paired with the cell `2 n - i`, and both go to the smaller of
the two, a cell of `[n + 1]`; the middle cell goes to the marked one. -/
def pairCell (n : ℕ) (i : Fin (2 * n + 1)) : Fin (n + 1) :=
  ⟨min (i : ℕ) (2 * n - i), by omega⟩

/-- The values of a map of intervals, extended to all natural numbers by the last value. -/
def valFn {a b : SimplexCategory} (f : a ⟶ b) (j : ℕ) : ℕ :=
  f.toOrderHom ⟨min j a.len, Nat.lt_succ_of_le (min_le_right j a.len)⟩

/-- The extended values stay in the target interval. -/
theorem valFn_le {a b : SimplexCategory} (f : a ⟶ b) (j : ℕ) : valFn f j ≤ b.len :=
  Fin.is_le _

/-- The extended values extend the values of the map. -/
theorem valFn_eq {a b : SimplexCategory} (f : a ⟶ b) (i : Fin (a.len + 1)) :
    valFn f i = (f.toOrderHom i : ℕ) :=
  congrArg (fun z => (f.toOrderHom z : ℕ)) (Fin.ext (min_eq_left i.is_le))

/-- The values of a double, by the extended values of the map. -/
theorem doubleMap_val {a b : SimplexCategory} (f : a ⟶ b) (i : Fin (2 * a.len + 1 + 1)) :
    ((doubleMap f).toOrderHom i : ℕ) = if (i : ℕ) ≤ a.len then valFn f i
      else 2 * b.len + 1 - valFn f (2 * a.len + 1 - i) := by
  split_ifs with h
  · exact (doubleMap_val_of_le f h).trans (valFn_eq f ⟨i, Nat.lt_succ_of_le h⟩).symm
  · rw [doubleMap_val_of_lt f (Nat.lt_of_not_le h)]
    exact congrArg (2 * b.len + 1 - ·) (valFn_eq f ⟨2 * a.len + 1 - i, by omega⟩).symm

/-- The values of a map extended by the marked vertex. -/
theorem addTop_map_val {a b : SimplexCategory} (f : a ⟶ b) (i : Fin (a.len + 1 + 1)) :
    ((SimplexCategory.addTop.map f).toOrderHom i : ℕ) =
      if (i : ℕ) ≤ a.len then valFn f i else b.len + 1 := by
  induction i using Fin.lastCases with
  | last =>
    rw [if_neg (show ¬ (Fin.last (a.len + 1) : ℕ) ≤ a.len by rw [Fin.val_last]; omega)]
    exact congrArg Fin.val (SimplexCategory.addTop_map_apply_last f)
  | cast j =>
    rw [if_pos (show (j.castSucc : ℕ) ≤ a.len from j.is_le)]
    exact (congrArg Fin.val (SimplexCategory.addTop_map_apply_castSucc f j)).trans
      (valFn_eq f j).symm

/-- A cell that covers another in the doubles covers it after pairing. -/
theorem covers_pairCell {a b : SimplexCategory} (f : a ⟶ b) (c : Fin (2 * b.len + 1))
    (d : Fin (2 * a.len + 1)) (h₁ : (doubleMap f).toOrderHom d.castSucc ≤ c.castSucc)
    (h₂ : c.succ ≤ (doubleMap f).toOrderHom d.succ) :
    (SimplexCategory.addTop.map f).toOrderHom (pairCell a.len d).castSucc ≤
        (pairCell b.len c).castSucc ∧
      (pairCell b.len c).succ ≤
        (SimplexCategory.addTop.map f).toOrderHom (pairCell a.len d).succ := by
  have e₁ : ((doubleMap f).toOrderHom d.castSucc : ℕ) ≤ c := h₁
  have e₂ : (c : ℕ) + 1 ≤ ((doubleMap f).toOrderHom d.succ : ℕ) := h₂
  rw [doubleMap_val, Fin.val_castSucc] at e₁
  rw [doubleMap_val, Fin.val_succ] at e₂
  suffices h : ((SimplexCategory.addTop.map f).toOrderHom (pairCell a.len d).castSucc : ℕ) ≤
      min (c : ℕ) (2 * b.len - c) ∧ min (c : ℕ) (2 * b.len - c) + 1 ≤
        ((SimplexCategory.addTop.map f).toOrderHom (pairCell a.len d).succ : ℕ) from h
  rw [addTop_map_val, addTop_map_val, Fin.val_castSucc, Fin.val_succ]
  change (if min (d : ℕ) _ ≤ _ then valFn f (min (d : ℕ) (2 * a.len - d)) else _) ≤ _ ∧
    _ ≤ if min (d : ℕ) _ + 1 ≤ _ then valFn f (min (d : ℕ) (2 * a.len - d) + 1) else _
  have hle := valFn_le f
  rcases lt_trichotomy (d : ℕ) a.len with hd | hd | hd
  · rw [show min (d : ℕ) (2 * a.len - d) = d by omega, if_pos (by omega), if_pos (by omega)]
    rw [if_pos (by omega)] at e₁ e₂
    have := hle d
    have := hle ((d : ℕ) + 1)
    omega
  · rw [show min (d : ℕ) (2 * a.len - d) = a.len by omega, if_pos le_rfl, if_neg (by omega)]
    rw [if_pos (by omega), hd] at e₁
    rw [if_neg (by omega), show 2 * a.len + 1 - ((d : ℕ) + 1) = a.len by omega] at e₂
    have := hle a.len
    omega
  · rw [show min (d : ℕ) (2 * a.len - d) = 2 * a.len - d by omega, if_pos (by omega),
      if_pos (by omega)]
    rw [if_neg (by omega), show 2 * a.len + 1 - (d : ℕ) = 2 * a.len - d + 1 by omega] at e₁
    rw [if_neg (by omega), show 2 * a.len + 1 - ((d : ℕ) + 1) = 2 * a.len - d by omega] at e₂
    have := hle (2 * a.len - d)
    have := hle (2 * a.len - d + 1)
    omega

/-- A cell covered after pairing is covered in the doubles. -/
theorem exists_covers_doubleMap {a b : SimplexCategory} (f : a ⟶ b) (c : Fin (2 * b.len + 1))
    (d : Fin (a.len + 1))
    (h₁ : (SimplexCategory.addTop.map f).toOrderHom d.castSucc ≤ (pairCell b.len c).castSucc)
    (h₂ : (pairCell b.len c).succ ≤ (SimplexCategory.addTop.map f).toOrderHom d.succ) :
    ∃ e : Fin (2 * a.len + 1), (doubleMap f).toOrderHom e.castSucc ≤ c.castSucc ∧
      c.succ ≤ (doubleMap f).toOrderHom e.succ := by
  have e₁ : ((SimplexCategory.addTop.map f).toOrderHom d.castSucc : ℕ) ≤
      min (c : ℕ) (2 * b.len - c) := h₁
  have e₂ : min (c : ℕ) (2 * b.len - c) + 1 ≤
      ((SimplexCategory.addTop.map f).toOrderHom d.succ : ℕ) := h₂
  rw [addTop_map_val, Fin.val_castSucc, if_pos d.is_le] at e₁
  rw [addTop_map_val, Fin.val_succ] at e₂
  have hc : (c : ℕ) < 2 * b.len + 1 := c.2
  have hd : (d : ℕ) < a.len + 1 := d.2
  have hle := valFn_le f
  suffices h : ∃ e : Fin (2 * a.len + 1), ((doubleMap f).toOrderHom e.castSucc : ℕ) ≤ c ∧
      (c : ℕ) + 1 ≤ ((doubleMap f).toOrderHom e.succ : ℕ) from h
  simp only [doubleMap_val, Fin.val_castSucc, Fin.val_succ]
  by_cases hlast : (d : ℕ) = a.len
  · refine ⟨⟨a.len, by omega⟩, ?_⟩
    change (if a.len ≤ a.len then valFn f a.len else _) ≤ _ ∧
      _ ≤ if a.len + 1 ≤ a.len then _ else 2 * b.len + 1 - valFn f (2 * a.len + 1 - (a.len + 1))
    rw [if_pos le_rfl, if_neg (by omega), show 2 * a.len + 1 - (a.len + 1) = a.len by omega]
    rw [hlast] at e₁
    have := hle a.len
    omega
  · rw [if_pos (by omega)] at e₂
    have := hle ((d : ℕ) + 1)
    by_cases hcb : (c : ℕ) < b.len
    · refine ⟨⟨d, by omega⟩, ?_⟩
      change (if (d : ℕ) ≤ a.len then valFn f d else _) ≤ _ ∧
        _ ≤ if (d : ℕ) + 1 ≤ a.len then valFn f ((d : ℕ) + 1) else _
      rw [if_pos (by omega), if_pos (by omega)]
      omega
    · refine ⟨⟨2 * a.len - d, by omega⟩, ?_⟩
      change (if 2 * a.len - (d : ℕ) ≤ a.len then _ else
          2 * b.len + 1 - valFn f (2 * a.len + 1 - (2 * a.len - d))) ≤ _ ∧
        _ ≤ if 2 * a.len - (d : ℕ) + 1 ≤ a.len then _ else
          2 * b.len + 1 - valFn f (2 * a.len + 1 - (2 * a.len - d + 1))
      rw [if_neg (by omega), if_neg (by omega),
        show 2 * a.len + 1 - (2 * a.len - (d : ℕ)) = d + 1 by omega,
        show 2 * a.len + 1 - (2 * a.len - (d : ℕ) + 1) = d by omega]
      have := hle d
      omega

/-- Pairing commutes with the cut at a cell that is kept. -/
theorem cutCell_double_some {X Y : DeltaN.{u} 1} (f : X ⟶ Y)
    (c : Cell (double.obj Y).shape) (d : Cell (double.obj X).shape)
    (h : cutCell (double.map f) c = some d) :
    cutCell (addMarked.map f) (fun k => pairCell (Y.shape k).len (c k)) =
      some fun k => pairCell (X.shape k).len (d k) := by
  refine (cutCell_eq_some_iff _ _ _).2 fun k => ?_
  obtain ⟨h₁, h₂⟩ := (cutCell_eq_some_iff _ _ _).1 h k
  exact covers_pairCell (f k) (c k) (d k) h₁ h₂

/-- Pairing commutes with the cut at a cell that is forgotten. -/
theorem cutCell_double_none {X Y : DeltaN.{u} 1} (f : X ⟶ Y)
    (c : Cell (double.obj Y).shape) (h : cutCell (double.map f) c = none) :
    cutCell (addMarked.map f) (fun k => pairCell (Y.shape k).len (c k)) = none := by
  cases hd : cutCell (addMarked.map f) (fun k => pairCell (Y.shape k).len (c k)) with
  | none => rfl
  | some d =>
    obtain ⟨h₁, h₂⟩ := (cutCell_eq_some_iff _ _ _).1 hd 0
    obtain ⟨e, he⟩ := exists_covers_doubleMap (f 0) (c 0) (d 0) h₁ h₂
    let d' : Cell (double.obj X).shape := fun k =>
      ⟨e, e.2.trans_eq (congrArg (fun j => 2 * (X.shape j).len + 1) (Subsingleton.elim 0 k))⟩
    have := (cutCell_eq_some_iff (double.map f) c d').2 fun k => by
      obtain rfl : k = 0 := Subsingleton.elim _ _
      exact he
    rw [h] at this
    cases this

/-- The natural map of pointed sets from the cells of the double of `[n]` to the cells of `[n]`
with the marked vertex added that puts mirrored cells together. -/
def pairing : double.op ⋙ cut.{u} 1 ⟶ addMarked.op ⋙ cut.{u} 1 where
  app X := fun i => some (cellEquiv (addMarked.obj X.unop).shape fun k =>
    pairCell (X.unop.shape k).len ((cellEquiv (double.obj X.unop).shape).symm i k))
  naturality X Y f := by
    funext i
    obtain ⟨c, rfl⟩ := (cellEquiv (double.obj X.unop).shape).surjective i
    change ((cutCell (double.map f.unop) ((cellEquiv (double.obj X.unop).shape).symm
        (cellEquiv (double.obj X.unop).shape c))).map (cellEquiv (double.obj Y.unop).shape)).bind
        (fun i => some (cellEquiv (addMarked.obj Y.unop).shape fun k =>
          pairCell (Y.unop.shape k).len ((cellEquiv (double.obj Y.unop).shape).symm i k))) =
      (cutCell (addMarked.map f.unop) ((cellEquiv (addMarked.obj X.unop).shape).symm
        (cellEquiv (addMarked.obj X.unop).shape fun k => pairCell (X.unop.shape k).len
          ((cellEquiv (double.obj X.unop).shape).symm
            (cellEquiv (double.obj X.unop).shape c) k)))).map
        (cellEquiv (addMarked.obj Y.unop).shape)
    simp only [Equiv.symm_apply_apply]
    cases hd : cutCell (double.map f.unop) c with
    | none =>
      have h := cutCell_double_none f.unop c hd
      erw [Equiv.symm_apply_apply, h]
      rfl
    | some d =>
      have h := cutCell_double_some f.unop c d hd
      erw [Equiv.symm_apply_apply, h]
      simp only [Option.map_some, Option.bind_some, Equiv.symm_apply_apply]
      rfl

end DeltaN

variable {V : SSet.{u}}

/-- The left module `M` is the algebra `A` *as a bimodule over itself*: a left module over
`A ⊗ A^op` with underlying object `A`, on which the first factor multiplies from the left and the
second one from the right.  `InfinityCat.IsRegularBimodule.exists_over_tensor_opposite` finds it
over `A ⊗ τ*A`, where `τ` is the reversal of the associative ∞-operad `E₁` and the tensor product,
an algebra over `E₁ × E₁`, is restricted along the diagonal; by
`InfinityCat.IsRegularBimodule.exists_action_eq_mul` the pair `x ⊗ z` sends `y` to `x y z`.  Every
algebra has such a module, and any two are equivalent:
`FoundationalLemmas.RegularBimodule.exists_regularBimodule` and
`FoundationalLemmas.RegularBimodule.exists_invertible_between_regularBimodules`.

The value of `A` at the double `[2 n + 1]` of `[n]` is carried, by coCartesian edges over the
pairings of mirrored intervals and naturally in `[n]`, to the family of `n` pairs and a marked entry
that is the value of `M`.  The algebra that acts is the family of the pairs, `A` forwards in the
first factor of a pair and backwards, as `A^op`, in the second.

See more: ben-zvi-francis-nadler-integral-transforms p.36
Convention: the E₁-algebras are the Δ¹-algebras in the chosen pullback of q along the cut functor, A^op is the algebra read from right to left, and q is any symmetric monoidal infinity-category, presentable or not. -/
def IsRegularBimodule (q : V ⟶ NFin.{u}) [IsSymmetricMonoidal q]
    (A : {A : NDelta.{u} 1 ⟶ pullback q (NDelta.cut.{u} 1) //
      IsDeltaAlg (𝟙 _) (pullback.snd q (NDelta.cut.{u} 1)) A})
    (M : {M : NDelta.{u} 1 ⟶ (selfTensored (pullback.snd q (NDelta.cut.{u} 1)) : SSet.{u}) //
      haveI := isDeltaMonoidal_of_isPullback_cut
        (IsPullback.of_hasPullback q (NDelta.cut.{u} 1)) ‹_›
      IsLeftModuleObject (pullback.snd q (NDelta.cut.{u} 1))
        (M ≫ selfTensored.toOperad _) M}) : Prop :=
  ∃ k : nerve (DeltaN.{u} 1)ᵒᵖ ⊗ Δ[1] ⟶ V,
    k ≫ q = nerveHomotopy DeltaN.pairing ∧
      ι₀ ≫ k = nerveMap DeltaN.double.op ≫ A.1 ≫ pullback.fst q (NDelta.cut.{u} 1) ∧
      ι₁ ≫ k = M.1 ≫ selfTensored.source _ ≫ pullback.fst q (NDelta.cut.{u} 1) ∧
      ∀ x : (NDelta.{u} 1) _⦋0⦌,
        IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ k))

end InfinityCat
