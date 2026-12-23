import Canon.ChainFactorization.CalabiYau.Extended
import Canon.ChainFactorization.CalabiYau.Hochschild

/-!
# The A∞ category of an extended Calabi–Yau A∞ category

The morphisms from `a` to `b` are the value at the single interval `(a, b)`.  Several morphisms
are multiplied by the comparison maps, then the disc with all of them incoming acts.

## Main definitions

* `ChainFactorization.UnitalExtendedCalabiYau.toAInfinityCategory`: the underlying A∞ category.
* `ChainFactorization.UnitalExtendedCalabiYau.hochschildComplex`: its Hochschild chain complex.
-/

universe w u

open CategoryTheory GradedLinearQuiver Quiver
open scoped TensorProduct

namespace ChainFactorization

noncomputable section

variable {K : Type w} [CommRing K] {Λ : Type u} {dim : ℤ}
  (Φ : UnitalExtendedCalabiYau.{w, u, u} K Λ dim)

namespace IntervalPerm

variable {α β γ δ : List (Λ × Λ)}

/-- The position to which `i` goes. -/
abbrev pos (σ : IntervalPerm α β) (i : Fin α.length) : ℕ := σ.equiv i

/-- A position before the end of the first list lies in the first list. -/
theorem appendEquiv_inl (α β : List (Λ × Λ)) (i : Fin (α ++ β).length) (h : i.1 < α.length) :
    appendEquiv α β i = .inl ⟨i, h⟩ := by
  rw [← Equiv.eq_symm_apply]
  ext
  simp [appendEquiv, finSumFinEquiv]

/-- A position past the end of the first list lies in the second list, shifted down. -/
theorem appendEquiv_inr (α β : List (Λ × Λ)) (i : Fin (α ++ β).length) (h : ¬ i.1 < α.length) :
    appendEquiv α β i =
      .inr ⟨i - α.length, by have := i.2; simp only [List.length_append] at this; omega⟩ := by
  rw [← Equiv.eq_symm_apply]
  ext
  simp [appendEquiv, finSumFinEquiv]
  omega

/-- Where swapping two blocks sends a position. -/
theorem pos_swap (α β : List (Λ × Λ)) (i : Fin (α ++ β).length) :
    (swap α β).pos i = if i.1 < α.length then β.length + i else i - α.length := by
  simp only [pos, swap, Equiv.trans_apply]
  split_ifs with h
  · rw [appendEquiv_inl _ _ i h]; simp [appendEquiv, finSumFinEquiv]
  · rw [appendEquiv_inr _ _ i h]; simp [appendEquiv, finSumFinEquiv]

/-- Recasting along an equality of sequences moves nothing. -/
theorem pos_ofEq (h : α = β) (i : Fin α.length) : (ofEq h).pos i = i := rfl

/-- Positions under a composite are the composite positions. -/
theorem pos_trans (σ : IntervalPerm α β) (τ : IntervalPerm β γ) (i : Fin α.length) :
    (σ.trans τ).pos i = τ.pos (σ.equiv i) := rfl

/-- The identity moves nothing. -/
theorem pos_refl (i : Fin α.length) : (refl α).pos i = i := rfl

/-- A sum of two permutations acts on each block separately. -/
theorem pos_append (σ : IntervalPerm α β) (τ : IntervalPerm γ δ) (i : Fin (α ++ γ).length) :
    (σ.append τ).pos i = if h : i.1 < α.length then σ.pos ⟨i, h⟩ else
      β.length + τ.pos ⟨i - α.length,
        by have := i.2; simp only [List.length_append] at this; omega⟩ := by
  simp only [pos, append, Equiv.trans_apply]
  split_ifs with h
  · rw [appendEquiv_inl _ _ i h]; simp [appendEquiv, finSumFinEquiv]
  · rw [appendEquiv_inr _ _ i h]; simp [appendEquiv, finSumFinEquiv]

/-- A permutation of intervals is determined by the positions. -/
theorem ext_pos {σ τ : IntervalPerm α β} (h : ∀ i, σ.pos i = τ.pos i) : σ = τ :=
  IntervalPerm.ext (Equiv.ext fun i => Fin.ext (h i))

/-- Where exchanging the last two of three blocks sends a position. -/
theorem pos_swapLast (α β γ : List (Λ × Λ)) (i : Fin ((α ++ β) ++ γ).length) :
    (swapLast α β γ).pos i = if i.1 < α.length then i.1 else
      if i.1 < α.length + β.length then i + γ.length else i - β.length := by
  simp only [swapLast, pos_trans, pos_ofEq, pos_append, pos_refl, pos_swap]
  have := i.2
  simp only [List.length_append] at this
  grind

end IntervalPerm

namespace UnitalExtendedCalabiYau

/-- The morphisms between two objects: the value at one interval, in cohomological grading. -/
def intervalQuiver : GradedLinearQuiver.{w, u} K where
  Obj := Λ
  Hom a b := Φ.obj [(a, b)]
  homDeg a b n := Φ.deg [(a, b)] (-n)
  isInternal a b := by
    have h : DirectSum.IsInternal (Φ.deg [(a, b)]) :=
      letI := Φ.decomposition [(a, b)]
      DirectSum.Decomposition.isInternal _
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at h ⊢
    refine ⟨h.1.comp neg_injective, ?_⟩
    rw [← h.2]
    exact (Equiv.neg ℤ).iSup_comp (g := Φ.deg [(a, b)])

variable {Φ}

/-- The values at all sequences of intervals, added up. -/
abbrev Values : Type u := DirectSum (List (Λ × Λ)) fun α => Φ.obj α

open Classical in
/-- The value at `α` inside the sum of all values. -/
def valueIncl (α : List (Λ × Λ)) : Φ.obj α →ₗ[K] Φ.Values :=
  DirectSum.lof K (List (Λ × Λ)) (fun α => Φ.obj α) α

open Classical in
/-- The component at `α`. -/
def valueProj (α : List (Λ × Λ)) : Φ.Values →ₗ[K] Φ.obj α :=
  DirectSum.component K (List (Λ × Λ)) (fun α => Φ.obj α) α

open Classical in
/-- The comparison maps as one product on the sum of all values. -/
def mulValues : Φ.Values →ₗ[K] Φ.Values →ₗ[K] Φ.Values :=
  DirectSum.toModule K _ _ fun α => (DirectSum.toModule K _ _ fun β =>
    ((TensorProduct.mk K (Φ.obj α) (Φ.obj β)).compr₂
      (Φ.valueIncl (α ++ β) ∘ₗ Φ.comparison α β)).flip).flip

open Classical in
/-- A disc applied to the last intervals, zero where they are not its incoming ones. -/
def discValues (g : Disc Λ) : Φ.Values →ₗ[K] Φ.Values :=
  DirectSum.toModule K _ _ fun γ =>
    if h : γ.take (γ.length - g.source.length) ++ g.source = γ then
      Φ.valueIncl _ ∘ₗ Φ.act g (γ.take (γ.length - g.source.length)) ∘ₗ
        Φ.perm (IntervalPerm.ofEq h.symm)
    else 0

open Classical in
/-- The differential on the sum of all values. -/
def dValues : Φ.Values →ₗ[K] Φ.Values :=
  DirectSum.toModule K _ _ fun α => Φ.valueIncl α ∘ₗ Φ.toComplexFamily.d α


/-- Recasting along an equality does not change an element of the sum. -/
theorem valueIncl_ofEq {α β : List (Λ × Λ)} (h : α = β) (x : Φ.obj α) :
    Φ.valueIncl β (Φ.perm (IntervalPerm.ofEq h) x) = Φ.valueIncl α x := by
  subst h
  exact congrArg _ (Φ.perm_refl α x)

/-- Recasting there and back is the identity. -/
theorem perm_ofEq_ofEq {α β : List (Λ × Λ)} (h : α = β) (h' : β = α) (x : Φ.obj α) :
    Φ.perm (IntervalPerm.ofEq h') (Φ.perm (IntervalPerm.ofEq h) x) = x := by
  subst h
  exact (Φ.perm_refl α _).trans (Φ.perm_refl α x)

/-- The product of two summands is their comparison. -/
theorem mulValues_incl {α β : List (Λ × Λ)} (x : Φ.obj α) (y : Φ.obj β) :
    Φ.mulValues (Φ.valueIncl α x) (Φ.valueIncl β y) =
      Φ.valueIncl (α ++ β) (Φ.comparison α β (x ⊗ₜ y)) := by
  classical
  simp [mulValues, valueIncl]

/-- The product is associative on summands. -/
theorem mulValues_assoc {α β γ : List (Λ × Λ)} (x : Φ.obj α) (y : Φ.obj β) (z : Φ.obj γ) :
    Φ.mulValues (Φ.mulValues (Φ.valueIncl α x) (Φ.valueIncl β y)) (Φ.valueIncl γ z) =
      Φ.mulValues (Φ.valueIncl α x) (Φ.mulValues (Φ.valueIncl β y) (Φ.valueIncl γ z)) := by
  rw [mulValues_incl, mulValues_incl, mulValues_incl, mulValues_incl, ← Φ.comparison_assoc,
    valueIncl_ofEq]

/-- A disc acts on a summand that ends in its incoming intervals as in the data. -/
theorem discValues_incl (g : Disc Λ) (α : List (Λ × Λ)) (x : Φ.obj (α ++ g.source)) :
    Φ.discValues g (Φ.valueIncl (α ++ g.source) x) =
      Φ.valueIncl (α ++ g.target) (Φ.act g α x) := by
  classical
  have key : ∀ (β : List (Λ × Λ)) (h : β ++ g.source = α ++ g.source), β = α →
      Φ.valueIncl (β ++ g.target) (Φ.act g β (Φ.perm (IntervalPerm.ofEq h.symm) x)) =
        Φ.valueIncl (α ++ g.target) (Φ.act g α x) := by
    intro β h hb
    subst hb
    exact congrArg (fun y => Φ.valueIncl (β ++ g.target) (Φ.act g β y)) (Φ.perm_refl _ x)
  have hα : (α ++ g.source).take ((α ++ g.source).length - g.source.length) = α := by
    simp
  rw [discValues, valueIncl, DirectSum.toModule_lof, dif_pos (by rw [hα])]
  exact key _ (by rw [hα]) hα

/-- The differential on a summand is that of the family. -/
theorem dValues_incl {α : List (Λ × Λ)} (x : Φ.obj α) :
    Φ.dValues (Φ.valueIncl α x) = Φ.valueIncl α (Φ.toComplexFamily.d α x) := by
  classical
  simp [dValues, valueIncl]

/-- The intervals of a path. -/
def pathArcs {X : Φ.intervalQuiver.Obj} :
    ∀ {Y : Φ.intervalQuiver.Obj}, Path X Y → List (Λ × Λ)
  | _, .nil => []
  | Z, .cons (b := Y) p _ => pathArcs p ++ ([(Y, Z)] : List (Λ × Λ))

/-- The objects that a path passes. -/
def pathObjs {X : Φ.intervalQuiver.Obj} :
    ∀ {Y : Φ.intervalQuiver.Obj}, Path X Y → List Λ
  | _, .nil => ([X] : List Λ)
  | Z, .cons p _ => pathObjs p ++ ([Z] : List Λ)

/-- A morphism as an element of the sum of all values. -/
def arrowValue {X Y : Φ.intervalQuiver.Obj} (e : X ⟶ Y) : Φ.Values :=
  Φ.valueIncl ([(X, Y)] : List (Λ × Λ)) e.2.1

/-- Multiplication from the left by the morphisms of a path. -/
def leftMul {X : Φ.intervalQuiver.Obj} :
    ∀ {Y : Φ.intervalQuiver.Obj}, Path X Y → (Φ.Values →ₗ[K] Φ.Values)
  | _, .nil => LinearMap.id
  | _, .cons p e => leftMul p ∘ₗ Φ.mulValues (arrowValue e)

/-- Multiplication from the right by the morphisms of a path. -/
def rightMul {X : Φ.intervalQuiver.Obj} :
    ∀ {Y : Φ.intervalQuiver.Obj}, Path X Y → (Φ.Values →ₗ[K] Φ.Values)
  | _, .nil => LinearMap.id
  | _, .cons p e => Φ.mulValues.flip (arrowValue e) ∘ₗ rightMul p

/-- The product of the morphisms of a path, zero for an empty path. -/
def pathValue {X : Φ.intervalQuiver.Obj} :
    ∀ {Y : Φ.intervalQuiver.Obj}, Path X Y → Φ.Values
  | _, .nil => 0
  | _, .cons p e => leftMul p (arrowValue e)

/-- The weight `Σ (n - i) |aᵢ|` of a path `a₁, …, aₙ`; its sign relates the operations with and
without suspension. -/
def weight {X : Φ.intervalQuiver.Obj} : ∀ {Y : Φ.intervalQuiver.Obj}, Path X Y → ℤ
  | _, .nil => 0
  | _, .cons p _ => weight p + pathDeg p

/-- The intervals of a composite path are those of its pieces, in order. -/
theorem pathArcs_comp {X Y : Φ.intervalQuiver.Obj} (p : Path X Y) :
    ∀ {Z : Φ.intervalQuiver.Obj} (s : Path Y Z), pathArcs (p.comp s) = pathArcs p ++ pathArcs s
  | _, .nil => (List.append_nil _).symm
  | _, .cons s e => by
    rw [Path.comp_cons, pathArcs, pathArcs, pathArcs_comp p s, List.append_assoc]

/-- A disc acting between two sequences, on a product, acts on the first factor. -/
theorem actBetween_comparison (g : Disc Λ) (α β : List (Λ × Λ)) {p q : ℤ}
    {z : Φ.obj (α ++ g.source)} {y : Φ.obj β} (hz : z ∈ Φ.deg (α ++ g.source) p)
    (hy : y ∈ Φ.deg β q) :
    Φ.toIntervalFunctor.actBetween Φ.act g α β (Φ.comparison (α ++ g.source) β (z ⊗ₜ y)) =
      Φ.comparison (α ++ g.target) β (Φ.act g α z ⊗ₜ y) := by
  have e₁ : ((IntervalPerm.swap (α ++ g.source) β).trans
      (IntervalPerm.ofEq (List.append_assoc β α g.source).symm)).trans
        ((IntervalPerm.swap β α).append (IntervalPerm.refl g.source)) =
      IntervalPerm.swapLast α g.source β := by
    refine IntervalPerm.ext_pos fun i => ?_
    simp only [IntervalPerm.pos_trans, IntervalPerm.pos_append, IntervalPerm.pos_swap,
      IntervalPerm.pos_ofEq, IntervalPerm.pos_refl, IntervalPerm.pos_swapLast]
    have := i.2
    simp only [List.length_append] at this
    grind
  have e₂ : (((IntervalPerm.swap (α ++ g.target) β).trans
      (IntervalPerm.ofEq (List.append_assoc β α g.target).symm)).trans
        ((IntervalPerm.swap β α).append (IntervalPerm.refl g.target))).trans
          (IntervalPerm.swapLast α β g.target) = IntervalPerm.refl _ := by
    refine IntervalPerm.ext_pos fun i => ?_
    simp only [IntervalPerm.pos_trans, IntervalPerm.pos_append, IntervalPerm.pos_swap,
      IntervalPerm.pos_ofEq, IntervalPerm.pos_refl, IntervalPerm.pos_swapLast]
    have := i.2
    simp only [List.length_append] at this
    grind
  have key := Φ.act_comparison g β α z hy
  have e₂' := Φ.perm_refl ((α ++ g.target) ++ β)
    (Φ.comparison (α ++ g.target) β (Φ.act g α z ⊗ₜ y))
  rw [← e₂, Φ.perm_trans, Φ.perm_trans, Φ.perm_trans,
    Φ.comparison_symm (Φ.act_mem g α hz) hy, key] at e₂'
  simp only [Units.smul_def, map_zsmul, smul_smul, perm_ofEq_ofEq] at e₂'
  rw [← e₂']
  simp only [IntervalFunctor.actBetween, LinearMap.comp_apply]
  rw [← e₁, Φ.perm_trans, Φ.perm_trans, Φ.comparison_symm hz hy]
  simp only [Units.smul_def, map_zsmul, Φ.act_perm]
  rw [← Units.val_mul, ← Int.negOnePow_add,
    (Int.negOnePow_eq_iff ((p + g.deg dim) * q + q * g.deg dim) (p * q)).2
      ⟨q * g.deg dim, by ring⟩]

/-- A disc acting beside a product acts on the last factor, with the Koszul sign. -/
theorem discValues_mul (g : Disc Λ) {γ : List (Λ × Λ)} (α : List (Λ × Λ)) {p : ℤ} {x : Φ.obj γ}
    (hx : x ∈ Φ.deg γ p) (z : Φ.obj (α ++ g.source)) :
    Φ.discValues g (Φ.mulValues (Φ.valueIncl γ x) (Φ.valueIncl (α ++ g.source) z)) =
      ((p * g.deg dim).negOnePow : ℤ) •
        Φ.mulValues (Φ.valueIncl γ x) (Φ.valueIncl (α ++ g.target) (Φ.act g α z)) := by
  rw [mulValues_incl, ← valueIncl_ofEq (List.append_assoc γ α g.source).symm, discValues_incl,
    mulValues_incl, Φ.act_comparison g γ α z hx]
  simp only [Units.smul_def, map_zsmul, smul_smul, valueIncl_ofEq]
  rw [← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]

/-- The differential is a derivation of the product. -/
theorem dValues_mul {α β : List (Λ × Λ)} {p : ℤ} {x : Φ.obj α} (hx : x ∈ Φ.deg α p)
    (y : Φ.obj β) :
    Φ.dValues (Φ.mulValues (Φ.valueIncl α x) (Φ.valueIncl β y)) =
      Φ.mulValues (Φ.dValues (Φ.valueIncl α x)) (Φ.valueIncl β y) +
        (p.negOnePow : ℤ) • Φ.mulValues (Φ.valueIncl α x) (Φ.dValues (Φ.valueIncl β y)) := by
  simp only [mulValues_incl, dValues_incl, Φ.d_comparison y hx, map_add, Units.smul_def,
    map_zsmul]

variable (Φ) in
/-- An element of the sum of all values that is the value of a homogeneous element at `α`. -/
def IsValue (α : List (Λ × Λ)) (n : ℤ) (w : Φ.Values) : Prop :=
  ∃ x ∈ Φ.deg α n, w = Φ.valueIncl α x

/-- A morphism is homogeneous at its interval. -/
theorem isValue_arrow {X Y : Φ.intervalQuiver.Obj} (e : X ⟶ Y) :
    IsValue Φ ([(X, Y)] : List (Λ × Λ)) (-e.1) (arrowValue e) :=
  ⟨e.2.1, e.2.2, rfl⟩

/-- A product of homogeneous values is homogeneous, degrees adding. -/
theorem IsValue.mul {α β : List (Λ × Λ)} {m n : ℤ} {v w : Φ.Values} (hv : IsValue Φ α m v)
    (hw : IsValue Φ β n w) : IsValue Φ (α ++ β) (m + n) (Φ.mulValues v w) := by
  obtain ⟨x, hx, rfl⟩ := hv
  obtain ⟨y, hy, rfl⟩ := hw
  exact ⟨_, Φ.comparison_mem hx hy, mulValues_incl x y⟩

/-- Homogeneity only depends on the sequence and the degree. -/
theorem IsValue.congr {α β : List (Λ × Λ)} {m n : ℤ} {w : Φ.Values} (hw : IsValue Φ α m w)
    (h : α = β) (h' : m = n) : IsValue Φ β n w :=
  h ▸ h' ▸ hw

/-- Multiplying by a path prepends its intervals and subtracts its degree. -/
theorem isValue_leftMul {X Y : Φ.intervalQuiver.Obj} (p : Path X Y) {α : List (Λ × Λ)} {n : ℤ}
    {w : Φ.Values} (hw : IsValue Φ α n w) :
    IsValue Φ (pathArcs p ++ α) (n - pathDeg p) (leftMul p w) := by
  induction p generalizing α n w with
  | nil => exact hw.congr (by simp [pathArcs]) (by simp [pathDeg])
  | cons p e ih =>
    exact (ih ((isValue_arrow e).mul hw)).congr (by simp [pathArcs])
      (by simp [pathDeg]; ring)

/-- The product is associative on the whole sum. -/
theorem mulValues_assoc_all (u v w : Φ.Values) :
    Φ.mulValues (Φ.mulValues u v) w = Φ.mulValues u (Φ.mulValues v w) := by
  classical
  induction u using DirectSum.induction_on with
  | zero => simp
  | add u u' h h' => simp [h, h']
  | of α x =>
    induction v using DirectSum.induction_on with
    | zero => simp
    | add v v' h h' => simp [h, h']
    | of β y =>
      induction w using DirectSum.induction_on with
      | zero => simp
      | add w w' h h' => simp [h, h']
      | of γ z => exact mulValues_assoc (Φ := Φ) x y z

/-- Left multiplication by a composite path is the composite. -/
theorem leftMul_comp {X Y Z : Φ.intervalQuiver.Obj} (p : Path X Y) (s : Path Y Z) :
    leftMul (p.comp s) = leftMul p ∘ₗ leftMul s := by
  induction s with
  | nil => rfl
  | cons s e ih => rw [Path.comp_cons, leftMul, leftMul, ih, LinearMap.comp_assoc]

/-- Left multiplication commutes with a product on the right. -/
theorem leftMul_mul {X Y : Φ.intervalQuiver.Obj} (p : Path X Y) (v w : Φ.Values) :
    Φ.mulValues (leftMul p v) w = leftMul p (Φ.mulValues v w) := by
  induction p generalizing v with
  | nil => rfl
  | cons p e ih =>
    simp only [leftMul, LinearMap.comp_apply, ih, mulValues_assoc_all]

/-- Left and right multiplications commute. -/
theorem leftMul_rightMul {X Y Z W : Φ.intervalQuiver.Obj} (p : Path X Y) (s : Path Z W)
    (w : Φ.Values) : leftMul p (rightMul s w) = rightMul s (leftMul p w) := by
  induction s with
  | nil => rfl
  | cons s e ih =>
    simp only [rightMul, LinearMap.comp_apply, LinearMap.flip_apply, ← ih, leftMul_mul]

/-- Adding a morphism to a path multiplies its product on the right. -/
theorem pathValue_cons {X Y : Φ.intervalQuiver.Obj} (t : Path X Y) {Z : Φ.intervalQuiver.Obj}
    (e : Y ⟶ Z) (ht : t.length ≠ 0) :
    pathValue (t.cons e) = Φ.mulValues (pathValue t) (arrowValue e) := by
  rcases t with _ | ⟨p, f⟩
  · exact absurd rfl ht
  · simp only [pathValue, leftMul, LinearMap.comp_apply, leftMul_mul]

/-- Right multiplication by a path is the product with its value. -/
theorem rightMul_eq_mul {X Y : Φ.intervalQuiver.Obj} (t : Path X Y) (ht : t.length ≠ 0)
    (w : Φ.Values) : rightMul t w = Φ.mulValues w (pathValue t) := by
  induction t with
  | nil => exact absurd rfl ht
  | cons t e ih =>
    rcases t with _ | ⟨p, f⟩
    · rfl
    · rw [pathValue_cons _ e (by simp), rightMul, LinearMap.comp_apply, LinearMap.flip_apply,
        ih (by simp), mulValues_assoc_all]

/-- The product of a path is homogeneous at its intervals. -/
theorem isValue_pathValue {X Y : Φ.intervalQuiver.Obj} (t : Path X Y) (ht : t.length ≠ 0) :
    IsValue Φ (pathArcs t) (-pathDeg t) (pathValue t) := by
  rcases t with _ | ⟨p, e⟩
  · exact absurd rfl ht
  · exact (isValue_leftMul p (isValue_arrow e)).congr rfl (by simp [pathDeg]; ring)

/-- The product of a composite, as a left multiple of the second piece. -/
theorem pathValue_comp {X Y Z : Φ.intervalQuiver.Obj} (p : Path X Y) (s : Path Y Z)
    (hs : s.length ≠ 0) : pathValue (p.comp s) = leftMul p (pathValue s) := by
  rcases s with _ | ⟨s, e⟩
  · exact absurd rfl hs
  · rw [Path.comp_cons, pathValue, pathValue, leftMul_comp, LinearMap.comp_apply]

/-- The product of a composite, as a right multiple of the first piece. -/
theorem pathValue_comp_right {X Y Z : Φ.intervalQuiver.Obj} (p : Path X Y) (s : Path Y Z)
    (hp : p.length ≠ 0) : pathValue (p.comp s) = rightMul s (pathValue p) := by
  induction s with
  | nil => rfl
  | cons s e ih =>
    rw [Path.comp_cons, pathValue_cons _ e (by rw [Path.length_comp]; omega), ih]
    rfl

/-- A disc acting past the morphisms of a path. -/
theorem discValues_leftMul (g : Disc Λ) {X Y : Φ.intervalQuiver.Obj} (p : Path X Y)
    {α : List (Λ × Λ)} {n : ℤ} {w : Φ.Values} (hw : IsValue Φ (α ++ g.source) n w) :
    Φ.discValues g (leftMul p w) =
      ((pathDeg p * g.deg dim).negOnePow : ℤ) • leftMul p (Φ.discValues g w) := by
  induction p generalizing α n w with
  | nil => simp [leftMul, pathDeg]
  | cons p e ih =>
    obtain ⟨x, hx, rfl⟩ := hw
    simp only [leftMul, LinearMap.comp_apply]
    rw [ih (α := [(_, _)] ++ α) (((isValue_arrow e).mul ⟨x, hx, rfl⟩).congr
      (List.append_assoc _ _ _).symm rfl), arrowValue, discValues_mul g α e.2.2 x,
      discValues_incl, map_zsmul, smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
    refine congrArg (fun i : ℤˣ => (i : ℤ) • _) ((Int.negOnePow_eq_iff _ _).2 ?_)
    simp only [pathDeg]
    exact ⟨-(e.1 * g.deg dim), by ring⟩

/-- A sum over the cuts of a longer path, with the last cut split off. -/
theorem splitSum_cons {M : Type*} [AddCommGroup M] {X Y Z : Φ.intervalQuiver.Obj} (t : Path X Y)
    (e : Y ⟶ Z) (F : ∀ U, Path X U → Path U Z → M) :
    splitSum (t.cons e) F = splitSum t (fun U a b => F U a (b.cons e)) + F Z (t.cons e) .nil := by
  simp only [splitSum, splits, List.map_append, List.sum_append, List.map_map,
    Function.comp_def, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]

/-- Only the last cut has an empty second piece. -/
theorem splitSum_last {M : Type*} [AddCommGroup M] {X Y : Φ.intervalQuiver.Obj} (t : Path X Y)
    (F : ∀ U, Path X U → Path U Y → M) :
    (splitSum t fun U a r => if r.length = 0 then F U a r else 0) = F Y t .nil := by
  rcases t with _ | ⟨t, e⟩
  · simp only [splitSum, splits, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Path.length_nil, if_true, add_zero]
  · rw [splitSum_cons]
    simp only [Path.length_cons, Nat.succ_ne_zero, if_false, splitSum_zero, Path.length_nil,
      if_true, zero_add]

/-- The differential of the product of a path. -/
theorem dValues_pathValue {X Y : Φ.intervalQuiver.Obj} (t : Path X Y) :
    Φ.dValues (pathValue t) = splitSum t fun _ a r => splitSum r fun _ b c =>
      if b.length = 1 then ((pathDeg a).negOnePow : ℤ) •
        leftMul a (rightMul c (Φ.dValues (pathValue b))) else 0 := by
  induction t with
  | nil => simp [pathValue, splitSum, splits]
  | cons t e ih =>
    rw [splitSum_cons]
    simp only [splitSum_cons, splitSum_add, Path.length_cons,
      Nat.add_eq_right, rightMul, LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.id_apply]
    rw [show splitSum (Path.nil : Path _ _) (fun _ b c => if b.length = 1 then
        ((pathDeg (t.cons e)).negOnePow : ℤ) •
          leftMul (t.cons e) (rightMul c (Φ.dValues (pathValue b))) else 0) = 0 by
      simp [splitSum, splits], add_zero, splitSum_last t fun _ a r =>
        ((pathDeg a).negOnePow : ℤ) • leftMul a (Φ.dValues (pathValue (r.cons e)))]
    rcases t with _ | ⟨p, f⟩
    · simp [splitSum, splits, pathValue, leftMul, pathDeg]
    · rw [pathValue_cons _ e (by simp)]
      obtain ⟨x, hx, hxe⟩ := isValue_pathValue (p.cons f) (by simp)
      obtain ⟨y, hy, hye⟩ := isValue_arrow e
      rw [hxe, hye, dValues_mul hx, ← hxe, ← hye, ih, Int.negOnePow_neg]
      refine congrArg₂ (· + ·) ?_ (congrArg _ ?_)
      · rw [← LinearMap.flip_apply (f := Φ.mulValues),
          ← LinearMap.toAddMonoidHom_coe, splitSum_map]
        refine splitSum_congr _ fun U a r => ?_
        rw [splitSum_map]
        refine splitSum_congr r fun V b c => ?_
        split_ifs
        · rw [LinearMap.toAddMonoidHom_coe, map_zsmul, LinearMap.flip_apply, leftMul_mul]
        · rw [map_zero]
      · simp [pathValue, leftMul, leftMul_mul]

/-- A path passes one object more than its length. -/
theorem length_pathObjs {X Y : Φ.intervalQuiver.Obj} (t : Path X Y) :
    (pathObjs t).length = t.length + 1 := by
  induction t with
  | nil => rfl
  | cons t e ih => rw [pathObjs, List.length_append, ih]; rfl

/-- A path passes some object. -/
theorem pathObjs_ne_nil {X Y : Φ.intervalQuiver.Obj} (t : Path X Y) : pathObjs t ≠ [] :=
  List.ne_nil_of_length_pos (by rw [length_pathObjs]; omega)

/-- The outer ends of the objects passed are the ends of the path. -/
theorem span_pathObjs {X Y : Φ.intervalQuiver.Obj} (t : Path X Y) (h : pathObjs t ≠ []) :
    span (pathObjs t) h = ((X, Y) : Λ × Λ) := by
  induction t with
  | nil => rfl
  | cons t e ih =>
    refine Prod.ext ?_ (by simp [span, pathObjs]; rfl)
    have := congrArg Prod.fst (ih (pathObjs_ne_nil t))
    simp only [span, pathObjs] at this ⊢
    rw [List.head_append_of_ne_nil (pathObjs_ne_nil t)]
    exact this

/-- The arcs between the objects passed are the intervals of the path. -/
theorem arcs_pathObjs {X Y : Φ.intervalQuiver.Obj} (t : Path X Y) :
    arcs (pathObjs t) = pathArcs t := by
  induction t with
  | nil => rfl
  | cons t e ih =>
    rw [pathObjs]
    erw [arcs_append _ _ (pathObjs_ne_nil t) (List.cons_ne_nil _ _)]
    rw [pathArcs, ih]
    have := congrArg Prod.snd (span_pathObjs t (pathObjs_ne_nil t))
    simp only [span] at this
    rw [this]
    rfl

/-- The first objects of a composite are those of the first piece. -/
theorem take_pathObjs {X U Y : Φ.intervalQuiver.Obj} (a : Path X U) (u : Path U Y) :
    (pathObjs (a.comp u)).take (a.length + 1) = pathObjs a := by
  induction u with
  | nil => exact List.take_of_length_le (by simp [length_pathObjs])
  | cons u e ih =>
    rw [Path.comp_cons, pathObjs, List.take_append_of_le_length
      (by rw [length_pathObjs, Path.length_comp]; omega), ih]

/-- The later objects of a composite are those of the second piece. -/
theorem drop_pathObjs {X U Y : Φ.intervalQuiver.Obj} (a : Path X U) (u : Path U Y) :
    (pathObjs (a.comp u)).drop a.length = pathObjs u := by
  induction u with
  | nil =>
    induction a with
    | nil => rfl
    | cons a e ih =>
      simp only [Path.comp_nil, pathObjs, Path.length_cons] at ih ⊢
      rw [List.drop_append_of_le_length (by rw [length_pathObjs]),
        List.drop_of_length_le (by rw [length_pathObjs])]
      rfl
  | cons u e ih =>
    rw [Path.comp_cons, pathObjs, List.drop_append_of_le_length
      (by rw [length_pathObjs, Path.length_comp]; omega), ih, pathObjs]

/-- The operation on the product of a path: the differential for one morphism, and the disc
on the objects passed for more. -/
def opValue {X Y : Φ.intervalQuiver.Obj} (t : Path X Y) : Φ.Values →ₗ[K] Φ.Values :=
  if h : 2 ≤ t.length then Φ.discValues (.mult (pathObjs t) (by rw [length_pathObjs]; omega))
  else if t.length = 1 then Φ.dValues else 0

/-- The operation `mₙ(a₁, …, aₙ)` on the morphisms of a path, `m₁` being the differential. -/
def keller {X Y : Φ.intervalQuiver.Obj} (t : Path X Y) :
    Φ.obj ([(X, Y)] : List (Λ × Λ)) :=
  Φ.valueProj _ (opValue t (pathValue t))

/-- The component of a summand is the summand. -/
theorem valueProj_incl (α : List (Λ × Λ)) (x : Φ.obj α) :
    Φ.valueProj α (Φ.valueIncl α x) = x := by
  classical
  exact DirectSum.component.lof_self _ _ _

/-- An operation on n intervals lands at the outer interval, raising the degree by n - 2. -/
theorem isValue_opValue {X Y : Φ.intervalQuiver.Obj} (t : Path X Y) {n : ℤ} {w : Φ.Values}
    (hw : IsValue Φ (pathArcs t) n w) (ht : t.length ≠ 0) :
    IsValue Φ ([(X, Y)] : List (Λ × Λ)) (n + t.length - 2) (opValue t w) := by
  rw [opValue]
  split_ifs with h h'
  · have hL : 3 ≤ (pathObjs t).length := by rw [length_pathObjs]; omega
    have e : pathArcs t = [] ++ (Disc.mult (pathObjs t) hL).source := (arcs_pathObjs t).symm
    obtain ⟨x, hx, rfl⟩ := hw.congr e rfl
    rw [discValues_incl]
    refine IsValue.congr ⟨_, Φ.act_mem _ [] hx, rfl⟩ ?_ ?_
    · simp [Disc.target, span_pathObjs]
    · simp [Disc.deg, length_pathObjs]; ring
  · obtain ⟨x, hx, rfl⟩ := hw
    rcases t with _ | ⟨_ | ⟨_, _⟩, e⟩
    · exact absurd rfl ht
    · exact IsValue.congr ⟨_, Φ.toComplexFamily.d_mem hx, dValues_incl x⟩ rfl (by simp; ring)
    · simp at h'
  · omega

/-- The operation on a path is its own value. -/
theorem valueIncl_keller {X Y : Φ.intervalQuiver.Obj} (t : Path X Y) :
    Φ.valueIncl ([(X, Y)] : List (Λ × Λ)) (keller t) = opValue t (pathValue t) := by
  by_cases ht : t.length = 0
  · have h : opValue t = 0 := by rw [opValue, dif_neg (by omega), if_neg (by omega)]
    simp [keller, h]
  · obtain ⟨x, -, hx⟩ := isValue_opValue t (isValue_pathValue t ht) ht
    rw [keller, hx, valueProj_incl]

/-- The operation on n morphisms has cohomological degree 2 - n. -/
theorem keller_mem {X Y : Φ.intervalQuiver.Obj} (t : Path X Y) :
    keller t ∈ Φ.deg ([(X, Y)] : List (Λ × Λ)) (-(pathDeg t + 2 - t.length)) := by
  by_cases ht : t.length = 0
  · have h : opValue t = 0 := by rw [opValue, dif_neg (by omega), if_neg (by omega)]
    simp [keller, h]
  · obtain ⟨x, hx, he⟩ := isValue_opValue t (isValue_pathValue t ht) ht
    rw [keller, he, valueProj_incl]
    rw [show -(pathDeg t + 2 - (t.length : ℤ)) = -pathDeg t + t.length - 2 by ring]
    exact hx

/-- The objects passed with one morphism inserted. -/
theorem pathObjs_cons_comp {X U V Y : Φ.intervalQuiver.Obj} (a : Path X U) (e : U ⟶ V)
    (c : Path V Y) : pathObjs ((a.cons e).comp c) = pathObjs a ++ pathObjs c := by
  induction c with
  | nil => rfl
  | cons c f ih => rw [Path.comp_cons, pathObjs, pathObjs, ih, List.append_assoc]

/-- The multiplication disc depends only on its objects. -/
theorem discValues_mult_congr {L L' : List Λ} (e : L = L') (h : 3 ≤ L.length)
    (h' : 3 ≤ L'.length) : Φ.discValues (.mult L h) = Φ.discValues (.mult L' h') := by
  subst e
  rfl

/-- On two or more morphisms the operation is the multiplication disc. -/
theorem opValue_of_two_le {X Y : Φ.intervalQuiver.Obj} (t : Path X Y) (h : 2 ≤ t.length)
    {L : List Λ} (hL : 3 ≤ L.length) (e : L = pathObjs t) :
    opValue t = Φ.discValues (.mult L hL) := by
  rw [opValue, dif_pos h]
  exact discValues_mult_congr e.symm _ _

/-- The operation depends only on the objects passed. -/
theorem opValue_congr {X Y : Φ.intervalQuiver.Obj} (t t' : Path X Y)
    (h : t.length = t'.length) (h' : pathObjs t = pathObjs t') : opValue t = opValue t' := by
  rw [opValue, opValue]
  simp only [h]
  split_ifs
  · exact discValues_mult_congr h' _ _
  · rfl
  · rfl

/-- The weight of a composite path. -/
theorem weight_comp {X Y Z : Φ.intervalQuiver.Obj} (p : Path X Y) (s : Path Y Z) :
    weight (p.comp s) = weight p + weight s + pathDeg p * s.length := by
  induction s with
  | nil => simp [weight]
  | cons s e ih =>
    rw [Path.comp_cons, weight, weight, pathDeg_comp, ih, Path.length_cons]
    push_cast
    ring

/-- The product of a path is linear in each arrow. -/
theorem pathValue_update {X Z W Y : Φ.intervalQuiver.Obj} {n : ℤ} (p : Path X Z) (k : K)
    (f g : Φ.intervalQuiver.homDeg Z W n) (s : Path W Y) :
    pathValue ((p.cons ⟨n, k • f + g⟩).comp s) =
      k • pathValue ((p.cons ⟨n, f⟩).comp s) + pathValue ((p.cons ⟨n, g⟩).comp s) := by
  have e : arrowValue (⟨n, k • f + g⟩ : Z ⟶ W) =
      k • arrowValue (⟨n, f⟩ : Z ⟶ W) + arrowValue (⟨n, g⟩ : Z ⟶ W) := by
    change Φ.valueIncl _ _ = k • Φ.valueIncl _ _ + Φ.valueIncl _ _
    exact ((Φ.valueIncl _).map_add _ _).trans
      (congrArg (· + _) ((Φ.valueIncl _).map_smul k _))
  rw [pathValue_comp_right _ s (by simp), pathValue_comp_right _ s (by simp),
    pathValue_comp_right _ s (by simp)]
  simp only [pathValue, e, map_add, map_smul]

variable (Φ) in
/-- The operation with the sign of the suspension. -/
def suspendedOp {X Y : Φ.intervalQuiver.Obj} (t : Path X Y) :
    Φ.intervalQuiver.Hom X Y :=
  ((weight t).negOnePow : ℤ) • (keller t : Φ.obj ([(X, Y)] : List (Λ × Λ)))

/-- The suspended operation has the degree required of an A∞ category. -/
theorem suspendedOp_mem {X Y : Φ.intervalQuiver.Obj} (t : Path X Y) :
    suspendedOp Φ t ∈ Φ.intervalQuiver.homDeg X Y (pathDeg t + 2 - t.length) :=
  (Φ.deg ([(X, Y)] : List (Λ × Λ)) _).toAddSubgroup.zsmul_mem (keller_mem t) _

/-- The operation is linear in each arrow. -/
theorem suspendedOp_update {X Z W Y : Φ.intervalQuiver.Obj} {n : ℤ} (p : Path X Z) (k : K)
    (f g : Φ.intervalQuiver.homDeg Z W n) (s : Path W Y) :
    suspendedOp Φ ((p.cons ⟨n, k • f + g⟩).comp s) =
      k • suspendedOp Φ ((p.cons ⟨n, f⟩).comp s) + suspendedOp Φ ((p.cons ⟨n, g⟩).comp s) := by
  have hw : ∀ f g : Φ.intervalQuiver.homDeg Z W n,
      weight ((p.cons ⟨n, f⟩).comp s) = weight ((p.cons ⟨n, g⟩).comp s) := fun f g => by
    simp only [weight_comp, weight, pathDeg]
  have hv : ∀ f g : Φ.intervalQuiver.homDeg Z W n,
      opValue ((p.cons ⟨n, f⟩).comp s) = opValue ((p.cons ⟨n, g⟩).comp s) := fun f g =>
    opValue_congr _ _ (by simp [Path.length_comp]) (by simp [pathObjs_cons_comp])
  change (_ : ℤ) • Φ.valueProj _ _ = k • ((_ : ℤ) • Φ.valueProj _ _) + (_ : ℤ) • Φ.valueProj _ _
  rw [hw (k • f + g) f, hw g f, hv (k • f + g) f, hv g f, pathValue_update]
  simp only [map_add, map_smul, smul_add]
  rw [smul_comm _ k]
  rfl

/-- Each summand injects into the sum. -/
theorem valueIncl_injective (α : List (Λ × Λ)) : Function.Injective (Φ.valueIncl α) :=
  Function.LeftInverse.injective (valueProj_incl α)

/-- A disc acting on a block inside the product of a path. -/
theorem valueIncl_actBetween (g : Disc Λ) {X U V Y : Φ.intervalQuiver.Obj} (a : Path X U)
    (b : Path U V) (c : Path V Y) (hb : b.length ≠ 0) {α β : List (Λ × Λ)}
    (hα : α = pathArcs a) (hβ : β = pathArcs c) (hg : g.source = pathArcs b)
    (y : Φ.obj ((α ++ g.source) ++ β))
    (hy : Φ.valueIncl _ y = pathValue (a.comp (b.comp c))) :
    Φ.valueIncl _ (Φ.toIntervalFunctor.actBetween Φ.act g α β y) =
      ((pathDeg a * g.deg dim).negOnePow : ℤ) •
        leftMul a (rightMul c (Φ.discValues g (pathValue b))) := by
  subst hα
  have hab : (a.comp b).length ≠ 0 := by rw [Path.length_comp]; omega
  obtain ⟨v, hv, hve⟩ := (isValue_pathValue (a.comp b) hab).congr
    (show pathArcs (a.comp b) = pathArcs a ++ g.source by rw [pathArcs_comp, hg]) rfl
  have hact : Φ.valueIncl _ (Φ.act g (pathArcs a) v) =
      ((pathDeg a * g.deg dim).negOnePow : ℤ) • leftMul a (Φ.discValues g (pathValue b)) := by
    rw [← discValues_incl, ← hve, pathValue_comp a b hb,
      discValues_leftMul g a (α := []) ((isValue_pathValue b hb).congr hg.symm rfl)]
  rw [← Path.comp_assoc, pathValue_comp_right _ c hab, hve] at hy
  rw [leftMul_rightMul, ← map_zsmul, ← hact]
  by_cases hc : c.length = 0
  · rcases c with _ | ⟨c, f⟩
    · obtain rfl : β = [] := hβ
      change Φ.valueIncl _ y = Φ.valueIncl _ v at hy
      change _ = Φ.valueIncl _ (Φ.act g (pathArcs a) v)
      have e₁ : IntervalPerm.swapLast (pathArcs a) g.source [] =
          IntervalPerm.ofEq (by simp) := IntervalPerm.ext_pos fun i => by
        simp only [IntervalPerm.pos_swapLast, IntervalPerm.pos_ofEq]
        have := i.2
        simp only [List.length_append, List.length_nil] at this ⊢
        grind
      have e₂ : IntervalPerm.swapLast (pathArcs a) [] g.target =
          IntervalPerm.ofEq (by simp) := IntervalPerm.ext_pos fun i => by
        simp only [IntervalPerm.pos_swapLast, IntervalPerm.pos_ofEq]
        have := i.2
        simp only [List.length_append, List.length_nil] at this ⊢
        grind
      simp only [IntervalFunctor.actBetween, LinearMap.comp_apply, e₁, e₂, valueIncl_ofEq]
      rw [← discValues_incl, valueIncl_ofEq, hy, discValues_incl]
    · simp at hc
  · subst hβ
    obtain ⟨u, hu, hue⟩ := isValue_pathValue c hc
    rw [rightMul_eq_mul c hc, hue, mulValues_incl] at hy ⊢
    rw [valueIncl_injective _ hy, actBetween_comparison g _ _ hv hu]

/-- Only the first cut has an empty first piece. -/
theorem splitSum_first {M : Type*} [AddCommGroup M] {X Y : Φ.intervalQuiver.Obj} (t : Path X Y)
    (F : ∀ U, Path X U → Path U Y → M) :
    (splitSum t fun U a r => if a.length = 0 then F U a r else 0) = F X .nil t := by
  induction t with
  | nil => simp [splitSum, splits]
  | cons t e ih => rw [splitSum_cons]; simp [ih]

/-- A sum over the cuts of a path is a sum over the length of the first piece. -/
theorem splitSum_eq_sum_range {M : Type*} [AddCommGroup M] {X Y : Φ.intervalQuiver.Obj}
    (t : Path X Y) (G : ℕ → M) :
    (splitSum t fun _ a _ => G a.length) = ∑ i ∈ Finset.range (t.length + 1), G i := by
  induction t with
  | nil => simp [splitSum, splits]
  | cons t e ih =>
    rw [splitSum_cons, ih, Finset.sum_range_succ _ (t.cons e).length]
    rfl

/-- The compatibility of a disc with the differential, among all values. -/
theorem disc_relation (g : Disc Λ) (α : List (Λ × Λ)) (x : Φ.obj (α ++ g.source)) :
    Φ.valueIncl (α ++ g.target) (Φ.toComplexFamily.d _ (Φ.act g α x)) +
        (-((g.deg dim).negOnePow : ℤ)) •
          Φ.valueIncl (α ++ g.target) (Φ.act g α (Φ.toComplexFamily.d _ x)) +
      Φ.valueIncl (α ++ g.target) (-Φ.toIntervalFunctor.discBoundary Φ.act g α x) = 0 := by
  rw [← map_zsmul, ← map_add, ← map_add, Φ.d_act, Units.smul_def, neg_smul]
  refine (congrArg (Φ.valueIncl _) ?_).trans (map_zero _)
  abel

/-- The summands of the A∞ relation, each being the outer operation applied to a product in which
one block has been replaced by its value. -/
def kellerTerm {X U V Y : Φ.intervalQuiver.Obj} (a : Path X U) (b : Path U V) (c : Path V Y) :
    Φ.Values :=
  if b.length = 0 then 0 else
    ((a.length + b.length * c.length + b.length * pathDeg a : ℤ).negOnePow : ℤ) •
      opValue ((a.cons ⟨0, 0⟩).comp c) (leftMul a (rightMul c (opValue b (pathValue b))))

/-- A multiplication disc applied to exactly its incoming intervals. -/
theorem discValues_mult_incl (L : List Λ) (h : 3 ≤ L.length) (x : Φ.obj ([] ++ arcs L)) :
    Φ.discValues (.mult L h) (Φ.valueIncl ([] ++ arcs L) x) =
      Φ.valueIncl ([] ++ [span L (List.ne_nil_of_length_pos (by omega))])
        (Φ.act (.mult L h) [] x) :=
  discValues_incl (.mult L h) [] x

/-- A term of the relation, evaluated on the product of a path. -/
theorem relationTerm_value {X U V Y : Φ.intervalQuiver.Obj} (a : Path X U) (b : Path U V)
    (c : Path V Y) (hb : 2 ≤ b.length) (hac : 1 ≤ a.length + c.length)
    (L : List Λ) (hL : 3 ≤ L.length) (hLt : L = pathObjs (a.comp (b.comp c)))
    (z : Φ.obj ([] ++ arcs L)) (hz : Φ.valueIncl _ z = pathValue (a.comp (b.comp c)))
    (h₁ : a.length + b.length < L.length) (h₂ : b.length + 2 ≤ L.length) :
    Φ.valueIncl _ (Φ.toIntervalFunctor.relationTerm Φ.act L (by omega) a.length b.length h₁ hb h₂ [] z) =
      ((pathDeg a * b.length).negOnePow : ℤ) •
        opValue ((a.cons ⟨0, 0⟩).comp c) (leftMul a (rightMul c (opValue b (pathValue b)))) := by
  subst hLt
  have hblock : block (pathObjs (a.comp (b.comp c))) a.length b.length = pathObjs b := by
    rw [block, drop_pathObjs, take_pathObjs]
  have hdrop : (pathObjs (a.comp (b.comp c))).drop (a.length + b.length) = pathObjs c := by
    rw [← List.drop_drop, drop_pathObjs, drop_pathObjs]
  have hout : outer (pathObjs (a.comp (b.comp c))) a.length b.length =
      pathObjs ((a.cons ⟨0, 0⟩).comp c) := by
    rw [outer, take_pathObjs, hdrop, pathObjs_cons_comp]
  simp only [IntervalFunctor.relationTerm]
  refine (valueIncl_ofEq _ _).trans ?_
  refine (discValues_mult_incl _ _ _).symm.trans ?_
  erw [LinearMap.comp_apply, valueIncl_ofEq, LinearMap.comp_apply,
    valueIncl_actBetween (Disc.mult (block (pathObjs (a.comp (b.comp c))) a.length b.length)
        (length_block _ _ _ h₁ hb)) a b c (by omega)
      (by rw [List.nil_append, take_pathObjs, arcs_pathObjs])
      (by rw [hdrop, arcs_pathObjs])
      (by rw [Disc.source, hblock, arcs_pathObjs]) _ ((valueIncl_ofEq _ z).trans hz)]
  rw [map_zsmul, ← opValue_of_two_le b hb _ hblock,
    ← opValue_of_two_le ((a.cons ⟨0, 0⟩).comp c)
      (by rw [Path.length_comp, Path.length_cons]; omega) _ hout]
  refine congrArg (fun i : ℤˣ => (i : ℤ) • _) ((Int.negOnePow_eq_iff _ _).2 ?_)
  simp only [Disc.deg, hblock, length_pathObjs]
  exact ⟨-pathDeg a, by push_cast; ring⟩

/-- The A∞ relation for the operations without suspension. -/
theorem kellerTerm_sum {X Y : Φ.intervalQuiver.Obj} (t : Path X Y) :
    (splitSum t fun _ a r => splitSum r fun _ b c => kellerTerm a b c) = 0 := by
  have hlen : ∀ {U V : Φ.intervalQuiver.Obj} (a : Path X U) (b : Path U V) (c : Path V Y),
      a.comp (b.comp c) = t → a.length + b.length + c.length = t.length := fun a b c h => by
    rw [← h, Path.length_comp, Path.length_comp]; omega
  rcases Nat.lt_or_ge t.length 2 with h2 | h2
  · refine (splitSum_congr_mem t fun U a r ha => ?_).trans (splitSum_zero t)
    refine (splitSum_congr_mem r fun V b c hb => ?_).trans (splitSum_zero r)
    rw [kellerTerm]
    split_ifs with h0
    · rfl
    · have := hlen a b c (by rw [hb, ha])
      rcases a with _ | ⟨a, e⟩
      · rcases c with _ | ⟨c, e⟩
        · rcases b with _ | ⟨_ | ⟨b, e'⟩, e⟩
          · exact absurd rfl h0
          · have h1 : ∀ q : Path X Y, q.length = 1 → opValue q = Φ.dValues := fun q hq => by
              rw [opValue, dif_neg (by omega), if_pos hq]
            rw [h1 _ (by simp), h1 _ (by simp)]
            obtain ⟨x, -, hx⟩ := isValue_pathValue ((Path.nil : Path X X).cons e) (by simp)
            simp only [leftMul, rightMul, LinearMap.id_apply, hx, dValues_incl,
              Φ.toComplexFamily.d_d, map_zero, smul_zero]
          · simp at this; omega
        · simp at this h0 ⊢; omega
      · simp at this h0 ⊢; omega
  · have ht : t.length ≠ 0 := by omega
    obtain ⟨x, hx, hxe⟩ := isValue_pathValue t ht
    let L := pathObjs t
    have hL : 3 ≤ L.length := by rw [length_pathObjs]; omega
    let z : Φ.obj ([] ++ arcs L) :=
      Φ.perm (IntervalPerm.ofEq (arcs_pathObjs t).symm) x
    have hz : Φ.valueIncl _ z = pathValue t := (valueIncl_ofEq _ x).trans hxe.symm
    -- the three classes of blocks
    have split3 : ∀ {U V : Φ.intervalQuiver.Obj} (a : Path X U) (b : Path U V) (c : Path V Y),
        a.comp (b.comp c) = t → kellerTerm a b c =
          (if a.length = 0 then if c.length = 0 then kellerTerm a b c else 0 else 0) +
            (if b.length = 1 then kellerTerm a b c else 0) +
            (if 2 ≤ b.length ∧ b.length < t.length then kellerTerm a b c else 0) := by
      intro U V a b c h
      have := hlen a b c h
      by_cases h0 : b.length = 0
      · simp [kellerTerm, h0]
      · split_ifs <;> first | omega | simp
    rw [splitSum_congr_mem t fun U a r ha => splitSum_congr_mem r fun V b c hb =>
      split3 a b c (by rw [hb, ha])]
    simp only [splitSum_add]
    -- the whole path
    have hwhole : (splitSum t fun _ a r => splitSum r fun _ b c =>
        if a.length = 0 then if c.length = 0 then kellerTerm a b c else 0 else 0) =
          Φ.dValues (Φ.discValues (.mult L hL) (pathValue t)) := by
      rw [splitSum_congr t fun U a r => show _ = if a.length = 0 then
          splitSum r (fun _ b c => if c.length = 0 then kellerTerm a b c else 0) else 0 by
        split_ifs
        · rfl
        · exact splitSum_zero r]
      rw [splitSum_first t fun _ a r =>
        splitSum r (fun _ b c => if c.length = 0 then kellerTerm a b c else 0),
        splitSum_last t fun _ b c => kellerTerm (Path.nil : Path X X) b c]
      rw [kellerTerm, if_neg ht, opValue_of_two_le t h2 hL rfl]
      simp [opValue, leftMul, rightMul, pathDeg]
    -- single morphisms
    have hone : (splitSum t fun _ a r => splitSum r fun _ b c =>
        if b.length = 1 then kellerTerm a b c else 0) =
          ((t.length - 1 : ℤ).negOnePow : ℤ) •
            Φ.discValues (.mult L hL) (Φ.dValues (pathValue t)) := by
      rw [dValues_pathValue]
      change _ = (((t.length - 1 : ℤ).negOnePow : ℤ) •
        (Φ.discValues (.mult L hL))).toAddMonoidHom _
      simp only [splitSum_map]
      refine splitSum_congr_mem t fun U a r ha => splitSum_congr_mem r fun V b c hb => ?_
      split_ifs with h1
      · have := hlen a b c (by rw [hb, ha])
        rw [kellerTerm, if_neg (by omega), LinearMap.toAddMonoidHom_coe, LinearMap.smul_apply,
          map_zsmul, smul_smul, ← Units.val_mul, ← Int.negOnePow_add,
          opValue_of_two_le ((a.cons ⟨0, 0⟩).comp c)
            (by rw [Path.length_comp, Path.length_cons]; omega) hL ?_,
          show opValue b = Φ.dValues by rw [opValue, dif_neg (by omega), if_pos h1]]
        · refine congrArg (fun i : ℤˣ => (i : ℤ) • _) ((Int.negOnePow_eq_iff _ _).2 ?_)
          rw [h1, show (t.length : ℤ) = a.length + b.length + c.length by exact_mod_cast this.symm,
            h1]
          exact ⟨0, by push_cast; ring⟩
        · change pathObjs t = _
          rw [pathObjs_cons_comp, ← ha, ← hb]
          rcases b with _ | ⟨_ | ⟨_, _⟩, e⟩
          · simp at h1
          · rw [← Path.comp_assoc, Path.comp_cons, Path.comp_nil, pathObjs_cons_comp]
          · simp at h1
      · rw [map_zero]
    -- larger blocks
    have hmid : (splitSum t fun _ a r => splitSum r fun _ b c =>
        if 2 ≤ b.length ∧ b.length < t.length then kellerTerm a b c else 0) =
          Φ.valueIncl _ (Φ.toIntervalFunctor.relationSum Φ.act L (by omega) [] z) := by
      let G : ℕ → ℕ → Φ.Values := fun r s =>
        if h : r + s < L.length ∧ 2 ≤ s ∧ s + 2 ≤ L.length then
          (((r : ℤ) + s * ((L.length : ℤ) - 1 - r - s)).negOnePow : ℤ) •
            Φ.valueIncl _ (Φ.toIntervalFunctor.relationTerm Φ.act L (by omega) r s h.1 h.2.1 h.2.2 [] z)
        else 0
      have hG : Φ.valueIncl _ (Φ.toIntervalFunctor.relationSum Φ.act L (by omega) [] z) =
          ∑ r ∈ Finset.range L.length, ∑ s ∈ Finset.range L.length, G r s := by
        simp only [IntervalFunctor.relationSum, LinearMap.sum_apply, map_sum, G]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
        split_ifs
        · rw [LinearMap.smul_apply, map_zsmul]
        · simp
      have hstep : ∀ U (a : Path X U) (r : Path U Y), a.comp r = t →
          (splitSum r fun _ b c =>
            if 2 ≤ b.length ∧ b.length < t.length then kellerTerm a b c else 0) =
            ∑ s ∈ Finset.range L.length, G a.length s := by
        intro U a r ha
        have hr : r.length + 1 ≤ L.length := by
          rw [length_pathObjs, ← ha, Path.length_comp]; omega
        rw [splitSum_congr_mem r (G := fun V b c => G a.length b.length) fun V b c hb => ?_,
          splitSum_eq_sum_range]
        · refine Finset.sum_subset (Finset.range_mono hr) fun s _ hs => ?_
          simp only [G]
          rw [dif_neg]
          rw [Finset.mem_range] at hs
          rw [length_pathObjs, ← ha, Path.length_comp]
          omega
        · have := hlen a b c (by rw [hb, ha])
          have hLl : L.length = t.length + 1 := length_pathObjs t
          simp only [G]
          by_cases hc : 2 ≤ b.length ∧ b.length < t.length
          · rw [if_pos hc, dif_pos ⟨by omega, hc.1, by omega⟩,
              relationTerm_value a b c hc.1 (by omega) L hL (by rw [hb, ha]) z
                (by rw [hz, hb, ha]),
              kellerTerm, if_neg (by omega), smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
            refine congrArg (fun i : ℤˣ => (i : ℤ) • _) ((Int.negOnePow_eq_iff _ _).2 ?_)
            rw [hLl, show ((t.length + 1 : ℕ) : ℤ) = a.length + b.length + c.length + 1 by
              exact_mod_cast (congrArg (· + 1) this).symm]
            exact ⟨0, by ring⟩
          · rw [if_neg hc, dif_neg (by omega)]
      rw [hG, splitSum_congr_mem t hstep,
        splitSum_eq_sum_range t fun r => ∑ s ∈ Finset.range L.length, G r s, ← length_pathObjs]
    rw [hwhole, hone, hmid, ← hz]
    rw [discValues_mult_incl, dValues_incl, discValues_mult_incl]
    erw [dValues_incl]
    have hdeg : ((Disc.mult L hL).deg dim).negOnePow = -((t.length - 1 : ℤ).negOnePow) := by
      rw [← Int.negOnePow_succ, Int.negOnePow_eq_iff]
      simp only [Disc.deg, L, length_pathObjs]
      exact ⟨-1, by push_cast; ring⟩
    refine Eq.trans ?_ (disc_relation (.mult L hL) [] z)
    rw [hdeg, Units.val_neg, neg_neg]
    exact congrArg₂ (· + ·) rfl (congrArg _ (neg_neg _).symm)

variable (Φ) in
/-- The underlying A∞ category of an extended Calabi–Yau A∞ category, without its units and
pairing: the morphisms from `a` to `b` are the value at the interval `(a, b)`, in cohomological
grading, and the operation on `a₁, …, aₙ` is the disc applied to their product under the
comparison maps, with the sign `(-1)^(Σ (n - i) |aᵢ|)` of the suspension; for one morphism it is
the differential. -/
def toAInfinityCategory : AInfinityCategory Φ.intervalQuiver where
  μ := suspendedOp Φ
  μ_mem := suspendedOp_mem
  μ_nil X := by
    have h : opValue (Path.nil : Path X X) = 0 := by
      rw [opValue, dif_neg (by simp), if_neg (by simp)]
    change (_ : ℤ) • Φ.valueProj _ _ = (0 : Φ.obj _)
    rw [h, LinearMap.zero_apply, map_zero, smul_zero]
  μ_add p f g s := by
    have h := suspendedOp_update p 1 f g s
    rwa [one_smul, one_smul] at h
  μ_smul {X Y Z W n} p k f s := by
    have h₀ := suspendedOp_update p (1 : K) (0 : Φ.intervalQuiver.homDeg Y Z n) 0 s
    rw [one_smul, one_smul, add_zero, left_eq_add] at h₀
    have h := suspendedOp_update p k f 0 s
    rwa [add_zero, h₀, add_zero] at h
  relation {X Y} t := by
    change (splitSum t fun U a r => splitSum r fun V b c =>
      ((shiftedSign a).negOnePow : ℤ) •
        suspendedOp Φ ((a.cons ⟨_, suspendedOp Φ b, suspendedOp_mem b⟩).comp c)) = 0
    have key : ∀ U (a : Path X U) (r : Path U Y) V (b : Path U V) (c : Path V Y),
        a.comp r = t → b.comp c = r →
        ((shiftedSign a).negOnePow : ℤ) •
          suspendedOp Φ ((a.cons ⟨_, suspendedOp Φ b, suspendedOp_mem b⟩).comp c) =
        (((weight t).negOnePow : ℤ) • Φ.valueProj ([(X, Y)] : List (Λ × Λ))).toAddMonoidHom
          (kellerTerm a b c) := by
      intro U a r V b c ha hb
      subst hb ha
      change (_ : ℤ) • ((_ : ℤ) • Φ.valueProj _ _) = (_ : ℤ) • Φ.valueProj _ _
      have hval : arrowValue (⟨_, suspendedOp Φ b, suspendedOp_mem b⟩ : U ⟶ V) =
          ((weight b).negOnePow : ℤ) • opValue b (pathValue b) :=
        (map_zsmul (Φ.valueIncl _) _ (keller b)).trans (by rw [valueIncl_keller])
      rw [opValue_congr _ ((a.cons (⟨0, 0⟩ : U ⟶ V)).comp c) (by simp [Path.length_comp])
          (by simp [pathObjs_cons_comp]),
        pathValue_comp_right _ c (by simp), pathValue, hval]
      simp only [map_zsmul, smul_smul]
      by_cases h0 : b.length = 0
      · have h : opValue b = 0 := by rw [opValue, dif_neg (by omega), if_neg (by omega)]
        simp [kellerTerm, h0, h]
      · rw [kellerTerm, if_neg h0, map_zsmul, smul_smul, ← leftMul_rightMul,
          ← Units.val_mul, ← Units.val_mul, ← Units.val_mul, ← Int.negOnePow_add,
          ← Int.negOnePow_add, ← Int.negOnePow_add]
        refine congrArg (fun i : ℤˣ => (i : ℤ) • _) ((Int.negOnePow_eq_iff _ _).2 ?_)
        simp only [weight_comp, weight, pathDeg, shiftedSign, Path.length_comp]
        push_cast
        exact ⟨pathDeg a + c.length - a.length - pathDeg a * b.length - b.length * c.length, by
          ring⟩
    rw [splitSum_congr_mem t fun U a r ha => splitSum_congr_mem r fun V b c hb =>
      key U a r V b c ha hb]
    refine Eq.trans ?_ ((congrArg (((weight t).negOnePow : ℤ) •
      Φ.valueProj ([(X, Y)] : List (Λ × Λ))).toAddMonoidHom (kellerTerm_sum t)).trans (map_zero _))
    simp only [splitSum_map]
    rfl

variable (Φ) in
/-- The Hochschild chain complex `CH_*(Φ)` of an extended Calabi–Yau A∞ category, whose homology
is taken as the Hochschild homology of `Φ`: the Hochschild chains of the A∞ operations that the
discs induce on the values at single intervals, a morphism of cohomological degree `n` having
homological degree `-n`.

See more: costello-tcft-calabi-yau p.45
Convention: the source describes the Hochschild homology of `Φ` through an equivalent dg category and says that an explicit complex could be used once the signs are fixed; this is that complex, not normalised, on the A∞ operations induced on single intervals, with the Koszul signs of the suspension. -/
def hochschildComplex : ChainComplex (ModuleCat.{max w u} K) ℤ :=
  hochschildChainComplex Φ.toAInfinityCategory

end UnitalExtendedCalabiYau

end

end ChainFactorization
