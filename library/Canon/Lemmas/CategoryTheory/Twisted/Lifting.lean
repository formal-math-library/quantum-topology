/-
Lifting twisted complexes along quasi-isomorphisms of dg categories.
-/
import Canon.Lemmas.CategoryTheory.Twisted.QuasiFullyFaithful

/-!
# Lifting twisted complexes

Let a dg functor `F` be a quasi-isomorphism on complexes of morphisms.  A twisted direct sum of
objects in the range of `F`, whose twist lowers a rank, is isomorphic to the image of a twisted
direct sum: the rows of the twist and of the isomorphism are found one after the other, by rank.

## Main results

* `CategoryTheory.Twisted.exists_iso_image`
-/

universe t w v v' u u'

noncomputable section

namespace CategoryTheory

/-- **Choices by rank.** Let a condition `E i` on families depend on the member at `i` and those of
smaller rank only, and let it be satisfiable by a choice of the member at `i` once the conditions of
smaller rank hold. Then there is a family with all these conditions. -/
theorem exists_forall_of_rank {I : Type*} {A : I → Type*} [∀ i, Nonempty (A i)] (r : I → ℕ)
    {E : I → (∀ i, A i) → Prop}
    (hE : ∀ {i x y}, (∀ j, r j < r i → x j = y j) → x i = y i → E i x → E i y)
    (h : ∀ i x, (∀ j, r j < r i → E j x) → ∃ y, (∀ j, r j < r i → y j = x j) ∧ E i y) :
    ∃ x, ∀ i, E i x := by
  classical
  let P (n : ℕ) := {x : ∀ i, A i // ∀ i, r i < n → E i x}
  have step (n : ℕ) (x : P n) : ∃ y : P (n + 1), ∀ i, r i < n → y.1 i = x.1 i := by
    choose z hz hz' using fun i : {i // r i = n} => h i x.1 fun j hj => x.2 j (i.2 ▸ hj)
    let y (i) : A i := if hi : r i = n then z ⟨i, hi⟩ i else x.1 i
    have hy {i} (hi : r i < n) : y i = x.1 i := dif_neg hi.ne
    refine ⟨⟨y, fun i hi => ?_⟩, fun i => hy⟩
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with hi | hi
    · exact hE (fun j hj => by rw [hz ⟨i, hi⟩ j hj, hy (hi ▸ hj)])
        (dif_pos hi : y i = _).symm (hz' ⟨i, hi⟩)
    · exact hE (fun j hj => (hy (hj.trans hi)).symm) (hy hi).symm (x.2 i hi)
  choose s hs using step
  let x (n : ℕ) : P n := n.rec ⟨fun i => Classical.arbitrary _, fun i hi => absurd hi (by simp)⟩ s
  have hx (i) (n : ℕ) (hn : r i < n) : (x n).1 i = (x (r i + 1)).1 i := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact (hs n (x n) i hn).trans ih
  exact ⟨fun i => (x (r i + 1)).1 i, fun i =>
    hE (fun j hj => hx j _ (hj.trans (Nat.lt_succ_self _))) rfl
      ((x (r i + 1)).2 i (Nat.lt_succ_self _))⟩

open ChainDGCategory ChainFactorization ChainFactorization.DerivedExtension
open scoped DirectSum

variable {R : Type w} [CommRing R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]

namespace Sums

section Cut

variable {X Y : Sums.{t} R C} (S : Set X.ι)

/-- The projection of a formal direct sum onto the summands in a set, as a matrix. -/
def cutMat (X : Sums.{t} R C) (S : Set X.ι) : Mat X X := fun i =>
  single X i (S.indicator (fun _ => (1 : R)) i • 𝟙 (X.obj i))

theorem mul_cutMat {Z : C} (x : Row Z X) (j : X.ι) :
    mul (cutMat X S) x j = S.indicator (fun _ => (1 : R)) j • x j := by
  let G : Row Z X →ₗ[R] Row Z X := DirectSum.lmap fun j =>
    S.indicator (fun _ => (1 : R)) j • LinearMap.id
  refine congrArg (· j) (lift_ext (F := mul (cutMat X S)) (G := G) (fun i a => ?_) x)
  classical
  refine Eq.trans ?_ (DirectSum.lmap_lof _ _ _).symm
  rw [mul_single, cutMat, precomp_single, Linear.comp_smul, Category.comp_id]
  rfl

theorem cutMat_mul (f : Mat X Y) (i : X.ι) (j : Y.ι) :
    mul f (cutMat X S i) j = S.indicator (fun _ => (1 : R)) i • f i j := by
  rw [cutMat, mul_single, precomp_apply, Linear.smul_comp, Category.id_comp]

variable [ChainDGCategory R C]

theorem cutMat_mem : cutMat X S ∈ matDeg X X 0 := fun _ =>
  single_apply_mem (Submodule.smul_mem _ _ (id_mem _))

/-- The projection of a formal direct sum onto the summands in a set. -/
def cut (X : Sums.{t} R C) (S : Set X.ι) : X ⟶ X :=
  ⟨cutMat X S, matDeg_le_bounded 0 (cutMat_mem S)⟩

theorem closedDegZero_cut : closedDegZero (Sums.{t} R C) (cut X S) :=
  ⟨cutMat_mem S, Subtype.ext (funext fun i => by
    refine (rowD_single i _).trans ?_
    rw [map_smul, d_id, smul_zero, map_zero]
    rfl)⟩

variable {S}

theorem cut_comp_of_mem (f : X ⟶ Y) {i : X.ι} (hi : i ∈ S) : (cut X S ≫ f).1 i = f.1 i :=
  row_ext fun j => (cutMat_mul S f.1 i j).trans (by rw [Set.indicator_of_mem hi, one_smul])

theorem cut_comp_of_notMem (f : X ⟶ Y) {i : X.ι} (hi : i ∉ S) : (cut X S ≫ f).1 i = 0 :=
  row_ext fun j => (cutMat_mul S f.1 i j).trans (by rw [Set.indicator_of_notMem hi, zero_smul]; rfl)

theorem cut_comp_apply_eq_zero {f : X ⟶ Y} {i : X.ι} {j : Y.ι} (h : i ∈ S → f.1 i j = 0) :
    (cut X S ≫ f).1 i j = 0 := by
  by_cases hi : i ∈ S
  · rw [cut_comp_of_mem f hi, h hi]
  · rw [cut_comp_of_notMem f hi]
    rfl

theorem comp_cut_of_mem (f : Y ⟶ X) (i : Y.ι) {j : X.ι} (hj : j ∈ S) :
    (f ≫ cut X S).1 i j = f.1 i j :=
  (mul_cutMat S (f.1 i) j).trans (by rw [Set.indicator_of_mem hj, one_smul])

theorem comp_cut_of_notMem (f : Y ⟶ X) (i : Y.ι) {j : X.ι} (hj : j ∉ S) :
    (f ≫ cut X S).1 i j = 0 :=
  (mul_cutMat S (f.1 i) j).trans (by rw [Set.indicator_of_notMem hj, zero_smul])

theorem comp_cut_eq {f : Y ⟶ X} (h : ∀ i, ∀ j ∉ S, f.1 i j = 0) : f ≫ cut X S = f :=
  Subtype.ext (funext fun i => row_ext fun j => by
    by_cases hj : j ∈ S
    · exact comp_cut_of_mem f i hj
    · exact (comp_cut_of_notMem f i hj).trans (h i j hj).symm)

theorem cut_comp_comp_cut {f : X ⟶ X} (h : ∀ i ∈ S, ∀ j ∉ S, f.1 i j = 0) :
    cut X S ≫ f ≫ cut X S = cut X S ≫ f := by
  rw [← Category.assoc]
  refine comp_cut_eq fun i j hj => ?_
  by_cases hi : i ∈ S
  · rw [cut_comp_of_mem f hi, h i hi j hj]
  · rw [cut_comp_of_notMem f hi]
    rfl

theorem cut_comp_cut : cut X S ≫ cut X S = cut X S := comp_cut_eq fun i j hj => by
  by_cases h : j = i
  · subst h
    exact (single_apply_self _ _).trans (by rw [Set.indicator_of_notMem hj, zero_smul])
  · exact single_apply_of_ne h _

theorem cut_comp_congr {f g : X ⟶ Y} (h : ∀ i ∈ S, f.1 i = g.1 i) : cut X S ≫ f = cut X S ≫ g :=
  Subtype.ext (funext fun i => by
    by_cases hi : i ∈ S
    · rw [cut_comp_of_mem f hi, cut_comp_of_mem g hi, h i hi]
    · rw [cut_comp_of_notMem f hi, cut_comp_of_notMem g hi])

theorem cut_comp_eq_zero {f : X ⟶ Y} (h : ∀ i ∈ S, f.1 i = 0) : cut X S ≫ f = 0 :=
  (cut_comp_congr h).trans Limits.comp_zero

end Cut

variable [ChainDGCategory R C] {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear R D]
  [ChainDGCategory R D] (F : C ⥤ D) [IsDGFunctor F]

theorem map_cut (X : Sums.{t} R C) (S : Set X.ι) :
    (map F).map (cut X S) = cut ((map F).obj X) S :=
  Subtype.ext (funext fun i => (rowMap_single F i _).trans (by
    rw [Functor.map_smul, F.map_id]
    rfl))

end Sums

namespace Twisted

open Sums

variable [ChainDGCategory R C] {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear R D]
  [ChainDGCategory R D] (F : C ⥤ D) [IsDGFunctor F]

/-- A functor followed by a triangular isomorphism of twisted direct sums. -/
theorem isHomologyIso_comp {X : Twisted R (Sums.{t} R C)} {r : X.obj.ι → ℕ} (hX : X.HasRank r)
    {u n : (Sums.map F).obj X.obj ⟶ (Sums.map F).obj X.obj} {hu : u ∈ homDeg _ _ (-1)}
    {hu' : d _ _ u + u ≫ u = 0} (hur : ∀ i j, r i ≤ r j → u.1 i j = 0)
    (hn : ∀ i j, r i ≤ r j → n.1 i j = 0)
    (hG : closedDegZero _ (X := image F X) (Y := ⟨(Sums.map F).obj X.obj, u, hu, hu'⟩)
      (𝟙 ((Sums.map F).obj X.obj) + n)) {Z : C}
    (h : ∀ j, IsHomologyIso (d Z (X.obj.obj j)) (d (F.obj Z) (F.obj (X.obj.obj j)))
      (F.mapLinearMap R)) :
    IsHomologyIso (d (of R Z) X) (d (of R (F.obj Z)) ⟨(Sums.map F).obj X.obj, u, hu, hu'⟩)
      (Linear.rightComp R (C := Twisted R (Sums.{t} R D)) (of R (F.obj Z)) (Y := image F X)
        (Z := ⟨(Sums.map F).obj X.obj, u, hu, hu'⟩) (𝟙 ((Sums.map F).obj X.obj) + n) ∘ₗ
          mapRow F Z X) := by
  let Y : Twisted R (Sums.{t} R D) := ⟨(Sums.map F).obj X.obj, u, hu, hu'⟩
  refine (isSum hX Z).isHomologyIso (isSum (X := Y) (r := r) hur (F.obj Z))
    (LinearMap.ext fun f => ?_) (g := fun j => F.mapLinearMap R (X := Z) (Y := X.obj.obj j))
    (fun j f hf => ?_) h
  · exact (congrArg (fun g => g ≫ (𝟙 ((Sums.map F).obj X.obj) + n)) (mapRow_d F f)).trans
      (d_comp_of_right (Z := Y) (mapRow F Z X f) hG).symm
  · let g : Sums.of (F.obj Z) ⟶ (Sums.map F).obj X.obj := mapRow F Z X f
    have e : g ≫ (𝟙 _ + n) = g + g ≫ n := by rw [Preadditive.comp_add, Category.comp_id]
    refine (congrArg (component (F.obj Z) ((Sums.map F).obj X.obj) j) e).trans ?_
    rw [map_add]
    refine add_eq_left.2 (mul_apply_eq_zero fun k => (lt_or_ge (r j) (r k)).imp (fun hk => ?_)
      fun hk => by rw [hn k j hk])
    exact (congrArg F.map (hf k hk)).trans (F.map_zero _ _)

section Step

variable {R : Type w} [CommRing R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
  [ChainDGCategory R C] {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear R D]
  [ChainDGCategory R D] (F : C ⥤ D) [IsDGFunctor F]

omit F [IsDGFunctor F] in
/-- The part of a twist after a projection that it respects is a twist. -/
theorem maurerCartan_comp {X : C} {p s : X ⟶ X} (hp : closedDegZero C p) (hs : p ≫ s ≫ p = p ≫ s)
    (h : p ≫ (d _ _ s + s ≫ s) = 0) : d _ _ (p ≫ s) + (p ≫ s) ≫ p ≫ s = 0 := by
  have e : (p ≫ s) ≫ p ≫ s = p ≫ s ≫ s := by
    rw [← Category.assoc, Category.assoc p, hs, Category.assoc]
  rw [e, d_comp_of_left hp, ← Preadditive.comp_add, h]

omit F [IsDGFunctor F] in
/-- The part of a triangular morphism of twisted objects after a projection is closed. -/
theorem diff_comp_eq_zero {X : C} {p s t n : X ⟶ X} (hp : closedDegZero C p)
    (hs : p ≫ s ≫ p = p ≫ s) (hn : p ≫ n ≫ p = p ≫ n)
    (h : p ≫ (d _ _ n + t + n ≫ t - s - s ≫ n) = 0) :
    d _ _ (𝟙 X + p ≫ n) + (𝟙 X + p ≫ n) ≫ p ≫ t - (p ≫ s) ≫ (𝟙 X + p ≫ n) = 0 := by
  have hs' : (p ≫ s) ≫ p ≫ n = p ≫ s ≫ n := by
    rw [← Category.assoc, Category.assoc p, hs, Category.assoc]
  have hn' : (p ≫ n) ≫ p ≫ t = p ≫ n ≫ t := by
    rw [← Category.assoc, Category.assoc p, hn, Category.assoc]
  rw [map_add, d_id, d_comp_of_left hp, Preadditive.add_comp, Preadditive.comp_add, hs', hn',
    Category.id_comp, Category.comp_id]
  refine Eq.trans ?_ h
  simp only [Preadditive.comp_add, Preadditive.comp_sub]
  abel

/-- One step of the construction of a twist: the row `a ≫ t` of the twist `t` is lifted, up to a
homotopy, when the part of `t` after the projection `p` is lifted already. -/
theorem exists_step {Z X : C} {p s : X ⟶ X} (hp : closedDegZero C p)
    (hpp : p ≫ p = p) (hs : p ≫ s ≫ p = p ≫ s) {a : F.obj Z ⟶ F.obj X} (ha : closedDegZero D a)
    {t n : F.obj X ⟶ F.obj X} (ht : t ∈ homDeg (F.obj X) (F.obj X) (-1))
    (ht' : F.map p ≫ t ≫ F.map p = F.map p ≫ t) (hat : a ≫ t ≫ F.map p = a ≫ t)
    (htt : d _ _ t + t ≫ t = 0) (hn : F.map p ≫ n ≫ F.map p = F.map p ≫ n)
    (h : ∀ c ∈ homDeg (F.obj Z) (F.obj X) (-1), d _ _ c + c ≫ F.map p ≫ t = 0 →
      ∃ x ∈ homDeg Z X (-1), ∃ y ∈ homDeg (F.obj Z) (F.obj X) 0, d _ _ x + x ≫ p ≫ s = 0 ∧
        c = d _ _ y + y ≫ F.map p ≫ t + F.map x ≫ (𝟙 _ + F.map p ≫ n)) :
    ∃ x ∈ homDeg Z X (-1), ∃ y ∈ homDeg (F.obj Z) (F.obj X) 0, x ≫ p = x ∧ y ≫ F.map p = y ∧
      d _ _ x + x ≫ s = 0 ∧ d _ _ y + a ≫ t + y ≫ t = F.map x + F.map x ≫ n := by
  have hP : closedDegZero D (F.map p) := closedDegZero_map _ hp
  have hPP : F.map p ≫ F.map p = F.map p := by rw [← F.map_comp, hpp]
  obtain ⟨x, hx, y, hy, hdx, hdy⟩ := h (a ≫ t) (comp_mem_of_left ha.1 ht) (by
    rw [d_comp_of_left ha, Category.assoc, ← Category.assoc t, ← Category.assoc a, hat,
      Category.assoc, ← Preadditive.comp_add, htt, Limits.comp_zero])
  refine ⟨x ≫ p, comp_mem_of_right hx hp.1, -(y ≫ F.map p), neg_mem (comp_mem_of_right hy hP.1),
    by rw [Category.assoc, hpp], by rw [Preadditive.neg_comp, Category.assoc, hPP], ?_, ?_⟩
  · have h := congrArg (· ≫ p) hdx
    simp only [Preadditive.add_comp, Category.assoc, hs, Limits.zero_comp] at h
    rw [d_comp_of_right x hp, Category.assoc, h]
  · have h := congrArg (· ≫ F.map p) hdy
    simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, hat, ht', hn,
      Category.comp_id] at h
    rw [map_neg, d_comp_of_right y hP, F.map_comp, h]
    simp only [Preadditive.neg_comp, Category.assoc]
    abel

end Step

section Row

variable {X : Sums.{t} R C} {r : X.ι → ℕ} {s : X ⟶ X}
  {t n : (Sums.map F).obj X ⟶ (Sums.map F).obj X}

/-- The inclusion of a summand. -/
abbrev incl (X : Sums.{t} R C) (i : X.ι) : Sums.of (X.obj i) ⟶ X := restrict X X i (𝟙 X)

theorem closedDegZero_incl (i : X.ι) : closedDegZero (Sums.{t} R C) (incl X i) :=
  ⟨fun _ => one_mem i, Subtype.ext (funext fun _ => congrArg (fun f => f.1 i) (d_id X))⟩

theorem incl_comp {Y : Sums.{t} R C} (f : X ⟶ Y) (i : X.ι) (u : PUnit) :
    (incl X i ≫ f).1 u = f.1 i := one_mul f.1 i

theorem map_incl_comp {Y : Sums.{t} R D} (f : (Sums.map F).obj X ⟶ Y) (i : X.ι) (u : PUnit) :
    ((Sums.map F).map (incl X i) ≫ f).1 u = f.1 i := by
  refine (congrArg (mul f.1) ((rowMap_single F i _).trans ?_)).trans (one_mul f.1 i)
  exact congrArg (single (Sums.mapObj F X) i) (F.map_id (X.obj i))

variable (r s t n) in
/-- The rows `x` and `y` at `i` continue the twist `s` and its comparison `1 + n` with `t`. -/
def IsRow (i : X.ι) (x : Sums.of (X.obj i) ⟶ X)
    (y : (Sums.map F).obj (Sums.of (X.obj i)) ⟶ (Sums.map F).obj X) : Prop :=
  x ≫ cut X {j | r j < r i} = x ∧ y ≫ (Sums.map F).map (cut X {j | r j < r i}) = y ∧
    d _ _ x + x ≫ s = 0 ∧ d _ _ y + (Sums.map F).map (incl X i) ≫ t + y ≫ t =
      (Sums.map F).map x + (Sums.map F).map x ≫ n

variable {F} in
/-- What the equations for a row say of its entries. -/
theorem IsRow.entries {i : X.ι}
    (h : IsRow F r s t n i (incl X i ≫ s) ((Sums.map F).map (incl X i) ≫ n)) :
    (∀ k, r i ≤ r k → s.1 i k = 0 ∧ n.1 i k = 0) ∧ (d _ _ s + s ≫ s).1 i = 0 ∧
      (d _ _ n + t + n ≫ t - (Sums.map F).map s - (Sums.map F).map s ≫ n).1 i = 0 := by
  have hi := closedDegZero_incl i
  have hi' : closedDegZero _ ((Sums.map F).map (incl X i)) := closedDegZero_map _ hi
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  refine ⟨fun k hk => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [← incl_comp s i PUnit.unit, ← h₁]
    exact comp_cut_of_notMem _ _ (not_lt.2 hk)
  · rw [← map_incl_comp F n i PUnit.unit, ← h₂, map_cut]
    exact comp_cut_of_notMem _ _ (not_lt.2 hk)
  · rw [← incl_comp (d _ _ s + s ≫ s) i PUnit.unit, Preadditive.comp_add, ← d_comp_of_left hi,
      ← Category.assoc, h₃]
    rfl
  · rw [← map_incl_comp F _ i PUnit.unit]
    simp only [Preadditive.comp_add, Preadditive.comp_sub]
    simp only [Functor.map_comp, Category.assoc] at h₄
    rw [← d_comp_of_left hi', h₄, add_sub_cancel_left, sub_self]
    rfl

theorem exists_row (ht : t ∈ homDeg _ _ (-1)) (htt : d _ _ t + t ≫ t = 0)
    (htr : ∀ i j, r i ≤ r j → t.1 i j = 0) (hs : s ∈ homDeg _ _ (-1)) (hn : n ∈ homDeg _ _ 0)
    (i : X.ι)
    (h : ∀ j, r j < r i → (∀ k, r j ≤ r k → s.1 j k = 0 ∧ n.1 j k = 0) ∧ (d _ _ s + s ≫ s).1 j = 0 ∧
      (d _ _ n + t + n ≫ t - (Sums.map F).map s - (Sums.map F).map s ≫ n).1 j = 0)
    (hF : ∀ j, IsHomologyIso (d (X.obj i) (X.obj j)) (d (F.obj (X.obj i)) (F.obj (X.obj j)))
      (F.mapLinearMap R)) :
    ∃ x ∈ homDeg (Sums.of (X.obj i)) X (-1),
      ∃ y ∈ homDeg ((Sums.map F).obj (Sums.of (X.obj i))) ((Sums.map F).obj X) 0,
        IsRow F r s t n i x y := by
  let Φ := Sums.map.{t} F
  let S : Set X.ι := {j | r j < r i}
  let p := cut X S
  have hp : closedDegZero _ p := closedDegZero_cut S
  have hP : closedDegZero _ (Φ.map p) := closedDegZero_map _ hp
  have hS {j k} (hj : j ∈ S) (hk : k ∉ S) : r j ≤ r k := (lt_of_lt_of_le hj (not_lt.1 hk)).le
  have hs' : p ≫ s ≫ p = p ≫ s := cut_comp_comp_cut fun j hj k hk => ((h j hj).1 k (hS hj hk)).1
  have hn' : Φ.map p ≫ n ≫ Φ.map p = Φ.map p ≫ n := by
    rw [map_cut]
    exact cut_comp_comp_cut fun j hj k hk => ((h j hj).1 k (hS hj hk)).2
  have ht' : Φ.map p ≫ t ≫ Φ.map p = Φ.map p ≫ t := by
    rw [map_cut]
    exact cut_comp_comp_cut fun j hj k hk => htr j k (hS hj hk)
  refine exists_step Φ hp cut_comp_cut hs' (closedDegZero_map _ (closedDegZero_incl i)) ht
    ht' ?_ htt hn' fun c hc hdc => ?_
  · rw [map_cut, ← Category.assoc]
    exact comp_cut_eq fun u k hk => (congrArg (· k) (map_incl_comp F t i u)).trans
      (htr i k (not_lt.1 hk))
  · let X₁ : Twisted R (Sums.{t} R C) := ⟨X, p ≫ s, comp_mem_of_left hp.1 hs,
      maurerCartan_comp hp hs' (cut_comp_eq_zero fun j hj => (h j hj).2.1)⟩
    have hX₁ : X₁.HasRank r := fun j k hjk => cut_comp_apply_eq_zero fun hj => ((h j hj).1 k hjk).1
    have hu : Φ.map p ≫ t ∈ homDeg _ _ (-1) := comp_mem_of_left hP.1 ht
    have hu' := maurerCartan_comp hP ht' (by rw [htt, Limits.comp_zero])
    have hur (j k) (hjk : r j ≤ r k) : (Φ.map p ≫ t).1 j k = 0 := by
      rw [map_cut]
      exact cut_comp_apply_eq_zero fun _ => htr j k hjk
    have hnr (j k) (hjk : r j ≤ r k) : (Φ.map p ≫ n).1 j k = 0 := by
      rw [map_cut]
      exact cut_comp_apply_eq_zero fun hj => ((h j hj).1 k hjk).2
    have hG : closedDegZero _ (X := image F X₁) (Y := ⟨Φ.obj X, Φ.map p ≫ t, hu, hu'⟩)
        (𝟙 (Φ.obj X) + Φ.map p ≫ n) := by
      have h₀ : 𝟙 (Φ.obj X) + Φ.map p ≫ n ∈ homDeg _ _ 0 :=
        add_mem (id_mem _) (comp_mem_of_left hP.1 hn)
      refine ⟨h₀, (diff_apply (X := image F X₁) (Y := ⟨Φ.obj X, Φ.map p ≫ t, hu, hu'⟩) h₀).trans ?_⟩
      rw [Int.negOnePow_zero, one_smul]
      have hs'' : Φ.map p ≫ Φ.map s ≫ Φ.map p = Φ.map p ≫ Φ.map s := by
        rw [← Φ.map_comp, ← Φ.map_comp, hs', Φ.map_comp]
      have h₁ := diff_comp_eq_zero (t := t) hP hs'' hn' (by
        rw [map_cut]
        exact cut_comp_eq_zero fun j hj => (h j hj).2.2)
      rwa [← Φ.map_comp] at h₁
    have key := isHomologyIso_comp F hX₁ hur hnr hG hF
    let Y₁ : Twisted R (Sums.{t} R D) := ⟨Φ.obj X, Φ.map p ≫ t, hu, hu'⟩
    let Z := Sums.of.{t} (R := R) (X.obj i)
    obtain ⟨x, hx, y, hy, hdx, hdy⟩ := GComplex.exists_of_isHomologyIso
      (M := GComplex.hom (of R (X.obj i)) X₁) (N := GComplex.hom (of R (F.obj (X.obj i))) Y₁) key
      (fun hx => comp_mem_of_right (IsDGFunctor.map_mem (F := Φ) hx) hG.1) (zero_mem _) hc
      (map_zero _) (by
        rw [map_zero, add_zero]
        exact (diff_ofObj (Φ.obj Z) Y₁ c).trans hdc)
    refine ⟨x, hx, y, hy, ?_, ?_⟩
    · rw [zero_add] at hdx
      exact (diff_ofObj Z X₁ x).symm.trans hdx
    · exact hdy.trans (congrArg (· + _) (diff_ofObj (Φ.obj Z) Y₁ y))

/-- The equations for a row do not change with the rows of larger or equal rank. -/
theorem IsRow.congr {i : X.ι} {x : Sums.of (X.obj i) ⟶ X}
    {y : (Sums.map F).obj (Sums.of (X.obj i)) ⟶ (Sums.map F).obj X}
    (h : IsRow F r s t n i x y) {s' : X ⟶ X}
    {n' : (Sums.map F).obj X ⟶ (Sums.map F).obj X}
    (h' : ∀ j, r j < r i → s.1 j = s'.1 j ∧ n.1 j = n'.1 j) : IsRow F r s' t n' i x y := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  have hs : cut X {j | r j < r i} ≫ s = cut X {j | r j < r i} ≫ s' :=
    cut_comp_congr fun j hj => (h' j hj).1
  have hn : (Sums.map F).map (cut X {j | r j < r i}) ≫ n =
      (Sums.map F).map (cut X {j | r j < r i}) ≫ n' := by
    rw [map_cut]
    exact cut_comp_congr fun j hj => (h' j hj).2
  have e : x ≫ s = x ≫ s' := by rw [← h₁, Category.assoc, hs, Category.assoc]
  have e' : (Sums.map F).map x ≫ n = (Sums.map F).map x ≫ n' := by
    rw [← h₁, Functor.map_comp, Category.assoc, hn, Category.assoc]
  exact ⟨h₁, h₂, e ▸ h₃, e' ▸ h₄⟩

theorem exists_twist (ht : t ∈ homDeg _ _ (-1)) (htt : d _ _ t + t ≫ t = 0)
    (htr : ∀ i j, r i ≤ r j → t.1 i j = 0)
    (hF : ∀ i j, IsHomologyIso (d (X.obj i) (X.obj j)) (d (F.obj (X.obj i)) (F.obj (X.obj j)))
      (F.mapLinearMap R)) :
    ∃ s ∈ homDeg X X (-1), ∃ n ∈ homDeg ((Sums.map F).obj X) ((Sums.map F).obj X) 0,
      (∀ i k, r i ≤ r k → s.1 i k = 0 ∧ n.1 i k = 0) ∧ d _ _ s + s ≫ s = 0 ∧
        d _ _ n + t + n ≫ t = (Sums.map F).map s + (Sums.map F).map s ≫ n := by
  let A (i : X.ι) := homDeg (Sums.of (X.obj i)) X (-1) ×
    homDeg ((Sums.map F).obj (Sums.of (X.obj i))) ((Sums.map F).obj X) 0
  let s (z : ∀ i, A i) : X ⟶ X := ⟨fun i => (z i).1.1.1 PUnit.unit, matDeg_le_bounded (-1)
    fun i => (z i).1.2 PUnit.unit⟩
  let n (z : ∀ i, A i) : (Sums.map F).obj X ⟶ (Sums.map F).obj X :=
    ⟨fun i => (z i).2.1.1 PUnit.unit, matDeg_le_bounded 0 fun i => (z i).2.2 PUnit.unit⟩
  have hs (z i) : incl X i ≫ s z = (z i).1.1 := Subtype.ext (funext fun u => incl_comp (s z) i u)
  have hn (z i) : (Sums.map F).map (incl X i) ≫ n z = (z i).2.1 :=
    Subtype.ext (funext fun u => map_incl_comp F (n z) i u)
  obtain ⟨z, hz⟩ := exists_forall_of_rank (A := A) r
    (E := fun i z => IsRow F r (s z) t (n z) i (z i).1.1 (z i).2.1) (fun {i z z'} h hi hz => by
      rw [← hi]
      exact hz.congr F fun j hj => ⟨congrArg (fun a => a.1.1.1 PUnit.unit) (h j hj),
        congrArg (fun a => a.2.1.1 PUnit.unit) (h j hj)⟩) fun i z h => by
    obtain ⟨x, hx, y, hy, hxy⟩ := exists_row F ht htt htr (s := s z) (n := n z)
      (fun i => (z i).1.2 PUnit.unit) (fun i => (z i).2.2 PUnit.unit) i
      (fun j hj => IsRow.entries (by rw [hs, hn]; exact h j hj)) (hF i)
    classical
    have hz (j) (hj : r j < r i) : Function.update z i (⟨x, hx⟩, ⟨y, hy⟩) j = z j :=
      Function.update_of_ne (by rintro rfl; exact lt_irrefl _ hj) _ _
    refine ⟨_, hz, ?_⟩
    rw [Function.update_self]
    exact hxy.congr F fun j hj => ⟨congrArg (fun a => a.1.1.1 PUnit.unit) (hz j hj).symm,
      congrArg (fun a => a.2.1.1 PUnit.unit) (hz j hj).symm⟩
  have h (i) := IsRow.entries (F := F) (r := r) (s := s z) (t := t) (n := n z) (i := i)
    (by rw [hs, hn]; exact hz i)
  refine ⟨s z, fun i => (z i).1.2 PUnit.unit, n z, fun i => (z i).2.2 PUnit.unit, fun i => (h i).1,
    Subtype.ext (funext fun i => (h i).2.1), ?_⟩
  rw [← sub_eq_zero, ← sub_sub]
  exact Subtype.ext (funext fun i => (h i).2.2)

end Row

section Inverse

variable {X : Sums.{t} R C} {r : X.ι → ℕ}

/-- A triangular matrix with identities on the diagonal has a right inverse of this kind. -/
theorem exists_comp_eq_id {n : X ⟶ X} (hr : ∀ i k, r i ≤ r k → n.1 i k = 0)
    (hn : n ∈ homDeg X X 0) : ∃ m ∈ homDeg X X 0, (∀ i k, r i ≤ r k → m.1 i k = 0) ∧
      (𝟙 X + n) ≫ (𝟙 X + m) = 𝟙 X := by
  let A (i : X.ι) := homDeg (Sums.of (X.obj i)) X 0
  let m (z : ∀ i, A i) : X ⟶ X := ⟨fun i => (z i).1.1 PUnit.unit, matDeg_le_bounded 0
    fun i => (z i).2 PUnit.unit⟩
  have hm (z i) : incl X i ≫ m z = (z i).1 := Subtype.ext (funext fun u => incl_comp (m z) i u)
  have hcut (i) : (incl X i ≫ n) ≫ cut X {j | r j < r i} = incl X i ≫ n :=
    comp_cut_eq fun u k hk => (congrArg (· k) (incl_comp n i u)).trans (hr i k (not_lt.1 hk))
  have congr {i z z'} (h : ∀ j, r j < r i → z j = z' j) :
      (incl X i ≫ n) ≫ m z = (incl X i ≫ n) ≫ m z' := by
    have e : cut X {j | r j < r i} ≫ m z = cut X {j | r j < r i} ≫ m z' :=
      cut_comp_congr fun j hj => congrArg (fun a : A j => a.1.1 PUnit.unit) (h j hj)
    rw [← hcut]
    simp only [Category.assoc, e]
  have entries {z i} (h : (z i).1 ≫ cut X {j | r j < r i} = (z i).1) (k) (hk : r i ≤ r k) :
      (m z).1 i k = 0 := by
    rw [← incl_comp (m z) i PUnit.unit, hm, ← h]
    exact comp_cut_of_notMem _ _ (not_lt.2 hk)
  obtain ⟨z, hz⟩ := exists_forall_of_rank (A := fun i => A i) r (E := fun i (z : ∀ i, A i) =>
    (z i).1 ≫ cut X {j | r j < r i} = (z i).1 ∧ (z i).1 + incl X i ≫ n + (incl X i ≫ n) ≫ m z = 0)
    (fun {i z z'} h hi hz => by
      rw [← hi, ← congr h]
      exact hz) fun i z h => by
    classical
    let y : A i := ⟨-(incl X i ≫ n + (incl X i ≫ n) ≫ m z),
      neg_mem (add_mem (comp_mem_of_left (closedDegZero_incl i).1 hn)
        (comp_mem_of_left (comp_mem_of_left (closedDegZero_incl i).1 hn)
          fun j => (z j).2 PUnit.unit))⟩
    have hz (j) (hj : r j < r i) : Function.update z i y j = z j :=
      Function.update_of_ne (by rintro rfl; exact lt_irrefl _ hj) _ _
    refine ⟨_, hz, ?_⟩
    rw [Function.update_self, congr hz]
    refine ⟨?_, ?_⟩
    · have e : cut X {j | r j < r i} ≫ m z ≫ cut X {j | r j < r i} =
          cut X {j | r j < r i} ≫ m z := cut_comp_comp_cut fun j hj k hk =>
        entries (h j hj).1 k (lt_of_lt_of_le hj (not_lt.1 hk)).le
      have e' : ((incl X i ≫ n) ≫ m z) ≫ cut X {j | r j < r i} = (incl X i ≫ n) ≫ m z := by
        rw [← hcut]
        simp only [Category.assoc, e]
      simp only [y, Preadditive.neg_comp, Preadditive.add_comp, hcut, e']
    · simp only [y]
      abel
  refine ⟨m z, fun i => (z i).2 PUnit.unit, fun i => entries (hz i).1, ?_⟩
  have h : m z + n + n ≫ m z = 0 := Subtype.ext (funext fun i => by
    have h := (hz i).2
    rw [← hm, Category.assoc, ← Preadditive.comp_add, ← Preadditive.comp_add] at h
    rw [← incl_comp _ i PUnit.unit, h]
    rfl)
  rw [Preadditive.add_comp, Preadditive.comp_add, Preadditive.comp_add, Category.comp_id,
    Category.comp_id, Category.id_comp, add_assoc, ← add_assoc (m z), h, add_zero]

end Inverse

theorem isIso_id_add {X : Sums.{t} R C} {r : X.ι → ℕ} {n : X ⟶ X}
    (hr : ∀ i k, r i ≤ r k → n.1 i k = 0) (hn : n ∈ homDeg X X 0) : IsIso (𝟙 X + n) := by
  obtain ⟨m, hm, hmr, h⟩ := exists_comp_eq_id hr hn
  obtain ⟨m', -, -, h'⟩ := exists_comp_eq_id hmr hm
  have e : 𝟙 X + n = 𝟙 X + m' := (Category.comp_id _).symm.trans ((congrArg (_ ≫ ·) h'.symm).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans (Category.id_comp _))))
  exact ⟨𝟙 X + m, h, by rw [e, h']⟩

/-- **Twisted complexes lift along quasi-isomorphisms.** Let `F` be a quasi-isomorphism on complexes
of morphisms. Then a twisted direct sum of objects in the image of `F` is isomorphic to the image of
a twisted direct sum. -/
theorem exists_iso_image (hF : ∀ X Y : C, IsHomologyIso (d X Y) (d (F.obj X) (F.obj Y))
    (F.mapLinearMap R)) {Y : Twisted R (Sums.{t} R D)} {r : Y.obj.ι → ℕ} (hY : Y.HasRank r)
    (h : ∀ i, Y.obj.obj i ∈ Set.range F.obj) : ∃ X : Twisted R (Sums.{t} R C),
      (∃ r, X.HasRank r) ∧ ∃ e : image F X ≅ Y, closedDegZero _ e.hom := by
  let Φ := Sums.map.{t} F
  obtain ⟨Y, t, ht, htt⟩ := Y
  obtain ⟨X, rfl⟩ : ∃ X, Y = Φ.obj X := ⟨⟨Y.ι, fun i => (h i).choose⟩,
    congrArg (Sums.mk Y.ι) (funext fun i => (h i).choose_spec.symm)⟩
  obtain ⟨s, hs, n, hn, hr, hss, hsn⟩ := exists_twist F ht htt hY fun i j => hF _ _
  have := isIso_id_add (X := Φ.obj X) (fun i k hk => (hr i k hk).2) hn
  let e := asIso (𝟙 (Φ.obj X) + n)
  have he : e.hom ∈ homDeg (Φ.obj X) (Φ.obj X) 0 := add_mem (id_mem _) hn
  let X' : Twisted R (Sums.{t} R C) := ⟨X, s, hs, hss⟩
  refine ⟨X', ⟨r, fun i k hk => (hr i k hk).1⟩, ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩, he,
    (diff_apply (X := image F X') (Y := ⟨Φ.obj X, t, ht, htt⟩) he).trans ?_⟩
  rw [Int.negOnePow_zero, one_smul]
  show d _ _ (𝟙 (Φ.obj X) + n) + (𝟙 (Φ.obj X) + n) ≫ t - Φ.map s ≫ (𝟙 (Φ.obj X) + n) = 0
  rw [map_add, d_id, zero_add, Preadditive.add_comp, Preadditive.comp_add, Category.id_comp,
    Category.comp_id, ← add_assoc, hsn, sub_self]

end Twisted

end CategoryTheory
