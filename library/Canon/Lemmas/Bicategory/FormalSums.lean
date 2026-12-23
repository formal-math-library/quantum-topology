/-
The bicategory of formal direct sums of 1-morphisms of a locally preadditive bicategory.
-/
import Canon.Lemmas.Bicategory.Hcomp

/-!
# Formal direct sums of 1-morphisms

Let `B` be a locally preadditive bicategory.  The bicategory `FormalSums B` has the objects of
`B`; its 1-morphisms from `a` to `b` are the formal finite direct sums of 1-morphisms of `B`,
the objects of `Mat_ (a ⟶ b)`, and its 2-morphisms are the matrices of 2-morphisms of `B`.  The
composite of two formal direct sums is the formal direct sum, indexed by the pairs, of the
composites of the summands; the identity 1-morphism is the formal direct sum with the one
summand `𝟙 a`.  Whiskering, the associativity and the unit constraints are the matrices of
those of `B`.

* `matCompMap_id`, `matCompMap_exchange`, `matAssocMap_pentagon`, `matAssocMap_triangle`: the
  laws of a bicategory for the operations `matComp`, `matCompMap`, `matAssocMap`,
  `matLeftUnitMap` and `matRightUnitMap` on formal direct sums.
* `FormalSums B`, `FormalSums.bicategory`: the bicategory of formal direct sums;
  `FormalSums.locallyPreadditive`: its horizontal composition is additive in each variable.
-/

namespace CategoryTheory.Bicategory

open Bicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]

section Termwise

variable {a b c d e : B}

/-- An associator under a horizontal composite moves past a horizontal composite of three
2-morphisms. -/
theorem hcomp₂_assoc₄_left {f f' f'' : a ⟶ b} {g g' g'' : b ⟶ c} {h h' h'' : c ⟶ d}
    {k k' k'' : d ⟶ e} (A : (f ≫ g) ≫ h ⟶ (f' ≫ g') ≫ h') (κ : k ⟶ k') (η' : f' ⟶ f'')
    (θ' : g' ⟶ g'') (ι' : h' ⟶ h'') (κ' : k' ⟶ k'') :
    hcomp₂B (A ≫ (α_ f' g' h').hom) κ ≫
        hcomp₂B (hcomp₂B η' (hcomp₂B θ' ι')) κ' ≫ (α_ f'' (g'' ≫ h'') k'').hom =
      hcomp₂B A κ ≫ hcomp₂B (hcomp₂B (hcomp₂B η' θ') ι') κ' ≫
        (α_ f'' g'' h'').hom ▷ k'' ≫ (α_ f'' (g'' ≫ h'') k'').hom := by
  simp only [hcomp₂B, comp_whiskerRight, comp_whiskerLeft, whiskerLeft_comp, Category.assoc,
    pentagon_assoc, whiskerRight_comp, whisker_assoc, Iso.inv_hom_id_assoc,
    whiskerLeft_inv_hom_assoc, Iso.inv_hom_id, Category.comp_id, pentagon_inv_assoc, pentagon_inv,
    pentagon_inv_hom_hom_hom_inv]

/-- The pentagon identity of `B`, with a horizontal composite of four 2-morphisms moved
across it. -/
theorem hcomp₂_pentagon {f f' f'' : a ⟶ b} {g g' g'' : b ⟶ c} {h h' h'' : c ⟶ d}
    {k k' k'' : d ⟶ e} (X : ((f ≫ g) ≫ h) ≫ k ⟶ ((f' ≫ g') ≫ h') ≫ k') (η' : f' ⟶ f'')
    (θ' : g' ⟶ g'') (ι' : h' ⟶ h'') (κ' : k' ⟶ k'') :
    X ≫ (α_ f' g' h').hom ▷ k' ≫ (α_ f' (g' ≫ h') k').hom ≫
        hcomp₂B η' (hcomp₂B (hcomp₂B θ' ι') κ' ≫ (α_ g'' h'' k'').hom) =
      X ≫ hcomp₂B (hcomp₂B (hcomp₂B η' θ') ι') κ' ≫
        (α_ (f'' ≫ g'') h'' k'').hom ≫ (α_ f'' g'' (h'' ≫ k'')).hom := by
  simp only [hcomp₂B, whiskerRight_comp, comp_whiskerRight, Category.assoc, whisker_assoc,
    comp_whiskerLeft, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id, whiskerLeft_comp,
    Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc, pentagon_inv]

/-- An associator moves past a horizontal composite of two horizontal composites. -/
theorem hcomp₂_assoc₄_pairs {f f' f'' : a ⟶ b} {g g' g'' : b ⟶ c} {h h' h'' : c ⟶ d}
    {k k' k'' : d ⟶ e} (X : ((f ≫ g) ≫ h) ≫ k ⟶ ((f' ≫ g') ≫ h') ≫ k') (η' : f' ⟶ f'')
    (θ' : g' ⟶ g'') (ι' : h' ⟶ h'') (κ' : k' ⟶ k'') :
    X ≫ (α_ (f' ≫ g') h' k').hom ≫
        hcomp₂B (hcomp₂B η' θ') (hcomp₂B ι' κ') ≫ (α_ f'' g'' (h'' ≫ k'')).hom =
      X ≫ hcomp₂B (hcomp₂B (hcomp₂B η' θ') ι') κ' ≫
        (α_ (f'' ≫ g'') h'' k'').hom ≫ (α_ f'' g'' (h'' ≫ k'')).hom := by
  simp only [hcomp₂B, whiskerRight_comp, comp_whiskerRight, whisker_assoc, Category.assoc,
    pentagon_inv_inv_hom_hom_inv, whiskerLeft_comp, comp_whiskerLeft, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id, Iso.hom_inv_id_assoc, pentagon_inv]

/-- The triangle identity of `B`, with horizontal composites of 2-morphisms moved across
it. -/
theorem hcomp₂_triangle {f f' f'' : a ⟶ b} {g g' g'' : b ⟶ c} (η : f ⟶ f') (η' : f' ⟶ f'')
    (θ : g ⟶ g') (θ' : g' ⟶ g'') :
    (hcomp₂B (hcomp₂B η (𝟙 (𝟙 b))) θ ≫ (α_ f' (𝟙 b) g').hom) ≫
        hcomp₂B η' ((λ_ g').hom ≫ θ') =
      hcomp₂B ((ρ_ f).hom ≫ η ≫ η') (θ ≫ θ') := by
  simp only [hcomp₂B, whiskerRight_id, whiskerLeft_id, Category.comp_id, comp_whiskerRight,
    comp_whiskerLeft, id_whiskerLeft, whiskerLeft_comp, Category.assoc,
    triangle_assoc_comp_left_inv, triangle_assoc, inv_hom_whiskerRight_assoc,
    triangle_assoc_comp_right_inv, whiskerRight_comp, triangle_assoc_comp_right_assoc,
    whiskerLeft_inv_hom_assoc]
  rw [whisker_exchange_assoc]

end Termwise

section Sums

variable [∀ a b : B, Preadditive (a ⟶ b)] [LocallyPreadditive B] {a b c d e : B}

/-- A horizontal composite of four sums of composites is the sum of the composites of the
horizontal composites. -/
theorem hcomp₂_sum₄ {ι κ μ ν : Type*} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]
    {f f'' : a ⟶ b} {f' : ι → (a ⟶ b)} {g g'' : b ⟶ c} {g' : κ → (b ⟶ c)}
    {h h'' : c ⟶ d} {h' : μ → (c ⟶ d)} {k k'' : d ⟶ e} {k' : ν → (d ⟶ e)}
    (x : ∀ i, f ⟶ f' i) (x' : ∀ i, f' i ⟶ f'') (y : ∀ j, g ⟶ g' j) (y' : ∀ j, g' j ⟶ g'')
    (z : ∀ m, h ⟶ h' m) (z' : ∀ m, h' m ⟶ h'') (t : ∀ l, k ⟶ k' l) (t' : ∀ l, k' l ⟶ k'') :
    hcomp₂B (hcomp₂B (hcomp₂B (∑ i, x i ≫ x' i) (∑ j, y j ≫ y' j)) (∑ m, z m ≫ z' m))
        (∑ l, t l ≫ t' l) =
      ∑ i, ∑ j, ∑ m, ∑ l, hcomp₂B (hcomp₂B (hcomp₂B (x i) (y j)) (z m)) (t l) ≫
        hcomp₂B (hcomp₂B (hcomp₂B (x' i) (y' j)) (z' m)) (t' l) := by
  rw [hcomp₂_sum₃_left, hcomp₂_sum_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hcomp₂_sum_left]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hcomp₂_sum_left]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hcomp₂_sum_right]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hcomp₂_comp]

end Sums

section Index

variable {ι κ μ ν : Type*} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] {A : Type*}
  [AddCommMonoid A]

/-- A sum over the indices of `M ((N K) L)`, as an iterated sum. -/
theorem sum_prod₄_inner (F : (ι × (κ × μ)) × ν → A) :
    ∑ z, F z = ∑ i, ∑ j, ∑ m, ∑ l, F ((i, (j, m)), l) := by
  simp only [Fintype.sum_prod_type]

/-- A sum over the indices of `M ((N K) L)`, bracketed from the right, as an iterated sum. -/
theorem sum_prod₄_right (F : ι × ((κ × μ) × ν) → A) :
    ∑ z, F z = ∑ i, ∑ j, ∑ m, ∑ l, F (i, ((j, m), l)) := by
  simp only [Fintype.sum_prod_type]

/-- A sum over the indices of `(M N) (K L)`, as an iterated sum. -/
theorem sum_prod₄_pairs (F : (ι × κ) × (μ × ν) → A) :
    ∑ z, F z = ∑ i, ∑ j, ∑ m, ∑ l, F ((i, j), (m, l)) := by
  simp only [Fintype.sum_prod_type]

end Index

section MatLaws

variable [∀ a b : B, Preadditive (a ⟶ b)] [LocallyPreadditive B] {a b c d e : B}

/-- The horizontal composite of two identity matrices is the identity matrix. -/
theorem matCompMap_id (M : Mat_ (a ⟶ b)) (N : Mat_ (b ⟶ c)) :
    matCompMap (𝟙 M) (𝟙 N) = 𝟙 (matComp M N) := by
  classical
  ext ⟨i, j⟩ ⟨i', j'⟩
  show hcomp₂B ((𝟙 M : M ⟶ M) i i') ((𝟙 N : N ⟶ N) j j') =
    (𝟙 (matComp M N) : matComp M N ⟶ matComp M N) (i, j) (i', j')
  by_cases hi : i = i'
  · subst hi
    by_cases hj : j = j'
    · subst hj
      rw [Mat_.id_apply_self, Mat_.id_apply_self, Mat_.id_apply_self, hcomp₂_idB]
    · have h2 : ((i, j) : (matComp M N).ι) ≠ (i, j') := fun h => hj (Prod.ext_iff.1 h).2
      rw [Mat_.id_apply_of_ne _ _ _ hj, hcomp₂_zero_right, Mat_.id_apply_of_ne _ _ _ h2]
  · have h2 : ((i, j) : (matComp M N).ι) ≠ (i', j') := fun h => hi (Prod.ext_iff.1 h).1
    rw [Mat_.id_apply_of_ne _ _ _ hi, hcomp₂_zero_left, Mat_.id_apply_of_ne _ _ _ h2]

variable (M M' : Mat_ (a ⟶ b)) (N N' : Mat_ (b ⟶ c)) (K K' : Mat_ (c ⟶ d))

/-- The associator of formal direct sums followed by its inverse is the identity. -/
theorem matAssocMap_id_comp_matAssocInvMap_id :
    matAssocMap (𝟙 M) (𝟙 N) (𝟙 K) ≫ matAssocInvMap (𝟙 M) (𝟙 N) (𝟙 K) = 𝟙 _ := by
  rw [matAssocMap_matAssocInvMap, Category.id_comp, Category.id_comp, Category.id_comp,
    matCompMap_id, matCompMap_id]

/-- The inverse of the associator of formal direct sums followed by the associator is the
identity. -/
theorem matAssocInvMap_id_comp_matAssocMap_id :
    matAssocInvMap (𝟙 M) (𝟙 N) (𝟙 K) ≫ matAssocMap (𝟙 M) (𝟙 N) (𝟙 K) = 𝟙 _ := by
  rw [matAssocInvMap_matAssocMap, Category.id_comp, Category.id_comp, Category.id_comp,
    matCompMap_id, matCompMap_id]

/-- The left unitor of a formal direct sum followed by its inverse is the identity. -/
theorem matLeftUnitMap_id_comp_matLeftUnitInvMap_id (N : Mat_ (a ⟶ b)) :
    matLeftUnitMap (𝟙 N) ≫ matLeftUnitInvMap (𝟙 N) = 𝟙 _ := by
  rw [matLeftUnitMap_matLeftUnitInvMap, Category.id_comp, matCompMap_id]

omit [LocallyPreadditive B] in
/-- The inverse of the left unitor of a formal direct sum followed by the left unitor is the
identity. -/
theorem matLeftUnitInvMap_id_comp_matLeftUnitMap_id (N : Mat_ (a ⟶ b)) :
    matLeftUnitInvMap (𝟙 N) ≫ matLeftUnitMap (𝟙 N) = 𝟙 N := by
  rw [matLeftUnitInvMap_matLeftUnitMap, Category.id_comp]

/-- The right unitor of a formal direct sum followed by its inverse is the identity. -/
theorem matRightUnitMap_id_comp_matRightUnitInvMap_id (M : Mat_ (a ⟶ b)) :
    matRightUnitMap (𝟙 M) ≫ matRightUnitInvMap (𝟙 M) = 𝟙 _ := by
  rw [matRightUnitMap_matRightUnitInvMap, Category.id_comp, matCompMap_id]

omit [LocallyPreadditive B] in
/-- The inverse of the right unitor of a formal direct sum followed by the right unitor is the
identity. -/
theorem matRightUnitInvMap_id_comp_matRightUnitMap_id (M : Mat_ (a ⟶ b)) :
    matRightUnitInvMap (𝟙 M) ≫ matRightUnitMap (𝟙 M) = 𝟙 M := by
  rw [matRightUnitInvMap_matRightUnitMap, Category.id_comp]

/-- Whiskering matrices on the left preserves composition. -/
theorem matCompMap_id_comp {N'' : Mat_ (b ⟶ c)} (ψ : N ⟶ N') (ψ' : N' ⟶ N'') :
    matCompMap (𝟙 M) (ψ ≫ ψ') = matCompMap (𝟙 M) ψ ≫ matCompMap (𝟙 M) ψ' := by
  rw [← matCompMap_comp, Category.id_comp]

/-- Whiskering matrices on the right preserves composition. -/
theorem matCompMap_comp_id {M'' : Mat_ (a ⟶ b)} (φ : M ⟶ M') (φ' : M' ⟶ M'') :
    matCompMap (φ ≫ φ') (𝟙 N) = matCompMap φ (𝟙 N) ≫ matCompMap φ' (𝟙 N) := by
  rw [← matCompMap_comp, Category.id_comp]

/-- Whiskering a matrix on the left by the identity 1-morphism. -/
theorem matCompMap_matOne_id {N N' : Mat_ (a ⟶ b)} (ψ : N ⟶ N') :
    matCompMap (𝟙 (matOne a)) ψ = matLeftUnitMap (𝟙 N) ≫ ψ ≫ matLeftUnitInvMap (𝟙 N') := by
  rw [comp_matLeftUnitInvMap, matLeftUnitMap_matLeftUnitInvMap, Category.comp_id,
    Category.id_comp]

/-- Whiskering a matrix on the right by the identity 1-morphism. -/
theorem matCompMap_id_matOne {M M' : Mat_ (a ⟶ b)} (φ : M ⟶ M') :
    matCompMap φ (𝟙 (matOne b)) = matRightUnitMap (𝟙 M) ≫ φ ≫ matRightUnitInvMap (𝟙 M') := by
  rw [comp_matRightUnitInvMap, matRightUnitMap_matRightUnitInvMap, Category.comp_id,
    Category.id_comp]

/-- Whiskering a matrix on the left by a composite of formal direct sums. -/
theorem matCompMap_id_matComp (χ : K ⟶ K') :
    matCompMap (𝟙 (matComp M N)) χ =
      matAssocMap (𝟙 M) (𝟙 N) (𝟙 K) ≫ matCompMap (𝟙 M) (matCompMap (𝟙 N) χ) ≫
        matAssocInvMap (𝟙 M) (𝟙 N) (𝟙 K') := by
  rw [← Category.assoc, matAssocMap_matCompMap, matAssocMap_matAssocInvMap]
  simp only [Category.id_comp, Category.comp_id]
  rw [matCompMap_id]

/-- Whiskering a matrix on the right by a composite of formal direct sums. -/
theorem matCompMap_matComp_id (φ : M ⟶ M') :
    matCompMap φ (𝟙 (matComp N K)) =
      matAssocInvMap (𝟙 M) (𝟙 N) (𝟙 K) ≫ matCompMap (matCompMap φ (𝟙 N)) (𝟙 K) ≫
        matAssocMap (𝟙 M') (𝟙 N) (𝟙 K) := by
  rw [← Category.assoc, matAssocInvMap_matCompMap, matAssocInvMap_matAssocMap]
  simp only [Category.id_comp, Category.comp_id]
  rw [matCompMap_id]

/-- Whiskering a matrix on the left and then on the right. -/
theorem matCompMap_matCompMap_id (ψ : N ⟶ N') :
    matCompMap (matCompMap (𝟙 M) ψ) (𝟙 K) =
      matAssocMap (𝟙 M) (𝟙 N) (𝟙 K) ≫ matCompMap (𝟙 M) (matCompMap ψ (𝟙 K)) ≫
        matAssocInvMap (𝟙 M) (𝟙 N') (𝟙 K) := by
  rw [← Category.assoc, matAssocMap_matCompMap, matAssocMap_matAssocInvMap]
  simp only [Category.id_comp, Category.comp_id]

/-- The two whiskerings of matrices commute. -/
theorem matCompMap_exchange (φ : M ⟶ M') (ψ : N ⟶ N') :
    matCompMap (𝟙 M) ψ ≫ matCompMap φ (𝟙 N') = matCompMap φ (𝟙 N) ≫ matCompMap (𝟙 M') ψ := by
  rw [← matCompMap_comp, ← matCompMap_comp]
  simp only [Category.id_comp, Category.comp_id]

end MatLaws

section Coherence

variable [∀ a b : B, Preadditive (a ⟶ b)] [LocallyPreadditive B] {a b c d e : B}
  {M M' M'' : Mat_ (a ⟶ b)} {N N' N'' : Mat_ (b ⟶ c)} {K K' K'' : Mat_ (c ⟶ d)}
  {L L' L'' : Mat_ (d ⟶ e)}

/-- The matrix `matCompMap (matCompMap (matCompMap f g) h) k` followed by the associators
that move the brackets to `M ((N K) L)`. -/
def matAssocInnerMap (f : M ⟶ M') (g : N ⟶ N') (h : K ⟶ K') (k : L ⟶ L') :
    matComp (matComp (matComp M N) K) L ⟶ matComp M' (matComp (matComp N' K') L') :=
  fun x y => hcomp₂B (hcomp₂B (hcomp₂B (f x.1.1.1 y.1) (g x.1.1.2 y.2.1.1)) (h x.1.2 y.2.1.2))
    (k x.2 y.2.2) ≫ (α_ _ _ _).hom ▷ _ ≫ (α_ _ _ _).hom

/-- The matrix `matCompMap (matCompMap (matCompMap f g) h) k` followed by the associators
that move the brackets to `M (N (K L))`. -/
def matPentMap (f : M ⟶ M') (g : N ⟶ N') (h : K ⟶ K') (k : L ⟶ L') :
    matComp (matComp (matComp M N) K) L ⟶ matComp M' (matComp N' (matComp K' L')) :=
  fun x y => hcomp₂B (hcomp₂B (hcomp₂B (f x.1.1.1 y.1) (g x.1.1.2 y.2.1)) (h x.1.2 y.2.2.1))
    (k x.2 y.2.2.2) ≫ (α_ _ _ _).hom ≫ (α_ _ _ _).hom

/-- The two associators on the short side of the pentagon compose to `matPentMap`. -/
theorem matAssocMap_matAssocMap_pairs (f : M ⟶ M') (g : N ⟶ N') (h : K ⟶ K') (k : L ⟶ L')
    (f' : M' ⟶ M'') (g' : N' ⟶ N'') (h' : K' ⟶ K'') (k' : L' ⟶ L'') :
    matAssocMap (matCompMap f g) h k ≫ matAssocMap f' g' (matCompMap h' k') =
      matPentMap (f ≫ f') (g ≫ g') (h ≫ h') (k ≫ k') := by
  ext x y
  show ∑ z : (M'.ι × N'.ι) × (K'.ι × L'.ι),
      (hcomp₂B (hcomp₂B (hcomp₂B (f x.1.1.1 z.1.1) (g x.1.1.2 z.1.2)) (h x.1.2 z.2.1))
        (k x.2 z.2.2) ≫ (α_ _ _ _).hom) ≫
      (hcomp₂B (hcomp₂B (f' z.1.1 y.1) (g' z.1.2 y.2.1))
        (hcomp₂B (h' z.2.1 y.2.2.1) (k' z.2.2 y.2.2.2)) ≫ (α_ _ _ _).hom) =
    hcomp₂B (hcomp₂B (hcomp₂B (∑ i, f x.1.1.1 i ≫ f' i y.1) (∑ j, g x.1.1.2 j ≫ g' j y.2.1))
      (∑ m, h x.1.2 m ≫ h' m y.2.2.1)) (∑ l, k x.2 l ≫ k' l y.2.2.2) ≫
      (α_ _ _ _).hom ≫ (α_ _ _ _).hom
  rw [hcomp₂_sum₄, sum_prod₄_pairs]
  simp only [Preadditive.sum_comp, Category.assoc]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ =>
      hcomp₂_assoc₄_pairs _ _ _ _ _

/-- The first two associators on the long side of the pentagon compose to
`matAssocInnerMap`. -/
theorem matCompMap_matAssocMap_inner (f : M ⟶ M') (g : N ⟶ N') (h : K ⟶ K') (k : L ⟶ L')
    (f' : M' ⟶ M'') (g' : N' ⟶ N'') (h' : K' ⟶ K'') (k' : L' ⟶ L'') :
    matCompMap (matAssocMap f g h) k ≫ matAssocMap f' (matCompMap g' h') k' =
      matAssocInnerMap (f ≫ f') (g ≫ g') (h ≫ h') (k ≫ k') := by
  ext x y
  show ∑ z : (M'.ι × (N'.ι × K'.ι)) × L'.ι,
      hcomp₂B (hcomp₂B (hcomp₂B (f x.1.1.1 z.1.1) (g x.1.1.2 z.1.2.1)) (h x.1.2 z.1.2.2) ≫
        (α_ _ _ _).hom) (k x.2 z.2) ≫
      (hcomp₂B (hcomp₂B (f' z.1.1 y.1) (hcomp₂B (g' z.1.2.1 y.2.1.1) (h' z.1.2.2 y.2.1.2)))
        (k' z.2 y.2.2) ≫ (α_ _ _ _).hom) =
    hcomp₂B (hcomp₂B (hcomp₂B (∑ i, f x.1.1.1 i ≫ f' i y.1) (∑ j, g x.1.1.2 j ≫ g' j y.2.1.1))
      (∑ m, h x.1.2 m ≫ h' m y.2.1.2)) (∑ l, k x.2 l ≫ k' l y.2.2) ≫
      (α_ _ _ _).hom ▷ _ ≫ (α_ _ _ _).hom
  rw [hcomp₂_sum₄, sum_prod₄_inner]
  simp only [Preadditive.sum_comp, Category.assoc]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ =>
      hcomp₂_assoc₄_left _ _ _ _ _ _

/-- The third associator on the long side of the pentagon takes `matAssocInnerMap` to
`matPentMap`. -/
theorem matAssocInnerMap_matCompMap (f : M ⟶ M') (g : N ⟶ N') (h : K ⟶ K') (k : L ⟶ L')
    (f' : M' ⟶ M'') (g' : N' ⟶ N'') (h' : K' ⟶ K'') (k' : L' ⟶ L'') :
    matAssocInnerMap f g h k ≫ matCompMap f' (matAssocMap g' h' k') =
      matPentMap (f ≫ f') (g ≫ g') (h ≫ h') (k ≫ k') := by
  ext x y
  show ∑ z : M'.ι × ((N'.ι × K'.ι) × L'.ι),
      (hcomp₂B (hcomp₂B (hcomp₂B (f x.1.1.1 z.1) (g x.1.1.2 z.2.1.1)) (h x.1.2 z.2.1.2))
        (k x.2 z.2.2) ≫ (α_ _ _ _).hom ▷ _ ≫ (α_ _ _ _).hom) ≫
      hcomp₂B (f' z.1 y.1) (hcomp₂B (hcomp₂B (g' z.2.1.1 y.2.1) (h' z.2.1.2 y.2.2.1))
        (k' z.2.2 y.2.2.2) ≫ (α_ _ _ _).hom) =
    hcomp₂B (hcomp₂B (hcomp₂B (∑ i, f x.1.1.1 i ≫ f' i y.1) (∑ j, g x.1.1.2 j ≫ g' j y.2.1))
      (∑ m, h x.1.2 m ≫ h' m y.2.2.1)) (∑ l, k x.2 l ≫ k' l y.2.2.2) ≫
      (α_ _ _ _).hom ≫ (α_ _ _ _).hom
  rw [hcomp₂_sum₄, sum_prod₄_right]
  simp only [Preadditive.sum_comp, Category.assoc]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ =>
      hcomp₂_pentagon _ _ _ _ _

/-- The pentagon identity for the associators of formal direct sums. -/
theorem matAssocMap_pentagon (F : Mat_ (a ⟶ b)) (G : Mat_ (b ⟶ c)) (H : Mat_ (c ⟶ d))
    (K : Mat_ (d ⟶ e)) :
    matCompMap (matAssocMap (𝟙 F) (𝟙 G) (𝟙 H)) (𝟙 K) ≫
        matAssocMap (𝟙 F) (𝟙 (matComp G H)) (𝟙 K) ≫
          matCompMap (𝟙 F) (matAssocMap (𝟙 G) (𝟙 H) (𝟙 K)) =
      matAssocMap (𝟙 (matComp F G)) (𝟙 H) (𝟙 K) ≫ matAssocMap (𝟙 F) (𝟙 G) (𝟙 (matComp H K)) := by
  rw [← matCompMap_id G H, ← matCompMap_id F G, ← matCompMap_id H K, ← Category.assoc,
    matCompMap_matAssocMap_inner, matAssocInnerMap_matCompMap, matAssocMap_matAssocMap_pairs]
  simp only [Category.comp_id]

/-- The triangle identity, for arbitrary matrices of 2-morphisms. -/
theorem matAssocMap_matCompMap_matLeftUnitMap (f : M ⟶ M') (g : N ⟶ N') (f' : M' ⟶ M'')
    (g' : N' ⟶ N'') :
    matAssocMap f (𝟙 (matOne b)) g ≫ matCompMap f' (matLeftUnitMap g') =
      matCompMap (matRightUnitMap (f ≫ f')) (g ≫ g') := by
  ext x y
  show ∑ z : M'.ι × ((matOne b).ι × N'.ι),
      (hcomp₂B (hcomp₂B (f x.1.1 z.1) ((𝟙 (matOne b) : matOne b ⟶ matOne b) x.1.2 z.2.1))
        (g x.2 z.2.2) ≫ (α_ _ _ _).hom) ≫
      hcomp₂B (f' z.1 y.1) ((λ_ _).hom ≫ g' z.2.2 y.2) =
    hcomp₂B ((ρ_ _).hom ≫ ∑ i, f x.1.1 i ≫ f' i y.1) (∑ j, g x.2 j ≫ g' j y.2)
  rw [Fintype.sum_prod_type, Preadditive.comp_sum, hcomp₂_sum_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_matOne_prod, hcomp₂_sum_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [matOne_id_apply]
  exact hcomp₂_triangle _ _ _ _

/-- The triangle identity for the associator and the unitors of formal direct sums. -/
theorem matAssocMap_triangle (F : Mat_ (a ⟶ b)) (G : Mat_ (b ⟶ c)) :
    matAssocMap (𝟙 F) (𝟙 (matOne b)) (𝟙 G) ≫ matCompMap (𝟙 F) (matLeftUnitMap (𝟙 G)) =
      matCompMap (matRightUnitMap (𝟙 F)) (𝟙 G) := by
  rw [matAssocMap_matCompMap_matLeftUnitMap, Category.comp_id, Category.comp_id]

end Coherence

/-- The objects of the bicategory of formal direct sums of 1-morphisms of `C`: a copy of the
type of objects of `C`. -/
def FormalSums (C : Type u) : Type u := C

namespace FormalSums

/-- The object of `FormalSums C` that stands for an object of `C`. -/
def of {C : Type u} (a : C) : FormalSums C := a

/-- The object of `C` that an object of `FormalSums C` stands for. -/
def as {C : Type u} (a : FormalSums C) : C := a

variable [∀ a b : B, Preadditive (a ⟶ b)] [LocallyPreadditive B]

variable (B) in
/-- The bicategory of formal direct sums of 1-morphisms of a locally preadditive bicategory
`B`.  Its objects are those of `B`; a 1-morphism from `a` to `b` is a formal finite direct sum
of 1-morphisms of `B`, an object of `Mat_ (a ⟶ b)`, and a 2-morphism is a matrix of 2-morphisms
of `B`, composed by the matrix product.  The identity 1-morphism is the formal direct sum with
the one summand `𝟙 a`; the composite of two formal direct sums is the formal direct sum,
indexed by the pairs of indices, of the composites of the summands.  Whiskering by a formal
direct sum is horizontal composition with its identity matrix, and the associativity and unit
constraints are the matrices of those of `B`. -/
@[reducible]
noncomputable def bicategory : Bicategory.{w, max 1 v} (FormalSums B) where
  Hom a b := Mat_ (a.as ⟶ b.as)
  id a := matOne a.as
  comp F G := matComp F G
  homCategory _ _ := inferInstance
  whiskerLeft F _ _ ψ := matCompMap (𝟙 F) ψ
  whiskerRight φ G := matCompMap φ (𝟙 G)
  associator F G H :=
    { hom := matAssocMap (𝟙 F) (𝟙 G) (𝟙 H)
      inv := matAssocInvMap (𝟙 F) (𝟙 G) (𝟙 H)
      hom_inv_id := matAssocMap_id_comp_matAssocInvMap_id F G H
      inv_hom_id := matAssocInvMap_id_comp_matAssocMap_id F G H }
  leftUnitor G :=
    { hom := matLeftUnitMap (𝟙 G)
      inv := matLeftUnitInvMap (𝟙 G)
      hom_inv_id := matLeftUnitMap_id_comp_matLeftUnitInvMap_id G
      inv_hom_id := matLeftUnitInvMap_id_comp_matLeftUnitMap_id G }
  rightUnitor F :=
    { hom := matRightUnitMap (𝟙 F)
      inv := matRightUnitInvMap (𝟙 F)
      hom_inv_id := matRightUnitMap_id_comp_matRightUnitInvMap_id F
      inv_hom_id := matRightUnitInvMap_id_comp_matRightUnitMap_id F }
  whiskerLeft_id F G := matCompMap_id F G
  whiskerLeft_comp F _ _ _ ψ ψ' := matCompMap_id_comp F _ _ ψ ψ'
  id_whiskerLeft ψ := matCompMap_matOne_id ψ
  comp_whiskerLeft F G _ _ χ := matCompMap_id_matComp F G _ _ χ
  id_whiskerRight F G := matCompMap_id F G
  comp_whiskerRight φ φ' G := matCompMap_comp_id _ _ G φ φ'
  whiskerRight_id φ := matCompMap_id_matOne φ
  whiskerRight_comp φ G H := matCompMap_matComp_id _ _ G H φ
  whisker_assoc F _ _ ψ H := matCompMap_matCompMap_id F _ _ H ψ
  whisker_exchange φ ψ := matCompMap_exchange _ _ _ _ φ ψ
  pentagon F G H K := matAssocMap_pentagon F G H K
  triangle F G := matAssocMap_triangle F G

/-- Horizontal composition of formal direct sums is additive in each variable. -/
theorem locallyPreadditive :
    @LocallyPreadditive (FormalSums B) (bicategory B) fun a b =>
      (inferInstance : Preadditive (Mat_ (a.as ⟶ b.as))) :=
  @LocallyPreadditive.mk (FormalSums B) (bicategory B)
    (fun a b => (inferInstance : Preadditive (Mat_ (a.as ⟶ b.as))))
    (fun F _ _ ψ ψ' => matCompMap_add_right (𝟙 F) ψ ψ')
    (fun φ φ' G => matCompMap_add_left φ φ' (𝟙 G))

end FormalSums

end CategoryTheory.Bicategory
