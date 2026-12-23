import Canon.AlgebraicTopology.Orbispace.Basic
import Mathlib.Data.ZMod.Defs

universe u v

open CategoryTheory Limits Simplicial Opposite SSet

noncomputable section

namespace OrbispaceExample

namespace GroupoidNerve

variable {C : Type u} [Groupoid.{v} C]

/-- The arrows out of the vertex `0` of a simplex of the nerve of a groupoid. -/
def groupoidPot {n : ℕ} (x : ComposableArrows C n) (k : Fin (n + 1)) : x.obj 0 ⟶ x.obj k :=
  x.map (homOfLE (Fin.zero_le k))

/-- The arrow `k → l` of a simplex of the nerve of a groupoid, for any `k`, `l`. -/
def groupoidRel {n : ℕ} (x : ComposableArrows C n) (k l : Fin (n + 1)) : x.obj k ⟶ x.obj l :=
  inv (groupoidPot x k) ≫ groupoidPot x l

/-- An arrow `k ≤ l` of a simplex is `groupoidRel k l`. -/
theorem map_eq_groupoidRel {n : ℕ} (x : ComposableArrows C n) {k l : Fin (n + 1)} (h : k ≤ l) :
    x.map (homOfLE h) = groupoidRel x k l := by
  have e : groupoidPot x l = groupoidPot x k ≫ x.map (homOfLE h) := by
    rw [groupoidPot, groupoidPot, ← Functor.map_comp]; rfl
  simp [groupoidRel, e]

/-- Simplices of the nerve of a groupoid agree if all their arrows `k → l` do. -/
theorem ext_groupoidRel {n : ℕ} {x y : ComposableArrows C n}
    (h : ∀ k l, Arrow.mk (groupoidRel x k l) = Arrow.mk (groupoidRel y k l)) : x = y := by
  refine CategoryTheory.Functor.ext (fun k => congrArg Comma.left (h k k)) fun k l f => ?_
  obtain ⟨_, _, e⟩ := (Arrow.mk_eq_mk_iff _ _).1 (h k l)
  rw [show f = homOfLE (leOfHom f) from rfl, map_eq_groupoidRel, map_eq_groupoidRel, e]

/-- The arrows of a face `δ_j x` are arrows of `x`. -/
theorem groupoidRel_δ {n : ℕ} (x : (nerve C) _⦋n + 1⦌) (j : Fin (n + 2))
    (k l : Fin (n + 1)) :
    Arrow.mk (groupoidRel ((nerve C).δ j x) k l) =
      Arrow.mk (groupoidRel x (j.succAbove k) (j.succAbove l)) := by
  have hp (m : Fin (n + 1)) : groupoidPot ((nerve C).δ j x) m =
      groupoidRel x (j.succAbove 0) (j.succAbove m) :=
    map_eq_groupoidRel x ((Fin.strictMono_succAbove j).monotone (Fin.zero_le m))
  have e : groupoidRel ((nerve C).δ j x) k l = inv (groupoidRel x (j.succAbove 0) (j.succAbove k))
      ≫ groupoidRel x (j.succAbove 0) (j.succAbove l) := by
    show inv (groupoidPot ((nerve C).δ j x) k) ≫ groupoidPot ((nerve C).δ j x) l = _
    rw [hp, hp]
    rfl
  rw [e]
  exact congrArg Arrow.mk (by simp [groupoidRel] : inv (groupoidRel x (j.succAbove 0)
    (j.succAbove k)) ≫ groupoidRel x (j.succAbove 0) (j.succAbove l) = groupoidRel x _ _)

/-- `Arrow.mk (f⁻¹ ≫ g)` depends only on `Arrow.mk f` and `Arrow.mk g`. -/
theorem arrow_mk_inv_comp {R A B R' A' B' : C} (f : R ⟶ A) (g : R ⟶ B) (f' : R' ⟶ A')
    (g' : R' ⟶ B') (hf : Arrow.mk f = Arrow.mk f') (hg : Arrow.mk g = Arrow.mk g') :
    Arrow.mk (inv f ≫ g) = Arrow.mk (inv f' ≫ g') := by
  obtain ⟨rfl, rfl, e⟩ := (Arrow.mk_eq_mk_iff f f').1 hf
  obtain ⟨_, rfl, e'⟩ := (Arrow.mk_eq_mk_iff g g').1 hg
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at e e'
  subst e e'
  rfl

/-- Two faces `j < k` of a horn share the vertices outside `{j, k}`. -/
theorem exists_common {n : ℕ} {j k : Fin (n + 3)} (hjk : j < k) {u' u'' : Fin (n + 2)}
    (h : j.succAbove u' = k.succAbove u'') :
    ∃ a : Fin (n + 1), (k.pred (Fin.ne_zero_of_lt hjk)).succAbove a = u' ∧
      (j.castPred (Fin.ne_last_of_lt hjk)).succAbove a = u'' := by
  have hJK : j.castPred (Fin.ne_last_of_lt hjk) ≤ k.pred (Fin.ne_zero_of_lt hjk) := by
    rw [Fin.le_def]; simp only [Fin.coe_castPred, Fin.val_pred]
    have := Fin.lt_def.mp hjk; omega
  have key (a : Fin (n + 1)) := congrArg (fun f => f.toOrderHom a)
    (SimplexCategory.δ_comp_δ hJK)
  have hne : u' ≠ k.pred (Fin.ne_zero_of_lt hjk) := by
    rintro rfl
    rw [Fin.succAbove_pred_of_lt _ _ hjk] at h
    exact Fin.succAbove_ne k u'' h.symm
  obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hne
  refine ⟨a, ha, Fin.succAbove_right_injective (p := k) ?_⟩
  have := key a
  simp only [Fin.succ_pred, Fin.castSucc_castPred] at this
  change k.succAbove ((j.castPred _).succAbove a) = j.succAbove ((k.pred _).succAbove a)
    at this
  rw [this, ha, h]

/-- In `Fin (n + 3)` any two elements miss a third. -/
theorem exists_ne_ne {n : ℕ} (a b : Fin (n + 3)) : ∃ j, j ≠ a ∧ j ≠ b := by
  by_contra h
  push Not at h
  have h0 := h ⟨0, by omega⟩
  have h1 := h ⟨1, by omega⟩
  have h2 := h ⟨2, by omega⟩
  simp only [ne_eq, Fin.ext_iff] at h0 h1 h2
  omega

/-- The preimage of `u ≠ j` under `δ_j`. -/
def preIdx {n : ℕ} {j u : Fin (n + 3)} (h : u ≠ j) : Fin (n + 2) :=
  (Fin.exists_succAbove_eq h).choose

/-- `δ_j` carries `preIdx h` to `u`. -/
theorem succAbove_preIdx {n : ℕ} {j u : Fin (n + 3)} (h : u ≠ j) : j.succAbove (preIdx h) = u :=
  (Fin.exists_succAbove_eq h).choose_spec

/-- A face `j ∉ {i, v}`. -/
def hornFace {n : ℕ} (i v : Fin (n + 3)) : Fin (n + 3) := (exists_ne_ne i v).choose

/-- `hornFace i v` is neither `i` nor `v`. -/
theorem hornFace_ne {n : ℕ} (i v : Fin (n + 3)) : hornFace i v ≠ i ∧ hornFace i v ≠ v :=
  (exists_ne_ne i v).choose_spec

variable {n : ℕ} {i : Fin (n + 3)} {x : ∀ j : Fin (n + 3), j ≠ i → (nerve C) _⦋n + 1⦌}

/-- Compatible faces of a horn agree on the arrows they share. -/
theorem groupoidRel_faces_eq
    (hx : ∀ (j k : Fin (n + 3)) (hj : j ≠ i) (hk : k ≠ i) (hjk : j < k),
      (nerve C).δ (k.pred (Fin.ne_zero_of_lt hjk)) (x j hj) =
        (nerve C).δ (j.castPred (Fin.ne_last_of_lt hjk)) (x k hk))
    {j k : Fin (n + 3)} (hj : j ≠ i) (hk : k ≠ i) {u' v' u'' v'' : Fin (n + 2)}
    (hu : j.succAbove u' = k.succAbove u'') (hv : j.succAbove v' = k.succAbove v'') :
    Arrow.mk (groupoidRel (x j hj) u' v') = Arrow.mk (groupoidRel (x k hk) u'' v'') := by
  have main : ∀ {j k : Fin (n + 3)} (hj : j ≠ i) (hk : k ≠ i) (hjk : j < k)
      {u' v' u'' v'' : Fin (n + 2)}, j.succAbove u' = k.succAbove u'' →
      j.succAbove v' = k.succAbove v'' →
        Arrow.mk (groupoidRel (x j hj) u' v') = Arrow.mk (groupoidRel (x k hk) u'' v'') := by
    intro j k hj hk hjk u' v' u'' v'' hu hv
    obtain ⟨a, ha₁, ha₂⟩ := exists_common hjk hu
    obtain ⟨b, hb₁, hb₂⟩ := exists_common hjk hv
    have := congrArg (fun z => Arrow.mk (groupoidRel z a b)) (hx j k hj hk hjk)
    rw [groupoidRel_δ, groupoidRel_δ, ha₁, ha₂, hb₁, hb₂] at this
    exact this
  rcases lt_trichotomy j k with h | rfl | h
  · exact main hj hk h hu hv
  · rw [Fin.succAbove_right_injective hu, Fin.succAbove_right_injective hv]
  · exact (main hk hj h hu.symm hv.symm).symm

/-- The arrow `i → v` of the horn, read in the face `hornFace i v`. -/
def hornArrow (x : ∀ j : Fin (n + 3), j ≠ i → (nerve C) _⦋n + 1⦌) (v : Fin (n + 3)) :
    Arrow C :=
  Arrow.mk (groupoidRel (x (hornFace i v) (hornFace_ne i v).1)
    (preIdx (hornFace_ne i v).1.symm) (preIdx (hornFace_ne i v).2.symm))

/-- The arrow `i → v` of a face through `i` and `v` is `hornArrow x v`. -/
theorem hornArrow_eq
    (hx : ∀ (j k : Fin (n + 3)) (hj : j ≠ i) (hk : k ≠ i) (hjk : j < k),
      (nerve C).δ (k.pred (Fin.ne_zero_of_lt hjk)) (x j hj) =
        (nerve C).δ (j.castPred (Fin.ne_last_of_lt hjk)) (x k hk))
    {j : Fin (n + 3)} (hj : j ≠ i) (a : Fin (n + 2)) :
    Arrow.mk (groupoidRel (x j hj) (preIdx hj.symm) a) = hornArrow x (j.succAbove a) :=
  groupoidRel_faces_eq hx hj _ ((succAbove_preIdx _).trans (succAbove_preIdx _).symm)
    (succAbove_preIdx _).symm

/-- All the arrows `hornArrow x v` start at the same object, the vertex `i`. -/
theorem hornArrow_left
    (hx : ∀ (j k : Fin (n + 3)) (hj : j ≠ i) (hk : k ≠ i) (hjk : j < k),
      (nerve C).δ (k.pred (Fin.ne_zero_of_lt hjk)) (x j hj) =
        (nerve C).δ (j.castPred (Fin.ne_last_of_lt hjk)) (x k hk))
    (v : Fin (n + 3)) : (hornArrow x i).left = (hornArrow x v).left := by
  have h := congrArg Comma.left (groupoidRel_faces_eq (u' := preIdx (hornFace_ne i i).1.symm)
    (v' := preIdx (hornFace_ne i i).1.symm) (u'' := preIdx (hornFace_ne i v).1.symm)
    (v'' := preIdx (hornFace_ne i v).1.symm) hx (hornFace_ne i i).1 (hornFace_ne i v).1
    ((succAbove_preIdx _).trans (succAbove_preIdx _).symm)
    ((succAbove_preIdx _).trans (succAbove_preIdx _).symm))
  exact h

/-- The arrow `i → v` of the horn out of one fixed object. -/
def hornPot
    (hx : ∀ (j k : Fin (n + 3)) (hj : j ≠ i) (hk : k ≠ i) (hjk : j < k),
      (nerve C).δ (k.pred (Fin.ne_zero_of_lt hjk)) (x j hj) =
        (nerve C).δ (j.castPred (Fin.ne_last_of_lt hjk)) (x k hk))
    (v : Fin (n + 3)) : (hornArrow x i).left ⟶ (hornArrow x v).right :=
  eqToHom (hornArrow_left hx v) ≫ (hornArrow x v).hom

/-- The filler of a horn in the nerve of a groupoid: `u → v` is `p_u⁻¹ ≫ p_v`. -/
def hornFiller
    (hx : ∀ (j k : Fin (n + 3)) (hj : j ≠ i) (hk : k ≠ i) (hjk : j < k),
      (nerve C).δ (k.pred (Fin.ne_zero_of_lt hjk)) (x j hj) =
        (nerve C).δ (j.castPred (Fin.ne_last_of_lt hjk)) (x k hk)) :
    ComposableArrows C (n + 2) where
  obj v := (hornArrow x v).right
  map {u v} _ := inv (hornPot hx u) ≫ hornPot hx v
  map_id _ := by simp
  map_comp _ _ := by simp

/-- The arrow `a → b` of the filler is `p_a⁻¹ ≫ p_b`. -/
theorem groupoidRel_hornFiller
    (hx : ∀ (j k : Fin (n + 3)) (hj : j ≠ i) (hk : k ≠ i) (hjk : j < k),
      (nerve C).δ (k.pred (Fin.ne_zero_of_lt hjk)) (x j hj) =
        (nerve C).δ (j.castPred (Fin.ne_last_of_lt hjk)) (x k hk)) (a b : Fin (n + 3)) :
    groupoidRel (hornFiller hx) a b = inv (hornPot hx a) ≫ hornPot hx b := by
  simp [groupoidRel, groupoidPot, hornFiller]

/-- The filler restricts to the given faces of the horn. -/
theorem δ_hornFiller
    (hx : ∀ (j k : Fin (n + 3)) (hj : j ≠ i) (hk : k ≠ i) (hjk : j < k),
      (nerve C).δ (k.pred (Fin.ne_zero_of_lt hjk)) (x j hj) =
        (nerve C).δ (j.castPred (Fin.ne_last_of_lt hjk)) (x k hk))
    (j : Fin (n + 3)) (hj : j ≠ i) : (nerve C).δ j (hornFiller hx) = x j hj := by
  refine ext_groupoidRel fun k l => ?_
  have hpot (a : Fin (n + 2)) : Arrow.mk (hornPot hx (j.succAbove a)) =
      Arrow.mk (groupoidRel (x j hj) (preIdx hj.symm) a) := by
    rw [hornPot, Arrow.arrow_mk_eqToHom_comp, Arrow.mk_eq, hornArrow_eq hx hj a]
  have hrel : groupoidRel (x j hj) k l = inv (groupoidRel (x j hj) (preIdx hj.symm) k) ≫
      groupoidRel (x j hj) (preIdx hj.symm) l := by
    simp [groupoidRel]
  refine (groupoidRel_δ (hornFiller hx) j k l).trans ?_
  rw [groupoidRel_hornFiller, hrel]
  exact arrow_mk_inv_comp _ _ _ _ (hpot k) (hpot l)

end GroupoidNerve

open GroupoidNerve in
/-- The nerve of a groupoid is a Kan complex: every horn `Λ[n, i] ⟶ N(C)` extends to `Δ[n]`.
For `n ≥ 2` the filler sends `u → v` to `p_u⁻¹ ≫ p_v`, where `p_v` is the arrow `i → v` of the
horn; for `n = 1` it is an identity arrow. -/
theorem kanComplex_nerve_groupoid (C : Type u) [Groupoid.{v} C] : KanComplex (nerve C) := by
  rw [SSet.KanComplex.iff]
  intro n i f hf
  rcases n with _ | n
  · obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin 2, j₀ ≠ i :=
      ⟨i.rev, by fin_cases i <;> decide⟩
    refine ⟨SSet.yonedaEquiv.symm
      (ComposableArrows.mk₁ (𝟙 ((SSet.yonedaEquiv (f j₀ hj₀)).obj 0))), fun j hj => ?_⟩
    apply SSet.yonedaEquiv.injective
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp]
    erw [Equiv.apply_symm_apply]
    have hj : j = j₀ := by fin_cases i <;> fin_cases j <;> fin_cases j₀ <;> simp_all
    subst hj
    refine ComposableArrows.ext₀ ?_
    fin_cases j <;> rfl
  · refine ⟨SSet.yonedaEquiv.symm (hornFiller (C := C) (i := i)
      (x := fun j hj => SSet.yonedaEquiv (f j hj)) fun j k hj hk hjk => ?_), fun j hj => ?_⟩
    · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← SSet.stdSimplex.yonedaEquiv_δ_comp]
      exact congrArg _ (hf j k hj hk hjk)
    · apply SSet.yonedaEquiv.injective
      rw [SSet.stdSimplex.yonedaEquiv_δ_comp]
      erw [Equiv.apply_symm_apply]
      exact δ_hornFiller _ j hj

/-- The classifying space `BG = N(SingleObj G)` of a group `G` is a Kan complex. -/
instance kanComplex_nerve_singleObj (G : Type u) [Group G] :
    KanComplex (nerve (SingleObj G)) :=
  kanComplex_nerve_groupoid _

/-- `B(ℤ/2) = N(SingleObj ℤ/2)` as a Kan complex, an object of the simplicial category whose
coherent nerve is `S`. -/
def kanBZ2 : ObjectProperty.FullSubcategory fun Y : SSet.{0} => KanComplex Y :=
  ⟨nerve (SingleObj (Multiplicative (ZMod 2))), inferInstance⟩

/-- `B(ℤ/2)` is a finite abelian classifying space, for the group `ℤ/2`, with the identity maps
as the two homotopy inverses. -/
theorem isFiniteAbelianClassifyingSpace_kanBZ2 : IsFiniteAbelianClassifyingSpace kanBZ2.obj :=
  ⟨kanBZ2.property, CommGrpCat.of (Multiplicative (ZMod 2)), inferInstance, 𝟙 _, 𝟙 _,
    ⟨RelativeMorphism.Homotopy.ofEq (congrArg _ (Category.comp_id _))⟩,
    ⟨RelativeMorphism.Homotopy.ofEq (congrArg _ (Category.comp_id _))⟩⟩

/-- The vertex `B(ℤ/2)` of the ∞-category `T` of classifying spaces of finite abelian groups:
the vertex of `S` at the Kan complex `B(ℤ/2)`, which lies in the full subcomplex `T`.
Catalogue: ht-def-the-infinity-category-t-of-classifying-spaces-of-finite-abel. -/
def vertexBZ2 : (finiteAbelianClassifyingSpaces.{0} : SSet) _⦋0⦌ :=
  ⟨kanComplexNerve.vertexOf kanBZ2, fun f => by
    obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
    rw [op_id, Functor.map_id_apply]
    exact isFiniteAbelianClassifyingSpace_kanBZ2⟩

/-- The Kan complex at the vertex `B(ℤ/2)` of `T` is `N(SingleObj ℤ/2)`.
Catalogue: ht-def-the-infinity-category-t-of-classifying-spaces-of-finite-abel. -/
theorem vertexBZ2_obj :
    (EnrichedFunctor.obj vertexBZ2.1 ⟨⟨0⟩⟩).obj = nerve (SingleObj (Multiplicative (ZMod 2))) :=
  rfl

/-- `B(ℤ/2)` has two distinct 1-simplices, the arrows `1` and the generator of `ℤ/2`. -/
theorem nerve_zmod_two_one_simplex_ne :
    (ComposableArrows.mk₁ (X₀ := SingleObj.star (Multiplicative (ZMod 2)))
      (X₁ := SingleObj.star _) (1 : Multiplicative (ZMod 2)) :
        (nerve (SingleObj (Multiplicative (ZMod 2)))) _⦋1⦌) ≠
      ComposableArrows.mk₁ (X₀ := SingleObj.star (Multiplicative (ZMod 2)))
        (X₁ := SingleObj.star _) (Multiplicative.ofAdd (1 : ZMod 2)) := by
  intro h
  have h' := congrArg (fun F : ComposableArrows (SingleObj (Multiplicative (ZMod 2))) 1 =>
    (F.hom : Multiplicative (ZMod 2))) h
  change (1 : Multiplicative (ZMod 2)) = Multiplicative.ofAdd 1 at h'
  exact absurd h' (by decide)

/-- The vertex `B(ℤ/2)` of `T` is not the vertex
`finiteAbelianClassifyingSpaces.point` (`Δ[0]`); this is inequality of vertices, not
non-equivalence: were the two vertices equal, so would be their Kan complexes, but the point
has one 1-simplex and `B(ℤ/2)` has two.
Catalogue: ht-def-the-infinity-category-t-of-classifying-spaces-of-finite-abel. -/
theorem vertexBZ2_ne_point : vertexBZ2 ≠ finiteAbelianClassifyingSpaces.point.{0} := by
  intro h
  have hK : nerve (SingleObj (Multiplicative (ZMod 2))) = (Δ[0] : SSet.{0}) :=
    congrArg (fun v : (finiteAbelianClassifyingSpaces.{0} : SSet) _⦋0⦌ =>
      (EnrichedFunctor.obj v.1 ⟨⟨0⟩⟩).obj) h
  have hsub : ∀ a b : (Δ[0] : SSet.{0}) _⦋1⦌, a = b := fun a b =>
    SSet.yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)
  apply nerve_zmod_two_one_simplex_ne
  revert hsub
  rw [← hK]
  exact fun hsub => hsub _ _

end OrbispaceExample
