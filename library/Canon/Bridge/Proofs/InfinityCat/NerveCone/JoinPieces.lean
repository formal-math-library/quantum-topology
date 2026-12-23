import Canon.Bridge.Proofs.InfinityCat.SlimSlice.Basic
import Canon.Lemmas.InfinityCat.KanExtension.ColimitCriterion

/-!
# The chains of the join of a category with a simplex

For a chain `κ` of `K` on `a` and a map `y` to the join of `a` with `⦋n⦌` there is a chain of
`K ⋆ [n]`, and every chain is of this form or runs in `[n]`.  So a map out of a simplicial subset
of the nerve of `K ⋆ [n]` is the same as values on these chains that are natural in both
arguments, with values on the chains in `[n]` (compare Lurie, *Higher topos theory*,
Proposition 4.2.1.2).

## Main definitions and results

* `InfinityCat.NerveCone.chainOf`: the chain.
* `InfinityCat.NerveCone.exists_hom_of_pieces`: maps from values on the pieces.
* `InfinityCat.NerveCone.hom_ext_pieces`: maps are determined on the pieces.
-/

universe v u

open CategoryTheory SSet Simplicial Opposite
open Canon.RelativeJoin

noncomputable section

namespace InfinityCat.NerveCone

/-- The join of two linear orders is thin. -/
theorem subsingleton_hom_join_fin {m k : ℕ} (x y : Join (Fin m) (Fin k)) :
    Subsingleton (x ⟶ y) := by
  rcases x with i | i <;> rcases y with j | j
  · exact inferInstanceAs (Subsingleton (ULift (i ⟶ j)))
  · exact inferInstanceAs (Subsingleton PUnit)
  · exact ⟨fun f ↦ (Join.false_of_right_to_left f).elim⟩
  · exact inferInstanceAs (Subsingleton (ULift (i ⟶ j)))

variable {n : ℕ}

/-- A vertex of the join of `a` with `⦋n⦌`, split into its two parts. -/
def splitObj (a : SimplexCategory) (k : Fin (a.len + n + 1 + 1)) :
    Join (Fin (a.len + 1)) (Fin (n + 1)) :=
  if h : (k : ℕ) < a.len + 1 then .left ⟨k, h⟩ else .right ⟨k - (a.len + 1), by omega⟩

/-- A vertex on the left splits to the left. -/
theorem splitObj_left (a : SimplexCategory) (i : Fin (a.len + 1)) :
    splitObj (n := n) a (left i) = .left i :=
  dif_pos i.isLt

/-- A vertex on the right splits to the right. -/
theorem splitObj_right (a : SimplexCategory) (j : Fin (n + 1)) :
    splitObj a (right j) = .right j := by
  rw [splitObj, dif_neg (by simp [right]; omega)]
  exact congrArg Join.right (Fin.ext (by simp [right]))

/-- The join of `a` with `⦋n⦌` as the join of the two orders. -/
def split (a : SimplexCategory) :
    Fin (a.len + n + 1 + 1) ⥤ Join (Fin (a.len + 1)) (Fin (n + 1)) where
  obj := splitObj a
  map {x y} f := Classical.choice (by
    obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := exists_left_or_right (m := a.len) (n := n) x <;>
      obtain ⟨j, rfl⟩ | ⟨j, rfl⟩ := exists_left_or_right (m := a.len) (n := n) y
    · rw [splitObj_left, splitObj_left]
      exact ⟨(Join.inclLeft _ _).map (homOfLE (leOfHom f : left i ≤ left j))⟩
    · rw [splitObj_left, splitObj_right]
      exact ⟨Join.edge _ _⟩
    · exact absurd (le_antisymm (leOfHom f) (left_le_right _ _)) (left_ne_right _ _).symm
    · rw [splitObj_right, splitObj_right]
      exact ⟨(Join.inclRight _ _).map (homOfLE (by
        have h := leOfHom f
        rw [Fin.le_def] at h ⊢
        simp only [right] at h
        omega))⟩)
  map_id _ := (subsingleton_hom_join_fin _ _).elim _ _
  map_comp _ _ := (subsingleton_hom_join_fin _ _).elim _ _

/-- Functors into the join of two linear orders are determined by their objects. -/
theorem functor_ext_fin {J : Type*} [Category J] {m k : ℕ} {A B : J ⥤ Join (Fin m) (Fin k)}
    (h : ∀ z, A.obj z = B.obj z) : A = B :=
  CategoryTheory.Functor.ext h fun _ _ _ ↦ (subsingleton_hom_join_fin _ _).elim _ _

variable {K : Type u} [Category.{v} K]

/-- The chain of a chain of `K` followed by `[n]`. -/
def joinChain {a : SimplexCategory} (κ : ComposableArrows K a.len) :
    ComposableArrows (Join K (Fin (n + 1))) (a.len + n + 1) :=
  split a ⋙ Join.mapPair κ (𝟭 (Fin (n + 1)))

/-- The joined chain on the left. -/
theorem joinChain_obj_left {a : SimplexCategory} (κ : ComposableArrows K a.len)
    (i : Fin (a.len + 1)) : (joinChain (n := n) κ).obj (left i) = .left (κ.obj i) :=
  congrArg (Join.mapPair κ (𝟭 (Fin (n + 1)))).obj (splitObj_left a i)

/-- The joined chain on the right. -/
theorem joinChain_obj_right {a : SimplexCategory} (κ : ComposableArrows K a.len)
    (j : Fin (n + 1)) : (joinChain κ).obj (right j) = .right j :=
  congrArg (Join.mapPair κ (𝟭 (Fin (n + 1)))).obj (splitObj_right a j)

/-- The joined chain on the left is the chain. -/
theorem leftIncl_joinChain {a : SimplexCategory} (κ : ComposableArrows K a.len) :
    (SimplexCategory.toCat.map (leftIncl n a)).toFunctor ⋙ joinChain κ =
      (κ ⋙ Join.inclLeft K (Fin (n + 1)) : ComposableArrows _ a.len) := by
  refine Eq.trans (congrArg (· ⋙ Join.mapPair κ (𝟭 (Fin (n + 1))))
    (functor_ext_fin (A := (SimplexCategory.toCat.map (leftIncl n a)).toFunctor ⋙ split a)
      (B := Join.inclLeft _ _) fun i ↦ splitObj_left a i)) ?_
  exact CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl

/-- The joined chain on the right is `[n]`. -/
theorem rightIncl_joinChain {a : SimplexCategory} (κ : ComposableArrows K a.len) :
    (SimplexCategory.toCat.map (rightIncl n a)).toFunctor ⋙ joinChain κ =
      (Join.inclRight K (Fin (n + 1)) : ComposableArrows _ n) := by
  refine Eq.trans (congrArg (· ⋙ Join.mapPair κ (𝟭 (Fin (n + 1))))
    (functor_ext_fin (A := (SimplexCategory.toCat.map (rightIncl n a)).toFunctor ⋙ split a)
      (B := Join.inclRight _ _) fun j ↦ splitObj_right a j)) ?_
  exact CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl

/-- The joined chain is natural in the chain. -/
theorem joinMap_joinChain {a b : SimplexCategory} (f : a ⟶ b) (κ : ComposableArrows K b.len) :
    (SimplexCategory.toCat.map (joinMap n f)).toFunctor ⋙ joinChain κ =
      (joinChain ((nerve K).map f.op κ) : ComposableArrows _ _) := by
  refine Eq.trans (congrArg (· ⋙ Join.mapPair κ (𝟭 (Fin (n + 1))))
    (functor_ext_fin (J := Fin (a.len + n + 1 + 1))
      (A := (SimplexCategory.toCat.map (joinMap n f)).toFunctor ⋙ split b)
      (B := split a ⋙ Join.mapPair (SimplexCategory.toCat.map f).toFunctor (𝟭 _)) fun x ↦ ?_)) ?_
  · change splitObj b (joinFun f x) = (Join.mapPair _ (𝟭 _)).obj (splitObj a x)
    obtain ⟨i, rfl⟩ | ⟨j, rfl⟩ := exists_left_or_right (m := a.len) (n := n) x
    · rw [joinFun_left, splitObj_left, splitObj_left]
      rfl
    · rw [joinFun_right, splitObj_right, splitObj_right]
      rfl
  · change split a ⋙ (Join.mapPair (SimplexCategory.toCat.map f).toFunctor (𝟭 (Fin (n + 1))) ⋙
      Join.mapPair κ (𝟭 (Fin (n + 1)))) =
        split a ⋙ Join.mapPair ((SimplexCategory.toCat.map f).toFunctor ⋙ κ) (𝟭 (Fin (n + 1)))
    congr 1
    refine CategoryTheory.Functor.hext ?_ ?_
    · rintro (i | j) <;> rfl
    · rintro (i | i) (j | j) g
      exacts [HEq.rfl, HEq.rfl, (Join.false_of_right_to_left g).elim, HEq.rfl]

/-- The joined chain is natural in `[n]`. -/
theorem joinMapRight_joinChain {a : SimplexCategory} {m : ℕ}
    (θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌) (κ : ComposableArrows K a.len) :
    (SimplexCategory.toCat.map (joinMapRight a θ)).toFunctor ⋙ joinChain κ =
      joinChain κ ⋙ Join.mapPair (𝟭 K) (SimplexCategory.toCat.map θ).toFunctor := by
  refine Eq.trans (congrArg (· ⋙ Join.mapPair κ (𝟭 (Fin (n + 1))))
    (functor_ext_fin (J := Fin (a.len + m + 1 + 1))
      (A := (SimplexCategory.toCat.map (joinMapRight a θ)).toFunctor ⋙ split a)
      (B := split a ⋙ Join.mapPair (𝟭 _) (SimplexCategory.toCat.map θ).toFunctor) fun x ↦ ?_)) ?_
  · change splitObj a ((joinMapRight a θ).toOrderHom x) = (Join.mapPair (𝟭 _) _).obj (splitObj a x)
    obtain ⟨i, rfl⟩ | ⟨j, rfl⟩ := exists_left_or_right (m := a.len) (n := m) x
    · rw [joinMapRight_left, splitObj_left, splitObj_left]
      rfl
    · rw [joinMapRight_right, splitObj_right, splitObj_right]
      rfl
  · change split a ⋙ (Join.mapPair (𝟭 _) (SimplexCategory.toCat.map θ).toFunctor ⋙
      Join.mapPair κ (𝟭 (Fin (n + 1)))) =
        split a ⋙ (Join.mapPair κ (𝟭 (Fin (m + 1))) ⋙
          Join.mapPair (𝟭 K) (SimplexCategory.toCat.map θ).toFunctor)
    congr 1
    refine CategoryTheory.Functor.hext ?_ ?_
    · rintro (i | j) <;> rfl
    · rintro (i | i) (j | j) g
      exacts [HEq.rfl, HEq.rfl, (Join.false_of_right_to_left g).elim, HEq.rfl]

/-- The chain of a chain of `K` and a map to the join with `⦋n⦌`. -/
abbrev chainOf {a b : SimplexCategory} (κ : (nerve K).obj (op a)) (y : b ⟶ joinObj n a) :
    (nerve (Join K (Fin (n + 1)))).obj (op b) :=
  (nerve (Join K (Fin (n + 1)))).map y.op (joinChain κ)

/-- The chain of a map to `⦋n⦌`. -/
abbrev rightOf {b : SimplexCategory} (θ : b ⟶ ⦋n⦌) : (nerve (Join K (Fin (n + 1)))).obj (op b) :=
  (nerve (Join K (Fin (n + 1)))).map θ.op
    (Join.inclRight K (Fin (n + 1)) : ComposableArrows _ n)

/-- Restricting the chain of a pair restricts the map. -/
theorem map_chainOf {a b c : SimplexCategory} (κ : (nerve K).obj (op a)) (y : b ⟶ joinObj n a)
    (g : c ⟶ b) :
    (nerve (Join K (Fin (n + 1)))).map g.op (chainOf κ y) = chainOf κ (g ≫ y) :=
  ((nerve (Join K (Fin (n + 1)))).map_comp_apply y.op g.op _).symm

/-- Restricting the chain of a map restricts the map. -/
theorem map_rightOf {b c : SimplexCategory} (θ : b ⟶ ⦋n⦌) (g : c ⟶ b) :
    (nerve (Join K (Fin (n + 1)))).map g.op (rightOf (K := K) θ) = rightOf (g ≫ θ) :=
  ((nerve (Join K (Fin (n + 1)))).map_comp_apply θ.op g.op _).symm

/-- The chain of a pair is natural in the chain of `K`. -/
theorem chainOf_map {a a' b : SimplexCategory} (f : a ⟶ a') (κ : (nerve K).obj (op a'))
    (y : b ⟶ joinObj n a) :
    chainOf ((nerve K).map f.op κ) y = chainOf κ (y ≫ joinMap n f) :=
  (congrArg ((nerve (Join K (Fin (n + 1)))).map y.op) (joinMap_joinChain f κ).symm).trans
    (map_chainOf κ (joinMap n f) y)

/-- The chain of a pair on the right is that of its map. -/
theorem chainOf_rightIncl {a b : SimplexCategory} (κ : (nerve K).obj (op a)) (θ : b ⟶ ⦋n⦌) :
    chainOf κ (θ ≫ rightIncl n a) = rightOf θ :=
  (map_chainOf κ (rightIncl n a) θ).symm.trans
    (congrArg ((nerve (Join K (Fin (n + 1)))).map θ.op) (rightIncl_joinChain κ))

/-- The chain of a pair in the left part. -/
theorem chainOf_leftIncl {a b : SimplexCategory} (κ : (nerve K).obj (op a)) (w : b ⟶ a) :
    chainOf κ (w ≫ leftIncl n a) =
      (nerveMap (Join.inclLeft K (Fin (n + 1)))).app _ ((nerve K).map w.op κ) :=
  (map_chainOf κ (leftIncl n a) w).symm.trans
    ((congrArg ((nerve (Join K (Fin (n + 1)))).map w.op) (leftIncl_joinChain κ)).trans rfl)

/-- A chain that starts in `[n]` is the chain of a map to `⦋n⦌`. -/
theorem exists_rightOf_eq {b : SimplexCategory} (x : (nerve (Join K (Fin (n + 1)))).obj (op b))
    (j : Fin (n + 1)) (h : x.obj 0 = .right j) : ∃ θ : b ⟶ ⦋n⦌, rightOf θ = x := by
  have hr : ∀ i, ∃ t, x.obj i = .right t := fun i ↦ by
    have f : x.obj 0 ⟶ x.obj i := x.map (homOfLE (Fin.zero_le i))
    rw [h] at f
    rcases hi : x.obj i with a | t
    · rw [hi] at f
      exact (Join.false_of_right_to_left f).elim
    · exact ⟨t, rfl⟩
  choose t ht using hr
  refine ⟨SimplexCategory.Hom.mk ⟨t, fun i i' hii ↦ ?_⟩, ?_⟩
  · have f : x.obj i ⟶ x.obj i' := x.map (homOfLE hii)
    rw [ht i, ht i'] at f
    exact leOfHom f.down
  · refine CategoryTheory.Functor.ext (fun i ↦ (ht i).symm) fun i i' _ ↦ ?_
    have key : ∀ {A B : Join K (Fin (n + 1))} (g g' : A ⟶ B) (j : Fin (n + 1)),
        B = .right j → g = g' := by
      intro A B g g' j e
      subst e
      exact (hom_right_subsingleton A j).elim g g'
    exact key _ _ _ rfl

/-- Parallel arrows between equal vertices have equal images. -/
theorem map_heq {m : ℕ} {C : Type*} [Category C] (G : Fin m ⥤ C) {i i' j j' : Fin m}
    (f : i ⟶ i') (g : j ⟶ j') (h : i = j) (h' : i' = j') : HEq (G.map f) (G.map g) := by
  subst h h'
  rw [Subsingleton.elim f g]

open Classical in
/-- The last index before `i` at which a chain starting in `K` is in `K`. -/
def clamp {b : SimplexCategory} (x : (nerve (Join K (Fin (n + 1)))).obj (op b))
    (h : ∃ k, x.obj 0 = .left k) : b ⟶ b :=
  SimplexCategory.Hom.mk
    ⟨fun i ↦ (Finset.univ.filter fun l ↦ l ≤ i ∧ ∃ k, x.obj l = .left k).max'
      ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.zero_le _, h⟩⟩,
      fun i i' hii ↦ Finset.max'_subset _ fun l hl ↦ by
        rw [Finset.mem_filter] at hl ⊢
        exact ⟨hl.1, hl.2.1.trans hii, hl.2.2⟩⟩

/-- The clamped index is in `K`. -/
theorem obj_clamp {b : SimplexCategory} (x : (nerve (Join K (Fin (n + 1)))).obj (op b))
    (h : ∃ k, x.obj 0 = .left k) (i : Fin (b.len + 1)) :
    ∃ k, x.obj ((clamp x h).toOrderHom i) = .left k := by
  classical
  exact (Finset.mem_filter.1 (Finset.max'_mem
    (Finset.univ.filter fun l ↦ l ≤ i ∧ ∃ k, x.obj l = .left k)
    ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.zero_le _, h⟩⟩)).2.2

/-- The clamped index fixes the indices in `K`. -/
theorem clamp_eq_self {b : SimplexCategory} (x : (nerve (Join K (Fin (n + 1)))).obj (op b))
    (h : ∃ k, x.obj 0 = .left k) {i : Fin (b.len + 1)} {k : K} (hi : x.obj i = .left k) :
    (clamp x h).toOrderHom i = i := by
  classical
  let S := Finset.univ.filter fun l ↦ l ≤ i ∧ ∃ k, x.obj l = .left k
  have hS : i ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl, k, hi⟩
  exact le_antisymm (Finset.max'_le S ⟨i, hS⟩ i fun l hl ↦ (Finset.mem_filter.1 hl).2.1)
    (Finset.le_max' S i hS)

/-- The part in `K` of a chain that starts in `K`, extended constantly. -/
def leftPart {b : SimplexCategory} (x : (nerve (Join K (Fin (n + 1)))).obj (op b))
    (h : ∃ k, x.obj 0 = .left k) : (nerve K).obj (op b) :=
  (exists_comp_inclLeft_eq ((SimplexCategory.toCat.map (clamp x h)).toFunctor ⋙ x)
    (obj_clamp x h)).choose

/-- The part in `K` goes to the clamped chain. -/
theorem leftPart_comp {b : SimplexCategory} (x : (nerve (Join K (Fin (n + 1)))).obj (op b))
    (h : ∃ k, x.obj 0 = .left k) :
    leftPart x h ⋙ Join.inclLeft K (Fin (n + 1)) =
      (SimplexCategory.toCat.map (clamp x h)).toFunctor ⋙ x :=
  (exists_comp_inclLeft_eq ((SimplexCategory.toCat.map (clamp x h)).toFunctor ⋙ x)
    (obj_clamp x h)).choose_spec

/-- The place in `b ⋆ ⦋n⦌` of a vertex with the given value. -/
def placeFun {b : SimplexCategory} (i : Fin (b.len + 1)) :
    Join K (Fin (n + 1)) → Fin (b.len + n + 1 + 1)
  | .left _ => left i
  | .right j => right j

/-- The place in `b ⋆ ⦋n⦌` of each vertex of a chain. -/
def place {b : SimplexCategory} (x : (nerve (Join K (Fin (n + 1)))).obj (op b)) :
    b ⟶ joinObj n b :=
  SimplexCategory.Hom.mk ⟨fun i ↦ placeFun i (x.obj i), fun i i' hii ↦ by
    have f : x.obj i ⟶ x.obj i' := x.map (homOfLE hii)
    dsimp only
    generalize x.obj i = c at f
    generalize x.obj i' = c' at f
    rcases c with a | j <;> rcases c' with a' | j'
    · exact left_le_left hii
    · exact left_le_right _ _
    · exact (Join.false_of_right_to_left f).elim
    · exact right_le_right (leOfHom f.down)⟩

/-- A chain starting in `K` is the chain of its part in `K` and its places. -/
theorem chainOf_leftPart {b : SimplexCategory} (x : (nerve (Join K (Fin (n + 1)))).obj (op b))
    (h : ∃ k, x.obj 0 = .left k) : chainOf (leftPart x h) (place x) = x := by
  let L := leftPart x h
  have eL : L ⋙ Join.inclLeft K (Fin (n + 1)) =
      (SimplexCategory.toCat.map (clamp x h)).toFunctor ⋙ x := leftPart_comp x h
  have hobj : ∀ i, (chainOf L (place x)).obj i = x.obj i := fun i ↦ by
    change (joinChain L).obj (placeFun i (x.obj i)) = x.obj i
    rcases hi : x.obj i with k | j
    · refine (joinChain_obj_left L i).trans ((Functor.congr_obj eL i).trans ?_)
      change x.obj ((clamp x h).toOrderHom i) = _
      rw [clamp_eq_self x h hi, hi]
    · exact joinChain_obj_right L j
  refine CategoryTheory.Functor.hext hobj fun i i' f ↦ ?_
  obtain ⟨k', hi'⟩ | ⟨j, hi'⟩ :
      (∃ k', x.obj i' = .left k') ∨ ∃ j, x.obj i' = .right j := by
    rcases x.obj i' with k' | j
    exacts [Or.inl ⟨k', rfl⟩, Or.inr ⟨j, rfl⟩]
  · obtain ⟨k, hi⟩ : ∃ k, x.obj i = .left k := by
      have g : x.obj i ⟶ x.obj i' := x.map f
      rw [hi'] at g
      rcases hi : x.obj i with k | j
      · exact ⟨k, rfl⟩
      · rw [hi] at g
        exact (Join.false_of_right_to_left g).elim
    refine HEq.trans (map_heq (joinChain L) _
      ((SimplexCategory.toCat.map (leftIncl n b)).toFunctor.map f) ?_ ?_) ?_
    · change placeFun i (x.obj i) = left i
      rw [hi]
      rfl
    · change placeFun i' (x.obj i') = left i'
      rw [hi']
      rfl
    refine HEq.trans (CategoryTheory.Functor.hcongr_hom (leftIncl_joinChain L) f) ?_
    refine HEq.trans (CategoryTheory.Functor.hcongr_hom eL f) ?_
    exact map_heq x _ f (clamp_eq_self x h hi) (clamp_eq_self x h hi')
  · have key : ∀ {A A' B B' : Join K (Fin (n + 1))} (g : A ⟶ A') (g' : B ⟶ B'),
        A = B → A' = B' → B' = .right j → HEq g g' := by
      intro A A' B B' g g' e e' ej
      subst e e' ej
      rw [(hom_right_subsingleton A j).elim g g']
    exact key _ _ (hobj i) (hobj i') hi'

variable {Y : SSet.{max u v}} (R : (nerve (Join K (Fin (n + 1)))).Subcomplex)

/-- Maps out of a simplicial subset are determined on the pieces. -/
theorem hom_ext_pieces {g g' : (R : SSet.{max u v}) ⟶ Y}
    (h₁ : ∀ {a b : SimplexCategory} (κ : (nerve K).obj (op a)) (y : b ⟶ joinObj n a)
      (h : chainOf κ y ∈ R.obj (op b)), g.app (op b) ⟨_, h⟩ = g'.app (op b) ⟨_, h⟩)
    (h₂ : ∀ {b : SimplexCategory} (θ : b ⟶ ⦋n⦌) (h : rightOf θ ∈ R.obj (op b)),
      g.app (op b) ⟨_, h⟩ = g'.app (op b) ⟨_, h⟩) : g = g' := by
  ext ⟨b⟩ ⟨x, hx⟩
  rcases h0 : x.obj 0 with k | j
  · have e := chainOf_leftPart x ⟨k, h0⟩
    have hx' : chainOf (leftPart x ⟨k, h0⟩) (place x) ∈ R.obj (op b) := e.symm ▸ hx
    have hs : (⟨_, hx'⟩ : (R : SSet.{max u v}).obj (op b)) = ⟨x, hx⟩ := Subtype.ext e
    exact (congrArg (g.app (op b)) hs).symm.trans
      ((h₁ _ _ hx').trans (congrArg (g'.app (op b)) hs))
  · obtain ⟨θ, rfl⟩ := exists_rightOf_eq x j h0
    exact h₂ θ hx

/-- **Maps from values on the pieces.**  Natural values on the pieces, compatible on the pieces
in `[n]`, define a map. -/
theorem exists_hom_of_pieces
    (val : ∀ {a b : SimplexCategory} (κ : (nerve K).obj (op a)) (y : b ⟶ joinObj n a),
      chainOf κ y ∈ R.obj (op b) → Y.obj (op b))
    (apex : ∀ {b : SimplexCategory} (θ : b ⟶ ⦋n⦌),
      rightOf (K := K) θ ∈ R.obj (op b) → Y.obj (op b))
    (hcomp : ∀ {a b c : SimplexCategory} (κ : (nerve K).obj (op a)) (y : b ⟶ joinObj n a)
      (g : c ⟶ b) (h : chainOf κ y ∈ R.obj (op b)) (h' : chainOf κ (g ≫ y) ∈ R.obj (op c)),
      val κ (g ≫ y) h' = Y.map g.op (val κ y h))
    (hmap : ∀ {a a' b : SimplexCategory} (f : a ⟶ a') (κ : (nerve K).obj (op a'))
      (y : b ⟶ joinObj n a) (h : chainOf ((nerve K).map f.op κ) y ∈ R.obj (op b))
      (h' : chainOf κ (y ≫ joinMap n f) ∈ R.obj (op b)),
      val ((nerve K).map f.op κ) y h = val κ (y ≫ joinMap n f) h')
    (hright : ∀ {a b : SimplexCategory} (κ : (nerve K).obj (op a)) (θ : b ⟶ ⦋n⦌)
      (h : chainOf κ (θ ≫ rightIncl n a) ∈ R.obj (op b)) (h' : rightOf θ ∈ R.obj (op b)),
      val κ (θ ≫ rightIncl n a) h = apex θ h')
    (happ : ∀ {b c : SimplexCategory} (θ : b ⟶ ⦋n⦌) (g : c ⟶ b)
      (h : rightOf θ ∈ R.obj (op b)) (h' : rightOf (g ≫ θ) ∈ R.obj (op c)),
      apex (g ≫ θ) h' = Y.map g.op (apex θ h)) :
    ∃ g : (R : SSet.{max u v}) ⟶ Y,
      (∀ {a b : SimplexCategory} (κ : (nerve K).obj (op a)) (y : b ⟶ joinObj n a)
        (h : chainOf κ y ∈ R.obj (op b)), g.app (op b) ⟨_, h⟩ = val κ y h) ∧
      ∀ {b : SimplexCategory} (θ : b ⟶ ⦋n⦌) (h : rightOf θ ∈ R.obj (op b)),
        g.app (op b) ⟨_, h⟩ = apex θ h := by
  -- a value is independent of the way to write the chain as a piece
  let P : ∀ {b : SimplexCategory}, (R : SSet.{max u v}).obj (op b) → Y.obj (op b) → Prop :=
    fun {b} x r ↦ (∀ {a : SimplexCategory} (κ : (nerve K).obj (op a)) (y : b ⟶ joinObj n a)
        (e : chainOf κ y = x.1), val κ y (e.symm ▸ x.2) = r) ∧
      ∀ (θ : b ⟶ ⦋n⦌) (e : rightOf θ = x.1), apex θ (e.symm ▸ x.2) = r
  have hval : ∀ {a b : SimplexCategory} (κ : (nerve K).obj (op a)) {y y' : b ⟶ joinObj n a}
      (_ : y = y') (h : chainOf κ y ∈ R.obj (op b)) (h' : chainOf κ y' ∈ R.obj (op b)),
      val κ y h = val κ y' h' := by
    intro a b κ y y' e h h'
    subst e
    rfl
  have hex : ∀ {b : SimplexCategory} (x : (R : SSet.{max u v}).obj (op b)), ∃ r, P x r := by
    rintro b ⟨x, hx⟩
    rcases h0 : x.obj 0 with k | j
    · have eL := chainOf_leftPart x ⟨k, h0⟩
      refine ⟨val (leftPart x ⟨k, h0⟩) (place x) (eL.symm ▸ hx), fun {a} κ y e ↦ ?_,
        fun θ e ↦ absurd ((Functor.congr_obj e 0).trans h0) nofun⟩
      change chainOf κ y = x at e
      have hy : ∀ i, (∀ l, y.toOrderHom i = left l → x.obj i = .left (κ.obj l)) ∧
          ∀ j, y.toOrderHom i = right j → x.obj i = .right j := fun i ↦ by
        have ei : (joinChain κ).obj (y.toOrderHom i) = x.obj i := Functor.congr_obj e i
        exact ⟨fun l hl ↦ ei.symm.trans
            ((congrArg (joinChain κ).obj hl).trans (joinChain_obj_left κ l)),
          fun j hj ↦ ei.symm.trans
            ((congrArg (joinChain κ).obj hj).trans (joinChain_obj_right κ j))⟩
      have hl : ∀ i, ∃ l, y.toOrderHom ((clamp x ⟨k, h0⟩).toOrderHom i) = left l := fun i ↦ by
        obtain ⟨l, hl⟩ | ⟨j, hj⟩ := exists_left_or_right (m := a.len) (n := n)
          (y.toOrderHom ((clamp x ⟨k, h0⟩).toOrderHom i))
        · exact ⟨l, hl⟩
        · obtain ⟨k', hk'⟩ := obj_clamp x ⟨k, h0⟩ i
          exact absurd (hk'.symm.trans ((hy _).2 j hj)) nofun
      choose l hl using hl
      let f : b ⟶ a := SimplexCategory.Hom.mk ⟨l, fun i i' hii ↦ by
        have := y.toOrderHom.monotone ((clamp x ⟨k, h0⟩).toOrderHom.monotone hii)
        rw [hl i, hl i'] at this
        exact this⟩
      have ef : f ≫ leftIncl n a = clamp x ⟨k, h0⟩ ≫ y :=
        Canon.RelativeJoin.hom_ext fun i ↦ (hl i).symm
      have hyf : y = place x ≫ joinMap n f := Canon.RelativeJoin.hom_ext fun i ↦ by
        change y.toOrderHom i = joinFun f (placeFun i (x.obj i))
        obtain ⟨m, hm⟩ | ⟨j, hj⟩ := exists_left_or_right (m := a.len) (n := n) (y.toOrderHom i)
        · rw [(hy i).1 m hm]
          refine Eq.trans ?_ (joinFun_left f i).symm
          rw [← congrArg y.toOrderHom (clamp_eq_self x ⟨k, h0⟩ ((hy i).1 m hm))]
          exact hl i
        · rw [(hy i).2 j hj, hj]
          exact (joinFun_right f j).symm
      have eκ : (nerve K).map f.op κ = leftPart x ⟨k, h0⟩ := by
        refine comp_inclLeft_injective (r := n) ?_
        refine Eq.trans ?_ (leftPart_comp x ⟨k, h0⟩).symm
        exact (chainOf_leftIncl κ f).symm.trans
          ((congrArg (chainOf κ) ef).trans ((map_chainOf κ y (clamp x ⟨k, h0⟩)).symm.trans
            (congrArg ((nerve (Join K (Fin (n + 1)))).map (clamp x ⟨k, h0⟩).op) e)))
      have h' : chainOf κ (place x ≫ joinMap n f) ∈ R.obj (op b) := by
        rw [← hyf, e]
        exact hx
      refine (hval κ hyf (e.symm ▸ hx) h').trans ?_
      refine (hmap f κ (place x) ?_ h').symm.trans ?_
      · rw [eκ, eL]
        exact hx
      · congr 1
    · obtain ⟨θ, rfl⟩ := exists_rightOf_eq x j h0
      refine ⟨apex θ hx, fun {a} κ y e ↦ ?_, fun θ' e ↦ ?_⟩
      · change chainOf κ y = rightOf θ at e
        have hy : y = θ ≫ rightIncl n a := Canon.RelativeJoin.hom_ext fun i ↦ by
          have ei : (joinChain κ).obj (y.toOrderHom i) = .right (θ.toOrderHom i) :=
            Functor.congr_obj e i
          change y.toOrderHom i = right (θ.toOrderHom i)
          obtain ⟨l, hl⟩ | ⟨l, hl⟩ := exists_left_or_right (m := a.len) (n := n) (y.toOrderHom i)
          · exact absurd ((joinChain_obj_left κ l).symm.trans
              ((congrArg (joinChain κ).obj hl).symm.trans ei)) nofun
          · rw [hl, Join.right.inj ((joinChain_obj_right κ l).symm.trans
              ((congrArg (joinChain κ).obj hl).symm.trans ei))]
        have h' : chainOf κ (θ ≫ rightIncl n a) ∈ R.obj (op b) := by
          rw [chainOf_rightIncl]
          exact hx
        exact (hval κ hy (e.symm ▸ hx) h').trans (hright κ θ h' hx)
      · obtain rfl : θ' = θ := Canon.RelativeJoin.hom_ext fun i ↦
          Join.right.inj (Functor.congr_obj e i)
        rfl
  choose r hr using @hex
  refine ⟨{ app := fun d ↦ ↾fun x ↦ r (b := d.unop) x,
            naturality := fun d d' g ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_ },
    fun {a b} κ y h ↦ ((hr ⟨chainOf κ y, h⟩).1 κ y rfl).symm,
    fun {b} θ h ↦ ((hr ⟨rightOf θ, h⟩).2 θ rfl).symm⟩
  obtain ⟨b⟩ := d
  obtain ⟨c⟩ := d'
  obtain ⟨g, rfl⟩ : ∃ g' : c ⟶ b, g = g'.op := ⟨g.unop, rfl⟩
  obtain ⟨x, hx⟩ := x
  change r ((R : SSet.{max u v}).map g.op ⟨x, hx⟩) = Y.map g.op (r ⟨x, hx⟩)
  rcases h0 : x.obj 0 with k | j
  · have e := chainOf_leftPart x ⟨k, h0⟩
    have e' : chainOf (leftPart x ⟨k, h0⟩) (g ≫ place x) =
        ((R : SSet.{max u v}).map g.op ⟨x, hx⟩).1 := by
      rw [← map_chainOf, e]
      rfl
    rw [← (hr _).1 _ _ e', ← (hr ⟨x, hx⟩).1 _ _ e]
    exact hcomp _ _ _ _ _
  · obtain ⟨θ, e⟩ := exists_rightOf_eq x j h0
    have e' : rightOf (g ≫ θ) = ((R : SSet.{max u v}).map g.op ⟨x, hx⟩).1 := by
      rw [← map_rightOf, e]
      rfl
    rw [← (hr _).2 _ e', ← (hr ⟨x, hx⟩).2 _ e]
    exact happ _ _ _ _

end InfinityCat.NerveCone
