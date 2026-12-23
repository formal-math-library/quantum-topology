import Canon.HigherCat.UnderlyingSegal
import Canon.HigherCat.NFold
import Canon.Lemmas.HigherCat.ChaoticDeloop
import Canon.Lemmas.HigherCat.Contractible
import Canon.Lemmas.HigherCat.DiscretePullback
import Canon.Lemmas.HigherCat.HoPullbackOfIso
import Canon.Lemmas.HigherCat.OrderedBar
import Canon.Lemmas.HigherCat.UnderlyingSegalObjects
import Canon.Lemmas.HigherCat.UnderlyingSegalProduct
import Canon.Lemmas.HigherCat.UnderlyingSegalTerminal
import Canon.Lemmas.HigherCat.UnderlyingSegalCounit
import Canon.Lemmas.HigherCat.UnderlyingSegalGlobular
import Canon.Lemmas.HigherCat.UnderlyingSegalNUple
import Canon.Lemmas.HigherCat.UnderlyingSegalTwo
import Canon.Lemmas.HigherCat.VertexPower
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

/-!
# Tests for the underlying n-fold Segal space
-/

namespace HigherCat

universe u

open CategoryTheory Simplicial Opposite NUpleSimplicialSpace

/-! ### Low dimensions and the level formula -/

section Levels

/-- With no direction nothing is changed. -/
theorem underlyingSegal_zero : underlyingSegal.{u} 0 = 𝟭 _ :=
  rfl

/-- With one direction nothing is changed: a simplicial space has only one kind of
1-morphisms. -/
theorem underlyingSegal_one : underlyingSegal.{u} 1 = 𝟭 _ :=
  rfl

variable (X : NUpleSimplicialSpace.{u} 2)

/-- The map sending a point of `X_{a, k}` to its `a + 1` vertices in the first direction, points
of `X_{0, k}`. -/
noncomputable abbrev firstVertices (a : SimplexCategory) (k : Fin 1 → SimplexCategory) :
    X.obj (op ((consFunctor 1).obj (a, k))) ⟶
      (vertexPower.obj (op a)).obj (X.obj (op ((consFunctor 1).obj (⦋0⦌, k)))) :=
  (((vertexMaps 1).app X.curry).app (op a)).app (op k)

/-- The map sending a family of `a + 1` points of `X_{0, 0}` to the family of their degenerate
images in `X_{0, k}`. -/
noncomputable abbrev degenerateVertices (a : SimplexCategory) (k : Fin 1 → SimplexCategory) :
    (vertexPower.obj (op a)).obj (X.obj (op ((consFunctor 1).obj (⦋0⦌, zeroIndex 1)))) ⟶
      (vertexPower.obj (op a)).obj (X.obj (op ((consFunctor 1).obj (⦋0⦌, k)))) :=
  (vertexPower.obj (op a)).map
    (X.map ((consFunctor 1).map ((𝟙 ⦋0⦌, toZero k) :
      ((⦋0⦌, k) : SimplexCategory × (Fin 1 → SimplexCategory)) ⟶ (⦋0⦌, zeroIndex 1))).op)

/-- With two directions the level `(a, k)` of the underlying 2-fold Segal space is the homotopy
fibre product of the vertex map of `X_{a, k}` with the degeneracies `X_{0, 0} ⟶ X_{0, k}`, one
for each of the `a + 1` vertices. -/
theorem underlyingSegal_two_obj_obj (a : SimplexCategory) (k : Fin 1 → SimplexCategory) :
    ((underlyingSegal 2).obj X).obj (op ((consFunctor 1).obj (a, k))) =
      hoPullback (firstVertices X a k) (degenerateVertices X a k) :=
  rfl

/-- With two directions the natural map to `X` is, at the level `(a, k)`, the projection of the
homotopy fibre product to `X_{a, k}`. -/
theorem underlyingSegalCounit_two_app_app (a : SimplexCategory) (k : Fin 1 → SimplexCategory) :
    ((underlyingSegalCounit 2).app X).app (op ((consFunctor 1).obj (a, k))) =
      hoPullback.fst (firstVertices X a k) (degenerateVertices X a k) := by
  have h' : relabelFirst 1 ((consFunctor 1).obj (a, k)) = 𝟙 ((consFunctor 1).obj (a, k)) :=
    funext fun i => Fin.cases rfl (fun _ => rfl) i
  have h : X.map (relabelFirst 1 ((consFunctor 1).obj (a, k))).op =
      𝟙 (X.obj (op ((consFunctor 1).obj (a, k)))) :=
    (congrArg (fun t => X.map (Quiver.Hom.op t)) h').trans (X.map_id _)
  refine Eq.trans (b := (𝟙 _ ≫ (hoPullback.fst (firstVertices X a k)
    (degenerateVertices X a k) ≫ 𝟙 _) ≫ 𝟙 _) ≫
      X.map (relabelFirst 1 ((consFunctor 1).obj (a, k))).op) rfl ?_
  refine (congrArg (_ ≫ ·) h).trans ?_
  simp only [Category.comp_id, Category.id_comp]
  exact Category.comp_id _

end Levels

/-! ### The first column becomes essentially constant -/

section Globular

/-- The projection of a levelwise homotopy fibre product of diagrams to its second factor is
natural. -/
theorem hoPullbackFunctor_map_snd {J : Type*} [Category J] {F G H : J ⥤ SSet.{u}} (f : F ⟶ H)
    (g : G ⟶ H) {j j' : J} (φ : j ⟶ j') :
    (hoPullbackFunctor f g).map φ ≫ hoPullback.snd (f.app j') (g.app j') =
      hoPullback.snd (f.app j) (g.app j) ≫ G.map φ :=
  hoPullback.map_snd _ _ _ (f.naturality φ).symm (g.naturality φ).symm

variable (X : NUpleSimplicialSpace.{u} 2)

/-- The structure maps in the second direction of the underlying 2-fold Segal space do not move
the chosen family of points of `X_{0, 0}`. -/
theorem underlyingSegal_two_map_snd (a : SimplexCategory) {k k' : Fin 1 → SimplexCategory}
    (ψ : k ⟶ k') :
    ((underlyingSegal 2).obj X).map ((consFunctor 1).map ((𝟙 a, ψ) :
      ((a, k) : SimplexCategory × (Fin 1 → SimplexCategory)) ⟶ (a, k'))).op ≫
      hoPullback.snd (firstVertices X a k) (degenerateVertices X a k) =
    hoPullback.snd (firstVertices X a k') (degenerateVertices X a k') := by
  dsimp only [underlyingSegal, joinFirst, restrictObjects, splitFirst, Functor.comp_obj,
    Functor.whiskeringRight_obj_obj, Functor.whiskeringLeft_obj_obj, Functor.comp_map,
    Functor.uncurry_obj_map, Functor.curry_obj_obj_map, Functor.curry_obj_obj_obj,
    Functor.curry_obj_map_app, Functor.id_obj, Functor.id_map]
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) (hoPullbackFunctor_map_snd _ _ _)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) (hoPullbackFunctor_map_snd _ _ _)).trans ?_
  exact Category.comp_id _

/-- A point of `X_{0, k}` is its own only vertex in the first direction: the vertex map of
`X_{0, k}` is an isomorphism onto the 1-fold power of `X_{0, k}`. -/
instance isIso_firstVertices_zero (k : Fin 1 → SimplexCategory) :
    IsIso (firstVertices X ⦋0⦌ k) := by
  have h : ∀ v : Fin 1, X.curry.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ v).op = 𝟙 _ := fun v => by
    rw [SimplexCategory.hom_zero_zero (SimplexCategory.const ⦋0⦌ ⦋0⦌ v)]
    exact X.curry.map_id _
  refine ⟨⟨{ app := fun d => ↾fun s => s 0 }, ?_, ?_⟩⟩
  · refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
    exact congrArg (fun t => (ConcreteCategory.hom ((t.app (op k)).app d)) x) (h 0)
  · refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun s => funext fun v => ?_)
    obtain rfl : v = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact congrArg (fun t => (ConcreteCategory.hom ((t.app (op k)).app d)) (s 0)) (h 0)

/-- The first column of the underlying 2-fold Segal space is the space of objects of `X`: the
level `(0, k)` projects to the 1-fold power of `X_{0, 0}` by a weak homotopy equivalence, for
every `k` and every `X`. -/
theorem isWeakEquivalence_underlyingSegal_two_snd_zero (k : Fin 1 → SimplexCategory) :
    IsWeakEquivalence
      (hoPullback.snd (firstVertices X ⦋0⦌ k) (degenerateVertices X ⦋0⦌ k)) :=
  isWeakEquivalence_hoPullback_snd_of_isIso _ _

/-- Every structure map of the underlying 2-fold Segal space between two levels with first
index `0` is a weak homotopy equivalence. -/
theorem isWeakEquivalence_underlyingSegal_two_map_of_zero {K K' : Fin 2 → SimplexCategory}
    (φ : K ⟶ K') (h : K 0 = ⦋0⦌) (h' : K' 0 = ⦋0⦌) :
    IsWeakEquivalence (((underlyingSegal 2).obj X).map φ.op) := by
  obtain ⟨κ, rfl⟩ : ∃ κ, K = (consFunctor 1).obj (⦋0⦌, κ) :=
    ⟨fun j => K j.succ, funext fun i => Fin.cases h (fun _ => rfl) i⟩
  obtain ⟨κ', rfl⟩ : ∃ κ', K' = (consFunctor 1).obj (⦋0⦌, κ') :=
    ⟨fun j => K' j.succ, funext fun i => Fin.cases h' (fun _ => rfl) i⟩
  obtain ⟨ψ, rfl⟩ : ∃ ψ : κ ⟶ κ', φ = (consFunctor 1).map ((𝟙 ⦋0⦌, ψ) :
      ((⦋0⦌, κ) : SimplexCategory × (Fin 1 → SimplexCategory)) ⟶ (⦋0⦌, κ')) :=
    ⟨fun j => φ j.succ, funext fun i =>
      Fin.cases (SimplexCategory.hom_zero_zero _) (fun _ => rfl) i⟩
  refine IsWeakEquivalence.of_comp_right (isWeakEquivalence_underlyingSegal_two_snd_zero X κ) ?_
  rw [underlyingSegal_two_map_snd]
  exact isWeakEquivalence_underlyingSegal_two_snd_zero X κ'

/-- The underlying 2-fold Segal space of every 2-uple simplicial space satisfies the globularity
clause of the n-fold Segal condition: behind a `0` at any place it is essentially constant. In
particular its first column `k ↦ (U X)_{0, k}` is essentially constant, whatever `X` is. -/
theorem isEssentiallyConstant_freezeFunctor_underlyingSegal_two (i : Fin 2)
    (k : Fin 2 → SimplexCategory) :
    IsEssentiallyConstant ((freezeFunctor i k).op ⋙ (underlyingSegal 2).obj X) := by
  obtain rfl | rfl : i = 0 ∨ i = Fin.last 1 := by
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  · intro l
    have h := isWeakEquivalence_underlyingSegal_two_map_of_zero X
      ((freezeFunctor 0 k).map (toZero l))
      ((freezeFunctor_obj_apply 0 k l 0).trans (by simp))
      ((freezeFunctor_obj_apply 0 k (zeroIndex 2) 0).trans (by simp))
    dsimp only [Functor.comp_obj, Functor.comp_map, Functor.op_obj, Functor.op_map, unop_op,
      Quiver.Hom.unop_op]
    exact h
  · exact isEssentiallyConstant_freeze_last _ k

end Globular

/-! ### What is kept -/

section Counit

variable (X : NUpleSimplicialSpace.{u} 2)

/-- If the degeneracy `X_{0, 0} ⟶ X_{0, k}` is an isomorphism, nothing is discarded at the
levels `(a, k)`: there the natural map from the underlying 2-fold Segal space to `X` is a weak
homotopy equivalence. -/
theorem isWeakEquivalence_underlyingSegalCounit_two_app_of_isIso (a : SimplexCategory)
    (k : Fin 1 → SimplexCategory)
    (hk : IsIso (X.map ((consFunctor 1).map ((𝟙 ⦋0⦌, toZero k) :
      ((⦋0⦌, k) : SimplexCategory × (Fin 1 → SimplexCategory)) ⟶ (⦋0⦌, zeroIndex 1))).op)) :
    IsWeakEquivalence
      (((underlyingSegalCounit 2).app X).app (op ((consFunctor 1).obj (a, k)))) := by
  rw [underlyingSegalCounit_two_app_app]
  have : IsIso (degenerateVertices X a k) := Functor.map_isIso _ _
  exact isWeakEquivalence_hoPullback_fst_of_isIso _ _

/-- The objects and the 1-morphisms of the first direction are kept: at every level `(a, 0)`
the natural map from the underlying 2-fold Segal space to `X` is a weak homotopy equivalence,
whatever `X` is. -/
theorem isWeakEquivalence_underlyingSegalCounit_two_app_zero (a : SimplexCategory) :
    IsWeakEquivalence
      (((underlyingSegalCounit 2).app X).app (op ((consFunctor 1).obj (a, zeroIndex 1)))) := by
  refine isWeakEquivalence_underlyingSegalCounit_two_app_of_isIso X a (zeroIndex 1) ?_
  have h : (consFunctor 1).map ((𝟙 ⦋0⦌, toZero (zeroIndex 1)) :
      ((⦋0⦌, zeroIndex 1) : SimplexCategory × (Fin 1 → SimplexCategory)) ⟶
        (⦋0⦌, zeroIndex 1)) = 𝟙 _ :=
    funext fun i => Fin.cases rfl (fun _ => Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _) i
  rw [h, op_id, X.map_id]
  infer_instance

/-- Whatever is degenerate in the second direction is kept: the degeneracy `X_{a, 0} ⟶ X_{a, k}`
factors through the natural map from the underlying 2-fold Segal space. -/
theorem exists_comp_underlyingSegalCounit_two_app (a : SimplexCategory)
    (k : Fin 1 → SimplexCategory) :
    ∃ s : X.obj (op ((consFunctor 1).obj (a, zeroIndex 1))) ⟶
        ((underlyingSegal 2).obj X).obj (op ((consFunctor 1).obj (a, k))),
      s ≫ ((underlyingSegalCounit 2).app X).app (op ((consFunctor 1).obj (a, k))) =
        X.map ((consFunctor 1).map ((𝟙 a, toZero k) :
          ((a, k) : SimplexCategory × (Fin 1 → SimplexCategory)) ⟶ (a, zeroIndex 1))).op := by
  have w : X.map ((consFunctor 1).map ((𝟙 a, toZero k) :
        ((a, k) : SimplexCategory × (Fin 1 → SimplexCategory)) ⟶ (a, zeroIndex 1))).op ≫
      firstVertices X a k =
      firstVertices X a (zeroIndex 1) ≫ degenerateVertices X a k := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => funext fun v => ?_)
    have h : X.map ((consFunctor 1).map ((𝟙 a, toZero k) :
          ((a, k) : SimplexCategory × (Fin 1 → SimplexCategory)) ⟶ (a, zeroIndex 1))).op ≫
        X.map ((consFunctor 1).map ((SimplexCategory.const ⦋0⦌ a v, 𝟙 k) :
          ((⦋0⦌, k) : SimplexCategory × (Fin 1 → SimplexCategory)) ⟶ (a, k))).op =
        X.map ((consFunctor 1).map ((SimplexCategory.const ⦋0⦌ a v, 𝟙 (zeroIndex 1)) :
          ((⦋0⦌, zeroIndex 1) : SimplexCategory × (Fin 1 → SimplexCategory)) ⟶
            (a, zeroIndex 1))).op ≫
        X.map ((consFunctor 1).map ((𝟙 ⦋0⦌, toZero k) :
          ((⦋0⦌, k) : SimplexCategory × (Fin 1 → SimplexCategory)) ⟶ (⦋0⦌, zeroIndex 1))).op := by
      rw [← X.map_comp, ← X.map_comp, ← op_comp, ← op_comp, ← Functor.map_comp,
        ← Functor.map_comp]
      congr 3
    exact congrArg (fun t => (ConcreteCategory.hom (t.app d)) x) h
  exact ⟨hoPullback.lift w, (congrArg (hoPullback.lift w ≫ ·)
    (underlyingSegalCounit_two_app_app X a k)).trans (hoPullback.lift_fst w)⟩

end Counit

/-! ### Nothing is discarded from a 2-fold Segal space -/

section Kan

variable (X : NUpleSimplicialSpace.{u} 2)

/-- The degeneracies behind a `0` at the first place are the degeneracies `X_{0, 0} ⟶ X_{0, k}`,
up to the names of the multi-indices. -/
theorem isWeakEquivalence_map_freezeFunctor_zero_iff (k₀ l : Fin 2 → SimplexCategory) :
    IsWeakEquivalence (X.map ((freezeFunctor 0 k₀).map (toZero l)).op) ↔
      IsWeakEquivalence (X.map ((consFunctor 1).map ((𝟙 ⦋0⦌, toZero fun j => l j.succ) :
        ((⦋0⦌, fun j => l j.succ) : SimplexCategory × (Fin 1 → SimplexCategory)) ⟶
          (⦋0⦌, zeroIndex 1))).op) := by
  have aux : ∀ {K K' L L' : Fin 2 → SimplexCategory} (_ : K = L) (_ : K' = L')
      (_ : L' = zeroIndex 2) (φ : K ⟶ K') (ψ : L ⟶ L'),
      IsWeakEquivalence (X.map φ.op) ↔ IsWeakEquivalence (X.map ψ.op) := by
    rintro K K' L L' rfl rfl rfl φ ψ
    rw [hom_zeroIndex_ext φ ψ]
  refine aux (funext fun i => ?_) (funext fun i => ?_) (funext fun i => ?_) _ _
  · rw [freezeFunctor_obj_apply]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
      rfl
    · rw [if_neg (Fin.not_lt_zero _), if_neg (Fin.succ_ne_zero j)]
      rfl
  · rw [freezeFunctor_obj_apply]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
      rfl
    · rw [if_neg (Fin.not_lt_zero _), if_neg (Fin.succ_ne_zero j)]
      rfl
  · exact Fin.cases rfl (fun _ => rfl) i

/-- For Kan levels, nothing is discarded at the level `(a, k)` as soon as the degeneracy
`X_{0, 0} ⟶ X_{0, k}` is a weak homotopy equivalence. -/
theorem isWeakEquivalence_underlyingSegalCounit_two_app_of_isWeakEquivalence
    (hK : ∀ K : Fin 2 → SimplexCategory, SSet.KanComplex (X.obj (op K))) (a : SimplexCategory)
    (k : Fin 1 → SimplexCategory)
    (hk : IsWeakEquivalence (X.map ((consFunctor 1).map ((𝟙 ⦋0⦌, toZero k) :
      ((⦋0⦌, k) : SimplexCategory × (Fin 1 → SimplexCategory)) ⟶ (⦋0⦌, zeroIndex 1))).op)) :
    IsWeakEquivalence
      (((underlyingSegalCounit 2).app X).app (op ((consFunctor 1).obj (a, k)))) := by
  rw [underlyingSegalCounit_two_app_app]
  have := hK ((consFunctor 1).obj (a, k))
  have := hK ((consFunctor 1).obj (⦋0⦌, k))
  have := hK ((consFunctor 1).obj (⦋0⦌, zeroIndex 1))
  have := kanComplex_vertexPower (op a) (X.obj (op ((consFunctor 1).obj (⦋0⦌, k))))
  have := kanComplex_vertexPower (op a) (X.obj (op ((consFunctor 1).obj (⦋0⦌, zeroIndex 1))))
  exact isWeakEquivalence_hoPullback_fst_of_isWeakEquivalence (firstVertices X a k)
    (hk.vertexPower_map (op a))

/-- For a 2-uple simplicial space `X` with Kan levels, the natural map from the underlying
2-fold Segal space to `X` is a levelwise weak homotopy equivalence exactly when `X` is already
essentially constant behind a `0` at the first place: the construction changes `X` only where
`X` fails to be globular in the first direction. -/
theorem forall_isWeakEquivalence_underlyingSegalCounit_two_iff
    (hK : ∀ K : Fin 2 → SimplexCategory, SSet.KanComplex (X.obj (op K))) :
    (∀ K : Fin 2 → SimplexCategory,
        IsWeakEquivalence (((underlyingSegalCounit 2).app X).app (op K))) ↔
      ∀ k : Fin 2 → SimplexCategory, IsEssentiallyConstant ((freezeFunctor 0 k).op ⋙ X) := by
  constructor
  · intro h k₀ l
    dsimp only [Functor.comp_obj, Functor.comp_map, Functor.op_obj, Functor.op_map, unop_op,
      Quiver.Hom.unop_op]
    rw [isWeakEquivalence_map_freezeFunctor_zero_iff]
    have hn := ((underlyingSegalCounit 2).app X).naturality
      ((consFunctor 1).map ((𝟙 ⦋0⦌, toZero fun j => l j.succ) :
        ((⦋0⦌, fun j => l j.succ) : SimplexCategory × (Fin 1 → SimplexCategory)) ⟶
          (⦋0⦌, zeroIndex 1))).op
    dsimp only [Functor.id_obj] at hn
    refine IsWeakEquivalence.of_comp_left (h _) ?_
    rw [← hn]
    exact (isWeakEquivalence_underlyingSegal_two_map_of_zero X _ rfl rfl).comp (h _)
  · intro h K
    obtain ⟨a, k, rfl⟩ : ∃ a k, K = (consFunctor 1).obj (a, k) :=
      ⟨K 0, fun j => K j.succ, funext fun i => Fin.cases rfl (fun _ => rfl) i⟩
    refine isWeakEquivalence_underlyingSegalCounit_two_app_of_isWeakEquivalence X hK a k ?_
    have h' := h ((consFunctor 1).obj (a, k)) ((consFunctor 1).obj (⦋0⦌, k))
    dsimp only [Functor.comp_obj, Functor.comp_map, Functor.op_obj, Functor.op_map, unop_op,
      Quiver.Hom.unop_op] at h'
    exact (isWeakEquivalence_map_freezeFunctor_zero_iff X _ _).1 h'

/-- Nothing is discarded from a 2-fold Segal space: the natural map from its underlying 2-fold
Segal space is a levelwise weak homotopy equivalence. -/
theorem isWeakEquivalence_underlyingSegalCounit_of_isNFoldSegal (h : IsNFoldSegal X)
    (K : Fin 2 → SimplexCategory) :
    IsWeakEquivalence (((underlyingSegalCounit 2).app X).app (op K)) :=
  (forall_isWeakEquivalence_underlyingSegalCounit_two_iff X (h.1.kanComplex_obj 0)).2
    (fun k => h.2 0 k) K

/-- The levels of the underlying 2-fold Segal space of a 2-uple simplicial space with Kan
levels are Kan complexes. -/
theorem kanComplex_underlyingSegal_two_obj
    (hK : ∀ K : Fin 2 → SimplexCategory, SSet.KanComplex (X.obj (op K)))
    (K : Fin 2 → SimplexCategory) :
    SSet.KanComplex (((underlyingSegal 2).obj X).obj (op K)) := by
  have := hK ((consFunctor 1).obj (K 0, fun j => K j.succ))
  have := hK ((consFunctor 1).obj (⦋0⦌, fun j => K j.succ))
  have := hK ((consFunctor 1).obj (⦋0⦌, zeroIndex 1))
  have := kanComplex_vertexPower (op (K 0))
    (X.obj (op ((consFunctor 1).obj (⦋0⦌, fun j => K j.succ))))
  have := kanComplex_vertexPower (op (K 0)) (X.obj (op ((consFunctor 1).obj (⦋0⦌, zeroIndex 1))))
  exact kanComplex_hoPullback (firstVertices X (K 0) fun j => K j.succ)
    (degenerateVertices X (K 0) fun j => K j.succ)

/-- The construction is idempotent up to weak equivalence: for a 2-uple simplicial space `X`
with Kan levels, the natural map from the underlying 2-fold Segal space of the underlying 2-fold
Segal space of `X` to the latter is a levelwise weak homotopy equivalence. -/
theorem isWeakEquivalence_underlyingSegalCounit_underlyingSegal_two
    (hK : ∀ K : Fin 2 → SimplexCategory, SSet.KanComplex (X.obj (op K)))
    (K : Fin 2 → SimplexCategory) :
    IsWeakEquivalence
      (((underlyingSegalCounit 2).app ((underlyingSegal 2).obj X)).app (op K)) :=
  (forall_isWeakEquivalence_underlyingSegalCounit_two_iff _
    (kanComplex_underlyingSegal_two_obj X hK)).2
    (fun k => isEssentiallyConstant_freezeFunctor_underlyingSegal_two X 0 k) K

/-- What the construction is for, when `n = 2`: the underlying 2-fold Segal space of a 2-uple
Segal space is a 2-fold Segal space. It satisfies the Segal condition in both directions, and
its levels behind a `0` are essentially constant. -/
theorem isNFoldSegal_underlyingSegal_two (hX : IsNUpleSegal X) :
    IsNFoldSegal ((underlyingSegal 2).obj X) :=
  ⟨isNUpleSegal_underlyingSegal_two X (hX.kanComplex_obj 0) hX,
    fun i k => isEssentiallyConstant_freezeFunctor_underlyingSegal_two X i k⟩

end Kan

/-! ### Categories placed in one direction -/

section Examples

/-- The 2-uple simplicial space `(k, l) ↦ N(C)_k` with discrete levels: the morphisms of the
category `C` in the first direction and only identities in the second. -/
def firstNerve (C : Type u) [Category.{u} C] : NUpleSimplicialSpace.{u} 2 :=
  (Pi.eval (fun _ : Fin 2 => SimplexCategory) 0).op ⋙ nerve C ⋙ discrete

/-- The 2-uple simplicial space `(k, l) ↦ N(C)_l` with discrete levels: the morphisms of the
category `C` in the second direction and only identities in the first. -/
def secondNerve (C : Type u) [Category.{u} C] : NUpleSimplicialSpace.{u} 2 :=
  (Pi.eval (fun _ : Fin 2 => SimplexCategory) 1).op ⋙ nerve C ⋙ discrete

/-- A category placed in the first direction is kept entirely: the natural map from the
underlying 2-fold Segal space of `(k, l) ↦ N(C)_k` is a levelwise weak homotopy equivalence. -/
theorem isWeakEquivalence_underlyingSegalCounit_firstNerve (C : Type u) [Category.{u} C]
    (K : Fin 2 → SimplexCategory) :
    IsWeakEquivalence (((underlyingSegalCounit 2).app (firstNerve C)).app (op K)) := by
  obtain ⟨a, k, rfl⟩ : ∃ a k, K = (consFunctor 1).obj (a, k) :=
    ⟨K 0, fun j => K j.succ, funext fun i => Fin.cases rfl (fun _ => rfl) i⟩
  refine isWeakEquivalence_underlyingSegalCounit_two_app_of_isIso _ a k ?_
  have h : (firstNerve C).map ((consFunctor 1).map ((𝟙 ⦋0⦌, toZero k) :
      ((⦋0⦌, k) : SimplexCategory × (Fin 1 → SimplexCategory)) ⟶ (⦋0⦌, zeroIndex 1))).op =
      𝟙 _ :=
    (nerve C ⋙ discrete).map_id _
  rw [h]
  exact IsIso.id _

/-- A category placed in the second direction loses its arrows: no point of the level `(0, 1)`
of the underlying 2-fold Segal space of `(k, l) ↦ N(Fin 2)_l` is sent by the natural map to
the arrow `0 ⟶ 1`, a 1-morphism of the second direction that is not an identity. -/
theorem underlyingSegalCounit_secondNerve_fin_two_ne
    (p : (((underlyingSegal 2).obj (secondNerve (Fin 2))).obj
      (op ((consFunctor 1).obj (⦋0⦌, fun _ => ⦋1⦌)))) _⦋0⦌) :
    (((underlyingSegalCounit 2).app (secondNerve (Fin 2))).app
        (op ((consFunctor 1).obj (⦋0⦌, fun _ => ⦋1⦌)))).app (op ⦋0⦌) p ≠
      (ComposableArrows.mk₁ (homOfLE (Fin.zero_le (1 : Fin 2))) : (nerve (Fin 2)) _⦋1⦌) := by
  intro hp
  have hZ : HasConstantPaths ((vertexPower.obj (op ⦋0⦌)).obj
      ((secondNerve (Fin 2)).obj (op ((consFunctor 1).obj (⦋0⦌, fun _ => ⦋1⦌))))) :=
    hasConstantPaths_discrete (Fin 1 → (nerve (Fin 2)) _⦋1⦌)
  have hc := hZ.hoPullback_condition (firstVertices (secondNerve (Fin 2)) ⦋0⦌ fun _ => ⦋1⦌)
    (degenerateVertices (secondNerve (Fin 2)) ⦋0⦌ fun _ => ⦋1⦌)
  have hc' := congrArg (fun t => (ConcreteCategory.hom (t.app (op ⦋0⦌))) p (0 : Fin 1)) hc
  rw [underlyingSegalCounit_two_app_app] at hp
  have h0 := congrArg (fun s : (nerve (Fin 2)) _⦋1⦌ => s.obj 0) (hp.symm.trans hc')
  have h1 := congrArg (fun s : (nerve (Fin 2)) _⦋1⦌ => s.obj 1) (hp.symm.trans hc')
  exact absurd (h0.trans h1.symm) (by decide)

end Examples


/-! ### Both ends of an arrow of the first direction -/

section Ends

variable (X : NUpleSimplicialSpace.{u} 2)

/-- A power, by the vertices of a simplex, of a simplicial set with only constant paths has only
constant paths. -/
theorem HasConstantPaths.vertexPower {A : SSet.{u}} (hA : HasConstantPaths A)
    (a : SimplexCategoryᵒᵖ) : HasConstantPaths ((HigherCat.vertexPower.obj a).obj A) := by
  intro K Φ
  refine vertexPower.hom_ext fun v => ?_
  simpa only [Category.assoc] using hA K (Φ ≫ vertexPower.π a A v)

/-- The component at a vertex `v` of the vertex map of `X_{a, k}` is the structure map of `X`
along `v : ⦋0⦌ ⟶ ⦋a⦌` in the first direction. -/
theorem firstVertices_π (a : SimplexCategory) (k : Fin 1 → SimplexCategory)
    (v : Fin (a.len + 1)) :
    firstVertices X a k ≫ vertexPower.π (op a) _ v =
      X.map ((consFunctor 1).map ((SimplexCategory.const ⦋0⦌ a v, 𝟙 k) :
        ((⦋0⦌, k) : SimplexCategory × (Fin 1 → SimplexCategory)) ⟶ (a, k))).op :=
  rfl

/-- All the `a + 1` vertices, in the first direction, of a point of the underlying 2-fold Segal
space are degenerate in the second direction, when `X_{0, k}` has only constant paths, for
instance when it is discrete: the natural map to `X_{a, k}` followed by the structure map of
`X` along any vertex `⦋0⦌ ⟶ ⦋a⦌` factors through the degeneracy `X_{0, 0} ⟶ X_{0, k}`. -/
theorem exists_underlyingSegalCounit_two_app_comp_vertex (a : SimplexCategory)
    (k : Fin 1 → SimplexCategory)
    (hZ : HasConstantPaths (X.obj (op ((consFunctor 1).obj (⦋0⦌, k)))))
    (v : Fin (a.len + 1)) :
    ∃ c : ((underlyingSegal 2).obj X).obj (op ((consFunctor 1).obj (a, k))) ⟶
        X.obj (op ((consFunctor 1).obj (⦋0⦌, zeroIndex 1))),
      ((underlyingSegalCounit 2).app X).app (op ((consFunctor 1).obj (a, k))) ≫
          X.map ((consFunctor 1).map ((SimplexCategory.const ⦋0⦌ a v, 𝟙 k) :
            ((⦋0⦌, k) : SimplexCategory × (Fin 1 → SimplexCategory)) ⟶ (a, k))).op =
        c ≫ X.map ((consFunctor 1).map ((𝟙 ⦋0⦌, toZero k) :
          ((⦋0⦌, k) : SimplexCategory × (Fin 1 → SimplexCategory)) ⟶ (⦋0⦌, zeroIndex 1))).op := by
  refine ⟨hoPullback.snd (firstVertices X a k) (degenerateVertices X a k) ≫
    vertexPower.π (op a) _ v, ?_⟩
  have hc := congrArg (· ≫ vertexPower.π (op a) _ v)
    ((hZ.vertexPower (op a)).hoPullback_condition (firstVertices X a k)
      (degenerateVertices X a k))
  exact (congrArg (· ≫ X.map ((consFunctor 1).map ((SimplexCategory.const ⦋0⦌ a v, 𝟙 k) :
    ((⦋0⦌, k) : SimplexCategory × (Fin 1 → SimplexCategory)) ⟶ (a, k))).op)
    (underlyingSegalCounit_two_app_app X a k)).trans hc

/-- Conversely, a family of points of `X_{a, k}` all of whose `a + 1` vertices in the first
direction are degenerate in the second direction is kept: a map to `X_{a, k}` whose composite
with the structure map along each vertex `⦋0⦌ ⟶ ⦋a⦌` factors through the degeneracy
`X_{0, 0} ⟶ X_{0, k}` factors through the natural map from the underlying 2-fold Segal space. -/
theorem exists_comp_underlyingSegalCounit_two_app_of_vertex (a : SimplexCategory)
    (k : Fin 1 → SimplexCategory) {W : SSet.{u}}
    (f : W ⟶ X.obj (op ((consFunctor 1).obj (a, k))))
    (c : Fin (a.len + 1) → (W ⟶ X.obj (op ((consFunctor 1).obj (⦋0⦌, zeroIndex 1)))))
    (h : ∀ v, f ≫ X.map ((consFunctor 1).map ((SimplexCategory.const ⦋0⦌ a v, 𝟙 k) :
            ((⦋0⦌, k) : SimplexCategory × (Fin 1 → SimplexCategory)) ⟶ (a, k))).op =
        c v ≫ X.map ((consFunctor 1).map ((𝟙 ⦋0⦌, toZero k) :
          ((⦋0⦌, k) : SimplexCategory × (Fin 1 → SimplexCategory)) ⟶
            (⦋0⦌, zeroIndex 1))).op) :
    ∃ s : W ⟶ ((underlyingSegal 2).obj X).obj (op ((consFunctor 1).obj (a, k))),
      s ≫ ((underlyingSegalCounit 2).app X).app (op ((consFunctor 1).obj (a, k))) = f := by
  have w : f ≫ firstVertices X a k = vertexPower.lift (op a) c ≫ degenerateVertices X a k := by
    refine vertexPower.hom_ext fun v => ?_
    rw [Category.assoc, firstVertices_π, h v, Category.assoc]
    rfl
  exact ⟨hoPullback.lift w, (congrArg (hoPullback.lift w ≫ ·)
    (underlyingSegalCounit_two_app_app X a k)).trans (hoPullback.lift_fst w)⟩

end Ends

section Pairs

/-- The 2-uple simplicial space `(a, l) ↦ (N(C)_l)^{a + 1}` with discrete levels: the double
category with the arrows of `C` in the second direction, exactly one arrow between any two
objects in the first direction, and exactly one square with given sides in the second
direction. -/
def pairsNerve (C : Type u) [Category.{u} C] : NUpleSimplicialSpace.{u} 2 :=
  (joinFirst 1).obj ((vertexPowers 1).obj
    ((Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙ nerve C ⋙ discrete))

/-- Both ends count. In the 2-uple simplicial space of pairs of chains of the order `0 < 1`, a
point of the level `(1, 1)` of the underlying 2-fold Segal space lies over a pair of identity
arrows: both its source and its target, in the first direction, are degenerate in the second
direction. -/
theorem underlyingSegalCounit_pairsNerve_fin_two_obj_eq
    (p : (((underlyingSegal 2).obj (pairsNerve (Fin 2))).obj
      (op ((consFunctor 1).obj (⦋1⦌, fun _ => ⦋1⦌)))) _⦋0⦌) (v : Fin 2) :
    (((((underlyingSegalCounit 2).app (pairsNerve (Fin 2))).app
        (op ((consFunctor 1).obj (⦋1⦌, fun _ => ⦋1⦌)))).app (op ⦋0⦌) p :
          Fin 2 → (nerve (Fin 2)) _⦋1⦌) v).obj 0 =
      (((((underlyingSegalCounit 2).app (pairsNerve (Fin 2))).app
        (op ((consFunctor 1).obj (⦋1⦌, fun _ => ⦋1⦌)))).app (op ⦋0⦌) p :
          Fin 2 → (nerve (Fin 2)) _⦋1⦌) v).obj 1 := by
  have hZ : HasConstantPaths ((vertexPower.obj (op ⦋1⦌)).obj
      ((pairsNerve (Fin 2)).obj (op ((consFunctor 1).obj (⦋0⦌, fun _ => ⦋1⦌))))) :=
    hasConstantPaths_discrete (Fin 2 → Fin 1 → (nerve (Fin 2)) _⦋1⦌)
  have hc := hZ.hoPullback_condition (firstVertices (pairsNerve (Fin 2)) ⦋1⦌ fun _ => ⦋1⦌)
    (degenerateVertices (pairsNerve (Fin 2)) ⦋1⦌ fun _ => ⦋1⦌)
  have hc' := congrArg (fun t => (ConcreteCategory.hom (t.app (op ⦋0⦌))) p v 0) hc
  rw [underlyingSegalCounit_two_app_app]
  have h0 := congrArg (fun s : (nerve (Fin 2)) _⦋1⦌ => s.obj 0) hc'
  have h1 := congrArg (fun s : (nerve (Fin 2)) _⦋1⦌ => s.obj 1) hc'
  exact h0.trans h1.symm

/-- An arrow of the first direction whose target is not degenerate in the second direction is
discarded, even if its source is: no point of the level `(1, 1)` of the underlying 2-fold Segal
space of the pairs of chains of the order `0 < 1` is sent by the natural map to the pair of the
identity of `0` and the arrow `0 ⟶ 1`. -/
theorem underlyingSegalCounit_pairsNerve_fin_two_ne
    (p : (((underlyingSegal 2).obj (pairsNerve (Fin 2))).obj
      (op ((consFunctor 1).obj (⦋1⦌, fun _ => ⦋1⦌)))) _⦋0⦌) :
    (((underlyingSegalCounit 2).app (pairsNerve (Fin 2))).app
        (op ((consFunctor 1).obj (⦋1⦌, fun _ => ⦋1⦌)))).app (op ⦋0⦌) p ≠
      (![ComposableArrows.mk₁ (𝟙 (0 : Fin 2)),
        ComposableArrows.mk₁ (homOfLE (Fin.zero_le (1 : Fin 2)))] :
          Fin 2 → (nerve (Fin 2)) _⦋1⦌) := by
  intro hp
  have h := underlyingSegalCounit_pairsNerve_fin_two_obj_eq p 1
  rw [hp] at h
  exact absurd h (by decide)

end Pairs


/-! ### Objects, in any number of directions -/

section Objects

/-- In any number of directions the space of objects is kept: the natural map from the
underlying n-fold Segal space of `X` to `X` has a section at the level `(0, …, 0)`, which
chooses constant paths. -/
theorem exists_comp_underlyingSegalCounit_app_zeroIndex (n : ℕ)
    (X : NUpleSimplicialSpace.{u} n) :
    ∃ s : X.obj (op (zeroIndex n)) ⟶ ((underlyingSegal n).obj X).obj (op (zeroIndex n)),
      s ≫ ((underlyingSegalCounit n).app X).app (op (zeroIndex n)) = 𝟙 _ :=
  exists_section_underlyingSegalCounit_zeroIndex n X

/-- In any number of directions every object of `X` is the image of an object of the underlying
n-fold Segal space of `X`. -/
theorem surjective_objMap_underlyingSegalCounit (n : ℕ) (X : NUpleSimplicialSpace.{u} n) :
    Function.Surjective (objMap ((underlyingSegalCounit n).app X)) :=
  objMap_underlyingSegalCounit_surjective n X

/-- Nothing is discarded from a diagram of points, in any number of directions: if every level
of `X` is a terminal simplicial set, the natural map from the underlying n-fold Segal space of
`X` to `X` is an isomorphism. -/
theorem isIso_underlyingSegalCounit_of_forall_isTerminal (n : ℕ)
    (X : NUpleSimplicialSpace.{u} n) (hX : ∀ k, Nonempty (Limits.IsTerminal (X.obj k))) :
    IsIso ((underlyingSegalCounit n).app X) :=
  isIso_underlyingSegalCounit_of_isTerminal n X hX

/-- The underlying n-fold Segal space of the point, the constant diagram on `Δ[0]`, is the
point. -/
theorem isIso_underlyingSegalCounit_const_point (n : ℕ) :
    IsIso ((underlyingSegalCounit n).app (NUpleSimplicialSpace.const n (Δ[0] : SSet.{u}))) :=
  isIso_underlyingSegalCounit_of_isTerminal n _ fun _ => ⟨SSet.stdSimplex.isTerminalObj₀⟩

/-- The source's domain: the levels of an n-uple Segal space with at least one direction are
Kan complexes, so that on it the homotopy fibre products of the construction are formed of Kan
complexes. -/
theorem kanComplex_obj_of_isNUpleSegal (n : ℕ) (X : NUpleSimplicialSpace.{u} (n + 1))
    (hX : IsNUpleSegal X) (k : (Fin (n + 1) → SimplexCategory)ᵒᵖ) : SSet.KanComplex (X.obj k) :=
  hX.kanComplex_obj 0 k.unop

/-- What the construction is for, in any number of directions: the underlying n-fold Segal
space of an n-uple Segal space is an n-fold Segal space. It satisfies the Segal condition in
each direction, and behind a `0` at any place it is essentially constant. -/
theorem isNFoldSegal_underlyingSegal_of_isNUpleSegal :
    ∀ (n : ℕ) (X : NUpleSimplicialSpace.{u} n), IsNUpleSegal X →
      IsNFoldSegal ((underlyingSegal n).obj X)
  | 0, _, _ => ⟨fun i => i.elim0, fun i => i.elim0⟩
  | n + 1, X, hX =>
    isNFoldSegal_underlyingSegal (n + 1) X (fun k => hX.kanComplex_obj 0 k.unop) hX

/-- The construction does not change an n-fold Segal space, in any number of directions: the
natural map from the underlying n-fold Segal space of an n-fold Segal space `X` to `X` is a
weak homotopy equivalence at every level. -/
theorem isWeakEquivalence_underlyingSegalCounit_app_of_isNFoldSegal :
    ∀ (n : ℕ) (X : NUpleSimplicialSpace.{u} n), IsNFoldSegal X →
      ∀ k, IsWeakEquivalence (((underlyingSegalCounit n).app X).app k)
  | 0, _, _, _ => isWeakEquivalence_of_eq_id _ rfl rfl
  | n + 1, X, hX, k =>
    isWeakEquivalence_underlyingSegalCounit_app_app (n + 1) X
      (fun k => hX.1.kanComplex_obj 0 k.unop) hX.2 k

/-- The construction preserves products, as the source says of the functor `U_Seg`: for two
n-uple simplicial spaces `A` and `B`, the comparison map from the underlying n-fold Segal space
of the levelwise product of `A` and `B` to the product of their underlying n-fold Segal spaces,
whose components are induced by the two projections, is an isomorphism. -/
theorem isIso_prodComparison_underlyingSegal_obj (n : ℕ) (A B : NUpleSimplicialSpace.{u} n) :
    IsIso (CartesianMonoidalCategory.prodComparison (underlyingSegal n) A B) :=
  inferInstance

/-- In any number of directions the construction is invariant under levelwise weak homotopy
equivalences of n-uple simplicial spaces whose levels are Kan complexes. -/
theorem isWeakEquivalence_underlyingSegal_map_app_of_kanComplex (n : ℕ)
    {Z Z' : NUpleSimplicialSpace.{u} n} (f : Z ⟶ Z')
    (hZ : ∀ k, SSet.KanComplex (Z.obj k)) (hZ' : ∀ k, SSet.KanComplex (Z'.obj k))
    (hf : ∀ k, IsWeakEquivalence (f.app k)) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (((underlyingSegal n).map f).app k) :=
  isWeakEquivalence_underlyingSegal_map_app n Z Z' f hZ hZ' hf k

/-- The underlying n-fold Segal space of the point is an n-fold Segal space, in any number of
directions. -/
theorem isNFoldSegal_underlyingSegal_const_point (n : ℕ) :
    IsNFoldSegal ((underlyingSegal n).obj (NUpleSimplicialSpace.const n (Δ[0] : SSet.{u}))) :=
  isNFoldSegal_underlyingSegal_of_isTerminal n _ fun _ => ⟨SSet.stdSimplex.isTerminalObj₀⟩

end Objects

/-! ### Three directions: the construction is iterated -/

section Three

variable (X : NUpleSimplicialSpace.{u} 3)

/-- With three directions: restrict the first direction, then take the underlying 2-fold Segal
space of each of the resulting 2-uple simplicial spaces. -/
theorem underlyingSegal_three : underlyingSegal.{u} 3 = splitFirst 2 ⋙ restrictObjects 2 ⋙
      (Functor.whiskeringRight _ _ _).obj (underlyingSegal 2) ⋙ joinFirst 2 := by
  rw [underlyingSegal]

/-- With three directions the levels of the underlying 3-fold Segal space with first index `a`
are those of the underlying 2-fold Segal space of the restricted `X_a`, a 2-uple simplicial
space. -/
theorem underlyingSegal_three_obj_obj (a : SimplexCategory) (K : Fin 2 → SimplexCategory) :
    ((underlyingSegal 3).obj X).obj (op ((consFunctor 2).obj (a, K))) =
      ((underlyingSegal 2).obj (((restrictObjects 2).obj X.curry).obj (op a))).obj (op K) := by
  rw [underlyingSegal_three]
  generalize underlyingSegal.{u} 2 = U
  rfl

/-- Every structure map of the underlying 3-fold Segal space that does not move the first index
and goes between two levels with second index `0` is a weak homotopy equivalence. -/
theorem isWeakEquivalence_underlyingSegal_three_map_of_zero {K K' : Fin 3 → SimplexCategory}
    (φ : K ⟶ K') (h₀ : K 0 = K' 0) (hφ : φ 0 = eqToHom h₀) (h : K 1 = ⦋0⦌) (h' : K' 1 = ⦋0⦌) :
    IsWeakEquivalence (((underlyingSegal 3).obj X).map φ.op) := by
  obtain ⟨a, κ, rfl⟩ : ∃ a κ, K = (consFunctor 2).obj (a, κ) :=
    ⟨K 0, fun j => K j.succ, funext fun i => Fin.cases rfl (fun _ => rfl) i⟩
  obtain ⟨a', κ', rfl⟩ : ∃ a' κ', K' = (consFunctor 2).obj (a', κ') :=
    ⟨K' 0, fun j => K' j.succ, funext fun i => Fin.cases rfl (fun _ => rfl) i⟩
  obtain rfl : a = a' := h₀
  obtain ⟨ψ, rfl⟩ : ∃ ψ : κ ⟶ κ', φ = (consFunctor 2).map ((𝟙 a, ψ) :
      ((a, κ) : SimplexCategory × (Fin 2 → SimplexCategory)) ⟶ (a, κ')) :=
    ⟨fun j => φ j.succ, funext fun i => Fin.cases hφ (fun _ => rfl) i⟩
  rw [underlyingSegal_three]
  generalize hU : underlyingSegal.{u} 2 = U
  have hw : IsWeakEquivalence ((U.obj (((restrictObjects 2).obj X.curry).obj (op a))).map ψ.op) :=
    hU ▸ isWeakEquivalence_underlyingSegal_two_map_of_zero _ ψ h h'
  show IsWeakEquivalence ((((restrictObjects 2).obj X.curry ⋙ U).map (𝟙 (op a))).app (op κ') ≫
    (U.obj (((restrictObjects 2).obj X.curry).obj (op a))).map ψ.op)
  rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
  exact hw

/-- The underlying 3-fold Segal space of every 3-uple simplicial space is essentially constant
behind a `0` at the second place: the second direction has been restricted as well. -/
theorem isEssentiallyConstant_freezeFunctor_one_underlyingSegal_three
    (k : Fin 3 → SimplexCategory) :
    IsEssentiallyConstant ((freezeFunctor 1 k).op ⋙ (underlyingSegal 3).obj X) := by
  intro l
  have key : ∀ (F : (Fin 3 → SimplexCategory) ⥤ SimplexCategory)
      (hF : F = (Functor.const _).obj (k 0)),
      F.map (toZero l) = eqToHom (by rw [hF]; rfl) := by
    rintro F rfl
    rfl
  have h₀ : (freezeFunctor 1 k).obj l 0 = (freezeFunctor 1 k).obj (zeroIndex 3) 0 :=
    (freezeFunctor_obj_apply 1 k l 0).trans (freezeFunctor_obj_apply 1 k _ 0).symm
  have hφ : (freezeFunctor 1 k).map (toZero l) 0 = eqToHom h₀ :=
    key (if (0 : Fin 3) < 1 then (Functor.const _).obj (k 0)
      else if (0 : Fin 3) = 1 then (Functor.const _).obj ⦋0⦌
      else Pi.eval (fun _ : Fin 3 => SimplexCategory) 0) (if_pos (by decide))
  have h1 : (freezeFunctor 1 k).obj l 1 = ⦋0⦌ := (freezeFunctor_obj_apply 1 k l 1).trans (by simp)
  have h1' : (freezeFunctor 1 k).obj (zeroIndex 3) 1 = ⦋0⦌ :=
    (freezeFunctor_obj_apply 1 k (zeroIndex 3) 1).trans (by simp)
  have hh := isWeakEquivalence_underlyingSegal_three_map_of_zero X
    ((freezeFunctor 1 k).map (toZero l)) h₀ hφ h1 h1'
  dsimp only [Functor.comp_obj, Functor.comp_map, Functor.op_obj, Functor.op_map, unop_op,
    Quiver.Hom.unop_op]
  exact hh

/-- The 3-uple simplicial space `chaoticDeloop` has one object, the integers as 1-morphisms of
the first direction, and one arrow of the third direction between any two of these
1-morphisms. Its degeneracy from the level `(1, 0, 0)` to the level `(1, 0, 1)` is not a weak
homotopy equivalence: not every arrow between 1-morphisms is an identity. -/
theorem not_isWeakEquivalence_chaoticDeloop_map_freezeFunctor_one :
    ¬ IsWeakEquivalence (chaoticDeloop.map
      ((freezeFunctor 1 fun _ => ⦋1⦌).map (toZero fun _ : Fin 3 => ⦋1⦌)).op) := by
  refine not_isWeakEquivalence_chaoticDeloop_map _ ?_ ?_ ?_
  · rw [freezeFunctor_obj_apply]
    rfl
  · rw [freezeFunctor_obj_apply]
    exact one_ne_zero
  · rw [freezeFunctor_obj_apply]
    exact one_ne_zero

/-- So `chaoticDeloop` is not essentially constant behind a `0` at the second place, although
all its levels with first index `0` are points. -/
theorem not_isEssentiallyConstant_freezeFunctor_one_chaoticDeloop :
    ¬ IsEssentiallyConstant ((freezeFunctor 1 fun _ => ⦋1⦌).op ⋙ chaoticDeloop) := by
  intro h
  have hw := h fun _ => ⦋1⦌
  dsimp only [Functor.comp_obj, Functor.comp_map, Functor.op_obj, Functor.op_map, unop_op,
    Quiver.Hom.unop_op] at hw
  exact not_isWeakEquivalence_chaoticDeloop_map_freezeFunctor_one hw

/-- The iteration discards something that the step in the first direction keeps. All levels of
`chaoticDeloop` with first index `0` are points, so the step in the first direction changes
nothing up to weak equivalence; and yet the natural map from the underlying 3-fold Segal space
of `chaoticDeloop` is not a levelwise weak homotopy equivalence: the arrows of the third
direction between 1-morphisms of the first are forgotten when the second direction is
restricted. -/
theorem not_forall_isWeakEquivalence_underlyingSegalCounit_chaoticDeloop :
    ¬ ∀ K : Fin 3 → SimplexCategory,
      IsWeakEquivalence (((underlyingSegalCounit 3).app chaoticDeloop).app (op K)) := by
  intro hε
  have hw := isEssentiallyConstant_freezeFunctor_one_underlyingSegal_three chaoticDeloop
    (fun _ => ⦋1⦌) (fun _ => ⦋1⦌)
  have hn := ((underlyingSegalCounit 3).app chaoticDeloop).naturality
    ((freezeFunctor 1 fun _ => ⦋1⦌).map (toZero fun _ : Fin 3 => ⦋1⦌)).op
  dsimp only [Functor.id_obj, Functor.id_map] at hn
  dsimp only [Functor.comp_obj, Functor.comp_map, Functor.op_obj, Functor.op_map, unop_op,
    Quiver.Hom.unop_op] at hw
  refine not_isWeakEquivalence_chaoticDeloop_map_freezeFunctor_one
    (IsWeakEquivalence.of_comp_left (hε _) ?_)
  rw [← hn]
  exact hw.comp (hε _)

end Three

/-! ### Three directions, Kan levels: the first column -/

section ThreeKan

/-- A point of the degree `0` of a simplicial object `S` in n-uple simplicial spaces is its own
only vertex: the vertex map of `S_0` is an isomorphism onto the 1-fold power of `S_0`. -/
theorem isIso_vertexMaps_app_zero {n : ℕ} (S : SimplicialObject (NUpleSimplicialSpace.{u} n))
    (κ : Fin n → SimplexCategory) :
    IsIso ((((vertexMaps n).app S).app (op ⦋0⦌)).app (op κ)) := by
  have h : ∀ v : Fin 1, S.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ v).op = 𝟙 _ := fun v => by
    rw [SimplexCategory.hom_zero_zero (SimplexCategory.const ⦋0⦌ ⦋0⦌ v)]
    exact S.map_id _
  refine ⟨⟨{ app := fun d => ↾fun s => s 0 }, ?_, ?_⟩⟩
  · refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
    exact congrArg (fun t => (ConcreteCategory.hom ((t.app (op κ)).app d)) x) (h 0)
  · refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun s => funext fun v => ?_)
    obtain rfl : v = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact congrArg (fun t => (ConcreteCategory.hom ((t.app (op κ)).app d)) (s 0)) (h 0)

/-- In any number of directions, the step in the first direction makes the degree `0` of a
simplicial object `S` homotopically constant: every structure map of the new `S_0` is a weak
homotopy equivalence, whatever `S` is. -/
theorem isWeakEquivalence_restrictObjects_obj_zero_map {n : ℕ}
    (S : SimplicialObject (NUpleSimplicialSpace.{u} n)) {κ κ' : Fin n → SimplexCategory}
    (ψ : κ ⟶ κ') :
    IsWeakEquivalence ((((restrictObjects n).obj S).obj (op ⦋0⦌)).map ψ.op) := by
  have := isIso_vertexMaps_app_zero S κ
  have := isIso_vertexMaps_app_zero S κ'
  have e : (((restrictObjects n).obj S).obj (op ⦋0⦌)).map ψ.op ≫
      hoPullback.snd ((((vertexMaps n).app S).app (op ⦋0⦌)).app (op κ))
        ((vertexPower.obj (op ⦋0⦌)).map ((S.obj (op ⦋0⦌)).map (toZero κ).op)) =
      hoPullback.snd ((((vertexMaps n).app S).app (op ⦋0⦌)).app (op κ'))
        ((vertexPower.obj (op ⦋0⦌)).map ((S.obj (op ⦋0⦌)).map (toZero κ').op)) := by
    dsimp only [restrictObjects, Functor.curry_obj_obj_map, Functor.curry_obj_obj_obj]
    refine (hoPullbackFunctor_map_snd _ _ _).trans ?_
    exact Category.comp_id _
  refine IsWeakEquivalence.of_comp_right (isWeakEquivalence_hoPullback_snd_of_isIso
    ((((vertexMaps n).app S).app (op ⦋0⦌)).app (op κ))
    ((vertexPower.obj (op ⦋0⦌)).map ((S.obj (op ⦋0⦌)).map (toZero κ).op))) ?_
  rw [e]
  exact isWeakEquivalence_hoPullback_snd_of_isIso _ _

variable (X : NUpleSimplicialSpace.{u} 3)

/-- The levels of the step in the first direction of a 3-uple simplicial space with Kan levels
are Kan complexes. -/
theorem kanComplex_restrictObjects_curry_obj_obj
    (hK : ∀ K : Fin 3 → SimplexCategory, SSet.KanComplex (X.obj (op K))) (a : SimplexCategory)
    (κ : Fin 2 → SimplexCategory) :
    SSet.KanComplex ((((restrictObjects 2).obj X.curry).obj (op a)).obj (op κ)) := by
  have := hK ((consFunctor 2).obj (a, κ))
  have := hK ((consFunctor 2).obj (⦋0⦌, κ))
  have := hK ((consFunctor 2).obj (⦋0⦌, zeroIndex 2))
  have := kanComplex_vertexPower (op a) (X.obj (op ((consFunctor 2).obj (⦋0⦌, κ))))
  have := kanComplex_vertexPower (op a) (X.obj (op ((consFunctor 2).obj (⦋0⦌, zeroIndex 2))))
  let f : X.obj (op ((consFunctor 2).obj (a, κ))) ⟶
      (vertexPower.obj (op a)).obj (X.obj (op ((consFunctor 2).obj (⦋0⦌, κ)))) :=
    (((vertexMaps 2).app X.curry).app (op a)).app (op κ)
  let g : (vertexPower.obj (op a)).obj (X.obj (op ((consFunctor 2).obj (⦋0⦌, zeroIndex 2)))) ⟶
      (vertexPower.obj (op a)).obj (X.obj (op ((consFunctor 2).obj (⦋0⦌, κ)))) :=
    (vertexPower.obj (op a)).map ((X.curry.obj (op ⦋0⦌)).map (toZero κ).op)
  exact kanComplex_hoPullback f g

/-- For Kan levels, the underlying 2-fold Segal space of the restricted `X_0` is homotopically
constant: all its structure maps are weak homotopy equivalences. -/
theorem isWeakEquivalence_underlyingSegal_two_restrictObjects_zero_map
    (hK : ∀ K : Fin 3 → SimplexCategory, SSet.KanComplex (X.obj (op K)))
    {κ κ' : Fin 2 → SimplexCategory} (ψ : κ ⟶ κ') :
    IsWeakEquivalence (((underlyingSegal 2).obj
      (((restrictObjects 2).obj X.curry).obj (op ⦋0⦌))).map ψ.op) := by
  have hε := (forall_isWeakEquivalence_underlyingSegalCounit_two_iff
    (((restrictObjects 2).obj X.curry).obj (op ⦋0⦌))
    (fun K => kanComplex_restrictObjects_curry_obj_obj X hK ⦋0⦌ K)).2 (fun k l => by
      dsimp only [Functor.comp_obj, Functor.comp_map, Functor.op_obj, Functor.op_map, unop_op,
        Quiver.Hom.unop_op]
      exact isWeakEquivalence_restrictObjects_obj_zero_map X.curry _)
  have hn := ((underlyingSegalCounit 2).app
    (((restrictObjects 2).obj X.curry).obj (op ⦋0⦌))).naturality ψ.op
  dsimp only [Functor.id_obj, Functor.id_map] at hn
  refine IsWeakEquivalence.of_comp_right (hε κ) ?_
  rw [hn]
  exact (hε κ').comp (isWeakEquivalence_restrictObjects_obj_zero_map X.curry ψ)

/-- For Kan levels, every structure map of the underlying 3-fold Segal space between two levels
with first index `0` is a weak homotopy equivalence. -/
theorem isWeakEquivalence_underlyingSegal_three_map_of_zero_zero
    (hK : ∀ K : Fin 3 → SimplexCategory, SSet.KanComplex (X.obj (op K)))
    {K K' : Fin 3 → SimplexCategory} (φ : K ⟶ K') (h : K 0 = ⦋0⦌) (h' : K' 0 = ⦋0⦌) :
    IsWeakEquivalence (((underlyingSegal 3).obj X).map φ.op) := by
  obtain ⟨κ, rfl⟩ : ∃ κ, K = (consFunctor 2).obj (⦋0⦌, κ) :=
    ⟨fun j => K j.succ, funext fun i => Fin.cases h (fun _ => rfl) i⟩
  obtain ⟨κ', rfl⟩ : ∃ κ', K' = (consFunctor 2).obj (⦋0⦌, κ') :=
    ⟨fun j => K' j.succ, funext fun i => Fin.cases h' (fun _ => rfl) i⟩
  obtain ⟨ψ, rfl⟩ : ∃ ψ : κ ⟶ κ', φ = (consFunctor 2).map ((𝟙 ⦋0⦌, ψ) :
      ((⦋0⦌, κ) : SimplexCategory × (Fin 2 → SimplexCategory)) ⟶ (⦋0⦌, κ')) :=
    ⟨fun j => φ j.succ, funext fun i =>
      Fin.cases (SimplexCategory.hom_zero_zero _) (fun _ => rfl) i⟩
  rw [underlyingSegal_three]
  generalize hU : underlyingSegal.{u} 2 = U
  have hw : IsWeakEquivalence
      ((U.obj (((restrictObjects 2).obj X.curry).obj (op ⦋0⦌))).map ψ.op) :=
    hU ▸ isWeakEquivalence_underlyingSegal_two_restrictObjects_zero_map X hK ψ
  show IsWeakEquivalence ((((restrictObjects 2).obj X.curry ⋙ U).map (𝟙 (op ⦋0⦌))).app (op κ') ≫
    (U.obj (((restrictObjects 2).obj X.curry).obj (op ⦋0⦌))).map ψ.op)
  rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
  exact hw

/-- The underlying 3-fold Segal space of a 3-uple simplicial space with Kan levels satisfies
the globularity clause of the n-fold Segal condition at every place: behind a `0` at the first,
the second or the third place it is essentially constant. -/
theorem isEssentiallyConstant_freezeFunctor_underlyingSegal_three
    (hK : ∀ K : Fin 3 → SimplexCategory, SSet.KanComplex (X.obj (op K))) (i : Fin 3)
    (k : Fin 3 → SimplexCategory) :
    IsEssentiallyConstant ((freezeFunctor i k).op ⋙ (underlyingSegal 3).obj X) := by
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = Fin.last 2 := by
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · intro l
    have h := isWeakEquivalence_underlyingSegal_three_map_of_zero_zero X hK
      ((freezeFunctor 0 k).map (toZero l))
      ((freezeFunctor_obj_apply 0 k l 0).trans (by simp))
      ((freezeFunctor_obj_apply 0 k (zeroIndex 3) 0).trans (by simp))
    dsimp only [Functor.comp_obj, Functor.comp_map, Functor.op_obj, Functor.op_map, unop_op,
      Quiver.Hom.unop_op]
    exact h
  · exact isEssentiallyConstant_freezeFunctor_one_underlyingSegal_three X k
  · exact isEssentiallyConstant_freeze_last _ k

/-- What the construction is for, when `n = 3`: the underlying 3-fold Segal space of a 3-uple
Segal space is a 3-fold Segal space. -/
theorem isNFoldSegal_underlyingSegal_three (hX : IsNUpleSegal X) :
    IsNFoldSegal ((underlyingSegal 3).obj X) :=
  ⟨isNUpleSegal_underlyingSegal 3 X (fun k => hX.kanComplex_obj 0 k.unop) hX,
    fun i k => isEssentiallyConstant_freezeFunctor_underlyingSegal_three X
      (hX.kanComplex_obj 0) i k⟩

end ThreeKan

end HigherCat
