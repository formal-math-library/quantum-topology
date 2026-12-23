import Canon.HigherCat.DwyerKan.Witnesses.DwyerKanSegal
import Canon.HigherCat.DwyerKan.Witnesses.FullyFaithfulComplete
import Canon.Lemmas.HigherCat.SegalComposition

/-!
# Dwyer–Kan equivalences of complete n-fold Segal spaces

A Dwyer–Kan equivalence between complete n-fold Segal spaces is a weak homotopy equivalence at
every level. The proof is by induction on `n`. One level down it says that the maps of spaces of
arrows are levelwise weak homotopy equivalences; on the levels `X_{•, 0, …, 0}`, a complete Segal
space, this makes the map on the space of objects one; essential constancy carries it to the
levels `X_{0, k}`, the homotopy fibres to the levels `X_{1, k}`, and the Segal condition to all.

## Main statements

* `HigherCat.IsDwyerKanEquivalence.isWeakEquivalence_app_of_isCompleteNFoldSegal`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

open NUpleSimplicialSpace

variable {n : ℕ}

/-- Every point of the space of objects of the simplicial space of levels `X_{m, 0, …, 0}` is an
object of `X`. -/
theorem objZero_surjective (X : NUpleSimplicialSpace.{u} (n + 1)) :
    Function.Surjective X.objZero := by
  let g : zeroIndex (n + 1) ⟶ (consFunctor n).obj (⦋0⦌, zeroIndex n) :=
    fun i => Fin.cases (𝟙 _) (fun _ => 𝟙 _) i
  have hg : toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n)) ≫ g = 𝟙 _ :=
    funext (Fin.cases (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _)
      fun _ => Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _)
  intro a
  refine ⟨(X.map g.op).app (op ⦋0⦌) a, ?_⟩
  have h : X.map g.op ≫ X.map (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op = 𝟙 _ := by
    rw [← X.map_comp, ← op_comp, hg, op_id, X.map_id]
  exact congrArg (fun φ => φ.app (op ⦋0⦌) a) h

/-- The levels `X_{0, k}` of an (n+1)-fold Segal space are essentially constant in `k`. -/
theorem IsNFoldSegal.isEssentiallyConstant_curry_zero {X : NUpleSimplicialSpace.{u} (n + 1)}
    (h : IsNFoldSegal X) : IsEssentiallyConstant (X.curry _⦋0⦌) := by
  have e : frontIndex (n := n) ⦋0⦌ = consAt n ⦋0⦌ :=
    Functor.pi_ext _ _ fun i => Fin.cases rfl (fun _ => rfl) i
  have h' := ((isNFoldSegal_succ_iff X).1 h).2.2
  rw [atFirstIndex, e] at h'
  exact h'

/-- The map of simplicial spaces of levels `X_{m, 0, …, 0}` induced by a map `f` carries the
point of an object to the point of its image. -/
theorem objZero_objMap {X Y : NUpleSimplicialSpace.{u} (n + 1)} (f : X ⟶ Y) (x : X.Obj) :
    Y.objZero (objMap f x) =
      ((Functor.whiskerRight (curryMap f) ((evaluation _ _).obj (op (zeroIndex n)))).app
        (op ⦋0⦌)).app (op ⦋0⦌) (X.objZero x) :=
  (congrArg (fun t => t.app (op ⦋0⦌) x)
    (f.naturality (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op)).symm

/-- The map induced on spaces of arrows is, at the level `(0, …, 0)`, the map of spaces of arrows
of the simplicial spaces of levels `X_{m, 0, …, 0}`. -/
theorem isWeakEquivalence_mapSpace_map_of_homSpaceMap {X Y : NUpleSimplicialSpace.{u} (n + 1)}
    (f : X ⟶ Y) (x y : X.Obj)
    (h : IsWeakEquivalence ((homSpaceMap f x y).app (op (zeroIndex n)))) :
    IsWeakEquivalence (mapSpace.map (Functor.whiskerRight (curryMap f)
      ((evaluation _ _).obj (op (zeroIndex n)))) (X.objZero x) (X.objZero y)) := by
  have key : ∀ {A B C A' B' C' : SSet.{u}} {a : A ⟶ C} {b : B ⟶ C} {a' : A' ⟶ C'}
      {b₁ b₂ : B' ⟶ C'} (α : A ⟶ A') (β : B ⟶ B') (γ : C ⟶ C') (ha : a ≫ γ = α ≫ a')
      (hb₁ : b ≫ γ = β ≫ b₁) (hb₂ : b ≫ γ = β ≫ b₂), b₁ = b₂ →
      IsWeakEquivalence (hoPullback.map α β γ ha hb₁) →
      IsWeakEquivalence (hoPullback.map α β γ ha hb₂) := by
    rintro A B C A' B' C' a b a' b₁ b₂ α β γ ha hb₁ hb₂ rfl h
    exact h
  have e : (lift (Y.objPoint (objMap f x)) (Y.objPoint (objMap f y))).app (op (zeroIndex n)) =
      lift (SSet.const (((Functor.whiskerRight (curryMap f)
          ((evaluation _ _).obj (op (zeroIndex n)))).app (op ⦋0⦌)).app (op ⦋0⦌) (X.objZero x)))
        (SSet.const (((Functor.whiskerRight (curryMap f)
          ((evaluation _ _).obj (op (zeroIndex n)))).app (op ⦋0⦌)).app (op ⦋0⦌)
            (X.objZero y))) := by
    rw [← objZero_objMap f x, ← objZero_objMap f y]
    rfl
  dsimp only [homSpaceMap, hoPullbackFunctor.map] at h
  exact key _ (𝟙 Δ[0]) _ _ _ _ e h

/-- A Dwyer–Kan equivalence between complete n-fold Segal spaces is a weak homotopy equivalence
at every level. -/
theorem IsDwyerKanEquivalence.isWeakEquivalence_app_of_isCompleteNFoldSegal : ∀ {n : ℕ}
    {X Y : NUpleSimplicialSpace.{u} n} {f : X ⟶ Y}, IsDwyerKanEquivalence f →
      IsCompleteNFoldSegal X → IsCompleteNFoldSegal Y → ∀ K, IsWeakEquivalence (f.app K)
  | 0, X, Y, f, hf, _, _, K => by
    obtain rfl : K = op (zeroIndex 0) := congrArg op (Subsingleton.elim K.unop _)
    exact hf
  | n + 1, X, Y, f, hf, hX, hY, K => by
    have ih : ∀ (x y : X.Obj) k, IsWeakEquivalence ((homSpaceMap f x y).app k) := fun x y =>
      IsDwyerKanEquivalence.isWeakEquivalence_app_of_isCompleteNFoldSegal (hf.2 x y)
        (isCompleteNFoldSegal_homSpace hX x y) (isCompleteNFoldSegal_homSpace hY _ _)
    let φ : ∀ k : Fin n → SimplexCategory,
        X.curry ⋙ (evaluation _ _).obj (op k) ⟶ Y.curry ⋙ (evaluation _ _).obj (op k) :=
      fun k => Functor.whiskerRight (curryMap f) ((evaluation _ _).obj (op k))
    -- the space of objects
    have h00 : IsWeakEquivalence ((φ (zeroIndex n)).app (op ⦋0⦌)) := by
      refine isWeakEquivalence_app_zero_of_isCompleteSegalSpace (isCompleteSegalSpace_zeroSlice hX)
        (isCompleteSegalSpace_zeroSlice hY) (φ (zeroIndex n)) (fun a b => ?_) ?_
      · obtain ⟨x, rfl⟩ := objZero_surjective X a
        obtain ⟨y, rfl⟩ := objZero_surjective X b
        exact isWeakEquivalence_mapSpace_map_of_homSpaceMap f x y (ih x y _)
      · intro q
        obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective q
        obtain ⟨y, rfl⟩ := objZero_surjective Y a
        obtain ⟨x, hx⟩ := hf.1 y
        refine ⟨SSet.π₀.mk (X.objZero x), ?_⟩
        rw [SSet.mapπ₀_mk]
        refine Eq.trans (congrArg SSet.π₀.mk ?_) ((π₀_mk_objZero_eq_iff Y _ _).2
          ((isEquivalentObj_iff_of_isCompleteNFoldSegal hY _ _).1 hx))
        exact (objZero_objMap f x).symm
    -- the levels with first index `0`
    have cX : IsEssentiallyConstant (X.curry _⦋0⦌) := hX.1.isEssentiallyConstant_curry_zero
    have cY : IsEssentiallyConstant (Y.curry _⦋0⦌) := hY.1.isEssentiallyConstant_curry_zero
    have h0 : ∀ k : Fin n → SimplexCategory,
        IsWeakEquivalence (((curryMap f).app (op ⦋0⦌)).app (op k)) := fun k => by
      refine IsWeakEquivalence.of_comp_left (cX k) ?_
      rw [((curryMap f).app (op ⦋0⦌)).naturality (toZero k).op]
      exact IsWeakEquivalence.comp h00 (cY k)
    -- the levels with first index `1`
    have h1 : ∀ k : Fin n → SimplexCategory,
        IsWeakEquivalence (((curryMap f).app (op ⦋1⦌)).app (op k)) := fun k => by
      have : SSet.KanComplex ((X.curry _⦋1⦌).obj (op k)) := hX.2.1 _
      have : SSet.KanComplex ((X.curry _⦋0⦌).obj (op k)) := hX.2.1 _
      have : SSet.KanComplex ((Y.curry _⦋1⦌).obj (op k)) := hY.2.1 _
      have : SSet.KanComplex ((Y.curry _⦋0⦌).obj (op k)) := hY.2.1 _
      have : SSet.KanComplex ((X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌).obj (op k)) :=
        kanComplex_tensor ((X.curry _⦋0⦌).obj (op k)) ((X.curry _⦋0⦌).obj (op k))
      have : SSet.KanComplex ((Y.curry _⦋0⦌ ⊗ Y.curry _⦋0⦌).obj (op k)) :=
        kanComplex_tensor ((Y.curry _⦋0⦌).obj (op k)) ((Y.curry _⦋0⦌).obj (op k))
      refine isWeakEquivalence_of_hoFibres
        (e := (lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app (op k))
        (e' := (lift (Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          (Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app (op k))
        (g := ((curryMap f).app (op ⦋0⦌) ⊗ₘ (curryMap f).app (op ⦋0⦌)).app (op k))
        (isWeakEquivalence_tensorHom (h0 k) (h0 k))
        (NatTrans.congr_app (by ext : 1 <;> simp :
          lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
              (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) ≫
            ((curryMap f).app (op ⦋0⦌) ⊗ₘ (curryMap f).app (op ⦋0⦌)) =
          (curryMap f).app (op ⦋1⦌) ≫ lift (Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
              (Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)) (op k)) ?_
      rintro ⟨a, b⟩
      have hsurj : ∀ a : ((X.curry _⦋0⦌).obj (op k)) _⦋0⦌, ∃ x : X.Obj,
          SSet.π₀.mk a = SSet.π₀.mk
            ((X.map (toZero ((consFunctor n).obj (⦋0⦌, k))).op).app (op ⦋0⦌) x) := fun a => by
        obtain ⟨q, hq⟩ := (cX k).bijective_mapπ₀.2 (SSet.π₀.mk a)
        obtain ⟨a₀, rfl⟩ := SSet.π₀.mk_surjective q
        obtain ⟨x, rfl⟩ := objZero_surjective X a₀
        refine ⟨x, hq.symm.trans ?_⟩
        refine (SSet.mapπ₀_mk _ _).trans
          (congrArg SSet.π₀.mk (congrArg (fun t => t.app (op ⦋0⦌) x) (?_ :
          X.map (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op ≫
            (X.curry _⦋0⦌).map (toZero k).op =
          X.map (toZero ((consFunctor n).obj (⦋0⦌, k))).op)))
        exact (X.map_comp _ _).symm.trans
          (congrArg X.map (Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _)))
      obtain ⟨x, hx⟩ := hsurj a
      obtain ⟨y, hy⟩ := hsurj b
      exact ⟨(_, _), π₀_mk_prod_eq hx hy, (lift (X.objPoint x) (X.objPoint y)).app (op k), _,
        NatTrans.congr_app (by ext : 1 <;> simp [objPoint_comp_curryMap] :
          lift (X.objPoint x) (X.objPoint y) ≫
            ((curryMap f).app (op ⦋0⦌) ⊗ₘ (curryMap f).app (op ⦋0⦌)) =
          𝟙 _ ≫ lift (Y.objPoint (objMap f x)) (Y.objPoint (objMap f y))) (op k),
        rfl, ih x y (op k)⟩
    -- every level
    obtain ⟨k, rfl⟩ : ∃ k, K = op k := ⟨K.unop, rfl⟩
    obtain ⟨a, k, rfl⟩ : ∃ a k', k = (consFunctor n).obj (a, k') :=
      ⟨k 0, Fin.tail k, funext (Fin.cases rfl fun _ => rfl)⟩
    induction a using SimplexCategory.rec with | _ m => ?_
    exact isWeakEquivalence_app_of_isSegalSpace (hX.1.1.isSegalSpace_curry_comp_evaluation k)
      (hY.1.1.isSegalSpace_curry_comp_evaluation k) (φ k) (h0 k) (h1 k) m

end HigherCat
