import Canon.Bridge.Proofs.HigherCat.PointedMorita.Induction.CartesianSquares
import Canon.Lemmas.HigherCat.HomotopyPullback
import Canon.Lemmas.HigherCat.UnderlyingSegalIdempotent

/-!
# The underlying n-fold Segal space preserves homotopy cartesian squares

A commuting square of simplicial sets with Kan complexes at its corners is homotopy cartesian
when its comparison map to the homotopy fibre product is a weak homotopy equivalence. Homotopy
fibre products and powers take three such squares, respectively one, to such a square, hence so
does the step in the first direction and, by induction, the underlying n-fold Segal space, level
by level.

## Main statements

* `HigherCat.Bridge.preservesHomotopyCartesian_underlyingSegal`: the underlying n-fold Segal
  space.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge

variable {n : ℕ}

/-- The step in the first direction takes levelwise homotopy cartesian squares to levelwise
homotopy cartesian squares. -/
theorem isHomotopyPullback_restrictObjects_map
    {P A B C : SimplicialObject (NUpleSimplicialSpace.{u} n)} {p : P ⟶ A} {q : P ⟶ B} {f : A ⟶ C}
    {g : B ⟶ C} (w : p ≫ f = q ≫ g) (hP : ∀ a k, SSet.KanComplex ((P.obj a).obj k))
    (hA : ∀ a k, SSet.KanComplex ((A.obj a).obj k)) (hB : ∀ a k, SSet.KanComplex ((B.obj a).obj k))
    (hC : ∀ a k, SSet.KanComplex ((C.obj a).obj k))
    (h : ∀ a k, IsHomotopyPullback ((p.app a).app k) ((q.app a).app k) ((f.app a).app k)
      ((g.app a).app k))
    (a : SimplexCategoryᵒᵖ) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    IsHomotopyPullback ((((restrictObjects n).map p).app a).app k)
      ((((restrictObjects n).map q).app a).app k) ((((restrictObjects n).map f).app a).app k)
      ((((restrictObjects n).map g).app a).app k) := by
  have := hP
  have := hA
  have := hB
  have := hC
  have kv := fun (W : SimplicialObject (NUpleSimplicialSpace.{u} n))
      (hW : ∀ a k, SSet.KanComplex ((W.obj a).obj k)) (l : (Fin n → SimplexCategory)ᵒᵖ) =>
    have := hW (op ⦋0⦌) l
    kanComplex_vertexPower a ((W.obj (op ⦋0⦌)).obj l)
  have := kv P hP
  have := kv A hA
  have := kv B hB
  have := kv C hC
  have kR := fun (W : SimplicialObject (NUpleSimplicialSpace.{u} n))
      (hW : ∀ a k, SSet.KanComplex ((W.obj a).obj k)) =>
    kanComplex_restrictObjects_obj_obj W hW a k
  have := kR A hA
  have := kR B hB
  have := kR C hC
  have wv : ∀ l, (vertexPower.obj a).map ((p.app (op ⦋0⦌)).app l) ≫
      (vertexPower.obj a).map ((f.app (op ⦋0⦌)).app l) =
        (vertexPower.obj a).map ((q.app (op ⦋0⦌)).app l) ≫
          (vertexPower.obj a).map ((g.app (op ⦋0⦌)).app l) := fun l => by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (fun t => (vertexPower.obj a).map ((t.app (op ⦋0⦌)).app l)) w
  obtain ⟨hfp, hgp, ep⟩ := restrictObjects_map_app_app A p a k
  obtain ⟨hff, hgf, ef⟩ := restrictObjects_map_app_app C f a k
  obtain ⟨hfq, hgq, eq⟩ := restrictObjects_map_app_app B q a k
  obtain ⟨hfg, hgg, eg⟩ := restrictObjects_map_app_app C g a k
  have wR : (((restrictObjects n).map p).app a).app k ≫ (((restrictObjects n).map f).app a).app k =
      (((restrictObjects n).map q).app a).app k ≫ (((restrictObjects n).map g).app a).app k :=
    congrArg (fun t => (t.app a).app k) (((restrictObjects n).map_comp p f).symm.trans
      ((congrArg (restrictObjects n).map w).trans ((restrictObjects n).map_comp q g)))
  have w' : hoPullback.map _ _ _ hfp hgp ≫ hoPullback.map _ _ _ hff hgf =
      hoPullback.map _ _ _ hfq hgq ≫ hoPullback.map _ _ _ hfg hgg :=
    ((congrArg₂ (· ≫ ·) ep ef).symm.trans wR).trans (congrArg₂ (· ≫ ·) eq eg)
  have key := isWeakEquivalence_lift_hoPullback_map (X := (P.obj a).obj k)
    (X₁ := (A.obj a).obj k) (X₂ := (B.obj a).obj k) (X₀ := (C.obj a).obj k)
    (Z := (vertexPower.obj a).obj ((P.obj (op ⦋0⦌)).obj k))
    (Z₁ := (vertexPower.obj a).obj ((A.obj (op ⦋0⦌)).obj k))
    (Z₂ := (vertexPower.obj a).obj ((B.obj (op ⦋0⦌)).obj k))
    (Z₀ := (vertexPower.obj a).obj ((C.obj (op ⦋0⦌)).obj k)) hfp hgp hfq hgq hff hgf hfg hgg
    (h a k).isWeakEquivalence_lift
    (isWeakEquivalence_lift_vertexPower_map a
      (h (op ⦋0⦌) (op (zeroIndex n))).isWeakEquivalence_lift (wv _))
    (isWeakEquivalence_lift_vertexPower_map a (h (op ⦋0⦌) k).isWeakEquivalence_lift (wv k)) w'
  refine .of_isWeakEquivalence_lift wR ?_
  revert wR
  rw [ep, ef, eq, eg]
  exact fun _ => key

/-- A square of maps joined from maps of simplicial objects is homotopy cartesian at a level when
the square of these maps is so at the indices that make up the level. -/
theorem isHomotopyPullback_joinFirst_map {P A B C : SimplicialObject (NUpleSimplicialSpace.{u} n)}
    (p : P ⟶ A) (q : P ⟶ B) (f : A ⟶ C) (g : B ⟶ C) (k : (Fin (n + 1) → SimplexCategory)ᵒᵖ)
    (h : IsHomotopyPullback ((p.app (op (k.unop 0))).app (op fun j => k.unop j.succ))
      ((q.app (op (k.unop 0))).app (op fun j => k.unop j.succ))
      ((f.app (op (k.unop 0))).app (op fun j => k.unop j.succ))
      ((g.app (op (k.unop 0))).app (op fun j => k.unop j.succ))) :
    IsHomotopyPullback (((joinFirst n).map p).app k) (((joinFirst n).map q).app k)
      (((joinFirst n).map f).app k) (((joinFirst n).map g).app k) :=
  h

/-- A functor `F` of n-uple simplicial spaces keeps levelwise homotopy cartesian squares of
diagrams of Kan complexes. -/
def PreservesHomotopyCartesian (F : NUpleSimplicialSpace.{u} n ⥤ NUpleSimplicialSpace.{u} n) :
    Prop :=
  ∀ ⦃P A B C : NUpleSimplicialSpace.{u} n⦄ ⦃p : P ⟶ A⦄ ⦃q : P ⟶ B⦄ ⦃f : A ⟶ C⦄ ⦃g : B ⟶ C⦄,
    p ≫ f = q ≫ g → (∀ k, SSet.KanComplex (P.obj k)) → (∀ k, SSet.KanComplex (A.obj k)) →
    (∀ k, SSet.KanComplex (B.obj k)) → (∀ k, SSet.KanComplex (C.obj k)) →
    (∀ k, IsHomotopyPullback (p.app k) (q.app k) (f.app k) (g.app k)) →
    ∀ k, IsHomotopyPullback ((F.map p).app k) ((F.map q).app k) ((F.map f).app k) ((F.map g).app k)

/-- A functor applied to the levels of the step in the first direction keeps homotopy cartesian
squares when the functor does. -/
theorem PreservesHomotopyCartesian.splitFirst_restrictObjects
    {F : NUpleSimplicialSpace.{u} n ⥤ NUpleSimplicialSpace.{u} n}
    (hF : PreservesHomotopyCartesian F) :
    PreservesHomotopyCartesian
      (splitFirst n ⋙ restrictObjects n ⋙ (Functor.whiskeringRight _ _ _).obj F ⋙ joinFirst n) := by
  intro P A B C p q f g w hP hA hB hC h k
  have kan : ∀ {W : NUpleSimplicialSpace.{u} (n + 1)}, (∀ l, SSet.KanComplex (W.obj l)) →
      ∀ a κ, SSet.KanComplex ((((splitFirst n).obj W).obj a).obj κ) :=
    fun hW a κ => hW (op ((consFunctor n).obj (a.unop, κ.unop)))
  have wS : (splitFirst n).map p ≫ (splitFirst n).map f =
      (splitFirst n).map q ≫ (splitFirst n).map g := by
    rw [← Functor.map_comp, ← Functor.map_comp, w]
  have wR : ((restrictObjects n).map ((splitFirst n).map p)).app (op (k.unop 0)) ≫
      ((restrictObjects n).map ((splitFirst n).map f)).app (op (k.unop 0)) =
    ((restrictObjects n).map ((splitFirst n).map q)).app (op (k.unop 0)) ≫
      ((restrictObjects n).map ((splitFirst n).map g)).app (op (k.unop 0)) := by
    rw [← NatTrans.comp_app, ← Functor.map_comp, wS, Functor.map_comp, NatTrans.comp_app]
  refine isHomotopyPullback_joinFirst_map
    (Functor.whiskerRight ((restrictObjects n).map ((splitFirst n).map p)) F)
    (Functor.whiskerRight ((restrictObjects n).map ((splitFirst n).map q)) F)
    (Functor.whiskerRight ((restrictObjects n).map ((splitFirst n).map f)) F)
    (Functor.whiskerRight ((restrictObjects n).map ((splitFirst n).map g)) F) k ?_
  exact hF wR (kanComplex_restrictObjects_obj_obj _ (kan hP) _)
    (kanComplex_restrictObjects_obj_obj _ (kan hA) _)
    (kanComplex_restrictObjects_obj_obj _ (kan hB) _)
    (kanComplex_restrictObjects_obj_obj _ (kan hC) _)
    (fun κ => isHomotopyPullback_restrictObjects_map wS (kan hP) (kan hA) (kan hB) (kan hC)
      (fun a κ => h (op ((consFunctor n).obj (a.unop, κ.unop)))) _ κ)
    (op fun j => k.unop j.succ)

/-- The underlying n-fold Segal space takes levelwise homotopy cartesian squares of diagrams of
Kan complexes to levelwise homotopy cartesian squares. -/
theorem preservesHomotopyCartesian_underlyingSegal :
    ∀ n : ℕ, PreservesHomotopyCartesian (underlyingSegal.{u} n)
  | 0 => fun _ _ _ _ _ _ _ _ _ _ _ _ _ h k => h k
  | 1 => fun _ _ _ _ _ _ _ _ _ _ _ _ _ h k => h k
  | n + 2 => by
    rw [underlyingSegal]
    exact (preservesHomotopyCartesian_underlyingSegal (n + 1)).splitFirst_restrictObjects

end HigherCat.Bridge
