import Canon.HigherCat.MonoidalLooping.Witnesses.BasedPart
import Canon.HigherCat.MonoidalLooping.Witnesses.Connected
import Canon.HigherCat.LoopGamma.Sanity

/-!
# The looping of an `(∞, n + 1)`-category at an object is determined

Let the monoidal `(∞, n)`-category `D` be the looping of an `(∞, n + 1)`-category `C` at `x`. Then
the bar construction of `D` and the part of `C` at `x` are joined by maps that are weak homotopy
equivalences at every level: a map between the parts at two objects is one as soon as it is one on
the spaces of arrows, by the Segal conditions.

## Main statements

* `HigherCat.isWeakEquivalence_basedPartMap_app`
* `HigherCat.IsLoopingOf.exists_isWeakEquivalence_basedPart`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace HigherCat

open NUpleSimplicialSpace

variable {n k : ℕ}

/-- When the levels with first index `0` are contractible, the part at an object is the whole
space, up to weak homotopy equivalence. -/
theorem isWeakEquivalence_basedPartι_app {X : NUpleSimplicialSpace.{u} (n + 1)}
    (kX : ∀ K, SSet.KanComplex (X.obj K))
    (h0 : ∀ K : Fin (n + 1) → SimplexCategory, K 0 = ⦋0⦌ →
      IsWeakEquivalence (toUnit (X.obj (op K)))) (x : X.Obj)
    (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) : IsWeakEquivalence ((basedPartι X x).app K) := by
  have : SSet.KanComplex (((joinFirst n).obj ((splitFirst n).obj X)).obj K) := kX _
  have k0 : SSet.KanComplex ((X.curry _⦋0⦌).obj (op fun j => K.unop j.succ)) := kX _
  have : SSet.KanComplex ((vertexCosk X).obj K) :=
    @kanComplex_vertexPower (op (K.unop 0)) ((X.curry _⦋0⦌).obj (op fun j => K.unop j.succ)) (kX _)
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  have : SSet.KanComplex (((Functor.const (Fin (n + 1) → SimplexCategory)ᵒᵖ).obj
      (Δ[0] : SSet.{u})).obj K) := kanComplex_stdSimplex_zero
  let p : Δ[0] ⟶ (X.curry _⦋0⦌).obj (op fun j => K.unop j.succ) := (X.objPoint x).app _
  have hp : IsWeakEquivalence p := isWeakEquivalence_of_isWeakEquivalence_toUnit p (h0 _ rfl)
  let δ := vertexPower.lift (op (K.unop 0)) fun _ => 𝟙 (Δ[0] : SSet.{u})
  have hδ : IsIso δ :=
    ⟨SSet.stdSimplex.isTerminalObj₀.from _, SSet.stdSimplex.isTerminalObj₀.hom_ext _ _,
      vertexPower.hom_ext fun v => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have hg : IsWeakEquivalence ((coskPoint X x).app K) :=
    (isWeakEquivalence_of_isIso δ).comp (hp.vertexPower_map (op (K.unop 0)))
  have := isIso_splitJoin_app X
  exact (isWeakEquivalence_hoPullback_fst_of_isWeakEquivalence ((coskVertices X).app K) hg).comp
    (isWeakEquivalence_of_isIso (((splitJoin n).app X).app K))

/-- A single looping is the space of arrows from the object to itself. -/
theorem isWeakEquivalence_iteratedLoopingMap_one_app {X Y : NUpleSimplicialSpace.{u} (n + 1)}
    (f : X ⟶ Y) {x : X.Obj} {y : Y.Obj} (h : objMap f x = y) (K : (Fin n → SimplexCategory)ᵒᵖ)
    (hf : IsWeakEquivalence ((homSpaceMapOfEq f h h).app K)) :
    IsWeakEquivalence ((iteratedLoopingMap (n := n) 1 f h).app K) :=
  hf

/-- A map that induces a levelwise weak equivalence of the spaces of arrows at an object induces one
of the parts at that object. -/
theorem isWeakEquivalence_basedPartMap_app {X Y : NUpleSimplicialSpace.{u} (n + 1)} (f : X ⟶ Y)
    {x : X.Obj} {y : Y.Obj} (h : objMap f x = y) (kX : ∀ K, SSet.KanComplex (X.obj K))
    (kY : ∀ K, SSet.KanComplex (Y.obj K)) (hX : IsNFoldSegal (basedPart X x))
    (hY : IsNFoldSegal (basedPart Y y))
    (hf : ∀ K, IsWeakEquivalence ((iteratedLoopingMap (n := n) 1 f h).app K))
    (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) : IsWeakEquivalence ((basedPartMap f h).app K) := by
  have kBX := kanComplex_basedPart_obj kX x
  have kBY := kanComplex_basedPart_obj kY y
  have g0 := objMap_basedPartMap_basedPartPt f h
  have hx := objMap_basedPartι_basedPartPt X x
  have hy := objMap_basedPartι_basedPartPt Y y
  -- the spaces of arrows
  have hl : ∀ K, IsWeakEquivalence
      ((iteratedLoopingMap (n := n) 1 (basedPartMap f h) g0).app K) := fun K => by
    have wX : IsWeakEquivalence ((iteratedLoopingMap (n := n) 1 (basedPartι X x) hx).app K) :=
      isWeakEquivalence_iteratedLoopingMap_one_app _ _ K
        (isWeakEquivalence_homSpaceMapOfEq_basedPartι X x K kX)
    have wY : IsWeakEquivalence ((iteratedLoopingMap (n := n) 1 (basedPartι Y y) hy).app K) :=
      isWeakEquivalence_iteratedLoopingMap_one_app _ _ K
        (isWeakEquivalence_homSpaceMapOfEq_basedPartι Y y K kY)
    have h' : objMap (basedPartι X x ≫ f) (basedPartPt X x) = y := (congrArg (objMap f) hx).trans h
    have h'' : objMap (basedPartMap f h ≫ basedPartι Y y) (basedPartPt X x) = y :=
      (congrArg (objMap (basedPartι Y y)) g0).trans hy
    have e : iteratedLoopingMap (n := n) 1 (basedPartMap f h) g0 ≫
        iteratedLoopingMap (n := n) 1 (basedPartι Y y) hy =
          iteratedLoopingMap (n := n) 1 (basedPartι X x) hx ≫ iteratedLoopingMap (n := n) 1 f h :=
      (iteratedLoopingMap_comp (n := n) 1 _ _ g0 hy h'').symm.trans
        ((iteratedLoopingMap_congr (n := n) 1 (basedPartMap_ι f h) h'' h').trans
          (iteratedLoopingMap_comp (n := n) 1 _ _ hx h h'))
    have w := wX.comp (hf K)
    rw [← NatTrans.comp_app, ← e, NatTrans.comp_app] at w
    exact IsWeakEquivalence.of_comp_right wY w
  -- the levels with first index `0` and `1`
  have h0 : ∀ k : Fin n → SimplexCategory,
      IsWeakEquivalence ((basedPartMap f h).app (op ((consFunctor n).obj (⦋0⦌, k)))) := fun k => by
    refine IsWeakEquivalence.of_comp_right (isWeakEquivalence_toUnit_basedPart y _ rfl) ?_
    rw [toUnit_unique (_ ≫ _) (toUnit _)]
    exact isWeakEquivalence_toUnit_basedPart x _ rfl
  have h1 : ∀ k : Fin n → SimplexCategory,
      IsWeakEquivalence ((basedPartMap f h).app (op ((consFunctor n).obj (⦋1⦌, k)))) := fun k => by
    have sq := LoopGammaSanity.iteratedLoopingMap_toCell 1 (basedPartMap f h) g0 k
    have hX' := isWeakEquivalence_toCell 1 (basedPart X x) (basedPartPt X x) kBX
      (fun L i hi h0 _ => by
        obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.1 hi)
        exact isWeakEquivalence_toUnit_basedPart x L h0) k
    have hY' := isWeakEquivalence_toCell 1 (basedPart Y y) (basedPartPt Y y) kBY
      (fun L i hi h0 _ => by
        obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.1 hi)
        exact isWeakEquivalence_toUnit_basedPart y L h0) k
    have hs := (hl (op k)).comp hY'
    rw [sq] at hs
    exact IsWeakEquivalence.of_comp_left hX' hs
  obtain ⟨k, rfl⟩ : ∃ k, K = op k := ⟨K.unop, rfl⟩
  obtain ⟨a, k, rfl⟩ : ∃ a k', k = (consFunctor n).obj (a, k') :=
    ⟨k 0, Fin.tail k, funext (Fin.cases rfl fun _ => rfl)⟩
  induction a using SimplexCategory.rec with | _ m => ?_
  exact isWeakEquivalence_app_of_isSegalSpace (hX.1.isSegalSpace_curry_comp_evaluation k)
    (hY.1.isSegalSpace_curry_comp_evaluation k)
    (Functor.whiskerRight (curryMap (basedPartMap f h)) ((evaluation _ _).obj (op k)))
    (h0 k) (h1 k) m

/-- The spaces of arrows are complete in a direction in which the space is. -/
theorem SatisfiesCSS.homSpace {X : NUpleSimplicialSpace.{u} (n + 1)} {i : Fin n}
    (h : SatisfiesCSS X i.succ) (x y : X.Obj) : SatisfiesCSS (X.homSpace x y) i :=
  .hoPullbackFunctor _ _ (h.curry_obj ⦋1⦌) ((h.curry_obj ⦋0⦌).tensor (h.curry_obj ⦋0⦌))
    (satisfiesCSS_const_point i)

/-- The bar construction of a monoidal `(∞, n)`-category is complete in its later directions. -/
theorem EnMonoidalCategory.satisfiesCSS_bar (D : EnMonoidalCategory.{u} 1 n) (i : Fin n) :
    SatisfiesCSS D.bar i.succ := by
  have h := (D.isIteratedMonoid.isHybrid.2.2.1 (Fin.natAdd 1 i) (by simp)).cast_comp
    (Nat.add_comm 1 n)
  have e : Fin.cast (Nat.add_comm 1 n) (Fin.natAdd 1 i) = i.succ := Fin.ext (by simp)
  rw [e] at h
  exact h

/-- A map that is a Dwyer–Kan equivalence on the loopings, with complete spaces of arrows, is a weak
homotopy equivalence at every level of the loopings. -/
theorem isWeakEquivalence_iteratedLoopingMap_one_app_of_isDwyerKanEquivalence
    {X Y : NUpleSimplicialSpace.{u} (n + 1)} {f : X ⟶ Y} {x : X.Obj} {y : Y.Obj}
    {h : objMap f x = y}
    (hX : IsCompleteNFoldSegal (X.homSpace x x)) (hY : IsCompleteNFoldSegal (Y.homSpace y y))
    (hf : IsDwyerKanEquivalence (iteratedLoopingMap (n := n) 1 f h))
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((iteratedLoopingMap (n := n) 1 f h).app K) :=
  hf.isWeakEquivalence_app_of_isCompleteNFoldSegal hX hY K

/-- The bar construction of a looping of `C` at `x` and the part of `C` at `x` are joined by maps
that are weak homotopy equivalences at every level. -/
theorem IsLoopingOf.exists_isWeakEquivalence_basedPart {D : EnMonoidalCategory.{u} 1 n}
    {C : NUpleSimplicialSpace.{u} (n + 1)} {x : C.Obj} (hC : IsInftyNCategory C)
    (h : IsLoopingOf D C x) : ∃ (W : NUpleSimplicialSpace.{u} (n + 1)) (p : W ⟶ D.bar)
      (q : W ⟶ basedPart C x), (∀ K, IsWeakEquivalence (p.app K)) ∧
        ∀ K, IsWeakEquivalence (q.app K) := by
  obtain ⟨W, p, f, w, hw, kW, hp, -, hf⟩ := h
  have hS : IsNFoldSegal (n := n + 1) D.bar := D.isNFoldSegal_bar
  have kD : ∀ K, SSet.KanComplex (D.bar.obj K) := hS.kanComplex_level
  have hWS : IsNFoldSegal (n := n + 1) W := (isNFoldSegal_iff_of_levelwise p kW kD hp).2 hS
  have h0 : ∀ K : Fin (n + 1) → SimplexCategory, K 0 = ⦋0⦌ →
      IsWeakEquivalence (toUnit (W.obj (op K))) := fun K hK => by
    have hK' : IsWeakEquivalence (toUnit (D.bar.obj (op K))) :=
      (isJConnected_iff 0 _).1 (D.isJConnected_bar 0 one_pos) 0 rfl K hK
        fun a ha => absurd ha (Fin.not_lt_zero a)
    have hK'' := (hp (op K)).comp hK'
    rwa [toUnit_unique (_ ≫ _) (toUnit _)] at hK''
  have hD : IsCompleteNFoldSegal (D.bar.homSpace (objMap p w) (objMap p w)) :=
    ⟨hS.homSpace _ _, fun K => kanComplex_homSpace_obj kD _ _ (op K),
      fun i => (D.satisfiesCSS_bar i).homSpace _ _⟩
  have hWw : IsCompleteNFoldSegal (W.homSpace w w) :=
    (isCompleteNFoldSegal_iff_of_levelwise (homSpaceMapOfEq p rfl rfl)
      (kanComplex_homSpace_obj kW _ _) (kanComplex_homSpace_obj kD _ _)
      (isWeakEquivalence_homSpaceMapOfEq_app p rfl rfl kW kD hp)).2 hD
  have hCx : IsCompleteNFoldSegal (C.homSpace x x) := ⟨hC.1.homSpace x x,
    fun K => kanComplex_homSpace_obj hC.1.kanComplex_level x x (op K),
    fun i => (hC.2.2 i.succ).homSpace x x⟩
  exact ⟨basedPart W w, basedPartι W w ≫ p, basedPartMap f hw,
    fun K => (isWeakEquivalence_basedPartι_app kW h0 w K).comp (hp K),
    isWeakEquivalence_basedPartMap_app f hw kW hC.1.kanComplex_level
      (isNFoldSegal_basedPart hWS w) (isNFoldSegal_basedPart hC.1 x)
      (isWeakEquivalence_iteratedLoopingMap_one_app_of_isDwyerKanEquivalence hWw hCx hf)⟩

end HigherCat
