import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.PairArrow
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Induction.CartesianSquares
import Canon.HigherCat.HomSpace
import Canon.Lemmas.HigherCat.HoPullbackOfIso

/-!
# Spaces of arrows inside the step in the first direction

For an (n+1)-uple simplicial space `X` the level `1` of the step in the first direction maps to
the constant diagram on the square of the space of objects of `X`, and the space of arrows from
`x` to `y` is its homotopy fibre over the point `(x, y)`, level by level.

## Main results

* `HigherCat.Bridge.isHomotopyPullback_hoPullback_map_snd`: a change of the right leg of a
  homotopy fibre product is a homotopy pullback.
* `HigherCat.Bridge.homToRestrict`, `HigherCat.Bridge.isHomotopyPullback_homToRestrict`.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat.Bridge

/-- The homotopy fibre product of `f` and of `b` followed by `g` is the homotopy pullback along
`b` of the second projection of the homotopy fibre product of `f` and `g`. -/
theorem isHomotopyPullback_hoPullback_map_snd {A B C D : SSet.{u}} [SSet.KanComplex A]
    [SSet.KanComplex B] [SSet.KanComplex C] [SSet.KanComplex D] (f : A ⟶ C) (g : B ⟶ C) (b : D ⟶ B) :
    IsHomotopyPullback
      (hoPullback.map (f := f) (g := b ≫ g) (f' := f) (g' := g) (𝟙 A) b (𝟙 C)
        (by simp) (by simp))
      (hoPullback.snd f (b ≫ g)) (hoPullback.snd f g) b := by
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  let t : ∀ K : SSet.{u}, K ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.from
  have ht : ∀ {K : SSet.{u}} (α β : K ⟶ (Δ[0] : SSet.{u})), α = β :=
    fun α β => SSet.stdSimplex.isTerminalObj₀.hom_ext α β
  have := kanComplex_hoPullback f g
  have := kanComplex_hoPullback f (b ≫ g)
  have := kanComplex_hoPullback (𝟙 (Δ[0] : SSet.{u})) (t B)
  have := kanComplex_hoPullback (𝟙 (Δ[0] : SSet.{u})) (t D)
  have hB : IsWeakEquivalence (hoPullback.snd (𝟙 (Δ[0] : SSet.{u})) (t B)) :=
    isWeakEquivalence_hoPullback_snd_of_isIso _ _
  have hD : IsWeakEquivalence (hoPullback.snd (𝟙 (Δ[0] : SSet.{u})) (t D)) :=
    isWeakEquivalence_hoPullback_snd_of_isIso _ _
  have sq : ∀ (K : SSet.{u}) [SSet.KanComplex K] (w : 𝟙 K ≫ t K = t K ≫ 𝟙 _),
      IsWeakEquivalence (hoPullback.lift w) := fun K _ w =>
    IsWeakEquivalence.of_comp_right (isWeakEquivalence_hoPullback_fst_of_isIso _ _)
      (by rw [hoPullback.lift_fst]; exact isWeakEquivalence_id K)
  have sqY : IsWeakEquivalence
      (hoPullback.lift (show b ≫ 𝟙 B = 𝟙 D ≫ b by simp)) :=
    IsWeakEquivalence.of_comp_right (isWeakEquivalence_hoPullback_snd_of_isIso _ _)
      (by rw [hoPullback.lift_snd]; exact isWeakEquivalence_id D)
  have w : hoPullback.map (f := f) (g := b ≫ g) (f' := f) (g' := g) (𝟙 A) b (𝟙 C)
        (by simp) (by simp) ≫
      hoPullback.map (f := f) (g := g) (f' := 𝟙 _) (g' := t B) (t A) (𝟙 B) (t C)
        (ht _ _) (ht _ _) =
      hoPullback.map (f := f) (g := b ≫ g) (f' := 𝟙 _) (g' := t D) (t A) (𝟙 D) (t C)
        (ht _ _) (ht _ _) ≫
      hoPullback.map (f := 𝟙 _) (g := t D) (f' := 𝟙 _) (g' := t B) (𝟙 Δ[0]) b (𝟙 Δ[0])
        rfl (ht _ _) := by
    rw [hoPullback.map_comp, hoPullback.map_comp]
    exact hoPullback.map_congr _ _ (ht _ _) (by simp) (ht _ _)
  have key := IsHomotopyPullback.of_isWeakEquivalence_lift w
    (isWeakEquivalence_lift_hoPullback_map _ _ _ _ _ _ _ _ (sq A (ht _ _)) sqY (sq C (ht _ _)) w)
  refine (isHomotopyPullback_iff_of_isWeakEquivalence (isWeakEquivalence_id _)
    (isWeakEquivalence_id _) hD hB ?_ ?_ ?_ ?_ w ?_).1 key
  · simp
  · simp
  · simp
  · simp
  · simp

section Step

variable {n : ℕ}

/-- A level of the step in the first direction is the levelwise homotopy fibre product of the
vertex map and of the powers of the degeneracies of `S₀`. -/
noncomputable def restrictObjectsObjIso (S : SimplicialObject (NUpleSimplicialSpace.{u} n))
    (a : SimplexCategoryᵒᵖ) :
    ((restrictObjects n).obj S).obj a ≅
      hoPullbackFunctor (((vertexMaps n).app S).app a)
        (((vertexPowers n).map ((zeroDegeneracies n).app (S.obj (op ⦋0⦌)))).app a) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun φ => by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    refine Eq.trans (b := hoPullback.map _ _ _
      ((Functor.uncurry.map (Functor.uncurry.map (vertexMaps n))).naturality
        (Prod.mkHom (𝟙 (S, a)) φ)).symm
      ((Functor.uncurry.map (Functor.uncurry.map (Functor.whiskerLeft
        ((evaluation SimplexCategoryᵒᵖ (NUpleSimplicialSpace.{u} n)).obj (op ⦋0⦌))
        (Functor.whiskerRight (zeroDegeneracies n) (vertexPowers n))))).naturality
        (Prod.mkHom (𝟙 (S, a)) φ)).symm) rfl (hoPullback.map_congr _ _ ?_ ?_ ?_)
    all_goals
      simp
      try rfl

variable (X : NUpleSimplicialSpace.{u} (n + 1)) (x y : X.Obj)

/-- The square of the space of objects, as a diagram constant in the later directions. -/
abbrev objectPairs : NUpleSimplicialSpace.{u} n :=
  ((vertexPowers n).obj (((evaluation (Fin n → SimplexCategory)ᵒᵖ SSet.{u}).obj
    (op (zeroIndex n)) ⋙ Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj
      (X.curry.obj (op ⦋0⦌)))).obj (op ⦋1⦌)

/-- The degeneracies of the square of the space of objects. -/
noncomputable abbrev objectPairsDegeneracy :
    objectPairs X ⟶ ((vertexPowers n).obj (X.curry.obj (op ⦋0⦌))).obj (op ⦋1⦌) :=
  ((vertexPowers n).map ((zeroDegeneracies n).app (X.curry.obj (op ⦋0⦌)))).app (op ⦋1⦌)

/-- A pair of levelwise maps as a map to the powers by the two vertices of `⦋1⦌`. -/
noncomputable def pairToVertexPowers (A : NUpleSimplicialSpace.{u} n) :
    A ⊗ A ⟶ ((vertexPowers n).obj A).obj (op ⦋1⦌) where
  app k := vertexPower.lift (op ⦋1⦌) fun v : Fin 2 =>
    ![fst (A.obj k) (A.obj k), snd (A.obj k) (A.obj k)] v
  naturality k k' φ := by
    refine vertexPower.hom_ext fun (v : Fin 2) => ?_
    fin_cases v <;> rfl

/-- The point of two objects in the square of the space of objects. -/
noncomputable def objPair :
    (Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj Δ[0] ⟶ objectPairs X where
  app k := vertexPower.lift (op ⦋1⦌) fun v : Fin 2 =>
    ![(X.objPoint x).app (op (zeroIndex n)), (X.objPoint y).app (op (zeroIndex n))] v
  naturality k k' φ := by
    refine vertexPower.hom_ext fun (v : Fin 2) => ?_
    fin_cases v <;> rfl

/-- The degenerate pair of objects at every level. -/
theorem lift_objPoint_comp_pairToVertexPowers :
    lift (X.objPoint x) (X.objPoint y) ≫ pairToVertexPowers (X.curry.obj (op ⦋0⦌)) =
      objPair X x y ≫ objectPairsDegeneracy X := by
  refine NatTrans.ext (funext fun k => vertexPower.hom_ext fun (v : Fin 2) => ?_)
  have h : ∀ z, (X.objPoint z).app k = (X.objPoint z).app (op (zeroIndex n)) ≫
      (X.curry.obj (op ⦋0⦌)).map (toZero k.unop).op := fun z =>
    (Category.id_comp _).symm.trans ((X.objPoint z).naturality (toZero k.unop).op)
  fin_cases v
  · exact h x
  · exact h y

/-- The source and target of the arrows are their vertices. -/
theorem lift_map_comp_pairToVertexPowers :
    lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) ≫
      pairToVertexPowers (X.curry.obj (op ⦋0⦌)) =
      ((vertexMaps n).app X.curry).app (op ⦋1⦌) := by
  refine NatTrans.ext (funext fun k => vertexPower.hom_ext fun (v : Fin 2) => ?_)
  fin_cases v <;> rfl

/-- The space of arrows from `x` to `y` in the step in the first direction. -/
noncomputable def homToRestrict :
    X.homSpace x y ⟶ ((restrictObjects n).obj X.curry).obj (op ⦋1⦌) :=
  hoPullbackFunctor.map (𝟙 _) (objPair X x y) (pairToVertexPowers (X.curry.obj (op ⦋0⦌)))
    ((lift_map_comp_pairToVertexPowers X).trans (Category.id_comp _).symm)
    (lift_objPoint_comp_pairToVertexPowers X x y) ≫
  (restrictObjectsObjIso X.curry (op ⦋1⦌)).inv

/-- The pair of objects at the vertices of a point of the step. -/
noncomputable def restrictToPairs :
    ((restrictObjects n).obj X.curry).obj (op ⦋1⦌) ⟶ objectPairs X :=
  (restrictObjectsObjIso X.curry (op ⦋1⦌)).hom ≫ hoPullbackFunctor.snd _ _

/-- The square of the space of arrows commutes. -/
theorem homToRestrict_restrictToPairs :
    homToRestrict X x y ≫ restrictToPairs X =
      hoPullbackFunctor.snd _ _ ≫ objPair X x y := by
  rw [homToRestrict, restrictToPairs]
  refine (Category.assoc _ _ _).trans ?_
  rw [Iso.inv_hom_id_assoc]
  exact NatTrans.ext (funext fun k => hoPullback.map_snd _ _ _
    (congrArg (fun t => t.app k)
      ((lift_map_comp_pairToVertexPowers X).trans (Category.id_comp _).symm))
    (congrArg (fun t => t.app k) (lift_objPoint_comp_pairToVertexPowers X x y)))

/-- The space of arrows is, level by level, the homotopy fibre of the step over the pair of
objects. -/
theorem isHomotopyPullback_homToRestrict (hX : ∀ k, SSet.KanComplex (X.obj k))
    (k : (Fin n → SimplexCategory)ᵒᵖ) :
    IsHomotopyPullback ((homToRestrict X x y).app k)
      ((hoPullbackFunctor.snd
        (lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
        (lift (X.objPoint x) (X.objPoint y))).app k)
      ((restrictToPairs X).app k) ((objPair X x y).app k) := by
  have : ∀ a κ, SSet.KanComplex ((X.curry.obj a).obj κ) :=
    fun a κ => hX (op ((consFunctor n).obj (a.unop, κ.unop)))
  have := kanComplex_vertexPower (op ⦋1⦌) ((X.curry.obj (op ⦋0⦌)).obj k)
  have := kanComplex_vertexPower (op ⦋1⦌) ((X.curry.obj (op ⦋0⦌)).obj (op (zeroIndex n)))
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  have : SSet.KanComplex
      ((((𝟭 (SimplicialObject (NUpleSimplicialSpace.{u} n))).obj X.curry).obj (op ⦋1⦌)).obj k) :=
    inferInstanceAs (SSet.KanComplex ((X.curry.obj (op ⦋1⦌)).obj k))
  let c : (X.curry.obj (op ⦋0⦌)).obj k ⊗ (X.curry.obj (op ⦋0⦌)).obj k ⟶
      (vertexPower.obj (op ⦋1⦌)).obj ((X.curry.obj (op ⦋0⦌)).obj k) :=
    (pairToVertexPowers (X.curry.obj (op ⦋0⦌))).app k
  have : IsIso c := by
    refine ⟨lift (vertexPower.π (op ⦋1⦌) _ (0 : Fin 2)) (vertexPower.π (op ⦋1⦌) _ (1 : Fin 2)),
      ?_, ?_⟩
    · exact CartesianMonoidalCategory.hom_ext _ _ rfl rfl
    · refine vertexPower.hom_ext fun (v : Fin 2) => ?_
      fin_cases v <;> rfl
  let v : (X.curry.obj (op ⦋1⦌)).obj k ⟶
      (vertexPower.obj (op ⦋1⦌)).obj ((X.curry.obj (op ⦋0⦌)).obj k) :=
    (((vertexMaps n).app X.curry).app (op ⦋1⦌)).app k
  have : SSet.KanComplex (((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj
      (Δ[0] : SSet.{u})).obj k) := inferInstanceAs (SSet.KanComplex (Δ[0] : SSet.{u}))
  let g : (vertexPower.obj (op ⦋1⦌)).obj ((X.curry.obj (op ⦋0⦌)).obj (op (zeroIndex n))) ⟶
      (vertexPower.obj (op ⦋1⦌)).obj ((X.curry.obj (op ⦋0⦌)).obj k) :=
    (((vertexPowers n).map ((zeroDegeneracies n).app (X.curry.obj (op ⦋0⦌)))).app (op ⦋1⦌)).app k
  let b : (Δ[0] : SSet.{u}) ⟶
      (vertexPower.obj (op ⦋1⦌)).obj ((X.curry.obj (op ⦋0⦌)).obj (op (zeroIndex n))) :=
    (objPair X x y).app k
  have hl : (lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app k ≫ c = 𝟙 _ ≫ v :=
    (congrArg (fun t => t.app k) (lift_map_comp_pairToVertexPowers X)).trans
      (Category.id_comp _).symm
  have hr : (lift (X.objPoint x) (X.objPoint y)).app k ≫ c = 𝟙 _ ≫ b ≫ g :=
    (congrArg (fun t => t.app k) (lift_objPoint_comp_pairToVertexPowers X x y)).trans
      (Category.id_comp _).symm
  let ω := hoPullback.map (f' := v) (g' := b ≫ g) (𝟙 _) (𝟙 _) c hl hr
  have hω : IsWeakEquivalence ω :=
    @isWeakEquivalence_of_isIso _ _ _ (hoPullback.isIso_map _ _ _ _ _)
  refine (isHomotopyPullback_iff_of_isWeakEquivalence hω (isWeakEquivalence_id _)
    (isWeakEquivalence_id _) (isWeakEquivalence_id _) ?_ ?_ ?_ ?_
    (congrArg (fun t => t.app k) (homToRestrict_restrictToPairs X x y))
    (isHomotopyPullback_hoPullback_map_snd v g b).w).2 (isHomotopyPullback_hoPullback_map_snd v g b)
  · refine (Category.comp_id _).trans ((Category.comp_id _).trans ?_)
    refine Eq.trans ?_ (hoPullback.map_comp _ _ _ hl hr _ _ _ _ _).symm
    exact hoPullback.map_congr hl (hr.trans (Category.id_comp _))
      (Category.id_comp _).symm (Category.id_comp _).symm (Category.comp_id _).symm
  · exact (Category.comp_id _).trans
      ((hoPullback.map_snd _ _ _ hl hr).trans (Category.comp_id _)).symm
  · exact Category.comp_id _
  · exact (Category.comp_id _).trans (Category.id_comp _).symm

end Step

end HigherCat.Bridge
