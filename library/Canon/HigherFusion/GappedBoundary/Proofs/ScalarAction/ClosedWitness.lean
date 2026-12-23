/-
Composites of closed cells with a trivial cell are conjugates.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.Chains.ChainSegal
import Canon.HigherFusion.GappedBoundary.Scalars
import Canon.Lemmas.HigherCat.NaturalSpanTerminal
import Canon.Lemmas.HigherFusion.GappedBoundary.CellSeparation
import Canon.Lemmas.HigherFusion.GappedBoundary.ScalarAction.ConjugateSide
import Canon.Lemmas.HigherFusion.GappedBoundary.ScalarAction.RelativeWitness

/-!
# Composition of closed cells

Let `u : U ⟶ X` go from a fold Segal space with weakly contractible levels to a complete one.
The two short sides of the witnesses with vertices in `U` are jointly an equivalence, and so are
those of the closed witnesses, whose own ends lie in `U` in turn. Hence a morphism of witnesses
whose second side comes from `U` has as composite a conjugate of its first side.

* `HigherFusion.isPairSpan_relWitness`, `HigherFusion.isPairSpan_relHomMap`: the equivalences.
* `HigherFusion.subsingleton_hom_of_contractible`: contractible spaces have thin homotopy
  categories.
* `HigherFusion.exists_conjugate_relWitness`, `HigherFusion.exists_conjugate_relWitness_second`,
  `HigherFusion.exists_conjugate_closedWitness`,
  `HigherFusion.exists_conjugate_closedWitness_second`:
  the composites, along the direction of the witnesses and one direction lower.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading

noncomputable section

namespace HigherFusion

section Contractible

variable {n : ℕ} {V : NUpleSimplicialSpace.{u} (n + 1)} (hV : IsNFoldSegal V)
  (h : ∀ M, IsWeakEquivalence (toUnit (V.obj M)))

include hV h

/-- The map of a contractible space to the point, twice, is an equivalence of homotopy
categories. -/
theorem isEquivalence_hoCat_toPoint :
    ((hoCat.map (toPoint V)).prod' (hoCat.map (toPoint V))).IsEquivalence :=
  have hpt : IsCompleteNFoldSegal
      ((Functor.const (Fin (n + 1) → SimplexCategory)ᵒᵖ).obj (Δ[0] : SSet.{u})) :=
    ⟨isNFoldSegal_const_point, fun _ => kanComplex_stdSimplex_zero, satisfiesCSS_const_point⟩
  IsPairSpan.isEquivalence ⟨hV, hpt, hpt, fun K => by
    have e : (lift (toPoint V) (toPoint V)).app K =
        (toPoint V).app K ≫ lift (𝟙 _) (𝟙 _) :=
      ((comp_lift _ _ _).trans (by rw [Category.comp_id]; rfl)).symm
    rw [e]
    have : IsIso (lift (𝟙 (Δ[0] : SSet.{u})) (𝟙 _)) :=
      ⟨fst _ _, lift_fst _ _, by
        ext : 1 <;> exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    have hp : IsWeakEquivalence ((toPoint V).app K) := by
      have : IsIso (toUnit (Δ[0] : SSet.{u})) :=
        (SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso isTerminalTensorUnit).isIso_hom
      refine (isWeakEquivalence_of_isIso (toUnit Δ[0])).of_comp_right ?_
      exact toUnit_unique (toUnit (V.obj K)) ((toPoint V).app K ≫ toUnit _) ▸ h K
    exact hp.comp (@isWeakEquivalence_of_isIso _ _ _ this)⟩

/-- Between two objects of the homotopy category of a contractible space there is at most one
morphism. -/
theorem subsingleton_hom_of_contractible (s t : hoCat V) : Subsingleton (s ⟶ t) := by
  have := isEquivalence_hoCat_toPoint hV h
  refine ⟨fun f g =>
    ((hoCat.map (toPoint V)).prod' (hoCat.map (toPoint V))).map_injective (Prod.ext ?_ ?_)⟩ <;>
    exact (hoCat.subsingleton_hom_of_isTerminal _
      (fun _ => ⟨SSet.stdSimplex.isTerminalObj₀⟩) _ _).elim _ _

/-- Any two objects of the homotopy category of a contractible space are isomorphic. -/
theorem nonempty_iso_of_contractible (s t : hoCat V) : Nonempty (s ≅ t) := by
  have := isEquivalence_hoCat_toPoint hV h
  have := hoCat.subsingleton_of_isTerminal
    ((Functor.const (Fin (n + 1) → SimplexCategory)ᵒᵖ).obj (Δ[0] : SSet.{u}))
    fun _ => ⟨SSet.stdSimplex.isTerminalObj₀⟩
  exact ⟨((hoCat.map (toPoint V)).prod' (hoCat.map (toPoint V))).preimageIso
    (eqToIso (Subsingleton.elim _ _))⟩

end Contractible

/-- A composite of maps equal to the identity gives the identity of homotopy categories. -/
def hoCatCompIso {n : ℕ} {A B : NUpleSimplicialSpace.{u} (n + 1)} {f : A ⟶ B} {g : B ⟶ A}
    (h : f ≫ g = 𝟙 A) : hoCat.map f ⋙ hoCat.map g ≅ 𝟭 (hoCat A) :=
  eqToIso (by rw [← hoCat.map_comp, h, hoCat.map_id])

section Spans

variable {n : ℕ}

/-- The maps of arrows with ends in the sources commute with those of arrows between given
objects. -/
theorem homSpaceToRelHom_comp_relHomMap {U X U' X' : NUpleSimplicialSpace.{u} (n + 1)}
    {v : U ⟶ X} {v' : U' ⟶ X'} (a : U ⟶ U') (b : X ⟶ X') (h : v ≫ b = a ≫ v') (e e' : U.Obj) :
    homSpaceToRelHom v e e' ≫ relHomMap a b h =
      homSpaceMapOfEq b (congrArg (fun t => objMap t e) h) (congrArg (fun t => objMap t e') h) ≫
        homSpaceToRelHom v' (objMap a e) (objMap a e') := by
  refine hoPullbackFunctor.map_comp_eq _ _ _ _ _ _ _ _ ?_ ?_ ?_
  · simp
  · ext : 1 <;> simp [objPoint_comp_curryMap]
  · simp

/-- Two ways around a square of commuting squares induce the same map of arrows. -/
theorem relHomMap_comp_eq {U X U' X' U'' X'' V Y : NUpleSimplicialSpace.{u} (n + 1)}
    {v : U ⟶ X} {v' : U' ⟶ X'} {v'' : U'' ⟶ X''} {w : V ⟶ Y} (a : U ⟶ U') (b : X ⟶ X')
    (h : v ≫ b = a ≫ v') (a' : U' ⟶ U'') (b' : X' ⟶ X'') (h' : v' ≫ b' = a' ≫ v'')
    (c : U ⟶ V) (d : X ⟶ Y) (g : v ≫ d = c ≫ w) (c' : V ⟶ U'') (d' : Y ⟶ X'')
    (g' : w ≫ d' = c' ≫ v'') (ha : a ≫ a' = c ≫ c') (hb : b ≫ b' = d ≫ d') :
    relHomMap a b h ≫ relHomMap a' b' h' = relHomMap c d g ≫ relHomMap c' d' g' := by
  rw [← relHomMap_comp, ← relHomMap_comp]
  exact relHomMap_congr _ ha hb

/-- A retraction of commuting squares induces a retraction of arrows. -/
theorem relHomMap_comp_eq_id {U X U' X' : NUpleSimplicialSpace.{u} (n + 1)} {v : U ⟶ X}
    {v' : U' ⟶ X'} (a : U ⟶ U') (b : X ⟶ X') (h : v ≫ b = a ≫ v') (a' : U' ⟶ U) (b' : X' ⟶ X)
    (h' : v' ≫ b' = a' ≫ v) (ha : a ≫ a' = 𝟙 U) (hb : b ≫ b' = 𝟙 X) :
    relHomMap a b h ≫ relHomMap a' b' h' = 𝟙 (relHom v) := by
  rw [← relHomMap_comp, ← relHomMap_id]
  exact relHomMap_congr _ ha hb

/-- The arrows with ends in a contractible source of a complete space form a complete space. -/
theorem isCompleteNFoldSegal_relHom {U X : NUpleSimplicialSpace.{u} (n + 2)} (u : U ⟶ X)
    (hU : ∀ M, IsWeakEquivalence (toUnit (U.obj M))) (kU : ∀ M, SSet.KanComplex (U.obj M))
    (hX : IsCompleteNFoldSegal X) (e : U.Obj) : IsCompleteNFoldSegal (relHom u) :=
  (isCompleteNFoldSegal_iff_of_isWeakEquivalence (homSpaceToRelHom u e e)
    (fun K => isWeakEquivalence_homSpaceToRelHom_app u e e kU hX.1.kanComplex_level hU K)
    (kanComplex_homSpace_obj hX.1.kanComplex_level _ _)
        (kanComplex_relHom_obj u kU hX.1.kanComplex_level)).1
      (isCompleteNFoldSegal_homSpace hX _ _)

/-- The witnesses with vertices in a fold Segal space form a fold Segal space. -/
theorem isNFoldSegal_relWitness {U X : NUpleSimplicialSpace.{u} (n + 1)} (u : U ⟶ X)
    (sU : IsNFoldSegal U) (hX : IsNFoldSegal X) : IsNFoldSegal (relWitness u) :=
  isNFoldSegal_hoPullbackFunctor _ _ (hX.curry_obj _)
    (isNFoldSegal_tensor (hX.curry_obj _) (isNFoldSegal_tensor (hX.curry_obj _) (hX.curry_obj _)))
    (isNFoldSegal_tensor (sU.curry_obj _) (isNFoldSegal_tensor (sU.curry_obj _) (sU.curry_obj _)))

/-- The legs of a pair span may be exchanged. -/
theorem _root_.BraidedDualizability.Reading.IsPairSpan.symm {P A B : NUpleSimplicialSpace.{u} n}
    {α : P ⟶ A} {β : P ⟶ B} (h : IsPairSpan α β) : IsPairSpan β α :=
  ⟨h.segal, h.snd_complete, h.fst_complete, fun k => by
    have : IsIso (lift (snd (A.obj k) (B.obj k)) (fst _ _)) :=
      ⟨lift (snd _ _) (fst _ _), by ext : 1 <;> simp, by ext : 1 <;> simp⟩
    have e : (lift β α).app k = (lift α β).app k ≫ lift (snd (A.obj k) (B.obj k)) (fst _ _) := by
      change lift (β.app k) (α.app k) = lift (α.app k) (β.app k) ≫ _
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [e]
    exact (h.weak k).comp (@isWeakEquivalence_of_isIso _ _ _ this)⟩

/-- The two short sides of the witnesses with vertices in a contractible source form a pair
span. -/
theorem isPairSpan_relWitness {U X : NUpleSimplicialSpace.{u} (n + 2)} (u : U ⟶ X)
    (sU : IsNFoldSegal U) (hU : ∀ M, IsWeakEquivalence (toUnit (U.obj M)))
    (hX : IsCompleteNFoldSegal X) (e : U.Obj) :
    IsPairSpan (relWitnessFirst u) (relWitnessSecond u) := by
  have kU := sU.kanComplex_level
  have hc := isCompleteNFoldSegal_relHom u hU kU hX e
  refine ⟨isNFoldSegal_relWitness u sU hX.1, hc, hc, fun K => ?_⟩
  have he := (isPairSpan_comp hX (objMap u e) (objMap u e) (objMap u e)).weak K
  have hh := isWeakEquivalence_homSpaceToRelHom_app u e e kU hX.1.kanComplex_level hU K
  obtain ⟨s₂, s₀, -⟩ := compSpaceToRelWitness_comp_side u e e e
  refine IsWeakEquivalence.of_comp_left
    (isWeakEquivalence_compSpaceToRelWitness u hU kU hX.1.kanComplex_level e e e K) ?_
  rw [← NatTrans.comp_app, comp_lift, s₂, s₀, ← lift_map, NatTrans.comp_app]
  have := kanComplex_homSpace_obj hX.1.kanComplex_level (objMap u e) (objMap u e) K
  have := kanComplex_relHom_obj u kU hX.1.kanComplex_level K
  exact he.comp (isWeakEquivalence_tensorHom_of_kanComplex hh hh)

/-- Pair spans of spaces over contractible sources give pair spans of arrows with ends in the
sources. -/
theorem isPairSpan_relHomMap {P' P A' A B' B : NUpleSimplicialSpace.{u} (n + 2)} {v : P' ⟶ P}
    {a : A' ⟶ A} {b : B' ⟶ B} {α : P ⟶ A} {β : P ⟶ B} (hspan : IsPairSpan α β) (α' : P' ⟶ A')
    (β' : P' ⟶ B') (hα : v ≫ α = α' ≫ a) (hβ : v ≫ β = β' ≫ b)
    (sP : IsNFoldSegal P') (kA : ∀ M, SSet.KanComplex (A'.obj M))
    (kB : ∀ M, SSet.KanComplex (B'.obj M)) (hP : ∀ M, IsWeakEquivalence (toUnit (P'.obj M)))
    (hA : ∀ M, IsWeakEquivalence (toUnit (A'.obj M)))
    (hB : ∀ M, IsWeakEquivalence (toUnit (B'.obj M))) (e : P'.Obj) :
    IsPairSpan (relHomMap α' α hα) (relHomMap β' β hβ) := by
  have kP := hspan.segal.kanComplex_level
  have kA' := hspan.fst_complete.1.kanComplex_level
  have kB' := hspan.snd_complete.1.kanComplex_level
  refine ⟨CellSeparation.isNFoldSegal_relHom v sP hspan.segal,
    isCompleteNFoldSegal_relHom a hA kA hspan.fst_complete (objMap α' e),
    isCompleteNFoldSegal_relHom b hB kB hspan.snd_complete (objMap β' e), fun K => ?_⟩
  refine IsWeakEquivalence.of_comp_left
    (isWeakEquivalence_homSpaceToRelHom_app v e e sP.kanComplex_level kP hP K) ?_
  rw [← NatTrans.comp_app, comp_lift, homSpaceToRelHom_comp_relHomMap α' α hα,
    homSpaceToRelHom_comp_relHomMap β' β hβ]
  erw [← lift_map, NatTrans.comp_app]
  have := kanComplex_homSpace_obj kA' (objMap (α' ≫ a) e) (objMap (α' ≫ a) e) K
  have := kanComplex_homSpace_obj kB' (objMap (β' ≫ b) e) (objMap (β' ≫ b) e) K
  have := kanComplex_relHom_obj a kA kA' K
  have := kanComplex_relHom_obj b kB kB' K
  refine IsWeakEquivalence.comp ?_ (isWeakEquivalence_tensorHom_of_kanComplex
    (isWeakEquivalence_homSpaceToRelHom_app a _ _ kA kA' hA K)
    (isWeakEquivalence_homSpaceToRelHom_app b _ _ kB kB' hB K))
  have key : ∀ {x : A.Obj} {y : B.Obj} (hx : objMap α (objMap v e) = x)
      (hy : objMap β (objMap v e) = y),
      IsWeakEquivalence ((lift (homSpaceMapOfEq α hx hx) (homSpaceMapOfEq β hy hy)).app K) := by
    rintro x y rfl rfl
    rw [homSpaceMapOfEq_rfl, homSpaceMapOfEq_rfl]
    exact (hspan.homSpace _ _).weak K
  exact key _ _

end Spans

section Conjugates

variable {n : ℕ}

/-- The morphism of witnesses with vertices in a contractible source whose second side comes from
it has as composite a conjugate of its first side. -/
theorem exists_conjugate_relWitness {U X : NUpleSimplicialSpace.{u} (n + 2)} (u : U ⟶ X)
    (sU : IsNFoldSegal U) (hU : ∀ M, IsWeakEquivalence (toUnit (U.obj M)))
    (hX : IsCompleteNFoldSegal X) (e : U.Obj) {p q : hoCat (relWitness (𝟙 U))}
    (T : (hoCat.map (relWitnessMap (𝟙 U) u rfl)).obj p ⟶
      (hoCat.map (relWitnessMap (𝟙 U) u rfl)).obj q) (r : p ⟶ q) {A : hoCat (relHom u)}
    (φ : A ⟶ A)
    (i : (hoCat.map (relWitnessFirst u)).obj ((hoCat.map (relWitnessMap (𝟙 U) u rfl)).obj p) ≅ A)
    (h₂ : (hoCat.map (relWitnessFirst u)).map T = (i.hom ≫ φ ≫ i.inv) ≫
      (hoCat.map (relWitnessFirst u)).map ((hoCat.map (relWitnessMap (𝟙 U) u rfl)).map r))
    (h₀ : (hoCat.map (relWitnessSecond u)).map T =
      (hoCat.map (relWitnessSecond u)).map ((hoCat.map (relWitnessMap (𝟙 U) u rfl)).map r)) :
    ∃ i' : (hoCat.map (relWitnessComposite u)).obj
        ((hoCat.map (relWitnessMap (𝟙 U) u rfl)).obj p) ≅ A,
      (hoCat.map (relWitnessComposite u)).map T = (i'.hom ≫ φ ≫ i'.inv) ≫
        (hoCat.map (relWitnessComposite u)).map
          ((hoCat.map (relWitnessMap (𝟙 U) u rfl)).map r) := by
  have kU := sU.kanComplex_level
  have kX := hX.1.kanComplex_level
  have := (isPairSpan_relWitness u sU hU hX e).isEquivalence
  let W := relWitness (𝟙 U)
  have sW : IsNFoldSegal W := isNFoldSegal_relWitness _ sU sU
  have hW : ∀ M, IsWeakEquivalence (toUnit (W.obj M)) := fun K =>
    isWeakEquivalence_toUnit_relWitness_id hU kU K
  have hV : ∀ v : hoCat (relVertex u), Subsingleton (v ⟶ v) := fun v =>
    subsingleton_hom_of_contractible
      (isNFoldSegal_hoPullbackFunctor _ _ (hX.1.curry_obj _) (hX.1.curry_obj _)
        (sU.curry_obj _)) (isWeakEquivalence_toUnit_relVertex u hU kU kX) v v
  have : IsIso r := ⟨(nonempty_iso_of_contractible sW hW q p).some.hom,
    (subsingleton_hom_of_contractible sW hW p p).elim _ _,
    (subsingleton_hom_of_contractible sW hW q q).elim _ _⟩
  obtain ⟨w⟩ := nonempty_iso_of_contractible sW hW p
    ((hoCat.map (relWitnessDegen (𝟙 U))).obj
      ((hoCat.map (relWitnessFirst (𝟙 U))).obj p))
  exact exists_conjugate_composite (hoCat.map (relWitnessFirst u))
    (hoCat.map (relWitnessSecond u)) (hoCat.map (relWitnessComposite u))
    (hoCat.map (relWitnessDegen u)) (hoCatCompIso (relWitnessDegen_first u))
    (hoCatCompIso (relWitnessDegen_composite u)) (hoCat.map (relSecondEnd u))
    (hoCat.map (relVertexDegen u))
    (eqToIso (by rw [← hoCat.map_comp, ← hoCat.map_comp, relWitnessDegen_second]))
    hV T ((hoCat.map (relWitnessMap (𝟙 U) u rfl)).mapIso (asIso r))
    ((hoCat.map (relWitnessMap (𝟙 U) u rfl)).mapIso w ≪≫
      eqToIso (Functor.congr_obj (show hoCat.map (relWitnessDegen (𝟙 U)) ⋙
          hoCat.map (relWitnessMap (𝟙 U) u rfl) =
            hoCat.map (relHomMap (𝟙 U) u rfl) ⋙ hoCat.map (relWitnessDegen u) by
          rw [← hoCat.map_comp, ← hoCat.map_comp, relWitnessMap_comp_degen])
        ((hoCat.map (relWitnessFirst (𝟙 U))).obj p)))
    φ i h₂ h₀

/-- The morphism of witnesses with vertices in a contractible source whose first side comes from
it has as composite a conjugate of its second side. -/
theorem exists_conjugate_relWitness_second {U X : NUpleSimplicialSpace.{u} (n + 2)} (u : U ⟶ X)
    (sU : IsNFoldSegal U) (hU : ∀ M, IsWeakEquivalence (toUnit (U.obj M)))
    (hX : IsCompleteNFoldSegal X) (e : U.Obj) {p q : hoCat (relWitness (𝟙 U))}
    (T : (hoCat.map (relWitnessMap (𝟙 U) u rfl)).obj p ⟶
      (hoCat.map (relWitnessMap (𝟙 U) u rfl)).obj q) (r : p ⟶ q) {A : hoCat (relHom u)}
    (φ : A ⟶ A)
    (i : (hoCat.map (relWitnessSecond u)).obj ((hoCat.map (relWitnessMap (𝟙 U) u rfl)).obj p) ≅ A)
    (h₂ : (hoCat.map (relWitnessSecond u)).map T = (i.hom ≫ φ ≫ i.inv) ≫
      (hoCat.map (relWitnessSecond u)).map ((hoCat.map (relWitnessMap (𝟙 U) u rfl)).map r))
    (h₀ : (hoCat.map (relWitnessFirst u)).map T =
      (hoCat.map (relWitnessFirst u)).map ((hoCat.map (relWitnessMap (𝟙 U) u rfl)).map r)) :
    ∃ i' : (hoCat.map (relWitnessComposite u)).obj
        ((hoCat.map (relWitnessMap (𝟙 U) u rfl)).obj p) ≅ A,
      (hoCat.map (relWitnessComposite u)).map T = (i'.hom ≫ φ ≫ i'.inv) ≫
        (hoCat.map (relWitnessComposite u)).map
          ((hoCat.map (relWitnessMap (𝟙 U) u rfl)).map r) := by
  have kU := sU.kanComplex_level
  have kX := hX.1.kanComplex_level
  have := (isPairSpan_relWitness u sU hU hX e).symm.isEquivalence
  let W := relWitness (𝟙 U)
  have sW : IsNFoldSegal W := isNFoldSegal_relWitness _ sU sU
  have hW : ∀ M, IsWeakEquivalence (toUnit (W.obj M)) := fun K =>
    isWeakEquivalence_toUnit_relWitness_id hU kU K
  have hV : ∀ v : hoCat (relVertex u), Subsingleton (v ⟶ v) := fun v =>
    subsingleton_hom_of_contractible
      (isNFoldSegal_hoPullbackFunctor _ _ (hX.1.curry_obj _) (hX.1.curry_obj _)
        (sU.curry_obj _)) (isWeakEquivalence_toUnit_relVertex u hU kU kX) v v
  have : IsIso r := ⟨(nonempty_iso_of_contractible sW hW q p).some.hom,
    (subsingleton_hom_of_contractible sW hW p p).elim _ _,
    (subsingleton_hom_of_contractible sW hW q q).elim _ _⟩
  obtain ⟨w⟩ := nonempty_iso_of_contractible sW hW p
    ((hoCat.map (relWitnessDegenLeft (𝟙 U))).obj
      ((hoCat.map (relWitnessSecond (𝟙 U))).obj p))
  exact exists_conjugate_composite (hoCat.map (relWitnessSecond u))
    (hoCat.map (relWitnessFirst u)) (hoCat.map (relWitnessComposite u))
    (hoCat.map (relWitnessDegenLeft u)) (hoCatCompIso (relWitnessDegenLeft_second u))
    (hoCatCompIso (relWitnessDegenLeft_composite u)) (hoCat.map (relFirstEnd u))
    (hoCat.map (relVertexDegen u))
    (eqToIso (by rw [← hoCat.map_comp, ← hoCat.map_comp, relWitnessDegenLeft_first]))
    hV T ((hoCat.map (relWitnessMap (𝟙 U) u rfl)).mapIso (asIso r))
    ((hoCat.map (relWitnessMap (𝟙 U) u rfl)).mapIso w ≪≫
      eqToIso (Functor.congr_obj (show hoCat.map (relWitnessDegenLeft (𝟙 U)) ⋙
          hoCat.map (relWitnessMap (𝟙 U) u rfl) =
            hoCat.map (relHomMap (𝟙 U) u rfl) ⋙ hoCat.map (relWitnessDegenLeft u) by
          rw [← hoCat.map_comp, ← hoCat.map_comp, relWitnessMap_comp_degenLeft])
        ((hoCat.map (relWitnessSecond (𝟙 U))).obj p)))
    φ i h₂ h₀

end Conjugates

section Closed

variable {U X : NUpleSimplicialSpace.{0} 3} (u : U ⟶ X)

/-- The map from the witnesses of `U` to those of `X` with vertices in `U`. -/
abbrev endsWitness : relWitness (𝟙 U) ⟶ relWitness u :=
  relWitnessMap (𝟙 U) u rfl

/-- The witnesses of the composition of closed 2-morphisms along their objects: the witnesses with
vertices in `U` whose own ends lie in the witnesses of `U`. -/
abbrev closedWitness : NUpleSimplicialSpace.{0} 1 :=
  relHom (endsWitness u)

/-- The first side of a closed witness. -/
def closedWitnessFirst : closedWitness u ⟶ closedTwo u :=
  relHomMap (relWitnessFirst (𝟙 U)) (relWitnessFirst u) (relWitnessMap_comp_first _ _ _)

/-- The second side of a closed witness. -/
def closedWitnessSecond : closedWitness u ⟶ closedTwo u :=
  relHomMap (relWitnessSecond (𝟙 U)) (relWitnessSecond u) (relWitnessMap_comp_second _ _ _)

/-- The composite of a closed witness. -/
def closedWitnessComposite : closedWitness u ⟶ closedTwo u :=
  relHomMap (relWitnessComposite (𝟙 U)) (relWitnessComposite u)
    (relWitnessMap_comp_composite _ _ _)

/-- The closed witnesses that come from `U`. -/
def closedWitnessUnit : relHom (𝟙 (relWitness (𝟙 U))) ⟶ closedWitness u :=
  relHomMap (𝟙 _) (endsWitness u) rfl

/-- A morphism of closed witnesses has as third side a conjugate of a side split by a degeneracy,
when the remaining side, on the degeneracies a degenerate arrow, comes from `U`. -/
theorem exists_conjugate_closedSide (sU : IsNFoldSegal U)
    (hU : ∀ M, IsWeakEquivalence (toUnit (U.obj M))) (hX : IsCompleteNFoldSegal X) (e : U.Obj)
    {α β γ : relWitness u ⟶ relHom u} {α' β' γ' : relWitness (𝟙 U) ⟶ relHom (𝟙 U)}
    {σ : relHom u ⟶ relWitness u} {σ' : relHom (𝟙 U) ⟶ relWitness (𝟙 U)}
    {ε : relHom u ⟶ relVertex u} {ε' : relHom (𝟙 U) ⟶ relVertex (𝟙 U)}
    (hα : endsWitness u ≫ α = α' ≫ endsRel u) (hβ : endsWitness u ≫ β = β' ≫ endsRel u)
    (hγ : endsWitness u ≫ γ = γ' ≫ endsRel u) (hσ : endsRel u ≫ σ = σ' ≫ endsWitness u)
    (hε : endsRel u ≫ ε = ε' ≫ relVertexMap (u := 𝟙 U) (u' := u) (𝟙 U) u rfl)
    (hσα : σ ≫ α = 𝟙 _) (hσα' : σ' ≫ α' = 𝟙 _) (hσγ : σ ≫ γ = 𝟙 _) (hσγ' : σ' ≫ γ' = 𝟙 _)
    (hσβ : σ ≫ β = ε ≫ relVertexDegen u) (hσβ' : σ' ≫ β' = ε' ≫ relVertexDegen (𝟙 U))
    (hspan : IsPairSpan α β) {F₂ F₀ F₁ : closedWitness u ⟶ closedTwo u}
    (e₂ : F₂ = relHomMap α' α hα) (e₀ : F₀ = relHomMap β' β hβ) (e₁ : F₁ = relHomMap γ' γ hγ)
        {p q : hoCat (relHom (𝟙 (relWitness (𝟙 U))))}
    (T : (hoCat.map (closedWitnessUnit u)).obj p ⟶ (hoCat.map (closedWitnessUnit u)).obj q)
    (r : p ⟶ q) {A : hoCat (closedTwo u)} (φ : A ⟶ A)
    (i : (hoCat.map F₂).obj ((hoCat.map (closedWitnessUnit u)).obj p) ≅ A)
    (h₂ : (hoCat.map F₂).map T = (i.hom ≫ φ ≫ i.inv) ≫
      (hoCat.map F₂).map ((hoCat.map (closedWitnessUnit u)).map r))
    (h₀ : (hoCat.map F₀).map T =
      (hoCat.map F₀).map ((hoCat.map (closedWitnessUnit u)).map r)) :
    ∃ i' : (hoCat.map F₁).obj ((hoCat.map (closedWitnessUnit u)).obj p) ≅ A,
      (hoCat.map F₁).map T = (i'.hom ≫ φ ≫ i'.inv) ≫
        (hoCat.map F₁).map ((hoCat.map (closedWitnessUnit u)).map r) := by
  have kU := sU.kanComplex_level
  have kX := hX.1.kanComplex_level
  let W := relWitness (𝟙 U)
  have sW : IsNFoldSegal W := isNFoldSegal_relWitness _ sU sU
  have hW : ∀ M, IsWeakEquivalence (toUnit (W.obj M)) :=
    isWeakEquivalence_toUnit_relWitness_id hU kU
  have hR : ∀ M, IsWeakEquivalence (toUnit ((relHom (𝟙 U)).obj M)) :=
    isWeakEquivalence_toUnit_relHom (𝟙 U) hU kU kU hU
  have kR := kanComplex_relHom_obj (𝟙 U) kU kU
  let eW : W.Obj := objMap (compSpaceToRelWitness (𝟙 U) e e e) (U.idComp e)
  have : ((hoCat.map F₂).prod' (hoCat.map F₀)).IsEquivalence :=
    e₂ ▸ e₀ ▸ (isPairSpan_relHomMap hspan α' β' hα hβ sW kR kR hW hR hR eW).isEquivalence
  have sV : ∀ {Z : NUpleSimplicialSpace.{0} 3} (v : U ⟶ Z), IsNFoldSegal Z →
      IsNFoldSegal (relVertex v) := fun v hZ =>
    isNFoldSegal_hoPullbackFunctor _ _ (hZ.curry_obj _) (hZ.curry_obj _) (sU.curry_obj _)
  have hV : ∀ v : hoCat (relHom (relVertexMap (u := 𝟙 U) (u' := u) (𝟙 U) u rfl)),
      Subsingleton (v ⟶ v) := fun v =>
    subsingleton_hom_of_contractible (CellSeparation.isNFoldSegal_relHom _ (sV _ sU) (sV _ hX.1))
      (isWeakEquivalence_toUnit_relHom _ (isWeakEquivalence_toUnit_relVertex (𝟙 U) hU kU kU)
        (sV _ sU).kanComplex_level (sV _ hX.1).kanComplex_level
        (isWeakEquivalence_toUnit_relVertex u hU kU kX)) v v
  have sK := CellSeparation.isNFoldSegal_relHom (𝟙 W) sW sW
  have hK : ∀ M, IsWeakEquivalence (toUnit ((relHom (𝟙 W)).obj M)) :=
    isWeakEquivalence_toUnit_relHom (𝟙 W) hW sW.kanComplex_level sW.kanComplex_level hW
  have : IsIso r := ⟨(nonempty_iso_of_contractible sK hK q p).some.hom,
    (subsingleton_hom_of_contractible sK hK p p).elim _ _,
    (subsingleton_hom_of_contractible sK hK q q).elim _ _⟩
  let d₂ : relHom (𝟙 W) ⟶ closedTwoZero U := relHomMap α' α' (by simp [W])
  let s₀ : closedTwoZero U ⟶ relHom (𝟙 W) := relHomMap σ' σ' (by simp [W])
  have hs : s₀ ≫ closedWitnessUnit u = closedTwoUnit u ≫ relHomMap σ' σ hσ :=
    relHomMap_comp_eq _ _ _ _ _ _ _ _ _ _ _ _ (by simp [W]) hσ.symm
  obtain ⟨w⟩ := nonempty_iso_of_contractible sK hK p
    ((hoCat.map s₀).obj ((hoCat.map d₂).obj p))
  refine exists_conjugate_composite (hoCat.map F₂)
    (hoCat.map F₀) (hoCat.map F₁)
    (hoCat.map (relHomMap σ' σ hσ))
    (hoCatCompIso ((congrArg (relHomMap σ' σ hσ ≫ ·) e₂).trans
      (relHomMap_comp_eq_id _ _ _ _ _ _ hσα' hσα)))
    (hoCatCompIso ((congrArg (relHomMap σ' σ hσ ≫ ·) e₁).trans
      (relHomMap_comp_eq_id _ _ _ _ _ _ hσγ' hσγ)))
    (hoCat.map (relHomMap ε' ε hε))
    (hoCat.map (relHomMap (relVertexDegen (𝟙 U)) (relVertexDegen u)
      (relVertexMap_comp_degen _ _ _)))
    (eqToIso ?_) hV T ((hoCat.map (closedWitnessUnit u)).mapIso (asIso r))
    ((hoCat.map (closedWitnessUnit u)).mapIso w ≪≫
      eqToIso (Functor.congr_obj (show hoCat.map s₀ ⋙ hoCat.map (closedWitnessUnit u) =
          hoCat.map (closedTwoUnit u) ⋙ hoCat.map (relHomMap σ' σ hσ) by
          rw [← hoCat.map_comp, ← hoCat.map_comp, hs]) ((hoCat.map d₂).obj p)))
    φ i h₂ h₀
  rw [← hoCat.map_comp, ← hoCat.map_comp]
  rw [e₀]
  exact congrArg hoCat.map (relHomMap_comp_eq _ _ _ _ _ _ _ _ _ _ _ _ hσβ' hσβ)

/-- A morphism of closed witnesses whose second side comes from `U` has as composite a conjugate
of its first side. -/
theorem exists_conjugate_closedWitness (sU : IsNFoldSegal U)
    (hU : ∀ M, IsWeakEquivalence (toUnit (U.obj M))) (hX : IsCompleteNFoldSegal X) (e : U.Obj)
    {p q : hoCat (relHom (𝟙 (relWitness (𝟙 U))))}
    (T : (hoCat.map (closedWitnessUnit u)).obj p ⟶ (hoCat.map (closedWitnessUnit u)).obj q)
    (r : p ⟶ q) {A : hoCat (closedTwo u)} (φ : A ⟶ A)
    (i : (hoCat.map (closedWitnessFirst u)).obj ((hoCat.map (closedWitnessUnit u)).obj p) ≅ A)
    (h₂ : (hoCat.map (closedWitnessFirst u)).map T = (i.hom ≫ φ ≫ i.inv) ≫
      (hoCat.map (closedWitnessFirst u)).map ((hoCat.map (closedWitnessUnit u)).map r))
    (h₀ : (hoCat.map (closedWitnessSecond u)).map T =
      (hoCat.map (closedWitnessSecond u)).map ((hoCat.map (closedWitnessUnit u)).map r)) :
    ∃ i' : (hoCat.map (closedWitnessComposite u)).obj
        ((hoCat.map (closedWitnessUnit u)).obj p) ≅ A,
      (hoCat.map (closedWitnessComposite u)).map T = (i'.hom ≫ φ ≫ i'.inv) ≫
        (hoCat.map (closedWitnessComposite u)).map ((hoCat.map (closedWitnessUnit u)).map r) :=
  exists_conjugate_closedSide u sU hU hX e (relWitnessMap_comp_first _ _ _)
    (relWitnessMap_comp_second _ _ _) (relWitnessMap_comp_composite _ _ _)
    (relWitnessMap_comp_degen _ _ _) (relHomMap_comp_secondEnd _ _ _) (relWitnessDegen_first _)
        (relWitnessDegen_first _)
    (relWitnessDegen_composite _) (relWitnessDegen_composite _) (relWitnessDegen_second _)
    (relWitnessDegen_second _) (isPairSpan_relWitness u sU hU hX e) rfl rfl rfl T r φ i h₂ h₀

/-- A morphism of closed witnesses whose first side comes from `U` has as composite a conjugate
of its second side. -/
theorem exists_conjugate_closedWitness_second (sU : IsNFoldSegal U)
    (hU : ∀ M, IsWeakEquivalence (toUnit (U.obj M))) (hX : IsCompleteNFoldSegal X) (e : U.Obj)
    {p q : hoCat (relHom (𝟙 (relWitness (𝟙 U))))}
    (T : (hoCat.map (closedWitnessUnit u)).obj p ⟶ (hoCat.map (closedWitnessUnit u)).obj q)
    (r : p ⟶ q) {A : hoCat (closedTwo u)} (φ : A ⟶ A)
    (i : (hoCat.map (closedWitnessSecond u)).obj ((hoCat.map (closedWitnessUnit u)).obj p) ≅ A)
    (h₂ : (hoCat.map (closedWitnessSecond u)).map T = (i.hom ≫ φ ≫ i.inv) ≫
      (hoCat.map (closedWitnessSecond u)).map ((hoCat.map (closedWitnessUnit u)).map r))
    (h₀ : (hoCat.map (closedWitnessFirst u)).map T =
      (hoCat.map (closedWitnessFirst u)).map ((hoCat.map (closedWitnessUnit u)).map r)) :
    ∃ i' : (hoCat.map (closedWitnessComposite u)).obj
        ((hoCat.map (closedWitnessUnit u)).obj p) ≅ A,
      (hoCat.map (closedWitnessComposite u)).map T = (i'.hom ≫ φ ≫ i'.inv) ≫
        (hoCat.map (closedWitnessComposite u)).map ((hoCat.map (closedWitnessUnit u)).map r) :=
  exists_conjugate_closedSide u sU hU hX e (relWitnessMap_comp_second _ _ _)
    (relWitnessMap_comp_first _ _ _) (relWitnessMap_comp_composite _ _ _)
    (relWitnessMap_comp_degenLeft _ _ _) (relHomMap_comp_firstEnd _ _ _)
        (relWitnessDegenLeft_second _) (relWitnessDegenLeft_second _)
    (relWitnessDegenLeft_composite _) (relWitnessDegenLeft_composite _)
        (relWitnessDegenLeft_first _)
    (relWitnessDegenLeft_first _) (isPairSpan_relWitness u sU hU hX e).symm rfl rfl rfl
        T r φ i h₂ h₀

end Closed

end HigherFusion
