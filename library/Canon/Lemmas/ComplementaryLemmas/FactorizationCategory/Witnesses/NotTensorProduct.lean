import Canon.Lemmas.ComplementaryLemmas.FactorizationCategory.Relabel
import Canon.Lemmas.ComplementaryLemmas.FactorizationCategory.Witnesses.UnitFunctor
import Canon.Lemmas.ComplementaryLemmas.OrderedDiagram.Triangle

/-!
# Factorization categories whose products are not tensor products

If the product of the subsets over two disjoint sets is a tensor product, it determines all other
products of these subsets.  So the product of a lax factorization category need not be a tensor
product.

## Main results

* `ComplementaryLemmas.map_eq_map_of_isCoCartesianEdge`
* `ComplementaryLemmas.not_isCoCartesianEdge_signSubsets`
-/

open CategoryTheory SSet Simplicial Opposite InfinityCat

noncomputable section

namespace ComplementaryLemmas

variable {P : Type} {V : PresentableBase.{0, 0}} (C : LaxFactorizationCategory P V)
  {H : PointFamily P ⥤ TypeProd}

/-- The image of a family of subsets in the product of the infinity-categories of subsets. -/
theorem map_subsetsPoint {S T : PointFamily P} (f : S ⟶ T) (s : (H ⋙ subsetsOrder).obj S) :
    (show ((H ⋙ subsetsCat).obj S).carrier ⟶ ((H ⋙ subsetsCat).obj T).carrier from
      (H ⋙ subsetsCat).map f).app (op ⦋0⦌) (subsetsPoint _ s) =
        subsetsPoint _ ((H ⋙ subsetsOrder).map f s) :=
  funext fun _ => nerveEquiv.injective rfl

/-- **Products that are tensor products determine the others:** if the edge of a morphism of
families is coCartesian among the modules over the base, then two families of subsets with the same
image under it have the same image under every other morphism with the same map of indices. -/
theorem map_eq_map_of_isCoCartesianEdge (hC : C.toPresentable = setsMap H ≫ PowerSets.map)
    {S T U : PointFamily P} (f : S ⟶ T) (g : S ⟶ U)
    (hfg : (PointFamily.toNFinSucc P).app (op ⦋1⦌)
        ⟨(ComposableArrows.mk₁ f : (nerve (PointFamily P)) _⦋1⦌)⟩ =
      (PointFamily.toNFinSucc P).app (op ⦋1⦌)
        ⟨(ComposableArrows.mk₁ g : (nerve (PointFamily P)) _⦋1⦌)⟩)
    (hf : IsCoCartesianEdge (commutativeModulesOver.proj PrLTensor.proj V)
      (C.toMap.app (op ⦋1⦌) ⟨(ComposableArrows.mk₁ f : (nerve (PointFamily P)) _⦋1⦌)⟩))
    {s t : (H ⋙ subsetsOrder).obj S}
    (h : (H ⋙ subsetsOrder).map f s = (H ⋙ subsetsOrder).map f t) :
    (H ⋙ subsetsOrder).map g s = (H ⋙ subsetsOrder).map g t := by
  have hΘ : C.toMap ≫ (commutativeModulesOver PrLTensor.proj V).ι ≫
      commutativeModules.forget PrLTensor.proj ≫ PrLTensor.inclusion ≫ CatInftyTimes.product =
        strictDiagram (H ⋙ subsetsCat) := by
    rw [← C.diagram_eq_strictDiagram hC, LaxFactorizationCategory.diagram,
      LaxFactorizationCategory.toPresentable, Category.assoc, Category.assoc]
  have hp : C.toMap ≫ commutativeModulesOver.proj PrLTensor.proj V = PointFamily.toNFinSucc P :=
    C.toMap_proj
  rw [← hp] at hfg
  obtain ⟨b, hb⟩ := exists_areNaturallyEquivalent_of_isCoCartesianEdge f g C.toMap _ hΘ hfg hf
  have hJ : ∀ x y : OrderedElements.Fibre (H ⋙ subsetsOrder) U, (x ≅ y) → x = y := fun x y e =>
    OrderedElements.Fibre.ext (le_antisymm e.hom.down e.inv.down)
  have key := eq_of_areNaturallyEquivalent_nerve hJ (hb.comp_right (subsetsCatIso H U).hom)
  have ev (s : (H ⋙ subsetsOrder).obj S) : (subsetsCatIso H U).hom.app (op ⦋0⦌)
      (subsetsPoint _ ((H ⋙ subsetsOrder).map g s)) = (subsetsCatIso H U).hom.app (op ⦋0⦌)
        (b.app (op ⦋0⦌) (subsetsPoint _ ((H ⋙ subsetsOrder).map f s))) := by
    rw [← map_subsetsPoint, ← map_subsetsPoint]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app key (op ⦋0⦌)) (subsetsPoint _ s)
  have hst := (ev s).trans ((congrArg (fun a => (subsetsCatIso H U).hom.app (op ⦋0⦌)
    (b.app (op ⦋0⦌) (subsetsPoint _ a))) h).trans (ev t).symm)
  exact subsetsPoint_injective _ (((isIso_iff_bijective
    ((subsetsCatIso H U).hom.app (op ⦋0⦌))).1 inferInstance).1 hst)

/-- The two points and the third one if both are there. -/
def spread (S : Finset Bool) : Finset (Option Bool) :=
  if S = Finset.univ then Finset.univ else S.map .some

/-- Larger sets go to larger sets. -/
theorem spread_mono : Monotone spread := by decide

/-- Disjoint sets go to disjoint sets. -/
theorem disjoint_spread : ∀ S T, Disjoint S T → Disjoint (spread S) (spread T) := by decide

/-- The signs over the sets without the third point. -/
def signsAway : Finset (Option Bool) ⥤ CommMonCat.{0} :=
  monoidOn ℤˣ (fun S => S.Nonempty ∧ none ∉ S) fun _ _ _ h h' hS hU =>
    ⟨hS.1.mono h, fun hT => hU.2 (h' hT)⟩

/-- The lax factorization category on two points with the subsets of the signs at each point and
those of a point at both. -/
def signSubsets : LaxFactorizationCategory Bool (monoidBase signsAway) :=
  (ofMonoids signsAway).relabel (PointFamily.mapSets spread spread_mono disjoint_spread)
    (PointFamily.keepsMembers_mapSets (by decide))

/-- **The product of two points in this factorization category is not a tensor product.** -/
theorem not_isCoCartesianEdge_signSubsets :
    ¬ ∀ e : (nerve (PointFamily Bool)) _⦋1⦌, PointFamily.IsUnionEdge e →
      IsCoCartesianEdge (commutativeModulesOver.proj PrLTensor.proj (monoidBase signsAway))
        (signSubsets.toMap.app (op ⦋1⦌) ⟨e⟩) := fun hu => by
  let u : PointFamily.pair {true} {false} ⟶ PointFamily.single ({true} ∪ {false}) :=
    PointFamily.union (by decide)
  have h := hu (ComposableArrows.mk₁ u) fun j p hp => by
    rcases Finset.mem_union.1 hp with hp | hp
    · exact ⟨(0 : Fin 2), congrArg some (Subsingleton.elim (α := Fin 1) 0 j), hp⟩
    · exact ⟨(1 : Fin 2), congrArg some (Subsingleton.elim (α := Fin 1) 0 j), hp⟩
  let S : Fin 2 → Finset (Option Bool) := fun i => spread (![{true}, {false}] i)
  let U : Finset (Option Bool) := {some true, some false}
  have hS : Disjoint (S 0) (S 1) := by decide
  let f := PointFamily.join (S := S) (U := spread ({true} ∪ {false})) (by decide) hS
  have hSU : ∀ i, S i ⊆ U := by decide
  let g := PointFamily.join hSU hS
  have hf : IsCoCartesianEdge (commutativeModulesOver.proj PrLTensor.proj (monoidBase signsAway))
      ((ofMonoids signsAway).toMap.app (op ⦋1⦌)
        ⟨(ComposableArrows.mk₁ f : (nerve (PointFamily (Option Bool))) _⦋1⦌)⟩) :=
    (congrArg (fun x : (nerve (PointFamily (Option Bool))) _⦋1⦌ =>
      IsCoCartesianEdge (commutativeModulesOver.proj PrLTensor.proj (monoidBase signsAway))
        ((ofMonoids signsAway).toMap.app (op ⦋1⦌) ⟨x⟩)) (nerveMap_app_mk₁
          (PointFamily.mapSets spread spread_mono disjoint_spread) u)).mp h
  let s : ∀ i, Set (signsAway.obj (S i)) := fun _ => {1}
  let t : ∀ i, Set (signsAway.obj (S i)) := fun i => if i = 0 then {fun _ => -1} else {1}
  have hst : (monoidFamilies signsAway ⋙ subsetsOrder).map f s =
      (monoidFamilies signsAway ⋙ subsetsOrder).map f t := by
    refine funext fun j => ?_
    obtain rfl : (0 : Fin 1) = j := Subsingleton.elim (α := Fin 1) _ _
    have : IsEmpty (PLift ((spread ({true} ∪ {false})).Nonempty ∧
      none ∉ spread ({true} ∪ {false}))) := ⟨fun h => absurd h.down (by decide)⟩
    have hs : Subsingleton (signsAway.obj (spread ({true} ∪ {false}))) :=
      inferInstanceAs (Subsingleton (PLift ((spread ({true} ∪ {false})).Nonempty ∧
        none ∉ spread ({true} ∪ {false})) → ℤˣ))
    refine Set.ext fun m => (mem_map_join _ _ hS s m).trans (Iff.trans ?_
      (mem_map_join _ _ hS t m).symm)
    exact ⟨fun _ => ⟨_, rfl, _, rfl, hs.elim _ _⟩, fun _ => ⟨_, rfl, _, rfl, hs.elim _ _⟩⟩
  have key := map_eq_map_of_isCoCartesianEdge (ofMonoids signsAway)
    (toPresentable_ofMonoids signsAway) f g (congrArg (fun x => NFin.ofULift.app (op ⦋1⦌) ⟨x⟩)
      ((nerveMap_app_mk₁ _ f).trans (nerveMap_app_mk₁ _ g).symm)) hf hst
  let m : signsAway.obj U := fun _ => -1
  have hc : ∀ i, (S i).Nonempty ∧ none ∉ S i := by decide
  have h₀ : (signsAway.map (homOfLE (hSU 0))).hom (fun _ => -1) = m :=
    monoidOn_map _ _ _ _ (hc 0) _
  obtain ⟨a, rfl, b, rfl, hab⟩ := (mem_map_join signsAway hSU hS s m).1
    ((Set.ext_iff.1 (congrFun key (0 : Fin 1)) m).2 ((mem_map_join signsAway hSU hS t m).2
      ⟨_, rfl, _, rfl, by rw [h₀, map_one, mul_one]⟩))
  rw [map_one, map_one, mul_one] at hab
  exact absurd (congrFun hab ⟨by decide⟩) (by decide : (1 : ℤˣ) ≠ -1)

end ComplementaryLemmas

end
