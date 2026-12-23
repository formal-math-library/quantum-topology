import Canon.FurtherTheory.IntervalModules
import Canon.ChainFactorization.DeligneCentre
import Canon.Lemmas.ChainFactorization.CubeAlgebras
import Canon.Lemmas.FurtherTheory.DefectTriples.CoCartesianPairs
import Canon.Lemmas.FurtherTheory.DefectTriples.GridRestriction
import Canon.Lemmas.FurtherTheory.DefectTriples.IntervalValues
import Canon.Lemmas.FurtherTheory.IntervalModules.Edges
import Canon.Lemmas.FurtherTheory.IntervalModules.Equivalence

/-!
# Tests for little intervals as algebras

A family of unions of intervals becomes the family with the same members and one algebra colour
for each interval.  Two intervals in one are multiplied the left one first, also where the right
one has the smaller number, and the empty union gives the unit.  The map lies over the members,
preserves coCartesian edges and gives back the colours of the intervals of grids.  It is an
equivalence onto the families of algebra colours: little intervals are associative algebras.
-/

namespace FurtherTheory

universe w

open CategoryTheory MonoidalCategory Opposite Simplicial SSet InfinityCat FactorizationHomology
open ChainFactorization LittleIntervals

noncomputable section

/-- A family with `c i` intervals in the member `i` becomes the family with the same members and
`c i` algebra colours in the member `i`, none of them marked as a module. -/
theorem intervalModules_vertex {m : ℕ} (c : Fin m → ℕ) :
    ∃ ix : Fin (∑ i, c i) → Fin m,
      intervalModules.{w}.app (op ⦋0⦌) (cubesVertex (d := 1) c) =
          (ComposableArrows.mk₀ (⟨m, leftModuleOperad.Pair.mk (∑ i, c i) ∅, ix⟩ :
            ModuleFamily.{w}) : (nerve ModuleFamily.{w}) _⦋0⦌) ∧
        ∀ i, Nat.card {a // ix a = i} = c i := by
  refine ⟨_, intervalModules_app_cubesVertex c, fun i => ?_⟩
  refine Nat.card_eq_of_bijective (α := Fin (c i))
    (fun x => ⟨finSigmaFinEquiv ⟨i, x⟩, congrArg Sigma.fst (Equiv.symm_apply_apply _ _)⟩)
    ⟨fun x y h => ?_, fun ⟨a, ha⟩ => ?_⟩ |>.symm.trans (Nat.card_fin _)
  · exact eq_of_heq (Sigma.mk.inj (finSigmaFinEquiv.injective (congrArg Subtype.val h))).2
  · subst ha
    exact ⟨(finSigmaFinEquiv.symm a).2, Subtype.ext (finSigmaFinEquiv.apply_symm_apply a)⟩

/-- The colours lie over the members. -/
theorem intervalModules_over_members :
    intervalModules.{w} ≫ moduleEnvelope = cubeFamilies.proj 1 :=
  intervalModules_comp_moduleEnvelope

/-- A half of the interval: the right one first. -/
def halfInterval (c : Fin 2) : RectMap 1 :=
  ⟨(fun _ => 1 / 2, fun _ => if c = 0 then 1 / 2 else -(1 / 2)), fun _ => by
    dsimp only
    constructor
    · norm_num
    · split <;> norm_num⟩

/-- The two halves do not meet. -/
theorem injective_halves :
    Function.Injective (rectMap (fun _ : Fin 2 => (0 : Fin 1)) halfInterval) := by
  rintro ⟨c, y⟩ ⟨c', y'⟩ h
  have h0 : (1 / 2 : ℝ) * y.1 0 + (if c = 0 then 1 / 2 else -(1 / 2)) =
      1 / 2 * y'.1 0 + (if c' = 0 then 1 / 2 else -(1 / 2)) :=
    congrArg (fun p : Fin 1 × Cube 1 => p.2.1 0) h
  obtain ⟨l, r⟩ := abs_lt.1 (y.2 0)
  obtain ⟨l', r'⟩ := abs_lt.1 (y'.2 0)
  have hc : c = c' := by
    fin_cases c <;> fin_cases c' <;> simp_all <;> linarith
  subst hc
  exact Prod.ext rfl (Subtype.ext (funext fun i => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    linarith))

/-- The union of the two halves in the interval, as a morphism of families. -/
def twoHalves :
    (show RectFam.{w} 1 from ⟨FrFam.of fun _ : Fin 1 => Sum.inl 2, fun _ => IsRectPair.id 2⟩) ⟶
      (show RectFam.{w} 1 from ⟨FrFam.of fun _ : Fin 1 => Sum.inl 1, fun _ => IsRectPair.id 1⟩) :=
  ⟨FrFam.singleHom (ofRectData (fun _ => 0) halfInterval injective_halves),
    fun _ => isRect_ofRectData _ _ injective_halves⟩

/-- The two halves are an edge of the families of unions of intervals. -/
theorem twoHalves_mem : (FrOp.ofNerve 1).app (op ⦋1⦌) (ComposableArrows.mk₁ twoHalves.{w}.1) ∈
    (cubeFamilies.{w} 1).obj (op ⦋1⦌) :=
  Eq.mp (congrArg (· ∈ (cubeFamilies.{w} 1).obj (op ⦋1⦌))
      (RectFam.nerveMap_app_edge twoHalves.{w}))
    ((RectFam.nerveIso.{w} (n := 1)).hom.app (op ⦋1⦌)
      ((CoherentNerve.ofNerve (RectFam.{w} 1)).app (op ⦋1⦌)
        (ComposableArrows.mk₁ twoHalves.{w}))).2

/-- Two intervals in one are multiplied the left one first: numbered from the right, the fibre
is the second followed by the first. -/
theorem intervalModules_twoHalves
    (hm : (FrOp.ofNerve 1).app (op ⦋1⦌) (ComposableArrows.mk₁ twoHalves.{w}.1) ∈
      (cubeFamilies.{w} 1).obj (op ⦋1⦌)) :
    intervalModules.app (op ⦋1⦌) (⟨_, hm⟩ : (cubeFamilies.{w} 1 : SSet.{w}) _⦋1⦌) =
        (ComposableArrows.mk₁ (intervalModulesFunctor.1.map twoHalves) :
          (nerve ModuleFamily.{w}) _⦋1⦌) ∧
      ((intervalModulesFunctor.1.map twoHalves.{w}).1.1.fibre ⟨0, Nat.one_pos⟩).map Fin.val =
        [1, 0] := by
  refine ⟨intervalModules_app_edge _ hm, ?_⟩
  have hmid : ∀ a : Fin 2, middleImage twoHalves.{w} a =
      some (⟨(0 : Fin 1), (0 : Fin 1)⟩, (halfInterval a).apply middle) := by
    intro a
    have hs : (finSigmaFinEquiv (n := fun _ : Fin 1 => 2)).symm (a.cast (by simp)) =
        ⟨0, a⟩ := by
      rw [Equiv.symm_apply_eq]
      exact Fin.ext (by simp [finSigmaFinEquiv_apply])
    exact congrArg (fun q : Σ _ : Fin 1, Fin 2 => pointImage twoHalves.{w}.1 (q, middle)) hs
  have hpos : ∀ a : Fin 2, position twoHalves.{w} a = if a = 0 then 1 / 2 else -(1 / 2) := by
    intro a
    refine (congrArg (fun u => u.elim (0 : ℝ) fun v => v.2.1 0) (hmid a)).trans ?_
    exact apply_middle _
  refine (congrArg (List.map Fin.val) (fibre_eq twoHalves.{w} ⟨0, Nat.one_pos⟩
    (l := [(⟨1, Nat.one_lt_two⟩ : Fin 2), (⟨0, Nat.zero_lt_two⟩ : Fin 2)])
    (List.pairwise_pair.2 ?_) fun a => iff_of_true ?_ ?_)).trans rfl
  · rw [hpos, hpos]
    norm_num
  · fin_cases a
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_self
  · exact (congrArg (Option.map fun u => finSigmaFinEquiv u.1) (hmid a)).trans
      (congrArg some (Subsingleton.elim (α := Fin 1) _ _))

/-- The order of a fibre is the one of the images: if one interval comes before another, every
point of its image is left of every point of the image of the other. -/
theorem intervalModulesFunctor_fibre_left_of {A B : RectFam.{w} 1} (F : A ⟶ B)
    (b : Fin (modulesOf B).points.1) {a a' : Fin (modulesOf A).points.1}
    (h : [a, a'].Sublist ((intervalModulesFunctor.1.map F).1.1.fibre b)) (y y' : Cube 1) :
    ∃ z z' : Cube 1, pointImage F.1 (finSigmaFinEquiv.symm a, y) =
        some (finSigmaFinEquiv.symm b, z) ∧
      pointImage F.1 (finSigmaFinEquiv.symm a', y') = some (finSigmaFinEquiv.symm b, z') ∧
      z.1 0 < z'.1 0 := by
  have hlt : position F a < position F a' :=
    List.rel_of_pairwise_cons (List.Pairwise.sublist h (pairwise_fibre F b)) List.mem_cons_self
  obtain ⟨w, hw, hp⟩ := middleImage_eq ((mem_fibre F a b).1 (h.subset List.mem_cons_self))
  obtain ⟨w', hw', hp'⟩ := middleImage_eq
    ((mem_fibre F a' b).1 (h.subset (List.mem_cons_of_mem _ List.mem_cons_self)))
  obtain ⟨σ, hσ⟩ := exists_rect_pointImage F.2 hw
  obtain ⟨ρ, hρ⟩ := exists_rect_pointImage F.2 hw'
  refine ⟨_, _, hσ y, hρ y', pointImage_lt F.2 (hσ y) (hρ y') hw hw' (Or.inr ⟨fun e => ?_, ?_⟩)⟩
  · exact hlt.ne (congrArg (position F) (finSigmaFinEquiv.symm.injective e))
  · rw [← hp, ← hp']
    exact hlt

/-- The intervals of a member that is sent to the base point are sent to the base point. -/
theorem intervalModulesFunctor_map_none {A B : RectFam.{w} 1} (F : A ⟶ B)
    (a : Fin (modulesOf A).points.1) {u : PUnit.{1}}
    (h : F.1.1 ((modulesOf A).index a) = Sum.inl u) :
    (intervalModulesFunctor.1.map F).1.1.map a = none := by
  change Option.map _ (slotImage (F.1.1 ((finSigmaFinEquiv.symm a).1)) _) = none
  erw [h]
  rfl

/-- A coCartesian edge of families goes to a coCartesian edge. -/
theorem intervalModules_preserves_coCartesian (e : (cubeFamilies.{w} 1 : SSet.{w}) _⦋1⦌)
    (he : IsCoCartesianEdge (cubeFamilies.proj 1) e) :
    IsCoCartesianEdge moduleEnvelope (intervalModules.app _ e) :=
  isCoCartesianEdge_intervalModules e he

/-- On the intervals of grids it gives the colours of the intervals of the grid. -/
theorem intervalModules_on_grids :
    CubeGrid.toCubeFamilies.{w} 1 ≫ intervalModules = gridModules :=
  toCubeFamilies_intervalModules

/-! ### The map on edges -/

/-- The map itself sends the union of the two halves to the product of two elements in which the
left half comes first: numbered from the right, the second is multiplied before the first. -/
theorem intervalModules_leftFirst
    (hm : (FrOp.ofNerve 1).app (op ⦋1⦌) (ComposableArrows.mk₁ twoHalves.{w}.1) ∈
      (cubeFamilies.{w} 1).obj (op ⦋1⦌)) :
    ∃ f : modulesOf (RectFam.cubes.{w} fun _ : Fin 1 => 2) ⟶
        modulesOf (RectFam.cubes fun _ : Fin 1 => 1),
      intervalModules.app (op ⦋1⦌) (⟨_, hm⟩ : (cubeFamilies.{w} 1 : SSet.{w}) _⦋1⦌) =
          (ComposableArrows.mk₁ f : (nerve ModuleFamily.{w}) _⦋1⦌) ∧
        (f.1.1.fibre ⟨0, Nat.one_pos⟩).map Fin.val = [1, 0] :=
  ⟨_, intervalModules_twoHalves hm⟩

/-- The empty union in the interval, as a morphism of families. -/
def emptyUnion : RectFam.cubes.{w} (n := 1) (fun _ : Fin 1 => 0) ⟶ RectFam.cubes fun _ : Fin 1 => 1 :=
  ⟨FrFam.singleHom (ofRectData Fin.elim0 Fin.elim0 fun x => x.1.elim0),
    fun _ => isRect_ofRectData _ _ fun x => x.1.elim0⟩

/-- The empty union in the interval goes to the unit: the member is kept and no element is
multiplied. -/
theorem intervalModules_unit
    (hm : (FrOp.ofNerve 1).app (op ⦋1⦌) (ComposableArrows.mk₁ emptyUnion.{w}.1) ∈
      (cubeFamilies.{w} 1).obj (op ⦋1⦌)) :
    ∃ f : modulesOf (RectFam.cubes.{w} fun _ : Fin 1 => 0) ⟶
        modulesOf (RectFam.cubes fun _ : Fin 1 => 1),
      intervalModules.app (op ⦋1⦌) (⟨_, hm⟩ : (cubeFamilies.{w} 1 : SSet.{w}) _⦋1⦌) =
          (ComposableArrows.mk₁ f : (nerve ModuleFamily.{w}) _⦋1⦌) ∧
        f.1.2 ⟨0, Nat.one_pos⟩ = some ⟨0, Nat.one_pos⟩ ∧ f.1.1.fibre ⟨0, Nat.one_pos⟩ = [] := by
  refine ⟨_, intervalModules_app_edge emptyUnion hm, ?_, ?_⟩
  · rfl
  · exact List.eq_nil_iff_forall_not_mem.2 fun a _ =>
      ((finSigmaFinEquiv (n := fun _ : Fin 1 => 0)).symm a).2.elim0

/-- An edge of the families of unions of intervals is that of a morphism, and the map is the only
one that sends each of them to its operation: nothing else is chosen on higher simplices. -/
theorem intervalModules_unique {f : (cubeFamilies.{w} 1 : SSet.{w}) ⟶ nerve ModuleFamily.{w}}
    (hf : ∀ {A B : RectFam.{w} 1} (F : A ⟶ B)
      (hm : (FrOp.ofNerve 1).app (op ⦋1⦌) (ComposableArrows.mk₁ F.1) ∈
        (cubeFamilies.{w} 1).obj (op ⦋1⦌)),
      f.app (op ⦋1⦌) (⟨_, hm⟩ : (cubeFamilies.{w} 1 : SSet.{w}) _⦋1⦌) =
        (ComposableArrows.mk₁ (intervalModulesFunctor.1.map F) : (nerve ModuleFamily.{w}) _⦋1⦌)) :
    f = intervalModules :=
  eq_intervalModules hf

/-! ### Little intervals are associative algebras -/

/-- The rectilinear morphisms with a given operation form a contractible space: an embedding of
intervals in an interval is, up to isotopy, the order of the images and nothing else. -/
theorem intervalModulesFunctor_contractible {A B : RectFam.{w} 1}
    (φ : intervalModulesFunctor.1.obj A ⟶ intervalModulesFunctor.1.obj B) :
    ContractibleSpace {F : A ⟶ B // intervalModulesFunctor.1.map F = φ} :=
  contractibleSpace_operation φ

/-- The map is an equivalence of `∞`-categories from the families of unions of intervals onto the
families of algebra colours, the part of the envelope of left modules that is the envelope of the
associative operad. -/
theorem intervalModules_isEquivalence :
    ∃ π : (cubeFamilies.{w} 1 : SSet.{w}) ⟶
        nerve (ObjectProperty.FullSubcategory fun X : ModuleFamily.{w} => X.points.2 = ∅),
      π ≫ nerveMap (ObjectProperty.ι _) = intervalModules ∧ IsEquivalence π :=
  exists_isEquivalence_intervalModules

end

end FurtherTheory
