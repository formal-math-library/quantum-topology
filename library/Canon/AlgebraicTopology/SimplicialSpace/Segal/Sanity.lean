import Canon.AlgebraicTopology.SimplicialSpace.Segal
import Canon.Lemmas.AlgebraicTopology.CodiscreteSSet
import Canon.Lemmas.AlgebraicTopology.EuclideanCech
import Canon.Topology.Category.DeltaGenerated.Quillen.TwoOfThree
import Mathlib.AlgebraicTopology.SimplicialSet.Horn
import Mathlib.AlgebraicTopology.SimplicialSet.StrictSegal
import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory
import Mathlib.CategoryTheory.PUnit

universe v₁ u₁

open CategoryTheory Limits Opposite Simplicial SimplexCategory

namespace SegalSanity

/-- The empty Delta-generated space. -/
abbrev emptySpace : DeltaGenerated.{0} :=
  DeltaGenerated.of (DeltaGeneratedSpace.of (Y := PEmpty.{1}))

/-- The one-point Delta-generated space. -/
abbrev pointSpace : DeltaGenerated.{0} := DeltaGenerated.of PUnit.{1}

/-- The morphism `∅ → ∗`. -/
def emptyToPoint : emptySpace ⟶ pointSpace :=
  ObjectProperty.homMk (TopCat.ofHom ⟨fun _ => PUnit.unit, continuous_const⟩)

/-- Identities are weak homotopy equivalences. -/
theorem weq_id (X : DeltaGenerated.{0}) : DeltaGenerated.weakHomotopyEquivalences (𝟙 X) := by
  refine ⟨⟨fun a b h => ?_, fun b => ⟨b, ?_⟩⟩, fun n x => ⟨fun a b h => ?_, fun b => ⟨b, ?_⟩⟩⟩
  · induction a
    induction b
    exact h
  · induction b
    rfl
  · revert h
    exact Quotient.inductionOn₂ (s₁ := GenLoop.Homotopic.setoid (Fin n) x)
      (s₂ := GenLoop.Homotopic.setoid (Fin n) x) a b fun _ _ h => h
  · exact Quotient.inductionOn (s := GenLoop.Homotopic.setoid (Fin n) x) b
      fun _ => rfl

/-- The vertex components of the Segal map of a simplicial set. -/
theorem segalMap_vertex (Z : SimplicialObject Type) (n : ℕ) (z : Z _⦋n⦌) (i : Fin (n + 1)) :
    Multiequalizer.ι (Z.spineIndex n) (Sum.inl i) (Z.segalMap n z) =
      Z.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op z := by
  show (Z.segalMap n ≫ Multiequalizer.ι (Z.spineIndex n) (Sum.inl i)) z = _
  exact types_congr_hom (Multiequalizer.lift_ι _ _ _ _ _) z

/-- The edge components of the Segal map of a simplicial set. -/
theorem segalMap_edge (Z : SimplicialObject Type) (n : ℕ) (z : Z _⦋n⦌) (i : Fin n) :
    Multiequalizer.ι (Z.spineIndex n) (Sum.inr i) (Z.segalMap n z) = Z.map (mkOfSucc i).op z := by
  show (Z.segalMap n ≫ Multiequalizer.ι (Z.spineIndex n) (Sum.inr i)) z = _
  exact types_congr_hom (Multiequalizer.lift_ι _ _ _ _ _) z

/-- For the nerve of a category every Segal map `N_n → N_1 ×_{N_0} ⋯ ×_{N_0} N_1` is a
bijection (an `n`-simplex is a composable `n`-tuple of arrows). -/
theorem segalMap_nerve_bijective (D : Type) [SmallCategory D] (n : ℕ) :
    Function.Bijective (SimplicialObject.segalMap (nerve D : SimplicialObject Type) n) := by
  have hS := SSet.IsStrictSegal.segal (X := nerve D) n
  let Z : SimplicialObject Type := nerve D
  let I := Z.spineIndex n
  refine ⟨fun x y h => hS.1 (SSet.Path.ext ?_ ?_), fun w => ?_⟩
  · funext i
    exact (segalMap_vertex Z n x i).symm.trans
      ((congrArg (fun t => Multiequalizer.ι I (Sum.inl i) t) h).trans (segalMap_vertex Z n y i))
  · funext i
    exact (segalMap_edge Z n x i).symm.trans
      ((congrArg (fun t => Multiequalizer.ι I (Sum.inr i) t) h).trans (segalMap_edge Z n y i))
  · obtain ⟨z, hz⟩ := hS.2
      { vertex := fun i => Multiequalizer.ι I (Sum.inl i) w
        arrow := fun i => Multiequalizer.ι I (Sum.inr i) w
        arrow_src := fun i => types_congr_hom (Multiequalizer.condition I (Sum.inl i)) w
        arrow_tgt := fun i => types_congr_hom (Multiequalizer.condition I (Sum.inr i)) w }
    refine ⟨z, Concrete.multiequalizer_ext (I := I) (Z.segalMap n z) w ?_⟩
    rintro (i | i)
    · exact (segalMap_vertex Z n z i).trans (congrArg (fun p => SSet.Path.vertex p i) hz)
    · exact (segalMap_edge Z n z i).trans (congrArg (fun p => SSet.Path.arrow p i) hz)

/-- Degenerate case: `s_0 : Z_0 → Z(S_0)` is an isomorphism, the spine `S_0` being the point
`Δ[0]` (not the empty diagram, whose limit would be terminal). -/
theorem isIso_segalMap_zero {C : Type u₁} [Category.{v₁} C] [HasLimits C]
    (Z : SimplicialObject C) : IsIso (Z.segalMap 0) := by
  have h0 : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ :=
    SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun i => Subsingleton.elim (α := Fin 1) _ _))
  have hι : Z.segalMap 0 ≫ Multiequalizer.ι (Z.spineIndex 0) (.inl 0) = 𝟙 _ := by
    refine (Multiequalizer.lift_ι (Z.spineIndex 0) _ _ _ (Sum.inl 0)).trans ?_
    show Z.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = 𝟙 _
    rw [h0, op_id, Z.map_id]
  refine ⟨⟨Multiequalizer.ι (Z.spineIndex 0) (.inl 0), hι, ?_⟩⟩
  apply Multiequalizer.hom_ext
  rintro (i | i)
  · obtain rfl := Subsingleton.elim (α := Fin 1) i 0
    exact (Category.assoc _ _ _).trans
      ((congrArg (Multiequalizer.ι (Z.spineIndex 0) (Sum.inl 0) ≫ ·) hι).trans
        ((Category.comp_id _).trans (Category.id_comp _).symm))
  · exact i.elim0

/-- The constant simplicial space on the empty space. -/
abbrev emptySimplicialSpace : SimplicialObject DeltaGenerated.{0} :=
  (Functor.const SimplexCategoryᵒᵖ).obj emptySpace

/-- Degenerate case: every Segal map of the constant simplicial space on `∅` is a weak homotopy
equivalence (each `Z(S_n)` maps to `Z_0 = ∅`, so every Segal map is `∅ → ∅`). -/
theorem weq_segalMap_emptySimplicialSpace (k : ℕ) :
    DeltaGenerated.weakHomotopyEquivalences (emptySimplicialSpace.segalMap k) := by
  have : IsEmpty (emptySimplicialSpace.segalTarget k) :=
    ⟨fun t => PEmpty.elim
      ((Multiequalizer.ι (emptySimplicialSpace.spineIndex k) (.inl 0)).hom.hom t)⟩
  refine ⟨⟨fun a _ _ => ?_, fun b => ?_⟩, fun _ x => PEmpty.elim x⟩
  · exact (ZerothHomotopy.mk_surjective a).elim fun x _ => PEmpty.elim x
  · exact (ZerothHomotopy.mk_surjective b).elim fun t _ => isEmptyElim t

open unitInterval in
/-- The unit interval is path connected. -/
theorem pathConnectedSpace_unitInterval : PathConnectedSpace I :=
  isPathConnected_iff_pathConnectedSpace.mp ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩)

open unitInterval in
/-- A bijection onto a Delta-generated space in which every path is constant is a weak
homotopy equivalence. -/
theorem weq_of_bijective {A B : DeltaGenerated.{0}} (f : A ⟶ B)
    (hB : ∀ a b : B, Joined a b → a = b) (hf : Function.Bijective f.hom.hom) :
    DeltaGenerated.weakHomotopyEquivalences f := by
  refine ⟨⟨fun a b h => ?_, fun b => ?_⟩, fun n x => ⟨fun a b h => ?_, fun b => ?_⟩⟩
  · induction a with | mk a => ?_
    induction b with | mk b => ?_
    exact congrArg _ (hf.1 (hB _ _ (Quotient.exact h)))
  · induction b with | mk b => ?_
    obtain ⟨a, rfl⟩ := hf.2 b
    exact ⟨.mk a, rfl⟩
  · induction a using Quotient.inductionOn' with | h p => ?_
    induction b using Quotient.inductionOn' with | h q => ?_
    obtain ⟨H⟩ := Quotient.exact h
    have hpq : p = q := Subtype.ext (ContinuousMap.ext fun c => hf.1 (hB _ _
      ⟨⟨⟨fun t => H (t, c), by fun_prop⟩, H.apply_zero c, H.apply_one c⟩⟩))
    rw [hpq]
  · induction b using Quotient.inductionOn' with | h q => ?_
    let c₀ : Fin n → I := fun _ => 0
    have : PathConnectedSpace I := pathConnectedSpace_unitInterval
    have hq : ∀ c, q c = q c₀ := fun c => hB _ _
      ((PathConnectedSpace.joined c c₀).map q.1.continuous)
    obtain ⟨a, ha⟩ := hf.2 (q c₀)
    refine ⟨Quotient.mk' ⟨ContinuousMap.const _ a, fun t ht => hf.1 ?_⟩, ?_⟩
    · exact ha.trans ((hq t).symm.trans (q.2 t ht))
    · refine congrArg (Quotient.mk' (s := GenLoop.Homotopic.setoid (Fin n) (f.hom.hom x)))
        (Subtype.ext (ContinuousMap.ext fun c => ?_))
      exact ha.trans (hq c).symm

/-- A weak homotopy equivalence onto a space in which every path is constant is
surjective. -/
theorem surjective_of_weq {A B : DeltaGenerated.{0}} (f : A ⟶ B)
    (hB : ∀ a b : B, Joined a b → a = b) (hf : DeltaGenerated.weakHomotopyEquivalences f) :
    Function.Surjective f.hom.hom := fun b => by
  obtain ⟨c, hc⟩ := hf.1.2 (.mk b)
  induction c with | mk a => ?_
  exact ⟨a, hB _ _ (Quotient.exact hc)⟩

/-- The point `x` of a Delta-generated space, as a map from the one-point space. -/
def pointHom {T : DeltaGenerated.{0}} (x : T) : pointSpace ⟶ T :=
  ObjectProperty.homMk (TopCat.ofHom (ContinuousMap.const _ x))

/-- Points of a multiequalizer of Delta-generated spaces are determined by their
projections. -/
theorem multiequalizer_point_ext {J : MulticospanShape.{0, 0}}
    (D : MulticospanIndex J DeltaGenerated.{0}) (x y : (multiequalizer D : DeltaGenerated.{0}))
    (h : ∀ a, (Multiequalizer.ι D a).hom.hom x = (Multiequalizer.ι D a).hom.hom y) : x = y := by
  have : pointHom x = pointHom y := Multiequalizer.hom_ext _ _ _ fun a => by
    ext
    exact h a
  exact congrArg (fun f => f.hom.hom PUnit.unit) this

/-- A compatible family of points gives a point of a multiequalizer of Delta-generated
spaces. -/
theorem exists_multiequalizer_point {J : MulticospanShape.{0, 0}}
    (D : MulticospanIndex J DeltaGenerated.{0}) (w : ∀ a, D.left a)
    (hw : ∀ b, (D.fst b).hom.hom (w (J.fst b)) = (D.snd b).hom.hom (w (J.snd b))) :
    ∃ t : (multiequalizer D : DeltaGenerated.{0}), ∀ a, (Multiequalizer.ι D a).hom.hom t = w a := by
  refine ⟨(Multiequalizer.lift D pointSpace (fun a => pointHom (w a)) fun b => ?_).hom.hom
    PUnit.unit, fun a => ?_⟩
  · ext
    exact hw b
  · exact congrArg (fun f : pointSpace ⟶ D.left a => f.hom.hom PUnit.unit)
      (Multiequalizer.lift_ι D pointSpace _ _ a)

open unitInterval in
/-- In the Delta-generated coreflection of a discrete space every path is constant. -/
theorem eq_of_joined_discrete {Y : Type}
    (a b : TopCat.toDeltaGenerated.obj (TopCat.discrete.obj Y)) (h : Joined a b) : a = b := by
  obtain ⟨γ⟩ := h
  have : PathConnectedSpace I := pathConnectedSpace_unitInterval
  have := PreconnectedSpace.constant (Y := TopCat.discrete.obj Y) (α := I) inferInstance
    ((DeltaGenerated.coreflectorAdjunction.counit.app (TopCat.discrete.obj Y)).hom.comp
      γ.toContinuousMap).continuous (x := 0) (y := 1)
  simp only [ContinuousMap.comp_apply, Path.coe_toContinuousMap, γ.source, γ.target] at this
  exact this

/-- The discrete simplicial space of a simplicial set. -/
abbrev discreteSpace (Z : SSet.{0}) : SimplicialObject DeltaGenerated.{0} :=
  Z ⋙ TopCat.discrete ⋙ TopCat.toDeltaGenerated

/-- The vertex components of a Segal map. -/
theorem segalMap_ι_inl {C : Type u₁} [Category.{v₁} C] [HasLimits C] (Z : SimplicialObject C)
    (n : ℕ) (i : Fin (n + 1)) : Z.segalMap n ≫ Multiequalizer.ι (Z.spineIndex n) (Sum.inl i) =
      Z.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op := by
  unfold SimplicialObject.segalMap
  exact Multiequalizer.lift_ι _ _ _ _ _

/-- The edge components of a Segal map. -/
theorem segalMap_ι_inr {C : Type u₁} [Category.{v₁} C] [HasLimits C] (Z : SimplicialObject C)
    (n : ℕ) (i : Fin n) : Z.segalMap n ≫ Multiequalizer.ι (Z.spineIndex n) (Sum.inr i) =
      Z.map (mkOfSucc i).op := by
  unfold SimplicialObject.segalMap
  exact Multiequalizer.lift_ι _ _ _ _ _

/-- In `Z(S_n)` of a discrete simplicial space every path is constant. -/
theorem eq_of_joined_segalTarget (Z : SSet.{0}) (n : ℕ) (a b : (discreteSpace Z).segalTarget n)
    (h : Joined a b) : a = b := by
  refine multiequalizer_point_ext _ a b fun c => ?_
  rcases c with i | i
  · exact eq_of_joined_discrete _ _
      (h.map (Multiequalizer.ι ((discreteSpace Z).spineIndex n) (Sum.inl i)).hom.hom.continuous)
  · exact eq_of_joined_discrete _ _
      (h.map (Multiequalizer.ι ((discreteSpace Z).spineIndex n) (Sum.inr i)).hom.hom.continuous)

/-- If the spine map of `Z` is bijective at `n`, the Segal map of the discrete simplicial
space of `Z` at `n` is a weak homotopy equivalence. -/
theorem weq_segalMap_discreteSpace (Z : SSet.{0}) (n : ℕ) (hZ : Function.Bijective (Z.spine n)) :
    DeltaGenerated.weakHomotopyEquivalences ((discreteSpace Z).segalMap n) := by
  let D := (discreteSpace Z).spineIndex n
  have hv := fun x i => congrArg (fun f => f.hom.hom x) (segalMap_ι_inl (discreteSpace Z) n i)
  have he := fun x i => congrArg (fun f => f.hom.hom x) (segalMap_ι_inr (discreteSpace Z) n i)
  refine weq_of_bijective _ (eq_of_joined_segalTarget Z n) ⟨fun x y h => hZ.1 ?_, fun t => ?_⟩
  · refine SSet.Path.ext (funext fun i => ?_) (funext fun i => ?_)
    · exact (hv x i).symm.trans
        ((congrArg (Multiequalizer.ι D (Sum.inl i)).hom.hom h).trans (hv y i))
    · exact (he x i).symm.trans
        ((congrArg (Multiequalizer.ι D (Sum.inr i)).hom.hom h).trans (he y i))
  · obtain ⟨z, hz⟩ := hZ.2
      { vertex := fun i => (Multiequalizer.ι D (Sum.inl i)).hom.hom t
        arrow := fun i => (Multiequalizer.ι D (Sum.inr i)).hom.hom t
        arrow_src := fun i => congrArg (fun f => f.hom.hom t) (Multiequalizer.condition D (.inl i))
        arrow_tgt := fun i =>
          congrArg (fun f => f.hom.hom t) (Multiequalizer.condition D (.inr i)) }
    refine ⟨z, multiequalizer_point_ext _ _ _ ?_⟩
    rintro (i | i)
    · exact (hv z i).trans (congrArg (fun p => SSet.Path.vertex p i) hz)
    · exact (he z i).trans (congrArg (fun p => SSet.Path.arrow p i) hz)

/-- If the Segal map of the discrete simplicial space of `Z` at `n` is a weak homotopy
equivalence, the spine map of `Z` is surjective at `n`. -/
theorem surjective_spine_of_weq (Z : SSet.{0}) (n : ℕ)
    (h : DeltaGenerated.weakHomotopyEquivalences ((discreteSpace Z).segalMap n)) :
    Function.Surjective (Z.spine n) := fun p => by
  let D := (discreteSpace Z).spineIndex n
  obtain ⟨t, ht⟩ := exists_multiequalizer_point D
    (fun a => match a with
      | .inl i => p.vertex i
      | .inr i => p.arrow i)
    (fun b => match b with
      | .inl i => p.arrow_src i
      | .inr i => p.arrow_tgt i)
  obtain ⟨x, hx⟩ := surjective_of_weq _ (eq_of_joined_segalTarget Z n) h t
  refine ⟨x, SSet.Path.ext (funext fun i => ?_) (funext fun i => ?_)⟩
  · exact (congrArg (fun f => f.hom.hom x) (segalMap_ι_inl (discreteSpace Z) n i)).symm.trans
      ((congrArg (Multiequalizer.ι D (Sum.inl i)).hom.hom hx).trans (ht (Sum.inl i)))
  · exact (congrArg (fun f => f.hom.hom x) (segalMap_ι_inr (discreteSpace Z) n i)).symm.trans
      ((congrArg (Multiequalizer.ι D (Sum.inr i)).hom.hom hx).trans (ht (Sum.inr i)))

/-- Every Segal map of the discrete nerve of a small category is a weak homotopy
equivalence (the ordinary fibre products already compute composable tuples). -/
theorem satisfiesStrictSegal_discrete_nerve (D : Type) [SmallCategory D] :
    ∀ n, DeltaGenerated.weakHomotopyEquivalences ((discreteSpace (nerve D)).segalMap n) :=
  fun n => weq_segalMap_discreteSpace _ n (SSet.IsStrictSegal.segal n)

/-- The path `0 → 1 → 2` of the horn `Λ[2,1]`. -/
def hornPath : (Λ[2, 1] : SSet.{0}).Path 2 where
  vertex i := ⟨SSet.stdSimplex.obj₀Equiv.symm i, by simp [SSet.horn_obj_zero]⟩
  arrow := ![SSet.horn.edge 2 1 0 1 (by decide) (by decide),
    SSet.horn.edge 2 1 1 2 (by decide) (by decide)]
  arrow_src i := by fin_cases i <;> exact Subtype.ext (by decide)
  arrow_tgt i := by fin_cases i <;> exact Subtype.ext (by decide)

/-- The path `0 → 1 → 2` is not the spine of a 2-simplex of `Λ[2,1]` (the only candidate
is the nondegenerate 2-simplex of `Δ[2]`, which the horn omits). -/
theorem not_surjective_spine_horn : ¬ Function.Surjective ((Λ[2, 1] : SSet.{0}).spine 2) := by
  intro h
  obtain ⟨x, hx⟩ := h hornPath
  have hv : ∀ i, x.1 i = i := fun i =>
    congrArg (fun v : (Λ[2, 1] : SSet.{0}) _⦋0⦌ => (v.1 : Δ[2] _⦋0⦌) 0)
      (congrArg (fun p => SSet.Path.vertex p i) hx)
  apply x.2
  ext j
  simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff, Set.mem_univ, iff_true]
  exact Or.inl ⟨j, hv j⟩

/-- Non-instance: not every Segal map of the discrete horn `Λ[2,1]` is a weak homotopy
equivalence (the one at `n = 2` misses the pair of edges `(01, 12)`). -/
theorem not_satisfiesStrictSegal_discrete_horn :
    ¬ ∀ n, DeltaGenerated.weakHomotopyEquivalences
      ((discreteSpace (Λ[2, 1] : SSet.{0})).segalMap n) :=
  fun h => not_surjective_spine_horn (surjective_spine_of_weq _ 2 (h 2))

/-- The inclusion `Δ{0,2} ⊔ Δ{1,3} → Δ[3]`. -/
noncomputable abbrev rezkLeg : Δ[1] ⨿ Δ[1] ⟶ (Δ[3] : SSet.{0}) :=
  coprod.desc (SSet.stdSimplex.map (mkOfLe (0 : Fin 4) 2 (by decide)))
    (SSet.stdSimplex.map (mkOfLe (1 : Fin 4) 3 (by decide)))

/-- The collapse `Δ{0,2} ⊔ Δ{1,3} → Δ[0] ⊔ Δ[0]`. -/
noncomputable abbrev rezkCollapse : Δ[1] ⨿ Δ[1] ⟶ (Δ[0] ⨿ Δ[0] : SSet.{0}) :=
  coprod.map (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))
    (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))

/-- In `K`, the edge `{0,2}` of `Δ[3]` factors through a point. -/
theorem rezkTestObject_edge02_collapsed :
    ∃ h : Δ[0] ⟶ SSet.rezkTestObject.{0},
      SSet.stdSimplex.map (mkOfLe (0 : Fin 4) 2 (by decide)) ≫ pushout.inl rezkLeg rezkCollapse =
        SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫ h := by
  refine ⟨coprod.inl ≫ pushout.inr rezkLeg rezkCollapse, ?_⟩
  have := coprod.inl ≫= pushout.condition (f := rezkLeg) (g := rezkCollapse)
  simpa only [coprod.inl_desc_assoc, coprod.inl_map_assoc] using this

/-- In `K`, the edge `{1,3}` of `Δ[3]` factors through a point. -/
theorem rezkTestObject_edge13_collapsed :
    ∃ h : Δ[0] ⟶ SSet.rezkTestObject.{0},
      SSet.stdSimplex.map (mkOfLe (1 : Fin 4) 3 (by decide)) ≫ pushout.inl rezkLeg rezkCollapse =
        SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫ h := by
  refine ⟨coprod.inr ≫ pushout.inr rezkLeg rezkCollapse, ?_⟩
  have := coprod.inr ≫= pushout.condition (f := rezkLeg) (g := rezkCollapse)
  simpa only [coprod.inr_desc_assoc, coprod.inr_map_assoc] using this

section rezkMaps

variable {C : Type u₁} [Category.{v₁} C] [HasLimits C] (X : SimplicialObject C)

/-- The leg `X_3 → X_1 × X_1` of the cospan defining `Maps(K, X)`. -/
noncomputable abbrev rezkEdges : X _⦋3⦌ ⟶ X _⦋1⦌ ⨯ X _⦋1⦌ :=
  prod.lift (X.map (mkOfLe (0 : Fin 4) 2 (by decide)).op)
    (X.map (mkOfLe (1 : Fin 4) 3 (by decide)).op)

/-- `Maps(K, X) → X_3` lands in 3-simplices whose edge `{0,2}` is the degenerate edge at the
first collapsed vertex. -/
theorem rezkMaps_edge02 :
    (pullback.snd _ _ : X.rezkMaps ⟶ X _⦋3⦌) ≫ X.map (mkOfLe (0 : Fin 4) 2 (by decide)).op =
      (pullback.fst _ _ : X.rezkMaps ⟶ X _⦋0⦌ ⨯ X _⦋0⦌) ≫ prod.fst ≫ X.σ 0 := by
  have := pullback.condition (f := prod.map (X.σ 0) (X.σ 0)) (g := rezkEdges X) =≫ prod.fst
  simp only [Category.assoc, prod.map_fst, prod.lift_fst] at this
  exact this.symm

/-- `Maps(K, X) → X_3` lands in 3-simplices whose edge `{1,3}` is the degenerate edge at the
second collapsed vertex. -/
theorem rezkMaps_edge13 :
    (pullback.snd _ _ : X.rezkMaps ⟶ X _⦋3⦌) ≫ X.map (mkOfLe (1 : Fin 4) 3 (by decide)).op =
      (pullback.fst _ _ : X.rezkMaps ⟶ X _⦋0⦌ ⨯ X _⦋0⦌) ≫ prod.snd ≫ X.σ 0 := by
  have := pullback.condition (f := prod.map (X.σ 0) (X.σ 0)) (g := rezkEdges X) =≫ prod.snd
  simp only [Category.assoc, prod.map_snd, prod.lift_snd] at this
  exact this.symm

end rezkMaps

/-- A 3-simplex whose edges `{0,2}` and `{1,3}` are the degenerate edges at `a` and `b` gives a
point of `Maps^h(K, X)` over `((a, b), x)` (constant path). -/
theorem exists_rezkMapsHomotopy_of_degenerate (X : SimplicialObject DeltaGenerated.{0})
    (a b : X _⦋0⦌) (x : X _⦋3⦌)
    (h02 : (X.map (mkOfLe (0 : Fin 4) 2 (by decide)).op).hom.hom x = (X.σ 0).hom.hom a)
    (h13 : (X.map (mkOfLe (1 : Fin 4) 3 (by decide)).op).hom.hom x = (X.σ 0).hom.hom b) :
    ∃ y : X.rezkMapsHomotopy, y.1.2 = ((a, b), x) :=
  ⟨⟨(ContinuousMap.const _ ((X.σ 0).hom.hom a, (X.σ 0).hom.hom b), (a, b), x), rfl,
    Prod.ext h02.symm h13.symm⟩, rfl⟩

/-- Degenerate case: `Maps^h(K, X)` is empty when `X_0` is empty. -/
theorem isEmpty_rezkMapsHomotopy (X : SimplicialObject DeltaGenerated.{0})
    (h : IsEmpty (X _⦋0⦌)) : IsEmpty X.rezkMapsHomotopy :=
  ⟨fun y => h.elim y.1.2.1.1⟩

/-- The identity map of a simplicial space is a weak equivalence. -/
theorem levelwiseWeakEquivalences_id (X : SimplicialObject DeltaGenerated.{0}) :
    SimplicialObject.levelwiseWeakEquivalences (𝟙 X) :=
  fun j => weq_id (X.obj j)

/-- Non-instance: the map of constant simplicial spaces `∅ → ∗` is not a weak equivalence. -/
theorem not_levelwiseWeakEquivalences_const_emptyToPoint :
    ¬ SimplicialObject.levelwiseWeakEquivalences
      ((Functor.const SimplexCategoryᵒᵖ).map emptyToPoint) := fun h =>
  ((h (op ⦋0⦌)).1.2 (.mk PUnit.unit)).elim fun a _ =>
    (ZerothHomotopy.mk_surjective a).elim fun x _ => PEmpty.elim x

/-- `(Fin 1 → D) ≌ D`. -/
def finOneEquivalence (D : Type) [Category.{0} D] : (Fin 1 → D) ≌ D where
  functor := Pi.eval _ 0
  inverse := Functor.pi' fun _ => 𝟭 D
  unitIso := NatIso.ofComponents
    (fun X => Pi.isoMk fun j => eqToIso (by rw [Subsingleton.elim j 0]; rfl))
    (fun f => by
      funext j
      obtain rfl := Subsingleton.elim j 0
      show f 0 ≫ eqToHom rfl = eqToHom rfl ≫ f 0
      simp)
  counitIso := Iso.refl _
  functor_unitIso_comp X := by
    show eqToHom rfl ≫ 𝟙 _ = 𝟙 _
    simp

/-- For `n = 1`, n-fold simplicial objects are simplicial objects. -/
theorem nonempty_nFoldSimplicialObject_one_equiv (C : Type u₁) [Category.{v₁} C] :
    Nonempty (NFoldSimplicialObject 1 C ≌ SimplicialObject C) :=
  ⟨(finOneEquivalence SimplexCategoryᵒᵖ).congrLeft⟩

/-- Degenerate case: for `n = 0`, n-fold simplicial objects are objects (a 0-fold simplicial
space is a space). -/
theorem nonempty_nFoldSimplicialObject_zero_equiv (C : Type u₁) [Category.{v₁} C] :
    Nonempty (NFoldSimplicialObject 0 C ≌ C) := by
  obtain ⟨e⟩ := (equiv_punit_iff_unique.{0, 0, 0} (Fin 0 → SimplexCategoryᵒᵖ)).2
    ⟨⟨fun j => j.elim0⟩, fun x y => ⟨⟨⟨fun j => j.elim0⟩, fun f => funext fun j => j.elim0⟩⟩⟩
  exact ⟨e.congrLeft.trans Functor.equiv⟩

/-- The box product at `(k_1, …, k_n)` is the product of the `(X_j)_{k_j}`. -/
theorem nonempty_boxProduct_obj_iso {C : Type u₁} [Category.{v₁} C] [HasFiniteProducts C]
    {n : ℕ} (X : Fin n → SimplicialObject C) (k : Fin n → SimplexCategoryᵒᵖ) :
    Nonempty (((NFoldSimplicialObject.boxProduct n).obj X).obj k ≅
      ∏ᶜ fun j => (X j).obj (k j)) :=
  ⟨limitObjIsoLimitCompEvaluation _ k ≪≫
    HasLimit.isoOfNatIso (Discrete.natIso fun _ => Iso.refl _)⟩

/-- For `n = 1` the box product of `X` is `X`. -/
theorem nonempty_boxProduct_one_obj_iso {C : Type u₁} [Category.{v₁} C] [HasFiniteProducts C]
    (X : SimplicialObject C) (k : Fin 1 → SimplexCategoryᵒᵖ) :
    Nonempty (((NFoldSimplicialObject.boxProduct 1).obj fun _ => X).obj k ≅ X.obj (k 0)) :=
  ⟨(nonempty_boxProduct_obj_iso (fun _ => X) k).some ≪≫ productUniqueIso _⟩

/-- On objects `insertCoordinate p` puts the simplicial coordinate at position `p` and keeps
the order of the other coordinates. -/
theorem insertCoordinate_obj {n : ℕ} (p : Fin (n + 1)) (a : SimplexCategoryᵒᵖ)
    (k : Fin n → SimplexCategoryᵒᵖ) :
    (NFoldSimplicialObject.insertCoordinate p).obj (a, k) = Fin.insertNth p a k := by
  funext j
  refine Fin.succAboveCases p ?_ (fun i => ?_) j
  · simp [NFoldSimplicialObject.insertCoordinate]
  · simp [NFoldSimplicialObject.insertCoordinate]

/-- The coordinate `p` of `insertCoordinate p` is the first projection, on objects and on
morphisms: position `p` receives the inserted simplicial coordinate. -/
theorem insertCoordinate_eval_same {n : ℕ} (p : Fin (n + 1)) :
    NFoldSimplicialObject.insertCoordinate p ⋙ Pi.eval (fun _ => SimplexCategoryᵒᵖ) p =
      CategoryTheory.Prod.fst SimplexCategoryᵒᵖ (Fin n → SimplexCategoryᵒᵖ) := by
  rw [NFoldSimplicialObject.insertCoordinate, Functor.pi'_eval, Fin.insertNth_apply_same]

/-- The other coordinates of `insertCoordinate p` are those of the second factor, in their
order: position `p.succAbove i` receives the coordinate `i`. -/
theorem insertCoordinate_eval_succAbove {n : ℕ} (p : Fin (n + 1)) (i : Fin n) :
    NFoldSimplicialObject.insertCoordinate p ⋙
        Pi.eval (fun _ => SimplexCategoryᵒᵖ) (p.succAbove i) =
      CategoryTheory.Prod.snd SimplexCategoryᵒᵖ (Fin n → SimplexCategoryᵒᵖ) ⋙
        Pi.eval (fun _ => SimplexCategoryᵒᵖ) i := by
  rw [NFoldSimplicialObject.insertCoordinate, Functor.pi'_eval, Fin.insertNth_apply_succAbove]

/-- `X_i` is the value with the FIRST simplicial coordinate fixed at `[i]`. -/
theorem level_obj {C : Type u₁} [Category.{v₁} C] {n : ℕ}
    (X : NFoldSimplicialObject (n + 1) C) (i : ℕ) (k : Fin n → SimplexCategoryᵒᵖ) :
    (NFoldSimplicialObject.level X i).obj k = X.obj (Fin.cons (op ⦋i⦌) k) := by
  dsimp only [NFoldSimplicialObject.level, NFoldSimplicialObject.curryAt,
    NFoldSimplicialObject.insertCoordinate, Functor.curry_obj_obj_obj, Functor.comp_obj,
    Functor.pi'_obj]
  rw [Fin.insertNth_zero']
  congr 1
  funext j
  cases j using Fin.cases <;> rfl

/-- `curryAt 0` varies the FIRST coordinate on morphisms as well as on objects: as a bifunctor,
`curryAt 0 X` sends `(f, g_1, …, g_n)` to `X.map (f, g_1, …, g_n)`, so its structure maps are
the simplicial structure maps of `X` in the first coordinate. -/
theorem uncurry_curryAt_zero {C : Type u₁} [Category.{v₁} C] {n : ℕ}
    (X : NFoldSimplicialObject (n + 1) C) :
    Functor.uncurry.obj (NFoldSimplicialObject.curryAt 0 X) =
      Functor.pi' (Fin.cons (α := fun _ => SimplexCategoryᵒᵖ × (Fin n → SimplexCategoryᵒᵖ) ⥤
        SimplexCategoryᵒᵖ) (CategoryTheory.Prod.fst _ _)
          fun j => CategoryTheory.Prod.snd _ _ ⋙ Pi.eval _ j) ⋙ X := by
  rw [NFoldSimplicialObject.curryAt, Functor.uncurry_obj_curry_obj,
    NFoldSimplicialObject.insertCoordinate, Fin.insertNth_zero']

/-- The simplicial space realized by `B` varies the LAST coordinate. -/
theorem curryAt_last_flip_obj {C : Type u₁} [Category.{v₁} C] {n : ℕ}
    (X : NFoldSimplicialObject (n + 1) C) (k : Fin n → SimplexCategoryᵒᵖ) (m : ℕ) :
    ((Functor.flip (NFoldSimplicialObject.curryAt (Fin.last n) X)).obj k).obj (op ⦋m⦌) =
      X.obj (Fin.snoc k (op ⦋m⦌)) := by
  dsimp only [NFoldSimplicialObject.curryAt, NFoldSimplicialObject.insertCoordinate,
    Functor.flip_obj_obj, Functor.curry_obj_obj_obj, Functor.comp_obj, Functor.pi'_obj]
  rw [Fin.insertNth_last']
  congr 1
  funext j
  cases j using Fin.lastCases <;> simp

/-- The strict Segal condition in each direction gives the strict Segal condition in the last
direction at EVERY value `k` of the other coordinates (the source's `X_{k_1,…,k_{n-1},•}`), not
only at `[0]`. -/
theorem satisfiesStrictSegal_curryAt_last {n : ℕ}
    (X : NFoldSimplicialObject (n + 1) DeltaGenerated.{0})
    (h : NFoldSimplicialObject.SatisfiesStrictSegalInEachDirection X)
    (k : Fin n → SimplexCategoryᵒᵖ) :
    ∀ m, DeltaGenerated.weakHomotopyEquivalences (SimplicialObject.segalMap
      ((Functor.flip (NFoldSimplicialObject.curryAt (Fin.last n) X)).obj k) m) := by
  have e : (Functor.flip (NFoldSimplicialObject.curryAt (Fin.last n) X)).obj k =
      Functor.pi' (fun j => if j = Fin.last n then 𝟭 _
        else (Functor.const _).obj (Fin.snoc k (op ⦋0⦌) j)) ⋙ X := by
    show Functor.pi' (fun j => Functor.prod' (𝟭 _) ((Functor.const _).obj k) ⋙
      Fin.insertNth (α := fun _ => SimplexCategoryᵒᵖ × (Fin n → SimplexCategoryᵒᵖ) ⥤
        SimplexCategoryᵒᵖ) (Fin.last n) (CategoryTheory.Prod.fst _ _)
          (fun j' => CategoryTheory.Prod.snd _ _ ⋙ Pi.eval _ j') j) ⋙ X = _
    congr 2
    funext j
    cases j using Fin.lastCases with
    | last => rw [Fin.insertNth_last, Fin.snoc_last, if_pos rfl]; rfl
    | cast j =>
      rw [Fin.insertNth_last, Fin.snoc_castSucc, cast_eq, if_neg (Fin.castSucc_lt_last j).ne,
        Fin.snoc_castSucc]
      rfl
  rw [e]
  exact h (Fin.last n) _

/-- An isomorphism of Delta-generated spaces is a weak homotopy equivalence: its inverse
inverts the induced maps on `π₀` and on every `πₙ`. -/
theorem weq_of_isIso {X Y : DeltaGenerated.{0}} (f : X ⟶ Y) (hf : IsIso f) :
    DeltaGenerated.weakHomotopyEquivalences f := by
  obtain ⟨g, hfg, hgf⟩ := hf.out
  have hgf' : ∀ x, g.hom.hom (f.hom.hom x) = x := fun x =>
    congrArg (fun h : X ⟶ X => h.hom.hom x) hfg
  have hfg' : ∀ y, f.hom.hom (g.hom.hom y) = y := fun y =>
    congrArg (fun h : Y ⟶ Y => h.hom.hom y) hgf
  refine ⟨⟨fun a b hab => ?_, fun b => ?_⟩, fun n x => ⟨fun a b hab => ?_, fun b => ?_⟩⟩
  · obtain ⟨a, rfl⟩ := ZerothHomotopy.mk_surjective a
    obtain ⟨b, rfl⟩ := ZerothHomotopy.mk_surjective b
    change ZerothHomotopy.mk (f.hom.hom a) = ZerothHomotopy.mk (f.hom.hom b) at hab
    have h : Joined (f.hom.hom a) (f.hom.hom b) := Quotient.exact hab
    have h' := h.map g.hom.hom.continuous
    rw [hgf', hgf'] at h'
    exact ZerothHomotopy.sound h'.somePath
  · obtain ⟨b, rfl⟩ := ZerothHomotopy.mk_surjective b
    exact ⟨ZerothHomotopy.mk (g.hom.hom b), congrArg ZerothHomotopy.mk (hfg' b)⟩
  · induction a using Quotient.inductionOn' with | h p => ?_
    induction b using Quotient.inductionOn' with | h q => ?_
    try simp only [Quotient.map'_mk''] at hab
    have h2 := ContinuousMap.HomotopicRel.comp_continuousMap (Quotient.exact' hab) g.hom.hom
    have e1 : g.hom.hom.comp (f.hom.hom.comp p.1) = p.1 := ContinuousMap.ext fun t => hgf' _
    have e2 : g.hom.hom.comp (f.hom.hom.comp q.1) = q.1 := ContinuousMap.ext fun t => hgf' _
    refine Quotient.sound' ?_
    show p.1.HomotopicRel q.1 (Cube.boundary (Fin n))
    rw [← e1, ← e2]
    exact h2
  · induction b using Quotient.inductionOn' with | h q => ?_
    refine ⟨Quotient.mk' ⟨g.hom.hom.comp q.1, fun t ht => ?_⟩, ?_⟩
    · rw [ContinuousMap.comp_apply, q.2 t ht, hgf']
    · exact congrArg Quotient.mk' (GenLoop.ext _ _ fun t => hfg' (q t))

/-- The legs of the spine multiequalizer of the constant simplicial space on `D` at the
vertices all agree with the leg at the vertex `0`. -/
theorem ι_spineIndex_const_inl (D : DeltaGenerated.{0}) (m : ℕ) (j : Fin (m + 1)) :
    Multiequalizer.ι (SimplicialObject.spineIndex ((Functor.const _).obj D) m) (Sum.inl j) =
      Multiequalizer.ι (SimplicialObject.spineIndex ((Functor.const _).obj D) m) (Sum.inl 0) := by
  have hc : ∀ i : Fin m,
      Multiequalizer.ι (SimplicialObject.spineIndex ((Functor.const _).obj D) m) (Sum.inr i) =
        Multiequalizer.ι (SimplicialObject.spineIndex ((Functor.const _).obj D) m)
          (Sum.inl i.castSucc) := fun i => by
    have h := Multiequalizer.condition (SimplicialObject.spineIndex ((Functor.const _).obj D) m)
      (Sum.inl i)
    exact (Category.comp_id _).symm.trans (h.trans (Category.comp_id _))
  have hs : ∀ i : Fin m,
      Multiequalizer.ι (SimplicialObject.spineIndex ((Functor.const _).obj D) m) (Sum.inr i) =
        Multiequalizer.ι (SimplicialObject.spineIndex ((Functor.const _).obj D) m)
          (Sum.inl i.succ) := fun i => by
    have h := Multiequalizer.condition (SimplicialObject.spineIndex ((Functor.const _).obj D) m)
      (Sum.inr i)
    exact (Category.comp_id _).symm.trans (h.trans (Category.comp_id _))
  induction j using Fin.induction with
  | zero => rfl
  | succ i ih => rw [← hs i, hc i, ih]

/-- The legs of the spine multiequalizer of the constant simplicial space on `D` at the
edges agree with the leg at the vertex `0`. -/
theorem ι_spineIndex_const_inr (D : DeltaGenerated.{0}) (m : ℕ) (i : Fin m) :
    Multiequalizer.ι (SimplicialObject.spineIndex ((Functor.const _).obj D) m) (Sum.inr i) =
      Multiequalizer.ι (SimplicialObject.spineIndex ((Functor.const _).obj D) m) (Sum.inl 0) := by
  have h := Multiequalizer.condition (SimplicialObject.spineIndex ((Functor.const _).obj D) m)
    (Sum.inr i)
  exact ((Category.comp_id _).symm.trans (h.trans (Category.comp_id _))).trans
    (SegalSanity.ι_spineIndex_const_inl D m i.succ)

/-- The Segal maps of the constant simplicial space on `D` are weak homotopy equivalences
(each is an isomorphism, inverse any leg). -/
theorem weq_segalMap_const (D : DeltaGenerated.{0}) (m : ℕ) :
    DeltaGenerated.weakHomotopyEquivalences
      (SimplicialObject.segalMap ((Functor.const _).obj D) m) := by
  refine SegalSanity.weq_of_isIso _
    ⟨Multiequalizer.ι (SimplicialObject.spineIndex ((Functor.const _).obj D) m) (Sum.inl 0),
      Multiequalizer.lift_ι _ _ _ _ _, ?_⟩
  refine Multiequalizer.hom_ext _ _ _ fun a => ?_
  rcases a with j | i
  · have e := SegalSanity.segalMap_ι_inl ((Functor.const _).obj D) m j
    exact (Category.assoc _ _ _).trans ((whisker_eq _ e).trans ((Category.comp_id _).trans
      ((SegalSanity.ι_spineIndex_const_inl D m j).symm.trans (Category.id_comp _).symm)))
  · have e := SegalSanity.segalMap_ι_inr ((Functor.const _).obj D) m i
    exact (Category.assoc _ _ _).trans ((whisker_eq _ e).trans ((Category.comp_id _).trans
      ((SegalSanity.ι_spineIndex_const_inr D m i).symm.trans (Category.id_comp _).symm)))

/-- For a 2-fold simplicial space constant in the first coordinate, the first-direction
Segal maps are weak homotopy equivalences: each first-direction simplicial space is constant. -/
theorem weq_segalMap_constFirst (Y : SimplicialObject DeltaGenerated.{0})
    (k : Fin 2 → SimplexCategoryᵒᵖ) (m : ℕ) :
    DeltaGenerated.weakHomotopyEquivalences (SimplicialObject.segalMap
      (Functor.pi' (fun j : Fin 2 => if j = 0 then 𝟭 _ else (Functor.const _).obj (k j)) ⋙
        Pi.eval (fun _ : Fin 2 => SimplexCategoryᵒᵖ) 1 ⋙ Y) m) := by
  have e : Functor.pi' (fun j : Fin 2 => if j = 0 then 𝟭 _ else (Functor.const _).obj (k j)) ⋙
      Pi.eval (fun _ : Fin 2 => SimplexCategoryᵒᵖ) 1 ⋙ Y =
        (Functor.const SimplexCategoryᵒᵖ).obj (Y.obj (k 1)) :=
    CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => by
      show Y.map (𝟙 (k 1)) = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
      rw [Y.map_id, Category.id_comp, Category.id_comp])
  rw [e]
  exact SegalSanity.weq_segalMap_const _ m

/-- The first-direction simplicial space of `X` at `k`, built with `Functor.pi'`, is
`[m] ↦ X_{m,k_1,…,k_n}`: it varies the first coordinate and keeps the others at `k`. -/
theorem firstDirection_obj {n : ℕ} (X : NFoldSimplicialObject (n + 1) DeltaGenerated.{0})
    (k : Fin (n + 1) → SimplexCategoryᵒᵖ) (m : SimplexCategoryᵒᵖ) :
    (Functor.pi' (fun j => if j = 0 then 𝟭 _ else (Functor.const _).obj (k j)) ⋙ X).obj m =
      X.obj (Function.update k 0 m) := by
  show X.obj (fun j => (if j = 0 then 𝟭 _ else (Functor.const _).obj (k j)).obj m) = _
  congr 1
  funext j
  by_cases h : j = 0
  · subst h
    rw [if_pos rfl, Function.update_self]
    rfl
  · rw [if_neg h, Function.update_of_ne h]
    rfl

/-- Non-instance: the 2-fold space `X_{a,b} = Λ[2,1]_a`, discrete and constant in the second
coordinate, is not strictly Segal in each direction: the first direction is constrained. -/
theorem not_satisfiesStrictSegalInEachDirection_hornFirst :
    ¬ NFoldSimplicialObject.SatisfiesStrictSegalInEachDirection
      (Pi.eval (fun _ : Fin 2 => SimplexCategoryᵒᵖ) 0 ⋙
        (Λ[2, 1] : SSet.{0}) ⋙ TopCat.discrete ⋙ TopCat.toDeltaGenerated) :=
  fun h => SegalSanity.not_satisfiesStrictSegal_discrete_horn (h 0 (fun _ => op ⦋0⦌))

/-- Non-instance: the 2-fold space `X_{a,b} = Λ[2,1]_b`, discrete and constant in the first
coordinate, is not strictly Segal in each direction although it is in the first: at `[0]` the
Segal map at `2` in the second direction misses the pair of edges `(01, 12)`. -/
theorem not_satisfiesStrictSegalInEachDirection_hornConst :
    ¬ NFoldSimplicialObject.SatisfiesStrictSegalInEachDirection
      (Pi.eval (fun _ : Fin 2 => SimplexCategoryᵒᵖ) 1 ⋙
        (Λ[2, 1] : SSet.{0}) ⋙ TopCat.discrete ⋙ TopCat.toDeltaGenerated) :=
  fun h => SegalSanity.not_satisfiesStrictSegal_discrete_horn (h 1 (fun _ => op ⦋0⦌))

/-- A direction of `X_i` is the direction one further of `X`, with the first coordinate
at `[i]`. -/
theorem level_direction {n : ℕ} (X : NFoldSimplicialObject (n + 1) DeltaGenerated.{0}) (i : ℕ)
    (p : Fin n) (k' : Fin n → SimplexCategoryᵒᵖ) :
    Functor.pi' (fun j => if j = p then 𝟭 _ else (Functor.const _).obj (k' j)) ⋙
        NFoldSimplicialObject.level X i =
      Functor.pi' (fun j => if j = p.succ then 𝟭 SimplexCategoryᵒᵖ else
        (Functor.const SimplexCategoryᵒᵖ).obj
          ((Fin.cons (op ⦋i⦌) k' : Fin (n + 1) → SimplexCategoryᵒᵖ) j)) ⋙ X := by
  show Functor.pi' (fun j => Functor.prod' ((Functor.const _).obj (op ⦋i⦌))
      (Functor.pi' (fun j => if j = p then 𝟭 _ else (Functor.const _).obj (k' j))) ⋙
      Fin.insertNth (α := fun _ => SimplexCategoryᵒᵖ × (Fin n → SimplexCategoryᵒᵖ) ⥤
        SimplexCategoryᵒᵖ) 0 (CategoryTheory.Prod.fst _ _)
          (fun j' => CategoryTheory.Prod.snd _ _ ⋙ Pi.eval _ j') j) ⋙ X = _
  congr 2
  funext j
  cases j using Fin.cases with
  | zero =>
    rw [Fin.insertNth_zero', Fin.cons_zero, Fin.cons_zero, if_neg (Fin.succ_ne_zero p).symm]
    rfl
  | succ j =>
    rw [Fin.insertNth_zero', Fin.cons_succ, Fin.cons_succ]
    by_cases h : j = p
    · subst h
      rw [if_pos rfl]
      exact (Functor.pi'_eval _ _).trans (if_pos rfl)
    · rw [if_neg (fun e => h (Fin.succ_injective _ e))]
      exact (Functor.pi'_eval _ _).trans (if_neg h)

/-- The strict Segal condition in each direction says that the Segal maps in the first direction
are weak homotopy equivalences and that every `X_i` satisfies it again (the recursion of
⸤Local⸥). -/
theorem satisfiesStrictSegalInEachDirection_iff {n : ℕ}
    (X : NFoldSimplicialObject (n + 1) DeltaGenerated.{0}) :
    NFoldSimplicialObject.SatisfiesStrictSegalInEachDirection X ↔
      (∀ (k : Fin (n + 1) → SimplexCategoryᵒᵖ) (m : ℕ),
        DeltaGenerated.weakHomotopyEquivalences (SimplicialObject.segalMap
        (Functor.pi' (fun j => if j = 0 then 𝟭 _ else (Functor.const _).obj (k j)) ⋙ X) m)) ∧
        ∀ i : ℕ,
        NFoldSimplicialObject.SatisfiesStrictSegalInEachDirection
          (NFoldSimplicialObject.level X i) := by
  constructor
  · intro h
    refine ⟨h 0, fun i p k' => ?_⟩
    rw [SegalSanity.level_direction]
    exact h p.succ _
  · rintro ⟨h0, hl⟩ p k
    cases p using Fin.cases with
    | zero => exact h0 k
    | succ q =>
      have e := SegalSanity.level_direction X (k 0).unop.len q (Fin.tail k)
      have hk : (Fin.cons (op ⦋(k 0).unop.len⦌) (Fin.tail k) : Fin (n + 1) → SimplexCategoryᵒᵖ)
          = k := Fin.cons_self_tail k
      rw [hk] at e
      rw [← e]
      exact hl _ q _

/-- Degenerate case: a 0-fold space is strictly Segal in each direction, vacuously;
with the iff this pins the predicate. -/
theorem satisfiesStrictSegalInEachDirection_nFold_zero
    (X : NFoldSimplicialObject 0 DeltaGenerated.{0}) :
    NFoldSimplicialObject.SatisfiesStrictSegalInEachDirection X :=
  fun p => p.elim0

/-- `B X` is the Delta-generated coreflection of the FAT geometric realization in the last
direction. -/
theorem classifyingSpace_obj {n : ℕ} (X : NFoldSimplicialObject (n + 1) DeltaGenerated.{0})
    (k : Fin n → SimplexCategoryᵒᵖ) :
    (NFoldSimplicialObject.classifyingSpace X).obj k =
      TopCat.toDeltaGenerated.obj (SimplicialObject.fatGeometricRealization.obj
        ((Functor.flip (NFoldSimplicialObject.curryAt (Fin.last n) X)).obj k ⋙
          DeltaGenerated.deltaGeneratedToTop)) :=
  rfl

/-- The topological `0`-simplex is nonempty. -/
theorem nonempty_toTop_zero : Nonempty (toTop.{0}.obj ⦋0⦌) :=
  ⟨⟨Classical.arbitrary (toTop₀.obj ⦋0⦌)⟩⟩

/-- A simplicial space with empty `Y_0` has empty fat realization (every `Y_m` maps to
`Y_0`, so every summand `Y_m × Δ^m` is empty). -/
theorem isEmpty_fatGeometricRealization (Y : SimplicialObject TopCat.{0})
    (h : IsEmpty (Y _⦋0⦌)) : IsEmpty (SimplicialObject.fatGeometricRealization.obj Y) := by
  let F := (realizationBifunctor SemiSimplexCategory.toSimplexCategory).obj
    (SemiSimplexCategory.toSimplexCategory.op ⋙ Y)
  have hY : ∀ m : SimplexCategory, IsEmpty (Y.obj (op m)) := fun m =>
    ⟨fun y => h.false ((Y.map (SimplexCategory.const ⦋0⦌ m 0).op) y)⟩
  have hj : ∀ j, IsEmpty ((F.obj (op j)).obj j) := fun j => ⟨fun p => (hY _).false p.1⟩
  let g : coend F ⟶ TopCat.of PEmpty.{1} := coend.desc
    (fun j => TopCat.ofHom ⟨fun p => ((hj j).false p).elim,
      continuous_of_const fun p => ((hj j).false p).elim⟩)
    (fun a _ _ => by
      ext p
      exact ((hY _).false p.1).elim)
  exact ⟨fun x => PEmpty.elim (g x)⟩

/-- Degenerate case: if `X_{k,0}` is empty, `B X` is empty at `k` (no basepoint is adjoined). -/
theorem isEmpty_classifyingSpace {n : ℕ} (X : NFoldSimplicialObject (n + 1) DeltaGenerated.{0})
    (k : Fin n → SimplexCategoryᵒᵖ) (h : IsEmpty (X.obj (Fin.snoc k (op ⦋0⦌)))) :
    IsEmpty ((NFoldSimplicialObject.classifyingSpace X).obj k) := by
  rw [← curryAt_last_flip_obj] at h
  exact isEmpty_fatGeometricRealization _ h

/-- If `X_{k,0}` is nonempty, `B X` is nonempty at `k`, through the 0-simplices
`X_{k,0} × Δ^0` of the fat realization in the last direction. -/
theorem nonempty_classifyingSpace {n : ℕ}
    (X : NFoldSimplicialObject (n + 1) DeltaGenerated.{0})
    (k : Fin n → SimplexCategoryᵒᵖ) (h : Nonempty (X.obj (Fin.snoc k (op ⦋0⦌)))) :
    Nonempty ((NFoldSimplicialObject.classifyingSpace X).obj k) := by
  rw [← curryAt_last_flip_obj] at h
  obtain ⟨x⟩ := h
  obtain ⟨u⟩ := nonempty_toTop_zero
  exact ⟨coend.ι ((realizationBifunctor SemiSimplexCategory.toSimplexCategory).obj
    (SemiSimplexCategory.toSimplexCategory.op ⋙
      ((Functor.flip (NFoldSimplicialObject.curryAt (Fin.last n) X)).obj k ⋙
        DeltaGenerated.deltaGeneratedToTop))) ⦋0⦌ₛ (x, u)⟩

/-- Degenerate case: `B^i` of a levelwise empty `(n + i)`-fold space is levelwise empty. -/
theorem isEmpty_classifyingSpaceIter (i : ℕ) {n : ℕ}
    (X : NFoldSimplicialObject (n + i) DeltaGenerated.{0}) (h : ∀ k, IsEmpty (X.obj k))
    (k : Fin n → SimplexCategoryᵒᵖ) :
    IsEmpty ((NFoldSimplicialObject.classifyingSpaceIter i X).obj k) := by
  induction i with
  | zero => exact h k
  | succ i ih =>
    exact ih (NFoldSimplicialObject.classifyingSpace X)
      (fun k' => isEmpty_classifyingSpace X k' (h _))

/-- `B^i` of a levelwise nonempty `(n + i)`-fold space is levelwise nonempty. -/
theorem nonempty_classifyingSpaceIter (i : ℕ) {n : ℕ}
    (X : NFoldSimplicialObject (n + i) DeltaGenerated.{0}) (h : ∀ k, Nonempty (X.obj k))
    (k : Fin n → SimplexCategoryᵒᵖ) :
    Nonempty ((NFoldSimplicialObject.classifyingSpaceIter i X).obj k) := by
  induction i with
  | zero => exact h k
  | succ i ih =>
    exact ih (NFoldSimplicialObject.classifyingSpace X)
      (fun k' => nonempty_classifyingSpace X k' (h _))

/-- Mathlib agreement (`n = 1`): a Mathlib `Category` structure on `obj` is exactly
the source's data of a category — morphisms between the objects, identities, and a composition
that is unital and associative.
Catalogue: qt-def-n-category. -/
theorem category_mathlib_agreement (obj : Type u₁) :
    Nonempty (Category.{v₁} obj) ↔
      ∃ (Hom : obj → obj → Type v₁) (id : ∀ X, Hom X X)
        (comp : ∀ X Y Z : obj, Hom X Y → Hom Y Z → Hom X Z),
        (∀ (X Y : obj) (f : Hom X Y), comp X X Y (id X) f = f) ∧
        (∀ (X Y : obj) (f : Hom X Y), comp X Y Y f (id Y) = f) ∧
        ∀ (W X Y Z : obj) (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
          comp W Y Z (comp W X Y f g) h = comp W X Z f (comp X Y Z g h) := by
  constructor
  · rintro ⟨inst⟩
    exact ⟨fun X Y => X ⟶ Y, fun X => 𝟙 X, fun _ _ _ f g => f ≫ g,
      fun _ _ f => Category.id_comp f, fun _ _ f => Category.comp_id f,
      fun _ _ _ _ f g h => Category.assoc f g h⟩
  · rintro ⟨Hom, id, comp, hid, hcomp, hassoc⟩
    exact ⟨{ Hom := Hom, id := id, comp := fun f g => comp _ _ _ f g
             id_comp := fun f => hid _ _ f, comp_id := fun f => hcomp _ _ f
             assoc := fun f g h => hassoc _ _ _ _ f g h }⟩

/-- An `(n + 1)`-fold simplicial object is a functor out of `Δᵒᵖ × (Δᵒᵖ)ⁿ`: it has one simplicial
coordinate more than an n-fold one, and that coordinate is simplicial (`Δᵒᵖ`).
Catalogue: qt-con-n-fold-simplicial-space. -/
theorem nonempty_nFoldSimplicialObject_succ_equiv (C : Type u₁) [Category.{v₁} C] (n : ℕ) :
    Nonempty (NFoldSimplicialObject (n + 1) C ≌
      (SimplexCategoryᵒᵖ × (Fin n → SimplexCategoryᵒᵖ)) ⥤ C) :=
  ⟨((Pi.equivalenceOfEquiv (fun _ => SimplexCategoryᵒᵖ) (finSuccEquiv n).symm).symm.trans
    (Pi.optionEquivalence (fun _ => SimplexCategoryᵒᵖ))).congrLeft⟩

/-- A 2-fold simplicial object is a bisimplicial object, a functor out of `Δᵒᵖ × Δᵒᵖ`: two
simplicial coordinates.
Catalogue: qt-con-n-fold-simplicial-space. -/
theorem nonempty_nFoldSimplicialObject_two_equiv (C : Type u₁) [Category.{v₁} C] :
    Nonempty (NFoldSimplicialObject 2 C ≌ (SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ) ⥤ C) :=
  ⟨(((Pi.equivalenceOfEquiv (fun _ => SimplexCategoryᵒᵖ) (finSuccEquiv 1).symm).symm.trans
    (Pi.optionEquivalence (fun _ => SimplexCategoryᵒᵖ))).trans
      (CategoryTheory.Equivalence.prod CategoryTheory.Equivalence.refl
        (finOneEquivalence SimplexCategoryᵒᵖ))).congrLeft⟩

/-- For the 2-fold space `X_{a,b} = Λ[2,1]_b` (discrete, constant in the first coordinate), no
`X_i` is strictly Segal in its direction: `X_i` fixes the FIRST coordinate at `[i]`, so each
`X_i` is the discrete horn `Λ[2,1]` itself.
Catalogue: qt-not-restriction-of-an-n-fold-simplicial-space-to-simplicial-leve. -/
theorem not_satisfiesStrictSegal_level_hornConst (i : ℕ) :
    ¬ NFoldSimplicialObject.SatisfiesStrictSegalInEachDirection (NFoldSimplicialObject.level
      (Pi.eval (fun _ : Fin 2 => SimplexCategoryᵒᵖ) 1 ⋙
        (Λ[2, 1] : SSet.{0}) ⋙ TopCat.discrete ⋙ TopCat.toDeltaGenerated) i) := fun h => by
  have h0 := h 0 (fun _ => op ⦋0⦌)
  rw [SegalSanity.level_direction] at h0
  exact SegalSanity.not_satisfiesStrictSegal_discrete_horn h0

/-- For the 2-fold space `X_{a,b} = Λ[2,1]_a` (discrete, constant in the second coordinate),
every `X_i` is strictly Segal in its direction: `X_i` fixes the FIRST coordinate at `[i]`, so
each `X_i` is the constant simplicial space on the discrete set `Λ[2,1]_i`.
Catalogue: qt-not-restriction-of-an-n-fold-simplicial-space-to-simplicial-leve. -/
theorem satisfiesStrictSegal_level_hornFirst (i : ℕ) :
    NFoldSimplicialObject.SatisfiesStrictSegalInEachDirection (NFoldSimplicialObject.level
      (Pi.eval (fun _ : Fin 2 => SimplexCategoryᵒᵖ) 0 ⋙
        (Λ[2, 1] : SSet.{0}) ⋙ TopCat.discrete ⋙ TopCat.toDeltaGenerated) i) := fun p k => by
  obtain rfl : p = 0 := Subsingleton.elim _ _
  rw [SegalSanity.level_direction]
  have e : Functor.pi' (fun j : Fin 2 => if j = (0 : Fin 1).succ then 𝟭 SimplexCategoryᵒᵖ else
        (Functor.const SimplexCategoryᵒᵖ).obj
          ((Fin.cons (op ⦋i⦌) k : Fin 2 → SimplexCategoryᵒᵖ) j)) ⋙
      Pi.eval (fun _ : Fin 2 => SimplexCategoryᵒᵖ) 0 ⋙
        (Λ[2, 1] : SSet.{0}) ⋙ TopCat.discrete ⋙ TopCat.toDeltaGenerated =
      (Functor.const SimplexCategoryᵒᵖ).obj
        (TopCat.toDeltaGenerated.obj (TopCat.discrete.obj ((Λ[2, 1] : SSet.{0}).obj (op ⦋i⦌)))) :=
    CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ =>
      (((Λ[2, 1] : SSet.{0}) ⋙ TopCat.discrete ⋙ TopCat.toDeltaGenerated).map_id
        (op ⦋i⦌)).trans ((Category.id_comp _).trans (Category.id_comp _)).symm)
  rw [e]
  exact SegalSanity.weq_segalMap_const _

/-- In a category (the module's n-category for `n = 1`), a left and a right inverse agree: if
`g ≫ f = 𝟙` and `f ≫ g' = 𝟙` then `g = g'`; the unit laws and associativity are all used.
Catalogue: qt-def-n-category. -/
theorem eq_of_comp_eq_id_of_comp_eq_id {D : Type u₁} [Category.{v₁} D] {X Y : D} (f : X ⟶ Y)
    (g g' : Y ⟶ X) (hg : g ≫ f = 𝟙 Y) (hg' : f ≫ g' = 𝟙 X) : g = g' :=
  calc g = g ≫ f ≫ g' := by rw [hg', Category.comp_id]
    _ = (g ≫ f) ≫ g' := (Category.assoc g f g').symm
    _ = g' := by rw [hg, Category.id_comp]

/-- In a bicategory (the module's n-category for `n = 2`), the left and right unitors of an
identity 1-morphism agree (Mathlib's `Bicategory.unitors_equal`).
Catalogue: qt-def-n-category. -/
theorem leftUnitor_id_eq_rightUnitor_id {B : Type u₁} [Bicategory.{v₁, v₁} B] (a : B) :
    (Bicategory.leftUnitor (𝟙 a)).hom = (Bicategory.rightUnitor (𝟙 a)).hom :=
  Bicategory.unitors_equal

section rezkTestObjectValues

/-- In `K` the vertices `0` and `2` of the 3-simplex are identified, and so are the vertices `1`
and `3` (the edges `{0,2}` and `{1,3}` are collapsed). -/
theorem rezkTestObject_vertices_collapsed :
    SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋3⦌ 0) ≫
          (pushout.inl _ _ : Δ[3] ⟶ SSet.rezkTestObject.{0}) =
        SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋3⦌ 2) ≫ pushout.inl _ _ ∧
      SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋3⦌ 1) ≫
          (pushout.inl _ _ : Δ[3] ⟶ SSet.rezkTestObject.{0}) =
        SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋3⦌ 3) ≫ pushout.inl _ _ := by
  have hc := pushout.condition
    (f := coprod.desc (SSet.stdSimplex.map (mkOfLe (0 : Fin 4) 2 (by decide)))
      (SSet.stdSimplex.{0}.map (mkOfLe (1 : Fin 4) 3 (by decide))))
    (g := coprod.map (SSet.stdSimplex.{0}.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))
      (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)))
  have h02 := coprod.inl ≫= hc
  have h13 := coprod.inr ≫= hc
  simp only [coprod.inl_desc_assoc, coprod.inl_map_assoc] at h02
  simp only [coprod.inr_desc_assoc, coprod.inr_map_assoc] at h13
  have a := SSet.vertex_eq_of_edge_collapsed _ _ 0 2 (by decide) h02
  have b := SSet.vertex_eq_of_edge_collapsed _ _ 1 3 (by decide) h13
  exact ⟨a.1.trans a.2.symm, b.1.trans b.2.symm⟩

/-- The 3-simplex with vertices `(a, b, a, b)` of the codiscrete simplicial set on `S`
has degenerate edges `{0,2}` and `{1,3}`, so it is a map from `K`. -/
noncomputable def rezkToCodisc {S : Type} (a b : S) :
    SSet.rezkTestObject.{0} ⟶ SSet.codisc S :=
  pushout.desc (SSet.codiscSimplex ![a, b, a, b])
    (coprod.desc (SSet.codiscSimplex ![a]) (SSet.codiscSimplex ![b]))
    (by
      apply coprod.hom_ext
      · simp only [coprod.inl_desc_assoc, coprod.inl_map_assoc, coprod.inl_desc,
          SSet.map_comp_codiscSimplex]
        congr 1
        funext k
        fin_cases k <;> rfl
      · simp only [coprod.inr_desc_assoc, coprod.inr_map_assoc, coprod.inr_desc,
          SSet.map_comp_codiscSimplex]
        congr 1
        funext k
        fin_cases k <;> rfl)

/-- The image in the codiscrete simplicial set of the vertex `i` of the 3-simplex of
`K`. -/
theorem vertex_comp_rezkToCodisc {S : Type} (a b : S) (i : Fin 4) :
    SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋3⦌ i) ≫
        (pushout.inl _ _ : Δ[3] ⟶ SSet.rezkTestObject.{0}) ≫ rezkToCodisc a b =
      SSet.codiscSimplex fun _ => ![a, b, a, b] i := by
  unfold rezkToCodisc
  rw [pushout.inl_desc, SSet.map_comp_codiscSimplex]
  rfl

/-- In `K` the vertices `0` and `1` of the 3-simplex stay distinct: `K` has two vertices, not
one (only the edges `{0,2}` and `{1,3}` are collapsed). -/
theorem rezkTestObject_vertex_zero_ne_one :
    SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋3⦌ 0) ≫
        (pushout.inl _ _ : Δ[3] ⟶ SSet.rezkTestObject.{0}) ≠
      SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋3⦌ 1) ≫ pushout.inl _ _ := fun h => by
  have h' := congrArg (· ≫ rezkToCodisc false true) h
  simp only [Category.assoc] at h'
  rw [vertex_comp_rezkToCodisc, vertex_comp_rezkToCodisc] at h'
  exact absurd (congrFun (SSet.codiscSimplex_injective h') 0) (by decide)

/-- The universal property of `K`: a 3-simplex `q` of a simplicial set `Y` whose edges `{0,2}`
and `{1,3}` are degenerate (factor through points `a`, `b`) is the image of the 3-simplex of `K`
under exactly one map `K ⟶ Y`. -/
theorem rezkTestObject_existsUnique_desc (Y : SSet.{0}) (q : Δ[3] ⟶ Y) (a b : Δ[0] ⟶ Y)
    (h02 : SSet.stdSimplex.map (mkOfLe (0 : Fin 4) 2 (by decide)) ≫ q =
      SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫ a)
    (h13 : SSet.stdSimplex.map (mkOfLe (1 : Fin 4) 3 (by decide)) ≫ q =
      SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫ b) :
    ∃! g : SSet.rezkTestObject.{0} ⟶ Y, pushout.inl _ _ ≫ g = q := by
  have hc := pushout.condition
    (f := coprod.desc (SSet.stdSimplex.map (mkOfLe (0 : Fin 4) 2 (by decide)))
      (SSet.stdSimplex.{0}.map (mkOfLe (1 : Fin 4) 3 (by decide))))
    (g := coprod.map (SSet.stdSimplex.{0}.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))
      (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)))
  have c02 := coprod.inl ≫= hc
  have c13 := coprod.inr ≫= hc
  simp only [coprod.inl_desc_assoc, coprod.inl_map_assoc] at c02
  simp only [coprod.inr_desc_assoc, coprod.inr_map_assoc] at c13
  refine ⟨pushout.desc q (coprod.desc a b) ?_, pushout.inl_desc _ _ _, fun g hg => ?_⟩
  · apply coprod.hom_ext
    · simpa only [coprod.inl_desc_assoc, coprod.inl_map_assoc, coprod.inl_desc] using h02
    · simpa only [coprod.inr_desc_assoc, coprod.inr_map_assoc, coprod.inr_desc] using h13
  · apply pushout.hom_ext
    · rw [hg, pushout.inl_desc]
    · rw [pushout.inr_desc]
      apply coprod.hom_ext
      · rw [coprod.inl_desc, ← Category.assoc,
          ← (SSet.vertex_eq_of_edge_collapsed _ _ 0 2 (by decide) c02).1, Category.assoc, hg]
        exact (SSet.vertex_eq_of_edge_collapsed q a 0 2 (by decide) h02).1
      · rw [coprod.inr_desc, ← Category.assoc,
          ← (SSet.vertex_eq_of_edge_collapsed _ _ 1 3 (by decide) c13).1, Category.assoc, hg]
        exact (SSet.vertex_eq_of_edge_collapsed q b 1 3 (by decide) h13).1

/-- Non-example: the edge `{0,3}` of the 3-simplex of `K` is not collapsed to a point. -/
theorem rezkTestObject_edge03_not_collapsed :
    ¬ ∃ t : Δ[0] ⟶ SSet.rezkTestObject.{0},
      SSet.stdSimplex.map (mkOfLe (0 : Fin 4) 3 (by decide)) ≫ pushout.inl _ _ =
        SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫ t := fun ⟨t, ht⟩ => by
  have h := SSet.vertex_eq_of_edge_collapsed _ t 0 3 (by decide) ht
  have h' := congrArg (· ≫ rezkToCodisc false true) (h.1.trans h.2.symm)
  simp only [Category.assoc] at h'
  rw [vertex_comp_rezkToCodisc, vertex_comp_rezkToCodisc] at h'
  exact absurd (congrFun (SSet.codiscSimplex_injective h') 0) (by decide)

end rezkTestObjectValues

section rezkMapsValues

variable {C : Type u₁} [Category.{v₁} C] [HasLimits C]

/-- Degenerate case: for a constant simplicial object, `Maps(K, X)` is the object itself: the
3-simplex determines the point, and both collapsed vertices are equal to it. -/
theorem rezkMaps_const (T : C) :
    IsIso (pullback.snd _ _ :
      SimplicialObject.rezkMaps ((Functor.const SimplexCategoryᵒᵖ).obj T) ⟶ T) ∧
    (pullback.fst _ _ : SimplicialObject.rezkMaps ((Functor.const SimplexCategoryᵒᵖ).obj T) ⟶
        T ⨯ T) ≫ prod.fst = pullback.snd _ _ ∧
    (pullback.fst _ _ : SimplicialObject.rezkMaps ((Functor.const SimplexCategoryᵒᵖ).obj T) ⟶
        T ⨯ T) ≫ prod.snd = pullback.snd _ _ := by
  let X : SimplicialObject C := (Functor.const SimplexCategoryᵒᵖ).obj T
  have hc := pullback.condition (f := prod.map (X.σ 0) (X.σ 0))
    (g := prod.lift (X.map (mkOfLe (0 : Fin 4) 2 (by decide)).op)
      (X.map (mkOfLe (1 : Fin 4) 3 (by decide)).op))
  have h1 : (pullback.fst _ _ : X.rezkMaps ⟶ T ⨯ T) ≫ prod.fst = pullback.snd _ _ := by
    have := hc =≫ prod.fst
    simp only [Category.assoc, prod.map_fst, prod.lift_fst] at this
    simpa [X, SimplicialObject.σ] using this
  have h2 : (pullback.fst _ _ : X.rezkMaps ⟶ T ⨯ T) ≫ prod.snd = pullback.snd _ _ := by
    have := hc =≫ prod.snd
    simp only [Category.assoc, prod.map_snd, prod.lift_snd] at this
    simpa [X, SimplicialObject.σ] using this
  refine ⟨⟨pullback.lift (prod.lift (𝟙 T) (𝟙 T)) (𝟙 T) ?_, ?_, pullback.lift_snd _ _ _⟩, h1, h2⟩
  · apply Limits.prod.hom_ext <;> simp [SimplicialObject.σ]
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      apply Limits.prod.hom_ext
      · rw [Category.assoc, prod.lift_fst]
        exact (Category.comp_id _).trans h1.symm
      · rw [Category.assoc, prod.lift_snd]
        exact (Category.comp_id _).trans h2.symm
    · rw [Category.assoc, pullback.lift_snd, Category.id_comp]
      exact Category.comp_id _

end rezkMapsValues

/-- The 3-simplex `(a, b, a, b)` of the codiscrete simplicial set over a pair of
vertices `(a, b)`. -/
noncomputable def codiscAlternating (S : Type) :
    ((SSet.codisc S : SimplicialObject Type) _⦋0⦌ ⨯ (SSet.codisc S : SimplicialObject Type) _⦋0⦌) ⟶
      (SSet.codisc S : SimplicialObject Type) _⦋3⦌ :=
  ↾fun p => SSet.codisc.mk
    ![SSet.codisc.vertices ((prod.fst : _ ⟶ (SSet.codisc S : SimplicialObject Type) _⦋0⦌) p) 0,
      SSet.codisc.vertices ((prod.snd : _ ⟶ (SSet.codisc S : SimplicialObject Type) _⦋0⦌) p) 0,
      SSet.codisc.vertices ((prod.fst : _ ⟶ (SSet.codisc S : SimplicialObject Type) _⦋0⦌) p) 0,
      SSet.codisc.vertices ((prod.snd : _ ⟶ (SSet.codisc S : SimplicialObject Type) _⦋0⦌) p) 0]

/-- For the codiscrete simplicial set on `S`, in which every edge is invertible,
`Maps(K, X) → X_0 × X_0` is an isomorphism: over each pair of vertices `(a, b)` there is exactly
one 3-simplex with degenerate edges `{0,2}` and `{1,3}`, namely `(a, b, a, b)`. -/
theorem isIso_rezkMaps_codisc_fst (S : Type) :
    IsIso (pullback.fst _ _ : SimplicialObject.rezkMaps (SSet.codisc S) ⟶ _) := by
  let X : SimplicialObject Type := SSet.codisc S
  have hc := pullback.condition (f := prod.map (X.σ 0) (X.σ 0))
    (g := prod.lift (X.map (mkOfLe (0 : Fin 4) 2 (by decide)).op)
      (X.map (mkOfLe (1 : Fin 4) 3 (by decide)).op))
  have h02 := hc =≫ prod.fst
  have h13 := hc =≫ prod.snd
  simp only [Category.assoc, prod.map_fst, prod.lift_fst] at h02
  simp only [Category.assoc, prod.map_snd, prod.lift_snd] at h13
  refine ⟨⟨pullback.lift (𝟙 _) (codiscAlternating S) ?_, ?_, pullback.lift_fst _ _ _⟩⟩
  · apply Limits.prod.hom_ext
    · rw [Category.assoc, Category.assoc, prod.map_fst, prod.lift_fst, Category.id_comp]
      ext p
      exact funext fun (k : Fin 2) => by fin_cases k <;> rfl
    · rw [Category.assoc, Category.assoc, prod.map_snd, prod.lift_snd, Category.id_comp]
      ext p
      exact funext fun (k : Fin 2) => by fin_cases k <;> rfl
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp, Category.comp_id]
    · rw [Category.assoc, pullback.lift_snd, Category.id_comp]
      ext p
      have e02 := ConcreteCategory.congr_hom h02 p
      have e13 := ConcreteCategory.congr_hom h13 p
      refine funext fun (k : Fin 4) => ?_
      fin_cases k
      · exact congrFun e02 0
      · exact congrFun e13 0
      · exact congrFun e02 1
      · exact congrFun e13 1

/-- A point of `Maps^h(K, X)` is a 3-simplex together with two vertices whose degenerate edges
are joined by paths in `X_1` to its edges `{0,2}` and `{1,3}`. -/
theorem joined_of_rezkMapsHomotopy (X : SimplicialObject DeltaGenerated.{0})
    (y : X.rezkMapsHomotopy) :
    Joined ((X.σ 0).hom.hom y.1.2.1.1)
        ((X.map (mkOfLe (0 : Fin 4) 2 (by decide)).op).hom.hom y.1.2.2) ∧
      Joined ((X.σ 0).hom.hom y.1.2.1.2)
        ((X.map (mkOfLe (1 : Fin 4) 3 (by decide)).op).hom.hom y.1.2.2) :=
  ⟨⟨⟨⟨fun t => (y.1.1 t).1, by fun_prop⟩, congrArg Prod.fst y.2.1, congrArg Prod.fst y.2.2⟩⟩,
    ⟨⟨⟨fun t => (y.1.1 t).2, by fun_prop⟩, congrArg Prod.snd y.2.1, congrArg Prod.snd y.2.2⟩⟩⟩

open unitInterval in
/-- For the discrete simplicial space of the codiscrete simplicial set on `S`, the
points of `Maps^h(K, X)` correspond bijectively to the pairs of vertices: all paths are constant,
and over `(a, b)` the only 3-simplex with degenerate edges `{0,2}`, `{1,3}` is `(a, b, a, b)`. -/
theorem bijective_rezkMapsHomotopy_discrete_codisc (S : Type) :
    Function.Bijective fun y : (discreteSpace (SSet.codisc S)).rezkMapsHomotopy => y.1.2.1 := by
  let X := discreteSpace (SSet.codisc S)
  have key : ∀ y : X.rezkMapsHomotopy, ∀ t : I,
      y.1.1 t = ((X.σ 0).hom.hom y.1.2.1.1, (X.σ 0).hom.hom y.1.2.1.2) ∧
      y.1.2.2 = SSet.codisc.mk ![SSet.codisc.vertices y.1.2.1.1 0, SSet.codisc.vertices y.1.2.1.2 0,
        SSet.codisc.vertices y.1.2.1.1 0, SSet.codisc.vertices y.1.2.1.2 0] := fun y t => by
    have : PathConnectedSpace I := pathConnectedSpace_unitInterval
    have hc : ∀ s : I, y.1.1 s = y.1.1 0 := fun s => by
      have hj := PathConnectedSpace.joined s (0 : I)
      exact Prod.ext
        (eq_of_joined_discrete _ _ (hj.map (f := fun u => (y.1.1 u).1) (by fun_prop)))
        (eq_of_joined_discrete _ _ (hj.map (f := fun u => (y.1.1 u).2) (by fun_prop)))
    have h1 := y.2.1.symm.trans ((hc 1).symm.trans y.2.2)
    have e02 := congrArg Prod.fst h1
    have e13 := congrArg Prod.snd h1
    refine ⟨(hc t).trans y.2.1, funext fun (k : Fin 4) => ?_⟩
    fin_cases k
    · exact (congrFun e02 0).symm
    · exact (congrFun e13 0).symm
    · exact (congrFun e02 1).symm
    · exact (congrFun e13 1).symm
  refine ⟨fun y y' h => ?_, fun p => ?_⟩
  · have h' : y.1.2.1 = y'.1.2.1 := h
    have hx : y.1.2.2 = y'.1.2.2 := by rw [(key y 0).2, (key y' 0).2, h']
    have hγ : y.1.1 = y'.1.1 := ContinuousMap.ext fun t => by rw [(key y t).1, (key y' t).1, h']
    exact Subtype.ext (Prod.ext hγ (Prod.ext h' hx))
  · obtain ⟨y, hy⟩ := exists_rezkMapsHomotopy_of_degenerate X p.1 p.2
      (SSet.codisc.mk ![SSet.codisc.vertices p.1 0, SSet.codisc.vertices p.2 0,
        SSet.codisc.vertices p.1 0, SSet.codisc.vertices p.2 0])
      (funext fun (k : Fin 2) => by fin_cases k <;> rfl)
      (funext fun (k : Fin 2) => by fin_cases k <;> rfl)
    exact ⟨y, congrArg Prod.fst hy⟩

/-- `K` detects invertible edges.  In the simplicial set of the tuples of booleans with
consecutive `true` entries the edge `(false, true)` has only a one-sided inverse, and every map
from `K` to it is constant. -/
theorem rezkTestObject_hom_consecutive (g : SSet.rezkTestObject.{0} ⟶ SSet.consecutive) :
    ∃ y : SSet.consecutive _⦋0⦌, g = SSet.const y := by
  have hc := pushout.condition
    (f := coprod.desc (SSet.stdSimplex.map (mkOfLe (0 : Fin 4) 2 (by decide)))
      (SSet.stdSimplex.{0}.map (mkOfLe (1 : Fin 4) 3 (by decide))))
    (g := coprod.map (SSet.stdSimplex.{0}.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))
      (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)))
  have c02 := (coprod.inl ≫= hc) =≫ g
  have c13 := (coprod.inr ≫= hc) =≫ g
  simp only [coprod.inl_desc_assoc, coprod.inl_map_assoc, Category.assoc] at c02
  simp only [coprod.inr_desc_assoc, coprod.inr_map_assoc, Category.assoc] at c13
  obtain ⟨x, hx, hq⟩ := SSet.exists_eq_consecutiveSimplex (pushout.inl _ _ ≫ g)
  have a := SSet.vertex_eq_of_edge_collapsed _ _ 0 2 (by decide) c02
  have b := SSet.vertex_eq_of_edge_collapsed _ _ 1 3 (by decide) c13
  simp only [hq, SSet.map_comp_consecutiveSimplex] at a b
  have h02 : x 0 = x 2 := congrFun (SSet.consecutiveSimplex_injective (a.1.trans a.2.symm)) 0
  have h13 : x 1 = x 3 := congrFun (SSet.consecutiveSimplex_injective (b.1.trans b.2.symm)) 0
  have hconst := hx.eq_const h02 h13
  have key : ∀ (n : ℕ) (z : Fin (n + 1) → Bool) (hz : SSet.IsConsecutive z), (∀ k, z k = x 0) →
      SSet.consecutiveSimplex z hz =
        SSet.const (SSet.consecutive.mk (fun _ => x 0) (SSet.isConsecutive_const _)) := by
    intro n z hz hk
    obtain rfl : z = fun _ => x 0 := funext hk
    exact SSet.consecutiveSimplex_const _
  refine ⟨SSet.consecutive.mk (fun _ => x 0) (SSet.isConsecutive_const _), ?_⟩
  apply pushout.hom_ext
  · rw [hq, SSet.comp_const]
    exact key _ _ _ (congrFun hconst)
  · apply coprod.hom_ext
    · simp only [SSet.comp_const]
      rw [← a.1]
      exact key _ _ _ (fun _ => rfl)
    · simp only [SSet.comp_const]
      rw [← b.1]
      exact key _ _ _ (fun _ => congrFun hconst 1)

/-- `K` is not a point: some map from `K` to the codiscrete simplicial set on `Bool`, in which
every edge is invertible, is not constant. -/
theorem rezkTestObject_exists_hom_codisc_ne_const :
    ∃ g : SSet.rezkTestObject.{0} ⟶ SSet.codisc Bool, ∀ y : SSet.codisc Bool _⦋0⦌,
      g ≠ SSet.const y := by
  refine ⟨rezkToCodisc false true, fun y h => ?_⟩
  have h0 := vertex_comp_rezkToCodisc false true 0
  have h1 := vertex_comp_rezkToCodisc false true 1
  rw [h, SSet.comp_const, SSet.comp_const] at h0 h1
  exact absurd (congrFun (SSet.codiscSimplex_injective (h0.symm.trans h1)) 0) (by decide)

/-- An element of a type, as a map from the one-point type. -/
def elementHom {T : Type} (t : T) : PUnit.{1} ⟶ T := ↾fun _ => t

/-- `Maps(K, X)` detects invertible edges.  For the simplicial set of the tuples of
booleans with consecutive `true` entries, in which the edge `(false, true)` has only a one-sided
inverse, `Maps(K, X)` has exactly two points, the constant 3-simplices at the two vertices. -/
theorem rezkMaps_consecutive :
    Nonempty (SimplicialObject.rezkMaps SSet.consecutive ≃ Bool) := by
  let X : SimplicialObject Type := SSet.consecutive
  let va : X.rezkMaps → Bool := fun p =>
    SSet.consecutive.vertices ((pullback.fst _ _ ≫ prod.fst : X.rezkMaps ⟶ X _⦋0⦌) p) 0
  have key : ∀ p : X.rezkMaps,
      (pullback.fst _ _ ≫ prod.fst : X.rezkMaps ⟶ X _⦋0⦌) p =
        SSet.consecutive.mk (fun _ => va p) (SSet.isConsecutive_const _) ∧
      (pullback.fst _ _ ≫ prod.snd : X.rezkMaps ⟶ X _⦋0⦌) p =
        SSet.consecutive.mk (fun _ => va p) (SSet.isConsecutive_const _) ∧
      (pullback.snd _ _ : X.rezkMaps ⟶ X _⦋3⦌) p =
        SSet.consecutive.mk (fun _ => va p) (SSet.isConsecutive_const _) := by
    intro p
    have e02 := ConcreteCategory.congr_hom (rezkMaps_edge02 X) p
    have e13 := ConcreteCategory.congr_hom (rezkMaps_edge13 X) p
    have h0 := congrFun (congrArg Subtype.val e02) 0
    have h2 := congrFun (congrArg Subtype.val e02) 1
    have h1 := congrFun (congrArg Subtype.val e13) 0
    have h3 := congrFun (congrArg Subtype.val e13) 1
    have hc := ((pullback.snd _ _ : X.rezkMaps ⟶ X _⦋3⦌) p).2.eq_const (h0.trans h2.symm)
      (h1.trans h3.symm)
    refine ⟨Subtype.ext (funext fun (i : Fin 1) => by rw [Subsingleton.elim i 0]; rfl),
      Subtype.ext (funext fun (i : Fin 1) => ?_), Subtype.ext ?_⟩
    · rw [Subsingleton.elim i 0]
      exact h1.symm.trans ((congrFun hc 1).trans h0)
    · exact hc.trans (funext fun _ => h0)
  refine ⟨Equiv.ofBijective va ⟨fun p q h => ?_, fun c => ?_⟩⟩
  · have : elementHom p = elementHom q := by
      apply pullback.hom_ext
      · apply Limits.prod.hom_ext
        · ext u
          exact ((key p).1.trans (by rw [h])).trans (key q).1.symm
        · ext u
          exact ((key p).2.1.trans (by rw [h])).trans (key q).2.1.symm
      · ext u
        exact ((key p).2.2.trans (by rw [h])).trans (key q).2.2.symm
    exact congrArg (fun f : PUnit.{1} ⟶ X.rezkMaps => f PUnit.unit) this
  · let y0 : X _⦋0⦌ := SSet.consecutive.mk (fun _ => c) (SSet.isConsecutive_const _)
    let x3 : X _⦋3⦌ := SSet.consecutive.mk (fun _ => c) (SSet.isConsecutive_const _)
    let t : PUnit.{1} ⟶ X.rezkMaps :=
      pullback.lift (prod.lift (elementHom y0) (elementHom y0)) (elementHom x3) (by
        apply Limits.prod.hom_ext
        · rw [Category.assoc, Category.assoc, prod.map_fst, prod.lift_fst, prod.lift_fst_assoc]
          rfl
        · rw [Category.assoc, Category.assoc, prod.map_snd, prod.lift_snd, prod.lift_snd_assoc]
          rfl)
    refine ⟨t PUnit.unit, ?_⟩
    have : t ≫ pullback.fst _ _ ≫ prod.fst = elementHom y0 := by
      rw [pullback.lift_fst_assoc, prod.lift_fst]
    exact congrArg
      (fun f : PUnit.{1} ⟶ X _⦋0⦌ => SSet.consecutive.vertices (f PUnit.unit) 0) this

/-- For a simplicial space `X`, a point of `Maps(K, X)` is determined by its two vertices and
its 3-simplex. -/
theorem rezkMaps_point_ext (X : SimplicialObject DeltaGenerated.{0}) (p q : X.rezkMaps)
    (ha : (pullback.fst _ _ ≫ prod.fst : X.rezkMaps ⟶ X _⦋0⦌).hom.hom p =
      (pullback.fst _ _ ≫ prod.fst : X.rezkMaps ⟶ X _⦋0⦌).hom.hom q)
    (hb : (pullback.fst _ _ ≫ prod.snd : X.rezkMaps ⟶ X _⦋0⦌).hom.hom p =
      (pullback.fst _ _ ≫ prod.snd : X.rezkMaps ⟶ X _⦋0⦌).hom.hom q)
    (hx : (pullback.snd _ _ : X.rezkMaps ⟶ X _⦋3⦌).hom.hom p =
      (pullback.snd _ _ : X.rezkMaps ⟶ X _⦋3⦌).hom.hom q) : p = q := by
  have : pointHom p = pointHom q := by
    apply pullback.hom_ext
    · apply Limits.prod.hom_ext
      · ext
        exact ha
      · ext
        exact hb
    · ext
      exact hx
  exact congrArg (fun f => f.hom.hom PUnit.unit) this

/-- For a simplicial space `X`, every 3-simplex `x` whose edges `{0,2}` and `{1,3}` are the
degenerate edges at the vertices `a` and `b` is the 3-simplex of a point of `Maps(K, X)` with
vertices `a` and `b`: with `rezkMaps_point_ext`, the points of the abstract fibre product are the
triples `(a, b, x)` of the source. -/
theorem exists_rezkMaps_point (X : SimplicialObject DeltaGenerated.{0})
    (a b : X _⦋0⦌) (x : X _⦋3⦌)
    (h02 : (X.map (mkOfLe (0 : Fin 4) 2 (by decide)).op).hom.hom x = (X.σ 0).hom.hom a)
    (h13 : (X.map (mkOfLe (1 : Fin 4) 3 (by decide)).op).hom.hom x = (X.σ 0).hom.hom b) :
    ∃ p : X.rezkMaps,
      (pullback.fst _ _ ≫ prod.fst : X.rezkMaps ⟶ X _⦋0⦌).hom.hom p = a ∧
      (pullback.fst _ _ ≫ prod.snd : X.rezkMaps ⟶ X _⦋0⦌).hom.hom p = b ∧
      (pullback.snd _ _ : X.rezkMaps ⟶ X _⦋3⦌).hom.hom p = x := by
  let t : pointSpace ⟶ X.rezkMaps :=
    pullback.lift (prod.lift (pointHom a) (pointHom b)) (pointHom x) (by
      apply Limits.prod.hom_ext
      · rw [Category.assoc, Category.assoc, prod.map_fst, prod.lift_fst, prod.lift_fst_assoc]
        ext
        exact h02.symm
      · rw [Category.assoc, Category.assoc, prod.map_snd, prod.lift_snd, prod.lift_snd_assoc]
        ext
        exact h13.symm)
  refine ⟨t.hom.hom PUnit.unit, ?_, ?_, ?_⟩
  · have : t ≫ pullback.fst _ _ ≫ prod.fst = pointHom a := by
      rw [pullback.lift_fst_assoc, prod.lift_fst]
    exact congrArg (fun f => f.hom.hom PUnit.unit) this
  · have : t ≫ pullback.fst _ _ ≫ prod.snd = pointHom b := by
      rw [pullback.lift_fst_assoc, prod.lift_snd]
    exact congrArg (fun f => f.hom.hom PUnit.unit) this
  · have : t ≫ pullback.snd _ _ = pointHom x := pullback.lift_snd _ _ _
    exact congrArg (fun f => f.hom.hom PUnit.unit) this

/-- The comparison `Maps(K, X) → Maps^h(K, X)`: every point of the ordinary fibre product gives a
point of the derived mapping space with the same vertices and the same 3-simplex (and the constant
path). -/
theorem exists_rezkMapsHomotopy_of_rezkMaps (X : SimplicialObject DeltaGenerated.{0})
    (p : X.rezkMaps) :
    ∃ y : X.rezkMapsHomotopy, y.1.2 =
      (((pullback.fst _ _ ≫ prod.fst : X.rezkMaps ⟶ X _⦋0⦌).hom.hom p,
        (pullback.fst _ _ ≫ prod.snd : X.rezkMaps ⟶ X _⦋0⦌).hom.hom p),
        (pullback.snd _ _ : X.rezkMaps ⟶ X _⦋3⦌).hom.hom p) :=
  exists_rezkMapsHomotopy_of_degenerate X _ _ _
    (congrArg (fun f : X.rezkMaps ⟶ X _⦋1⦌ => f.hom.hom p) (rezkMaps_edge02 X))
    (congrArg (fun f : X.rezkMaps ⟶ X _⦋1⦌ => f.hom.hom p) (rezkMaps_edge13 X))

open unitInterval in
/-- `Maps^h(K, X)` detects invertible edges.  For the discrete simplicial space of the
simplicial set of the tuples of booleans with consecutive `true` entries, in which the edge
`(false, true)` has only a one-sided inverse, `Maps^h(K, X)` has exactly two points, the constant
3-simplices at the two vertices with the constant paths. -/
theorem rezkMapsHomotopy_discrete_consecutive :
    Nonempty (SimplicialObject.rezkMapsHomotopy
      (SSet.consecutive ⋙ TopCat.discrete ⋙ TopCat.toDeltaGenerated) ≃ Bool) := by
  let X : SimplicialObject DeltaGenerated.{0} :=
    SSet.consecutive ⋙ TopCat.discrete ⋙ TopCat.toDeltaGenerated
  let va : X.rezkMapsHomotopy → Bool := fun y => SSet.consecutive.vertices y.1.2.1.1 0
  let cst : Bool → ∀ n : ℕ, SSet.consecutive _⦋n⦌ := fun c _ =>
    SSet.consecutive.mk (fun _ => c) (SSet.isConsecutive_const _)
  have key : ∀ y : X.rezkMapsHomotopy,
      (∀ t : I, y.1.1 t = ((X.σ 0).hom.hom (cst (va y) 0), (X.σ 0).hom.hom (cst (va y) 0))) ∧
      y.1.2.1.1 = cst (va y) 0 ∧ y.1.2.1.2 = cst (va y) 0 ∧ y.1.2.2 = cst (va y) 3 := fun y => by
    have : PathConnectedSpace I := pathConnectedSpace_unitInterval
    have hc : ∀ s : I, y.1.1 s = y.1.1 0 := fun s => by
      have hj := PathConnectedSpace.joined s (0 : I)
      exact Prod.ext
        (eq_of_joined_discrete _ _ (hj.map (f := fun u => (y.1.1 u).1) (by fun_prop)))
        (eq_of_joined_discrete _ _ (hj.map (f := fun u => (y.1.1 u).2) (by fun_prop)))
    have h1 := y.2.1.symm.trans ((hc 1).symm.trans y.2.2)
    have e02 := congrArg (fun q => Subtype.val (Prod.fst q)) h1
    have e13 := congrArg (fun q => Subtype.val (Prod.snd q)) h1
    have h0 := congrFun e02 0
    have h2 := congrFun e02 1
    have h1' := congrFun e13 0
    have h3 := congrFun e13 1
    have hx := (y.1.2.2 : SSet.consecutive _⦋3⦌).2.eq_const (h0.symm.trans h2) (h1'.symm.trans h3)
    have ha : y.1.2.1.1 = cst (va y) 0 :=
      Subtype.ext (funext fun (i : Fin 1) => by rw [Subsingleton.elim i 0]; rfl)
    have hb : y.1.2.1.2 = cst (va y) 0 :=
      Subtype.ext (funext fun (i : Fin 1) => by
        rw [Subsingleton.elim i 0]
        exact h1'.trans ((congrFun hx 1).trans h0.symm))
    refine ⟨fun t => ?_, ha, hb, Subtype.ext (hx.trans (funext fun _ => h0.symm))⟩
    rw [hc t, y.2.1]
    exact Prod.ext (congrArg (X.σ 0).hom.hom ha) (congrArg (X.σ 0).hom.hom hb)
  refine ⟨Equiv.ofBijective va ⟨fun y y' h => ?_, fun c => ?_⟩⟩
  · obtain ⟨hγ, ha, hb, hx⟩ := key y
    obtain ⟨hγ', ha', hb', hx'⟩ := key y'
    have h' : va y = va y' := h
    rw [h'] at hγ ha hb hx
    exact Subtype.ext (Prod.ext (ContinuousMap.ext fun t => (hγ t).trans (hγ' t).symm)
      (Prod.ext (Prod.ext (ha.trans ha'.symm) (hb.trans hb'.symm)) (hx.trans hx'.symm)))
  · obtain ⟨y, hy⟩ := exists_rezkMapsHomotopy_of_degenerate X (cst c 0) (cst c 0) (cst c 3)
      rfl rfl
    exact ⟨y, congrArg (fun q : (X _⦋0⦌ × X _⦋0⦌) × X _⦋3⦌ =>
      SSet.consecutive.vertices q.1.1 0) hy⟩

/-- Over `((a, b), x)` there is a point of `Maps^h(K, X)` exactly when the degenerate edges at `a`
and `b` are joined by paths in `X_1` to the edges `{0,2}` and `{1,3}` of `x`. -/
theorem exists_rezkMapsHomotopy_iff (X : SimplicialObject DeltaGenerated.{0})
    (a b : X _⦋0⦌) (x : X _⦋3⦌) :
    (∃ y : X.rezkMapsHomotopy, y.1.2 = ((a, b), x)) ↔
      Joined ((X.σ 0).hom.hom a) ((X.map (mkOfLe (0 : Fin 4) 2 (by decide)).op).hom.hom x) ∧
      Joined ((X.σ 0).hom.hom b) ((X.map (mkOfLe (1 : Fin 4) 3 (by decide)).op).hom.hom x) := by
  constructor
  · rintro ⟨y, hy⟩
    have h := joined_of_rezkMapsHomotopy X y
    rw [hy] at h
    exact h
  · rintro ⟨⟨γ₁⟩, ⟨γ₂⟩⟩
    exact ⟨⟨(⟨fun t => (γ₁ t, γ₂ t), by fun_prop⟩, (a, b), x),
      Prod.ext γ₁.source γ₂.source, Prod.ext γ₁.target γ₂.target⟩, rfl⟩


/-- The real line `ℝ¹` as a Delta-generated space. -/
abbrev lineSpace : DeltaGenerated.{0} := DeltaGenerated.of (Fin 1 → ℝ)

/-- The constant simplicial space on the real line. -/
abbrev constLine : SimplicialObject DeltaGenerated.{0} :=
  (Functor.const SimplexCategoryᵒᵖ).obj lineSpace

/-- `Maps^h(K, X)` is not the ordinary fibre product `Maps(K, X)`.  In the constant simplicial
space on the real line, a point of `Maps(K, X)` has its 3-simplex equal to both of its vertices,
while `Maps^h(K, X)` has a point with vertices `(0, 0)` and 3-simplex `1` (along the path
`t ↦ (t, t)`), and indeed one over every triple of points. -/
theorem rezkMapsHomotopy_constLine :
    (∀ p : constLine.rezkMaps,
      (pullback.fst _ _ ≫ prod.fst : constLine.rezkMaps ⟶ lineSpace).hom.hom p =
        (pullback.snd _ _ : constLine.rezkMaps ⟶ lineSpace).hom.hom p ∧
      (pullback.fst _ _ ≫ prod.snd : constLine.rezkMaps ⟶ lineSpace).hom.hom p =
        (pullback.snd _ _ : constLine.rezkMaps ⟶ lineSpace).hom.hom p) ∧
    (∃ y : constLine.rezkMapsHomotopy,
      y.1.2 = (((0 : Fin 1 → ℝ), (0 : Fin 1 → ℝ)), (1 : Fin 1 → ℝ))) ∧
    ∀ a b x : Fin 1 → ℝ, ∃ y : constLine.rezkMapsHomotopy, y.1.2 = ((a, b), x) := by
  have hall : ∀ a b x : Fin 1 → ℝ, ∃ y : constLine.rezkMapsHomotopy, y.1.2 = ((a, b), x) :=
    fun a b x => (exists_rezkMapsHomotopy_iff constLine a b x).2
      ⟨PathConnectedSpace.joined a x, PathConnectedSpace.joined b x⟩
  refine ⟨fun p => ⟨?_, ?_⟩, hall 0 0 1, hall⟩
  · have h := congrArg (fun f : constLine.rezkMaps ⟶ constLine _⦋1⦌ => f.hom.hom p)
      (rezkMaps_edge02 constLine)
    exact h.symm
  · have h := congrArg (fun f : constLine.rezkMaps ⟶ constLine _⦋1⦌ => f.hom.hom p)
      (rezkMaps_edge13 constLine)
    exact h.symm

end SegalSanity
