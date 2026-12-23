import Canon.AlgebraicTopology.SimplicialSpace.SegalCategory.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Horn
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.AlgebraicTopology.SimplicialSet.StrictSegal
import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory

universe v₁ u₁ u

open CategoryTheory Limits Opposite Simplicial SimplexCategory unitInterval

namespace SegalCategorySanity

/-- The c-nerve of the standard topological simplices is the singular simplicial set. -/
theorem nerve_toTop : CosimplicialObject.nerve SimplexCategory.toTop.{u} = TopCat.toSSet.{u} :=
  rfl

/-- The c-realization of the standard topological simplices is geometric realization. -/
theorem realization_toTop :
    CosimplicialObject.realization SimplexCategory.toTop.{u} = SSet.toTop.{u} :=
  rfl

/-- The nerve-realization adjunction of the standard topological simplices is the
classical realization/singular set adjunction. -/
theorem realizationNerveAdjunction_toTop :
    CosimplicialObject.realizationNerveAdjunction SimplexCategory.toTop.{u} = sSetTopAdj.{u} :=
  rfl

/-- The one-point Delta-generated space. -/
abbrev pointSpace : DeltaGenerated.{0} := DeltaGenerated.of PUnit.{1}

/-- The unit interval is path connected. -/
theorem pathConnectedSpace_unitInterval : PathConnectedSpace I :=
  isPathConnected_iff_pathConnectedSpace.mp ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩)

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

/-- The Delta-generated coreflection of a discrete space is discrete. -/
theorem discreteTopology_discreteSpace (Y : Type) :
    DiscreteTopology (TopCat.toDeltaGenerated.obj (TopCat.discrete.obj Y)) :=
  DiscreteTopology.of_continuous_injective (β := TopCat.discrete.obj Y)
    (DeltaGenerated.coreflectorAdjunction.counit.app (TopCat.discrete.obj Y)).hom.continuous
    fun _ _ h => h

/-- The discrete nerve of a small category is a Segal category (for a discrete category
`Discrete S` this is the constant simplicial space at the discrete set `S`). -/
theorem isSegalCategory_discrete_nerve (C : Type) [SmallCategory C] :
    (discreteSpace (nerve C)).IsSegalCategory :=
  ⟨discreteTopology_discreteSpace _,
    fun n => weq_segalMap_discreteSpace _ n (SSet.IsStrictSegal.segal n)⟩

/-- Non-instance: the discrete horn `Λ[2,1]` has discrete `X₀` but is not a Segal category (its
Segal map at `n = 2` misses the pair of edges `(01, 12)`). -/
theorem not_isSegalCategory_discrete_horn :
    ¬ (discreteSpace (Λ[2, 1] : SSet.{0})).IsSegalCategory :=
  fun h => not_surjective_spine_horn (surjective_spine_of_weq _ 2 (h.2 2))

/-- The line `ℝ¹` as a Delta-generated space. -/
abbrev line : DeltaGenerated.{0} := DeltaGenerated.of (Fin 1 → ℝ)

/-- Non-instance: the constant simplicial space on the line is not a Segal category (its Segal maps
are weak equivalences, but `X₀ = ℝ` is not discrete). -/
theorem not_isSegalCategory_const_line :
    ¬ SimplicialObject.IsSegalCategory ((Functor.const SimplexCategoryᵒᵖ).obj line) := by
  rintro ⟨hd, -⟩
  change DiscreteTopology (Fin 1 → ℝ) at hd
  have : PathConnectedSpace I := pathConnectedSpace_unitInterval
  obtain ⟨γ⟩ := PathConnectedSpace.joined (0 : Fin 1 → ℝ) 1
  have h := PreconnectedSpace.constant (α := I) inferInstance γ.continuous (x := 0) (y := 1)
  have := congrFun (γ.source.symm.trans (h.trans γ.target)) 0
  simp at this

/-- The Čech nerve of `ℝ`, `X_n = ℝ^{n+1}`, faces and degeneracies by precomposition. -/
def cech : SimplicialObject DeltaGenerated.{0} where
  obj n := DeltaGenerated.of (Fin (n.unop.len + 1) → ℝ)
  map f := ObjectProperty.homMk (TopCat.ofHom
    ⟨fun x => x ∘ f.unop.toOrderHom, continuous_pi fun _ => continuous_apply _⟩)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- In the Čech nerve of `ℝ` every point of `X(a, b)` is the edge `(a, b)` (source `a`,
target `b`). -/
theorem homFiber_cech (a b : cech _⦋0⦌) (f : cech.homFiber a b) : f.1 = ![a 0, b 0] := by
  obtain ⟨f, ha, hb⟩ := f
  funext i
  fin_cases i
  · exact congrFun ha 0
  · exact congrFun hb 0

/-- In the Čech nerve of `ℝ`, `X(a, b)` is nonempty (it contains the edge `(a, b)`). -/
theorem homFiber_cech_nonempty (a b : cech _⦋0⦌) : Nonempty (cech.homFiber a b) :=
  ⟨⟨![a 0, b 0], funext fun i => by fin_cases i; rfl, funext fun i => by fin_cases i; rfl⟩⟩

/-- In the Čech nerve of `ℝ` every point of `X(a, b, c)` is the triangle `(a, b, c)`. -/
theorem homFiber₃_cech (a b c : cech _⦋0⦌) (s : cech.homFiber₃ a b c) :
    s.1 = ![a 0, b 0, c 0] := by
  obtain ⟨s, ha, hb, hc⟩ := s
  funext i
  fin_cases i
  · exact congrFun ha 0
  · exact congrFun hb 0
  · exact congrFun hc 0

/-- In the Čech nerve of `ℝ` the faces `d₂ : X(a, b, c) → X(a, b)`,
`d₀ : X(a, b, c) → X(b, c)` and `d₁ : X(a, b, c) → X(a, c)` send the triangle `(x₀, x₁, x₂)` to its
edges `(x₀, x₁)`, `(x₁, x₂)` and `(x₀, x₂)`. -/
theorem homFiber₃_faces_cech (a b c : cech _⦋0⦌) (s : cech.homFiber₃ a b c) :
    (SimplicialObject.homFiber₃.fst s).1 = ![s.1 0, s.1 1] ∧
      (SimplicialObject.homFiber₃.snd s).1 = ![s.1 1, s.1 2] ∧
      (SimplicialObject.homFiber₃.comp s).1 = ![s.1 0, s.1 2] := by
  refine ⟨funext fun i => ?_, funext fun i => ?_, funext fun i => ?_⟩ <;> fin_cases i <;> rfl

/-- In the Čech nerve of `ℝ` the face `d₁` sends every point of `X(a, b, c)` to the edge
`(a, c)`. -/
theorem homFiber₃_comp_cech (a b c : cech _⦋0⦌) (s : cech.homFiber₃ a b c) :
    (SimplicialObject.homFiber₃.comp s).1 = ![a 0, c 0] := by
  rw [(homFiber₃_faces_cech a b c s).2.2, homFiber₃_cech a b c s]
  rfl

/-- Degenerate: the degenerate edge `s₀ a` lies in `X(a, a)`. -/
theorem degenerate_mem_homFiber (X : SimplicialObject DeltaGenerated.{u}) (a : X _⦋0⦌) :
    ∃ f : X.homFiber a a, f.1 = (X.σ 0).hom.hom a :=
  ⟨⟨(X.σ 0).hom.hom a,
    congrArg (fun g => g.hom.hom a) (X.δ_comp_σ_succ (i := 0)),
    congrArg (fun g => g.hom.hom a) (X.δ_comp_σ_self (i := 0))⟩, rfl⟩

/-- Characterisation: the objects of the homotopy category of a Segal category are the points of
`X₀`. -/
theorem homotopyCategory_equiv_obj (X : SimplicialObject DeltaGenerated.{u})
    (h : X.IsSegalCategory) : Nonempty (X.homotopyCategory ≃ X _⦋0⦌) := by
  obtain ⟨hd, -⟩ := h
  refine ⟨(SSet.hoFunctor.obj.equiv X.pathComponents).trans (Equiv.ofBijective
    (ZerothHomotopy.mk (X := X _⦋0⦌)) ⟨fun a b hab => ?_, ZerothHomotopy.mk_surjective⟩).symm⟩
  obtain ⟨γ⟩ := Quotient.exact hab
  have : PathConnectedSpace I := pathConnectedSpace_unitInterval
  have h := PreconnectedSpace.constant (α := I) inferInstance γ.continuous (x := 0) (y := 1)
  exact γ.source.symm.trans (h.trans γ.target)

/-- The homotopy category of the Čech nerve of `ℝ` has a single object (its `X₀ = ℝ` is
path connected; a homotopy category built on points would have one object per real number). -/
theorem homotopyCategory_cech_subsingleton (a b : cech.homotopyCategory) : a = b := by
  apply (SSet.hoFunctor.obj.equiv cech.pathComponents).injective
  exact Subsingleton.elim (α := ZerothHomotopy (Fin 1 → ℝ)) _ _

/-- `ZerothHomotopy.mk` is a bijection on a discrete space. -/
theorem bijective_zerothHomotopy_mk (S : Type u) [TopologicalSpace S] [DiscreteTopology S] :
    Function.Bijective (ZerothHomotopy.mk : S → ZerothHomotopy S) := by
  refine ⟨fun a b hab => ?_, ZerothHomotopy.mk_surjective⟩
  obtain ⟨γ⟩ := Quotient.exact hab
  have : PathConnectedSpace I := pathConnectedSpace_unitInterval
  have h := PreconnectedSpace.constant (α := I) inferInstance γ.continuous (x := 0) (y := 1)
  exact γ.source.symm.trans (h.trans γ.target)

/-- The levelwise path components of the discrete nerve of `C` are the nerve of `C`. -/
noncomputable def pathComponentsDiscreteNerve (C : Type) [SmallCategory C] :
    nerve C ≅ (discreteSpace (nerve C)).pathComponents :=
  NatIso.ofComponents (fun _ => (Equiv.ofBijective _ (@bijective_zerothHomotopy_mk _ _
    (discreteTopology_discreteSpace _))).toIso) fun _ => rfl

/-- The homotopy category of the discrete nerve of a small category `C` is equivalent to
`C`, on objects and on morphisms (a homotopy category with the wrong morphisms, e.g. the opposite
category or the free category on the edges, fails this). -/
theorem homotopyCategory_discrete_nerve (C : Type) [SmallCategory C] :
    Nonempty ((discreteSpace (nerve C)).homotopyCategory ≌ C) :=
  ⟨Cat.equivOfIso ((SSet.hoFunctor.mapIso (pathComponentsDiscreteNerve C)).symm ≪≫
    nerveFunctorCompHoFunctorIso.app (Cat.of C))⟩

/-- Agreement: Mathlib's `SimplexCategory.toCat` is the source's embedding `Δ ↪ Cat`. It sends
`⦋n⦌` to the category with objects `0, 1, …, n` and a single morphism `i ⟶ j` exactly when
`i ≤ j`, and it is full and faithful.
Catalogue: qt-con-poset-category-embedding-of-the-simplex-category. -/
theorem toCat_agreement (n : ℕ) :
    (SimplexCategory.toCat.obj ⦋n⦌ : Type) = Fin (n + 1) ∧
      (∀ i j : Fin (n + 1),
        (Nonempty ((show SimplexCategory.toCat.obj ⦋n⦌ from i) ⟶ (show _ from j)) ↔ i ≤ j) ∧
        Subsingleton ((show SimplexCategory.toCat.obj ⦋n⦌ from i) ⟶ (show _ from j))) ∧
      SimplexCategory.toCat.Full ∧ SimplexCategory.toCat.Faithful := by
  refine ⟨rfl, fun i j => ⟨⟨fun ⟨f⟩ => leOfHom (show i ⟶ j from f),
    fun h => ⟨(homOfLE h : i ⟶ j)⟩⟩, inferInstanceAs (Subsingleton (i ⟶ j))⟩, ?_, ?_⟩
  · refine ⟨fun {a b} F => ⟨SimplexCategory.mkHom ⟨fun i => F.toFunctor.obj i,
      fun i j h => leOfHom (show (F.toFunctor.obj i : Fin (b.len + 1)) ⟶ F.toFunctor.obj j from
        F.toFunctor.map (homOfLE h : i ⟶ j))⟩, ?_⟩⟩
    exact Cat.ext (CategoryTheory.Functor.ext (fun _ => rfl)
      (fun _ _ _ => rfl))
  · refine ⟨fun {a b} f g h => ?_⟩
    ext i
    exact congrArg (fun F : SimplexCategory.toCat.obj a ⟶ SimplexCategory.toCat.obj b =>
      (show Fin (b.len + 1) from F.toFunctor.obj i).val) h

/-- Agreement: for a simplicial set `Z`, the Segal map `s_n : Z_n → Z(S_n)` into the limit of the
spine diagram (shape `SimplicialObject.spineShape n`) sends an `n`-simplex to its compatible
sequence of vertices and `n` edges, i.e. to Mathlib's spine `Z.spine n`, and it identifies two
simplices exactly when their spines agree.
Catalogue: qt-def-segal-map. -/
theorem segalMap_agreement (Z : SSet.{0}) (n : ℕ) :
    (∀ (x : Z _⦋n⦌) (i : Fin (n + 1)),
      Multiequalizer.ι (Z.spineIndex n) (Sum.inl i : (SimplicialObject.spineShape n).L)
        (Z.segalMap n x) = (Z.spine n x).vertex i) ∧
    (∀ (x : Z _⦋n⦌) (i : Fin n),
      Multiequalizer.ι (Z.spineIndex n) (Sum.inr i : (SimplicialObject.spineShape n).L)
        (Z.segalMap n x) = (Z.spine n x).arrow i) ∧
    ∀ x y : Z _⦋n⦌, Z.segalMap n x = Z.segalMap n y ↔ Z.spine n x = Z.spine n y := by
  have hv : ∀ (x : Z _⦋n⦌) (i : Fin (n + 1)),
      Multiequalizer.ι (Z.spineIndex n) (Sum.inl i : (SimplicialObject.spineShape n).L)
        (Z.segalMap n x) = (Z.spine n x).vertex i := fun x i =>
    congrArg (fun f => f x) (segalMap_ι_inl Z n i)
  have he : ∀ (x : Z _⦋n⦌) (i : Fin n),
      Multiequalizer.ι (Z.spineIndex n) (Sum.inr i : (SimplicialObject.spineShape n).L)
        (Z.segalMap n x) = (Z.spine n x).arrow i := fun x i =>
    congrArg (fun f => f x) (segalMap_ι_inr Z n i)
  refine ⟨hv, he, fun x y => ⟨fun h => ?_, fun h => ?_⟩⟩
  · refine SSet.Path.ext (funext fun i => ?_) (funext fun i => ?_)
    · rw [← hv, ← hv, h]
    · rw [← he, ← he, h]
  · refine @Concrete.multiequalizer_ext _ _ _ _ _ _ _ (Z.spineIndex n) _ _ _ _ fun t => ?_
    rcases t with i | i
    · exact (hv x i).trans ((congrArg (fun p => SSet.Path.vertex p i) h).trans (hv y i).symm)
    · exact (he x i).trans ((congrArg (fun p => SSet.Path.arrow p i) h).trans (he y i).symm)

end SegalCategorySanity
