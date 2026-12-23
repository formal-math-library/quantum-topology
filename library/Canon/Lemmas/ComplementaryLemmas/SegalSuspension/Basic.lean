import Canon.AlgebraicTopology.SimplicialSpace.SegalCategory.Basic
import Canon.Lemmas.Export.Higher.WeakHomotopyEquiv
import Canon.Lemmas.Topology.CubeLifts

/-!
# Suspensions as simplicial spaces

The suspension of a space `W` is the simplicial space with two objects in which `W` is the space of
maps from the first object to the second. A weak homotopy equivalence of spaces gives one of
suspensions in every degree.

## Main definitions

* `ComplementaryLemmas.suspension`: the suspension of a space.
* `ComplementaryLemmas.homFiberHomeomorph`: its space of maps from the first object to the second.

## Main results

* `ComplementaryLemmas.isPiBijective_sigmaMap`: disjoint unions of weak equivalences are weak equivalences.
* `ComplementaryLemmas.weakHomotopyEquivalences_suspensionMap`: suspensions of weak equivalences.
-/

universe u

open CategoryTheory Opposite Simplicial SimplexCategory DeltaGeneratedQuillen Topology unitInterval

noncomputable section

namespace ComplementaryLemmas

section DisjointUnion

variable {ι : Type u} {A B : ι → Type u} [∀ i, TopologicalSpace (A i)]
  [∀ i, TopologicalSpace (B i)] (f : ∀ i, C(A i, B i))

/-- The map of disjoint unions given by a map of indices and a family of maps. -/
def sigmaMapAlong {κ : Type u} {A : κ → Type u} [∀ k, TopologicalSpace (A k)] (g : κ → ι)
    (f : ∀ k, C(A k, B (g k))) : C(Σ k, A k, Σ i, B i) :=
  ⟨fun x => ⟨g x.1, f x.1 x.2⟩, continuous_sigma fun k =>
    (continuous_sigmaMk (i := g k)).comp (f k).continuous⟩

/-- The map of disjoint unions given by a family of maps. -/
abbrev sigmaMap : C(Σ i, A i, Σ i, B i) := sigmaMapAlong id f

/-- The points of one summand with a path that ends in their image, in the disjoint union. -/
def endPathsInclusion (i : ι) (e : EndPaths (f i)) : EndPaths (sigmaMap f) :=
  ⟨(⟨i, e.1.1⟩, (⟨Sigma.mk i, continuous_sigmaMk⟩ : C(B i, Σ i, B i)).comp e.1.2),
    congrArg (Sigma.mk i) e.2⟩

theorem isEmbedding_endPathsInclusion (i : ι) : IsEmbedding (endPathsInclusion f i) := by
  have h : IsEmbedding fun e : EndPaths (f i) => (endPathsInclusion f i e).1 :=
    (IsEmbedding.sigmaMk.prodMap (ContinuousMap.isEmbedding_postcomp
      (⟨Sigma.mk i, continuous_sigmaMk⟩ : C(B i, Σ i, B i)) IsEmbedding.sigmaMk)).comp
      IsEmbedding.subtypeVal
  exact .of_comp (h.continuous.subtype_mk _) continuous_subtype_val h

variable {f}

/-- A disjoint union of weak equivalences is a weak equivalence. -/
theorem isPiBijective_sigmaMap (hf : ∀ i, IsPiBijective (f i)) : IsPiBijective (sigmaMap f) := by
  have key : HasCubeLifts (endPathsStart (sigmaMap f)) := by
    intro n h F hF
    obtain ⟨i, F', hF'c, hF'⟩ := F.continuous.exists_lift_sigma
    have hh : ∀ b, ∃ e, endPathsInclusion f i e = h b := by
      intro b
      have hb : Sigma.mk i (F' b) = (h b).1.2 0 := (congrFun hF' b).symm.trans (hF b)
      generalize h b = e at hb
      obtain ⟨⟨⟨k, a⟩, p⟩, hp⟩ := e
      obtain ⟨j, γ, hγc, hγ⟩ := p.continuous.exists_lift_sigma
      obtain rfl : p = (⟨Sigma.mk j, continuous_sigmaMk⟩ : C(B j, Σ i, B i)).comp ⟨γ, hγc⟩ :=
        ContinuousMap.ext (congrFun hγ)
      obtain rfl : i = j := congrArg Sigma.fst hb
      obtain rfl : i = k := congrArg Sigma.fst hp
      exact ⟨⟨(a, ⟨γ, hγc⟩), eq_of_heq (Sigma.mk.inj hp).2⟩, rfl⟩
    choose h' hh' using hh
    have hc : Continuous h' := (isEmbedding_endPathsInclusion f i).continuous_iff.2
      (h.continuous.congr fun b => (hh' b).symm)
    obtain ⟨L, hL, hLF⟩ := hasCubeLifts_endPathsStart (hf i) n ⟨h', hc⟩ ⟨F', hF'c⟩ fun b =>
      eq_of_heq (Sigma.mk.inj (((congrFun hF' b).symm.trans (hF b)).trans
        (congrArg (endPathsStart (sigmaMap f)) (hh' b)).symm)).2
    exact ⟨⟨fun c => endPathsInclusion f i (L c),
        (isEmbedding_endPathsInclusion f i).continuous.comp L.continuous⟩,
      fun b => (congrArg _ (hL b)).trans (hh' b), ContinuousMap.ext fun c =>
        (congrArg (Sigma.mk i) (DFunLike.congr_fun hLF c)).trans (congrFun hF' c).symm⟩
  exact isPiBijective_comp (isPiBijective_constantEndPath _) (isPiBijective_of_hasCubeLifts key)

end DisjointUnion

/-- The `n`-simplices of the suspension of `W`: the monotone maps from `[n]` to `[1]`, together with
a point of `W` for those that are not constant. -/
abbrev SuspensionLevel (W : Type u) (n : ℕ) : Type u :=
  Σ p : ULift.{u} (Fin (n + 1) →o Fin 2), (PLift (p.down 0 < p.down (Fin.last _)) → W)

section Suspension

variable (W : Type u) {W' : Type u} [TopologicalSpace W] [TopologicalSpace W']

/-- Restriction of families of points along an implication. -/
def restrictFamily {P Q : Prop} (k : Q → P) : C(PLift P → W, PLift Q → W) :=
  ⟨fun x h => x ⟨k h.down⟩, continuous_pi fun _ => continuous_apply _⟩

/-- The suspension of a space `W` as a simplicial space: two objects, the identities, and `W` as the
space of maps from the first object to the second. -/
def topSuspension : SimplicialObject TopCat.{u} where
  obj n := TopCat.of (SuspensionLevel W n.unop.len)
  map θ := TopCat.ofHom (sigmaMapAlong (fun p => ⟨p.down.comp θ.unop.toOrderHom⟩) fun p =>
    restrictFamily W fun h => (p.down.monotone (Fin.zero_le _)).trans_lt
      (h.trans_le (p.down.monotone (Fin.le_last _))))
  map_id _ := rfl
  map_comp _ _ := rfl

variable {W}

/-- The map of suspensions given by a map of spaces. -/
def topSuspensionMap (f : C(W, W')) : topSuspension W ⟶ topSuspension W' where
  app _ := TopCat.ofHom (sigmaMap fun _ =>
    ⟨fun x h => f (x h), continuous_pi fun h => f.continuous.comp (continuous_apply h)⟩)
  naturality _ _ _ := rfl

variable (W) in
/-- The suspension of a space `W` as a simplicial Delta-generated space. -/
def suspension : SimplicialObject DeltaGenerated.{u} :=
  topSuspension W ⋙ TopCat.toDeltaGenerated

/-- The map of suspensions given by a map of spaces. -/
def suspensionMap (f : C(W, W')) : suspension W ⟶ suspension W' :=
  Functor.whiskerRight (topSuspensionMap f) _

/-- Homotopy equivalences are weak equivalences. -/
theorem isPiBijective_of_inverse (f : C(W, W')) (g : C(W', W)) (hgf : g.comp f = .id W)
    (hfg : f.comp g = .id W') : IsPiBijective f :=
  Export.isWeakHomotopyEquiv_of_homotopic f g (hgf ▸ .refl _) (hfg ▸ .refl _)

/-- A weak equivalence of spaces gives a weak equivalence of suspensions in every degree. -/
theorem weakHomotopyEquivalences_suspensionMap {f : C(W, W')} (hf : IsPiBijective f)
    (n : SimplexCategoryᵒᵖ) :
    DeltaGenerated.weakHomotopyEquivalences ((suspensionMap f).app n) := by
  refine (weakHomotopyEquivalences_toDeltaGenerated_map_iff _).2
    (isPiBijective_sigmaMap fun p => ?_)
  by_cases h : p.down 0 < p.down (Fin.last _)
  · let e (Z : Type u) [TopologicalSpace Z] : C(PLift (p.down 0 < p.down (Fin.last _)) → Z, Z) :=
      ⟨fun x => x ⟨h⟩, continuous_apply _⟩
    have he (Z : Type u) [TopologicalSpace Z] : IsPiBijective (e Z) :=
      isPiBijective_of_inverse _ ⟨fun z _ => z, continuous_pi fun _ => continuous_id⟩ rfl rfl
    have hfe : IsPiBijective (f.comp (e W)) := isPiBijective_comp (he W) hf
    exact isPiBijective_of_postcomp (he W') hfe
  · have (Z : Type u) : Subsingleton (PLift (p.down 0 < p.down (Fin.last _)) → Z) :=
      ⟨fun x y => funext fun k => (h k.down).elim⟩
    exact isPiBijective_of_inverse _ ⟨fun _ k => (h k.down).elim, continuous_const⟩
      (Subsingleton.elim _ _) (Subsingleton.elim _ _)

theorem discreteTopology_suspensionLevel : DiscreteTopology (SuspensionLevel W 0) := by
  have (p : ULift.{u} (Fin (0 + 1) →o Fin 2)) :
      Subsingleton (PLift (p.down 0 < p.down (Fin.last _)) → W) :=
    ⟨fun x y => funext fun k => (lt_irrefl _ k.down).elim⟩
  infer_instance

/-- The objects of a suspension form a discrete space. -/
theorem discreteTopology_suspension : DiscreteTopology (suspension W _⦋0⦌) :=
  have : DiscreteTopology (SuspensionLevel W 0) := discreteTopology_suspensionLevel
  .of_continuous_injective (β := SuspensionLevel W 0)
    (DeltaGenerated.coreflectorAdjunction.counit.app _).hom.continuous fun _ _ h => h

omit [TopologicalSpace W] in
/-- The objects of a suspension are determined by their values. -/
theorem suspensionLevel_ext {x y : SuspensionLevel W 0} (h : x.1.down 0 = y.1.down 0) : x = y := by
  obtain ⟨⟨p⟩, x⟩ := x
  obtain ⟨⟨q⟩, y⟩ := y
  obtain rfl : p = q := OrderHom.ext _ _ (funext fun i => Fin.fin_one_eq_zero i ▸ h)
  exact congrArg (Sigma.mk _) (funext fun k => (lt_irrefl _ k.down).elim)

variable (W) in
/-- The two objects of a suspension. -/
def suspensionObj (i : Fin 2) : suspension W _⦋0⦌ :=
  (⟨⟨OrderHom.const _ i⟩, fun h => (lt_irrefl _ h.down).elim⟩ : SuspensionLevel W 0)

/-- The points of `W` as maps from the first object of the suspension to the second. -/
def toHomFiber [DeltaGeneratedSpace W] :
    C(W, (suspension W).homFiber (suspensionObj W 0) (suspensionObj W 1)) where
  toFun w := ⟨(⟨⟨OrderHom.id⟩, fun _ => w⟩ : SuspensionLevel W 1),
    suspensionLevel_ext rfl, suspensionLevel_ext rfl⟩
  continuous_toFun := by
    let f : C(W, SuspensionLevel W 1) := ⟨fun w => ⟨⟨OrderHom.id⟩, fun _ => w⟩,
      (continuous_sigmaMk (i := ULift.up OrderHom.id)).comp (continuous_pi fun _ => continuous_id)⟩
    exact (DeltaGeneratedSpace.liftMap f).continuous.subtype_mk _

/-- The monotone map of a map from the first object of a suspension to the second. -/
theorem eq_id_of_homFiber (x : (suspension W).homFiber (suspensionObj W 0) (suspensionObj W 1)) :
    (show SuspensionLevel W 1 from x.1).1 = ⟨OrderHom.id⟩ := by
  refine ULift.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
  fin_cases i
  · exact congrArg (fun y : SuspensionLevel W 0 => y.1.down 0) x.2.1
  · exact congrArg (fun y : SuspensionLevel W 0 => y.1.down 0) x.2.2

/-- The maps from the first object of the suspension to the second as points of `W`. -/
def ofHomFiber : C((suspension W).homFiber (suspensionObj W 0) (suspensionObj W 1), W) where
  toFun x := (show SuspensionLevel W 1 from x.1).2 ⟨by
    rw [eq_id_of_homFiber x]; exact zero_lt_one⟩
  continuous_toFun := by
    refine continuous_def.2 fun O hO => ?_
    let S : Set (SuspensionLevel W 1) := {y | ∃ h, y.2 h ∈ O}
    have h : IsOpen S := isOpen_sigma_iff.2 fun p => by
      rw [show Sigma.mk p ⁻¹' S = ⋃ h, (fun y => y h) ⁻¹' O from
        Set.ext fun y => ⟨fun ⟨h, hy⟩ => Set.mem_iUnion.2 ⟨h, hy⟩, fun hy => Set.mem_iUnion.1 hy⟩]
      exact isOpen_iUnion fun h => hO.preimage (continuous_apply h)
    have hS := (h.preimage (DeltaGeneratedSpace.counitMap _).continuous).preimage
      (continuous_subtype_val (p := fun f : suspension W _⦋1⦌ => ((suspension W).δ 1).hom.hom f =
        suspensionObj W 0 ∧ ((suspension W).δ 0).hom.hom f = suspensionObj W 1))
    convert hS using 1
    exact Set.ext fun x => ⟨fun hx => ⟨_, hx⟩, fun ⟨_, hx⟩ => hx⟩

/-- A map from the first object of a suspension to the second is determined by its point. -/
theorem ofHomFiber_injective : Function.Injective (ofHomFiber (W := W)) := by
  intro x y h
  have hx := eq_id_of_homFiber x
  have hy := eq_id_of_homFiber y
  obtain ⟨⟨p, x⟩, hp⟩ := x
  obtain ⟨⟨q, y⟩, hq⟩ := y
  obtain rfl : p = ⟨OrderHom.id⟩ := hx
  obtain rfl : q = ⟨OrderHom.id⟩ := hy
  exact Subtype.ext (congrArg (Sigma.mk _) (funext fun _ => h))

/-- The map of suspensions preserves the two objects. -/
theorem suspensionMap_suspensionObj (f : C(W, W')) (i : Fin 2) :
    ((suspensionMap f).app _).hom.hom (suspensionObj W i) = suspensionObj W' i :=
  suspensionLevel_ext rfl

/-- The space of maps from the first object of a suspension to the second. -/
def homFiberHomeomorph [DeltaGeneratedSpace W] :
    W ≃ₜ (suspension W).homFiber (suspensionObj W 0) (suspensionObj W 1) where
  toFun := toHomFiber
  invFun := ofHomFiber
  left_inv _ := rfl
  right_inv _ := ofHomFiber_injective rfl

end Suspension

end ComplementaryLemmas
