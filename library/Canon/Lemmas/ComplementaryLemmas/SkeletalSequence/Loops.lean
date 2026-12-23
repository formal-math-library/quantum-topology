import Canon.AlgebraicTopology.SimplicialSpace.NFoldSegal.Looping
import Canon.Lemmas.Topology.DeltaGeneratedWeakEquiv
import Canon.Topology.Category.DeltaGenerated.Quillen.CompressionW

/-!
# Loops in a simplicial space with one object

If the space of objects of a simplicial space is weakly contractible, then a morphism from one
object to another is, up to weak equivalence, the same as an edge.
-/

universe u

open CategoryTheory Opposite Simplicial Topology unitInterval DeltaGeneratedQuillen

namespace ComplementaryLemmas.LoopObject

/-- The map from a Delta-generated space to the point. -/
abbrev toPoint (Z : DeltaGenerated.{u}) : Z ⟶ DeltaGenerated.of PUnit.{u + 1} :=
  ObjectProperty.homMk (TopCat.ofHom ⟨fun _ => PUnit.unit, continuous_const⟩)

/-- A map from the boundary of a cube to a weakly contractible space extends to the cube. -/
theorem exists_extension {Z : DeltaGenerated.{u}}
    (hZ : DeltaGenerated.weakHomotopyEquivalences (toPoint Z)) (n : ℕ)
    (f : C(Cube.boundary (Fin n), Z)) : ∃ L : C(I^(Fin n), Z), ∀ b : Cube.boundary (Fin n),
      L b = f b := by
  have hs : DeltaGenerated.serreFibrations (toPoint Z) := (serreFibrations_iff _).2
    fun _ g _ _ => ⟨g.comp ContinuousMap.fst, fun _ => rfl, rfl⟩
  obtain ⟨L, hL, -⟩ := exists_lift_rel_boundary (h2_sup _ ⟨hZ, hs⟩) n f
    (ContinuousMap.const _ PUnit.unit) fun _ => rfl
  exact ⟨L, hL⟩

/-- In a weakly contractible space, a family of paths over the boundary of a cube extends to the
cube, with given ends. -/
theorem exists_paths {Z : DeltaGenerated.{u}}
    (hZ : DeltaGenerated.weakHomotopyEquivalences (toPoint Z)) (n : ℕ) (a e : C(I^(Fin n), Z))
    (γ : C(Cube.boundary (Fin n) × I, Z)) (h0 : ∀ b, γ (b, 0) = a b) (h1 : ∀ b, γ (b, 1) = e b) :
    ∃ G : C((I^(Fin n)) × I, Z), (∀ c, G (c, 0) = a c) ∧ (∀ c, G (c, 1) = e c) ∧
      ∀ (b : Cube.boundary (Fin n)) (t : I), G (b, t) = γ (b, t) := by
  classical
  let tl : C(Cube.boundary (Fin (n + 1)), I^(Fin n)) := ⟨fun x k => x.1 k.succ,
    continuous_pi fun k => (continuous_apply k.succ).comp continuous_subtype_val⟩
  let f : Cube.boundary (Fin (n + 1)) → Z := fun x =>
    if h : tl x ∈ Cube.boundary (Fin n) then γ (⟨tl x, h⟩, x.1 0) else
      if x.1 0 = 0 then a (tl x) else e (tl x)
  have f0 : ∀ x, x.1 0 = 0 → f x = a (tl x) := fun x hx => by
    simp only [f]
    split_ifs with h
    · rw [hx]
      exact h0 ⟨tl x, h⟩
    · rfl
  have f1 : ∀ x, x.1 0 = 1 → f x = e (tl x) := fun x hx => by
    simp only [f]
    split_ifs with h h'
    · rw [hx]
      exact h1 ⟨tl x, h⟩
    · exact absurd (h'.symm.trans hx) zero_ne_one
    · rfl
  have hf : Continuous f := by
    have cx : Continuous fun x : Cube.boundary (Fin (n + 1)) => x.1 0 :=
      (continuous_apply 0).comp continuous_subtype_val
    have c2 : ContinuousOn f {x | tl x ∈ Cube.boundary (Fin n)} := by
      refine continuousOn_iff_continuous_domRestrict.2 ?_
      have : Set.domRestrict {x | tl x ∈ Cube.boundary (Fin n)} f =
          fun x => γ (⟨tl x.1, x.2⟩, x.1.1 0) := funext fun x => dif_pos x.2
      rw [this]
      exact γ.continuous.comp (((tl.continuous.comp continuous_subtype_val).subtype_mk _).prodMk
        (cx.comp continuous_subtype_val))
    have c0 : ContinuousOn f {x | x.1 0 = 0} :=
      (a.continuous.comp tl.continuous).continuousOn.congr f0
    have c1 : ContinuousOn f {x | x.1 0 = 1} :=
      (e.continuous.comp tl.continuous).continuousOn.congr f1
    have k0 := isClosed_eq cx (continuous_const (y := (0 : I)))
    have k1 := isClosed_eq cx (continuous_const (y := (1 : I)))
    refine continuousOn_univ.1 (((c0.union_of_isClosed c1 k0 k1).union_of_isClosed c2 (k0.union k1)
      ((isClosed_boundary n).preimage tl.continuous)).mono fun x _ => ?_)
    exact (mem_boundary_succ_iff x.1).1 x.2
  obtain ⟨L, hL⟩ := exists_extension hZ (n + 1) ⟨f, hf⟩
  refine ⟨L.comp ⟨fun q => cubeCons q.2 q.1, (continuous_cubeCons n).comp continuous_swap⟩,
    fun c => ?_, fun c => ?_, fun b t => ?_⟩
  · exact (hL ⟨cubeCons 0 c, (mem_boundary_succ_iff _).2 (Or.inl (Or.inl rfl))⟩).trans (f0 _ rfl)
  · exact (hL ⟨cubeCons 1 c, (mem_boundary_succ_iff _).2 (Or.inl (Or.inr rfl))⟩).trans (f1 _ rfl)
  · exact (hL ⟨cubeCons t b, (mem_boundary_succ_iff _).2 (Or.inr b.2)⟩).trans (dif_pos b.2)

open NFoldSimplicialObject

variable {m : ℕ} (X : NFoldSimplicialObject (m + 1) DeltaGenerated.{u})
  (x y : X.obj fun _ => op ⦋0⦌)

/-- The edge of a morphism from `x` to `y`, forgetting the two paths in the space of objects. -/
def homEdge : homObject X x y ⟶ level X 1 where
  app k := ObjectProperty.homMk (TopCat.ofHom ((⟨fun p => p.1.2.1, by fun_prop⟩ :
    C(homSpace X x y k, (level X 1).obj k)).comp (DeltaGeneratedSpace.counitMap _)))
  naturality _ _ _ := ObjectProperty.hom_ext _ (TopCat.hom_ext (ContinuousMap.ext fun _ => rfl))

/-- Cubes lift along the Delta-generated replacement of a space if they lift along the space. -/
theorem hasCubeLifts_comp_counitMap {T E : Type u} [TopologicalSpace T] [TopologicalSpace E]
    (p : C(T, E)) (hp : HasCubeLifts p) :
    HasCubeLifts (p.comp (DeltaGeneratedSpace.counitMap T)) := by
  intro n f F hF
  obtain ⟨L, hL, hpL⟩ := hp n ((DeltaGeneratedSpace.counitMap T).comp f) F hF
  exact ⟨DeltaGeneratedSpace.liftMap L, fun b => DeltaGeneratedSpace.counitMap_injective (hL b),
    hpL⟩

/-- **Morphisms are edges.** If the spaces of objects are weakly contractible, the edge of a
morphism determines it up to weak equivalence. -/
theorem homEdge_mem
    (h : ∀ k, DeltaGenerated.weakHomotopyEquivalences (toPoint ((level X 0).obj k))) :
    levelwiseWeakEquivalences m (homEdge X x y) := fun k => by
  refine (h2_sub _ (igen_rlp_of_hasCubeLifts _
    (hasCubeLifts_comp_counitMap (T := homSpace X x y k) _ fun n f F hF => ?_))).1
  have hv : Continuous fun b => (f b).1 := continuous_subtype_val.comp f.continuous
  let d (i : Fin 2) : C((level X 1).obj k, (level X 0).obj k) :=
    (((curryAt 0 X).map (SimplexCategory.δ i).op).app k).hom.hom
  obtain ⟨G, G0, G1, Gb⟩ := exists_paths (h k) n (ContinuousMap.const _ (degen X x k))
    ((d 1).comp F) ⟨fun q => (f q.1).1.1 q.2, by fun_prop⟩ (fun b => (f b).2.1)
    fun b => (f b).2.2.1.trans (congrArg (d 1) (hF b).symm)
  obtain ⟨H, H0, H1, Hb⟩ := exists_paths (h k) n ((d 0).comp F)
    (ContinuousMap.const _ (degen X y k)) ⟨fun q => (f q.1).1.2.2 q.2, by fun_prop⟩
    (fun b => (f b).2.2.2.1.trans (congrArg (d 0) (hF b).symm)) fun b => (f b).2.2.2.2
  exact ⟨⟨fun c => ⟨(G.curry c, F c, H.curry c), G0 c, G1 c, H0 c, H1 c⟩, by fun_prop⟩,
    fun b => Subtype.ext (Prod.ext (ContinuousMap.ext fun t => Gb b t)
      (Prod.ext (hF b) (ContinuousMap.ext fun t => Hb b t))), rfl⟩

end ComplementaryLemmas.LoopObject
