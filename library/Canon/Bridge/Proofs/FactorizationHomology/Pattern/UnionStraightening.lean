/-
Tame paths of morphisms between surfaces of planes.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Configurations.PlaneHoms
import Canon.Bridge.Proofs.FactorizationHomology.Configurations.RoundStraightening
import Canon.Bridge.Proofs.FactorizationHomology.Pattern.PlanesUnion

/-!
# Tame paths between surfaces of planes

Every morphism of a surface of planes to another is an embedding of planes.  A path of them is
tame when it comes from a tame family of embeddings of planes; along such paths every morphism is
straightened to a configuration of round discs, so the configurations inside `n` planes are a round
model of the surface of `n` planes with a straightening.

## Main definitions

* `FactorizationHomology.Bridge.IsTameUnionPath`: the tame paths.

## Main results

* `FactorizationHomology.Bridge.exists_eq_unionHom`: morphisms are embeddings of planes.
* `FactorizationHomology.Bridge.straightening_self`: the straightening.
-/

open Set CategoryTheory Topology
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

universe u

open Disk2Op

variable {q s r : ℕ}

theorem injective_unionHom : Function.Injective (unionHom.{u} : PlanesEmbedding s r → _) := by
  intro f f' h
  have hi : ∀ i, f.index i = f'.index i ∧
      Surface.planeHom.{u} (f.map i) (f.smooth i) (f.injective_map i) (f.det_pos i) =
        Surface.planeHom (f'.map i) (f'.smooth i) (f'.injective_map i) (f'.det_pos i) := fun i => by
    have e : Surface.planeHom.{u} (f.map i) (f.smooth i) (f.injective_map i) (f.det_pos i) ≫
          unionIncl r (f.index i) =
        Surface.planeHom (f'.map i) (f'.smooth i) (f'.injective_map i) (f'.det_pos i) ≫
          unionIncl r (f'.index i) :=
      (unionIncl_comp_unionGlue ((unionSelf r).precomp f) i).symm.trans
        ((congrArg (unionIncl s i ≫ ·) h).trans
          (unionIncl_comp_unionGlue ((unionSelf r).precomp f') i))
    have hidx : f.index i = f'.index i := by
      have h0 := congrArg (fun φ : Surface.plane.{u} false ⟶ planesUnion.{u} r =>
        Surface.Hom.toContinuousMap φ (ModelDisk.ofPlane 0)) e
      simp only [Surface.Hom.toContinuousMap_comp] at h0
      exact (isCover_unionIncl r).eq_of_eq h0
    refine ⟨hidx, ?_⟩
    rw [hidx] at e
    refine Subtype.ext (ContinuousMap.ext fun x =>
      Surface.Hom.injective (unionIncl.{u} r (f'.index i)) ?_)
    have hx := congrArg (fun φ : Surface.plane.{u} false ⟶ planesUnion.{u} r =>
      Surface.Hom.toContinuousMap φ x) e
    simp only [Surface.Hom.toContinuousMap_comp] at hx
    exact hx
  refine PlanesEmbedding.ext' (funext fun i => (hi i).1) (funext fun i => funext fun p => ?_)
  have h' := congrArg (fun φ => ModelDisk.toPlane
    (Surface.Hom.toContinuousMap φ (ModelDisk.ofPlane.{u} p))) (hi i).2
  exact h'

/-- A plane inside a surface of planes lies in one of them. -/
theorem exists_planeHom_comp (g : Surface.plane.{u} false ⟶ planesUnion.{u} r) :
    ∃ (j : Fin r) (b : Surface.plane.{u} false ⟶ Surface.plane.{u} false),
      b ≫ unionIncl r j = g := by
  obtain ⟨j, p, hp⟩ := (isCover_unionIncl r).exists_eq
    (Surface.Hom.toContinuousMap g (ModelDisk.ofPlane 0))
  have hopen : ∀ k, IsOpen (range (Surface.Hom.toContinuousMap (unionIncl.{u} r k))) := fun k =>
    (Surface.Hom.isOpenEmbedding _).isOpen_range
  have hclosed : IsClosed (range (Surface.Hom.toContinuousMap (unionIncl.{u} r j))) := by
    refine ⟨?_⟩
    convert isOpen_biUnion fun k (_ : k ∈ ({j}ᶜ : Set (Fin r))) => hopen k using 1
    ext x
    simp only [mem_compl_iff, mem_iUnion, mem_singleton_iff, exists_prop]
    refine ⟨fun hx => ?_, fun ⟨k, hk, hx⟩ hx' =>
      ((isCover_unionIncl r).disjoint hk).ne_of_mem hx hx' rfl⟩
    obtain ⟨k, z, rfl⟩ := (isCover_unionIncl r).exists_eq x
    exact ⟨k, fun e => hx (e ▸ mem_range_self z), mem_range_self z⟩
  have hconn : IsPreconnected (range fun v : EuclideanSpace ℝ (Fin 2) =>
      Surface.Hom.toContinuousMap g (ModelDisk.ofPlane v)) :=
    isPreconnected_range ((Surface.Hom.toContinuousMap g).continuous.comp
      ModelDisk.continuous_ofPlane)
  have hsub : range (Surface.Hom.toContinuousMap g) ⊆
      range (Surface.Hom.toContinuousMap (unionIncl.{u} r j)) := by
    rintro _ ⟨x, rfl⟩
    exact hconn.subset_isClopen ⟨hclosed, hopen j⟩ ⟨_, ⟨0, rfl⟩, p, hp⟩
      ⟨ModelDisk.toPlane x, congrArg _ (ModelDisk.ofPlane_toPlane x)⟩
  exact ⟨j, Surface.exists_comp_eq_of_range_subset _ _ hsub⟩

/-- A morphism of surfaces of planes is an embedding of planes. -/
theorem exists_eq_unionHom (a : planesUnion.{u} s ⟶ planesUnion.{u} r) :
    ∃ f : PlanesEmbedding s r, unionHom f = a := by
  choose j b hb using fun i => exists_planeHom_comp ((unionPlanes a).1 i)
  refine ⟨⟨j, fun i => planeRealMap (b i), fun i => contDiff_planeRealMap (b i),
    fun i => injective_planeRealMap (b i), fun i => det_fderiv_planeRealMap (b i),
    fun i i' hi e p q h => ?_⟩, unionPlanesHomeomorph.injective ?_⟩
  · refine ((unionPlanes a).2 hi.ne).ne_of_mem (mem_range_self (ModelDisk.ofPlane p))
      (mem_range_self (ModelDisk.ofPlane q)) ?_
    have hv : ∀ k v, Surface.Hom.toContinuousMap ((unionPlanes a).1 k) (ModelDisk.ofPlane v) =
        Surface.Hom.toContinuousMap (unionIncl.{u} r (j k))
          (ModelDisk.ofPlane (planeRealMap (b k) v)) := fun k v => by
      rw [← hb k, Surface.Hom.toContinuousMap_comp]
      exact congrArg (Surface.Hom.toContinuousMap (unionIncl.{u} r (j k)))
        (congrFun (planeMap_planeRealMap (b k)) (ModelDisk.ofPlane v)).symm
    exact (hv i p).trans ((congrArg (fun v => Surface.Hom.toContinuousMap (unionIncl.{u} r (j i))
      (ModelDisk.ofPlane v)) h).trans ((congrArg (fun k => Surface.Hom.toContinuousMap
        (unionIncl.{u} r k) (ModelDisk.ofPlane (planeRealMap (b i') q))) e).trans (hv i' q).symm))
  · refine (unionPlanes_glue _).trans (Subtype.ext (funext fun i => ?_))
    exact (congrArg (· ≫ unionIncl r (j i)) (planeHom_planeRealMap (b i))).trans (hb i)

variable {T : Type*} [TopologicalSpace T]

theorem continuous_unionHom_of_isTame {H : T → PlanesEmbedding s r} (hH : IsTame H) :
    Continuous fun t => unionHom.{u} (H t) := by
  rcases isEmpty_or_nonempty T with hT | ⟨⟨t₀⟩⟩
  · exact continuous_of_const fun t => isEmptyElim t
  · exact unionPlanesHomeomorph.symm.continuous.comp ((unionSelf r).continuous_precomp H
      (H t₀).index (fun t => funext (hH.index_eq t t₀)) (continuous_planesMap hH))

/-- A path of morphisms of surfaces of planes which comes from a tame family. -/
def IsTameUnionPath {a b : planesUnion.{u} s ⟶ planesUnion.{u} r} (α : Path a b) : Prop :=
  ∃ H : I → PlanesEmbedding s r, IsTame H ∧ ∀ t, α t = unionHom (H t)

theorem isTameUnionPath_refl (a : planesUnion.{u} s ⟶ planesUnion.{u} r) :
    IsTameUnionPath (Path.refl a) := by
  obtain ⟨f, rfl⟩ := exists_eq_unionHom a
  exact ⟨_, isTame_const f, fun _ => rfl⟩

theorem IsTameUnionPath.symm {a b : planesUnion.{u} s ⟶ planesUnion.{u} r} {α : Path a b}
    (h : IsTameUnionPath α) : IsTameUnionPath α.symm :=
  let ⟨H, hH, e⟩ := h
  ⟨fun t => H (σ t), hH.comp_right unitInterval.continuous_symm, fun t => e (σ t)⟩

theorem IsTameUnionPath.trans {a b c : planesUnion.{u} s ⟶ planesUnion.{u} r} {α : Path a b}
    {β : Path b c} (h : IsTameUnionPath α) (h' : IsTameUnionPath β) :
    IsTameUnionPath (α.trans β) := by
  obtain ⟨H, hH, e⟩ := h
  obtain ⟨K, hK, e'⟩ := h'
  refine ⟨transFamily H K, IsTame.trans hH hK (injective_unionHom.{u}
    ((e 1).symm.trans (α.target.trans (β.source.symm.trans (e' 0))))), fun t => ?_⟩
  rw [Path.trans_apply, transFamily]
  split_ifs <;> simp only [e, e'] <;>
    exact congrArg unionHom (congrArg _ (Subtype.ext (by rw [projIcc_of_mem])))

theorem IsTameUnionPath.comp_unionHom {a b : planesUnion.{u} s ⟶ planesUnion.{u} r}
    {α : Path a b} (h : IsTameUnionPath α) (f : planesUnion.{u} r ⟶ planesUnion.{u} q)
    {c d : planesUnion.{u} s ⟶ planesUnion.{u} q} (w : a ≫ f = c) (w' : b ≫ f = d) :
    IsTameUnionPath (pathPostcomp (Surface.continuous_comp.{u} false) α f w w') := by
  obtain ⟨H, hH, e⟩ := h
  obtain ⟨g, rfl⟩ := exists_eq_unionHom f
  exact ⟨_, hH.comp (isTame_const g), fun t =>
    (pathPostcomp_apply _ α _ w w' t).trans ((congrArg (· ≫ _) (e t)).trans (unionHom_comp _ _))⟩

theorem IsTameUnionPath.unionHom_comp {a b : planesUnion.{u} s ⟶ planesUnion.{u} r}
    {α : Path a b} (h : IsTameUnionPath α) (f : planesUnion.{u} q ⟶ planesUnion.{u} s)
    {c d : planesUnion.{u} q ⟶ planesUnion.{u} r} (w : f ≫ a = c) (w' : f ≫ b = d) :
    IsTameUnionPath (pathPrecomp (Surface.continuous_comp.{u} false) f α w w') := by
  obtain ⟨H, hH, e⟩ := h
  obtain ⟨g, rfl⟩ := exists_eq_unionHom f
  exact ⟨_, (isTame_const g).comp hH, fun t => (pathPrecomp_apply _ _ α w w' t).trans
    ((congrArg (_ ≫ ·) (e t)).trans (Bridge.unionHom_comp _ _))⟩

/-- Every morphism of surfaces of planes is joined tamely to a configuration. -/
theorem exists_tame_unionHom (a : planesUnion.{u} s ⟶ planesUnion.{u} r) :
    ∃ (c : Canon.DiscConfiguration s r) (α : Path a (unionModel.hom c)), IsTameUnionPath α := by
  obtain ⟨f, rfl⟩ := exists_eq_unionHom a
  obtain ⟨c, H, hH, h0, h1⟩ := exists_tame_spreadConfig f
  exact ⟨c, ⟨⟨fun t => unionHom (H t), continuous_unionHom_of_isTame hH⟩, congrArg unionHom h0,
    congrArg unionHom h1⟩, H, hH, fun _ => rfl⟩

/-- A tame path between configurations is homotopic to one of configurations. -/
theorem exists_lift_unionHom {c c' : Canon.DiscConfiguration s r}
    (α : Path (unionModel.{u}.hom c) (unionModel.hom c')) (h : IsTameUnionPath α) :
    ∃ δ : Path c c', α.Homotopic (δ.map (unionModel.{u}.hom (s := s) (r := r)).continuous) := by
  obtain ⟨H, hH, e⟩ := h
  exact exists_homotopic_of_isTame unionHom.{u} continuous_unionHom_of_isTame
    (unionModel.{u}.hom (s := s) (r := r)).continuous hH
    (injective_unionHom.{u} ((e 0).symm.trans α.source))
    (injective_unionHom.{u} ((e 1).symm.trans α.target)) α e

/-- The configurations inside `n` planes straighten the maps to the surface of `n` planes. -/
theorem straightening_self (n : ℕ) :
    (RoundModel.self unionModel.{u} n).Straightening (Surface.continuous_comp.{u} false)
      (fun _ _ _ α => IsTameUnionPath α) (fun _ _ _ _ α => IsTameUnionPath α) where
  refl := isTameUnionPath_refl
  symm h := h.symm
  trans h h' := h.trans h'
  precomp a _ _ _ _ _ w w' h := h.unionHom_comp a w w'
  postcomp f _ _ w w' h := h.comp_unionHom f w w'
  exists_tame := exists_tame_unionHom
  exists_tamePlanes := exists_tame_unionHom
  exists_lift := exists_lift_unionHom

end FactorizationHomology.Bridge

end
