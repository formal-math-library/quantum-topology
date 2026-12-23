/-
The planes of a union of smooth discs and its components.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.SmoothDiscs
import Canon.Lemmas.FactorizationHomology.PlaneProduct
import Canon.Lemmas.FactorizationHomology.SurfaceExcision.DisjointCover
import Canon.Lemmas.FactorizationHomology.SurfaceUnion
import Canon.Lemmas.InfinityCat.OperadicNerveSingle
import Canon.Lemmas.InfinityCat.OperadicNerveUnion
import Canon.Other.Proofs.FactorizationHomology.Rep

/-!
# The planes and the components of unions of smooth discs

Planes that cover a surface disjointly exhibit it as their disjoint union: the morphism from
their family to the one-member family of the surface is coCartesian.  A morphism of such
surfaces is covered by a unique morphism of families of planes.  For a union of smooth discs the
planes are its components, and the index of the morphism over an inclusion is the map of
components.

## Main results

* `DiskCover.index`, `DiskCover.familyHom`: the morphism of families of planes over a morphism;
  `DiskCover.familyHom_id`, `DiskCover.familyHom_comp`.
* `DiskCover.isDisjointUnion`, `DiskCover.unionHom`,
  `DiskCover.isCoCartesianEdge_unionHom`: the operation given by a cover.
* `SmoothDiscs.componentEquiv`, `SmoothDiscs.componentsMap_componentEquiv`: the planes of a
  union of smooth discs are its components, compatibly with inclusions.
-/

universe u w

open CategoryTheory Set TopologicalSpace Simplicial Opposite
open InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open Surface

namespace DiskCover

variable {D D' D'' : Surface.{u} false} (c : DiskCover D) (c' : DiskCover D')
  (c'' : DiskCover D'')

theorem isClopen_range (a : Fin c.card) : IsClopen (range (Hom.toContinuousMap (c.emb a))) :=
  ⟨c.isClosed_range a, (Hom.isOpenEmbedding _).isOpen_range⟩

/-- The image of a plane under a continuous map is preconnected. -/
theorem isPreconnected_range_comp {X : Type*} [TopologicalSpace X]
    {g : Surface.plane.{u} false → X} (hg : Continuous g) : IsPreconnected (range g) := by
  have h : range g = range (g ∘ ModelDisk.ofPlane) := by
    refine Subset.antisymm ?_ (range_comp_subset_range _ _)
    rintro _ ⟨p, rfl⟩
    exact ⟨ModelDisk.toPlane p, congrArg g (ModelDisk.ofPlane_toPlane p)⟩
  rw [h]
  exact isPreconnected_range (hg.comp ModelDisk.continuous_ofPlane)

theorem exists_range_subset (f : D ⟶ D') (a : Fin c.card) :
    ∃ b, range (Hom.toContinuousMap (c.emb a ≫ f)) ⊆
      range (Hom.toContinuousMap (c'.emb b)) := by
  obtain ⟨b, q, hq⟩ :=
    c'.exists_eq (Hom.toContinuousMap (c.emb a ≫ f) (ModelDisk.ofPlane 0))
  exact ⟨b, (isPreconnected_range_comp (Hom.toContinuousMap (c.emb a ≫ f)).continuous
    ).subset_isClopen (c'.isClopen_range b) ⟨_, mem_range_self _, q, hq⟩⟩

/-- The member of `c'` into which a morphism sends a member of `c`. -/
def index (f : D ⟶ D') (a : Fin c.card) : Fin c'.card :=
  (c.exists_range_subset c' f a).choose

theorem range_subset_index (f : D ⟶ D') (a : Fin c.card) :
    range (Hom.toContinuousMap (c.emb a ≫ f)) ⊆
      range (Hom.toContinuousMap (c'.emb (c.index c' f a))) :=
  (c.exists_range_subset c' f a).choose_spec

theorem index_eq_of_apply_eq (f : D ⟶ D') {a : Fin c.card} {b : Fin c'.card}
    {p q : Surface.plane.{u} false}
    (h : Hom.toContinuousMap (c'.emb b) q = Hom.toContinuousMap (c.emb a ≫ f) p) :
    c.index c' f a = b := by
  obtain ⟨q', hq'⟩ := c.range_subset_index c' f a (mem_range_self p)
  exact (c'.eq_of_eq (hq'.trans h.symm)).1

/-- The map of planes over a morphism, at a member. -/
def component (f : D ⟶ D') (a : Fin c.card) :
    Surface.plane.{u} false ⟶ Surface.plane.{u} false :=
  (Surface.exists_comp_eq_of_range_subset _ _ (c.range_subset_index c' f a)).choose

theorem component_comp (f : D ⟶ D') (a : Fin c.card) :
    c.component c' f a ≫ c'.emb (c.index c' f a) = c.emb a ≫ f :=
  (Surface.exists_comp_eq_of_range_subset _ _ (c.range_subset_index c' f a)).choose_spec

theorem component_eq (f : D ⟶ D') {a : Fin c.card} {b : Fin c'.card}
    {j : Surface.plane.{u} false ⟶ Surface.plane.{u} false}
    (h : j ≫ c'.emb b = c.emb a ≫ f) : c.component c' f a = j := by
  have hab : c.index c' f a = b := c.index_eq_of_apply_eq c' f
    (q := Hom.toContinuousMap j (ModelDisk.ofPlane 0))
    (congrArg (fun g => Hom.toContinuousMap g (ModelDisk.ofPlane 0)) h)
  subst hab
  have := mono_hom (c'.emb (c.index c' f a))
  rw [← cancel_mono (c'.emb (c.index c' f a)), h, c.component_comp]

theorem index_id : c.index c (𝟙 D) = id :=
  funext fun a => c.index_eq_of_apply_eq c (𝟙 D) (p := ModelDisk.ofPlane 0)
    (q := ModelDisk.ofPlane 0) (by rw [Category.comp_id]; rfl)

theorem component_id (a : Fin c.card) : c.component c (𝟙 D) a = 𝟙 _ :=
  c.component_eq c (𝟙 D) (b := a) (by rw [Category.id_comp, Category.comp_id])

theorem component_comp_component (f : D ⟶ D') (g : D' ⟶ D'') (a : Fin c.card) :
    (c.component c' f a ≫ c'.component c'' g (c.index c' f a)) ≫
        c''.emb (c'.index c'' g (c.index c' f a)) = c.emb a ≫ f ≫ g := by
  rw [Category.assoc, component_comp, ← Category.assoc, component_comp, Category.assoc]

theorem index_comp (f : D ⟶ D') (g : D' ⟶ D'') :
    c.index c'' (f ≫ g) = c'.index c'' g ∘ c.index c' f :=
  funext fun a => c.index_eq_of_apply_eq c'' (f ≫ g) (p := ModelDisk.ofPlane 0)
    (q := Hom.toContinuousMap (c.component c' f a ≫ c'.component c'' g (c.index c' f a))
      (ModelDisk.ofPlane 0))
    (congrArg (fun k => Hom.toContinuousMap k (ModelDisk.ofPlane 0))
      (c.component_comp_component c' c'' f g a))

theorem component_comp_eq (f : D ⟶ D') (g : D' ⟶ D'') (a : Fin c.card) :
    c.component c'' (f ≫ g) a = c.component c' f a ≫ c'.component c'' g (c.index c' f a) :=
  c.component_eq c'' (f ≫ g) (c.component_comp_component c' c'' f g a)

theorem disjoint_range_component (f : D ⟶ D') {a a' : Fin c.card} (ha : a ≠ a')
    (h : c.index c' f a = c.index c' f a') :
    Disjoint (range ((Surface.forget false).map (c.component c' f a)))
      (range ((Surface.forget false).map (c.component c' f a'))) := by
  have key : ∀ p q : Surface.plane.{u} false, Hom.toContinuousMap (c.component c' f a') q ≠
      Hom.toContinuousMap (c.component c' f a) p := fun p q hpq => by
    have hp : Hom.toContinuousMap (c'.emb (c.index c' f a))
        (Hom.toContinuousMap (c.component c' f a) p) =
          Hom.toContinuousMap f (Hom.toContinuousMap (c.emb a) p) :=
      congrArg (fun k => Hom.toContinuousMap k p) (c.component_comp c' f a)
    have hq : Hom.toContinuousMap (c'.emb (c.index c' f a'))
        (Hom.toContinuousMap (c.component c' f a') q) =
          Hom.toContinuousMap f (Hom.toContinuousMap (c.emb a') q) :=
      congrArg (fun k => Hom.toContinuousMap k q) (c.component_comp c' f a')
    rw [← h, hpq, hp] at hq
    exact ha (c.eq_of_eq (Hom.injective f hq)).1
  exact disjoint_left.2 fun _ ⟨p, hp⟩ ⟨q, hq⟩ => key p q (hq.trans hp.symm)

/-- The morphism of families of planes over a morphism of surfaces covered by planes. -/
def familyHom (f : D ⟶ D') : Disk2Op.planes.{u} c.card ⟶ Disk2Op.planes c'.card :=
  Fam.Hom.ofCopies (c.index c' f) (c.component c' f) (fun _ => injective_forget_map _)
    fun _ _ ha h => c.disjoint_range_component c' f ha h

theorem familyHom_id : c.familyHom c (𝟙 D) = 𝟙 _ :=
  (Fam.Hom.ofCopies_congr c.index_id (funext c.component_id) _ _
    (fun _ => injective_forget_map _) fun _ _ h h' => absurd h' h).trans
    (Fam.Hom.ofCopies_id _ _)

theorem familyHom_comp (f : D ⟶ D') (g : D' ⟶ D'') :
    c.familyHom c' f ≫ c'.familyHom c'' g = c.familyHom c'' (f ≫ g) := by
  refine (Fam.Hom.ofCopies_comp _ _ _ _ _ _ _ _ (fun _ => injective_forget_map _) ?_).trans
    (Fam.Hom.ofCopies_congr (c.index_comp c' c'' f g).symm
      (funext fun a => (c.component_comp_eq c' c'' f g a).symm) _ _ _ _)
  intro a a' ha h
  rw [← c.component_comp_eq c' c'', ← c.component_comp_eq c' c'']
  refine c.disjoint_range_component c'' (f ≫ g) ha ?_
  rw [c.index_comp c' c'']
  exact h

/-- A surface covered disjointly by planes is a disjoint union of them. -/
theorem isDisjointUnion :
    IsDisjointUnion (Surface.forget.{u} false) (fun _ : Fin c.card => Surface.plane.{u} false) D
      c.emb :=
  Surface.isDisjointUnion_of_cover c.emb c.disjoint c.cover

/-- The morphism from the family of planes of a cover to the one-member family of the surface. -/
def unionHom : Disk2Op.planes.{u} c.card ⟶
    Fam.singleObj (Surface.forget.{u} false) (Surface.continuous_comp.{u} false) D :=
  Fam.Hom.ofCopies (fun _ => (0 : Fin 1)) c.emb (fun _ => injective_forget_map _)
    fun _ _ ha _ => c.disjoint ha

theorem isCoCartesianEdge_unionHom :
    IsCoCartesianEdge (proj (Surface.forget.{u} false) (Surface.continuous_comp.{u} false))
      (edge c.unionHom) := by
  refine isCoCartesianEdge_edge_of_forall_isDisjointUnion _ fun j inc hinc => ?_
  obtain rfl : j = 0 := Subsingleton.elim _ _
  obtain rfl : inc = fun i => c.emb i.1 := funext fun i =>
    (eq_of_heq (Sigma.mk.inj (Sum.inr.inj (hinc i))).2).symm
  obtain ⟨hinj, hdisj, hcover, hemb, hdesc⟩ := c.isDisjointUnion
  refine ⟨fun i => hinj i.1, fun i i' h => hdisj fun hi => h (Subtype.ext hi), ?_, fun Z => ?_,
    fun Z f hf hff => ?_⟩
  · refine eq_univ_of_forall fun x => ?_
    obtain ⟨a, ha⟩ := mem_iUnion.1 (hcover ▸ mem_univ x)
    exact mem_iUnion.2 ⟨⟨a, rfl⟩, ha⟩
  · refine Topology.IsEmbedding.of_comp (continuous_pi fun i =>
      InfinityCat.continuous_precomp (Surface.continuous_comp.{u} false) _ Z)
      (continuous_pi fun a => continuous_apply _ : Continuous fun
        (F : {i : Fin c.card // Fam.Hom.index c.unionHom i = some 0} →
          (Surface.plane.{u} false ⟶ Z)) (a : Fin c.card) => F ⟨a, rfl⟩) ?_
    exact hemb Z
  · obtain ⟨k, hk⟩ := hdesc Z (fun a => f ⟨a, rfl⟩) (fun a => hf ⟨a, rfl⟩)
      fun a a' h => hff fun hi => h (congrArg Subtype.val hi)
    exact ⟨k, fun i => hk i.1⟩

/-- The edge of `unionHom` lies in the ∞-category of disks. -/
theorem edge_unionHom_mem (hD : D.IsDiskUnion false) :
    edge c.unionHom ∈ (Disk2Op.{u} false false).obj (op ⦋1⦌) := by
  intro v i
  rcases family_map_edge c.unionHom v with h | h
  · exact Disk2Op.mem_of_family_eq h i
  · have key : ∀ F, F = Fam.singleObj (Surface.forget.{u} false)
        (Surface.continuous_comp.{u} false) D → ∀ i, Surface.IsDiskUnion false (F.2 i) := by
      rintro F rfl i
      exact hD
    exact key _ h i

theorem isCoCartesianEdge_unionHom_disk (hD : D.IsDiskUnion false) :
    IsCoCartesianEdge ((Disk2Op.{u} false false).ι ≫ (Mfld2Op.{u} false).2)
      ⟨edge c.unionHom, c.edge_unionHom_mem hD⟩ :=
  isCoCartesianEdge_fullSubcomplex_ι_comp _ _ _ c.isCoCartesianEdge_unionHom

end DiskCover

namespace SmoothDiscs

variable {M : Surface.{u} false} {M₀ : Type w} [TopologicalSpace M₀] {e : M ≃ₜ M₀}
  {U V W : SmoothDiscs e}

variable (U) in
/-- The surface of a union of smooth discs is the union itself. -/
def toCopy : ((smoothDiscsRepresentatives e).obj U).1 ≃ₜ (U.1.toOpens : Set M₀) :=
  e.subtype fun _ => Iff.rfl

variable (c : DiskCover ((smoothDiscsRepresentatives e).obj U).1)
  (c' : DiskCover ((smoothDiscsRepresentatives e).obj V).1)
  (c'' : DiskCover ((smoothDiscsRepresentatives e).obj W).1)

/-- The component of a point of a member. -/
theorem mk_toCopy_emb (a : Fin c.card) (p q : Surface.plane.{u} false) :
    ConnectedComponents.mk (toCopy U (Hom.toContinuousMap (c.emb a) p)) =
      ConnectedComponents.mk (toCopy U (Hom.toContinuousMap (c.emb a) q)) :=
  ConnectedComponents.coe_eq_coe'.2 ((DiskCover.isPreconnected_range_comp
    ((toCopy U).continuous.comp
      (Hom.toContinuousMap (c.emb a)).continuous)).subset_connectedComponent
      (mem_range_self q) (mem_range_self p))

theorem bijective_mk_toCopy_emb : Function.Bijective fun a : Fin c.card =>
    (ConnectedComponents.mk (toCopy U (Hom.toContinuousMap (c.emb a) (ModelDisk.ofPlane 0))) :
      U.1.components) := by
  refine ⟨fun a b h => ?_, fun x => ?_⟩
  · obtain ⟨q, hq⟩ := ((c.isClopen_range b).preimage
      (toCopy U).symm.continuous).connectedComponent_subset
      ⟨ModelDisk.ofPlane 0, ((toCopy U).symm_apply_apply _).symm⟩
      (ConnectedComponents.coe_eq_coe'.1 h)
    exact (c.eq_of_eq (hq.trans ((toCopy U).symm_apply_apply _))).1.symm
  · obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe x
    obtain ⟨a, p, hp⟩ := c.exists_eq ((toCopy U).symm y)
    refine ⟨a, (mk_toCopy_emb c a _ p).trans ?_⟩
    rw [hp, (toCopy U).apply_symm_apply]

/-- The planes of a cover of a union of smooth discs are its components. -/
def componentEquiv : Fin c.card ≃ U.1.components :=
  Equiv.ofBijective _ (bijective_mk_toCopy_emb c)

theorem componentEquiv_apply (a : Fin c.card) (p : Surface.plane.{u} false) :
    componentEquiv c a = ConnectedComponents.mk (toCopy U (Hom.toContinuousMap (c.emb a) p)) :=
  mk_toCopy_emb c a _ p

/-- The member of `c'` into which a member of `c` goes, as a map of components. -/
theorem componentsMap_componentEquiv (h : U ≤ V) :
    Canon.DiscOpens.componentsMap h ∘ componentEquiv c =
      componentEquiv c' ∘ c.index c' (SmoothDiscs.hom e h) := by
  funext a
  simp only [Function.comp_apply]
  rw [componentEquiv_apply c a (ModelDisk.ofPlane 0),
    componentEquiv_apply c' _ (Hom.toContinuousMap (c.component c' (SmoothDiscs.hom e h) a)
      (ModelDisk.ofPlane 0))]
  refine (Canon.DiscOpens.componentsMap_mk h _).trans (congrArg ConnectedComponents.mk ?_)
  refine Subtype.ext (Eq.trans ?_ (congrArg (fun k => (toCopy V (Hom.toContinuousMap k
    (ModelDisk.ofPlane 0))).1) (c.component_comp c' (SmoothDiscs.hom e h) a)).symm)
  rfl

end SmoothDiscs

end FactorizationHomology.Bridge

end
