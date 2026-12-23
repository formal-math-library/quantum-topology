/-
Forgetting how a cobordism lies in the cylinder, modulo the local relations.
-/
import Canon.Lemmas.BarNatan.Cob3Relations
import Canon.Lemmas.BarNatan.DiskCob3.Retract
import Canon.Lemmas.BarNatan.DiskCob3.Underlying
import Canon.Lemmas.BarNatan.DiskCob3l.Lift
import Canon.Lemmas.BarNatan.Reading.ClosedComponent
import Canon.Lemmas.BarNatan.Tube.FourTubes
import Canon.Lemmas.BarNatan.Tube.Genus

/-!
# Forgetting the embedding of a cobordism, modulo the local relations

The functor that takes an embedded cobordism to its underlying abstract cobordism respects the local
relations `S`, `T` and `4Tu`.  So it induces a functor from the category of embedded cobordisms
modulo the local relations to the category of abstract cobordisms modulo the local relations.

## Main definitions and results

* `BarNatan.DiskCob3l.forget k`: the functor.
* `BarNatan.DiskCob3l.forget_map_homMk`: its values.
* `BarNatan.DiskCob3l.forget_map_comp_forgetObjIso_hom`: its values in terms of any types of the
  smoothings.
-/

open CategoryTheory Set Metric Topology FurtherNotions AlgebraicTopology

noncomputable section

namespace BarNatan

open CylinderCobordism (solidCylinder)
open Underlying (component component_mem_pieces subset_component)

variable {k : ℕ}

/-- The functor that takes an abstract cobordism to its class modulo the local relations. -/
def Cob3l.proj (k : ℕ) : Cob3 k ⥤ Cob3l k :=
  Free.embedding ℤ (Cob3 k) ⋙ Cob3l.quotient k

namespace DiskCob3

variable {S S' : Smoothing (circlePoints k)} {C C' : Set (ℂ × ℝ)}

/-- The underlying abstract cobordism of an embedded cobordism, between the types of its ends. -/
abbrev abstract (hC : IsCobordism S S' C) : Cobordism S.type S'.type :=
  underlying (isReading_type S) (isReading_type S') hC

/-- A cobordism with one more closed component. -/
theorem abstract_eq_addClosed (hC : IsCobordism S S' C) (hC' : IsCobordism S S' C') (h : C' ⊆ C)
    {M : Type} [TopologicalSpace M] [CompactSpace M] [ConnectedSpace M] (f : ↥(C \ C') ≃ₜ M) {g : ℕ}
    (hg : eulerCharacteristic M = 2 - 2 * (g : ℤ)) :
    abstract hC = (abstract hC').addClosed g := by
  have := f.symm.compactSpace
  have := f.symm.surjective.connectedSpace f.symm.continuous
  refine (isUnderlying_underlying _ _ hC).unique
    ((isUnderlying_underlying (isReading_type S) (isReading_type S') hC').addClosed
      (isReading_type S) (isReading_type S') hC.isSurface hC'.isSurface h
      (isConnected_iff_connectedSpace.2 this) (isCompact_iff_compactSpace.2 ‹_›).isClosed ?_)
  rwa [eulerCharacteristic_eq_of_homeomorph f]

/-- The relation `S`. -/
theorem homMk_abstract_eq_zero (hC : IsCobordism S S' C) (hC' : IsCobordism S S' C') (h : C' ⊆ C)
    (f : ↥(C \ C') ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Cob3l.homMk (abstract hC) = 0 := by
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    Subtype.connectedSpace (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  have h1 := ((isHomologyFinite_of_contractibleSpace (X := PUnit.{1})).prod_sphere 2).2
  rw [Geometry.SimplicialComplex.eulerCharacteristic_eq_one_of_contractibleSpace PUnit.{1},
    eulerCharacteristic_eq_of_homeomorph (Homeomorph.punitProd _)] at h1
  rw [abstract_eq_addClosed hC hC' h f (g := 0) (by simpa using h1), Cob3l.homMk_addClosed_zero]

/-- The relation `T`. -/
theorem homMk_abstract_eq_two_nsmul (hC : IsCobordism S S' C) (hC' : IsCobordism S S' C')
    (h : C' ⊆ C) (f : ↥(C \ C') ≃ₜ Circle × Circle) :
    Cob3l.homMk (abstract hC) = 2 • Cob3l.homMk (abstract hC') := by
  have h1 := (isHomologyFinite_sphere 1).of_homotopyEquiv
    Circle.homeomorphEuclideanSphere.toHomotopyEquiv
  rw [abstract_eq_addClosed hC hC' h f (g := 1)
    (by simpa using (Manifold.eulerCharacteristic_circle_prod_eq_zero h1).2),
    Cob3l.homMk_addClosed_one, two_nsmul]

/-- **The four surfaces of `4Tu` are one surface with tubes.**  A surface in the cylinder that meets
a ball in four discs is, once the discs are cut out, an abstract cobordism `D` from its bottom
together with four further loops; and the abstract cobordisms of the four surfaces that the relation
`4Tu` puts in its place are `D` with a tube on two of the loops and a disk on each of the others. -/
theorem exists_abstract_eq_tube_comp (hC : IsCobordism S S' C) {e : ℂ × ℝ → ℂ × ℝ}
    (he : IsOpenEmbedding e) (hball : e '' closedBall 0 4 ⊆ interior solidCylinder)
    (hdiscs : C ∩ e '' closedBall 0 4 = e '' (closedBall 0 4 ∩ frontier blocks))
    (h₁₂ : IsCobordism S S' (replaceInBall e (blocks ∪ box₁₂) C))
    (h₃₄ : IsCobordism S S' (replaceInBall e (blocks ∪ box₃₄) C))
    (h₁₃ : IsCobordism S S' (replaceInBall e (blocks ∪ box₁₃) C))
    (h₂₄ : IsCobordism S S' (replaceInBall e (blocks ∪ box₂₄) C)) :
    ∃ D : Cobordism (S.type.addLoops 4) S'.type,
      abstract h₁₂ = (Cobordism.tube S.type 0 1).comp D ∧
      abstract h₃₄ = (Cobordism.tube S.type 2 3).comp D ∧
      abstract h₁₃ = (Cobordism.tube S.type 0 2).comp D ∧
      abstract h₂₄ = (Cobordism.tube S.type 1 3).comp D := by
  classical
  have hS := isReading_type S
  have hS' := isReading_type S'
  have hX := isUnderlying_underlying hS hS' hC
  have := hC.isSurface.locallyConnectedSpace
  set P := (finite_pieces hC.isCompact).toFinset
  have hP : (P : Set (Set (ℂ × ℝ))) = pieces C := Finite.coe_toFinset _
  have hD : ∀ i, e '' disc i ⊆ C := fun i =>
    (image_mono (disc_subset i)).trans (hdiscs.symm.subset.trans inter_subset_left)
  let t : Fin 4 → Set (ℂ × ℝ) := fun i => component C (e '' disc i)
  have ht : ∀ i, t i ∈ P := fun i => Finset.mem_coe.1 (hP ▸ component_mem_pieces
    ((isConnected_disc i).image e he.continuous.continuousOn) (hD i))
  have hf := fun i => (hX.rel_iff _ _).1 ((abstract hC).rel_pair i)
  have hf' := fun i => (hX.rel_iff _ _).1 ((abstract hC).rel_pair' i)
  have key := fun {C' φ} (hC' : IsCobordism S S' C') (h : IsTube φ C C')
      (hφ : φ '' solidCylinder ⊆ e '' closedBall 0 4) {i j : Fin 4}
      (h0 : φ '' (closedBall 0 1 ×ˢ {0}) ⊆ e '' disc i)
      (h1 : φ '' (closedBall 0 1 ×ˢ {1}) ⊆ e '' disc j) =>
    h.exists_eq_ofComponents (hφ.trans (hball.trans_eq interior_solidCylinder)) hS hS' hC.isSurface
      hC'.isSurface (fun P hP _ => hC.isNbhdRetract S.finite hP)
      (fun P hP _ => hC'.isNbhdRetract S.finite hP) hP (ht i) (ht j)
      (h0.trans (subset_component (hD i))) (h1.trans (subset_component (hD j)))
      (isUnderlying_underlying hS hS' hC') hf hf'
  obtain ⟨φ, hφ, hφe, h0, h1⟩ := exists_isTube₁₂ he hdiscs
  obtain ⟨Q₁₂, K₁₂, j₁₂, e₁₂⟩ := key h₁₂ hφ hφe h0 h1
  obtain ⟨φ, hφ, hφe, h0, h1⟩ := exists_isTube₃₄ he hdiscs
  obtain ⟨Q₃₄, K₃₄, j₃₄, e₃₄⟩ := key h₃₄ hφ hφe h0 h1
  obtain ⟨φ, hφ, hφe, h0, h1⟩ := exists_isTube₁₃ he hdiscs
  obtain ⟨Q₁₃, K₁₃, j₁₃, e₁₃⟩ := key h₁₃ hφ hφe h0 h1
  obtain ⟨φ, hφ, hφe, h0, h1⟩ := exists_isTube₂₄ he hdiscs
  obtain ⟨Q₂₄, K₂₄, j₂₄, e₂₄⟩ := key h₂₄ hφ hφe h0 h1
  let f : Port S.type S'.type → Set (ℂ × ℝ) := fun x =>
    component C (Reading.edge (boundaryPoint k) Subtype.val Subtype.val x)
  have hF : ∀ x, Cobordism.portExt f t x ∈ P := fun x => by
    rcases Cobordism.exists_oldPort_or_newPort x with ⟨x, rfl⟩ | ⟨j, rfl⟩
    · exact (congrArg (· ∈ P) (Cobordism.portExt_oldPort f t x)).mpr
        (Finset.mem_coe.1 (hP ▸ Reading.component_edge_mem_pieces hS hS' hC.isSurface x))
    · exact ht j
  have tube := fun {i j : Fin 4} (hij : i ≠ j) {Q K}
      (hQ : Cobordism.IsJoined Reading.genusOf P (t i) (t j) Q K) =>
    (Cobordism.tube_comp_ofComponents (f' := fun x => Cobordism.joinedLabel (t i) (t j) K (f x))
      hF hf hf' (fun i => congrArg _ (hf i)) (fun i => congrArg _ (hf' i)) hij hQ fun x =>
        congrArg _ (Cobordism.portExt_oldPort f t x).symm).symm
  simp only [Cobordism.joinedLabel_comm (t 1) (t 0)] at e₁₂
  simp only [Cobordism.joinedLabel_comm (t 2) (t 0)] at e₁₃
  exact ⟨_, e₁₂.trans (tube (by decide) j₁₂.symm), e₃₄.trans (tube (by decide) j₃₄),
    e₁₃.trans (tube (by decide) j₁₃.symm), e₂₄.trans (tube (by decide) j₂₄)⟩

/-- The relation `4Tu`. -/
theorem homMk_abstract_add_homMk_abstract (hC : IsCobordism S S' C) {e : ℂ × ℝ → ℂ × ℝ}
    (he : IsOpenEmbedding e) (hball : e '' closedBall 0 4 ⊆ interior solidCylinder)
    (hdiscs : C ∩ e '' closedBall 0 4 = e '' (closedBall 0 4 ∩ frontier blocks))
    (h₁₂ : IsCobordism S S' (replaceInBall e (blocks ∪ box₁₂) C))
    (h₃₄ : IsCobordism S S' (replaceInBall e (blocks ∪ box₃₄) C))
    (h₁₃ : IsCobordism S S' (replaceInBall e (blocks ∪ box₁₃) C))
    (h₂₄ : IsCobordism S S' (replaceInBall e (blocks ∪ box₂₄) C)) :
    Cob3l.homMk (abstract h₁₂) + Cob3l.homMk (abstract h₃₄) =
      Cob3l.homMk (abstract h₁₃) + Cob3l.homMk (abstract h₂₄) := by
  obtain ⟨D, e₁₂, e₃₄, e₁₃, e₂₄⟩ :=
    exists_abstract_eq_tube_comp hC he hball hdiscs h₁₂ h₃₄ h₁₃ h₂₄
  rw [e₁₂, e₃₄, e₁₃, e₂₄, Cob3l.homMk_fourTu]

end DiskCob3

namespace DiskCob3l

open DiskCob3

/-- The functor from `Cob³(B)` to the abstract cobordisms modulo the local relations, with the
smoothings themselves as the objects of its target. -/
def forgetInduced (k : ℕ) : DiskCob3 (circlePoints k) ⥤
    InducedCategory (Cob3l k) (DiskCob3.forget k ⋙ Cob3l.proj k).obj where
  obj S := S
  map f := InducedCategory.homMk ((DiskCob3.forget k ⋙ Cob3l.proj k).map f)
  map_id S := InducedCategory.hom_ext ((DiskCob3.forget k ⋙ Cob3l.proj k).map_id S)
  map_comp f g := InducedCategory.hom_ext ((DiskCob3.forget k ⋙ Cob3l.proj k).map_comp f g)

theorem lift_forgetInduced_map_eq_zero {S S' : DiskCob3 (circlePoints k)} {x : freeOf S ⟶ freeOf S'}
    (hx : LocalRelation (circlePoints k) x) : (Free.lift ℤ (forgetInduced k)).map x = 0 :=
  lift_map_eq_zero _
    (fun hC hC' h f => InducedCategory.hom_ext (homMk_abstract_eq_zero hC hC' h f.some))
    (fun hC hC' h f => InducedCategory.hom_ext (homMk_abstract_eq_two_nsmul hC hC' h f.some))
    (fun hC he hball hdiscs h₁₂ h₃₄ h₁₃ h₂₄ => InducedCategory.homAddEquiv.injective <| by
      rw [map_add, map_add]
      exact homMk_abstract_add_homMk_abstract hC he hball hdiscs h₁₂ h₃₄ h₁₃ h₂₄) hx

/-- **Forgetting how a cobordism lies in the cylinder**, modulo the local relations: the functor
from embedded cobordisms modulo `S`, `T` and `4Tu` to abstract cobordisms modulo `S`, `T` and
`4Tu`. -/
def forget (k : ℕ) : DiskCob3l (circlePoints k) ⥤ Cob3l k :=
  lift (forgetInduced k) lift_forgetInduced_map_eq_zero ⋙
    inducedFunctor (DiskCob3.forget k ⋙ Cob3l.proj k).obj

instance (k : ℕ) : (forget k).Additive :=
  have : (lift (forgetInduced k) lift_forgetInduced_map_eq_zero).Additive := inferInstance
  Functor.instAdditiveComp _ _

variable {S S' : DiskCob3 (circlePoints k)} {C : Set (ℂ × ℝ)}

/-- **The values of the functor**: the class of an embedded cobordism goes to the class of the
underlying abstract cobordism. -/
theorem forget_map_homMk (hC : IsCobordism S S' C) :
    (forget k).map (homMk C hC) = Cob3l.homMk (abstract hC) := by
  have h := lift_map_homMk (forgetInduced k) lift_forgetInduced_map_eq_zero hC
  exact congrArg (fun f => f.hom) h

/-- The image of a smoothing under the functor, in terms of any type of the smoothing. -/
def forgetObjIso {O : BarNatan.Smoothing k} {c : O.Loop → Set ℂ} (hS : S.IsReading O c) :
    (forget k).obj ((proj _).obj S) ≅ Cob3l.of O :=
  (Cob3l.proj k).mapIso (DiskCob3.typeIso (isReading_type S) hS)

/-- The values of the functor in terms of any types of the smoothings. -/
theorem forget_map_comp_forgetObjIso_hom {O O' : BarNatan.Smoothing k} {c : O.Loop → Set ℂ}
    {c' : O'.Loop → Set ℂ} (hS : S.IsReading O c) (hS' : S'.IsReading O' c')
    (hC : IsCobordism S S' C) : (forget k).map (homMk C hC) ≫ (forgetObjIso hS').hom =
      (forgetObjIso hS).hom ≫ Cob3l.homMk (underlying hS hS' hC) := by
  rw [forget_map_homMk]
  exact ((Cob3l.proj k).map_comp _ _).symm.trans ((congrArg (Cob3l.proj k).map
    (DiskCob3.typeIso_hom_comp _ _ _ _ hC).symm).trans ((Cob3l.proj k).map_comp _ _))

/-- The functor extends the functor on embedded cobordisms. -/
theorem proj_comp_forget : proj (circlePoints k) ⋙ forget k = DiskCob3.forget k ⋙ Cob3l.proj k :=
  congrArg (· ⋙ inducedFunctor (DiskCob3.forget k ⋙ Cob3l.proj k).obj)
    (proj_comp_lift (forgetInduced k) lift_forgetInduced_map_eq_zero)

end DiskCob3l

end BarNatan
