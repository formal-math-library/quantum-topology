/-
Morphisms of families of planes in complex coordinates.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Configurations.Connect
import Canon.Lemmas.FactorizationHomology.PlaneJacobian
import Canon.Lemmas.InfinityCat.OperadicNerveInvariant

/-!
# Morphisms of families of planes

A morphism of families of planes keeps some of the planes, each by a smooth map of `ℂ`.

## Main definitions

* `FactorizationHomology.Bridge.planeComplexMap`: the map of `ℂ` of a morphism of the plane.
* `FactorizationHomology.Bridge.planeMemberMap`: the map of a member under a morphism of families.
* `FactorizationHomology.Bridge.keepHom`: the morphism that keeps the members of an injection.

## Main results

* `FactorizationHomology.Bridge.planes_hom_ext`: indices and maps determine a morphism.
* `FactorizationHomology.Bridge.exists_keepHom_comp`: a morphism to one plane keeps some members
  and embeds them.
-/

universe u

open CategoryTheory InfinityCat InfinityCat.OperadicNerve Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace FactorizationHomology.Bridge

open Disk2Op

/-- The map of `ℂ` of a morphism from the plane to itself. -/
def planeComplexMap (f : Surface.plane.{u} false ⟶ Surface.plane.{u} false) (z : ℂ) : ℂ :=
  planeCoords.symm (ModelDisk.toPlane (Surface.Hom.toContinuousMap f
    (ModelDisk.ofPlane.{u} (planeCoords z))))

/-- The map of `ℝ²` of a morphism from the plane to itself. -/
abbrev planeRealMap (f : Surface.plane.{u} false ⟶ Surface.plane.{u} false) :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  planeCoords ∘ planeComplexMap f ∘ planeCoords.symm

theorem planeMap_planeRealMap (f : Surface.plane.{u} false ⟶ Surface.plane.{u} false) :
    ModelDisk.planeMap.{u} (planeRealMap f) = Surface.Hom.toContinuousMap f := by
  funext x
  simp [ModelDisk.planeMap, planeComplexMap]
  exact ModelDisk.ofPlane_toPlane _

theorem contDiff_planeRealMap (f : Surface.plane.{u} false ⟶ Surface.plane.{u} false) :
    ContDiff ℝ ∞ (planeRealMap f) := by
  have h := (Subtype.property (p := fun e => Surface.IsEmbedding _ _ e ∧ _) f).1.2.contMDiff
  have e : planeRealMap f =
      ModelDisk.toPlane ∘ Surface.Hom.toContinuousMap f ∘ ModelDisk.ofPlane.{u} :=
    funext fun p => by simp [planeComplexMap]; rfl
  rw [e]
  exact ((ModelDisk.contMDiff_toPlane ∞).comp
    (h.comp (ModelDisk.contMDiff_ofPlane ∞))).contDiff

theorem injective_planeRealMap (f : Surface.plane.{u} false ⟶ Surface.plane.{u} false) :
    Function.Injective (planeRealMap f) := fun p q h => by
  have h' : ModelDisk.planeMap.{u} (planeRealMap f) (ModelDisk.ofPlane p) =
      ModelDisk.planeMap.{u} (planeRealMap f) (ModelDisk.ofPlane q) := congrArg ModelDisk.ofPlane h
  rw [planeMap_planeRealMap] at h'
  exact congrArg ModelDisk.toPlane
    ((Subtype.property (p := fun e => Surface.IsEmbedding _ _ e ∧ _) f).1.1 h')

theorem det_fderiv_planeRealMap (f : Surface.plane.{u} false ⟶ Surface.plane.{u} false)
    (p : EuclideanSpace ℝ (Fin 2)) : 0 < LinearMap.det (fderiv ℝ (planeRealMap f) p :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  have h := Surface.det_mfderiv_pos false f (ModelDisk.ofPlane p)
  have e := ModelDisk.mfderiv_planeMap ((contDiff_planeRealMap f).of_le (by simp))
    (ModelDisk.ofPlane.{u} p)
  rw [planeMap_planeRealMap] at e
  exact lt_of_lt_of_eq h (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)
    => LinearMap.det (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))) e)

theorem planeHom_planeRealMap (f : Surface.plane.{u} false ⟶ Surface.plane.{u} false) :
    Surface.planeHom.{u} (planeRealMap f) (contDiff_planeRealMap f) (injective_planeRealMap f)
      (det_fderiv_planeRealMap f) = f :=
  Subtype.ext (ContinuousMap.ext fun x => congrFun (planeMap_planeRealMap f) x)

theorem planeComplexMap_planeHom (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hF hinj hdet) :
    planeComplexMap (Surface.planeHom.{u} F hF hinj hdet) =
      planeCoords.symm ∘ F ∘ planeCoords :=
  rfl

theorem planeComplexMap_injective {f g : Surface.plane.{u} false ⟶ Surface.plane.{u} false}
    (h : planeComplexMap f = planeComplexMap g) : f = g := by
  rw [← planeHom_planeRealMap f, ← planeHom_planeRealMap g]
  exact Surface.planeHom_congr (by simp only [planeRealMap, h]) _ _ _ _ _ _

theorem planeComplexMap_comp (f g : Surface.plane.{u} false ⟶ Surface.plane.{u} false) :
    planeComplexMap (f ≫ g) = planeComplexMap g ∘ planeComplexMap f := by
  funext z
  simp only [planeComplexMap, Function.comp_apply, LinearIsometryEquiv.apply_symm_apply]
  rfl

theorem planeComplexMap_id : planeComplexMap (𝟙 (Surface.plane.{u} false)) = id :=
  funext fun z => planeCoords.symm_apply_apply z

theorem isPlaneEmbedding_planeComplexMap
    (f : Surface.plane.{u} false ⟶ Surface.plane.{u} false) :
    IsPlaneEmbedding (planeComplexMap f) := by
  have e : planeComplexMap f = planeCoords.symm ∘ planeRealMap f ∘ planeCoords :=
    funext fun z => by simp
  let g : PlanesEmbedding 1 1 := ⟨fun _ => 0, fun _ => planeRealMap f,
    fun _ => contDiff_planeRealMap f, fun _ => injective_planeRealMap f,
    fun _ => det_fderiv_planeRealMap f, fun _ _ h => absurd h (by omega)⟩
  exact e ▸ isPlaneEmbedding_complexMap g 0

variable {l m n r : ℕ}

/-- The map of a member of a family of planes under a morphism, the identity when discarded. -/
def planeMemberMap (φ : planes.{u} l ⟶ planes.{u} n) (i : Fin l) : ℂ → ℂ :=
  Sum.elim (fun _ => id) (fun p => planeComplexMap p.2) (φ.1 i)

theorem isPlaneEmbedding_planeMemberMap (φ : planes.{u} l ⟶ planes.{u} n) (i : Fin l) :
    IsPlaneEmbedding (planeMemberMap φ i) := by
  rcases h : φ.1 i with c | p
  · simp only [planeMemberMap, h, Sum.elim_inl]
    exact isPlaneEmbedding_id
  · simp only [planeMemberMap, h, Sum.elim_inr]
    exact isPlaneEmbedding_planeComplexMap _

theorem exists_component_of_index {φ : planes.{u} l ⟶ planes.{u} n} {i : Fin l} {j : Fin n}
    (h : Fam.Hom.index φ i = some j) :
    ∃ f, φ.1 i = Sum.inr ⟨j, f⟩ ∧ planeMemberMap φ i = planeComplexMap f := by
  obtain ⟨f, hf⟩ := Fam.Hom.exists_of_index_eq_some φ h
  exact ⟨f, hf, by simp [planeMemberMap, hf]⟩

theorem component_of_index_none {φ : planes.{u} l ⟶ planes.{u} n} {i : Fin l}
    (h : Fam.Hom.index φ i = none) :
    φ.1 i = Sum.inl PUnit.unit ∧ planeMemberMap φ i = id := by
  rcases hc : φ.1 i with c | p
  · exact ⟨rfl, by simp [planeMemberMap, hc]⟩
  · simp [Fam.Hom.index, hc] at h

/-- A morphism of families of planes is determined by its indices and maps. -/
theorem planes_hom_ext {φ ψ : planes.{u} l ⟶ planes.{u} n}
    (hi : ∀ i, Fam.Hom.index φ i = Fam.Hom.index ψ i)
    (hm : ∀ i, planeMemberMap φ i = planeMemberMap ψ i) : φ = ψ := by
  refine Subtype.ext (funext fun i => ?_)
  cases h : Fam.Hom.index φ i with
  | none =>
    exact (component_of_index_none h).1.trans
      (component_of_index_none ((hi i).symm.trans h)).1.symm
  | some j =>
    obtain ⟨f, hf, hf'⟩ := exists_component_of_index h
    obtain ⟨g, hg, hg'⟩ := exists_component_of_index ((hi i).symm.trans h)
    rw [hf, hg, planeComplexMap_injective (hf'.symm.trans ((hm i).trans hg'))]

theorem planeMemberMap_comp_of_index (φ : planes.{u} l ⟶ planes.{u} m)
    (ψ : planes.{u} m ⟶ planes.{u} n) {i : Fin l} {j : Fin m} {q : Fin n}
    (hi : Fam.Hom.index φ i = some j) (hj : Fam.Hom.index ψ j = some q) :
    planeMemberMap (φ ≫ ψ) i = planeMemberMap ψ j ∘ planeMemberMap φ i := by
  obtain ⟨f, hf, hf'⟩ := exists_component_of_index hi
  obtain ⟨g, hg, hg'⟩ := exists_component_of_index hj
  have h : (φ ≫ ψ).1 i = Sum.inr ⟨q, f ≫ g⟩ :=
    (Fam.compComponent_eq_inr_iff _ _ _ _).2 ⟨j, f, g, hf, hg, rfl⟩
  rw [hf', hg', show planeMemberMap (φ ≫ ψ) i = planeComplexMap (f ≫ g) by simp [planeMemberMap, h],
    planeComplexMap_comp]

theorem planeMemberMap_toHom (e : PlanesEmbedding m n) (i : Fin m) :
    planeMemberMap e.toHom.{u} i = complexMap e i :=
  rfl

theorem index_toHom (e : PlanesEmbedding m n) (i : Fin m) :
    Fam.Hom.index e.toHom.{u} i = some (e.index i) :=
  rfl

theorem planeMemberMap_ne {φ : planes.{u} l ⟶ planes.{u} n} {i i' : Fin l} {j : Fin n}
    (hne : i ≠ i') (hi : Fam.Hom.index φ i = some j) (hi' : Fam.Hom.index φ i' = some j)
    (z w : ℂ) : planeMemberMap φ i z ≠ planeMemberMap φ i' w := fun e => by
  obtain ⟨f, hf, hf'⟩ := exists_component_of_index hi
  obtain ⟨g, hg, hg'⟩ := exists_component_of_index hi'
  rw [hf', hg'] at e
  refine Set.disjoint_left.1 (φ.2.2 i i' j f g hne hf hg)
    ⟨ModelDisk.ofPlane (planeCoords z), rfl⟩ ⟨ModelDisk.ofPlane (planeCoords w), ?_⟩
  exact (ModelDisk.ofPlane_toPlane _).symm.trans ((congrArg ModelDisk.ofPlane
    (planeCoords.symm.injective e.symm)).trans (ModelDisk.ofPlane_toPlane _))

section Keep

variable (ι : Fin r → Fin l) (hι : Function.Injective ι)

open Classical in
/-- The component of `keepHom` at a member. -/
def keepComponent (i : Fin l) : Fam.Component (planes.{u} l) (planes.{u} r) i :=
  if h : ∃ j, ι j = i then Sum.inr ⟨h.choose, 𝟙 _⟩ else Sum.inl PUnit.unit

theorem isHom_keepComponent :
    Fam.IsHom (X := planes.{u} l) (Y := planes.{u} r) (keepComponent.{u} ι) := by
  have key : ∀ (i : Fin l) (j : Fin r) (f : Surface.plane.{u} false ⟶ Surface.plane.{u} false),
      keepComponent.{u} ι i = Sum.inr ⟨j, f⟩ → ι j = i ∧ f = 𝟙 _ := fun i j f h => by
    unfold keepComponent at h
    split_ifs at h with hex
    · obtain ⟨h1, h2⟩ := Sigma.mk.inj (Sum.inr.inj h)
      subst h1
      exact ⟨hex.choose_spec, (eq_of_heq h2).symm⟩
  refine ⟨fun i j f h => ?_, fun i i' j f f' hne h h' => ?_⟩
  · rw [(key i j f h).2, (Surface.forget false).map_id]
    exact Function.injective_id
  · exact absurd ((key i j f h).1.symm.trans (key i' j f' h').1) hne

/-- The morphism that keeps the members in the image of an injection and discards the others. -/
def keepHom : planes.{u} l ⟶ planes.{u} r :=
  ⟨keepComponent ι, isHom_keepComponent ι⟩

variable {ι}

theorem index_keepHom_of_notMem {i : Fin l} (h : ∀ j, ι j ≠ i) :
    Fam.Hom.index (keepHom.{u} ι) i = none ∧ planeMemberMap (keepHom.{u} ι) i = id := by
  have e : (keepHom.{u} ι).1 i = Sum.inl PUnit.unit := dif_neg fun ⟨j, hj⟩ => h j hj
  exact ⟨by simp [Fam.Hom.index, e], by simp [planeMemberMap, e]⟩

include hι in
theorem index_keepHom (j : Fin r) :
    Fam.Hom.index (keepHom.{u} ι) (ι j) = some j ∧ planeMemberMap (keepHom.{u} ι) (ι j) = id := by
  have h : ∃ j', ι j' = ι j := ⟨j, rfl⟩
  have hj : h.choose = j := hι h.choose_spec
  have e : (keepHom.{u} ι).1 (ι j) = Sum.inr ⟨h.choose, 𝟙 _⟩ := dif_pos h
  exact ⟨by simp [Fam.Hom.index, e, hj], by simp [planeMemberMap, e, planeComplexMap_id]⟩

end Keep

/-- A morphism to one plane that keeps the members of an injection factors through `keepHom`. -/
theorem exists_keepHom_comp (φ : planes.{u} l ⟶ planes.{u} 1) {ι : Fin r → Fin l}
    (hι : Function.Injective ι) (hin : ∀ j, Fam.Hom.index φ (ι j) = some 0)
    (hout : ∀ i, (∀ j, ι j ≠ i) → Fam.Hom.index φ i = none) :
    ∃ e : PlanesEmbedding r 1, (∀ j, complexMap e j = planeMemberMap φ (ι j)) ∧
      φ = keepHom ι ≫ e.toHom := by
  let e := ofComplex (fun j => planeMemberMap φ (ι j)) (fun j => isPlaneEmbedding_planeMemberMap φ _)
    fun j j' h => planeMemberMap_ne (hι.ne h.ne) (hin j) (hin j')
  refine ⟨e, fun j => congrFun (complexMap_ofComplex _ _ _) j, ?_⟩
  have hidx : ∀ i, Fam.Hom.index (keepHom ι ≫ e.toHom) i =
      (Fam.Hom.index (keepHom ι) i).bind (Fam.Hom.index e.toHom) := fun i =>
    Fam.Hom.index_comp _ _ i
  refine planes_hom_ext (fun i => ?_) fun i => ?_
  all_goals by_cases h : ∃ j, ι j = i
  · obtain ⟨j, rfl⟩ := h
    rw [hidx, (index_keepHom hι j).1, hin]
    exact (congrArg some (Subsingleton.elim _ _) : some (0 : Fin 1) = some (e.index j))
  · push Not at h
    rw [hidx, (index_keepHom_of_notMem h).1, hout i h]
    rfl
  · obtain ⟨j, rfl⟩ := h
    rw [planeMemberMap_comp_of_index _ _ (index_keepHom hι j).1 (index_toHom e j),
      (index_keepHom hι j).2, planeMemberMap_toHom]
    simp [e, complexMap_ofComplex]
  · push Not at h
    rw [(component_of_index_none (hout i h)).2]
    refine (component_of_index_none ?_).2.symm
    rw [hidx, (index_keepHom_of_notMem h).1]
    rfl

end FactorizationHomology.Bridge

end
