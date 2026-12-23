import Canon.Bordism.PartitionFunction
import Canon.DefectTQFT.FusionStateSum.Bordism.Sanity
import Canon.DefectTQFT.TuraevViro
import Canon.Lemmas.DefectTQFT.Orbifold.CylinderTriangulation
import Canon.Lemmas.DefectTQFT.Orbifold.SumTriangulation
import Canon.Lemmas.DefectTQFT.TuraevViro.Uniqueness
import Canon.Lemmas.FurtherTheory.TuraevViro.Family
import Canon.Lemmas.FurtherTheory.TuraevViro.Gluing
import Canon.Lemmas.FurtherTheory.TuraevViro.Theory

/-!
# Tests of the Turaev–Viro theory

* For vector spaces, the graded ones of the trivial group, the trivial theory is the Turaev–Viro
  theory.
* For the vector spaces graded by a finite group and twisted by a 3-cocycle the gauge theory of
  Dijkgraaf and Witten is the Turaev–Viro theory; so the state sum of every triangulated cylinder
  is a projection, and for the permutations of three letters the torus has dimension eight.
* A theory is no Turaev–Viro theory for a family that misses a class of simple objects, or that
  has two members in one, nor for a category of dimension zero.
* That the category is finite semisimple follows from the other conditions.
* Being the theory is stable under monoidal isomorphisms, and two such theories have isomorphic
  spaces of every surface; they are monoidally isomorphic where bordisms between triangulated
  surfaces are triangulated.
* Other simple objects of the same classes, and other bases of the spaces of the triangles, give
  the same theories.
* The state sum of a triangulated gluing of two bordisms is the product of those of the two, so the
  weights of the surface between them are counted once.
* The value on a triangulated closed manifold is the state sum without ends, which is the
  invariant of Barrett and Westbury.
* For the graded vector spaces of any finite group the space of the 2-sphere is a line.
* For the graded vector spaces of a finite abelian group `G` and a 3-cocycle the 3-sphere has
  the value `1 / |G|`, so for a group of order two the trivial theory is none of the category,
  though the family is complete.
-/

noncomputable section

universe u v₁ u₁

namespace DefectTQFT.TuraevViroSanity

open CategoryTheory MonoidalCategory TensorCat StateSum PreAbstractSimplicialComplex
  Functor.LaxMonoidal UnitModel
open FurtherTheory.BordismStateSum (subsingleton_colouring nonempty_orderedTriangulation
  numVertices_eq_zero)
open FurtherTheory
open FurtherTheory.BordismStateSumSanity (IsPart stateSum_eq_invariant stateSum_unit
  stateSum_sphere rank_stateSum_sphere)

section Example

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [IsAdditiveSpherical ℂ C]

/-- **Example.**  If the unit object is the only simple object, the trivial theory is the
Turaev–Viro theory. -/
theorem isTuraevViroTQFT_trivial (hC : IsFiniteSemisimpleSpherical ℂ C)
    (hd : IsAdditiveSpherical.categoryDim ℂ C ≠ 0)
    (hJ : ∀ Y : C, IsSimpleObject ℂ Y → Nonempty (Y ≅ 𝟙_ C)) :
    IsTuraevViroTQFT (unitFamily ℂ (C := C)) (BordismB.eulerTQFT 2 0 0) := by
  classical
  refine ⟨hC, hd, fun Y hY => ⟨0, hJ Y hY, fun i _ => Subsingleton.elim _ _⟩,
    fun τ => LinearMap.pi fun _ => (LinearMap.id : ℂ →ₗ[ℂ] ℂ), ?_, ?_, ?_, ?_, ?_⟩
  · intro X τ y z h
    obtain ⟨u⟩ := nonempty_unique_colouring ℂ (C := C)
      τ.toTriangulation.complex.toPreAbstractSimplicialComplex
    exact congrFun h default
  · intro X τ W t _
    obtain ⟨u⟩ := nonempty_unique_colouring ℂ (C := C)
      τ.toTriangulation.complex.toPreAbstractSimplicialComplex
    ext g
    refine ⟨?_, fun _ => ⟨g default, funext fun c => congrArg g (u.uniq c).symm⟩⟩
    rintro ⟨y, rfl⟩
    refine ⟨fun _ => y, funext fun c => ?_⟩
    let y₀ : ℂ := y
    change ∑ d, t.stateSum (unitFamily ℂ (C := C)) c d * y₀ = y₀
    simp [stateSum_unit t hC hd hJ]
  · intro X Y W τ₁ τ₂ t y
    obtain ⟨u⟩ := nonempty_unique_colouring ℂ (C := C)
      τ₁.toTriangulation.complex.toPreAbstractSimplicialComplex
    funext c
    have hm : ((BordismB.eulerTQFT 2 0 0).map (BordismB.Hom.mk W)).hom y = y := by
      change (BordismB.eulerMap 0 0 (BordismB.Hom.mk W : X ⟶ Y)).hom y = y
      rw [eulerMap_zero]
      rfl
    rw [hm]
    let y₀ : ℂ := y
    change y₀ = ∑ d, t.stateSum (unitFamily ℂ (C := C)) c d * y₀
    simp [stateSum_unit t hC hd hJ]
  · intro τ c
    rfl
  · intro X Y τ₁ τ₂ τ f₁ f₂ _ a b c _ _ y z
    rfl

/-- **Non-example.**  A family in which two places have one object is that of no Turaev–Viro
theory. -/
theorem not_isTuraevViroTQFT_repeated (T : BordismB.TQFT 2 (ModuleCat.{0} ℂ)) :
    ¬ IsTuraevViroTQFT (fun _ : Fin 2 => unitObject ℂ C) T := fun ⟨_, _, h, _⟩ => by
  obtain ⟨i, -, hu⟩ := h _ (unitObject ℂ C).2
  exact absurd ((hu 0 ⟨Iso.refl _⟩).trans (hu 1 ⟨Iso.refl _⟩).symm) (by decide)

/-- **Non-example.**  A family that misses a class of simple objects is that of no Turaev–Viro
theory. -/
theorem not_isTuraevViroTQFT_incomplete (T : BordismB.TQFT 2 (ModuleCat.{0} ℂ)) {X : C}
    (hX : IsSimpleObject ℂ X) (hne : IsEmpty (X ≅ 𝟙_ C)) :
    ¬ IsTuraevViroTQFT (unitFamily ℂ (C := C)) T := fun ⟨_, _, h, _⟩ => by
  obtain ⟨i, ⟨e⟩, -⟩ := h X hX
  exact hne.false e

end Example

section Instances

open TensorCat.VecG

/-- For the vector spaces, graded by the trivial group, the trivial theory is the Turaev–Viro
theory of the category. -/
theorem isTuraevViroTQFT_vec (ω : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 1)) ℂˣ) :
    IsTuraevViroTQFT (unitFamily ℂ (C := VecG ℂ ω)) (BordismB.eulerTQFT 2 0 0) := by
  refine isTuraevViroTQFT_trivial isFiniteSemisimpleSpherical ?_ fun Y hY => ?_
  · rw [additiveCategoryDim_eq_card]
    simp
  · obtain ⟨g, ⟨e⟩, -⟩ := existsUnique_iso_single hY
    obtain ⟨g', ⟨e'⟩, -⟩ := existsUnique_iso_single (StateSum.isSimpleObject_unit ℂ
      (C := VecG ℂ ω))
    obtain rfl : g' = g := Subsingleton.elim _ _
    exact ⟨e.trans e'.symm⟩

/-- For the vector spaces graded by a group of order two the unit object alone gives no
Turaev–Viro theory. -/
theorem not_isTuraevViroTQFT_vecTwo
    (ω : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ)
    (T : BordismB.TQFT 2 (ModuleCat.{0} ℂ)) :
    ¬ IsTuraevViroTQFT (unitFamily ℂ (C := VecG ℂ ω)) T := by
  obtain ⟨g, ⟨e⟩, -⟩ := existsUnique_iso_single (StateSum.isSimpleObject_unit ℂ (C := VecG ℂ ω))
  obtain ⟨g', hg'⟩ := exists_ne g
  exact not_isTuraevViroTQFT_incomplete T (isSimpleObject_single g')
    ⟨fun e' => hg' (single_iso_iff.1 ⟨e'.trans e⟩)⟩

end Instances

section Properties

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C]
  {N : ℕ} {S : Fin N → {Y : C // IsSimpleObject k Y}} {T T' : BordismB.TQFT 2 (ModuleCat.{u} k)}

/-- **Finiteness.**  The space of a surface has finite dimension. -/
theorem finite_obj (hT : IsTuraevViroTQFT S T) (X : BordismB.ClosedOrientedManifold 2) :
    Module.Finite k (T.obj X) := by
  obtain ⟨-, -, -, ι, hinj, -⟩ := hT
  obtain ⟨τ⟩ := nonempty_orderedTriangulation X
  exact Module.Finite.of_injective (ι τ) (hinj X τ)

/-- **Semisimplicity.**  The first condition follows from the others: all state sums of a category
that is not finite semisimple are zero, and on the empty surface one of them computes an identity. -/
theorem isFiniteSemisimpleSpherical_of_stateSum
    {ι : ∀ {X : BordismB.ClosedOrientedManifold 2} (τ : OrderedTriangulation X),
      T.obj X →ₗ[k] (τ.Colouring k S → k)}
    (hinj : ∀ (X : BordismB.ClosedOrientedManifold 2) (τ : OrderedTriangulation X),
      Function.Injective (ι τ))
    (hmap : ∀ (X Y : BordismB.ClosedOrientedManifold 2) (W : BordismB X Y)
      (τ₁ : OrderedTriangulation X) (τ₂ : OrderedTriangulation Y)
      (t : BordismTriangulation W τ₁ τ₂) (y : T.obj X),
        ι τ₂ ((T.map (BordismB.Hom.mk W)).hom y) = Matrix.mulVec (t.stateSum S) (ι τ₁ y)) :
    IsFiniteSemisimpleSpherical k C := by
  by_contra hC
  let := T.laxBraided
  have := T.isIso_ε
  let X : BordismB.ClosedOrientedManifold 2 := 𝟙_ _
  obtain ⟨τ⟩ := nonempty_orderedTriangulation X
  have ht : (cylinderTriangulation τ).stateSum S = 0 := by
    funext c₂ c₁
    exact if_neg fun h => hC h.1
  let y : T.obj X := (ε T.toFunctor).hom (1 : k)
  have hy : ι τ y = ι τ 0 := by
    have h := hmap X X _ τ τ (cylinderTriangulation τ) y
    rw [ht, Matrix.zero_mulVec] at h
    rw [map_zero, ← h]
    exact (congrArg (fun g => ι τ (g.hom y)) (T.map_id X)).symm
  have h1 : (inv (ε T.toFunctor)).hom y = (1 : k) :=
    congrArg (fun g => g.hom (1 : k)) (IsIso.hom_inv_id (ε T.toFunctor))
  rw [hinj X τ hy, map_zero] at h1
  exact zero_ne_one h1

/-- **Uniqueness on surfaces.**  Two Turaev–Viro theories of one family have isomorphic spaces of
every surface. -/
theorem nonempty_linearEquiv_obj (hT : IsTuraevViroTQFT S T) (hT' : IsTuraevViroTQFT S T')
    (X : BordismB.ClosedOrientedManifold 2) : Nonempty (T.obj X ≃ₗ[k] T'.obj X) := by
  obtain ⟨-, -, -, ι, hinj, hrange, -⟩ := hT
  obtain ⟨-, -, -, ι', hinj', hrange', -⟩ := hT'
  obtain ⟨τ⟩ := nonempty_orderedTriangulation X
  let t := cylinderTriangulation τ
  exact ⟨(LinearEquiv.ofInjective (ι τ) (hinj X τ)).trans ((LinearEquiv.ofEq _ _
    ((hrange X τ _ t rfl).trans (hrange' X τ _ t rfl).symm)).trans
      (LinearEquiv.ofInjective (ι' τ) (hinj' X τ)).symm)⟩

/-- **Uniqueness of the theory.**  Two Turaev–Viro theories of one family are isomorphic by a
monoidal natural isomorphism, where every bordism has a triangulation that restricts to given ones
of its ends. -/
theorem nonempty_iso (hT : IsTuraevViroTQFT S T) (hT' : IsTuraevViroTQFT S T')
    (ht : ∀ {X Y : BordismB.ClosedOrientedManifold 2} (W : BordismB X Y)
      (τ₁ : OrderedTriangulation X) (τ₂ : OrderedTriangulation Y),
      Nonempty (BordismTriangulation W τ₁ τ₂)) : Nonempty (T ≅ T') :=
  hT.nonempty_iso hT' nonempty_orderedTriangulation ht fun τ₁ τ₂ =>
    ⟨SumModel.sum τ₁ τ₂, _, _, SumModel.isSum τ₁ τ₂,
      fun s hs => (TriangulationB.mem_sum_faces _ _).2 (.inl ⟨s, hs, rfl⟩),
      fun s hs => (TriangulationB.mem_sum_faces _ _).2 (.inr ⟨s, hs, rfl⟩)⟩

/-- **Isomorphic theories.**  A theory that is isomorphic to a Turaev–Viro theory by a monoidal
natural isomorphism is one. -/
theorem isTuraevViroTQFT_of_iso (hT : IsTuraevViroTQFT S T) (e : T ≅ T') :
    IsTuraevViroTQFT S T' := by
  obtain ⟨hC, hd, hS, ι, hinj, hrange, hmap, hunit, hmul⟩ := hT
  let := T.laxBraided
  let := T'.laxBraided
  let n : T'.toFunctor ⟶ T.toFunctor := e.inv.hom.hom
  have hn : NatTrans.IsMonoidal n := e.inv.hom.isMonoidal
  have hbij X : Function.Bijective (n.app X).hom :=
    (Iso.toLinearEquiv ⟨n.app X, e.hom.hom.hom.app X,
      congrArg (fun f : T' ⟶ T' => f.hom.hom.app X) e.inv_hom_id,
      congrArg (fun f : T ⟶ T => f.hom.hom.app X) e.hom_inv_id⟩).bijective
  refine ⟨hC, hd, hS, fun {X} τ => ι τ ∘ₗ (n.app X).hom, fun X τ => (hinj X τ).comp (hbij X).1,
    fun X τ W t hW => ?_, fun X Y W τ₁ τ₂ t y => ?_, fun τ c => ?_,
    fun X Y τ₁ τ₂ τ f₁ f₂ h a b c ha hb y z => ?_⟩
  · rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 (hbij X).2)]
    exact hrange X τ W t hW
  · refine Eq.trans ?_ (hmap X Y W τ₁ τ₂ t _)
    exact congrArg (fun g => ι τ₂ (g.hom y)) (n.naturality (BordismB.Hom.mk W))
  · refine Eq.trans ?_ (hunit τ c)
    exact congrArg (fun g => ι τ (g.hom (1 : k)) c) hn.unit
  · refine Eq.trans ?_ (hmul X Y τ₁ τ₂ τ f₁ f₂ h a b c ha hb _ _)
    exact congrArg (fun g => ι τ (g.hom (y ⊗ₜ[k] z)) c) (hn.tensor X Y)

/-- **Other simple objects.**  Two families with one object of each simple class have the same
Turaev–Viro theories. -/
theorem isTuraevViroTQFT_iff_family {N' : ℕ} {S' : Fin N' → {Y : C // IsSimpleObject k Y}}
    (hS : ∀ Y : C, IsSimpleObject k Y → ∃! i, Nonempty (Y ≅ (S i : C)))
    (hS' : ∀ Y : C, IsSimpleObject k Y → ∃! i, Nonempty (Y ≅ (S' i : C))) :
    IsTuraevViroTQFT S T ↔ IsTuraevViroTQFT S' T :=
  FurtherTheory.isTuraevViroTQFT_congr hS hS'

/-- **Other bases.**  The state sums in any bases of the state spaces of the triangles compute the
Turaev–Viro theory. -/
theorem computes_of_bases (hT : IsTuraevViroTQFT S T)
    (b : FurtherTheory.StateSumBases.TriangleBases k C) :
    (FurtherTheory.basisCoordinates S b).Computes T :=
  ((FurtherTheory.isTuraevViroTQFT_iff_computes S b T).1 hT).2

/-- **The gluing law.**  For a Turaev–Viro theory the state sum of a triangulated gluing of two
bordisms is the product of those of the two, if the gluing has their triangulations as parts. -/
theorem stateSum_gluing (hT : IsTuraevViroTQFT S T) {X Y Z : BordismB.ClosedOrientedManifold 2}
    {V : BordismB X Y} {V' : BordismB Y Z} {W : BordismB X Z} {j : V.carrier → W.carrier}
    {j' : V'.carrier → W.carrier} (hW : BordismB.IsGluing V V' W j j')
    {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y} {τ₃ : OrderedTriangulation Z}
    {s : BordismTriangulation V τ₁ τ₂} {s' : BordismTriangulation V' τ₂ τ₃}
    {t : BordismTriangulation W τ₁ τ₃} (h : IsPart s t j) (h' : IsPart s' t j') :
    t.stateSum S = s'.stateSum S * s.stateSum S :=
  BordismStateSumSanity.stateSum_gluing s hT.1 hT.2.2.1 hT.2.1 hW h h'

/-- **The weights of the ends.**  For a Turaev–Viro theory the state sum of every triangulated
cylinder is a projection. -/
theorem stateSum_cylinder_mul_self (hT : IsTuraevViroTQFT S T)
    {X : BordismB.ClosedOrientedManifold 2} {τ : OrderedTriangulation X} {W : BordismB X X}
    (t : BordismTriangulation W τ τ) (hW : BordismB.Hom.mk W = 𝟙 X) :
    t.stateSum S * t.stateSum S = t.stateSum S := by
  classical
  obtain ⟨-, -, -, ι, -, hrange, hmap, -⟩ := hT
  refine Matrix.mulVec_injective (funext fun v => ?_)
  obtain ⟨y, hy⟩ := (hrange X τ W t hW).ge ⟨v, rfl⟩
  have h := hmap X X W τ τ t y
  rw [hW, T.map_id] at h
  rw [← Matrix.mulVec_mulVec]
  exact (congrArg _ hy.symm).trans (h.symm.trans hy)

/-- **Closed manifolds.**  The value on a triangulated closed manifold is its state sum without
ends. -/
theorem partitionFunction_eq (hT : IsTuraevViroTQFT S T)
    {W : BordismB (BordismB.ClosedOrientedManifold.empty 2)
      (BordismB.ClosedOrientedManifold.empty 2)}
    {τ₁ τ₂ : OrderedTriangulation (BordismB.ClosedOrientedManifold.empty 2)}
    (t : BordismTriangulation W τ₁ τ₂) (c₁ : τ₂.Colouring k S) :
    T.partitionFunction W = ∑ c₀, t.stateSum S c₁ c₀ := by
  obtain ⟨-, -, -, ι, -, -, hmap, hunit, -⟩ := hT
  let := T.laxBraided
  let := T.isIso_ε
  let f : BordismB.ClosedOrientedManifold.empty 2 ⟶ BordismB.ClosedOrientedManifold.empty 2 :=
    BordismB.Hom.mk W
  have hs : (T.map f).hom ((ε T.toFunctor).hom 1) =
      T.partitionFunction W • (ε T.toFunctor).hom (1 : k) := by
    have h : ε T.toFunctor ≫ T.map f =
        (ε T.toFunctor ≫ T.map f ≫ Functor.OplaxMonoidal.η T.toFunctor) ≫ ε T.toFunctor := by
      simp only [Category.assoc, Functor.Monoidal.η_ε]
      exact congrArg (ε T.toFunctor ≫ ·) (Category.comp_id _).symm
    refine (congrArg (fun g => g.hom (1 : k)) h).trans ?_
    rw [← map_smul, smul_eq_mul, mul_one]
    rfl
  have key := congrFun (hmap _ _ W τ₁ τ₂ t ((ε T.toFunctor).hom 1)) c₁
  have h1 : ∀ τ : OrderedTriangulation (BordismB.ClosedOrientedManifold.empty 2),
      ι τ ((ε T.toFunctor).hom 1) = fun _ => 1 := fun τ => funext fun c => hunit τ c
  erw [hs, map_smul, h1, h1] at key
  simpa [Matrix.mulVec, dotProduct] using key

/-- **Turaev and Viro.**  The value on a triangulated closed manifold is the invariant of Barrett
and Westbury, the tetrahedra with the signs opposite to those of the orientation. -/
theorem partitionFunction_eq_invariant (hT : IsTuraevViroTQFT S T)
    {W : BordismB (BordismB.ClosedOrientedManifold.empty 2)
      (BordismB.ClosedOrientedManifold.empty 2)}
    {τ₁ τ₂ : OrderedTriangulation (BordismB.ClosedOrientedManifold.empty 2)}
    (t : BordismTriangulation W τ₁ τ₂)
    (hK : t.toTriangulation.complex.toPreAbstractSimplicialComplex.IsSingularManifold)
    (c₀ : τ₁.Colouring k S) (c₁ : τ₂.Colouring k S) :
    T.partitionFunction W = StateSum.invariant k (Set.range S)
      t.toTriangulation.complex.toPreAbstractSimplicialComplex
      (t.toTriangulation.signedOrderings fun s => -t.sign s) := by
  have : Subsingleton (τ₁.Colouring k S) := subsingleton_colouring (numVertices_eq_zero τ₁) _
  rw [partitionFunction_eq hT t c₁, Fintype.sum_subsingleton _ c₀]
  exact stateSum_eq_invariant t hT.1 hT.2.2.1 hT.2.1 hK c₁ c₀

/-- **The 3-sphere.**  A Turaev–Viro theory gives the 3-sphere the inverse of the dimension. -/
theorem partitionFunction_sphere (hT : IsTuraevViroTQFT S T) :
    T.partitionFunction (BordismB.sphere 2) = (IsAdditiveSpherical.categoryDim k C)⁻¹ := by
  let c : (EmptyModel.triangulation (BordismB.ClosedOrientedManifold.empty 2)).Colouring k S :=
    ⟨fun e => e.1.1.elim0, fun t => t.1.1.elim0⟩
  have : Subsingleton ((EmptyModel.triangulation
      (BordismB.ClosedOrientedManifold.empty 2)).Colouring k S) := subsingleton_colouring rfl _
  rw [partitionFunction_eq hT SphereModel.bordism c, Fintype.sum_subsingleton _ c]
  exact stateSum_sphere hT.1 hT.2.2.1 hT.2.1 c c

end Properties

section GaugeTheory

open FurtherTheory groupCohomology

variable {G : Type} [Group G] [Finite G] {α : G → G → G → Circle} (hα : IsMulCocycle₃B α) {n : ℕ}
  (f : Fin n ≃ G)

/-- **Example.**  The Turaev–Viro theory of the graded vector spaces of a finite group and a
3-cocycle is the gauge theory of Dijkgraaf and Witten. -/
theorem isTuraevViroTQFT_gaugeTheory :
    IsTuraevViroTQFT (GradedLines.family (invertedCocycle α hα) f) (FiniteGauge.dwTQFT α hα) :=
  isTuraevViroTQFT_dwTQFT hα f

/-- For these categories the state sum of every triangulated cylinder is a projection. -/
theorem stateSum_cylinder_gradedVectorSpaces {X : BordismB.ClosedOrientedManifold 2}
    {τ : OrderedTriangulation X} {W : BordismB X X} (t : BordismTriangulation W τ τ)
    (hW : BordismB.Hom.mk W = 𝟙 X) :
    t.stateSum (GradedLines.family (invertedCocycle α hα) f) *
        t.stateSum (GradedLines.family (invertedCocycle α hα) f) =
      t.stateSum (GradedLines.family (invertedCocycle α hα) f) :=
  stateSum_cylinder_mul_self (isTuraevViroTQFT_dwTQFT hα f) t hW

/-- **The torus.**  For the vector spaces graded by the permutations of three letters the space of
the torus has dimension eight, the number of the simple objects of the centre. -/
theorem finrank_obj_torus_perm (f : Fin 6 ≃ Equiv.Perm (Fin 3))
    {T : BordismB.TQFT 2 (ModuleCat.{0} ℂ)}
    (hT : IsTuraevViroTQFT (GradedLines.family (invertedCocycle _ isMulCocycle₃_one) f) T) :
    Module.finrank ℂ (T.obj BordismB.flatTorus) = 8 := by
  obtain ⟨e⟩ := nonempty_linearEquiv_obj hT (isTuraevViroTQFT_dwTQFT isMulCocycle₃_one f) _
  exact e.finrank_eq.trans FiniteGauge.StateSpace₃.finrank_flatTorus_of_one_perm_three

end GaugeTheory

section Lines

/-- **Non-example.**  The trivial theory is the Turaev–Viro theory of no category of graded
vector spaces of a non-trivial group, though the family of simple objects is complete and the
dimension is not zero: it gives the 3-sphere `1` and not `1 / |G|`. -/
theorem not_isTuraevViroTQFT_euler {G : Type} [Group G] [Finite G] [Nontrivial G] {n : ℕ}
    (f : Fin n ≃ G) :
    ¬ IsTuraevViroTQFT (Lines.family ℂ f) (BordismB.eulerTQFT 2 0 0) := fun h => by
  have h1 : (BordismB.eulerTQFT 2 0 0).partitionFunction (BordismB.sphere 2) = 1 := by
    let W : 𝟙_ (BordismB.ClosedOrientedManifold 2) ⟶ 𝟙_ (BordismB.ClosedOrientedManifold 2) :=
      BordismB.Hom.mk (BordismB.sphere 2)
    have hW : (BordismB.eulerTQFT 2 0 0).map W = 𝟙 _ := by
      change BordismB.eulerMap 0 0 W = _
      exact eulerMap_zero W
    change (ε (BordismB.eulerTQFT 2 0 0).toFunctor ≫ (BordismB.eulerTQFT 2 0 0).map W ≫
      Functor.OplaxMonoidal.η (BordismB.eulerTQFT 2 0 0).toFunctor).hom (1 : ℂ) = 1
    rw [hW, Category.id_comp, Functor.Monoidal.ε_η]
    rfl
  have hG := h1.symm.trans (partitionFunction_sphere h)
  rw [VecG.additiveCategoryDim_eq_card] at hG
  exact Finite.one_lt_card.ne' (Nat.cast_eq_one.1 (inv_eq_one.1 hG.symm))

/-- **Non-example.**  If the characteristic divides the order of the group, the graded vector spaces
have dimension zero and no theory is their Turaev–Viro theory. -/
theorem not_isTuraevViroTQFT_of_card_eq_zero {k : Type u} [Field k] {G : Type} [Group G] [Finite G]
    {n : ℕ} (f : Fin n ≃ G) (hG : (Nat.card G : k) = 0) (T : BordismB.TQFT 2 (ModuleCat.{u} k)) :
    ¬ IsTuraevViroTQFT (Lines.family k f) T :=
  fun h => h.2.1 ((VecG.additiveCategoryDim_eq_card ..).trans hG)

variable {k : Type u} [Field k] [CharZero k] {G : Type} [Group G] [Finite G] {n : ℕ}
  (f : Fin n ≃ G)

/-- The state sum of a triangulated cylinder over the boundary of the tetrahedron has rank one,
so gives the 2-sphere a line. -/
theorem finrank_obj_sphere_of_cylinder {T : BordismB.TQFT 2 (ModuleCat.{u} k)}
    (h : IsTuraevViroTQFT (Lines.family k f) T)
    {W : BordismB (BordismB.ClosedOrientedManifold.sphere 2)
      (BordismB.ClosedOrientedManifold.sphere 2)}
    (t : BordismTriangulation W SphereModel.surface SphereModel.surface)
    (hW : BordismB.Hom.mk W = 𝟙 (BordismB.ClosedOrientedManifold.sphere 2)) :
    Module.finrank k (T.obj (BordismB.ClosedOrientedManifold.sphere 2)) = 1 := by
  obtain ⟨-, -, -, ι, hinj, hrange, -⟩ := h
  rw [← LinearMap.finrank_range_of_inj (hinj _ SphereModel.surface), hrange _ _ W t hW]
  exact rank_stateSum_sphere f t

/-- **Example 4.6, the 2-sphere.**  For the graded vector spaces of any finite group the space
of the 2-sphere is a line. -/
theorem finrank_obj_sphere {T : BordismB.TQFT 2 (ModuleCat.{u} k)}
    (h : IsTuraevViroTQFT (Lines.family k f) T) :
    Module.finrank k (T.obj (BordismB.ClosedOrientedManifold.sphere 2)) = 1 :=
  finrank_obj_sphere_of_cylinder f h (cylinderTriangulation SphereModel.surface) rfl

end Lines

end DefectTQFT.TuraevViroSanity

end
