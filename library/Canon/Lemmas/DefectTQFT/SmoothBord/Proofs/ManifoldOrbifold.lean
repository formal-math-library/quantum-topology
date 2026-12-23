/-
The orbifold of a defect theory over the defect data of the source.
-/
import Canon.Lemmas.DefectTQFT.FamilyTheory
import Canon.Lemmas.DefectTQFT.SmoothBord.Collar.Proofs.AllTriangulations
import Canon.Lemmas.DefectTQFT.SmoothBord.Compatibility
import Canon.Lemmas.DefectTQFT.SmoothBord.Proofs.SmoothFamily

/-!
# The orbifold of a defect theory on manifolds with smooth strata

The defect data of the source consist of label sets and adjacency maps into the decorated spheres
with smooth strata. Over any such data, in every dimension, the labels that are compatible with the
adjacency maps and invariant under Pachner moves give an orbifold theory: its state spaces are the
limits of the values on the decorated duals of triangulations.

## Main definition

* `DefectTQFT.DualLabels.HasDualModels.IsOrbifoldTheory`: the orbifold theories.

## Main result

* `DefectTQFT.ManifoldDefectData.exists_orbifoldTheory`: the orbifold theory exists.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

noncomputable section

namespace DefectTQFT

open DualLabels.HasDualModels (unitState)

universe u w

/-- A map into a vector space that is fixed by an endomorphism factors through an injective map with
the image of the endomorphism. -/
theorem existsUnique_comp_eq {k : Type w} [Field k] {V E E' : ModuleCat.{w} k} {i : E ⟶ E'}
    {p : E' ⟶ E'} {f : V ⟶ E'} (hi : Function.Injective i.hom)
    (hp : LinearMap.range i.hom = LinearMap.range p.hom) (hf : f ≫ p = f) : ∃! g, g ≫ i = f := by
  have hmem (v) : f.hom v ∈ LinearMap.range i.hom := by
    rw [hp, ← hf]
    exact LinearMap.mem_range_self _ _
  have : Mono i := (ModuleCat.mono_iff_injective i).2 hi
  refine existsUnique_of_exists_of_unique ⟨ModuleCat.ofHom ((LinearEquiv.ofInjective i.hom
    hi).symm.toLinearMap ∘ₗ f.hom.codRestrict _ hmem), ?_⟩ fun g g' hg hg' =>
      (cancel_mono i).1 (hg.trans hg'.symm)
  ext v
  exact congrArg Subtype.val ((LinearEquiv.ofInjective i.hom hi).apply_symm_apply _)

theorem comp_map_inv_comp {C E : Type*} [Category C] [Category E] {Z : C ⥤ E} {x y x' : C}
    (a : x ≅ y) (b : x ⟶ x') {I U : E} {e : I ⟶ U} {i : U ⟶ Z.obj y} {z : I ⟶ Z.obj x}
    (h : e ≫ i = z ≫ Z.map a.hom) : e ≫ i ≫ Z.map (a.inv ≫ b) = z ≫ Z.map b := by
  rw [← Category.assoc, h, Category.assoc, ← Z.map_comp, Iso.hom_inv_id_assoc]

/-- The closed theory `T` is the orbifold of the defect theory `Z` by the labels `A`, which decorate
the duals of triangulations. A triangulation with smoothed coordinates has a dual with smooth
strata, and every triangulation has such coordinates. The maps `ι` take the state space of each
closed manifold to the values of `Z` on the duals of its triangulations. -/
structure DualLabels.HasDualModels.IsOrbifoldTheory {m : ℕ} {L : Fin (m + 2) → Type u}
    {F : (adjacencyLevel.{u} (m + 1)).Maps L} {A : DualLabels L} (hA : A.HasDualModels F)
    {k : Type w} [Field k] (Z : DecoratedClosed F ⥤ ModuleCat.{w} k) [Z.Braided]
    (T : BordismB.TQFT m (ModuleCat.{w} k))
    (ι : ∀ {X : BordismB.ClosedOrientedManifold m} (s : SmoothedTriangulation X),
      T.obj X ⟶ Z.obj (s.dual hA)) : Prop where
  /-- Every closed manifold has an ordered triangulation. -/
  nonempty : ∀ X : BordismB.ClosedOrientedManifold m, Nonempty (OrderedTriangulation X)
  /-- Every ordered triangulation of a closed manifold has smoothed coordinates. -/
  exists_smoothed : ∀ {X : BordismB.ClosedOrientedManifold m} (τ : OrderedTriangulation X),
    ∃ s : SmoothedTriangulation X, s.toOrderedTriangulation = τ
  /-- Every bordism has an ordered triangulation with given ones of its ends. -/
  nonempty_bordism : ∀ {X Y : BordismB.ClosedOrientedManifold m} (W : BordismB X Y)
    (τ₁ : OrderedTriangulation X) (τ₂ : OrderedTriangulation Y),
    Nonempty (BordismTriangulation W τ₁ τ₂)
  /-- Every such triangulation has smoothed coordinates with given ones at the ends. -/
  exists_smoothedBordism : ∀ {X Y : BordismB.ClosedOrientedManifold m} {W : BordismB X Y}
    {s : SmoothedTriangulation X} {t : SmoothedTriangulation Y}
    (τ : BordismTriangulation W s.toOrderedTriangulation t.toOrderedTriangulation),
    ∃ u : SmoothedBordism W s t, u.toBordismTriangulation = τ
  /-- The value of `Z` on the dual of a bordism depends only on the class of the bordism and on the
  triangulations of its ends. -/
  map_dual_eq : ∀ {X Y : BordismB.ClosedOrientedManifold m} {W W' : BordismB X Y}
    {s : SmoothedTriangulation X} {t : SmoothedTriangulation Y} (u : SmoothedBordism W s t)
    (u' : SmoothedBordism W' s t), @Eq (X ⟶ Y) (BordismB.Hom.mk W) (BordismB.Hom.mk W') →
      Z.map (u.dual hA).toHom = Z.map (u'.dual hA).toHom
  /-- On a cylinder with one triangulation at both ends it is an idempotent, whose image is that of
  the injective map `ι`. -/
  idempotent : ∀ {X : BordismB.ClosedOrientedManifold m} {C : BordismB X X}
    {s : SmoothedTriangulation X} (u : SmoothedBordism C s s),
    @Eq (X ⟶ X) (BordismB.Hom.mk C) (𝟙 X) →
      Z.map (u.dual hA).toHom ≫ Z.map (u.dual hA).toHom = Z.map (u.dual hA).toHom ∧
        Function.Injective (ι s).hom ∧
          LinearMap.range (ι s).hom = LinearMap.range (Z.map (u.dual hA).toHom).hom
  /-- The state space of a manifold is the limit of the values of `Z` on its duals, along the
  cylinders between all its triangulations. -/
  existsUnique_iff : ∀ {X : BordismB.ClosedOrientedManifold m} {V : ModuleCat.{w} k}
    (f : ∀ s : SmoothedTriangulation X, V ⟶ Z.obj (s.dual hA)),
    (∃! g : V ⟶ T.obj X, ∀ s, g ≫ ι s = f s) ↔
      ∀ {C : BordismB X X} {s t : SmoothedTriangulation X} (u : SmoothedBordism C s t),
        @Eq (X ⟶ X) (BordismB.Hom.mk C) (𝟙 X) → f s ≫ Z.map (u.dual hA).toHom = f t
  /-- The maps `ι` carry the value of `T` on a bordism to that of `Z` on the dual of each of its
  triangulations. -/
  map_comp : ∀ {X Y : BordismB.ClosedOrientedManifold m} {W : BordismB X Y}
    {s : SmoothedTriangulation X} {t : SmoothedTriangulation Y} (u : SmoothedBordism W s t),
    T.map (BordismB.Hom.mk W) ≫ ι t = ι s ≫ Z.map (u.dual hA).toHom
  /-- They carry the unit of `T` to that of `Z`. -/
  unit_comp : ∀ s : SmoothedTriangulation (𝟙_ (BordismB.ClosedOrientedManifold m)),
    letI := T.laxBraided
    ε T.toFunctor ≫ ι s = ε Z ≫ Z.map (hA.unitIso s).hom
  /-- They carry the products of `T` to those of `Z`. -/
  tensor_comp : ∀ {X Y : BordismB.ClosedOrientedManifold m} (s : SmoothedTriangulation X)
    (t : SmoothedTriangulation Y),
    letI := T.laxBraided
    μ T.toFunctor X Y ≫ ι (s.sum t) = (ι s ⊗ₘ ι t) ≫ μ Z _ _ ≫ Z.map (s.dualSum t hA).hom
  /-- The value of `T` on a closed manifold is that of `Z` on the dual of each of its
  triangulations. -/
  map_closed : ∀ {W : BordismB (𝟙_ (BordismB.ClosedOrientedManifold m)) (𝟙_ _)}
    {s t : SmoothedTriangulation (𝟙_ (BordismB.ClosedOrientedManifold m))}
    (u : SmoothedBordism W s t),
    letI := T.laxBraided
    letI := T.isIso_ε
    ε T.toFunctor ≫ T.map (BordismB.Hom.mk W) ≫ inv (ε T.toFunctor) =
      ε Z ≫ Z.map ((hA.unitIso s).hom ≫ (u.dual hA).toHom ≫ (hA.unitIso t).inv) ≫
        Functor.OplaxMonoidal.η Z

/-- **The generalised orbifold of a defect theory is a closed theory**, over all defect data `E` of
the source and in every dimension `n = m + 1`. The defect theory `Z` is defined on the topological
manifolds with decorated smooth strata. The labels `A` are compatible with the adjacency maps, so
they decorate the duals of triangulations, and `Z` takes the same value on the two decorated balls
of each Pachner move. -/
theorem ManifoldDefectData.exists_orbifoldTheory {m : ℕ} {k : Type w} [Field k]
    {E : ManifoldDefectData.{u} (m + 1)} (Z : DecoratedClosed E.adjacency ⥤ ModuleCat.{w} k)
    [Z.Braided] {A : DualLabels E.Label} (hE : A.IsCompatible E.adjacency)
    (hZ : DualLabels.IsInvariant hE.hasDualModels Z) :
    ∃ (T : BordismB.TQFT m (ModuleCat.{w} k))
      (ι : ∀ {X : BordismB.ClosedOrientedManifold m} (s : SmoothedTriangulation X),
        T.obj X ⟶ Z.obj (s.dual hE.hasDualModels)),
      hE.hasDualModels.IsOrbifoldTheory Z T ι := by
  set hA := hE.hasDualModels
  have hinv : hA.family.IsInvariant Z := by
    rintro X Y f s t φ φ' ⟨W, u, -, rfl, rfl⟩ ⟨W', u', -, e, rfl⟩
    exact u.map_dual_eq_of_mk_eq hZ u' e.symm
  obtain ⟨T, ι, h₁, h₂, h₃, h₄⟩ := hA.tensorData.exists_closedTheory hinv hA.triangulates_braiding
  let := T.laxBraided
  let := T.isIso_ε
  have hex {X Y : BordismB.ClosedOrientedManifold m} (W : BordismB X Y)
      (s : SmoothedTriangulation X) (t : SmoothedTriangulation Y) :
      Nonempty (SmoothedBordism W s t) := by
    obtain ⟨t, -⟩ := exists_bordismTriangulation W s.toOrderedTriangulation t.toOrderedTriangulation
    exact ⟨t.exists_smoothedBordism.choose⟩
  have hbord {X Y : BordismB.ClosedOrientedManifold m} {W : BordismB X Y}
      {s : SmoothedTriangulation X} {t : SmoothedTriangulation Y} (u : SmoothedBordism W s t) :
      T.map (BordismB.Hom.mk W) ≫ ι t = ι s ≫ Z.map (u.dual hA).toHom := by
    obtain ⟨φ, h⟩ := hA.family.exists_triangulates (BordismB.Hom.mk W : X ⟶ Y) s t
    obtain ⟨W', u', -, e, rfl⟩ := id h
    exact (h₂ h).trans (congrArg (ι s ≫ ·) (u'.map_dual_eq_of_mk_eq hZ u e))
  have hcyl {X : BordismB.ClosedOrientedManifold m} {C : BordismB X X}
      {s t : SmoothedTriangulation X} (u : SmoothedBordism C s t)
      (hC : @Eq (X ⟶ X) (BordismB.Hom.mk C) (𝟙 X)) : ι s ≫ Z.map (u.dual hA).toHom = ι t :=
    (hbord u).symm.trans ((congrArg (T.map · ≫ ι t) hC).trans
      ((congrArg (· ≫ ι t) (T.map_id X)).trans (Category.id_comp _)))
  have hidem {X : BordismB.ClosedOrientedManifold m} {C : BordismB X X}
      {s : SmoothedTriangulation X} (u : SmoothedBordism C s s)
      (hC : @Eq (X ⟶ X) (BordismB.Hom.mk C) (𝟙 X)) :
      Z.map (u.dual hA).toHom ≫ Z.map (u.dual hA).toHom = Z.map (u.dual hA).toHom ∧
        Function.Injective (ι s).hom ∧
          LinearMap.range (ι s).hom = LinearMap.range (Z.map (u.dual hA).toHom).hom := by
    obtain ⟨φ, h⟩ := hA.family.exists_triangulates (𝟙 X) s s
    obtain ⟨W', u', -, e, rfl⟩ := id h
    rw [u.map_dual_eq_of_mk_eq hZ u' (hC.trans e.symm)]
    exact h₁ h
  have hunit (s : SmoothedTriangulation (𝟙_ (BordismB.ClosedOrientedManifold m))) :
      ε T.toFunctor ≫ ι s = ε Z ≫ Z.map (hA.unitIso s).hom := by
    obtain ⟨u⟩ := hex (BordismB.cylinder _) unitState s
    have : IsEmpty (BordismB.cylinder (𝟙_ (BordismB.ClosedOrientedManifold m))).carrier :=
      EmptyModel.isEmpty_cylinder m
    rw [← hcyl u rfl, hA.toHom_dual_of_isEmpty u]
    exact comp_map_inv_comp (hA.unitIso unitState) _ h₃
  refine ⟨T, ι, nonempty_orderedTriangulation, fun τ => τ.exists_smoothedTriangulation,
    fun W τ₁ τ₂ => ⟨(exists_bordismTriangulation W τ₁ τ₂).choose⟩,
    fun τ => τ.exists_smoothedBordism, fun u u' h => u.map_dual_eq_of_mk_eq hZ u' h, hidem,
    fun {X V} f => ⟨fun ⟨g, hg, _⟩ C s t u hC => ?_, fun hf => ?_⟩, hbord, hunit, h₄,
    fun {W s t} u => ?_⟩
  · exact ((congrArg (· ≫ Z.map _) (hg s).symm).trans (Category.assoc _ _ _)).trans
      ((congrArg (g ≫ ·) (hcyl u hC)).trans (hg t))
  · obtain ⟨s⟩ := hA.family.nonempty X
    obtain ⟨u⟩ := hex (BordismB.cylinder X) s s
    obtain ⟨-, hi, hr⟩ := hidem u rfl
    obtain ⟨g, hg, hg'⟩ := existsUnique_comp_eq hi hr (hf u rfl)
    refine ⟨g, fun t => ?_, fun g' hg => hg' g' (hg s)⟩
    obtain ⟨v⟩ := hex (BordismB.cylinder X) s t
    exact (congrArg (g ≫ ·) (hcyl v rfl).symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ Z.map _) hg).trans (hf v rfl)))
  · have h := conj_eq_of_sections (ε T.toFunctor) (hunit s) (hunit t)
      (η := Z.map (hA.unitIso t).inv ≫ Functor.OplaxMonoidal.η Z) ?_ (hbord u)
    · rw [h, Z.map_comp, Z.map_comp, Category.assoc, Category.assoc]
      exact Category.assoc _ _ _
    · rw [Category.assoc, ← Z.map_comp_assoc, Iso.hom_inv_id, Z.map_id, Category.id_comp]
      exact Functor.Monoidal.ε_η Z

end DefectTQFT

end
