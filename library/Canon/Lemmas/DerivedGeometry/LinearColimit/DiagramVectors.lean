import Canon.Lemmas.DerivedGeometry.LinearColimit.NormalisedClasses
import Canon.Lemmas.InfinityCat.FiniteStages.Singles

/-!
# Families of vectors of a diagram of modules

A formal coproduct of objects mapped to modules has the sum of the modules. Finite families of
its vectors are a finitary functor, and on the simplicial formal coproduct of the first vertices
of a diagram they are the families of chains of the diagram.

* `DerivedGeometry.vectorsFunctor W ι`, with `DerivedGeometry.isFinitary_vectorsFunctor`.
* `DerivedGeometry.diagramFormal p`, with `DerivedGeometry.values_vectorsFunctor_map`.
-/

universe u

open CategoryTheory Limits Opposite Simplicial InfinityCat

noncomputable section

namespace DerivedGeometry

variable {𝔄 : Type} [Category.{u} 𝔄] {k : Type u} [Field k] (W : 𝔄 ⥤ ModuleCat.{u} k)

/-- The basis of the sum of the modules of a formal coproduct. -/
abbrev FormalBasis (X : FormalCoproduct.{u} 𝔄) : Type u :=
  Σ i : X.I, Module.Free.ChooseBasisIndex k (W.obj (X.obj i))

/-- The inclusion of the module of a member in the sum. -/
def formalIncl (X : FormalCoproduct.{u} 𝔄) (i : X.I) :
    W.obj (X.obj i) →ₗ[k] FormalBasis W X →₀ k :=
  Finsupp.lmapDomain k k (Sigma.mk i) ∘ₗ
    (Module.Free.chooseBasis k (W.obj (X.obj i))).repr.toLinearMap

theorem formalIncl_basis {X : FormalCoproduct.{u} 𝔄} (b : FormalBasis W X) :
    formalIncl W X b.1 (Module.Free.chooseBasis k _ b.2) = Finsupp.single b 1 := by
  simp [formalIncl, Finsupp.mapDomain_single]

/-- Linear maps out of the sum that agree on every member are equal. -/
theorem formal_hom_ext {X : FormalCoproduct.{u} 𝔄} {M : Type u} [AddCommGroup M] [Module k M]
    {f g : (FormalBasis W X →₀ k) →ₗ[k] M}
    (h : ∀ i v, f (formalIncl W X i v) = g (formalIncl W X i v)) : f = g :=
  Finsupp.lhom_ext' fun b => LinearMap.ext_ring (by
    refine (congrArg f (formalIncl_basis W b).symm).trans ?_
    exact (h b.1 _).trans (congrArg g (formalIncl_basis W b)))

/-- A map of formal coproducts on the sums. -/
def formalPush {X Y : FormalCoproduct.{u} 𝔄} (f : X ⟶ Y) :
    (FormalBasis W X →₀ k) →ₗ[k] FormalBasis W Y →₀ k :=
  Finsupp.linearCombination k fun b =>
    formalIncl W Y (f.f b.1) (W.map (f.φ b.1) (Module.Free.chooseBasis k _ b.2))

theorem formalPush_incl {X Y : FormalCoproduct.{u} 𝔄} (f : X ⟶ Y) (i : X.I)
    (v : W.obj (X.obj i)) :
    formalPush W f (formalIncl W X i v) = formalIncl W Y (f.f i) (W.map (f.φ i) v) := by
  suffices h : formalPush W f ∘ₗ formalIncl W X i = formalIncl W Y (f.f i) ∘ₗ (W.map (f.φ i)).hom
    from LinearMap.congr_fun h v
  refine (Module.Free.chooseBasis k (W.obj (X.obj i))).ext fun b => ?_
  refine (congrArg (formalPush W f) (formalIncl_basis W ⟨i, b⟩)).trans ?_
  exact (Finsupp.linearCombination_single _ _ _).trans (one_smul _ _)

/-- Families over `ι` of vectors of the sums. -/
def vectorsFunctor (ι : Type) : FormalCoproduct.{u} 𝔄 ⥤ Type u where
  obj X := ι → FormalBasis W X →₀ k
  map f := ↾fun x i => formalPush W f (x i)
  map_id X := by
    refine ConcreteCategory.hom_ext _ _ fun x => funext fun i => ?_
    have h : formalPush W (𝟙 X) = LinearMap.id := formal_hom_ext W fun j v => by
      refine (formalPush_incl W (𝟙 X) j v).trans (congrArg (formalIncl W X j) ?_)
      exact ConcreteCategory.congr_hom (W.map_id (X.obj j)) v
    exact LinearMap.congr_fun h (x i)
  map_comp {X Y Z} f g := by
    refine ConcreteCategory.hom_ext _ _ fun x => funext fun i => ?_
    have h : formalPush W (f ≫ g) = formalPush W g ∘ₗ formalPush W f :=
      formal_hom_ext W fun j v => by
        refine (formalPush_incl W (f ≫ g) j v).trans ?_
        refine Eq.trans ?_ ((congrArg (formalPush W g) (formalPush_incl W f j v)).trans
          (formalPush_incl W g (f.f j) _)).symm
        exact congrArg (formalIncl W Z (g.f (f.f j)))
          (ConcreteCategory.congr_hom (W.map_comp (f.φ j) (g.φ (f.f j))) v)
    exact LinearMap.congr_fun h (x i)

theorem formalPush_restrictι (X : FormalCoproduct.{u} 𝔄) {κ : Type u} (s : κ → X.I) :
    formalPush W (FiniteStages.restrictι X s) =
      Finsupp.lmapDomain k k fun b : FormalBasis W (FiniteStages.restrict X s) =>
        (⟨s b.1, b.2⟩ : FormalBasis W X) :=
  Finsupp.lhom_ext' fun b => LinearMap.ext_ring (by
    refine (Finsupp.linearCombination_single _ _ _).trans ((one_smul _ _).trans ?_)
    refine Eq.trans ?_ Finsupp.mapDomain_single.symm
    refine Eq.trans ?_ (formalIncl_basis W (X := X) ⟨s b.1, b.2⟩)
    exact congrArg (formalIncl W X (s b.1)) (ConcreteCategory.congr_hom (W.map_id _) _))

open Classical in
/-- Finite families of vectors involve finitely many members. -/
theorem isFinitary_vectorsFunctor (ι : Type) [Finite ι] :
    FiniteStages.IsFinitary (vectorsFunctor W ι) where
  exists_stage {X} x₀ := by
    obtain ⟨x, rfl⟩ : ∃ x : ι → FormalBasis W X →₀ k, x = x₀ := ⟨x₀, rfl⟩
    let _ := Fintype.ofFinite ι
    let F : Finset X.I := Finset.univ.biUnion fun i => (x i).support.image Sigma.fst
    let s := FiniteStages.finsetLabel F
    let g : FormalBasis W (FiniteStages.restrict X s) → FormalBasis W X :=
      fun b => ⟨s b.1, b.2⟩
    have hg : Function.Injective g := fun ⟨j, b⟩ ⟨j', b'⟩ h => by
      obtain rfl : j = j' := FiniteStages.injective_finsetLabel F (congrArg Sigma.fst h)
      exact congrArg (Sigma.mk j) (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
    refine ⟨⟨F.card, s, fun i => (x i).comapDomain g hg.injOn⟩, funext fun i => ?_⟩
    refine (LinearMap.congr_fun (formalPush_restrictι W X s) _).trans ?_
    refine Finsupp.mapDomain_comapDomain g hg (x i) fun b hb => ?_
    obtain ⟨t, c⟩ := b
    have ht : t ∈ F := Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
      Finset.mem_image.2 ⟨⟨t, c⟩, hb, rfl⟩⟩
    obtain ⟨l, hl⟩ : t ∈ Set.range s := (FiniteStages.range_finsetLabel F).symm.subset ht
    subst hl
    exact ⟨⟨l, c⟩, rfl⟩
  injective {X m} s hs := fun x y h => funext fun i => by
    have h' : formalPush W (FiniteStages.restrictι X s) (x i) =
        formalPush W (FiniteStages.restrictι X s) (y i) := congrFun h i
    rw [formalPush_restrictι] at h'
    refine Finsupp.mapDomain_injective (fun ⟨j, b⟩ ⟨j', b'⟩ hb => ?_) h'
    obtain rfl : j = j' := hs (congrArg Sigma.fst hb)
    exact congrArg (Sigma.mk j) (eq_of_heq (Sigma.mk.inj_iff.1 hb).2)

variable {K : SSet.{u}} (p : K ⟶ nerve 𝔄)

theorem map_eq_eqToHom {D : Type u} [Category.{0} D] (F : D ⥤ 𝔄) {x y : D} (g : x ⟶ y)
    (h : x = y) (hg : g = eqToHom h) : F.map g = eqToHom (congrArg F.obj h) := by
  subst hg
  exact eqToHom_map F h

/-- The simplicial formal coproduct of the first vertices of a diagram. -/
def diagramFormal : SimplexCategoryᵒᵖ ⥤ FormalCoproduct.{u} 𝔄 where
  obj n := ⟨K.obj n, fun σ => firstVertex p (K.elementsMk n σ)⟩
  map {n m} θ := ⟨fun σ => K.map θ σ, fun σ => (firstVertexFunctor p).map
    (CategoryOfElements.homMk (K.elementsMk n σ) (K.elementsMk m (K.map θ σ)) θ rfl)⟩
  map_id n := FormalCoproduct.hom_ext (funext fun σ => Functor.map_id_apply K n σ) fun σ => by
    change (firstVertexFunctor p).map _ ≫ eqToHom _ = 𝟙 _
    have h : K.elementsMk n σ = K.elementsMk n (K.map (𝟙 n) σ) :=
      congrArg (K.elementsMk n) (Functor.map_id_apply K n σ).symm
    have hg : CategoryOfElements.homMk (K.elementsMk n σ) (K.elementsMk n (K.map (𝟙 n) σ))
        (𝟙 n) rfl = eqToHom h :=
      Subtype.ext (eqToHom_map (CategoryOfElements.π K) h).symm
    exact (congrArg (fun f => f ≫ eqToHom _) (map_eq_eqToHom (firstVertexFunctor p) _ h hg)).trans
      (eqToHom_trans _ _)
  map_comp {n m l} θ θ' := FormalCoproduct.hom_ext
    (funext fun σ => Functor.map_comp_apply K θ θ' σ) fun σ => by
      change (firstVertexFunctor p).map _ ≫ eqToHom _ =
        (firstVertexFunctor p).map _ ≫ (firstVertexFunctor p).map _
      have h : K.elementsMk l (K.map (θ ≫ θ') σ) = K.elementsMk l (K.map θ' (K.map θ σ)) :=
        congrArg (K.elementsMk l) (Functor.map_comp_apply K θ θ' σ)
      rw [← (firstVertexFunctor p).map_comp,
        show eqToHom _ = (firstVertexFunctor p).map (eqToHom h) from
          (eqToHom_map (firstVertexFunctor p) h).symm, ← (firstVertexFunctor p).map_comp]
      refine congrArg (firstVertexFunctor p).map (Subtype.ext ?_)
      exact (congrArg ((θ ≫ θ') ≫ ·) (eqToHom_map (CategoryOfElements.π K) h)).trans
        (Category.comp_id _)

theorem preservesStart_diagramFormal : FiniteStages.PreservesStart (diagramFormal p) :=
  fun _ h _ => isIso_firstVertexMap p _ h

theorem indexSet_diagramFormal : FiniteStages.indexSet (diagramFormal p) = K :=
  rfl

/-- The families of vectors of the first vertices restrict as the chains of the diagram. -/
theorem values_vectorsFunctor_map (ι : Type) {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m)
    (x : ι → DiagramBasis p W n →₀ k) :
    (FiniteStages.values (vectorsFunctor W ι) (diagramFormal p)).map θ x =
      fun i => diagramModuleMap p W θ (x i) :=
  rfl

end DerivedGeometry
