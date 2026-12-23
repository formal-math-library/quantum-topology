import Canon.Lemmas.DerivedGeometry.AffineDescent.ConeAlgebra

/-!
# The diagram with the algebra of cones at the apex

A coherent diagram of semifree algebras on a category equivalent to a small one extends to an
initial object so that the algebra there maps onto the algebra of cones of the extended diagram,
with acyclic kernel, through the chains from that object.

## Main definitions and results

* `DerivedGeometry.unitDiagram.IsConeResolution`;
* `DerivedGeometry.unitDiagram.exists_coneResolvedDiagram`.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory InfinityCat CoherentNerve

namespace DerivedGeometry.unitDiagram

variable {k : Type u} [CommRing k] {Q : Type (u + 1)} [Category.{u + 1} Q]

section

variable (c : nerve Q ⟶ DGAlgebra k) {P : Type u} [Category.{u} P] (w : P ⥤ Q)

/-- Simplices on the cones of chains resolve the algebra of cones: they have the apex `C`, whose
chains to the members act through a map to the algebra of cones that is surjective in each
degree and has acyclic kernel. -/
def IsConeResolution (C : (semifreeAlgebras k).Obj)
    (T : ∀ {n : ℕ}, ComposableArrows P n → (DGAlgebra k).obj (op ⦋n + 1⦌)) : Prop :=
  ∃ q : C.1 ⟶ coneAlgebra c w,
    (∀ m, ∀ y ∈ (coneAlgebra c w).obj.deg m, ∃ x ∈ C.1.obj.deg m, q.hom.toAlgHom x = y) ∧
    (∀ m, ∀ x ∈ C.1.obj.deg m, q.hom.toAlgHom x = 0 → C.1.obj.d x = 0 →
      ∃ y ∈ C.1.obj.deg (m + 1), q.hom.toAlgHom y = 0 ∧ C.1.obj.d y = x) ∧
    ∀ {n : ℕ} (σ : ComposableArrows P n) (j : Level.{u} n) (d : SimplexCategoryᵒᵖ)
      (s : (Chains (CoherentNerve.apex n) (aboveApex n j)).obj d),
      (⟨_, _, ((show EnrichedFunctor SSet.{u} (SimplicialThickening (Level.{u} (n + 1)))
          (semifreeAlgebras k).Obj from T σ).map
            ⟨CoherentNerve.apex n⟩ ⟨aboveApex n j⟩).app d s⟩ :
        Σ X Y : (semifreeAlgebras k).Obj, (sHom X Y).obj d) =
          ⟨C, algebra c w (σ.obj j.down), (mapsUnderFormsEquiv C.1 (algebra c w (σ.obj j.down)).1
            d).symm (q ≫ (coneDegrees c w).connective.eval
              ⟨n, ⟨σ, trivial⟩, j, d, pointSimplex d, s⟩)⟩

/-- The cones built from the algebra of cones resolve it. -/
theorem isConeResolution_apexCone [Algebra ℚ k] :
    IsConeResolution c w (apexAlgebra c w) (fun σ => apexCone c w σ) :=
  ⟨resolutionProj (coneAlgebra c w),
    CellExtension.Factorization.exists_proj_eq _
      fun _ hm _ ha => (coneDegrees c w).connective_eq_zero_of_neg hm ha,
    CellExtension.Factorization.exists_primitive _ groundAlgebra_deg_eq_zero,
    fun σ j d s => congrArg
      (fun v => (⟨_, _, v⟩ : Σ X Y : (semifreeAlgebras k).Obj, (sHom X Y).obj d))
      ((exists_coneChainDiagram c w σ).choose_spec.2 j d s)⟩

end

/-- A natural family of simplices on the chains of a small category. -/
structure ChainSimplices (k : Type u) [CommRing k] (P : Type u) [Category.{u} P] where
  /-- The simplices. -/
  simplex : ∀ {n : ℕ}, ComposableArrows P n → (DGAlgebra k).obj (op ⦋n⦌)
  /-- They are natural in the chain. -/
  simplex_comap : ∀ {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (σ : ComposableArrows P n),
    (DGAlgebra k).map f.op (simplex σ) =
      simplex (σ.whiskerLeft (SimplexCategory.toCat.map f).toFunctor)

variable {P : Type u} [Category.{u} P]

/-- Families with the same simplices are equal. -/
theorem ChainSimplices.ext_simplex {F G : ChainSimplices k P}
    (h : ∀ (n : ℕ) (σ : ComposableArrows P n), F.simplex σ = G.simplex σ) : F = G := by
  obtain ⟨f, _⟩ := F
  obtain ⟨g, _⟩ := G
  congr
  funext n σ
  exact h n σ

/-- The map out of the nerve of a lifted copy of the small category. -/
noncomputable def ChainSimplices.toMap (F : ChainSimplices k P) :
    nerve (AsSmall.{u + 1} P) ⟶ DGAlgebra k where
  app n := ↾fun x => F.simplex (x ⋙ AsSmall.down : ComposableArrows P n.unop.len)
  naturality {n m} f := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    exact (F.simplex_comap f.unop (x ⋙ AsSmall.down : ComposableArrows P n.unop.len)).symm

/-- The simplices of a diagram along a functor. -/
noncomputable def ChainSimplices.ofMap (c : nerve Q ⟶ DGAlgebra k) (w : P ⥤ Q) :
    ChainSimplices k P where
  simplex {n} σ := c.app (op ⦋n⦌) (σ ⋙ w)
  simplex_comap f σ := (NatTrans.naturality_apply c f.op (σ ⋙ w : ComposableArrows Q _)).symm

-- The two sides agree only after all definitions are unfolded.
set_option maxHeartbeats 400000 in
/-- A diagram and its simplices along a functor have the same cone resolutions. -/
theorem isConeResolution_toMap_iff (c : nerve Q ⟶ DGAlgebra k) (w : P ⥤ Q)
    (C : (semifreeAlgebras k).Obj)
    (T : ∀ {n : ℕ}, ComposableArrows P n → (DGAlgebra k).obj (op ⦋n + 1⦌)) :
    IsConeResolution (ChainSimplices.ofMap c w).toMap (AsSmall.up : P ⥤ AsSmall.{u + 1} P) C T ↔
      IsConeResolution c w C T := by
  with_unfolding_all rfl

/-- **The extension of a diagram by a resolution of its algebra of cones.** -/
theorem exists_coneResolvedDiagram [Algebra ℚ k] (c : nerve Q ⟶ DGAlgebra k) (e' : Q ⥤ P)
    (u' : P ⥤ Q) (h : e' ⋙ u' = 𝟭 Q) (h' : u' ⋙ e' = 𝟭 P) :
    ∃ (C : (semifreeAlgebras k).Obj) (c' : nerve (WithInitial Q) ⟶ DGAlgebra k),
      (∀ (n : ℕ) (x : ComposableArrows Q n),
        c'.app (op ⦋n⦌) (x ⋙ WithInitial.incl) = c.app (op ⦋n⦌) x) ∧
      c'.app (op ⦋0⦌) (ComposableArrows.mk₀ .star) = algebraVertex C ∧
      IsConeResolution c' (WithInitial.incl ⋙ WithInitial.map u') C
        (fun σ => c'.app _ (apexChain σ ⋙ WithInitial.map u')) := by
  obtain ⟨S, hS, hSa, hSv⟩ := exists_apexExtension c u'
  let c' : nerve (WithInitial Q) ⟶ DGAlgebra k :=
    { app := fun n => ↾fun x => S (x ⋙ WithInitial.map e' :
        ComposableArrows (WithInitial P) n.unop.len)
      naturality := fun n m f => by
        refine ConcreteCategory.hom_ext _ _ fun x => ?_
        exact (hS f.unop (x ⋙ WithInitial.map e' :
          ComposableArrows (WithInitial P) n.unop.len)).symm }
  have hincl : ∀ (n : ℕ) (σ : ComposableArrows P n),
      S (σ ⋙ WithInitial.incl) = c.app (op ⦋n⦌) (σ ⋙ u') := fun n σ => by
    rw [← whiskerLeft_apexChain σ, ← hS, hSa]
    exact map_δ_apexCone c u' σ
  have hround : WithInitial.map u' ⋙ WithInitial.map e' = 𝟭 (WithInitial P) := by
    have hobj : ∀ p, e'.obj (u'.obj p) = p := fun p => Functor.congr_obj h' p
    refine CategoryTheory.Functor.ext
      (fun X => match X with
        | .of p => congrArg WithInitial.of (hobj p)
        | .star => rfl) fun X Y g => ?_
    match X, Y, g with
    | .of p, .of q, g =>
      refine (congrArg (WithInitial.incl.map) (Functor.congr_hom h' g)).trans ?_
      simp only [Functor.map_comp, eqToHom_map]
      rfl
    | .star, Y, g => exact WithInitial.starInitial.hom_ext _ _
  refine ⟨apexAlgebra c u', c', fun n x => ?_, ?_, ?_⟩
  · refine (hincl n (x ⋙ e')).trans ?_
    exact congrArg (fun G : Q ⥤ Q => c.app (op ⦋n⦌) (x ⋙ G : ComposableArrows Q n)) h
  · refine Eq.trans ?_ hSv
    exact congrArg S (ComposableArrows.ext₀ rfl)
  · have hF : ChainSimplices.ofMap c' (WithInitial.incl ⋙ WithInitial.map u') =
        ChainSimplices.ofMap c u' := by
      have : ∀ (n : ℕ) (σ : ComposableArrows P n),
          c'.app (op ⦋n⦌) (σ ⋙ WithInitial.incl ⋙ WithInitial.map u') =
            c.app (op ⦋n⦌) (σ ⋙ u') := fun n σ =>
        (congrArg (fun G : WithInitial P ⥤ WithInitial P => S (σ ⋙ WithInitial.incl ⋙ G))
          hround).trans (hincl n σ)
      exact ChainSimplices.ext_simplex this
    have hT : (fun {n : ℕ} (σ : ComposableArrows P n) =>
        c'.app (op ⦋n + 1⦌) (apexChain σ ⋙ WithInitial.map u')) =
          fun {n : ℕ} (σ : ComposableArrows P n) => apexCone c u' σ := by
      funext n σ
      exact (congrArg (fun G : WithInitial P ⥤ WithInitial P => S (apexChain σ ⋙ G))
        hround).trans (hSa σ)
    rw [hT]
    refine (isConeResolution_toMap_iff c' (WithInitial.incl ⋙ WithInitial.map u') _ _).1 ?_
    rw [hF]
    exact (isConeResolution_toMap_iff c u' _ _).2 (isConeResolution_apexCone c u')

end DerivedGeometry.unitDiagram
