import Canon.DerivedGeometry.DeRham
import Canon.Lemmas.DerivedGeometry.AnimatedDG.DiscreteClauses
import Canon.Lemmas.InfinityCat.Filtered.LeftLifting
import Canon.Lemmas.InfinityCat.MapEdges

/-!
# The map from a prestack to its de Rham prestack exists

The unit of `π₀ ⊣` (discrete algebras) followed by the quotients by nilradicals is a natural
transformation `A → (π₀ A)_red` of animated algebras, inducing on `π₀` the quotient by the
nilradical.  The points of a prestack form a left fibration, so this transformation lifts from
the identity of the points, which gives the natural map of the prestack to its de Rham prestack.

## Main results

* `DerivedGeometry.animatedAlgebras.exists_isReductionTransformation`
* `DerivedGeometry.Prestack.exists_isToDeRham`
-/

universe u v

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry

/-- The morphism of an invertible edge of a nerve is an isomorphism. -/
theorem isIso_homEquiv_of_isInvertibleEdge {C : Type v} [Category.{u} C]
    {x y : (nerve C) _⦋0⦌} {e : SSet.Edge x y} (h : IsInvertibleEdge e) :
    IsIso (nerve.homEquiv e) := by
  obtain ⟨g, l, ⟨s⟩, ⟨t⟩⟩ := h
  have h₁ := (nerve.homEquiv_comp s).trans (nerve.homEquiv_id _)
  have h₂ := (nerve.homEquiv_comp t).trans (nerve.homEquiv_id _)
  refine ⟨nerve.homEquiv g, h₁, ?_⟩
  rwa [show nerve.homEquiv g = nerve.homEquiv l by
    rw [← Category.id_comp (nerve.homEquiv g), ← h₂, Category.assoc, h₁, Category.comp_id]]

/-- Invertibility of the morphism of an edge depends only on the simplex. -/
theorem isIso_homEquiv_of_edge_eq {C : Type (u + 1)} [Category.{u} C]
    {a b a' b' : (nerve C : SSet.{u + 1}) _⦋0⦌} {e : SSet.Edge a b} {e' : SSet.Edge a' b'}
    (h : e.edge = e'.edge) (he : IsIso (nerve.homEquiv e)) : IsIso (nerve.homEquiv e') := by
  obtain rfl : a = a' := e.src_eq.symm.trans ((congrArg _ h).trans e'.src_eq)
  obtain rfl : b = b' := e.tgt_eq.symm.trans ((congrArg _ h).trans e'.tgt_eq)
  exact SSet.Edge.ext h ▸ he

variable {k : Type u} [CommRing k]

/-- A quotient by the nilradical stays one under isomorphisms of its source and its target. -/
theorem surjective_and_ker_eq_nilradical_conj {A B A' B' : CommAlgCat.{u} k} (i : A' ≅ A)
    (j : B ≅ B') {f : A ⟶ B}
    (h : Function.Surjective f.hom ∧ RingHom.ker f.hom = nilradical A) {g : A' ⟶ B'}
    (hg : g = i.hom ≫ f ≫ j.hom) :
    Function.Surjective g.hom ∧ RingHom.ker g.hom = nilradical A' := by
  subst hg
  have hi := ConcreteCategory.bijective_of_isIso i.hom
  have hj := ConcreteCategory.bijective_of_isIso j.hom
  refine ⟨hj.2.comp (h.1.comp hi.2), Ideal.ext fun x => ?_⟩
  have e : j.hom.hom (f.hom (i.hom.hom x)) = 0 ↔ f.hom (i.hom.hom x) = 0 :=
    ⟨fun hx => hj.1 (hx.trans (map_zero j.hom.hom).symm),
      fun hx => (congrArg _ hx).trans (map_zero j.hom.hom)⟩
  change j.hom.hom (f.hom (i.hom.hom x)) = 0 ↔ x ∈ nilradical A'
  rw [e, ← RingHom.mem_ker, h.2, mem_nilradical, mem_nilradical, IsNilpotent.map_iff hi.1]

/-- An edge of the nerve of algebras is a quotient by the nilradical if its morphism is one. -/
theorem surjective_and_ker_eq_nilradical_homEquiv
    {x y : (nerve (CommAlgCat.{u} k)) _⦋0⦌} {e : SSet.Edge x y}
    (h : Function.Surjective e.edge.hom.hom ∧
      RingHom.ker e.edge.hom.hom = nilradical e.edge.left) :
    Function.Surjective (nerve.homEquiv e).hom ∧
      RingHom.ker (nerve.homEquiv e).hom = nilradical (nerveEquiv x : CommAlgCat.{u} k) :=
  surjective_and_ker_eq_nilradical_conj (eqToIso (congrArg nerveEquiv e.src_eq.symm :))
    (eqToIso (congrArg nerveEquiv e.tgt_eq :)) h rfl

/-- If an edge of the nerve of algebras is the composite of an isomorphism and a quotient by the
nilradical, then its morphism is a quotient by the nilradical. -/
theorem surjective_and_ker_eq_nilradical_of_compStruct
    {x y z : (nerve (CommAlgCat.{u} k)) _⦋0⦌} {a : SSet.Edge x y} {b : SSet.Edge y z}
    {c : SSet.Edge x z} (s : SSet.Edge.CompStruct a b c) [IsIso (nerve.homEquiv a)]
    (h : Function.Surjective b.edge.hom.hom ∧
      RingHom.ker b.edge.hom.hom = nilradical b.edge.left) :
    Function.Surjective c.edge.hom.hom ∧
      RingHom.ker c.edge.hom.hom = nilradical c.edge.left := by
  have key := nerve.homEquiv_comp s
  have h' := surjective_and_ker_eq_nilradical_conj (asIso (nerve.homEquiv a)) (Iso.refl _)
    (surjective_and_ker_eq_nilradical_homEquiv h) (g := nerve.homEquiv c)
    (key.symm.trans (congrArg (nerve.homEquiv a ≫ ·) (Category.comp_id _).symm))
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨z, rfl⟩ := nerveEquiv.symm.surjective z
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective c
  rw [nerve.homEquiv_edgeMk] at h'
  exact h'

/-- An endofunctor isomorphic to the identity keeps quotients by nilradicals. -/
theorem surjective_and_ker_eq_nilradical_map {Φ : CommAlgCat.{u} k ⥤ CommAlgCat.{u} k}
    (e : Φ ≅ 𝟭 _) (B : CommAlgCat.{u} k) {σ : (nerve (CommAlgCat.{u} k)) _⦋1⦌}
    (hσ : σ = (nerveMap Φ).app (op ⦋1⦌)
      (ComposableArrows.mk₁ ((CommAlgCat.toReduction.{u} k).app B))) :
    Function.Surjective σ.hom.hom ∧ RingHom.ker σ.hom.hom = nilradical σ.left := by
  subst hσ
  have hq : Function.Surjective ((CommAlgCat.toReduction.{u} k).app B).hom ∧
      RingHom.ker ((CommAlgCat.toReduction.{u} k).app B).hom = nilradical B :=
    ⟨Ideal.Quotient.mkₐ_surjective k (nilradical (B : Type u)),
      Ideal.Quotient.mkₐ_ker k (nilradical (B : Type u))⟩
  exact surjective_and_ker_eq_nilradical_conj (e.app _) (e.app _).symm hq
    (NatIso.naturality_2 e ((CommAlgCat.toReduction.{u} k).app B)).symm

variable (k) in
/-- `π₀` of the discrete animated algebra of an algebra is that algebra, naturally. -/
theorem exists_functor_ofAlgebraFunctor_piZero :
    ∃ Φ : CommAlgCat.{u} k ⥤ CommAlgCat.{u} k, Nonempty (Φ ≅ 𝟭 _) ∧
      animatedAlgebras.ofAlgebraFunctor k ≫ animatedAlgebras.piZero k = nerveMap Φ := by
  let P := AlgebraPresheaf.IsProductPreserving k
  let L := P.lift (animatedAlgebras.componentsPoints k)
    (animatedAlgebras.isProductPreserving_componentsPoints k)
  have e : L ≅ AlgebraPresheaf.toPresheaves k :=
    NatIso.ofComponents (fun A => P.isoMk ((animatedAlgebras.componentsPointsIso k).app A))
      fun g => ObjectProperty.hom_ext _
        ((animatedAlgebras.componentsPointsIso k).hom.naturality g)
  refine ⟨L ⋙ AlgebraPresheaf.toAlgebra k,
    ⟨Functor.isoWhiskerRight e _ ≪≫ AlgebraPresheaf.toAlgebraPointsIso k⟩, ?_⟩
  exact (congrArg (animatedAlgebras.ofAlgebraFunctor k ≫ ·) (piZero_eq k)).trans
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ nerveMap (AlgebraPresheaf.toAlgebra k))
        (ofAlgebraFunctor_componentsModel k)).trans rfl))

namespace animatedAlgebras

/-- The unit of `π₀ ⊣` (discrete algebras) induces isomorphisms on `π₀`. -/
theorem isIso_piZero_unit (adj : InfinityCat.Adjunction (piZeroQCat k) (ofAlgebraQCat k))
    (A : (animatedAlgebras k) _⦋0⦌) :
    IsIso (nerve.homEquiv
      ((MapEdge.component adj.unit adj.ι₀_unit adj.ι₁_unit A).map (piZero k))) := by
  obtain ⟨Φ, ⟨e⟩, hΦ⟩ := exists_functor_ofAlgebraFunctor_piZero k
  have hnat : AreNaturallyEquivalent (ofAlgebraFunctor k ≫ piZero k)
      (𝟙 (nerve (CommAlgCat.{u} k) : SSet.{u + 1})) := by
    rw [hΦ]
    exact CoherentNerve.areNaturallyEquivalent_nerveMap e
  obtain ⟨η⟩ := hnat.nonempty_iso_hoFunctor
  rw [hoFunctor.map_comp, hoFunctor.map_id] at η
  have hε : IsInvertibleTransformation adj.counit := adj.isInvertibleTransformation_counit_iff.2
    (adj.homotopyCategoryAdjunction.isIso_counit_of_iso η)
  obtain ⟨σ, h₂, h₀, h₁⟩ := adj.left_triangle
  let F := (piZeroQCat k).hom
  obtain ⟨s⟩ := MapEdge.nonempty_compStruct_component
    (f := F) (g := F ≫ (ofAlgebraQCat k).hom ≫ F) (j := F)
    (a₀ := by rw [← Category.assoc, adj.ι₀_unit]; exact Category.id_comp _)
    (a₁ := by rw [← Category.assoc, adj.ι₁_unit]; exact Category.assoc _ _ _)
    (b₀ := by rw [← Category.assoc, ι₀_comp, Category.assoc, adj.ι₀_counit])
    (b₁ := by rw [← Category.assoc, ι₁_comp, Category.assoc, adj.ι₁_counit];
              exact Category.comp_id _)
    (c₀ := ι₀_fst_assoc _ _) (c₁ := ι₁_fst_assoc _ _) h₂ h₀ h₁ A
  have key := (nerve.homEquiv_comp s).trans
    ((congrArg nerve.homEquiv (MapEdge.component_fst F A (ι₀_fst_assoc _ _)
      (ι₁_fst_assoc _ _))).trans (nerve.homEquiv_id _))
  have : IsIso (nerve.homEquiv (MapEdge.component (f := F ≫ (ofAlgebraQCat k).hom ≫ F) (g := F)
      ((F ▷ Δ[1]) ≫ adj.counit) (by rw [← Category.assoc, ι₀_comp, Category.assoc, adj.ι₀_counit])
      (by rw [← Category.assoc, ι₁_comp, Category.assoc, adj.ι₁_counit]; exact Category.comp_id _)
      A)) :=
    isIso_homEquiv_of_isInvertibleEdge (isInvertibleEdge_of_edge_eq
      (f := Edge.mk' _) (HoCat.component_whiskerRight adj.counit F A).symm (hε (F.app _ A)))
  exact @IsIso.of_isIso_fac_right _ _ _ _ _ _ _ _ this (IsIso.id _) key

/-- The component of a natural transformation read through maps to and from the nerve. -/
theorem app_component_nerveHomotopy {X : SSet.{u + 1}} {C : Type (u + 1)} [Category.{u} C]
    (P : X ⟶ nerve C) (O : nerve C ⟶ X) {G : C ⥤ C} (T : 𝟭 C ⟶ G) {Φ : C ⥤ C}
    (hΦ : O ≫ P = nerveMap Φ) (A : X _⦋0⦌) :
    P.app _ (SSet.yonedaEquiv (lift (SSet.const A) (𝟙 Δ[1]) ≫ (P ▷ Δ[1]) ≫ nerveHomotopy T ≫ O)) =
      (nerveMap Φ).app (op ⦋1⦌) (ComposableArrows.mk₁ (T.app (nerveEquiv (P.app _ A)))) := by
  rw [HoCat.component_whiskerRight, HoCat.component_comp_map]
  conv_lhs => rw [show P.app _ A = nerveEquiv.symm (nerveEquiv (P.app _ A)) from
    (nerveEquiv.symm_apply_apply _).symm, component_nerveHomotopy]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app hΦ (op ⦋1⦌)) _

variable (k) in
/-- The natural transformation `A → (π₀ A)_red` of animated algebras exists. -/
theorem exists_isReductionTransformation :
    ∃ θ, IsReductionTransformation k θ := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨adj⟩ := nonempty_adjunction_piZero k
  obtain ⟨Φ, ⟨e⟩, hΦ⟩ := exists_functor_ofAlgebraFunctor_piZero k
  let a : animatedAlgebras k ⊗ Δ[1] ⟶ animatedAlgebras k := adj.unit
  let R := nerveHomotopy (CommAlgCat.toReduction.{u} k)
  let b := (piZero k ▷ Δ[1]) ≫ R ≫ ofAlgebraFunctor k
  have a₀ : ι₀ ≫ a = 𝟙 _ := adj.ι₀_unit
  have a₁ : ι₁ ≫ a = piZero k ≫ ofAlgebraFunctor k := adj.ι₁_unit
  have b₀ : ι₀ ≫ b = piZero k ≫ ofAlgebraFunctor k := by
    rw [ι₀_comp_assoc, ι₀_nerveHomotopy_assoc]
    rfl
  have b₁ : ι₁ ≫ b = reducedPoints k := by
    rw [ι₁_comp_assoc, ι₁_nerveHomotopy_assoc, reducedPoints, reducedPiZero, Category.assoc]
  obtain ⟨c, c₀, c₁, hc⟩ := MapEdge.exists_cls_eq (MapEdge.cls a a₀ a₁ ≫ MapEdge.cls b b₀ b₁)
  obtain ⟨σ, h₂, h₀, h₁⟩ := (MapEdge.cls_comp_cls_iff a b c a₀ a₁ b₀ b₁ c₀ c₁).1 hc.symm
  refine ⟨c, c₀, c₁, fun A => ?_⟩
  obtain ⟨s⟩ := MapEdge.nonempty_compStruct_component (a₀ := a₀) (a₁ := a₁) (b₀ := b₀) (b₁ := b₁)
    (c₀ := c₀) (c₁ := c₁) h₂ h₀ h₁ A
  have : IsIso (nerve.homEquiv ((MapEdge.component a a₀ a₁ A).map (piZero k))) :=
    isIso_homEquiv_of_edge_eq (by rfl) (isIso_piZero_unit adj A)
  refine surjective_and_ker_eq_nilradical_of_compStruct (s.map (piZero k)) ?_
  refine surjective_and_ker_eq_nilradical_map e (nerveEquiv ((piZero k).app _ A)) ?_
  exact app_component_nerveHomotopy (piZero k) (ofAlgebraFunctor k) (CommAlgCat.toReduction k) hΦ A

end animatedAlgebras

namespace Prestack

/-- Every prestack has a natural map to its de Rham prestack, over any natural transformation
`A → (π₀ A)_red`. -/
theorem exists_isToDeRham (Y : Prestack k) : ∃ η : Y ⟶ deRham Y, IsToDeRham η := by
  obtain ⟨θ, hθ⟩ := animatedAlgebras.exists_isReductionTransformation k
  let A : Y.points.Subcomplex := ⊥
  let u₀ : (A : SSet.{u + 1}) ⊗ Δ[1] ⟶ Y.points :=
    { app := fun _ => ↾fun z => (z.1.2 : False).elim
      naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun z => (z.1.2 : False).elim }
  have hh : ∀ Z : SSet.{u + 1}, Z ◁ (Λ[1, 0] : (Δ[1] : SSet.{u + 1}).Subcomplex).ι =
      fst _ _ ≫ ι₀ := fun Z => by rw [horn_one_zero_ι, InfinityCat.whiskerLeft_const_zero]
  obtain ⟨H, hH, -, hH₀⟩ := Y.property.exists_lift_pushoutProduct A.ι
    (Λ[1, 0] : (Δ[1] : SSet.{u + 1}).Subcomplex).ι
    (leftAnodyne_pushoutObjObjι _ (leftHornInclusions_le_leftAnodyne _
      (leftHornInclusions.intro (n := 0) (0 : Fin 2) Fin.last_pos)))
    (Y.proj ▷ Δ[1] ≫ θ) u₀ (fst _ _)
    (NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun z => (z.1.2 : False).elim))
    (by
      rw [hh, Category.assoc, ι₀_comp_assoc, hθ.1]
      exact congrArg (fst _ _ ≫ ·) (Category.comp_id _).symm)
    (NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun z => (z.1.2 : False).elim))
  have H₀ : ι₀ ≫ H = 𝟙 _ := by
    rw [hh] at hH₀
    have := congrArg ((lift (𝟙 Y.points) (SSet.const hornZeroVertex)) ≫ ·) hH₀
    simpa using this
  have H₁ : (ι₁ ≫ H) ≫ Y.proj = Y.proj ≫ animatedAlgebras.reducedPoints k := by
    rw [Category.assoc, hH, ι₁_comp_assoc, hθ.2.1]
  obtain ⟨η, hη₁, hη₂⟩ :=
    (isPullback_fibreProduct Y.proj (animatedAlgebras.reducedPoints k)).exists_lift
      (ι₁ ≫ H) Y.proj H₁
  refine ⟨ObjectProperty.homMk (Over.homMk η ?_), θ, hθ, H, hH, H₀, hη₁.symm⟩
  exact hη₂

end Prestack

end DerivedGeometry

end
