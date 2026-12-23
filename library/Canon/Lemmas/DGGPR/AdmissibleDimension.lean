/-
The number of the product with the circle in a theory on admissible decorated cobordisms.
-/
import Canon.DGGPR.CobordismFunctor
import Canon.Lemmas.FurtherTheory.GraphTheory.MarkedSphere.Product
import Canon.Lemmas.FurtherTheory.GraphTheory.ZigzagTrace
import Mathlib.Algebra.Category.FGModuleCat.Basic

/-!
# Dimensions in a theory on admissible cobordisms

In a symmetric monoidal functor on admissible decorated cobordisms the two bent cylinders over a
surface, when they are admissible, are a duality between the space of the surface and that of the
opposite surface.  So the number of the product of the surface with the circle is the dimension of
the space.

## Main results

* `DGGPR.IsAdmissibleTQFT.zigzag`: the duality.
* `DGGPR.IsAdmissibleTQFT.number_eq_finrank`: the number of the product with the circle.
* `DGGPR.IsAdmissibleTQFT.exists_number_eq`: a closed manifold with a natural number.
-/

open BordismB CategoryTheory MonoidalCategory FurtherTheory.GraphTheory

noncomputable section

universe w w' v u

namespace DGGPR

open DecoratedCobordism Set

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

section Admissible

/-- Disjoint unions keep admissibility. -/
theorem isAdmissible_sumCob {S S' T T' : DecoratedSurface C} {M : DecoratedCobordism S S'}
    {N : DecoratedCobordism T T'} (hM : M.IsAdmissible) (hN : N.IsAdmissible) :
    (sumCob M N).IsAdmissible := by
  refine (isAdmissible_iff _).2 fun x hx => ?_
  rcases x with x | x
  · obtain ⟨z, hz, hc, hP⟩ := exists_projective_of_piece hM continuous_inl (w := x)
      mem_connectedComponent fun y hy => disjoint_left.1 hx hy ⟨Sum.inl y, rfl⟩
    exact ⟨_, (M.graph.figure_juxtapose_fst N.graph eighth_mem).ge (Or.inl ⟨z, hz, rfl⟩), hc, hP⟩
  · obtain ⟨z, hz, hc, hP⟩ := exists_projective_of_piece hN continuous_inr (w := x)
      mem_connectedComponent fun y hy => disjoint_left.1 hx hy ⟨Sum.inr y, rfl⟩
    exact ⟨_, (M.graph.figure_juxtapose_fst N.graph eighth_mem).ge (Or.inr ⟨z, hz, rfl⟩), hc, hP⟩

variable {S : DecoratedSurface C} {n : ℕ} (D : MarkTubes S n)

/-- The cylinder with ribbons is admissible. -/
theorem isAdmissible_cyl (a : ℤ) : (Bent.cyl D a).IsAdmissible := fun x hx =>
  absurd hx (CGP.not_disjoint_connectedComponent_inEnd (Diffeomorph.refl _ _ _)
    (fun y => S.surface.orientation.preservesAt_id y) x)

/-- The bent cylinder to the empty surface is admissible. -/
theorem isAdmissible_outCob (a : ℤ) : (Bent.outCob D a).IsAdmissible := fun x hx => by
  obtain ⟨_, hy, y, rfl⟩ := not_disjoint_iff.1 (CGP.not_disjoint_connectedComponent_inEnd
    (Diffeomorph.refl _ _ _) (fun y => S.surface.orientation.preservesAt_id y) x)
  exact (disjoint_left.1 hx hy ⟨Sum.inr y, rfl⟩).elim

/-- The bent cylinder from the empty surface is admissible when every component of the surface has
a marked point of a projective colour. -/
theorem isAdmissible_inCob (a : ℤ) (hS : ∀ x : S.surface.carrier,
    ∃ p ∈ S.marks, p.pt ∈ connectedComponent x ∧ Projective p.colour) :
    (Bent.inCob D a).IsAdmissible := by
  refine (isAdmissible_iff _).2 fun x _ => ?_
  obtain ⟨p, hp, hc, hP⟩ := hS (CGP.cylinderProj S.surface x)
  let e := cylinderDiffeomorph S.surface
  have he := ((isPreconnected_univ (α := Icc (0 : ℝ) 1)).prod (isPreconnected_connectedComponent
    (x := CGP.cylinderProj S.surface x))).image e.symm e.symm.continuous.continuousOn
  exact ⟨_, (congrArg Prod.fst (Bent.figure_inGraph D)).ge
      ⟨p, hp, 1 / 2, by norm_num, 1, one_pos, 1, one_pos, 0, rfl⟩,
    he.subset_connectedComponent ⟨_, ⟨trivial, mem_connectedComponent⟩, e.symm_apply_apply x⟩
      ⟨_, ⟨trivial, hc⟩, rfl⟩, hP⟩

end Admissible

namespace IsAdmissibleTQFT

section Functor

variable {V : Type w} [Category.{w'} V] [MonoidalCategory V] [SymmetricCategory V]
  {obj : DecoratedSurface C → V}
  {map : ∀ {S T : DecoratedSurface C} (M : DecoratedCobordism S T),
    M.IsAdmissible → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {u : 𝟙_ V ≅ obj DecoratedSurface.empty}

/-- Reading the outgoing end through an isomorphism is composing with its mapping cylinder. -/
theorem map_relabelOut (h : IsAdmissibleTQFT obj map μ u) {R S T : DecoratedSurface C}
    {M : DecoratedCobordism R S} (hM : M.IsAdmissible) {g : SurfaceIso S T}
    {A : DecoratedCobordism S T} (hA : A.IsAdmissible) (hg : A.IsMappingCylinder g.toDiffeomorph) :
    map (M.relabelOut g) (hM.relabelOut g) = map M hM ≫ map A hA := by
  obtain ⟨X, hX⟩ := exists_isGluing M A
  rw [← h.map_comp M A X hM hA (hX.isAdmissible hM hA) hX]
  exact (h.map_congr _ _ _ _ (hg.gluing_right hX)).symm

/-- Reading the incoming end through an isomorphism is composing with its mapping cylinder. -/
theorem map_relabelIn (h : IsAdmissibleTQFT obj map μ u) {R S T : DecoratedSurface C}
    {M : DecoratedCobordism S T} (hM : M.IsAdmissible) {g : SurfaceIso R S}
    {A : DecoratedCobordism R S} (hA : A.IsAdmissible) (hg : A.IsMappingCylinder g.toDiffeomorph) :
    map (M.relabelIn g) (hM.relabelIn g) = map A hA ≫ map M hM := by
  obtain ⟨X, hX⟩ := exists_isGluing A M
  rw [← h.map_comp A M X hA hM (hX.isAdmissible hA hM) hX]
  exact (h.map_congr _ _ _ _ (hg.gluing_left hX)).symm

/-- The image of a disjoint union. -/
theorem map_sumCob (h : IsAdmissibleTQFT obj map μ u) {S T S' T' : DecoratedSurface C}
    {M : DecoratedCobordism S T} {N : DecoratedCobordism S' T'} (hM : M.IsAdmissible)
    (hN : N.IsAdmissible) (hX : (sumCob M N).IsAdmissible) :
    map (sumCob M N) hX = (μ S S').inv ≫ (map M hM ⊗ₘ map N hN) ≫ (μ T T').hom :=
  (Iso.eq_inv_comp _).2 (h.μ_natural M N _ hM hN hX (isDisjointUnion_sumCob M N)).symm

/-- **The bent cylinders are a duality.** -/
theorem zigzag (h : IsAdmissibleTQFT obj map μ u) {S : DecoratedSurface C} {n : ℕ}
    (D : MarkTubes S n) {a b : ℤ} (hab : a + b = 0) (ha : (Bent.inCob D a).IsAdmissible) :
    (u.hom ≫ map (Bent.inCob D a) ha ≫ (μ S (opposite S)).inv) ▷ obj S ≫
        (α_ (obj S) (obj (opposite S)) (obj S)).hom ≫
          obj S ◁ ((μ (opposite S) S).hom ≫ map (Bent.outCob D b) (isAdmissible_outCob D b) ≫
            u.inv) =
      (λ_ (obj S)).hom ≫ (ρ_ (obj S)).inv := by
  have hg := Bent.isGluing_zigzag D a b
  rw [hab] at hg
  have hI := isAdmissible_cyl D 0
  have hb := isAdmissible_outCob D b
  have h₁ := isAdmissible_sumCob ha hI
  have h₂ := isAdmissible_sumCob hI hb
  obtain ⟨A, hA, hA'⟩ := exists_isMappingCylinder (SurfaceIso.sumAssoc S (opposite S) S)
  obtain ⟨L, hL, hL'⟩ := exists_isMappingCylinder (SurfaceIso.emptySum S)
  obtain ⟨R, hR, hR'⟩ := exists_isMappingCylinder (SurfaceIso.sumEmpty S)
  have hid : map (Bent.cyl D 0) hI = 𝟙 (obj S) := h.map_id S _ hI (Bent.isMappingCylinder_cyl D)
  have key := h.map_comp _ _ _ (h₁.relabelOut _) h₂ ((hI.relabelIn _).relabelOut _) hg
  have hr : map (((Bent.cyl D 0).relabelIn (SurfaceIso.emptySum S)).relabelOut
      (SurfaceIso.sumEmpty S).symm) ((hI.relabelIn _).relabelOut _) ≫ map R hR = map L hL := by
    rw [← h.map_relabelOut _ hR hR']
    refine Eq.trans ?_ ((h.map_relabelIn hI hL hL').trans ((congrArg _ hid).trans
      (Category.comp_id _)))
    congr 1
  have hass : (μ (S.sum (opposite S)) S).hom ≫ map A hA = (μ S (opposite S)).inv ▷ obj S ≫
      (α_ (obj S) (obj (opposite S)) (obj S)).hom ≫ obj S ◁ (μ (opposite S) S).hom ≫
        (μ S ((opposite S).sum S)).hom := by
    rw [← h.associativity S (opposite S) S A hA hA', inv_hom_whiskerRight_assoc]
  rw [h.map_relabelOut h₁ hA hA', h.map_sumCob ha hI, h.map_sumCob hI hb, hid] at key
  rw [← cancel_mono (ρ_ (obj S)).hom, Category.assoc, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, h.left_unitality S L hL hL', h.right_unitality S R hR hR',
    ← hr, key]
  simp only [tensorHom_id, id_tensorHom, Category.assoc, Iso.hom_inv_id_assoc,
    MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, reassoc_of% hass,
    whiskerLeft_inv_hom_assoc]

end Functor

section Linear

variable {k : Type w} [Field k] {obj : DecoratedSurface C → FGModuleCat.{w} k}
  {map : ∀ {S T : DecoratedSurface C} (M : DecoratedCobordism S T),
    M.IsAdmissible → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {u : 𝟙_ (FGModuleCat.{w} k) ≅ obj DecoratedSurface.empty}

/-- In a zigzag identity of finite-dimensional spaces the closed composite is the dimension. -/
theorem comp_braiding_comp_of_zigzag {V V' : FGModuleCat.{w} k}
    {a : 𝟙_ (FGModuleCat.{w} k) ⟶ V ⊗ V'} {b : V' ⊗ V ⟶ 𝟙_ (FGModuleCat.{w} k)}
    (h : a ▷ V ≫ (α_ V V' V).hom ≫ V ◁ b = (λ_ V).hom ≫ (ρ_ V).inv) :
    a ≫ (β_ V V').hom ≫ b = (Module.finrank k V : k) • 𝟙 (𝟙_ (FGModuleCat.{w} k)) :=
  FGModuleCat.hom_ext (LinearMap.ext_ring ((trace_of_zigzag (a := a.hom) (b := b.hom)
    (congrArg InducedCategory.Hom.hom h)).trans (mul_one _).symm))

/-- **The number of the product with the circle is the dimension.** -/
theorem number_eq_finrank (h : IsAdmissibleTQFT obj map μ u) {S : DecoratedSurface C} {n : ℕ}
    (D : MarkTubes S n) {a b : ℤ} (hab : a + b = 0) (ha : (Bent.inCob D a).IsAdmissible)
    {X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty}
    (hX : X.IsAdmissible) (hg : (Bent.inCob D a).IsGluing ((Bent.outCob D b).relabelIn
      (SurfaceIso.sumComm S (opposite S))) X) :
    u.hom ≫ map X hX ≫ u.inv =
      (Module.finrank k (obj S) : k) • 𝟙 (𝟙_ (FGModuleCat.{w} k)) := by
  have hb := isAdmissible_outCob D b
  obtain ⟨B, hB, hB'⟩ := exists_isMappingCylinder (SurfaceIso.sumComm S (opposite S))
  have hbr : map B hB = (μ S (opposite S)).inv ≫ (β_ (obj S) (obj (opposite S))).hom ≫
      (μ (opposite S) S).hom := (Iso.eq_inv_comp _).2 (h.braided _ _ _ hB hB')
  rw [h.map_comp _ _ _ ha (hb.relabelIn _) hX hg, h.map_relabelIn hb hB hB', hbr,
    ← comp_braiding_comp_of_zigzag (h.zigzag D hab ha)]
  simp only [Category.assoc]

/-- **A closed manifold with a natural number.**  In every theory with values in finite-dimensional
spaces the product of the sphere with the circle, with three circles of a projective colour, has a
natural number. -/
theorem exists_number_eq (h : IsAdmissibleTQFT obj map μ u) (P : C) [Projective P] :
    ∃ (X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty)
      (hX : X.IsAdmissible) (d : ℕ), ConnectedSpace X.toBordismB.carrier ∧ X.weight = 0 ∧
        (∀ z ∈ X.graph.figure.1, z.2.2.2 = P) ∧ X.graph.figure.2 = ∅ ∧
        u.hom ≫ map X hX ≫ u.inv = (d : k) • 𝟙 (𝟙_ (FGModuleCat.{w} k)) := by
  let A : Fin 3 → C := fun _ => P
  let S : DecoratedSurface C := MarkedSphere.markedSphere (range (MarkedSphere.mark A))
    (finite_range _) (by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
      rw [MarkedSphere.injective_place h])
  obtain ⟨n, ⟨D⟩⟩ := exists_markTubes S
  have hfig : (MarkedSphere.graph A).figure =
      (MarkedSphere.circlesFigure (range (MarkedSphere.mark A)) univ, ∅) :=
    (MarkedSphere.figure_graph A).trans (MarkedSphere.figure_drawing A)
  have hg := MarkedSphere.isGluing_circles D 0 0 hfig
  have hS : PreconnectedSpace S.surface.carrier :=
    inferInstanceAs (PreconnectedSpace (ClosedOrientedManifold.sphere 2).carrier)
  have ha : (Bent.inCob D 0).IsAdmissible := isAdmissible_inCob D 0 fun x =>
    ⟨_, ⟨0, rfl⟩, hS.connectedComponent_eq_univ x ▸ trivial, ‹Projective P›⟩
  refine ⟨⟨CGP.Keychain.closedBordism, MarkedSphere.graph A, 0⟩,
    hg.isAdmissible ha ((isAdmissible_outCob D 0).relabelIn _), _,
    inferInstanceAs (ConnectedSpace CGP.Keychain.Space), rfl, ?_, congrArg Prod.snd hfig,
    h.number_eq_finrank D (add_zero 0) ha _ hg⟩
  intro z hz
  obtain ⟨_, ⟨i, rfl⟩, s, -, a, -, b, -, c, rfl⟩ := (congrArg Prod.fst hfig).le hz
  rfl

end Linear

end IsAdmissibleTQFT

end DGGPR

end
