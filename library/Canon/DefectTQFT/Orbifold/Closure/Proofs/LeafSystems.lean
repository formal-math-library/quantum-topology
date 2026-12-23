/-
The identity at the leaves from glued systems on complements.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.GluedNumber
import Canon.DefectTQFT.Orbifold.Closure.Proofs.Partners
import Canon.Lemmas.DGGPR.EmptyUnion
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Front.LeafCollar
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Closings.GluingUnique
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Closings.ListEnds

/-!
# The identity at the leaves from systems

Complements of one filling in one bordism have equal values in a state sum that respects gluings.
So the identity at the leaves follows from, for some complement, a glued system whose free faces
are the triangulations at the leaves, when the number of the closed bordism with the figures of
the leaves and of the system is the combination of those of the second theory.  This is an
assertion about the two theories alone.

## Main definitions

* `FieldTheoryResults.Orbifold.HasComplementSystem`: a complement has such a system.

## Main results

* `FieldTheoryResults.Orbifold.IsStateSum.eq_of_gluings`: complements of one filling have equal values.
* `FieldTheoryResults.Orbifold.HasComplementSystem.of_diffeomorph`: such systems move with the bordism.
* `FieldTheoryResults.Orbifold.hasLeafIdentity_of_systems`: the identity at the leaves.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR DefectTQFT DefectTQFT.TetraSystem Set Function
open scoped Manifold ContDiff

noncomputable section

universe v u u'

namespace FieldTheoryResults.Orbifold

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {r : k}
  {D : SpecialOrbifoldDatum k θ} {Z : RTTheory k θ r} {V : StateValues D Z}

omit [IsAlgClosed k] in
/-- **Second pieces of two gluings to one bordism have equal values.** -/
theorem IsStateSum.eq_of_gluings (hV : IsStateSum D Z V)
    (hcomp : ∀ {S S' S'' : BordismB.ExtendedSurface} (W : BordismB.ExtendedBordismB S S')
      (W' : BordismB.ExtendedBordismB S' S'') (X : BordismB.ExtendedBordismB S S'')
      (j₁ : W.toBordismB.carrier → X.toBordismB.carrier)
      (j₂ : W'.toBordismB.carrier → X.toBordismB.carrier), W.IsGluing W' X j₁ j₂ →
      ∀ τ σ τ', V W τ σ ≫ V W' σ τ' = V X τ τ')
    {R S T : BordismB.ExtendedSurface} {N : ExtendedBordismB R S} {W W' : ExtendedBordismB S T}
    {X : ExtendedBordismB R T} {j₁ : N.toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : W.toBordismB.carrier → X.toBordismB.carrier}
    {j₂' : W'.toBordismB.carrier → X.toBordismB.carrier} (h : N.IsGluing W X j₁ j₂)
    (h' : N.IsGluing W' X j₁ j₂') (τ : OrderedTriangulation S.surface)
    (τ' : OrderedTriangulation T.surface) :
    V W τ τ' = V W' τ τ' := by
  obtain ⟨h₁, h₂, hg⟩ := exists_isGluing_trivialCylinder h h' (Diffeomorph.refl _ _ _)
    (Manifold.Orientation.preserves_diffeomorph_refl _) (fun _ => rfl) (fun _ => rfl) rfl
  exact (hV.cylinder_comp W τ τ τ').symm.trans (hcomp _ _ _ _ _ hg τ τ τ')

variable {C' : Type u'} [Category.{v} C'] [MonoidalCategory C'] [BraidedCategory C']
  [RightRigidCategory C'] [Preadditive C'] [Linear k C'] {θ' : 𝟭 C' ≅ 𝟭 C'} {r' : k}
  {Z' : RTTheory k θ' r'}

open scoped Classical in
/-- **A complement with a system of the right number.**  Some bordism glued to the filling of the
list along `j₁` has a glued system with the triangles at the leaves as free faces; its factor
times the number of the closed bordism with the figures of the leaves and of the system is the
combination of the numbers with the figures of the second category. -/
def HasComplementSystem (hV : IsStateSum D Z V) (Z' : RTTheory k θ' r')
    {σ : ∀ g, OrderedTriangulation (atomSurface g).surface}
    {N : ∀ g, ExtendedBordismB BordismB.ExtendedSurface.empty (atomSurface g)}
    {n : ∀ g, CobordismGraph (S := DecoratedSurface.empty)
      (S' := D.dualSurface (atomSurface g) (σ g)) (N g).toBordismB → ℕ}
    (c : ∀ g (G : CobordismGraph (S := DecoratedSurface.empty)
      (S' := D.dualSurface (atomSurface g) (σ g)) (N g).toBordismB), Fin (n g G) → k)
    (G' : ∀ g (G : CobordismGraph (S := DecoratedSurface.empty)
      (S' := D.dualSurface (atomSurface g) (σ g)) (N g).toBordismB),
      Fin (n g G) → CobordismGraph (S := DecoratedSurface.empty)
      (S' := DecoratedSurface.ofExtended (C := C') (atomSurface g)) (N g).toBordismB)
    {I : Type v} (π : I → ℕ) (l : FreeMagma (Option I))
    (G : ∀ i : ListLeaf l, CobordismGraph (S := DecoratedSurface.empty)
      (S' := D.dualSurface (atomSurface (π i.label)) (σ (π i.label)))
      (N (π i.label)).toBordismB)
    (X : ExtendedBordismB BordismB.ExtendedSurface.empty BordismB.ExtendedSurface.empty)
    (j₁ : (listFilling (fun a => N (π a)) l).toBordismB.carrier → X.toBordismB.carrier) : Prop :=
  ∃ (W' : ExtendedBordismB (listSurface (fun a => atomSurface (π a)) l)
      BordismB.ExtendedSurface.empty) (j₂' : W'.toBordismB.carrier → X.toBordismB.carrier),
    (listFilling (fun a => N (π a)) l).IsGluing W' X j₁ j₂' ∧
    ∀ τ : OrderedTriangulation BordismB.ExtendedSurface.empty.surface,
    ∃ (T : TetraSystem W'.toBordismB.carrier
        ((𝓡∂ (2 + 1)).boundary W'.toBordismB.carrier))
      (G₀ : CobordismGraph
        (S := halfDualSurface D (listSurface (fun a => atomSurface (π a)) l)
          (hV.listTriangulation (fun a => atomSurface (π a)) (fun a => σ (π a)) l))
        (S' := halfDualSurface D BordismB.ExtendedSurface.empty τ) W'.toBordismB),
      IsGluedValue
          (S := halfDualSurface D (listSurface (fun a => atomSurface (π a)) l)
            (hV.listTriangulation (fun a => atomSurface (π a)) (fun a => σ (π a)) l))
          (S' := halfDualSurface D BordismB.ExtendedSurface.empty τ)
          (V := W'.toBordismB) D Z W'.weight T
          (systemFactor D T • Z.map (⟨W'.toBordismB, G₀, W'.weight⟩ :
            DecoratedCobordism
              (halfDualSurface D (listSurface (fun a => atomSurface (π a)) l)
                (hV.listTriangulation (fun a => atomSurface (π a)) (fun a => σ (π a)) l))
              (halfDualSurface D BordismB.ExtendedSurface.empty τ))) ∧
      freeFaces T = (⋃ i : ListLeaf l, range
        fun s : (reversedEnd (σ (π i.label))).toTriangulation.Simplex 2 =>
          W'.toBordismB.inEnd ∘ ListLeaf.surfaceMap (fun a => atomSurface (π a)) l i ∘
            s.toSingular) ∧
      ∀ (F : CobordismGraph (S := DecoratedSurface.empty)
          (S' := halfDualSurface D (listSurface (fun a => atomSurface (π a)) l)
            (hV.listTriangulation (fun a => atomSurface (π a)) (fun a => σ (π a)) l))
          (listFilling (fun a => N (π a)) l).toBordismB)
        (T₀ : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C))
          (S' := DecoratedSurface.empty) X.toBordismB),
        F.figure = leafFigure (fun a => N (π a)) l (fun i => (G i).figure) →
        T₀.support = j₁ '' F.support ∪ j₂' '' G₀.support →
        {z ∈ T₀.figure.1 |
            z.1 ∉ range (j₁ ∘ (listFilling (fun a => N (π a)) l).toBordismB.outEnd)} =
          (F.figure.map j₁).1 ∪ (G₀.figure.map j₂').1 →
        T₀.figure.2 = (F.figure.map j₁).2 ∪ (G₀.figure.map j₂').2 →
        ∀ T₁ : (∀ i : ListLeaf l, Fin (n (π i.label) (G i))) →
          CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C'))
            (S' := DecoratedSurface.empty) X.toBordismB,
        (∀ f, (T₁ f).figure = (leafFigure (fun a => N (π a)) l
          (fun i => (G' (π i.label) (G i) (f i)).figure)).map j₁) →
        systemFactor D T * closedValue Z.map Z.unit
          (⟨X.toBordismB, T₀, X.weight⟩ :
            DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
              DecoratedSurface.empty) =
        ∑ f : ∀ i : ListLeaf l, Fin (n (π i.label) (G i)),
          (∏ i : ListLeaf l, c (π i.label) (G i) (f i)) * closedValue Z'.map Z'.unit
            (⟨X.toBordismB, T₁ f, X.weight⟩ :
              DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C')
                DecoratedSurface.empty)

/-- The images of the figures of two pieces move with the glued manifold. -/
theorem figure_map_union {C₁ : Type*} [Category C₁] [MonoidalCategory C₁] {A B Y Y' : Type}
    [TopologicalSpace A] [ChartedSpace (EuclideanHalfSpace (2 + 1)) A] [TopologicalSpace B]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) B] [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y] [TopologicalSpace Y']
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y'] {f : A → Y} {g : B → Y} {e : Y → Y'}
    (hf : MDifferentiable (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) f)
    (hg : MDifferentiable (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) g)
    (he : MDifferentiable (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) e) (F : BordismFigure C₁ A)
    (G : BordismFigure C₁ B) :
    BordismFigure.map e ((((F.map f).1 ∪ (G.map g).1), ((F.map f).2 ∪ (G.map g).2)) :
        BordismFigure C₁ Y) =
      ((F.map (e ∘ f)).1 ∪ (G.map (e ∘ g)).1, (F.map (e ∘ f)).2 ∪ (G.map (e ∘ g)).2) := by
  rw [← BordismFigure.map_map_eq f e F hf he, ← BordismFigure.map_map_eq g e G hg he]
  exact Prod.ext (image_union _ _ _) (image_union _ _ _)

open scoped Classical in
omit [IsAlgClosed k] in
/-- **Complements with systems move with the bordism**: a diffeomorphism that keeps orientation
and weight takes them back. -/
theorem HasComplementSystem.of_diffeomorph {hV : IsStateSum D Z V}
    {σ : ∀ g, OrderedTriangulation (atomSurface g).surface}
    {N : ∀ g, ExtendedBordismB BordismB.ExtendedSurface.empty (atomSurface g)}
    {n : ∀ g, CobordismGraph (S := DecoratedSurface.empty)
      (S' := D.dualSurface (atomSurface g) (σ g)) (N g).toBordismB → ℕ}
    {c : ∀ g (G : CobordismGraph (S := DecoratedSurface.empty)
      (S' := D.dualSurface (atomSurface g) (σ g)) (N g).toBordismB), Fin (n g G) → k}
    {G' : ∀ g (G : CobordismGraph (S := DecoratedSurface.empty)
      (S' := D.dualSurface (atomSurface g) (σ g)) (N g).toBordismB),
      Fin (n g G) → CobordismGraph (S := DecoratedSurface.empty)
      (S' := DecoratedSurface.ofExtended (C := C') (atomSurface g)) (N g).toBordismB}
    {I : Type v} {π : I → ℕ} {l : FreeMagma (Option I)}
    {G : ∀ i : ListLeaf l, CobordismGraph (S := DecoratedSurface.empty)
      (S' := D.dualSurface (atomSurface (π i.label)) (σ (π i.label)))
      (N (π i.label)).toBordismB}
    {X X' : ExtendedBordismB BordismB.ExtendedSurface.empty BordismB.ExtendedSurface.empty}
    {j₁ : (listFilling (fun a => N (π a)) l).toBordismB.carrier → X.toBordismB.carrier}
    (Ψ : X.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ X'.toBordismB.carrier)
    (hΨ : X.toBordismB.orientation.Preserves X'.toBordismB.orientation Ψ)
    (hw : X.weight = X'.weight)
    (h : HasComplementSystem hV Z' c G' π l G X' (Ψ ∘ j₁)) :
    HasComplementSystem hV Z' c G' π l G X j₁ := by
  obtain ⟨W', j₂, hj, hT⟩ := h
  have hsymm : Ψ.symm ∘ Ψ ∘ j₁ = j₁ := funext fun x => Ψ.symm_apply_apply _
  have hback := isGluing_of_equiv_closed hj Ψ.symm hΨ.diffeomorph_symm hw
  rw [hsymm] at hback
  refine ⟨W', _, hback, fun τ => ?_⟩
  obtain ⟨T, G₀, hg, hfree, hnum⟩ := hT τ
  refine ⟨T, G₀, hg, hfree, fun F T₀ hF hs h₁ h₂ T₁ hT₁ => ?_⟩
  have he : CGP.IsBordismEquiv X.toBordismB X'.toBordismB Ψ := ⟨hΨ,
    ⟨1, one_pos, fun p _ => isEmptyElim (α := BordismB.ExtendedSurface.empty.surface.carrier) p.2⟩,
    ⟨1, one_pos, fun p _ => isEmptyElim (α := BordismB.ExtendedSurface.empty.surface.carrier) p.2⟩⟩
  have hd : MDifferentiable (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) Ψ := Ψ.contMDiff.mdifferentiable (by simp)
  have hd₁ := hback.1.contMDiff_left.mdifferentiable (n := ∞) (by simp)
  have hd₂ := hback.1.contMDiff_right.mdifferentiable (n := ∞) (by simp)
  have hcomp : Ψ ∘ Ψ.symm ∘ j₂ = j₂ := funext fun x => Ψ.apply_symm_apply _
  have hu := figure_map_union hd₁ hd₂ hd F.figure G₀.figure
  rw [hcomp] at hu
  have hmap : ∀ T₂ : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C'))
      (S' := DecoratedSurface.empty) X.toBordismB,
      closedValue Z'.map Z'.unit (⟨X.toBordismB, T₂, X.weight⟩ :
          DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C')
            DecoratedSurface.empty) =
        closedValue Z'.map Z'.unit (⟨X'.toBordismB, T₂.map Ψ he, X'.weight⟩ :
          DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C')
            DecoratedSurface.empty) := fun T₂ =>
    congrArg (fun f => Z'.unit.inv.hom ((ModuleCat.Hom.hom (Z'.unit.hom ≫ f)) (1 : k)))
      (Z'.isGraphTQFT.1.map_congr _ _ ⟨Ψ, he, (T₂.figure_map Ψ he).symm, hw⟩)
  have hZ : closedValue Z.map Z.unit (⟨X.toBordismB, T₀, X.weight⟩ :
      DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty) =
      closedValue Z.map Z.unit (⟨X'.toBordismB, T₀.map Ψ he, X'.weight⟩ :
        DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty) :=
    congrArg (fun f => Z.unit.inv.hom ((ModuleCat.Hom.hom (Z.unit.hom ≫ f)) (1 : k)))
      (Z.isGraphTQFT.1.map_congr _ _ ⟨Ψ, he, (T₀.figure_map Ψ he).symm, hw⟩)
  rw [hZ, hnum F (T₀.map Ψ he) hF ?_ ?_ ?_ (fun f => (T₁ f).map Ψ he) fun f => ?_]
  · exact Finset.sum_congr rfl fun f _ => congrArg (_ * ·) (hmap (T₁ f)).symm
  · refine (T₀.support_map Ψ he).trans ?_
    rw [hs, image_union, ← image_comp, ← image_comp, hcomp]
  · refine (congrArg (fun A : BordismFigure C X'.toBordismB.carrier =>
      {z ∈ A.1 | z.1 ∉ range ((Ψ ∘ j₁) ∘ _)}) (T₀.figure_map Ψ he)).trans ?_
    refine Eq.trans ?_ ((congrArg (fun A => (BordismFigure.map Ψ ((A, T₀.figure.2) :
      BordismFigure C X.toBordismB.carrier)).1) h₁).trans (congrArg Prod.fst hu))
    refine Set.ext fun z => ⟨?_, ?_⟩
    · rintro ⟨⟨z₀, hz₀, rfl⟩, hz⟩
      exact ⟨z₀, ⟨hz₀, fun ⟨y, hy⟩ => hz ⟨y, congrArg Ψ hy⟩⟩, rfl⟩
    · rintro ⟨z₀, ⟨hz₀, hz⟩, rfl⟩
      exact ⟨⟨z₀, hz₀, rfl⟩, fun ⟨y, hy⟩ => hz ⟨y, Ψ.injective hy⟩⟩
  · refine (congrArg Prod.snd (T₀.figure_map Ψ he)).trans ?_
    exact (congrArg (fun A => (BordismFigure.map Ψ ((T₀.figure.1, A) :
      BordismFigure C X.toBordismB.carrier)).2) h₂).trans (congrArg Prod.snd hu)
  · refine ((T₁ f).figure_map Ψ he).trans ?_
    rw [hT₁ f]
    exact BordismFigure.map_map_eq _ _ _ hd₁ hd

open scoped Classical in
/-- **The identity at the leaves from systems.**  For every list, graphs at its leaves and
bordism to the empty surface some complement of the filling carries a glued system with the
triangles of the leaves as free faces, and the factor of the system times the number of the
closed bordism with both figures is the combination in the second theory. -/
theorem hasLeafIdentity_of_systems (hθ : TensorCat.IsModular k θ)
    (hr : r ^ 2 = TensorCat.premodularDim k θ) (hfig : HasFigures D Z) (hV : IsStateSum D Z V)
    (hcomp : ∀ {S S' S'' : BordismB.ExtendedSurface} (W : BordismB.ExtendedBordismB S S')
      (W' : BordismB.ExtendedBordismB S' S'') (X : BordismB.ExtendedBordismB S S'')
      (j₁ : W.toBordismB.carrier → X.toBordismB.carrier)
      (j₂ : W'.toBordismB.carrier → X.toBordismB.carrier), W.IsGluing W' X j₁ j₂ →
      ∀ τ σ τ', V W τ σ ≫ V W' σ τ' = V X τ τ')
    (σ : ∀ g, OrderedTriangulation (atomSurface g).surface)
    (N : ∀ g, ExtendedBordismB BordismB.ExtendedSurface.empty (atomSurface g))
    (n : ∀ g, CobordismGraph (S := DecoratedSurface.empty)
      (S' := D.dualSurface (atomSurface g) (σ g)) (N g).toBordismB → ℕ)
    (c : ∀ g (G : CobordismGraph (S := DecoratedSurface.empty)
      (S' := D.dualSurface (atomSurface g) (σ g)) (N g).toBordismB), Fin (n g G) → k)
    (G' : ∀ g (G : CobordismGraph (S := DecoratedSurface.empty)
      (S' := D.dualSurface (atomSurface g) (σ g)) (N g).toBordismB),
      Fin (n g G) → CobordismGraph (S := DecoratedSurface.empty)
      (S' := DecoratedSurface.ofExtended (C := C') (atomSurface g)) (N g).toBordismB)
    (hsys : ∀ {I : Type v} (π : I → ℕ) (l : FreeMagma (Option I))
      (G : ∀ i : ListLeaf l, CobordismGraph (S := DecoratedSurface.empty)
        (S' := D.dualSurface (atomSurface (π i.label)) (σ (π i.label)))
        (N (π i.label)).toBordismB)
      (W : ExtendedBordismB (listSurface (fun a => atomSurface (π a)) l)
        BordismB.ExtendedSurface.empty), ConnectedSpace W.toBordismB.carrier →
      ∃ (X : ExtendedBordismB BordismB.ExtendedSurface.empty BordismB.ExtendedSurface.empty)
        (j₁ : (listFilling (fun a => N (π a)) l).toBordismB.carrier → X.toBordismB.carrier)
        (j₂ : W.toBordismB.carrier → X.toBordismB.carrier),
        (listFilling (fun a => N (π a)) l).IsGluing W X j₁ j₂ ∧
        HasComplementSystem hV Z' c G' π l G X j₁) :
    HasLeafIdentity hV Z' σ N n c G' := by
  intro I π l G W hW
  obtain ⟨X, j₁, j₂, hj, W', j₂', hj', hT⟩ := hsys π l G W hW
  refine ⟨X, j₁, j₂, hj, fun G₁ hG₁ τ h T₁ hT₁ => ?_⟩
  obtain ⟨T, G₀, hg, hfree, hnum⟩ := hT τ
  obtain ⟨F, hF, -⟩ := exists_halfGraph G₁
  obtain ⟨T₀, hs, h₁, h₂⟩ := exists_graph_closing hj' F G₀
  have hends := hfree.trans (hV.endFaces_listTriangulation (fun a => σ (π a)) W'.toBordismB
    (reversedEnd τ)).symm
  rw [hV.eq_of_gluings hcomp hj hj']
  exact (hV.number_glued hθ hr hfig hj' h G₀ hg hends G₁ F hF.symm T₀ hs h₁ h₂).trans
    (hnum F T₀ (hF.trans hG₁) hs h₁ h₂ T₁ hT₁)

end FieldTheoryResults.Orbifold

end
