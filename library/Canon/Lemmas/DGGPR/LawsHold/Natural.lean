/-
Naturality of associativity, symmetry and units of disjoint unions of decorated cobordisms.
-/
import Canon.Bordism.Monoidal
import Canon.Lemmas.DGGPR.LawsHold.CylinderGluing
import Canon.Lemmas.DGGPR.LawsHold.UnionCongr
import Canon.Lemmas.DGGPR.PlainCobordism

/-!
# Naturality of the structure isomorphisms

The canonical diffeomorphisms between iterated disjoint unions of bordisms carry the graphs of
iterated disjoint unions of decorated cobordisms coloured by a category onto one another.  Hence
associativity, symmetry and the unit of disjoint unions are natural for gluing.

## Main results

* `DGGPR.DecoratedCobordism.map_figure_of_union`: the image of the figure of a union.
* `DGGPR.DecoratedCobordism.assoc_natural`, `comm_natural`, `empty_natural`.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory Set Manifold

noncomputable section

universe v u

namespace DGGPR

section Bordism

variable {m : ℕ} {M N P : ClosedOrientedManifold m} {W W' : BordismB M N}
  {ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W'.carrier}

/-- An identification of bordisms is one of the bordisms with the outgoing end relabelled. -/
theorem isBordismEquiv_relabelOut (h : CGP.IsBordismEquiv W W' ψ)
    (g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ P.carrier) (hg : N.orientation.Preserves P.orientation g) :
    CGP.IsBordismEquiv (W.relabelOut g hg) (W'.relabelOut g hg) ψ := by
  obtain ⟨hψ, hin, ⟨ε, hε, hout⟩⟩ := h
  exact ⟨hψ, hin, ⟨ε, hε, fun p hp => hout (p.1, g.symm p.2) hp⟩⟩

/-- An identification of bordisms is one of the bordisms with the incoming end relabelled. -/
theorem isBordismEquiv_relabelIn (h : CGP.IsBordismEquiv W W' ψ)
    (g : P.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M.carrier) (hg : P.orientation.Preserves M.orientation g) :
    CGP.IsBordismEquiv (W.relabelIn g hg) (W'.relabelIn g hg) ψ := by
  obtain ⟨hψ, ⟨ε, hε, hin⟩, hout⟩ := h
  exact ⟨hψ, ⟨ε, hε, fun p hp => hin (p.1, g p.2) hp⟩, hout⟩

/-- An identification that fixes the collars is an identification of bordisms. -/
theorem isBordismEquiv_of_forall (hψ : W.orientation.Preserves W'.orientation ψ)
    (hin : ∀ p, ψ (W.inCollar p) = W'.inCollar p)
    (hout : ∀ p, ψ (W.outCollar p) = W'.outCollar p) : CGP.IsBordismEquiv W W' ψ :=
  ⟨hψ, ⟨1, one_pos, fun p _ => hin p⟩, ⟨1, one_pos, fun p _ => hout p⟩⟩

end Bordism

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S T S' T' S'' T'' : DecoratedSurface C}

namespace DecoratedCobordism

/-- The image of the figure of a disjoint union under a differentiable map is the union of the
images of the two figures. -/
theorem map_figure_of_union {M : DecoratedCobordism S T} {M' : DecoratedCobordism S' T'}
    {U : DecoratedCobordism (S.sum S') (T.sum T')}
    {ψ : (M.toBordismB.sum M'.toBordismB).carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯
      U.toBordismB.carrier}
    (hf₁ : U.graph.figure.1 = (M.graph.figure.map (ψ ∘ Sum.inl)).1 ∪
      (M'.graph.figure.map (ψ ∘ Sum.inr)).1)
    (hf₂ : U.graph.figure.2 = (M.graph.figure.map (ψ ∘ Sum.inl)).2 ∪
      (M'.graph.figure.map (ψ ∘ Sum.inr)).2)
    {Z : Type} [TopologicalSpace Z] [ChartedSpace (EuclideanHalfSpace (2 + 1)) Z]
    (F : U.toBordismB.carrier → Z) (hF : MDifferentiable (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) F) :
    U.graph.figure.map F =
      ((M.graph.figure.map (F ∘ ψ ∘ Sum.inl)).1 ∪ (M'.graph.figure.map (F ∘ ψ ∘ Sum.inr)).1,
        (M.graph.figure.map (F ∘ ψ ∘ Sum.inl)).2 ∪
          (M'.graph.figure.map (F ∘ ψ ∘ Sum.inr)).2) := by
  rw [← BordismFigure.map_map_of_mem (ψ ∘ Sum.inl) F _
      (fun z _ => (Manifold.mdifferentiableAt_comp_inl ψ _).2 (ψ.mdifferentiable (by simp) _))
      (fun z _ => hF _),
    ← BordismFigure.map_map_of_mem (ψ ∘ Sum.inr) F _
      (fun z _ => (Manifold.mdifferentiableAt_comp_inr ψ _).2 (ψ.mdifferentiable (by simp) _))
      (fun z _ => hF _)]
  exact Prod.ext ((congrArg (image _) hf₁).trans (image_union _ _ _))
    ((congrArg (image _) hf₂).trans (image_union _ _ _))

/-- **Associativity of disjoint unions is natural.** -/
theorem assoc_natural {M : DecoratedCobordism S T} {N : DecoratedCobordism S' T'}
    {L : DecoratedCobordism S'' T''} {MN : DecoratedCobordism (S.sum S') (T.sum T')}
    {P : DecoratedCobordism ((S.sum S').sum S'') ((T.sum T').sum T'')}
    {NL : DecoratedCobordism (S'.sum S'') (T'.sum T'')}
    {Q : DecoratedCobordism (S.sum (S'.sum S'')) (T.sum (T'.sum T''))}
    {A : DecoratedCobordism ((T.sum T').sum T'') (T.sum (T'.sum T''))}
    {B : DecoratedCobordism ((S.sum S').sum S'') (S.sum (S'.sum S''))}
    {X Y : DecoratedCobordism ((S.sum S').sum S'') (T.sum (T'.sum T''))}
    (hMN : M.IsDisjointUnion N MN) (hP : MN.IsDisjointUnion L P) (hNL : N.IsDisjointUnion L NL)
    (hQ : M.IsDisjointUnion NL Q)
    (hA : A.IsMappingCylinder (SurfaceIso.sumAssoc T T' T'').toDiffeomorph)
    (hB : B.IsMappingCylinder (SurfaceIso.sumAssoc S S' S'').toDiffeomorph)
    (hX : P.IsGluing A X) (hY : B.IsGluing Q Y) : X.IsDiffeomorphic Y := by
  refine (hA.gluing_right hX).trans (IsDiffeomorphic.trans ?_ (hB.gluing_left hY).symm)
  obtain ⟨a, ha, ha₁, ha₂, wa⟩ := hMN
  obtain ⟨p, hp, hp₁, hp₂, wp⟩ := hP
  obtain ⟨b, hb, hb₁, hb₂, wb⟩ := hNL
  obtain ⟨q, hq, hq₁, hq₂, wq⟩ := hQ
  let ΦP := (Diffeomorph.sumCongr a (Diffeomorph.refl (𝓡∂ (2 + 1)) L.toBordismB.carrier ∞)).trans p
  let ΦQ := (Diffeomorph.sumCongr (Diffeomorph.refl (𝓡∂ (2 + 1)) M.toBordismB.carrier ∞) b).trans q
  let α := Diffeomorph.sumAssoc (𝓡∂ (2 + 1)) M.toBordismB.carrier ∞ N.toBordismB.carrier
    L.toBordismB.carrier
  let θ := ΦP.symm.trans (α.trans ΦQ)
  have hΦP : CGP.IsBordismEquiv ((M.toBordismB.sum N.toBordismB).sum L.toBordismB) P.toBordismB
      ΦP :=
    (isBordismEquiv_sumCongr ha (isBordismEquiv_of_forall
      (Manifold.Orientation.Preserves.id _) (fun _ => rfl) fun _ => rfl)).trans hp
  have hΦQ : CGP.IsBordismEquiv (M.toBordismB.sum (N.toBordismB.sum L.toBordismB)) Q.toBordismB
      ΦQ :=
    (isBordismEquiv_sumCongr (isBordismEquiv_of_forall
      (Manifold.Orientation.Preserves.id _) (fun _ => rfl) fun _ => rfl) hb).trans hq
  have hα : CGP.IsBordismEquiv
      (((M.toBordismB.sum N.toBordismB).sum L.toBordismB).relabelOut
        (ClosedOrientedManifold.sumAssoc T.surface T'.surface T''.surface)
        (ClosedOrientedManifold.preserves_sumAssoc _ _ _))
      ((M.toBordismB.sum (N.toBordismB.sum L.toBordismB)).relabelIn
        (ClosedOrientedManifold.sumAssoc S.surface S'.surface S''.surface)
        (ClosedOrientedManifold.preserves_sumAssoc _ _ _)) α := by
    refine isBordismEquiv_of_forall (Manifold.Orientation.preserves_sumAssoc _ _ _) ?_ ?_
    · rintro ⟨t, (x | x) | x⟩ <;> rfl
    · rintro ⟨t, y | y | y⟩ <;> rfl
  have hθ : CGP.IsBordismEquiv (P.relabelOut (SurfaceIso.sumAssoc T T' T'')).toBordismB
      (Q.relabelIn (SurfaceIso.sumAssoc S S' S'')).toBordismB θ :=
    have h₁ := isBordismEquiv_relabelOut hΦP.symm
      (ClosedOrientedManifold.sumAssoc T.surface T'.surface T''.surface)
      (ClosedOrientedManifold.preserves_sumAssoc _ _ _)
    have h₂ := isBordismEquiv_relabelIn hΦQ
      (ClosedOrientedManifold.sumAssoc S.surface S'.surface S''.surface)
      (ClosedOrientedManifold.preserves_sumAssoc _ _ _)
    h₁.trans (hα.trans h₂)
  have hθd : MDifferentiable (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) θ := θ.mdifferentiable (by simp)
  have eM : (θ ∘ p ∘ Sum.inl) ∘ a ∘ Sum.inl =
      (q ∘ Sum.inl : M.toBordismB.carrier → Q.toBordismB.carrier) :=
    funext fun x => congrArg (α.trans ΦQ) (ΦP.symm_apply_apply (Sum.inl (Sum.inl x)))
  have eN : (θ ∘ p ∘ Sum.inl) ∘ a ∘ Sum.inr =
      ((q ∘ Sum.inr) ∘ b ∘ Sum.inl : N.toBordismB.carrier → Q.toBordismB.carrier) :=
    funext fun x => congrArg (α.trans ΦQ) (ΦP.symm_apply_apply (Sum.inl (Sum.inr x)))
  have eL : θ ∘ p ∘ Sum.inr =
      ((q ∘ Sum.inr) ∘ b ∘ Sum.inr : L.toBordismB.carrier → Q.toBordismB.carrier) :=
    funext fun x => congrArg (α.trans ΦQ) (ΦP.symm_apply_apply (Sum.inr x))
  refine ⟨θ, hθ, ?_, ?_⟩
  · show P.graph.figure.map θ = Q.graph.figure
    rw [map_figure_of_union hp₁ hp₂ θ hθd,
      map_figure_of_union ha₁ ha₂ (θ ∘ p ∘ Sum.inl) (fun x =>
        hθd.mdifferentiableAt.comp x
          ((Manifold.mdifferentiableAt_comp_inl p _).2 (p.mdifferentiable (by simp) _))),
      eM, eN, eL]
    have hQ' := map_figure_of_union hb₁ hb₂ (q ∘ Sum.inr) (fun x =>
      (Manifold.mdifferentiableAt_comp_inr q _).2 (q.mdifferentiable (by simp) _))
    exact Prod.ext ((union_assoc _ _ _).trans (Eq.trans (by rw [hQ']) hq₁.symm))
      ((union_assoc _ _ _).trans (Eq.trans (by rw [hQ']) hq₂.symm))
  · show P.weight = Q.weight
    rw [wp, wa, wq, wb, add_assoc]

/-- **The symmetry of disjoint unions is natural.** -/
theorem comm_natural {M : DecoratedCobordism S T} {N : DecoratedCobordism S' T'}
    {P : DecoratedCobordism (S.sum S') (T.sum T')} {Q : DecoratedCobordism (S'.sum S) (T'.sum T)}
    {A : DecoratedCobordism (T.sum T') (T'.sum T)} {B : DecoratedCobordism (S.sum S') (S'.sum S)}
    {X Y : DecoratedCobordism (S.sum S') (T'.sum T)}
    (hP : M.IsDisjointUnion N P) (hQ : N.IsDisjointUnion M Q)
    (hA : A.IsMappingCylinder (SurfaceIso.sumComm T T').toDiffeomorph)
    (hB : B.IsMappingCylinder (SurfaceIso.sumComm S S').toDiffeomorph)
    (hX : P.IsGluing A X) (hY : B.IsGluing Q Y) : X.IsDiffeomorphic Y := by
  refine (hA.gluing_right hX).trans (IsDiffeomorphic.trans ?_ (hB.gluing_left hY).symm)
  obtain ⟨p, hp, hp₁, hp₂, wp⟩ := hP
  obtain ⟨q, hq, hq₁, hq₂, wq⟩ := hQ
  let σ := Diffeomorph.sumComm (𝓡∂ (2 + 1)) M.toBordismB.carrier ∞ N.toBordismB.carrier
  let θ := p.symm.trans (σ.trans q)
  have hσ : CGP.IsBordismEquiv
      ((M.toBordismB.sum N.toBordismB).relabelOut
        (ClosedOrientedManifold.sumComm T.surface T'.surface)
        (ClosedOrientedManifold.preserves_sumComm _ _))
      ((N.toBordismB.sum M.toBordismB).relabelIn
        (ClosedOrientedManifold.sumComm S.surface S'.surface)
        (ClosedOrientedManifold.preserves_sumComm _ _)) σ := by
    refine isBordismEquiv_of_forall (Manifold.Orientation.preserves_sumSwap _ _) ?_ ?_
    · rintro ⟨t, x | x⟩ <;> rfl
    · rintro ⟨t, y | y⟩ <;> rfl
  have hθ : CGP.IsBordismEquiv (P.relabelOut (SurfaceIso.sumComm T T')).toBordismB
      (Q.relabelIn (SurfaceIso.sumComm S S')).toBordismB θ :=
    have h₁ := isBordismEquiv_relabelOut hp.symm
      (ClosedOrientedManifold.sumComm T.surface T'.surface)
      (ClosedOrientedManifold.preserves_sumComm _ _)
    have h₂ := isBordismEquiv_relabelIn hq
      (ClosedOrientedManifold.sumComm S.surface S'.surface)
      (ClosedOrientedManifold.preserves_sumComm _ _)
    h₁.trans (hσ.trans h₂)
  have eM : θ ∘ p ∘ Sum.inl = (q ∘ Sum.inr : M.toBordismB.carrier → Q.toBordismB.carrier) :=
    funext fun x => congrArg (σ.trans q) (p.symm_apply_apply (Sum.inl x))
  have eN : θ ∘ p ∘ Sum.inr = (q ∘ Sum.inl : N.toBordismB.carrier → Q.toBordismB.carrier) :=
    funext fun x => congrArg (σ.trans q) (p.symm_apply_apply (Sum.inr x))
  refine ⟨θ, hθ, ?_, ?_⟩
  · show P.graph.figure.map θ = Q.graph.figure
    rw [map_figure_of_union hp₁ hp₂ θ (θ.mdifferentiable (by simp)), eM, eN]
    exact Prod.ext ((union_comm _ _).trans hq₁.symm) ((union_comm _ _).trans hq₂.symm)
  · show P.weight = Q.weight
    rw [wp, wq, add_comm]

/-- **The unit of disjoint unions is natural.** -/
theorem empty_natural {M : DecoratedCobordism S T}
    {I : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty}
    {P : DecoratedCobordism (S.sum DecoratedSurface.empty) (T.sum DecoratedSurface.empty)}
    {A : DecoratedCobordism (T.sum DecoratedSurface.empty) T}
    {B : DecoratedCobordism (S.sum DecoratedSurface.empty) S}
    {X Y : DecoratedCobordism (S.sum DecoratedSurface.empty) T}
    (hI : I.IsMappingCylinder
      (SurfaceIso.refl (DecoratedSurface.empty : DecoratedSurface C)).toDiffeomorph)
    (hP : M.IsDisjointUnion I P)
    (hA : A.IsMappingCylinder (SurfaceIso.sumEmpty T).toDiffeomorph)
    (hB : B.IsMappingCylinder (SurfaceIso.sumEmpty S).toDiffeomorph)
    (hX : P.IsGluing A X) (hY : B.IsGluing M Y) : X.IsDiffeomorphic Y := by
  refine (hA.gluing_right hX).trans (IsDiffeomorphic.trans ?_ (hB.gluing_left hY).symm)
  obtain ⟨i, hi, hIfig, wI⟩ := hI
  obtain ⟨p, hp, hp₁, hp₂, wp⟩ := hP
  have : IsEmpty I.toBordismB.carrier := Function.isEmpty (fun x => (i x).2)
  let θ := p.symm.trans (Diffeomorph.sumEmpty (𝓡∂ (2 + 1)) M.toBordismB.carrier ∞)
  have hσ : CGP.IsBordismEquiv
      ((M.toBordismB.sum I.toBordismB).relabelOut
        (ClosedOrientedManifold.sumEmpty T.surface)
        (ClosedOrientedManifold.preserves_sumEmpty _))
      (M.toBordismB.relabelIn (ClosedOrientedManifold.sumEmpty S.surface)
        (ClosedOrientedManifold.preserves_sumEmpty _))
      (Diffeomorph.sumEmpty (𝓡∂ (2 + 1)) M.toBordismB.carrier ∞) := by
    refine isBordismEquiv_of_forall (Manifold.Orientation.preserves_sumEmpty _ _) ?_ ?_
    · rintro ⟨t, x | x⟩
      · rfl
      · exact isEmptyElim x
    · rintro ⟨t, y⟩
      rfl
  have hθ : CGP.IsBordismEquiv (P.relabelOut (SurfaceIso.sumEmpty T)).toBordismB
      (M.relabelIn (SurfaceIso.sumEmpty S)).toBordismB θ :=
    have h₁ := isBordismEquiv_relabelOut hp.symm (ClosedOrientedManifold.sumEmpty T.surface)
      (ClosedOrientedManifold.preserves_sumEmpty _)
    h₁.trans hσ
  have eM : θ ∘ p ∘ Sum.inl = (id : M.toBordismB.carrier → M.toBordismB.carrier) :=
    funext fun x => congrArg (Diffeomorph.sumEmpty (𝓡∂ (2 + 1)) M.toBordismB.carrier ∞)
      (p.symm_apply_apply (Sum.inl x))
  have hI₁ : I.graph.figure.1 = ∅ := eq_empty_of_forall_notMem fun z _ => isEmptyElim z.1
  have hI₂ : I.graph.figure.2 = ∅ := by rw [hIfig]; rfl
  refine ⟨θ, hθ, ?_, ?_⟩
  · show P.graph.figure.map θ = M.graph.figure
    rw [map_figure_of_union hp₁ hp₂ θ (θ.mdifferentiable (by simp)), eM,
      BordismFigure.map_id_eq]
    refine Prod.ext ?_ ?_
    · exact (congrArg (_ ∪ ·) ((congrArg (image _) hI₁).trans (image_empty _))).trans
        (union_empty _)
    · exact (congrArg (_ ∪ ·) ((congrArg (image _) hI₂).trans (image_empty _))).trans
        (union_empty _)
  · show P.weight = M.weight
    rw [wp, wI, add_zero]

end DecoratedCobordism

end DGGPR

end
