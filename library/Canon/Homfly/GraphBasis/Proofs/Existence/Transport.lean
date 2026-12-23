/-
Spine handlebodies of surfaces built from those of their components.
-/
import Canon.Bridge.Proofs.BHMV.CupForm
import Canon.Homfly.GraphBasis.Proofs.Spine.Interface
import Canon.Lemmas.Bordism.Components
import Canon.Lemmas.DGGPR.LawsHold.Relabel
import Canon.Lemmas.DGGPR.LawsHold.UnionGluing
import Canon.Lemmas.DGGPR.Operations.Union
import Canon.Other.Proofs.Lemmas.Algebra.LagrangianExistence
import Canon.Other.Proofs.Lemmas.Manifold.RealFirstCohomologyFinite
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PointedSphere

/-!
# Spine handlebodies of diffeomorphic and of disjoint surfaces

A spine handlebody of a decorated surface is one of every decorated surface to which a
diffeomorphism carries the marked points, whatever the Lagrangian subspaces, and two spine
handlebodies side by side are one of the disjoint union.

## Main results

* `SkeinStructure.GraphBasis.exists_spine_of_diffeomorph`.
* `SkeinStructure.GraphBasis.exists_spine_sum`.
* `SkeinStructure.GraphBasis.exists_spine_of_components`: it is enough to treat connected
  surfaces.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set DGGPR Function

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis

variable {C : Type u}

/-- Every closed oriented surface has a Lagrangian subspace. -/
theorem exists_isLagrangianB (F : ClosedOrientedManifold 2) :
    ∃ L, F.IsLagrangianB L := by
  have := Canon.ClosedOrientedManifold.finiteDimensional_realFirstCohomology F.toOther
  obtain ⟨l, hl⟩ := Canon.exists_isLagrangian F.toOther.cupForm_isAlt
  exact ⟨_, (ExtendedSurface.ofOther ⟨F.toOther, l, hl⟩).isLagrangian⟩

/-- The complement of two subsets in a disjoint union is the disjoint union of their complements. -/
def complSumHomeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (A : Set X)
    (B : Set Y) : ({x // x ∉ A} ⊕ {y // y ∉ B}) ≃ₜ
      {z : X ⊕ Y // z ∉ Sum.inl '' A ∪ Sum.inr '' B} :=
  Equiv.toHomeomorphOfContinuousOpen
    { toFun := Sum.elim (fun x => ⟨Sum.inl x.1, by simpa using x.2⟩)
        fun y => ⟨Sum.inr y.1, by simpa using y.2⟩
      invFun := fun z => match z with
        | ⟨Sum.inl x, h⟩ => Sum.inl ⟨x, fun hx => h (Or.inl ⟨x, hx, rfl⟩)⟩
        | ⟨Sum.inr y, h⟩ => Sum.inr ⟨y, fun hy => h (Or.inr ⟨y, hy, rfl⟩)⟩
      left_inv := by rintro (x | y) <;> rfl
      right_inv := by rintro ⟨x | y, h⟩ <;> rfl }
    ((continuous_inl.comp continuous_subtype_val).subtype_mk _ |>.sumElim
      ((continuous_inr.comp continuous_subtype_val).subtype_mk _))
    (isOpenMap_sum.2 ⟨fun U hU => by
      obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
      refine isOpen_induced_iff.2 ⟨Sum.inl '' V, isOpenMap_inl V hV, ?_⟩
      ext ⟨z, hz⟩
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, fun h => hz (Or.inl ⟨x, h, rfl⟩)⟩, hx, rfl⟩
      · rintro ⟨x, hx, e⟩
        exact ⟨x.1, hx, congrArg Subtype.val e⟩, fun U hU => by
      obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
      refine isOpen_induced_iff.2 ⟨Sum.inr '' V, isOpenMap_inr V hV, ?_⟩
      ext ⟨z, hz⟩
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, fun h => hz (Or.inr ⟨x, h, rfl⟩)⟩, hx, rfl⟩
      · rintro ⟨x, hx, e⟩
        exact ⟨x.1, hx, congrArg Subtype.val e⟩⟩)

/-- Marked points of the first summand are determined by their copies in the disjoint union. -/
theorem injective_inl {F N : ClosedOrientedManifold 2} :
    Injective (MarkedPoint.inl : MarkedPoint C F → MarkedPoint C (F.sum N)) := by
  intro p q e
  exact MarkedPoint.ext_of (Sum.inl_injective (congrArg MarkedPoint.pt e))
    (congrArg (fun m : MarkedPoint C (F.sum N) => m.positive) e)
    (congrArg (fun m : MarkedPoint C (F.sum N) => (m.vec : EuclideanSpace ℝ (Fin 2))) e)
    (congrArg (fun m : MarkedPoint C (F.sum N) => m.colour) e)

/-- Marked points of the second summand are determined by their copies in the disjoint union. -/
theorem injective_inr {F N : ClosedOrientedManifold 2} :
    Injective (MarkedPoint.inr : MarkedPoint C N → MarkedPoint C (F.sum N)) := by
  intro p q e
  exact MarkedPoint.ext_of (Sum.inr_injective (congrArg MarkedPoint.pt e))
    (congrArg (fun m : MarkedPoint C (F.sum N) => m.positive) e)
    (congrArg (fun m : MarkedPoint C (F.sum N) => (m.vec : EuclideanSpace ℝ (Fin 2))) e)
    (congrArg (fun m : MarkedPoint C (F.sum N) => m.colour) e)

/-- A diffeomorphism and back leaves a marked point in place. -/
theorem map_symm_map {F F' : ClosedOrientedManifold 2}
    (f : F.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ F'.carrier) (p : MarkedPoint C F) :
    MarkedPoint.map f.symm (MarkedPoint.map f p) = p := by
  rw [← MarkedPoint.map_trans f f.symm p, f.self_trans_symm, MarkedPoint.map_refl]

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A spine handlebody of a decorated surface gives one of every decorated surface to which a
diffeomorphism carries its marked points. -/
theorem exists_spine_of_diffeomorph {S T : DecoratedSurface C}
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier)
    (hf : S.surface.orientation.Preserves T.surface.orientation f)
    (hmarks : MarkedPoint.map f '' S.marks = T.marks)
    (hS : ∃ M : DecoratedCobordism DecoratedSurface.empty S, M.graph.IsSpine) :
    ∃ M : DecoratedCobordism DecoratedSurface.empty T, M.graph.IsSpine := by
  obtain ⟨M, hM⟩ := hS
  obtain ⟨h, hh⟩ := IsSpine.exists_homeomorph hM
  have hback : MarkedPoint.map f.symm '' T.marks = S.marks := by
    rw [← hmarks, image_image]
    exact (image_congr fun p _ => map_symm_map f p).trans (image_id' S.marks)
  let G : CobordismGraph (S := DecoratedSurface.empty) (S' := T)
      (M.toBordismB.relabelOut f hf) :=
    { bottom := M.graph.bottom
      top := M.graph.top
      diagram := M.graph.diagram
      nhd := M.graph.nhd
      chart := M.graph.chart
      isOpen_nhd := M.graph.isOpen_nhd
      support_subset_nhd := M.graph.support_subset_nhd
      contMDiffOn_chart := M.graph.contMDiffOn_chart
      injOn_chart := M.graph.injOn_chart
      preservesAt_chart := M.graph.preservesAt_chart
      bottom_end := M.graph.bottom_end
      marks_bottom := M.graph.marks_bottom
      top_end := fun a ha => by
        obtain ⟨p', hp', hne, hend⟩ := M.graph.top_end a ha
        rw [← hback] at hp'
        obtain ⟨p, hp, rfl⟩ := hp'
        exact ⟨p, hp, hne, hend.relabel f.symm⟩
      marks_top := fun p hp => by
        obtain ⟨a, ha, hne, hend⟩ := M.graph.marks_top _ (hback ▸ mem_image_of_mem _ hp)
        exact ⟨a, ha, hne, hend.relabel f.symm⟩ }
  have hpt : ∀ x, f x ∈ MarkedPoint.pt '' T.marks ↔ x ∈ MarkedPoint.pt '' S.marks := by
    intro x
    rw [← hmarks, image_image]
    exact ⟨fun ⟨p, hp, e⟩ => ⟨p, hp, f.injective e⟩, fun ⟨p, hp, e⟩ => ⟨p, hp, congrArg f e⟩⟩
  have hsupp : G.support = M.graph.support := by
    have e : (M.toBordismB.relabelOut f hf).outEnd '' (MarkedPoint.pt '' T.marks) =
        M.toBordismB.outEnd '' (MarkedPoint.pt '' S.marks) := by
      ext w
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨f.symm y, (hpt _).1 (by rwa [f.apply_symm_apply]), rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨f x, (hpt _).2 hx, congrArg M.toBordismB.outEnd (f.symm_apply_apply x)⟩
    unfold CobordismGraph.support
    rw [e]
    rfl
  refine ⟨⟨M.toBordismB.relabelOut f hf, G, M.weight⟩,
    IsSpine.of_legs hM (fun c => ⟨c, fun _ => rfl⟩)
      ⟨((Homeomorph.refl _).subtype fun x => iff_of_eq (congrArg (x ∉ ·) hsupp)).trans
        (h.trans (Homeomorph.prodCongr (f.toHomeomorph.subtype fun x => not_congr (hpt x).symm)
          (Homeomorph.refl _))), fun x p hxp => ?_⟩⟩
  have hp : f.symm p.1 ∉ MarkedPoint.pt '' S.marks := fun e =>
    p.2 (by simpa using (hpt _).2 e)
  have := hh ⟨x.1, hsupp ▸ x.2⟩ ⟨f.symm p.1, hp⟩ hxp
  show Prod.map _ _ (h _) = _
  refine (congrArg (Prod.map _ _) this).trans (Prod.ext (Subtype.ext ?_) rfl)
  exact f.apply_symm_apply p.1

/-- Spine handlebodies side by side form a spine handlebody of the disjoint union. -/
theorem exists_spine_sum {S T : DecoratedSurface C}
    (hS : ∃ M : DecoratedCobordism DecoratedSurface.empty S, M.graph.IsSpine)
    (hT : ∃ M : DecoratedCobordism DecoratedSurface.empty T, M.graph.IsSpine) :
    ∃ M : DecoratedCobordism DecoratedSurface.empty (S.sum T), M.graph.IsSpine := by
  obtain ⟨M, hM⟩ := hS
  obtain ⟨N, hN⟩ := hT
  obtain ⟨h, hh⟩ := IsSpine.exists_homeomorph hM
  obtain ⟨h', hh'⟩ := IsSpine.exists_homeomorph hN
  have hδ : (1 / 8 : ℝ) ∈ Ioc (0 : ℝ) (1 / 8) := ⟨by norm_num, le_rfl⟩
  let X : DecoratedCobordism (DecoratedSurface.empty.sum DecoratedSurface.empty) (S.sum T) :=
    ⟨M.toBordismB.sum N.toBordismB, M.graph.juxtapose N.graph hδ, M.weight + N.weight⟩
  have hsupp :
      (X.relabelIn (SurfaceIso.sumEmpty (DecoratedSurface.empty (C := C))).symm).graph.support =
      Sum.inl '' M.graph.support ∪ Sum.inr '' N.graph.support :=
    (X.graph.support_relabelIn _).trans
      (DecoratedCobordism.support_eq_of_disjointUnion (X := X) (ψ := Diffeomorph.refl _ _ _)
        (CGP.isBordismEquiv_refl _) (M.graph.figure_juxtapose_fst N.graph hδ)
        (M.graph.figure_juxtapose_snd N.graph hδ))
  refine ⟨X.relabelIn (SurfaceIso.sumEmpty (DecoratedSurface.empty (C := C))).symm,
    IsSpine.of_legs_add hM hN (fun c => ?_) ?_⟩
  · change Fin (M.graph.diagram.graph.coupons + N.graph.diagram.graph.coupons) at c
    induction c using Fin.addCases with
    | left c =>
      refine Or.inl ⟨c, fun top => ?_⟩
      show ((M.graph.diagram.graph.sum N.graph.diagram.graph).legs _ top).length = _
      simp [RibbonGraphB.sum]
    | right c =>
      refine Or.inr ⟨c, fun top => ?_⟩
      show ((M.graph.diagram.graph.sum N.graph.diagram.graph).legs _ top).length = _
      simp [RibbonGraphB.sum]
  · have hpt : ∀ z, z ∈ MarkedPoint.pt '' (S.sum T).marks ↔
        z ∈ Sum.inl '' (MarkedPoint.pt '' S.marks) ∪ Sum.inr '' (MarkedPoint.pt '' T.marks) := by
      rintro (x | y)
      · exact (DecoratedSurface.inl_mem_pt_sum S T x).trans ⟨fun h => Or.inl ⟨x, h, rfl⟩,
          by rintro (⟨_, h, e⟩ | ⟨_, -, e⟩) <;> cases e; exact h⟩
      · exact (DecoratedSurface.inr_mem_pt_sum S T y).trans ⟨fun h => Or.inr ⟨y, h, rfl⟩,
          by rintro (⟨_, -, e⟩ | ⟨_, h, e⟩) <;> cases e; exact h⟩
    let e := ((((Homeomorph.refl _).subtype fun x => iff_of_eq (congrArg (x ∉ ·) hsupp)).trans
      (complSumHomeomorph M.graph.support N.graph.support).symm).trans
      (h.sumCongr h')).trans
      (Homeomorph.sumProdDistrib.symm.trans (Homeomorph.prodCongr
        ((complSumHomeomorph _ _).trans
          ((Homeomorph.refl (S.sum T).surface.carrier).subtype
            (q := fun z => z ∉ MarkedPoint.pt '' (S.sum T).marks)
            fun z => not_congr (hpt z).symm))
        (Homeomorph.refl _)))
    refine ⟨e, fun x p hxp => ?_⟩
    obtain ⟨x, hx⟩ := x
    obtain ⟨p | p, hp⟩ := p
    · subst hxp
      have hp' : p ∉ MarkedPoint.pt '' S.marks := fun e =>
        hp ((DecoratedSurface.inl_mem_pt_sum S T p).2 e)
      have hm : M.toBordismB.outEnd p ∉ M.graph.support := fun e =>
        hx (hsupp ▸ Or.inl ⟨_, e, rfl⟩)
      show (Homeomorph.prodCongr _ _) (Homeomorph.sumProdDistrib.symm
        (Sum.inl (h ⟨M.toBordismB.outEnd p, hm⟩))) = _
      rw [hh ⟨_, hm⟩ ⟨p, hp'⟩ rfl]
      rfl
    · subst hxp
      have hp' : p ∉ MarkedPoint.pt '' T.marks := fun e =>
        hp ((DecoratedSurface.inr_mem_pt_sum S T p).2 e)
      have hm : N.toBordismB.outEnd p ∉ N.graph.support := fun e =>
        hx (hsupp ▸ Or.inr ⟨_, e, rfl⟩)
      show (Homeomorph.prodCongr _ _) (Homeomorph.sumProdDistrib.symm
        (Sum.inr (h' ⟨N.toBordismB.outEnd p, hm⟩))) = _
      rw [hh' ⟨_, hm⟩ ⟨p, hp'⟩ rfl]
      rfl

/-- If every decorated surface on a connected surface has a spine handlebody, and the empty one
has, then every decorated surface has. -/
theorem exists_spine_of_components
    (hempty : ∃ M : DecoratedCobordism (DecoratedSurface.empty (C := C)) DecoratedSurface.empty,
      M.graph.IsSpine)
    (hconn : ∀ S : DecoratedSurface C, ConnectedSpace S.surface.carrier →
      ∃ M : DecoratedCobordism DecoratedSurface.empty S, M.graph.IsSpine)
    (S : DecoratedSurface C) :
    ∃ M : DecoratedCobordism DecoratedSurface.empty S, M.graph.IsSpine := by
  suffices h : ∀ (F : ClosedOrientedManifold 2) (S : DecoratedSurface C)
      (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ F.carrier),
      S.surface.orientation.Preserves F.orientation f →
        ∃ M : DecoratedCobordism DecoratedSurface.empty S, M.graph.IsSpine from
    h S.surface S (Diffeomorph.refl _ _ _) (Manifold.Orientation.Preserves.id _)
  intro F
  induction F using ClosedOrientedManifold.induction_on_components with
  | hdiff F F' φ hφ ih =>
    intro S f hf
    exact ih S (f.trans φ.symm) (Manifold.Orientation.Preserves.diffeomorph_trans hf
      (Manifold.Orientation.Preserves.diffeomorph_symm hφ))
  | hempty =>
    intro S f hf
    have : IsEmpty S.surface.carrier := f.toEquiv.isEmpty
    refine exists_spine_of_diffeomorph (S := DecoratedSurface.empty) (T := S)
      { toEquiv := Equiv.equivOfIsEmpty _ _
        contMDiff_toFun := fun x => isEmptyElim x
        contMDiff_invFun := fun x => isEmptyElim x }
      (Manifold.Orientation.preserves_of_isEmpty _ _ _) ?_ hempty
    have hM : S.marks = ∅ := Set.eq_empty_iff_forall_notMem.2 fun p => isEmptyElim p.pt
    rw [hM]
    exact image_empty _
  | hsum F N hF ih =>
    intro S f hf
    obtain ⟨L, hL⟩ := exists_isLagrangianB F
    obtain ⟨L', hL'⟩ := exists_isLagrangianB N
    -- the marked points carried to the two summands
    let P : Set (MarkedPoint C (F.sum N)) := MarkedPoint.map f '' S.marks
    have hPfin : P.Finite := S.finite_marks.image _
    have hPinj : InjOn MarkedPoint.pt P := by
      rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ e
      exact congrArg _ (S.injOn_pt hp hq (f.injective e))
    let S₁ : DecoratedSurface C :=
      { surface := F, lagrangian := L, isLagrangian := hL
        marks := MarkedPoint.inl ⁻¹' P
        finite_marks := hPfin.preimage injective_inl.injOn
        injOn_pt := fun p hp q hq e => injective_inl (hPinj hp hq (congrArg Sum.inl e)) }
    let S₂ : DecoratedSurface C :=
      { surface := N, lagrangian := L', isLagrangian := hL'
        marks := MarkedPoint.inr ⁻¹' P
        finite_marks := hPfin.preimage injective_inr.injOn
        injOn_pt := fun p hp q hq e => injective_inr (hPinj hp hq (congrArg Sum.inr e)) }
    refine exists_spine_of_diffeomorph (S := S₁.sum S₂) (T := S) f.symm
      (Manifold.Orientation.Preserves.diffeomorph_symm hf) ?_
      (exists_spine_sum (hconn S₁ hF)
        (ih S₂ (Diffeomorph.refl _ _ _) (Manifold.Orientation.Preserves.id _)))
    have hsplit : (S₁.sum S₂).marks = P := by
      refine Subset.antisymm (union_subset (image_preimage_subset _ _) (image_preimage_subset _ _))
        fun p hp => ?_
      obtain ⟨x | x, pos, v, hv, c⟩ := p
      · exact Or.inl ⟨⟨x, pos, v, hv, c⟩, hp, rfl⟩
      · exact Or.inr ⟨⟨x, pos, v, hv, c⟩, hp, rfl⟩
    rw [hsplit]
    exact (image_image _ _ _).trans
      ((image_congr fun p _ => map_symm_map f p).trans (image_id' S.marks))

/-- If for every genus and every row of coloured signs some points of the model surface with
these colours and signs have a spine handlebody, then so does every connected decorated
surface. -/
theorem exists_spine_of_connected {F : ℕ → ClosedOrientedManifold 2}
    (hF : ∀ G, ConnectedSpace (F G).carrier)
    (hdiff : ∀ (S : ClosedOrientedManifold 2) [ConnectedSpace S.carrier],
      ∃ G, ∃ e : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (F G).carrier,
        S.orientation.Preserves (F G).orientation e)
    (hmodel : ∀ (G n : ℕ) (row : Fin n → C × Bool), ∃ p : Fin n → MarkedPoint C (F G),
      Injective (fun i => (p i).pt) ∧ (∀ i, ((p i).colour, (p i).positive) = row i) ∧
        ∃ S : DecoratedSurface C, ∃ h : S.surface = F G,
          h ▸ S.marks = range p ∧
          ∃ M : DecoratedCobordism DecoratedSurface.empty S, M.graph.IsSpine)
    (S : DecoratedSurface C) [hS : ConnectedSpace S.surface.carrier] :
    ∃ M : DecoratedCobordism DecoratedSurface.empty S, M.graph.IsSpine := by
  obtain ⟨G, e, he⟩ := hdiff S.surface
  have := hF G
  obtain ⟨n, enum, henum⟩ := S.finite_marks.fin_embedding
  obtain ⟨p, hp, hrow, T, hT, hmarks, hM⟩ :=
    hmodel G n fun i => ((enum i).colour, (enum i).positive)
  obtain ⟨⟨F', L, hL⟩, P, hPf, hPi⟩ := T
  obtain rfl : F' = F G := hT
  obtain rfl : P = range p := hmarks
  let a : Fin n → TangentBundle (𝓡 2) (F G).carrier := fun i => ⟨(p i).pt, (p i).vec⟩
  let b : Fin n → TangentBundle (𝓡 2) (F G).carrier :=
    fun i => ⟨e (enum i).pt, (MarkedPoint.map e (enum i)).vec⟩
  obtain ⟨g, hg, hgb⟩ := Canon.exists_isCompactlyIsotopicToId_vectors (F G).toOther.orientation
    (p := a) (q := b) hp
    (fun i j h => enum.injective (S.injOn_pt (henum ▸ mem_range_self i) (henum ▸ mem_range_self j)
      (e.injective h)))
    (fun i => (p i).vec_ne_zero) (fun i => (MarkedPoint.map e (enum i)).vec_ne_zero)
  obtain ⟨φ, rfl⟩ := hg.isIsotopicToIdIn_univ.exists_diffeomorph
  have hφ : (F G).orientation.Preserves (F G).orientation φ :=
    (Manifold.Orientation.preserves_toOther_iff _ _ _).1 hg.isOrientationPreserving
  refine exists_spine_of_diffeomorph (T := S) (φ.trans e.symm)
    (Manifold.Orientation.Preserves.diffeomorph_trans hφ
      (Manifold.Orientation.Preserves.diffeomorph_symm he)) ?_ hM
  rw [← henum, ← range_comp]
  congr 1
  funext i
  have h1 : φ (p i).pt = e (enum i).pt := (congrArg Bundle.TotalSpace.proj (hgb i)).symm
  have h2 : MarkedPoint.map φ (p i) = MarkedPoint.map e (enum i) :=
    MarkedPoint.ext_of h1 (congrArg Prod.snd (hrow i))
      (eq_of_heq (Bundle.TotalSpace.ext_iff.1 (hgb i)).2).symm (congrArg Prod.fst (hrow i))
  show MarkedPoint.map (φ.trans e.symm) (p i) = enum i
  rw [MarkedPoint.map_trans, h2, map_symm_map]

end SkeinStructure.GraphBasis

end
