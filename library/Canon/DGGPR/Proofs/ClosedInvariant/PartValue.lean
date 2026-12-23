/-
The renormalised value of a clopen part of a closed decorated cobordism.
-/
import Canon.Bridge.Proofs.CGP.State.Value.ExistsModel
import Canon.DGGPR.Proofs.ClosedInvariant.PartGraph
import Canon.Lemmas.CGP.SphereGraphMap
import Canon.Lyubashenko.RenormalizedInvariant

/-!
# Renormalised values of the parts of closed decorated cobordisms

A clopen connected part of a closed decorated cobordism is a closed manifold over space after an
orientation-preserving diffeomorphism, and the renormalised invariant of its graph there is the
value of the part.  It follows open embeddings of cobordisms and is unique as the renormalised
invariant is one of diffeomorphic pairs.

## Main definitions

* `DGGPR.DecoratedCobordism.IsPartValue`: the values of a part.

## Main results

* `DGGPR.DecoratedCobordism.isPartValue_image_iff`: values follow open embeddings.
* `DGGPR.DecoratedCobordism.IsPartValue.unique`: at most one value.
* `DGGPR.DecoratedCobordism.exists_connected_value`: a connected closed admissible cobordism.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Function TopologicalSpace

noncomputable section

universe w v u

namespace RibbonGraphB.InManifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M'] {o' : Manifold.Orientation I' M'}
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {M'' : Type*} [TopologicalSpace M''] [ChartedSpace H'' M'']
  [IsManifold I'' ∞ M''] {o'' : Manifold.Orientation I'' M''}

/-- The image of the image of a graph under two diffeomorphisms is its image under a
diffeomorphism that is their composite as a map. -/
theorem mapDiffeomorph_mapDiffeomorph_of_eq (T : InManifold C o) (a : M ≃ₘ^∞⟮I, I'⟯ M')
    (ha : o.Preserves o' a) (b : M' ≃ₘ^∞⟮I', I''⟯ M'') (hb : o'.Preserves o'' b)
    (c : M ≃ₘ^∞⟮I, I''⟯ M'') (hc : o.Preserves o'' c) (h : ∀ x, b (a x) = c x) :
    (T.mapDiffeomorph a ha).mapDiffeomorph b hb = T.mapDiffeomorph c hc := by
  obtain rfl : c = a.trans b := Diffeomorph.ext fun x => (h x).symm
  refine InManifold.ext_figure (Prod.ext ?_ ?_)
  · show _ '' (_ '' T.strands) = _ '' T.strands
    rw [image_image]
    refine image_congr fun z _ => ?_
    rw [Diffeomorph.coe_trans, mfderiv_comp z.1 (b.mdifferentiable (by simp) _)
      (a.mdifferentiable (by simp) _)]
    rfl
  · show _ '' (_ '' T.coupons) = _ '' T.coupons
    rw [image_image]
    rfl

/-- The image of a graph has a ribbon of a colour when the graph has one. -/
theorem exists_strand_mapDiffeomorph {p : C → Prop} {T : InManifold C o}
    (a : M ≃ₘ^∞⟮I, I'⟯ M') (ha : o.Preserves o' a) (h : ∃ e ∈ T.strands, p e.2.2.2) :
    ∃ e ∈ (T.mapDiffeomorph a ha).strands, p e.2.2.2 := by
  obtain ⟨e, he, hp⟩ := h
  exact ⟨_, mem_image_of_mem _ he, hp⟩

end RibbonGraphB.InManifold

namespace DGGPR.DecoratedCobordism

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RigidCategory C] [Preadditive C] [Linear k C] [BraidedCategory C]
  (θ : 𝟭 C ≅ 𝟭 C) {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}
  (hF : TensorCat.IsDualCoend (𝟭 C) F i) (Λ : 𝟙_ C ⟶ F)
  (t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k) (D δ : k)

/-- A value of the part `U` of a closed decorated cobordism: the renormalised invariant of its
graph, with a projective colour, read in a closed connected manifold over space. -/
def IsPartValue (X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty) (U : Opens X.toBordismB.carrier) (z : k) : Prop :=
  ∃ (N : ClosedOrientedManifold 3) (_ : ConnectedSpace N.carrier)
    (f : U ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ N.carrier)
    (hf : (X.toBordismB.orientation.restrictOpens U).Preserves N.orientation f)
    (T : InManifold C (X.toBordismB.orientation.restrictOpens U)),
    X.IsPartGraph U T ∧ (∃ e ∈ T.strands, Projective e.2.2.2) ∧
      ∃ V, Lyubashenko.IsRenormalizedValueAt k θ hF Λ t D δ (T.mapDiffeomorph f hf) V z

section Transport

variable {θ hF Λ t D δ}
  {M X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty}
  {j : M.toBordismB.carrier → X.toBordismB.carrier}

/-- Values follow open embeddings that carry the graphs onto one another. -/
theorem isPartValue_image_iff (hl : IsLocalDiffeomorph (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j)
    (hinj : Injective j) (hor : M.toBordismB.orientation.Preserves X.toBordismB.orientation j)
    (hfig : X.graph.figure.part (range j) = M.graph.figure.map j)
    {U : Opens M.toBordismB.carrier} (hU : IsClosed (U : Set M.toBordismB.carrier))
    {V : Opens X.toBordismB.carrier} (hV : (V : Set X.toBordismB.carrier) = j '' U) (z : k) :
    M.IsPartValue θ hF Λ t D δ U z ↔ X.IsPartValue θ hF Λ t D δ V z := by
  obtain ⟨g, hg, hgo⟩ := exists_diffeomorph_part (U := U) (V := V) hl hinj hor hV
  have hjd : MDifferentiable (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j := hl.contMDiff.mdifferentiable (by simp)
  have hgs := hgo.diffeomorph_symm
  constructor
  · rintro ⟨N, hN, f, hf, T, hT, he, W, hz⟩
    refine ⟨N, hN, g.symm.trans f, hgs.diffeomorph_trans hf, T.mapDiffeomorph g hgo,
      hT.mapDiffeomorph hjd hinj hfig hV g hg hgo, InManifold.exists_strand_mapDiffeomorph g hgo he,
      W, ?_⟩
    rwa [InManifold.mapDiffeomorph_mapDiffeomorph_of_eq T g hgo _ _ f hf fun x =>
      congrArg f (g.symm_apply_apply x)]
  · rintro ⟨N, hN, f, hf, T', hT', he, W, hz⟩
    obtain ⟨e, he, hp⟩ := he
    have : Nonempty U := ⟨g.symm e.1⟩
    obtain ⟨T, hT⟩ := M.exists_isPartGraph U hU
    obtain rfl := hT'.unique (hT.mapDiffeomorph hjd hinj hfig hV g hg hgo)
    obtain ⟨e₀, he₀, rfl⟩ := he
    refine ⟨N, hN, g.trans f, hgo.diffeomorph_trans hf, T, hT, ⟨e₀, he₀, hp⟩, W, ?_⟩
    rwa [InManifold.mapDiffeomorph_mapDiffeomorph_of_eq T g hgo f hf _
      (hgo.diffeomorph_trans hf) fun x => rfl] at hz

end Transport

variable {θ hF Λ t D δ}
  {X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty}

/-- A part has at most one value. -/
theorem IsPartValue.unique
    (hinv : ∀ (N : Type) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
      [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
      (o : Manifold.Orientation (𝓡 3) N) (T : InManifold C o),
      (∃ e ∈ T.strands, Projective e.2.2.2) →
      ∀ (N' : Type) [TopologicalSpace N'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N']
        [IsManifold (𝓡 3) ∞ N'] [T2Space N'] [CompactSpace N'] [ConnectedSpace N']
        (o' : Manifold.Orientation (𝓡 3) N') (T' : InManifold C o')
        (f : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N'), Lyubashenko.IsPairDiffeomorphism f T T' →
        ∀ (V V' : C) (z z' : k), Lyubashenko.IsRenormalizedValueAt k θ hF Λ t D δ T V z →
          Lyubashenko.IsRenormalizedValueAt k θ hF Λ t D δ T' V' z' → z = z')
    {U : Opens X.toBordismB.carrier} {z z' : k} (h : X.IsPartValue θ hF Λ t D δ U z)
    (h' : X.IsPartValue θ hF Λ t D δ U z') : z = z' := by
  obtain ⟨N, hN, f, hf, T, hT, he, V, hz⟩ := h
  obtain ⟨N', hN', f', hf', T', hT', -, V', hz'⟩ := h'
  obtain rfl := hT'.unique hT
  refine hinv N.carrier N.orientation _ (InManifold.exists_strand_mapDiffeomorph f hf he)
    N'.carrier N'.orientation (T'.mapDiffeomorph f' hf') (f.symm.trans f')
    ⟨hf.diffeomorph_symm.diffeomorph_trans hf', ?_⟩ V V' z z' hz hz'
  rw [← InManifold.mapDiffeomorph_mapDiffeomorph_of_eq T' f hf _
    (hf.diffeomorph_symm.diffeomorph_trans hf') f' hf' fun x =>
      congrArg f' (f.symm_apply_apply x)]
  exact InManifold.carries_mapDiffeomorph _ _ _

/-- The values of a connected closed admissible cobordism are those of its graph in it, which
exist at every projective colour. -/
theorem exists_connected_value
    (hex : ∀ (N : Type) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
      [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
      (o : Manifold.Orientation (𝓡 3) N) (T : InManifold C o),
      (∃ e ∈ T.strands, Projective e.2.2.2) → ∀ e ∈ T.strands, Projective e.2.2.2 →
        ∃ z : k, Lyubashenko.IsRenormalizedValueAt k θ hF Λ t D δ T e.2.2.2 z)
    (hX : X.IsAdmissible) (hc : ConnectedSpace X.toBordismB.carrier) :
    ∃ T : InManifold C X.toBordismB.orientation, X.HasClosedGraph T ∧
      (∀ e ∈ T.strands, Projective e.2.2.2 →
        ∃ z, Lyubashenko.IsRenormalizedValueAt k θ hF Λ t D δ T e.2.2.2 z) ∧
      ∀ V z, Lyubashenko.IsRenormalizedValueAt k θ hF Λ t D δ T V z →
        X.IsPartValue θ hF Λ t D δ ⊤ z := by
  have : IsEmpty (DecoratedSurface.empty (C := C)).surface.carrier :=
    DecoratedSurface.isEmpty_surface_empty
  have hne : Nonempty X.toBordismB.carrier := hc.toNonempty
  have : Nonempty (⊤ : Opens X.toBordismB.carrier) := hne.map fun x => ⟨x, trivial⟩
  have huniv : IsClosed ((⊤ : Opens X.toBordismB.carrier) : Set X.toBordismB.carrier) :=
    isClosed_univ
  obtain ⟨T, hT⟩ := X.exists_isPartGraph ⊤ huniv
  obtain ⟨N, hN, f, hf⟩ := X.toBordismB.exists_partModel ⊤ huniv
    (show IsConnected (univ : Set X.toBordismB.carrier) from isConnected_univ)
  let d : (⊤ : Opens X.toBordismB.carrier) ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯
      X.toBordismB.carrier :=
    { toFun := Subtype.val
      invFun := fun x => ⟨x, trivial⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      contMDiff_toFun := contMDiff_subtype_val
      contMDiff_invFun := Manifold.contMDiff_opens_iff.2 contMDiff_id }
  have hd : (X.toBordismB.orientation.restrictOpens ⊤).Preserves X.toBordismB.orientation d :=
    X.toBordismB.orientation.restrictOpens_preserves ⊤
  have hfig : (T.mapDiffeomorph d hd).figure = X.graph.figure :=
    hT.trans (BordismFigure.part_univ _)
  have hfp := hd.diffeomorph_symm.diffeomorph_trans hf
  have he : ∃ e ∈ T.strands, Projective e.2.2.2 := by
    obtain ⟨x⟩ := hne
    obtain ⟨h, ρ, s, hs, -, hp⟩ := hX x (disjoint_right.2 fun _ ⟨p, _⟩ => isEmptyElim p)
    have hm : pushPoint (X.graph.chart h) (X.graph.diagram.strand ρ s,
        (1 * outward (X.graph.diagram.graph.dir ρ)) • deriv (X.graph.diagram.strand ρ) s,
        (1 : ℝ) • X.graph.diagram.framing ρ s + (0 : ℝ) • deriv (X.graph.diagram.strand ρ) s,
        X.graph.diagram.colouring.ribbon ρ) ∈ (T.mapDiffeomorph d hd).figure.1 := by
      rw [hfig]
      exact (X.graph.mem_figure_fst_iff _).2 ⟨h, _, ⟨ρ, s, Ioo_subset_Icc_self hs, 1, one_pos, 1,
        one_pos, 0, rfl⟩, X.support_diagram_subset_openCube
          (Or.inl (mem_iUnion.2 ⟨ρ, s, Ioo_subset_Icc_self hs, rfl⟩)), rfl⟩
    obtain ⟨e₀, he₀, he⟩ := hm
    exact ⟨e₀, he₀, (show e₀.2.2.2 = X.graph.diagram.colouring.ribbon ρ from
      congrArg (fun e => e.2.2.2) he).symm ▸ hp⟩
  refine ⟨T.mapDiffeomorph d hd, hfig, fun e hes hep => ?_, fun V z hz => ?_⟩
  · obtain ⟨e₀, he₀, rfl⟩ := hes
    obtain ⟨z, hR, n, L, Tb, φ, G, κ, x, hpres, hcut⟩ := hex N.carrier N.orientation
      (T.mapDiffeomorph f hf) (InManifold.exists_strand_mapDiffeomorph f hf he) _
      (mem_image_of_mem _ he₀) hep
    refine ⟨z, hR, n, L, Tb, fun y => (f.symm.trans d) (φ y), G, κ, x, ?_, hcut⟩
    rw [← InManifold.mapDiffeomorph_mapDiffeomorph_of_eq T f hf (f.symm.trans d)
      (hf.diffeomorph_symm.diffeomorph_trans hd) d hd fun x => congrArg d (f.symm_apply_apply x)]
    exact hpres.comp_diffeomorph _ _
  · obtain ⟨hR, n, L, Tb, φ, G, κ, x, hpres, hcut⟩ := hz
    refine ⟨N, hN, f, hf, T, hT, he, V, hR, n, L, Tb, fun y => (d.symm.trans f) (φ y), G, κ, x, ?_,
      hcut⟩
    rw [← InManifold.mapDiffeomorph_mapDiffeomorph_of_eq T d hd (d.symm.trans f) hfp f hf
      fun x => congrArg f (d.symm_apply_apply x)]
    exact hpres.comp_diffeomorph _ _

end DGGPR.DecoratedCobordism

end
