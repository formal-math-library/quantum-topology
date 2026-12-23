/-
A model of walls from one surface with a band.
-/
import Canon.DefectTQFT.Proofs.RTDefect.Model
import Canon.Lemmas.DefectTQFT.FRS.SurfacePairs
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.HalfPlaneEdge
import Canon.Lemmas.Manifold.LocalDiffeomorphOfCompLeft
import Canon.Lemmas.FieldTheoryResults.RTDefect.SlabOrientation

/-!
# Models of walls from one surface

A compact surface with a band in a bordism, coordinatised at its boundary by the circles of the
ends and coloured componentwise, gives a model of walls: its sheets are the components, oriented
by the band, with the regular modules and the product at the marked circle points.

## Main results

* `FieldTheoryResults.RTDefect.exists_wallModel_of_band`: the model.
-/

open Set Function Filter Topology TopologicalSpace CategoryTheory MonoidalCategory MonObj
open BordismB DefectTQFT DefectTQFT.RTDefect TensorCat
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {S S' : BordismB.ExtendedSurface}
  {P : CircleModel θ S} {P' : CircleModel θ S'}

omit [BraidedCategory C] [RightRigidCategory C] in
/-- The product is a boundary field from the regular module to itself. -/
theorem mul_mem_boundaryFields (A : C) [MonObj A] :
    μ[A] ∈ DefectTQFT.boundaryFields k (Mod.regular A) (Mod.regular A) A := by
  show CategoryStruct.comp (A ◁ μ[A]) μ[A] =
    CategoryStruct.comp (α_ A A A).inv (CategoryStruct.comp (μ[A] ▷ A) μ[A])
  rw [MonObj.mul_assoc, Iso.inv_hom_id_assoc]

/-- Open parts of surfaces keep their local diffeomorphisms into them. -/
theorem isLocalDiffeomorph_codRestrict {E H X E' H' Y : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X]
    [ChartedSpace H X] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold I' ∞ Y]
    {f : X → Y} (hf : IsLocalDiffeomorph I I' ∞ f) (U : Opens Y) (hU : ∀ x, f x ∈ U) :
    IsLocalDiffeomorph I I' ∞ fun x => (⟨f x, hU x⟩ : U) := fun x =>
  IsLocalDiffeomorphAt.of_comp_left (q := (Subtype.val : U → Y))
    (hf.contMDiff.continuous.subtype_mk hU).continuousAt
    (Manifold.isLocalDiffeomorph_subtype_val U _) (hf x)

variable (k) in
/-- **A model of walls from one surface**: its components, with their inclusions. -/
theorem exists_wallModel_of_band (V : BordismB S.surface S'.surface) {L : Type}
    [TopologicalSpace L] [T2Space L] [CompactSpace L] [ChartedSpace (EuclideanHalfSpace 2) L]
    [IsManifold (𝓡∂ 2) ∞ L] (c : L × ℝ → V.carrier)
    (hc : IsLocalDiffeomorph ((𝓡∂ 2).prod 𝓘(ℝ)) (𝓡∂ (2 + 1)) ∞ c) (hci : Injective c)
    (rim : Fin P.count ⊕ Fin P'.count → EuclideanHalfSpace 1 × Circle → L)
    (hr : ∀ b, IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ (rim b))
    (hri : Injective fun p : Σ _ : Fin P.count ⊕ Fin P'.count, EuclideanHalfSpace 1 × Circle =>
      rim p.1 p.2)
    (hbd : ∀ x ∈ (𝓡∂ 2).boundary L, ∃ b z, rim b (Manifold.halfLineMk 0, z) = x)
    (hprod : ∃ δ > (0 : ℝ), ∀ (u : EuclideanHalfSpace 1), u.1 0 < δ → ∀ z r,
      (∀ i, c (rim (.inl i) (u, z), r) = V.inCollar (u, P.annulus i (z, r))) ∧
        ∀ i, c (rim (.inr i) (u, z), r) = V.outCollar (u, P'.annulus i (z, r)))
    (col : L → WallAlgebra θ) (hcol : IsLocallyConstant col)
    (hcolr : ∀ b, col (rim b (Manifold.halfLineMk 0, 1)) = Sum.elim P.algebra P'.algebra b) :
    ∃ (M : WallModel k P P' V) (incl : ∀ a, (M.sheet a).carrier → L),
      (∀ a, IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ (incl a)) ∧
      Bijective (fun p : Σ a, (M.sheet a).carrier => incl p.1 p.2) ∧
      (∀ a y r, M.band a (y, r) = c (incl a y, r)) ∧ (∀ a y, M.algebra a = col (incl a y)) ∧
      ∀ b q, incl (M.owner b) (M.rim b q) = rim b q := by
  classical
  have : LocallyConnectedSpace L := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) L
  have : DiscreteTopology (ConnectedComponents L) := inferInstance
  have : Finite (ConnectedComponents L) := finite_of_compact_of_discrete
  let e := Finite.equivFin (ConnectedComponents L)
  let num : L → Fin (Nat.card (ConnectedComponents L)) := fun x => e (ConnectedComponents.mk x)
  have hnum : IsLocallyConstant num := IsLocallyConstant.iff_continuous _ |>.2
    (continuous_of_discreteTopology.comp ConnectedComponents.continuous_coe)
  let U : Fin (Nat.card (ConnectedComponents L)) → Opens L := fun a =>
    ⟨num ⁻¹' {a}, hnum.isOpen_fiber a⟩
  have hUc : ∀ a, ConnectedSpace (U a) := fun a => by
    obtain ⟨x, hx⟩ := ConnectedComponents.surjective_coe (e.symm a)
    have heq : ((U a : Opens L) : Set L) = connectedComponent x := by
      rw [← connectedComponents_preimage_singleton]
      ext y
      show num y = a ↔ ConnectedComponents.mk y = ConnectedComponents.mk x
      rw [hx, ← e.eq_symm_apply]
    exact isConnected_iff_connectedSpace.1 (heq ▸ isConnected_connectedComponent)
  have hUk : ∀ a, CompactSpace (U a) := fun a => isCompact_iff_compactSpace.1
    ((isClosed_singleton.preimage hnum.continuous).isCompact)
  let x₀ : ∀ a, U a := fun a => (hUc a).toNonempty.some
  have hsame : ∀ a (y : U a), col y.1 = col (x₀ a).1 := fun a y =>
    IsLocallyConstant.apply_eq_of_isPreconnected
      (f := col ∘ (Subtype.val : U a → L)) (hcol.comp_continuous continuous_subtype_val)
      (hUc a).toPreconnectedSpace.isPreconnected_univ (mem_univ _) (mem_univ _)
  obtain ⟨o, ho⟩ := exists_orientation_preserves_band (I := 𝓡∂ 2) (by simp) V.orientation
    FRS.realLine c hc
  -- the collars at the circles
  have : PreconnectedSpace (EuclideanHalfSpace 1) :=
    (Surjective.denseRange fun t => ⟨_, Manifold.halfLineMk_coord t⟩).preconnectedSpace
      Manifold.continuous_halfLineMk
  let own : Fin P.count ⊕ Fin P'.count → Fin (Nat.card (ConnectedComponents L)) := fun b =>
    num (rim b (Manifold.halfLineMk 0, 1))
  have hown : ∀ b q, rim b q ∈ U (own b) := fun b q =>
    IsLocallyConstant.apply_eq_of_isPreconnected (hnum.comp_continuous (hr b).contMDiff.continuous)
      isPreconnected_univ (mem_univ q) (mem_univ _)
  let rim' : ∀ b, EuclideanHalfSpace 1 × Circle → U (own b) := fun b q => ⟨rim b q, hown b q⟩
  let pt : ∀ a, {b // own b = a} → U a := fun a b =>
    ⟨rim b.1 (Manifold.halfLineMk 0, 1), b.2⟩
  have hbdry : ∀ a (b : {b // own b = a}), pt a b ∈ (𝓡∂ 2).boundary (U a) := fun a b => by
    refine ((Manifold.isLocalDiffeomorph_subtype_val (U a) _).isBoundaryPoint_iff (n := ∞)
      (by simp)).2 ?_
    refine ((hr b.1 _).isBoundaryPoint_iff (n := ∞) (by simp)).1 ?_
    show _ ∈ ((𝓡∂ 1).prod (𝓡 1)).boundary _
    rw [ModelWithCorners.boundary_of_boundaryless_right]
    refine ⟨?_, mem_univ _⟩
    rw [Manifold.HalfPlaneEdge.boundary_halfLine, mem_singleton_iff]
    ext i
    rw [Subsingleton.elim i 0]
    exact Manifold.halfLineCoord_mk_of_nonneg le_rfl
  choose vec hvec using fun a (b : {b // own b = a}) =>
    FRS.exists_isBoundaryPositive (o.restrictOpens (U a)) (pt a b)
  have hvec0 : ∀ a b, vec a b ≠ 0 := fun a b h => by
    obtain ⟨σ, hσ0, hσ⟩ := FRS.exists_sign_isBoundaryPositive (o.restrictOpens (U a)) (pt a b)
    have h1 : (0 : ℝ) < σ * 0 := ((hσ 0).1 (h ▸ hvec a b)).2
    linarith [mul_zero σ]
  let X : ∀ a, FRS.WorldSheet k (col (x₀ a).1).obj := fun a =>
    { carrier := U a
      compactSpace := hUk a
      orientation := o.restrictOpens (U a)
      Bulk := Empty
      bulkPt := fun b => b.elim
      bulkPt_interior := fun b => b.elim
      bulkPt_injective := fun b => b.elim
      bulkVec := fun b => b.elim
      bulkVec_ne_zero := fun b => b.elim
      bulkLeft := fun b => b.elim
      bulkRight := fun b => b.elim
      bulkField := fun b => b.elim
      bulkField_mem := fun b => b.elim
      Bdry := {b // own b = a}
      bdryPt := pt a
      bdryPt_boundary := hbdry a
      bdryPt_injective := fun b b' h => Subtype.ext (congrArg Sigma.fst (hri
        (a₁ := ⟨b.1, (Manifold.halfLineMk 0, 1)⟩) (a₂ := ⟨b'.1, (Manifold.halfLineMk 0, 1)⟩)
        (congrArg Subtype.val h)))
      bdryVec := vec a
      bdryVec_ne_zero := hvec0 a
      bdryVec_tangent := fun b => (hvec a b).1
      bdryColour := fun _ => (col (x₀ a).1).obj
      bdrySource := fun _ => Mod.regular _
      bdryTarget := fun _ => Mod.regular _
      bdryField := fun _ => μ[(col (x₀ a).1).obj]
      bdryField_mem := fun _ => mul_mem_boundaryFields _
      segmentLabel := fun _ => Mod.regular _
      isLocallyConstant_segmentLabel := IsLocallyConstant.const _
      segmentLabel_near := fun _ _ _ => ⟨univ, univ_mem, fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩ }
  let band : ∀ a, (X a).carrier × ℝ → V.carrier := fun a p => c (p.1.1, p.2)
  have hband : ∀ a, IsLocalDiffeomorph ((𝓡∂ 2).prod 𝓘(ℝ)) (𝓡∂ (2 + 1)) ∞ (band a) := fun a p =>
    (IsLocalDiffeomorphAt.prodMap (Manifold.isLocalDiffeomorph_subtype_val (U a) p.1)
      ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph p.2)).comp (𝓡∂ (2 + 1)) V.carrier (hc _)
  let M : WallModel k P P' V :=
    { count := Nat.card (ConnectedComponents L)
      algebra := fun a => col (x₀ a).1
      sheet := X
      isWallSheet := fun a =>
        ⟨inferInstanceAs (IsEmpty Empty), fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
          fun _ => rfl, fun b => hvec a b⟩
      connectedSpace := hUc
      band := band
      isLocalDiffeomorph_band := hband
      preserves_band := fun a p =>
        (ho (p.1.1, p.2)).comp (f := fun q : U a × ℝ => (q.1.1, q.2)) (x := p)
          ((o.restrictOpens_preserves (U a)).prodMap (Manifold.Orientation.Preserves.id _)
            (contMDiff_subtype_val.mdifferentiable one_ne_zero) mdifferentiable_id p)
          ((hc _).mdifferentiableAt (by simp))
          ((IsLocalDiffeomorphAt.prodMap (Manifold.isLocalDiffeomorph_subtype_val (U a) p.1)
            ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph p.2)).mdifferentiableAt (by simp))
      injective_band := by
        rintro ⟨a, ⟨y, hy⟩, r⟩ ⟨a', ⟨y', hy'⟩, r'⟩ h
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (hci h)
        obtain rfl : a = a' := hy.symm.trans hy'
        rfl
      owner := own
      algebra_owner := fun b => (hsame (own b) ⟨_, hown b _⟩).symm.trans (hcolr b)
      rim := rim'
      isLocalDiffeomorph_rim := fun b => isLocalDiffeomorph_codRestrict (hr b) _ (hown b)
      injective_rim := fun p p' h => hri (congrArg (fun q : Σ a, (X a).carrier => q.2.1) h)
      boundary_eq := fun a x hx => by
        obtain ⟨b, z, hbz⟩ := hbd x.1
          (((Manifold.isLocalDiffeomorph_subtype_val (U a) x).isBoundaryPoint_iff (n := ∞)
            (by simp)).1 hx)
        obtain rfl : own b = a := (hown b (Manifold.halfLineMk 0, z)).symm.trans (hbz ▸ x.2)
        exact ⟨b, z, congrArg (Sigma.mk _) (Subtype.ext hbz)⟩
      port := fun b => ⟨b, rfl⟩
      bdryPt_port := fun _ => rfl
      exists_port := fun a => by
        rintro ⟨b, rfl⟩
        exact ⟨b, rfl⟩
      exists_product := hprod }
  refine ⟨M, fun _ => Subtype.val, fun a => Manifold.isLocalDiffeomorph_subtype_val (U a), ?_,
    fun _ _ _ => rfl, fun a y => (hsame a y).symm, fun _ _ => rfl⟩
  refine ⟨?_, fun x => ⟨⟨num x, x, rfl⟩, rfl⟩⟩
  rintro ⟨a, y, hy⟩ ⟨a', y', hy'⟩ (rfl : y = y')
  obtain rfl : a = a' := hy.symm.trans hy'
  rfl

end FieldTheoryResults.RTDefect

end
