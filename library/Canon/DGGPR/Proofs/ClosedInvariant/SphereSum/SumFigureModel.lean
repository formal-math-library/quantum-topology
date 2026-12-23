/-
The graphs of cuts along a separating sphere in one pair of models over space.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.FigurePiece
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.SelfFigureModel
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.SumFigureCut

/-!
# Graphs of joined models

A connected closed cobordism and its cuts along one sphere with the balls in two components have
their graphs in one triple of models over space: each cut is a composite of its two components,
and in the models the graph of the cobordism is cut into the graphs of the components, figure by
figure.

## Main results

* `DGGPR.SphereSum.exists_sumFigureModel`
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Filter Function TopologicalSpace
  Metric

noncomputable section

universe v u

namespace DGGPR.SphereSum

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A part that fills an open set with a model has the model. -/
private theorem exists_part_diffeomorph
    {X P : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty}
    {j : P.toBordismB.carrier → X.toBordismB.carrier} (hj : X.IsPart P j)
    {U : Opens X.toBordismB.carrier} (hr : range j = U) {N : ClosedOrientedManifold 3}
    (g : U ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ N.carrier)
    (hg : (X.toBordismB.orientation.restrictOpens U).Preserves N.orientation g) :
    ∃ g' : P.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ N.carrier,
      P.toBordismB.orientation.Preserves N.orientation g' ∧
        ∀ x, ((g.symm (g' x) : U) : X.toBordismB.carrier) = j x := by
  have hmem : ∀ x, j x ∈ U := fun x => hr.subset (mem_range_self x)
  have hl := Manifold.isLocalDiffeomorph_codRestrict_opens hj.isLocalDiffeomorph U hmem
  have hb : Bijective fun x => (⟨j x, hmem x⟩ : U) :=
    ⟨fun a b h => hj.injective (congrArg Subtype.val h), fun y =>
      (hr.superset y.2).imp fun x hx => Subtype.ext hx⟩
  refine ⟨(IsLocalDiffeomorph.diffeomorphOfBijective hl hb).trans g,
    Manifold.Orientation.Preserves.diffeomorph_trans (fun x => ?_) hg, fun x => ?_⟩
  · exact (X.toBordismB.orientation.restrictOpens_preserves U _).of_comp_left
      (g := (Subtype.val : U → X.toBordismB.carrier)) (hj.preserves x)
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
      ((hl x).mdifferentiableAt (by simp))
  · show ((g.symm (g ⟨j x, hmem x⟩) : U) : X.toBordismB.carrier) = j x
    rw [g.symm_apply_apply]

variable {X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty}
  {K : Type*} {X' : K → DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty}
  {e : ∀ a, (X' a).toBordismB.carrier → X.toBordismB.carrier}
  {φ φ' : ∀ a, ℝ × ℝ × ℝ → (X' a).toBordismB.carrier} {F F' : K → Figure C}
  {ι : ℝ × ℝ × ℝ → X.toBordismB.carrier}

/-- **The graphs of cuts with the balls in two components.**  Each cut is a composite of its two
components, and in one triple of models the graph of a connected cobordism is cut along the sphere
into the graphs of the components. -/
theorem exists_sumFigureModel [ConnectedSpace X.toBordismB.carrier]
    (h : ∀ a, X.IsSphereCut (X' a) (e a) (φ a) (φ' a) (F a) (F' a))
    (hι : ∀ a, ∀ z ∈ cutShell, e a (φ a z) = ι z) (a₀ : K)
    (hcomp : φ' a₀ 0 ∉ connectedComponent (φ a₀ 0)) :
    ∃ (M N₁ N₂ : ClosedOrientedManifold 3) (_ : ConnectedSpace M.carrier)
      (_ : ConnectedSpace N₁.carrier) (_ : ConnectedSpace N₂.carrier)
      (f : X.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ M.carrier)
      (hf : X.toBordismB.orientation.Preserves M.orientation f)
      (P Q : K → DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
        DecoratedSurface.empty)
      (g₁ : ∀ a, (P a).toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ N₁.carrier)
      (hg₁ : ∀ a, (P a).toBordismB.orientation.Preserves N₁.orientation (g₁ a))
      (g₂ : ∀ a, (Q a).toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ N₂.carrier)
      (hg₂ : ∀ a, (Q a).toBordismB.orientation.Preserves N₂.orientation (g₂ a))
      (TX : InManifold C X.toBordismB.orientation)
      (T₁ : ∀ a, InManifold C (P a).toBordismB.orientation)
      (T₂ : ∀ a, InManifold C (Q a).toBordismB.orientation)
      (ψ₁ : E3 → N₁.carrier) (ψ₂ : E3 → N₂.carrier) (e₁ : N₁.carrier → M.carrier)
      (e₂ : N₂.carrier → M.carrier),
      (∀ a, (P a).IsGluing (Q a) (X' a)) ∧
      (∀ a, (X' a).IsAdmissible → (P a).IsAdmissible ∧ (Q a).IsAdmissible) ∧
      (∀ a, (P a).weight + (Q a).weight = X.weight) ∧
      (∀ a, ConnectedSpace (P a).toBordismB.carrier ∧ ConnectedSpace (Q a).toBordismB.carrier) ∧
      X.HasClosedGraph TX ∧ (∀ a, (P a).HasClosedGraph (T₁ a)) ∧
      (∀ a, (Q a).HasClosedGraph (T₂ a)) ∧
      ∀ a, IsSumFigureCut M N₁ N₂ ψ₁ ψ₂ e₁ e₂ (TX.mapDiffeomorph f hf)
        ((T₁ a).mapDiffeomorph (g₁ a) (hg₁ a)) ((T₂ a).mapDiffeomorph (g₂ a) (hg₂ a))
        (F a) (F' a) := by
  obtain ⟨M, N₁, N₂, hM, hN₁, hN₂, f, hf, U₁, U₂, hU, d₁, d₂, hd₁, hd₂, ψ₁, ψ₂, e₁, e₂, hcut,
    hch₁, hch₂, hball, hout⟩ := exists_joined_model h hι a₀ hcomp
  have hU' : ∀ a, (U₁ a : Set (X' a).toBordismB.carrier) = (U₂ a : Set _)ᶜ := fun a => by
    rw [hU a, compl_compl]
  choose P jP hP hrP hwP using fun a => (X' a).exists_isPart (U₁ a)
    (hU' a ▸ (U₂ a).isOpen.isClosed_compl) X.weight
  choose Q jQ hQ hrQ hwQ using fun a => (X' a).exists_isPart (U₂ a)
    (hU a ▸ (U₁ a).isOpen.isClosed_compl) 0
  choose g₁ hg₁ hgj₁ using fun a => exists_part_diffeomorph (hP a) (hrP a) (d₁ a) (hd₁ a)
  choose g₂ hg₂ hgj₂ using fun a => exists_part_diffeomorph (hQ a) (hrQ a) (d₂ a) (hd₂ a)
  have hPc : ∀ a, ConnectedSpace (P a).toBordismB.carrier := fun a =>
    (g₁ a).symm.surjective.connectedSpace (g₁ a).symm.continuous
  have hQc : ∀ a, ConnectedSpace (Q a).toBordismB.carrier := fun a =>
    (g₂ a).symm.surjective.connectedSpace (g₂ a).symm.continuous
  have hrc : ∀ a, range (jQ a) = (range (jP a))ᶜ := fun a => by rw [hrP, hrQ, hU]
  obtain ⟨TX, hTX⟩ := X.exists_hasClosedGraph
  choose T₁ hT₁ using fun a => (P a).exists_hasClosedGraph
  choose T₂ hT₂ using fun a => (Q a).exists_hasClosedGraph
  refine ⟨M, N₁, N₂, hM, hN₁, hN₂, f, hf, P, Q, g₁, hg₁, g₂, hg₂, TX, T₁, T₂, ψ₁, ψ₂, e₁, e₂,
    fun a => DecoratedCobordism.isGluing_of_isPart (hP a) (hQ a) (hrc a)
      (by rw [hwP, hwQ, add_zero, (h a).exterior.weight]),
    fun a ha => ⟨(hP a).isAdmissible ha, (hQ a).isAdmissible ha⟩,
    fun a => by rw [hwP, hwQ, add_zero], fun a => ⟨hPc a, hQc a⟩, hTX, hT₁, hT₂, fun a => ?_⟩
  -- the balls of the cut in the two models
  have hkey₁ : ∀ v ∈ closedBall (0 : E3) 4, ∀ x,
      jP a x = φ a (Knot.coords3 v) ↔ g₁ a x = ψ₁ v := fun v hv x => by
    rw [← (hball a v hv).1, ← hgj₁ a x, Subtype.val_injective.eq_iff]
    exact (d₁ a).symm.injective.eq_iff
  have hkey₂ : ∀ v ∈ closedBall (0 : E3) 4, ∀ x,
      jQ a x = φ' a (turnedCoords v) ↔ g₂ a x = ψ₂ v := fun v hv x => by
    rw [← (hball a v hv).2, ← hgj₂ a x, Subtype.val_injective.eq_iff]
    exact (d₂ a).symm.injective.eq_iff
  have hB₁ : ∀ {r : ℝ}, 0 ≤ r → r ≤ 4 → ∀ x,
      g₁ a x ∈ ψ₁ '' closedBall 0 r ↔ jP a x ∈ φ a '' spaceBall r := fun {r} hr hr4 x => by
    rw [← image_coords3_closedBall hr, image_image]
    exact ⟨fun ⟨v, hv, hvx⟩ => ⟨v, hv,
      ((hkey₁ v (closedBall_subset_closedBall hr4 hv) x).2 hvx.symm).symm⟩,
      fun ⟨v, hv, hvx⟩ => ⟨v, hv,
        ((hkey₁ v (closedBall_subset_closedBall hr4 hv) x).1 hvx.symm).symm⟩⟩
  have hB₂ : ∀ {r : ℝ}, 0 ≤ r → r ≤ 4 → ∀ x,
      g₂ a x ∈ ψ₂ '' closedBall 0 r ↔ jQ a x ∈ φ' a '' spaceBall r := fun {r} hr hr4 x => by
    rw [← image_turnedCoords_closedBall hr, image_image]
    exact ⟨fun ⟨v, hv, hvx⟩ => ⟨v, hv,
      ((hkey₂ v (closedBall_subset_closedBall hr4 hv) x).2 hvx.symm).symm⟩,
      fun ⟨v, hv, hvx⟩ => ⟨v, hv,
        ((hkey₂ v (closedBall_subset_closedBall hr4 hv) x).1 hvx.symm).symm⟩⟩
  have hclop : IsClopen (U₁ a : Set (X' a).toBordismB.carrier) :=
    ⟨hU' a ▸ (U₂ a).isOpen.isClosed_compl, (U₁ a).isOpen⟩
  have h0 : (0 : E3) ∈ closedBall 0 4 := mem_closedBall_self (by norm_num)
  have hr₁ : range (φ a) ⊆ range (jP a) := by
    rw [hrP]
    exact (isPreconnected_range (h a).chart₁.isLocalDiffeomorph.contMDiff.continuous
      ).subset_isClopen hclop ⟨_, mem_range_self (Knot.coords3 0),
        (hball a 0 h0).1 ▸ ((d₁ a).symm (ψ₁ 0)).2⟩
  have hr₂ : range (φ' a) ⊆ range (jQ a) := by
    rw [hrQ, hU a]
    exact (isPreconnected_range (h a).chart₂.isLocalDiffeomorph.contMDiff.continuous
      ).subset_isClopen hclop.compl ⟨_, mem_range_self (turnedCoords 0),
        hU a ▸ (hball a 0 h0).2 ▸ ((d₂ a).symm (ψ₂ 0)).2⟩
  -- the set cut out
  set S := φ a '' spaceBall 1 ∪ φ' a '' spaceBall 1 with hS
  have hS₁ : ∀ x, g₁ a x ∈ ψ₁ '' closedBall 0 1 ↔ jP a x ∈ S := fun x => by
    rw [hB₁ zero_le_one (by norm_num), hS]
    refine (or_iff_left fun ⟨z, _, hz⟩ => ?_).symm
    exact (hrc a).subset (hr₂ ⟨z, hz⟩) (mem_range_self x)
  have hS₂ : ∀ x, g₂ a x ∈ ψ₂ '' closedBall 0 1 ↔ jQ a x ∈ S := fun x => by
    rw [hB₂ zero_le_one (by norm_num), hS]
    refine (or_iff_right fun ⟨z, _, hz⟩ => ?_).symm
    exact (hrc a).subset (mem_range_self x) (hr₁ ⟨z, hz⟩)
  have hout₁ : ∀ x, jP a x ∉ S → e₁ (g₁ a x) = f (e a (jP a x)) := fun x hx => by
    have := (hout a).1 ((d₁ a).symm (g₁ a x)) (by rw [hgj₁]; exact fun hm => hx (Or.inl hm))
    rwa [(d₁ a).apply_symm_apply, hgj₁] at this
  have hout₂ : ∀ x, jQ a x ∉ S → e₂ (g₂ a x) = f (e a (jQ a x)) := fun x hx => by
    have := (hout a).2 ((d₂ a).symm (g₂ a x)) (by rw [hgj₂]; exact fun hm => hx (Or.inr hm))
    rwa [(d₂ a).apply_symm_apply, hgj₂] at this
  have hclosed := (h a).exterior.isClosed
  have hfig : X.graph.figure = ((X' a).graph.figure.part (range (jP a) ∩ Sᶜ)).map (e a) ⊔
      ((X' a).graph.figure.part (range (jQ a) ∩ Sᶜ)).map (e a) := by
    rw [← BordismFigure.map_sup, ← (h a).exterior.figure]
    congr 1
    refine Prod.ext (Set.ext fun z => ?_) (Set.ext fun w => ?_)
    · refine ⟨fun hz => (em (z.1 ∈ range (jP a))).imp (fun hm => ⟨hz.1, hm, hz.2⟩)
        (fun hm => ⟨hz.1, (hrc a).superset hm, hz.2⟩), ?_⟩
      rintro (hz | hz) <;> exact ⟨hz.1, hz.2.2⟩
    · refine ⟨fun hw => ?_, ?_⟩
      · by_cases hin : (range w.1 ∩ range (jP a)).Nonempty
        · exact Or.inl ⟨hw.1, fun q => ⟨(DecoratedCobordism.isPreconnected_range_of_mem_figure_snd
            hw.1).subset_isClopen (hrP a ▸ hclop) hin (mem_range_self q), hw.2 q⟩⟩
        · exact Or.inr ⟨hw.1, fun q => ⟨(hrc a).superset fun hq =>
            hin ⟨_, mem_range_self q, hq⟩, hw.2 q⟩⟩
      · rintro (hw | hw) <;> exact ⟨hw.1, fun q => (hw.2 q).2⟩
  have hTXs : TX.strands = X.graph.figure.1 := congrArg Prod.fst hTX
  have hTXc : TX.coupons = X.graph.figure.2 := congrArg Prod.snd hTX
  have hsh : ∀ {v : E3} {r : ℝ}, r = ‖v‖ ^ 2 → v ∈ closedBall (0 : E3) 4 \ ball 0 1 →
      r ∈ Icc (1 : ℝ) 16 := fun {v r} hr hv => by
    have h4 := mem_closedBall_zero_iff.1 hv.1
    have h1 := not_lt.1 fun hlt => hv.2 (mem_ball_zero_iff.2 hlt)
    rw [hr, mem_Icc]
    constructor <;> nlinarith [norm_nonneg v]
  refine
    { cut := hcut
      chart₁ := hch₁
      chart₂ := hch₂
      strands := ?_
      coupons := ?_
      collar₁ := ?_
      collar₂ := ?_
      ball₁ := ?_
      ball₂ := ?_ }
  · rw [strands_piece (hP a) (hT₁ a) hclosed (h a).exterior.isLocalDiffeomorphAt hS₁ hout₁,
      strands_piece (hQ a) (hT₂ a) hclosed (h a).exterior.isLocalDiffeomorphAt hS₂ hout₂,
      ← image_union]
    show _ '' TX.strands = _
    rw [hTXs, hfig]
    rfl
  · rw [coupons_piece (hP a) (hT₁ a) hS₁ hout₁, coupons_piece (hQ a) (hT₂ a) hS₂ hout₂,
      ← image_union]
    show _ '' TX.coupons = _
    rw [hTXc, hfig]
    rfl
  · refine collar_piece (hP a) (hT₁ a) (fun w hw q hq => (h a).collars w hw q (Or.inl hq)) ?_
    rintro x ⟨v, hv, hvx⟩
    exact ⟨_, hsh (sqRadius_coords3 v) hv, ((hkey₁ v hv.1 x).2 hvx.symm).symm⟩
  · refine collar_piece (hQ a) (hT₂ a) (fun w hw q hq => (h a).collars w hw q (Or.inr hq)) ?_
    rintro x ⟨v, hv, hvx⟩
    exact ⟨_, hsh (sqRadius_turnedCoords v) hv, ((hkey₂ v hv.1 x).2 hvx.symm).symm⟩
  · refine ball_piece (hP a) (hT₁ a) (h a).chart₁ hr₁ (hch₁.1.mdifferentiable (by simp))
      (Skein.ofCoords3.contMDiff (n := ∞) |>.mdifferentiable (by simp)) ?_
      (hB₁ (by norm_num) le_rfl) (h a).ball₁
    intro z hz x hx
    rw [← image_coords3_closedBall (by norm_num)] at hz
    obtain ⟨v, hv, rfl⟩ := hz
    rw [Skein.ofCoords3_coords3, (hkey₁ v hv x).1 hx]
  · refine ball_piece (hQ a) (hT₂ a) (h a).chart₂ hr₂ (hch₂.1.mdifferentiable (by simp)) ?_ ?_
      (hB₂ (by norm_num) le_rfl) (h a).ball₂
    · refine ContMDiff.mdifferentiable (n := ∞) (ContDiff.contMDiff ?_) (by simp)
      unfold turnedPoint
      exact Skein.ofCoords3.contDiff.comp (by fun_prop)
    · intro z hz x hx
      rw [← image_turnedCoords_closedBall (by norm_num)] at hz
      obtain ⟨v, hv, rfl⟩ := hz
      rw [(hkey₂ v hv x).1 hx]
      congr 1
      ext i
      fin_cases i <;> simp [turnedPoint, turnedCoords, Skein.ofCoords3_apply]

end DGGPR.SphereSum

end
