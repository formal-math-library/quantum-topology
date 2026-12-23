/-
The figure of a squashed absorption, read in the product with the line.
-/
import Canon.DGGPR.Proofs.LawsHold.GluingCongr
import Canon.DGGPR.Proofs.Operations.Basic
import Canon.DefectTQFT.Proofs.FRS.Factorisation.IntervalSquash.Absorbed
import Canon.DefectTQFT.Proofs.FRS.Filling.Figure
import Canon.DefectTQFT.Proofs.FRS.Half.Strips

/-!
# The figure of a squashed absorption

Let the filling `G` on the connecting manifold of a sheet be the image of an absorbed gluing under
a homeomorphism over the squash.  Read in `X × ℝ`, its figure is the squash of the figure read
from the filling of the cut sheet, the ribbons cut off, and one square straight across the middle
disc for each pair of caps.

## Main definitions

* `DefectTQFT.FRS.pushRead g F`: a figure in `Y × ℝ` pushed by `g` into `X × ℝ`.

## Main results

* `DefectTQFT.FRS.readFigure_map_eq_pushRead`: reading an image.
* `DefectTQFT.FRS.IntervalCut.IsSquashData.readFigure_squashed_absorption`: the figure.
-/

open CategoryTheory MonoidalCategory MonObj RibbonGraphB Set Filter Function DGGPR BordismB Manifold
open DefectTQFT.FlatDisc
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A]

section Push

variable {X Y : WorldSheet k A}

/-- A figure in `Y × ℝ` pushed by `g` into `X × ℝ`. -/
def pushRead (g : Y.carrier × ℝ → X.carrier × ℝ)
    (F : Set (Σ x : Y.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
        TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) ×
      Set ((unitSquare → Y.carrier × ℝ) × Arrow C)) :
    Set (Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
        TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) ×
      Set ((unitSquare → X.carrier × ℝ) × Arrow C) :=
  ((fun z => ⟨g z.1, mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) g z.1 z.2.1,
      mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) g z.1 z.2.2.1, z.2.2.2⟩) '' F.1,
    (fun w => (g ∘ w.1, w.2)) '' F.2)

variable {D : Double X} {D' : Double Y}
  {W : BordismB (DecoratedSurface.empty (C := C)).surface D.surface.surface}
  {j : W.carrier → X.carrier × ℝ}
  {W' : BordismB (DecoratedSurface.empty (C := C)).surface D'.surface.surface}
  {j' : W'.carrier → Y.carrier × ℝ}

omit [RightRigidCategory C] in
/-- **Reading an image.**  Where `j ∘ φ` is `g ∘ j'`, the image under `φ` is read as the push
by `g` of what `j'` reads. -/
theorem readFigure_map_eq_pushRead (hj : ContMDiff (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ j)
    (hj' : ContMDiff (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ j')
    {φ : W'.carrier → W.carrier} {g : Y.carrier × ℝ → X.carrier × ℝ}
    (hφ : ∀ z, j (φ z) = g (j' z)) (T : BordismFigure C W'.carrier)
    (hdiff : ∀ z ∈ T.1, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) φ z.1 ∧
      MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) g (j' z.1)) :
    readFigure j (T.map φ) = pushRead g (readFigure j' T) := by
  refine Prod.ext ?_ ?_
  · show _ '' (_ '' T.1) = _ '' (_ '' T.1)
    rw [image_image, image_image]
    refine image_congr fun z hz => ?_
    obtain ⟨hφd, hgd⟩ := hdiff z hz
    have hchain : ∀ v : TangentSpace (𝓡∂ (2 + 1)) z.1,
        (mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) j (φ z.1)
          (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) φ z.1 v) : EuclideanSpace ℝ (Fin 2) × ℝ) =
        mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) g (j' z.1)
          (mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) j' z.1 v) := fun v => by
      have h1 := mfderiv_comp z.1 (hj.mdifferentiableAt (by simp)) hφd
      have h2 := mfderiv_comp z.1 hgd (hj'.mdifferentiableAt (by simp))
      rw [show j ∘ φ = g ∘ j' from funext hφ, h2] at h1
      exact (congrArg (fun L => L v) h1).symm
    exact Network.figurePoint_ext (hφ z.1) (hchain _) (hchain _)
  · show _ '' (_ '' T.2) = _ '' (_ '' T.2)
    rw [image_image, image_image]
    exact image_congr fun w _ => Prod.ext (funext fun q => hφ (w.1 q)) rfl

end Push

variable {X : WorldSheet k A} {f : ℝ × ℝ → X.carrier}
  {r : ℝ} {M N : Mod C A} {U U' : C} {ψ : boundaryFields k M N U} {ψ' : boundaryFields k N M U'}
  {Y : IntervalCut X f r M N U U' ψ ψ'} {D : Double X} {D' : Double Y.sheet} {c : ℝ}
  {S : ℝ → ℝ} {κ : Carrier → ℝ} {κ' : Bool → Carrier → ℝ} {m : X.carrier → ℝ}
  {P : ArcPairs D'.surface}
  {W : BordismB (DecoratedSurface.empty (C := C)).surface D.surface.surface}
  {j : W.carrier → X.carrier × ℝ}
  {W' : BordismB (DecoratedSurface.empty (C := C)).surface D'.surface.surface}
  {j' : W'.carrier → Y.sheet.carrier × ℝ}

namespace IntervalCut.IsSquashData

variable (hd : Y.IsSquashData D.height D'.height c S κ κ' m)

include hd

/-- **The figure of a squashed absorption.**  It is the squash of the figure of the cut sheet
off `K`, and the straight squares across the disc. -/
theorem readFigure_squashed_absorption (hW : D.IsConnectingManifold W j)
    (hW' : D'.IsConnectingManifold W' j')
    (G' : CobordismGraph (S := DecoratedSurface.empty) (S' := D'.surface) W')
    (G₀ : DecoratedCobordism DecoratedSurface.empty D.surface)
    {Q : W'.carrier → G₀.toBordismB.carrier}
    (hQloc : ∀ z ∈ G'.support, z ∉ (𝓡∂ (2 + 1)).boundary W'.carrier →
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ Q z)
    {E : G₀.toBordismB.carrier ≃ₜ W.carrier}
    (hEj : ∀ z, j (E (Q z)) = Y.squashRegion S κ κ' m (j' z))
    (G : CobordismGraph (S := DecoratedSurface.empty) (S' := D.surface) W)
    (hG : G.figure = G₀.graph.figure.map E) (K : Set W'.carrier)
    {a s ν lam : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hs : 0 ≤ s)
    (hdisc : ∀ i, ∀ t ∈ Icc (-s) s, ∀ w : EuclideanSpace ℝ (Fin 2), w 0 ^ 2 + w 1 ^ 2 ≤ 1 / 2 →
      j (E (Q (W'.outCollar (halfLineMk |t|, P.capCoord i (decide (0 ≤ t)) w)))) =
        lensPoint (f ∘ flatCoord) κ (w 0, w 1, -(lam * ν * t)))
    (hfig₁ : G₀.graph.figure.1 =
      (BordismFigure.map Q ({z ∈ G'.figure.1 | z.1 ∉ K}, ∅)).1)
    (hfig₂ : G₀.graph.figure.2 = (G'.figure.map Q).2 ∪ {w | ∃ i, w.2 = Arrow.mk (P.coupon i) ∧
      IsSameCoupon (fun q : unitSquare => Q (W'.outCollar
        (halfLineMk |s * (2 * (q : ℝ × ℝ).2 - 1)|,
          P.capCoord i (decide (0 ≤ s * (2 * (q : ℝ × ℝ).2 - 1)))
            (meridianPt (a * ((q : ℝ × ℝ).1 - 1 / 2)))))) w.1}) :
    readFigure j G.figure = pushRead (Y.squashRegion S κ κ' m)
        ({z ∈ (readFigure j' G'.figure).1 | z.1 ∉ j' '' K}, (readFigure j' G'.figure).2) ⊔
      (∅, {w | ∃ i, w.2 = Arrow.mk (P.coupon i) ∧
        IsSameCoupon (fun q : unitSquare => lensPoint (f ∘ flatCoord) κ
          (a * ((q : ℝ × ℝ).1 - 1 / 2), 0, -(lam * ν * (s * (2 * (q : ℝ × ℝ).2 - 1))))) w.1}) := by
  set g := Y.squashRegion S κ κ' m with hg
  set T : BordismFigure C W'.carrier := ({z ∈ G'.figure.1 | z.1 ∉ K}, G'.figure.2) with hT
  have hin : ∀ z ∈ T.1, IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ Q z.1 ∧
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ E (Q z.1) ∧
      IsLocalDiffeomorphAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ g (j' z.1) := by
    rintro z ⟨hz, -⟩
    obtain ⟨h, w, ⟨ρ, t, ht, av, -, bv, -, cv, rfl⟩, hc, rfl⟩ := (G'.mem_figure_fst_iff z).1 hz
    set p := G'.diagram.strand ρ t
    have hp : p ∈ G'.nhd := G'.support_subset_nhd ⟨G'.diagram.strand_mem_support ρ ht, hc⟩
    have hsup : G'.chart h p ∈ G'.support :=
      Or.inl (Or.inl (mem_iUnion.2 ⟨h, p, ⟨G'.diagram.strand_mem_support ρ ht, hc⟩, rfl⟩))
    have hi : (𝓡∂ (2 + 1)).IsInteriorPoint (G'.chart h p) :=
      isInteriorPoint_chart (M := (⟨W', G', 0⟩ : DecoratedCobordism _ _)) h hp
    have hQ := hQloc _ hsup ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 hi)
    have hlt := (IsFitted.isInteriorPoint_iff_sq_lt hW').1 hi
    have hgd := hd.isLocalDiffeomorphAt_squashRegion hlt
    have hEQ : IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ (E ∘ Q) (G'.chart h p) := by
      refine isLocalDiffeomorphAt_of_comp_left hW.injective
        (IsFitted.isLocalDiffeomorphAt_of_interior hW
          ((IsFitted.isInteriorPoint_iff_sq_lt hW).2 (by
            rw [comp_apply, hEj]
            exact hd.sq_lt_squashRegion hlt))) ?_
      rw [show j ∘ E ∘ Q = g ∘ j' from funext hEj]
      exact (IsFitted.isLocalDiffeomorphAt_of_interior hW' hi).comp _ _ hgd
    exact ⟨hQ, isLocalDiffeomorphAt_of_eventually_comp_eq hQ hEQ
      (Eventually.of_forall fun _ => rfl), hgd⟩
  have hsplit : G.figure = T.map (E ∘ Q) ⊔
      (∅, (fun w : (unitSquare → G₀.toBordismB.carrier) × Arrow C => (E ∘ w.1, w.2)) ''
        {w | ∃ i, w.2 = Arrow.mk (P.coupon i) ∧
        IsSameCoupon (fun q : unitSquare => Q (W'.outCollar
          (halfLineMk |s * (2 * (q : ℝ × ℝ).2 - 1)|,
            P.capCoord i (decide (0 ≤ s * (2 * (q : ℝ × ℝ).2 - 1)))
              (meridianPt (a * ((q : ℝ × ℝ).1 - 1 / 2)))))) w.1}) := by
    rw [hG, ← BordismFigure.map_map_of_mem Q E T
      (fun z hz => (hin z hz).1.contMDiffAt.mdifferentiableAt (by simp))
      (fun z hz => (hin z hz).2.1.contMDiffAt.mdifferentiableAt (by simp))]
    refine Prod.ext ?_ ?_
    · show _ '' _ = _ '' _ ∪ ∅
      rw [hfig₁, union_empty]
      rfl
    · show _ '' _ = _ '' _ ∪ _
      rw [hfig₂, image_union]
      rfl
  rw [hsplit, readFigure_sup]
  refine congrArg₂ (· ⊔ ·) ?_ (Prod.ext (image_empty _) ?_)
  · rw [readFigure_map_eq_pushRead (φ := E ∘ Q) hW.contMDiff hW'.contMDiff hEj T fun z hz =>
      ⟨((hin z hz).1.comp _ _ (hin z hz).2.1).contMDiffAt.mdifferentiableAt (by simp),
        (hin z hz).2.2.contMDiffAt.mdifferentiableAt (by simp)⟩]
    refine congrArg _ (Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) rfl)
    · rintro ⟨z, ⟨hz, hK⟩, rfl⟩
      exact ⟨⟨z, hz, rfl⟩, fun ⟨z', hz', he⟩ => hK (hW'.injective he ▸ hz')⟩
    · rintro ⟨⟨z, hz, rfl⟩, hK⟩
      exact ⟨z, ⟨hz, fun h => hK ⟨z.1, h, rfl⟩⟩, rfl⟩
  · show (fun w : (unitSquare → W.carrier) × Arrow C => (j ∘ w.1, w.2)) ''
      ((fun w : (unitSquare → G₀.toBordismB.carrier) × Arrow C => (E ∘ w.1, w.2)) '' _) = _
    have hsq : ∀ i (q : unitSquare), j (E (Q (W'.outCollar
        (halfLineMk |s * (2 * (q : ℝ × ℝ).2 - 1)|,
          P.capCoord i (decide (0 ≤ s * (2 * (q : ℝ × ℝ).2 - 1)))
            (meridianPt (a * ((q : ℝ × ℝ).1 - 1 / 2))))))) =
        lensPoint (f ∘ flatCoord) κ
          (a * ((q : ℝ × ℝ).1 - 1 / 2), 0, -(lam * ν * (s * (2 * (q : ℝ × ℝ).2 - 1)))) := by
      intro i q
      obtain ⟨⟨h0, h1⟩, h0', h1'⟩ := q.2
      have ht : s * (2 * (q : ℝ × ℝ).2 - 1) ∈ Icc (-s) s :=
        ⟨by nlinarith, by nlinarith⟩
      obtain ⟨e0, e1⟩ := meridianPt_apply (a * ((q : ℝ × ℝ).1 - 1 / 2))
      have hx : ((q : ℝ × ℝ).1 - 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith
      have ha2 : a ^ 2 ≤ 1 := by nlinarith [ha.1, ha.2]
      rw [hdisc i _ ht _ (by rw [e0, e1]; nlinarith [sq_nonneg a]), e0, e1]
    rw [image_image]
    refine Set.ext fun w => ⟨?_, ?_⟩
    · rintro ⟨w, ⟨i, hw, h⟩, rfl⟩
      refine ⟨i, hw, ?_⟩
      have := h.comp_left (j ∘ E)
      rwa [show (j ∘ E) ∘ (fun q : unitSquare => Q (W'.outCollar
        (halfLineMk |s * (2 * (q : ℝ × ℝ).2 - 1)|,
          P.capCoord i (decide (0 ≤ s * (2 * (q : ℝ × ℝ).2 - 1)))
            (meridianPt (a * ((q : ℝ × ℝ).1 - 1 / 2)))))) = _ from funext (hsq i)] at this
    · rintro ⟨i, hw, ρ, hρ, hρ'⟩
      refine ⟨(fun q => Q (W'.outCollar (halfLineMk |s * (2 * (ρ q : ℝ × ℝ).2 - 1)|,
        P.capCoord i (decide (0 ≤ s * (2 * (ρ q : ℝ × ℝ).2 - 1)))
          (meridianPt (a * ((ρ q : ℝ × ℝ).1 - 1 / 2))))), w.2),
        ⟨i, hw, ρ, fun _ => rfl, hρ'⟩, Prod.ext (funext fun q => ?_) rfl⟩
      exact (hsq i (ρ q)).trans (hρ q).symm

end IntervalCut.IsSquashData

end DefectTQFT.FRS

end
