/-
The leading-term criterion for Muller's skein algebra: the proof.
-/
import Canon.Bridge.Proofs.Export.Skein.BalancedTrace
import Canon.Bridge.Proofs.Export.Skein.IrreducibleTangle
import Canon.Bridge.Proofs.Export.Skein.LeadingTermTransport
import Canon.Bridge.Proofs.Export.Skein.SimpleDiagramClass
import Canon.Export.Skein.MullerLeadingTerms.Statements

/-!
# The leading-term criterion for Muller's skein algebra

Proof that a map of Muller's skein algebra to the quantum torus is injective, and simple
multicurves independent, when an isotopy invariant of shifted lifts gives the crossing numbers of
normal diagrams as unit leading exponents.
-/

open Set Function MulOpposite
open scoped Manifold ContDiff

noncomputable section

namespace Export

open Canon.MarkedSurface Canon.MarkedSurface.ShiftBoxes

/-- **The leading-term criterion.**

Route: Muller's and Lê's argument (simple multicurves span, and in normal position they are
determined by their numbers on the edges, which are then the distinct unit leads) is
`Export.injective_of_normalShadowLead` and `Export.linearIndependent_of_normalShadowLead` on a
model of the surface, with spanning from `Canon.MarkedSurface.MullerAlgebra.span_irreducible` and
normal position from `ShiftBoxes.exists_isNormalShadow_slideMotion`.  The hypotheses are carried
to the model by `IsTriangleModel.exists_shiftedLift_slide`,
`exists_isSimpleDiagramTangle_of_isIrreducible` and `exists_chekhovFockHom`, the classes back to
the surface by `IsSimpleDiagramTangle.exists_eq_smul_liftValue`.  Departure: the hypotheses give
the value at every positively ordered shifted lift, so the invariance of `Φ` under isotopy is not
used. -/
theorem mullerSkein_injective_of_leadingTerm_proved
    {S : Type*} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S] [CompactSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] (U : TopologicalSpace.Opens S)
    (MS : Skein.MarkedSurface S (U : Set S)ᶜ) {F E : Type*} [Fintype F] [Fintype E]
    (Δ : Surface.IdealTriangulation U F E)
    (hΔ : Skein.MullerSkein.IsTriangulation MS.orientation Δ)
    (oU : Manifold.Orientation (𝓡∂ 2) U) (hoU : oU.Preserves MS.orientation Subtype.val)
    (k : Type*) [CommRing k] (v : kˣ)
    (μ : Skein.MullerSkein MS.orientation ((U : Set S)ᶜ) k (v ^ 2) →ₐ[k]
      Skein.ChekhovFock k v Δ.side)
    (Φ : Skein.StatedSurfaceTangle (𝓡∂ 2) U → Skein.ChekhovFock k v Δ.side)
    (_hiso : IsIsotopyInvariant Φ)
    (hshift : ∀ (T : Skein.MarkedTangle (𝓡∂ 2) ((U : Set S)ᶜ))
      (T' : Skein.StatedSurfaceTangle (𝓡∂ 2) U) (n : ℕ) (loop : Fin n → Bool) (x : Fin n → ℝ → S),
      IsSimpleDiagramTangle T loop x → IsShiftedLift (-MS.orientation) T T' →
      T'.IsPositivelyOrdered oU → ∃ c : k, IsUnit c ∧
        μ (Skein.MullerSkein.mk MS.orientation ((U : Set S)ᶜ) k (v ^ 2) T) = c • Φ T')
    (hlead : ∀ (T' : Skein.StatedSurfaceTangle (𝓡∂ 2) U) (n : ℕ) (loop : Fin n → Bool)
      (y : Fin n → ℝ → U),
      IsVerticalLift T' loop y → IsPlusStated T' → T'.IsPositivelyOrdered oU →
      IsTriangleNormal Δ (tangleShadow T') →
      HasInvertibleLeadingTerm v Δ.side (Φ T') (edgeCrossingNumbers Δ (tangleShadow T'))) :
    Function.Injective μ ∧
      ∀ (m : ℕ) (c : Fin m → Skein.SimpleMulticurveClass (𝓡∂ 2) ((U : Set S)ᶜ))
        (T : Fin m → Skein.MarkedTangle (𝓡∂ 2) ((U : Set S)ᶜ)),
        Function.Injective c → (∀ j, IsClassLift (T j) (c j)) →
        LinearIndependent k
          fun j => Skein.MullerSkein.mk MS.orientation ((U : Set S)ᶜ) k (v ^ 2) (T j) := by
  classical
  -- a model of the surface
  obtain ⟨M, φ, Δ₀, ho, himg, hM, hj, hinv, -, hside₀, hface₀⟩ :=
    exists_model_triangulation MS.orientation MS.finite MS.subset_boundary Δ
  have hΔ₀ := (Skein.MullerSkein.isTriangulation_iff_of_diffeomorph φ hj hinv ho himg hside₀
    hface₀).2 hΔ
  obtain ⟨o', ho', hs⟩ := hΔ₀.2.2.2.1
  obtain ⟨T₀, eE, eF, hside, hface, hedge⟩ := Δ₀.exists_other ho' hs
  have hsideΔ : ∀ f n, eE (T₀.gluing.side f n) = Δ.side (eF f) n := fun f n => by
    rw [← hside₀]; exact hside f n
  have hmodel : IsTriangleModel T₀ Δ φ.toHomeomorph eE eF :=
    { image_eq := himg
      face_eq := fun f p h => by
        rw [hface, Δ₀.markedFace_of_mem _ h]
        exact hface₀ _ _
      side_eq := hsideΔ
      edge_eq := fun i => by
        rw [hedge, image_image]
        ext s
        constructor
        · rintro ⟨_, ⟨f, j, x, hs, hx, rfl⟩, rfl⟩
          exact ⟨Δ.faceMap f x, ⟨f, j, x, hside₀ ▸ hs, hx, rfl⟩, (hface₀ f x).symm⟩
        · rintro ⟨_, ⟨f, j, x, hs, hx, rfl⟩, rfl⟩
          exact ⟨Δ₀.faceMap f x, ⟨f, j, x, hside₀.symm ▸ hs, hx, rfl⟩, hface₀ f x⟩ }
  obtain ⟨B⟩ := exists_shiftBoxes hM
  have hc : (M.punctured : Set M.carrier)ᶜ = M.marked := compl_compl _
  obtain ⟨hid, hid'⟩ : Skein.IsMarkedInclusion (Manifold.Orientation.ofOther M.orientation)
        (Manifold.Orientation.ofOther M.orientation) (M.marked : Set M.carrier)
        (M.punctured : Set M.carrier)ᶜ id ∧
      Skein.IsMarkedInclusion (Manifold.Orientation.ofOther M.orientation)
        (Manifold.Orientation.ofOther M.orientation) (M.punctured : Set M.carrier)ᶜ
        (M.marked : Set M.carrier) id := by
    rw [hc, and_self_iff]
    exact ⟨contMDiff_id, Function.injective_id, fun x => Manifold.Orientation.preservesAt_id _ x,
      fun _ h => h, fun _ _ h => h, fun _ _ _ _ h => h⟩
  obtain ⟨ψ, hψ, hψv⟩ := T₀.exists_bijective_algHom_liftValue hM v
  let Ψ := ((Skein.MullerSkein.map hj k (v ^ 2)).comp
    (Skein.MullerSkein.map hid k (v ^ 2))).comp ψ
  have hΨ : Function.Bijective Ψ := (Function.Bijective.comp
      ⟨Function.LeftInverse.injective
          (Skein.MullerSkein.map_leftInverse hj hinv φ.symm_apply_apply (v ^ 2)),
        Function.LeftInverse.surjective
          (Skein.MullerSkein.map_leftInverse hinv hj φ.apply_symm_apply (v ^ 2))⟩
      ⟨Function.LeftInverse.injective
          (Skein.MullerSkein.map_leftInverse hid hid' (fun _ => rfl) (v ^ 2)),
        Function.LeftInverse.surjective
          (Skein.MullerSkein.map_leftInverse hid' hid (fun _ => rfl) (v ^ 2))⟩).comp hψ
  have hΨv : ∀ L, Ψ (MullerAlgebra.mk k v L) = Skein.MullerSkein.map hj k (v ^ 2)
      (Skein.MullerSkein.map hid k (v ^ 2)
        (liftValue hM (Manifold.Orientation.ofOther M.orientation) v L)) := fun L => by
    show Skein.MullerSkein.map hj k (v ^ 2) (Skein.MullerSkein.map hid k (v ^ 2) (ψ _)) = _
    rw [hψv]
  -- the two quantum tori are the same
  obtain ⟨θ, hθ, hθm⟩ := exists_chekhovFockHom T₀.gluing eE eF hsideΔ v
  have hθs : Function.Surjective θ := fun y => by
    have hy : y ∈ LinearMap.range θ.toLinearMap := by
      have hspan := (Skein.QuantumTorus.basis v (Surface.edgeForm Δ.side)).mem_span y
      refine Submodule.span_le.2 ?_ hspan
      rintro _ ⟨a, rfl⟩
      refine ⟨op (Canon.BasedQuantumTorus.monomial v⁻¹ _ (a ∘ eE)), ?_⟩
      rw [AlgHom.toLinearMap_apply, hθm, Skein.ChekhovFock.monomial_eq_e,
        Skein.QuantumTorus.basis_apply, comp_assoc, Equiv.self_comp_symm, comp_id]
    exact hy
  let μ' : Canon.MarkedSurface.MullerAlgebra M k v →ₐ[k]
      (T₀.gluing.ChekhovFockAlgebra v⁻¹)ᵐᵒᵖ :=
    (AlgEquiv.ofBijective θ ⟨hθ, hθs⟩).symm.toAlgHom.comp (μ.comp Ψ)
  have hμ' : ∀ x, θ (μ' x) = μ (Ψ x) := fun x =>
    (AlgEquiv.ofBijective θ ⟨hθ, hθs⟩).apply_symm_apply (μ (Ψ x))
  have hrepr : ∀ x a, (Canon.BasedQuantumTorus.basis v⁻¹ T₀.gluing.skewAdjacency).repr
      (unop (μ' x)) a =
      (Skein.QuantumTorus.basis v (Surface.edgeForm Δ.side)).repr (μ (Ψ x)) (a ∘ eE.symm) :=
    fun x a => by
      rw [← repr_chekhovFockHom eE θ hθm, MulOpposite.op_unop, hμ']
  have hb : (U : Set S)ᶜ ⊆ (𝓡∂ 2).boundary S := MS.subset_boundary
  -- the hypothesis on the model
  have hP : ∀ p, φ p ∈ (U : Set S)ᶜ ↔ p ∈ M.marked := fun p => by
    rw [mem_compl_iff, ← symm_notMem_marked_iff φ himg, φ.symm_apply_apply, not_not]
  have hmodelLead : ∀ (D : CurveDiagram M) (hD : D.IsCrossingless), D.IsIrreducible →
      ∀ (h : Fin hD.flatLink.numCurves → ℝ → ℝ) (_ : IsShiftHeight B hD.flatLink h),
      (∃ (α : Canon.Skein.StatedTangle M.punctured)
        (β : ∀ j, Canon.Skein.Tangle (T₀.faceGluing.piece j).punctured),
        T₀.faceGluing.IsNormal (fun _ => Canon.triangleTriangulation) α.toTangle β ∧ Prod.fst '' α.image = B.slidImage D) →
      Canon.BasedQuantumTorus.HasUnitLead (unop (μ' (MullerAlgebra.mk k v hD.flatLink)))
        fun e => (ShiftBoxes.edgePoints T₀ (B.slidImage D) e : ℤ) := by
    intro D hD hirr h H ⟨α, β, hn, hαimg⟩
    obtain ⟨T, c, z, hT, hl, hcv, hval⟩ :=
      exists_isSimpleDiagramTangle_of_isIrreducible hM φ hP hj hid v hirr
    obtain ⟨Th, T', y, hTh, hlift, hvl, hplus, hord, hpre⟩ :=
      hmodel.exists_shiftedLift_slide φ ho hoU B hD H c hl hcv hT
    obtain ⟨u', hu', hμTh⟩ := hshift Th T' _ _ _ hTh hlift hord
    -- the classes of the two tangles over the diagram differ by a unit
    obtain ⟨u, hu, hμT⟩ : ∃ u : k, IsUnit u ∧
        μ (Skein.MullerSkein.mk MS.orientation ((U : Set S)ᶜ) k (v ^ 2) T) = u • Φ T' := by
      obtain ⟨c', hc', hc'', hD'⟩ := hT.exists_curves
      obtain rfl : c' = c := funext fun i =>
        Subtype.ext (Prod.ext (congrFun hc' i).symm (congrFun hc'' i).symm)
      obtain ⟨hd, z₁, h₁⟩ :=
        hT.exists_eq_smul_liftValue hD' hb hM φ himg MS.orientation hj hid v
      obtain ⟨_, z₂, h₂⟩ :=
        hTh.exists_eq_smul_liftValue hD' hb hM φ himg MS.orientation hj hid v
      refine ⟨((v ^ (z₁ - z₂) : kˣ) : k) * u', (Units.isUnit _).mul hu', ?_⟩
      rw [mul_smul, ← hμTh, ← map_smul, h₂, smul_smul, ← Units.val_mul, ← zpow_add,
        sub_add_cancel, h₁]
    have hnormal : IsTriangleNormal Δ (tangleShadow T') := by
      refine (hmodel.hasFaceArcs_iff _).1 ?_
      have hX : α.toTangle.surfaceShadow = Subtype.val '' B.slidImage D := by
        rw [Canon.Skein.Tangle.surfaceShadow, ← image_image (g := Subtype.val) (f := Prod.fst),
          hαimg]
      show HasFaceArcs T₀ (φ ⁻¹' (Subtype.val '' tangleShadow T'))
      rw [hpre, ← hX]
      exact hn.exists_faceArcs T₀.isIdealTriangle_faceGluing T₀.isCompatible_faceGluing
    obtain ⟨r, hr, hru, hrle⟩ := hlead T' _ _ y hvl hplus hord hnormal
    have hcount : ∀ e, (ShiftBoxes.edgePoints T₀ (B.slidImage D) (eE.symm e) : ℤ) =
        ((tangleShadow T' ∩ Δ.edgeSet e).ncard : ℤ) := fun e => by
      rw [ShiftBoxes.edgePoints, ← hpre]
      have := hmodel.preimage_inter_inner (tangleShadow T') (eE.symm e)
      rw [eE.apply_symm_apply] at this
      exact congrArg Nat.cast this
    have hcoef : ∀ a, (Canon.BasedQuantumTorus.basis v⁻¹ T₀.gluing.skewAdjacency).repr
        (unop (μ' (MullerAlgebra.mk k v hD.flatLink))) a =
        ((z : k) * u) * r (a ∘ eE.symm) := fun a => by
      rw [hrepr, hΨv, hval, map_smul, hμT, smul_smul, map_smul, Finsupp.smul_apply, hr,
        repr_sum_smul_monomial, smul_eq_mul]
    refine ⟨?_, fun a ha e => ?_⟩
    · rw [hcoef, show (fun e => (ShiftBoxes.edgePoints T₀ (B.slidImage D) e : ℤ)) ∘ eE.symm =
        fun e => ((tangleShadow T' ∩ Δ.edgeSet e).ncard : ℤ) from funext hcount]
      exact (z.isUnit.mul hu).mul hru
    · rw [hcoef] at ha
      have := hrle _ (right_ne_zero_of_mul ha) (eE e)
      simp only [comp_apply, eE.symm_apply_apply, edgeCrossingNumbers, ← hcount] at this
      exact this
  refine ⟨?_, fun m c T hcinj hT => ?_⟩
  · obtain ⟨hinj, -⟩ := injective_of_normalShadowLead B T₀ T₀.faceGluing _
      T₀.isIdealTriangle_faceGluing T₀.isCompatible_faceGluing μ' hmodelLead
    intro x y hxy
    obtain ⟨x, rfl⟩ := hΨ.2 x
    obtain ⟨y, rfl⟩ := hΨ.2 y
    exact congrArg Ψ (hinj (hθ (by rw [hμ', hμ', hxy])))
  -- independence
  have hcurves : ∀ j, ∃ (n : ℕ)
      (D : Fin n → Skein.HomotopicMulticurves.MarkedCurve (𝓡∂ 2) S (U : Set S)ᶜ)
      (hD : IsDiagramCurves D) (hd : (pulledDiagram φ himg hb hD).IsCrossingless) (z : ℤ),
      Skein.SimpleMulticurveClass.mk _ hD.simple = c j ∧
      Skein.MullerSkein.mk MS.orientation ((U : Set S)ᶜ) k (v ^ 2) (T j) =
        ((v ^ z : kˣ) : k) • Ψ (MullerAlgebra.mk k v hd.flatLink) := fun j => by
    obtain ⟨n, D, hsimple, hTD, hcls⟩ := hT j
    obtain ⟨D', hloop, hfun, hD'⟩ := hTD.exists_curves
    obtain rfl : D' = D := funext fun i =>
      Subtype.ext (Prod.ext (congrFun hloop i).symm (congrFun hfun i).symm)
    obtain ⟨hd, z, hz⟩ := hTD.exists_eq_smul_liftValue hD' hb hM φ himg MS.orientation hj hid v
    exact ⟨n, _, hD', hd, z, hcls, by rw [hΨv]; exact hz⟩
  choose n D hD hd z hcls hmk using hcurves
  have hind := linearIndependent_of_normalShadowLead B T₀ T₀.faceGluing _
    T₀.isIdealTriangle_faceGluing T₀.isCompatible_faceGluing μ' hmodelLead
    (fun j => pulledDiagram φ himg hb (hD j))
    (fun j => isIrreducible_pulledDiagram φ himg hb (hD j)) fun i j hij hiso =>
      hij (hcinj ((hcls i).symm.trans
        ((mk_eq_mk_of_isIsotopic_pulledDiagram φ himg hb (hD i) (hD j) hiso).trans (hcls j))))
  have hΨind := hind.map' Ψ.toLinearMap (LinearMap.ker_eq_bot.2 hΨ.1)
  simp only [hmk]
  exact hΨind.units_smul fun j => v ^ z j

end Export

end
