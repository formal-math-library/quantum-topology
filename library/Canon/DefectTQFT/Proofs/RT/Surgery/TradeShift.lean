/-
The weights of closed gluings of a trade of fillings with an axis.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.TradeWeight
import Canon.Other.Proofs.Lemmas.Algebra.MaslovSum

/-!
# Trades of fillings without anomaly

Let the classes off the cores whose restrictions to the end lie in its Lagrangian have their values
in one of the axes: on meridians only, or on longitudes only.  Then the weights of the gluings of
the two fillings differ by the difference of the weights and the signatures of the presenting
matrix alone.

Such an axis appears when the Lagrangian consists of the classes that extend to a space `R` to
which the exterior of the core maps, the longitude going to a null class and the meridian being
homologous to a class of the end.

## Main results

* `DefectTQFT.RT.relationPreimage_eq_axis`: the values form an axis.
* `DefectTQFT.RT.weight_gluing_eq_of_axis`: the weights of the gluings.
-/

noncomputable section

open Set Function LinearMap
open scoped Manifold ContDiff

namespace DefectTQFT.RT

open Canon BordismB DGGPR CategoryTheory MonoidalCategory

/-- In the other part of the library: the composites of two fillings related by surgery, when the values of
the classes from the Lagrangian form an axis. -/
theorem weight_comp_eq_of_axis {S₀ S : Canon.ExtendedSurface} [IsEmpty S₀.surface.carrier]
    (x x' : WeightedBordism S₀ S) {n : ℕ} {τ : Fin n → Circle × ℂ → x.bordism.carrier}
    {σ : Fin n → Circle × ℂ → x'.bordism.carrier} {ψ : x.bordism.carrier → x'.bordism.carrier}
    (h : x.bordism.IsSurgeryAlong x'.bordism τ σ ψ)
    (hax : relationPreimage (x.bordism.exteriorRelation h.gluing.link.isEmbeddedTubeFamily
        h.range_subset) S.lagrangian = ker (fst ℝ (Fin n → ℝ) (Fin n → ℝ)) ∨
      relationPreimage (x.bordism.exteriorRelation h.gluing.link.isEmbeddedTubeFamily
        h.range_subset) S.lagrangian = ker (snd ℝ (Fin n → ℝ) (Fin n → ℝ)))
    {U : Canon.ExtendedSurface} (y : WeightedBordism S U) {Z : Type} [TopologicalSpace Z]
    (f : Z → (x.bordism.comp y.bordism).carrier) (hf : Continuous f) (hfi : Injective f)
    (θ : Fin n → Circle × ℂ → Z) (hθ : IsEmbeddedTubeFamily θ)
    (hfθ : ∀ i p, f (θ i p) = x.bordism.compTubes y.bordism τ i p) {l : ℕ}
    (A : Matrix (Fin l ⊕ Fin n) (Fin l ⊕ Fin n) ℤ) (hA : A.IsSymm)
    (hval : ∀ u, hθ.values u ∈ linkingRelation A) :
    (x'.comp y).weight = (x.comp y).weight + (x'.weight - x.weight) +
      (IntegralForm.signature A - IntegralForm.signature A.toBlocks₁₁) := by
  have h0 : maslovIndex (tubesForm (Fin n)) (ker (fst ℝ _ _)) (ker (snd ℝ _ _))
      (relationPreimage (x.bordism.exteriorRelation h.gluing.link.isEmbeddedTubeFamily
        h.range_subset) S.lagrangian) = 0 := by
    rcases hax with e | e
    · rw [e, maslovIndex_self_outer tubesForm_isAlt]
    · rw [e, maslovIndex_self_right tubesForm_isAlt]
  have hlink := Canon.Bordism.isFramedLinkTubes_compTubes y.bordism h.gluing.link h.range_subset
  have hint := x.bordism.range_compTubes_subset h.range_subset y.bordism
  have hlag : IsLagrangian (tubesForm (Fin n)) (relationPreimage
      ((x.bordism.comp y.bordism).exteriorRelation hlink.isEmbeddedTubeFamily hint)
        U.lagrangian) :=
    IsLagrangian.relationPreimage tubesForm_isAlt U.surface.cupForm_isAlt
      tubesForm_nondegenerate U.surface.cupForm_nondegenerate
      ((x.bordism.comp y.bordism).isLagrangian_exteriorRelation hlink hint) U.isLagrangian
  let g : C(coresExterior θ, coresExterior (x.bordism.compTubes y.bordism τ)) :=
    ⟨fun z => ⟨f z, fun hm => z.2 (by
      obtain ⟨i, c, hc⟩ := mem_iUnion.1 hm
      exact mem_iUnion.2 ⟨i, c, hfi ((hfθ i (c, 0)).trans hc)⟩)⟩,
      (hf.comp continuous_subtype_val).subtype_mk _⟩
  have hle : relationPreimage
      ((x.bordism.comp y.bordism).exteriorRelation hlink.isEmbeddedTubeFamily hint)
        U.lagrangian ≤ linkingRelation A := by
    intro v hv
    obtain ⟨w, -, hmem⟩ := mem_relationPreimage.1 hv
    obtain ⟨u, rfl, -⟩ := (Canon.Bordism.mem_exteriorRelation _ _ _).1 hmem
    rw [← hθ.values_map hlink.isEmbeddedTubeFamily g fun i p => Subtype.ext (hfθ i _)]
    exact hval _
  rw [x.weight_comp_of_isSurgeryAlong x' h y, h0, sub_zero,
    eq_linkingRelation_of_le hA hlag hle, maslovIndex_linkingRelation hA]

/-- **The values form an axis.**  Let the Lagrangian of the end consist of the classes that
extend along `j` and let `p` map the exterior of the core compatibly with `j`.  If the meridian is
homologous to a class of the end and the longitude goes to zero, the values of the classes from
the Lagrangian are an axis. -/
theorem relationPreimage_eq_axis {Y₀ Y : Canon.ClosedOrientedManifold 2} (B : Canon.Bordism Y₀ Y)
    {τ : Fin 1 → Circle × ℂ → B.carrier} (hτ : IsEmbeddedTubeFamily τ)
    (hint : ∀ i, range (τ i) ⊆ (collarModel 2).interior B.carrier)
    {L : Submodule ℝ (RealFirstCohomology Y.carrier)} {R : Type} [TopologicalSpace R]
    (j : C(Y.carrier, R)) (hL : L = LinearMap.range (RealFirstCohomology.map j))
    (hP : IsLagrangian (tubesForm (Fin 1)) (relationPreimage (B.exteriorRelation hτ hint) L))
    (p : C(coresExterior τ, R)) (hp : p.comp (B.outExteriorInclusion hint) = j)
    {c : singularHomology 1 Y.carrier}
    (hmer : singularHomologyMap 1 (B.outExteriorInclusion hint) c = hτ.meridianClass 0)
    (hlong : singularHomologyMap 1 p (hτ.longitudeClass 0) = 0) :
    relationPreimage (B.exteriorRelation hτ hint) L = ker (fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)) ∨
      relationPreimage (B.exteriorRelation hτ hint) L =
        ker (snd ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)) := by
  set P := relationPreimage (B.exteriorRelation hτ hint) L with hPdef
  have hiso : ∀ a ∈ P, ∀ b ∈ P, tubesForm (Fin 1) a b = 0 := fun a ha b hb => by
    rw [← hP] at hb
    exact hb a ha
  have heq : ∀ K : Submodule ℝ ((Fin 1 → ℝ) × (Fin 1 → ℝ)),
      IsLagrangian (tubesForm (Fin 1)) K → P ≤ K → P = K := fun K hK hle =>
    le_antisymm hle (by
      rw [← hP, ← hK]
      exact LinearMap.BilinForm.orthogonal_le hle)
  have key : ∀ v ∈ P, ∃ v' ∈ P, v'.1 = v.1 ∧ v'.2 = 0 := by
    intro v hv
    obtain ⟨w, hw, hmem⟩ := mem_relationPreimage.1 hv
    obtain ⟨u, rfl, rfl⟩ := (Canon.Bordism.mem_exteriorRelation _ _ _).1 hmem
    obtain ⟨ξ, hξ⟩ := hL.le hw
    have e : RealFirstCohomology.map (B.outExteriorInclusion hint)
        (RealFirstCohomology.map p ξ) = RealFirstCohomology.map j ξ := by
      rw [RealFirstCohomology.map_map, hp]
    refine ⟨hτ.values (RealFirstCohomology.map p ξ), mem_relationPreimage.2 ⟨_, hw,
      (Canon.Bordism.mem_exteriorRelation _ _ _).2 ⟨_, rfl, e.trans hξ⟩⟩, ?_, ?_⟩
    · refine funext fun i => ?_
      rw [Subsingleton.elim i 0, IsEmbeddedTubeFamily.values_apply_fst,
        IsEmbeddedTubeFamily.values_apply_fst, ← hmer]
      exact DFunLike.congr_fun (e.trans hξ) c
    · refine funext fun i => ?_
      rw [Subsingleton.elim i 0, IsEmbeddedTubeFamily.values_apply_snd]
      exact (congrArg ξ hlong).trans (map_zero ξ)
  by_cases h : ∀ v ∈ P, v.1 = 0
  · exact Or.inl (heq _ isLagrangian_ker_fst fun v hv => h v hv)
  obtain ⟨v, hv, hv0⟩ := not_forall₂.1 h
  obtain ⟨v', hv', e1, e2⟩ := key v hv
  refine Or.inr (heq _ isLagrangian_ker_snd fun w hw => funext fun i => ?_)
  have h0 := hiso v' hv' w hw
  rw [tubesForm_apply, e2, e1] at h0
  simp only [dotProduct, Fin.sum_univ_one, Pi.zero_apply, zero_mul, sub_zero] at h0
  rw [Subsingleton.elim i 0]
  refine (mul_eq_zero.1 h0).resolve_left fun hz => hv0 (funext fun i => ?_)
  rw [Subsingleton.elim i 0]
  exact hz

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S T : DecoratedSurface C} [IsEmpty S.surface.carrier] {V W : DecoratedCobordism S T} {n : ℕ}
  {τ : Fin n → Circle × ℂ → V.toBordismB.carrier}
  {σ : Fin n → Circle × ℂ → W.toBordismB.carrier}
  {ψ : V.toBordismB.carrier → W.toBordismB.carrier}

/-- **The weights of the gluings.**  When the values of the classes from the Lagrangian form an
axis, the weights of the gluings with any cobordism differ by those of the fillings and the
signatures of a matrix allowing the values on the tubes. -/
theorem weight_gluing_eq_of_axis
    (h : V.toBordismB.toOther.IsSurgeryAlong W.toBordismB.toOther
      (fun i p => V.toBordismB.toOtherPoint (τ i p))
      (fun i p => W.toBordismB.toOtherPoint (σ i p))
      (fun x => W.toBordismB.toOtherPoint (ψ (V.toBordismB.toOtherPoint.symm x))))
    (hax : relationPreimage (V.toBordismB.toOther.exteriorRelation
          h.gluing.link.isEmbeddedTubeFamily h.range_subset)
        T.toExtendedSurface.toOther.lagrangian =
        ker (fst ℝ (Fin n → ℝ) (Fin n → ℝ)) ∨
      relationPreimage (V.toBordismB.toOther.exteriorRelation
          h.gluing.link.isEmbeddedTubeFamily h.range_subset)
        T.toExtendedSurface.toOther.lagrangian =
        ker (snd ℝ (Fin n → ℝ) (Fin n → ℝ)))
    {T' : DecoratedSurface C} {N : DecoratedCobordism T T'} {V' W' : DecoratedCobordism S T'}
    (hV : V.IsGluing N V') (hW : W.IsGluing N W')
    {j₁ : V.toBordismB.carrier → V'.toBordismB.carrier}
    {j₂ : N.toBordismB.carrier → V'.toBordismB.carrier}
    (hg : BordismB.IsGluing V.toBordismB N.toBordismB V'.toBordismB j₁ j₂)
    {Z : Type} [TopologicalSpace Z] (e : Z → V'.toBordismB.carrier) (hec : Continuous e)
    (hei : Injective e) (θ : Fin n → Circle × ℂ → Z) (hθ : IsEmbeddedTubeFamily θ)
    (heθ : ∀ i p, e (θ i p) = j₁ (τ i p)) {l : ℕ}
    (A : Matrix (Fin l ⊕ Fin n) (Fin l ⊕ Fin n) ℤ) (hA : A.IsSymm)
    (hval : ∀ u, hθ.values u ∈ linkingRelation A) :
    W'.weight = V'.weight + (W.weight - V.weight) +
      (IntegralForm.signature A - IntegralForm.signature A.toBlocks₁₁) := by
  let x : ExtendedBordismB S.toExtendedSurface T.toExtendedSurface := ⟨V.toBordismB, V.weight⟩
  let x' : ExtendedBordismB S.toExtendedSurface T.toExtendedSurface := ⟨W.toBordismB, W.weight⟩
  have : IsEmpty S.toExtendedSurface.toOther.surface.carrier := ‹IsEmpty S.surface.carrier›
  obtain ⟨i₁, i₂, hi, -, -, -, β, hβ, hwV⟩ := hV
  obtain ⟨k₁, k₂, hk, -, -, -, β', hβ', hwW⟩ := hW
  let y : ExtendedBordismB T.toExtendedSurface T'.toExtendedSurface := ⟨N.toBordismB, N.weight⟩
  have eV : V'.weight = (x.toOtherWeighted.comp y.toOtherWeighted).weight :=
    ExtendedBordismB.IsGluing.weight_eq_other (X := ⟨V'.toBordismB, V'.weight⟩) (W₁ := x)
      (W₂ := y) (j₁ := j₁) (j₂ := j₂) ⟨hg, β, hβ, hwV⟩
  have eW : W'.weight = (x'.toOtherWeighted.comp y.toOtherWeighted).weight :=
    ExtendedBordismB.IsGluing.weight_eq_other (X := ⟨W'.toBordismB, W'.weight⟩) (W₁ := x')
      (W₂ := y) (j₁ := k₁) (j₂ := k₂) ⟨hk, β', hβ', hwW⟩
  obtain ⟨φ, -, -, -, hl, -⟩ := hg.exists_toOtherDiffeomorph
  rw [eV, eW]
  refine weight_comp_eq_of_axis x.toOtherWeighted x'.toOtherWeighted h hax y.toOtherWeighted
    (fun z => φ.symm (V'.toBordismB.toOtherPoint (e z))) ?_ ?_ θ hθ (fun i p => ?_) A hA hval
  · exact φ.symm.continuous.comp (V'.toBordismB.toOtherDiffeomorph.continuous.comp hec)
  · exact φ.symm.injective.comp (V'.toBordismB.toOtherPoint.injective.comp hei)
  · refine φ.injective ((φ.apply_symm_apply _).trans ?_)
    rw [heθ, ← hl]
    rfl

end DefectTQFT.RT

end
