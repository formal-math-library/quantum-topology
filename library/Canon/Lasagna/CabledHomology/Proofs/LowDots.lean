/-
The two-handle formula fails without the relators of annuli with too few dots.
-/
import Canon.Lasagna.KhovanovTheory.Proofs.Separation.Main
import Canon.Lasagna.SphereProduct.Proofs.CablingSystem
import Canon.Lemmas.FloerLinks.CabledHomology.LowDots

/-!
# The two-handle formula needs the annuli with fewer dots

For `gl₂` Khovanov–Rozansky homology and a handlebody of the unknot framed `-1`, no injective map
on the quotient of the homologies of the cables of class `1` by the braids and the dotted annuli
alone takes classes of cables to fillings by parallel cores.  So this quotient is not `S₀` of the
class, while the quotient that also kills undotted annuli is.

## Main results

* `FloerLinks.CabledHomology.nontrivial_minusOne_unknot`: the cabled homology is not zero.
* `FloerLinks.CabledHomology.not_injective_without_lowDots`: the formula needs the relators.
* `FloerLinks.CabledHomology.exists_minusOne_unknot`: such an algebra and handlebody exist.
-/

open scoped Manifold ContDiff DirectSum
open Metric AlgebraicTopology Lasagna

noncomputable section

namespace FloerLinks.CabledHomology

attribute [local instance] optionOrder

variable {A : Theory.{0} ℚ 2} {T : Knot.Tube Knot.SphereTube.greatCircle}

/-- The cabled homology of the unknot framed `-1` is not zero at the class `1`. -/
theorem nontrivial_minusOne_unknot (hA : A.IsKhRTwo)
    (hlk : (T.corePair 0).sphereLinkingNumber 0 1 = -1) :
    Nontrivial (Lasagna.CabledHomology A T fun _ => 1) := by
  have dots : ∀ x, A.IsDot x → ∀ k : Multiplicity fun _ : Fin 1 => (1 : ℤ),
      ∀ u ∈ A.cableRow T k.1 (cableSize k.1 + 1 - 2),
        (∀ a : Strand k.1, A.strandDot T a x u = 0) → u = 0 := fun _ hx k _ hu hdot =>
    hA.eq_zero_of_strandDot_unknot hx isotopic_greatCircle_unknot hlk (Or.inl rfl) k hu hdot
  obtain ⟨x, hx, hmap, hdot, htube⟩ := hA.exists_topLine_unknot hlk
    (fun x hx k u hu => dots x hx (k.addPair 0) u
      (by show u ∈ A.cableRow T (addPair k.1 0) (cableSize (addPair k.1 0) + 1 - 2)
          rwa [cableSize_addPair, show cableSize k.1 + 2 + 1 - 2 = cableSize k.1 + 1 by ring]))
    (fun x hx k hk a => hA.exists_dot_ne_zero_unknot isotopic_greatCircle_unknot hlk (Or.inl rfl) k
      hk (fun u hu => dots x hx k u
        (by rwa [hk, show (1 : ℤ) + 1 - 2 = 1 - 1 by norm_num])) a)
    fun x hx l => (hA.hasSaddleRelation hx T).tubeRelation l.1
  have hb := hA.cableRow_bounds_unknot (T := T) isotopic_greatCircle_unknot hlk
    (α := fun _ => 1) (Or.inl rfl)
  have hline : A.IsTopLine T x (fun _ => 1) 1 :=
    ⟨fun k => (hb k).1, fun k => (hb k).2.1, fun k => (hb k).2.2, hmap, hdot⟩
  let k₀ : Multiplicity fun _ : Fin 1 => (1 : ℤ) := ⟨(fun _ => 1, fun _ => 0), fun _ => by simp⟩
  let a₀ : Strand k₀.1 := ⟨0, Sum.inl 0⟩
  obtain ⟨_, ⟨u, rfl⟩, hu⟩ := hline.exists_dot_ne_zero k₀ (by simp [k₀, cableSize]) a₀
  exact nontrivial_of_ne _ _ (Lasagna.CabledHomology.cableClass_ne_zero hA hx
    (fun c => hA.factorsThroughSymmetricGroups T c) (Or.inl rfl) hline htube (k₀ := k₀)
    (by simp [k₀, cableSize]) a₀ (LinearMap.mem_range_self _ u) hu)

/-- The undotted annuli are not in the span of the other relators. -/
theorem not_lowDotRelators_subset_span_minusOne (hA : A.IsKhRTwo)
    (hlk : (T.corePair 0).sphereLinkingNumber 0 1 = -1) :
    ¬ lowDotRelators A T (fun _ => 1) ⊆
      Submodule.span ℚ (braidRelators A T (fun _ => 1) ∪ annulusRelators A T fun _ => 1) := by
  have hfac := fun c => hA.factorsThroughSymmetricGroups T c
  obtain ⟨x, hx⟩ := Theory.exists_isDot_of_isKhRTwo hA
  obtain ⟨O, hO⟩ := exists_cablingOperators A T hA hfac hx
  have := nontrivial_minusOne_unknot hA hlk
  refine not_lowDotRelators_subset_span O 0 fun k d v => ?_
  obtain ⟨D, hb, hS⟩ := Shape.exists_roundLayer T k 0
  obtain ⟨E, hE⟩ := Diagram.exists_isDottedAnnulus T k 0
  obtain ⟨U, hUc, hUf, hUn⟩ := exists_flatDiscDiagram
  have hU : (U.surface.degree 2 fun e : Empty => e.elim) = (0, -1) := by
    rw [Surface.degree, hUc, DotSlide.eulerCharacteristic_flatDisc]
    simp
  have key : ∀ (P : ℤ × ℤ) (y : A.space roundUnknot P), P = (0, -1) →
      A.dotMap E y = A.bareMap T k 0 →
      ∃ (j : ℤ) (y : A.space roundUnknot (0, j)), j < ((2 : ℕ) : ℤ) - 1 ∧
        O.bare 0 k (SymmetrizedCable.mk A T k (DirectSum.of _ d v)) =
          SymmetrizedCable.mk A T (addPair k 0)
            (A.dotMap E y (DirectSum.of (fun q => A.space (cable T k) q) d v)) := by
    rintro P y rfl hy
    refine ⟨-1, y, by norm_num, ?_⟩
    rw [(hO 0 k).2.1, SymmetrizedCable.descend_mk (hfac k) (A.isEquivariant_bareMap 0), hy]
  obtain ⟨j, y, hj, hbare⟩ := key _ _ hU
    ((A.dotMap_disc_eq_totalMap (hE.isDottedOn hb hS).1 hUc hUf hUn).trans
      (A.totalMap_eq_bareMap_of_roundShape D hb hS))
  refine ⟨E, j, y, hj, hE, hbare.trans (congrArg _ ?_)⟩
  rw [Theory.dotMap_of]
  congr 3

variable {W : Type} [TopologicalSpace W] [T2Space W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin 1 → ℂ × ℂ → W}

/-- **The two-handle formula fails without the undotted annuli.**  In a handlebody of the unknot
framed `-1` no injective map on the quotient of class `1` by the braids and the dotted annuli
alone sends each class of a cable to its fillings by parallel cores. -/
theorem not_injective_without_lowDots (hA : A.IsKhRTwo)
    (hlk : (T.corePair 0).sphereLinkingNumber 0 1 = -1) (h : IsHandleMaps o T g η) :
    ¬ ∃ Φ : (CableSum A T (fun _ => 1) ⧸
        Submodule.span ℚ (braidRelators A T (fun _ => 1) ∪ annulusRelators A T fun _ => 1)) →ₗ[ℚ]
          SkeinModule A o (OrientedFramedLink.empty (𝓡∂ 4) W),
      Function.Injective Φ ∧
      ∀ (k : Multiplicity fun _ : Fin 1 => (1 : ℤ)) (d : ℤ × ℤ) (v : A.space (cable T k.1) d)
        (F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun _ : Fin 1 => cable T k.1),
        IsCoreFilling g η T F →
          Φ (Submodule.Quotient.mk (DirectSum.of
              (fun q : Multiplicity (fun _ : Fin 1 => (1 : ℤ)) × (ℤ × ℤ) =>
                A.space (cable T q.1.1) q.2) (k, d) v)) =
            SkeinModule.mk ⟨1, fun _ => cable T k.1, F, fun _ => d, fun _ => v⟩ := by
  rintro ⟨Φ, hinj, hΦ⟩
  obtain ⟨κ, hκ, Ψ, -, -, hΨ⟩ := h.exists_isHandleCoordinates_equiv_of_isKhRTwo hA
  let α : Fin 1 → ℤ := fun _ => 1
  let Ψ' : CableSum A T α →ₗ[ℚ] SkeinModule A o (OrientedFramedLink.empty (𝓡∂ 4) W) :=
    Ψ.toLinearMap.comp ((DirectSum.lof ℚ (Fin 1 → ℤ) (fun β => Lasagna.CabledHomology A T β) α).comp
      (show CableSum A T α →ₗ[ℚ] Lasagna.CabledHomology A T α from
        Submodule.mkQ (Submodule.span ℚ (cabledRelators A T α))))
  have heq : Φ.comp (Submodule.mkQ _) = Ψ' := by
    refine DirectSum.linearMap_ext ℚ fun q => LinearMap.ext fun v => ?_
    obtain ⟨k, d⟩ := q
    obtain ⟨F, hF, -⟩ := hκ.2.1 k.1
    exact (hΦ k d v F hF).trans (hΨ k.1 α k.2 d v F hF).symm
  refine not_lowDotRelators_subset_span_minusOne hA hlk fun r hr => ?_
  have hzero : Ψ' r = 0 := by
    have hq : (Submodule.mkQ (Submodule.span ℚ (cabledRelators A T α))) r = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span (Or.inr (Or.inr hr)))
    exact (congrArg (fun z => Ψ (DirectSum.lof ℚ (Fin 1 → ℤ)
      (fun β => Lasagna.CabledHomology A T β) α z)) hq).trans (by
        exact (congrArg Ψ (map_zero _)).trans (map_zero _))
  rw [← heq] at hzero
  exact (Submodule.Quotient.mk_eq_zero _).1 (hinj (hzero.trans (map_zero Φ).symm))

/-- An algebra of `gl₂` homology and a handlebody of the unknot framed `-1` exist. -/
theorem exists_minusOne_unknot :
    ∃ (A : Theory.{0} ℚ 2) (T : Knot.Tube Knot.SphereTube.greatCircle) (W : Type)
      (_ : TopologicalSpace W) (_ : T2Space W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
      (_ : IsManifold (𝓡∂ 4) ∞ W) (o : Manifold.Orientation (𝓡∂ 4) W)
      (g : EuclideanSpace ℝ (Fin 4) → W) (η : Fin 1 → ℂ × ℂ → W),
      A.IsKhRTwo ∧ (T.corePair 0).sphereLinkingNumber 0 1 = -1 ∧ IsHandleMaps o T g η := by
  obtain ⟨A, hA⟩ := GlTwo.exists_isKhRTwo ℚ
  obtain ⟨X, iT, iH, iC, iM, o, h⟩ :=
    Kirby.ExoticTrace.exists_isKnotTrace Knot.SphereTube.greatCircle (-1)
  obtain ⟨-, T, hlk, φ, g, η, hdata⟩ := h
  exact ⟨A, T, X, iT, iH, iC, iM, o, g, η, hA, hlk 0, φ, hdata⟩

end FloerLinks.CabledHomology

end
