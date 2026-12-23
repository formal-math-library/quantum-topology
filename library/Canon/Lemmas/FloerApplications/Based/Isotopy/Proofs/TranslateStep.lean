/-
Lemmas only: a small translate keeps the hat groups of a based diagram, from one signed triangle
map on the quadruple of a band model.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.OneBasepoint
import Canon.Lemmas.FloerApplications.Based.Isotopy.Pairs
import Canon.Lemmas.FloerApplications.Based.Isotopy.PhasedModel
import Canon.Lemmas.FloerApplications.Based.Isotopy.Proofs.BandCounts
import Canon.Lemmas.FloerApplications.Based.MultiData
import Canon.Lemmas.FloerApplications.Based.Signs.Finger.Proofs.Pair

/-!
# Small translates of a based diagram

In the quadruple of a band model the triangles through the top of the cores and a small translate
that are zero at the basepoints contain one to the translate of each generator, for paths near the
complex structure, and no cycle among the others.  A map with such units that commutes with the
signed hat counts is therefore bijective in homology (Ozsváth and Szabó, Proposition 9.8), so the
systems of the cores and of the translate have partners on each other.  Upper circles with a
witness have band models at all small translates.

## Main definitions

* `FarFloer.Based.Isotopy.HasHatTranslateMap`, `HasHatTranslateMaps`: the signed triangle maps.

## Main results

* `FarFloer.Based.Isotopy.eventually_hasSameHatGroups_translate`: the translates on one surface.
* `FarFloer.Based.Isotopy.isTranslateInvariant_hasSameHatGroups`: the small move.
-/

open Set Function Filter Finsupp HeegaardFloer Manifold3 FloerAnalysis
open FloerAnalysis.Isotopy (IsBandFamily IsCircleWitness bandCurve waveGraph)
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FarFloer.Based.Isotopy

variable {D : BasedDiagram} {z : Set D.Surface} {Q : Set D.Surface}
  {G : Fin D.d → ℝ × ℝ → D.Surface} {v : Fin 3 → ℝ × ℝ}

/-- Over paths in any two generic sets near the complex structure and generic families some map
commutes with the signed hat counts of the two systems; an entry has a rigid triangle through the
top of the cores and the third wave, and one with a single such triangle is a unit. -/
def HasHatTranslateMap (h : IsBandModel D z Q G v) (Δ : MultiAnalyticData (bandQuadruple h))
    (o₁ : Systems (Δ.pairData 0 1 (by decide))) (o₃ : Systems (Δ.pairData 0 3 (by decide))) :
    Prop :=
  ∀ Good Good' : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) → Prop,
    (Δ.pairData 0 3 (by decide)).HoldsForGenericPath Good →
    (Δ.pairData 0 1 (by decide)).HoldsForGenericPath Good' →
    ∀ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace D.Surface D.d)),
    ∃ J₁ ∈ O, ∃ J₂ ∈ O, ∃ J₃ ∈ O, (Δ.pairData 0 1 (by decide)).IsPath J₁ ∧
      (Δ.pairData 1 3 (by decide)).IsPath J₂ ∧ (Δ.pairData 0 3 (by decide)).IsPath J₃ ∧
      Good' J₁ ∧ Good J₃ ∧
      ∃ Pr, HoldsForGenericTriangleFamily (range ∘ (bandQuadruple h).curve 0)
          (range ∘ (bandQuadruple h).curve 1) (range ∘ (bandQuadruple h).curve 3)
          Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ Pr ∧
        ∀ K, Pr K →
          ∃ F : (↥(univ : Set ((bandQuadruple h).Generator 0 1)) →₀ ℤ) →ₗ[ℤ]
              (↥(univ : Set ((bandQuadruple h).Generator 0 3)) →₀ ℤ),
            (∀ x x', F (single x 1) x' ≠ 0 → (rigidTriangles (range ∘ (bandQuadruple h).curve 0)
              (range ∘ (bandQuadruple h).curve 1) (range ∘ (bandQuadruple h).curve 3) D.w K
              x.1.1 (bandTop h 0 2).1 x'.1.1).Nonempty) ∧
            (∀ x x', (rigidTriangles (range ∘ (bandQuadruple h).curve 0)
              (range ∘ (bandQuadruple h).curve 1) (range ∘ (bandQuadruple h).curve 3) D.w K
              x.1.1 (bandTop h 0 2).1 x'.1.1).ncard = 1 → IsUnit (F (single x 1) x')) ∧
            F ∘ₗ hatSigned o₁ J₁ = hatSigned o₃ J₃ ∘ₗ F

/-- **Signed triangle maps for translates.**  In every band model each system of either of the two
pairs, lower circles with cores or with the third wave, has one of the other, chosen before the
paths, with the map of a translate. -/
def HasHatTranslateMaps (D : BasedDiagram) : Prop :=
  ∀ (z : Finset D.Surface) (Q : Set D.Surface) (G : Fin D.d → ℝ × ℝ → D.Surface) (u u' : ℝ × ℝ)
    (h : IsBandModel D (z : Set D.Surface) Q G ![0, u, u'])
    (Δ : MultiAnalyticData (bandQuadruple h)),
    (∀ o₁, ∃ o₃, HasHatTranslateMap h Δ o₁ o₃) ∧ ∀ o₃, ∃ o₁, HasHatTranslateMap h Δ o₁ o₃

/-- The upper circles of each wave with the lower circles make an admissible diagram. -/
theorem IsBandModel.isAdmissible_pair (h : IsBandModel D z Q G v) (l : Fin 3) :
    ((bandQuadruple h).pair 0 l.succ (Fin.succ_ne_zero l).symm).IsAdmissible :=
  isAdmissible_of_isCircleWitness (D := (bandQuadruple h).pair 0 l.succ _) (h.isCircleWitness l)

/-- **The small translates of a band model** have the hat groups of the cores. -/
theorem eventually_hasSameHatGroups_bandModel {r φ η₀ : ℝ}
    (hR : IsMoveRelation HasSameHatGroups)
    (hsq : ∀ P : BasedDiagram, P.IsAdmissible → HasHatSquareZero P)
    (hmaps : HasHatTranslateMaps D) (hη₀ : 0 < η₀)
    (h : ∀ η ∈ Ioo 0 η₀, IsBandModel D ((∅ : Finset D.Surface) : Set D.Surface) Q G
      ![0, (r, 0), (η * Real.cos φ, -(η * Real.sin φ))]) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ hη : η ∈ Ioo 0 η₀,
      HasSameHatGroups ((bandQuadruple (h η hη)).pair 0 1 (by decide))
        ((bandQuadruple (h η hη)).pair 0 3 (by decide)) := by
  filter_upwards [eventually_translateCounts hη₀ (fun p hp => absurd hp (Finset.notMem_empty p))
    h] with η hη' hη
  set M := h η hη
  set N := bandQuadruple M
  obtain ⟨Δ⟩ := nonempty_multiAnalyticData N
  obtain ⟨O, hO, e, htr, hcount⟩ := hη' hη Δ
  have hsame : ∀ P : BasedDiagram, P.IsAdmissible → HasSameHatGroups P P := fun P hP =>
    hR.diffeomorphism (Diffeomorph.refl 𝓘(ℝ, ℂ) P.Surface ∞) hP hP P.isPointedDiffeomorphism_refl
  have hA₁ : (N.pair 0 1 (by decide)).IsAdmissible := M.isAdmissible_pair 0
  have hA₃ : (N.pair 0 3 (by decide)).IsAdmissible := M.isAdmissible_pair 2
  obtain ⟨hmap, hmap'⟩ := hmaps ∅ Q G _ _ M Δ
  have key : ∀ o₁ o₃, HasHatTranslateMap M Δ o₁ o₃ →
      HasMapPairs (P := N.pair 0 3 (by decide)) (Q := N.pair 0 1 (by decide))
        (Δ.pairData 0 3 (by decide)) (Δ.pairData 0 1 (by decide)) o₃ o₁ := by
    intro o₁ o₃ hm Good Good' hG hG'
    obtain ⟨J₁, hJ₁, J₂, hJ₂, J₃, hJ₃, p₁, p₂, p₃, ⟨hg₁, -, hd₁⟩, ⟨hg₃, -, hd₃⟩, Pr, hPr, hF⟩ :=
      hm _ _ (holdsForGenericPath_orbitSigns_square (hsq _ hA₃) _ hG)
        (holdsForGenericPath_orbitSigns_square (hsq _ hA₁) _ hG') O hO
    obtain ⟨K, ⟨hK, T, hT⟩, hone⟩ := hcount J₁ hJ₁ J₂ hJ₂ J₃ hJ₃ p₁ p₂ p₃
      (fun K => Pr K ∧ ∃ T, IsTriangleFamily (range ∘ N.curve 0) (range ∘ N.curve 1)
        (range ∘ N.curve 3) Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ T K) fun T hT => by
      obtain ⟨hne, S, hS, hd, hSP⟩ := hPr T hT
      exact ⟨hne, S, hS, hd, fun K hK => ⟨hSP K hK, T, K.2⟩⟩
    obtain ⟨F, hFne, hFunit, hcomm⟩ := hF K hK
    have : Finite (N.Generator 0 1) := (N.pair 0 1 (by decide)).finite_generator
    obtain ⟨hi, hs⟩ := Signs.bijective_homology_of_matching (E := Empty) (hd₁ o₁) (hd₃ o₃) hcomm
      ((Equiv.sumEmpty _ (Empty ⊕ Empty)).trans
        ((Equiv.Set.univ _).trans (e.trans (Equiv.Set.univ _).symm)))
      (fun x => hFunit x _ (hone x.1)) (fun i => i.elim) fun p hp => by
        rcases p with x | i
        · refine htr.acyclic x.1 (Relation.TransGen.lift
            (Sum.elim (fun a => a.1) Empty.elim) (fun a b hab => ?_) _ _ hp)
          rcases a with a | i <;> [skip; exact i.elim]
          rcases b with b | i <;> [skip; exact i.elim]
          obtain ⟨hne, hab⟩ := hab
          obtain ⟨u, ψ, hψ, -, hu⟩ := hFne a _ hab
          obtain ⟨f, hf, hfw, hnn, -⟩ := HS.exists_nonneg_domain_of_mem_moduli Δ (i := 0) (j := 1)
            (l := 3) hT hψ hu
          exact ⟨fun hh => hne (congrArg Sum.inl (Subtype.ext hh)), f, hf, hfw, hnn⟩
        · exact i.elim
    exact ⟨J₃, J₁, hg₃, hg₁, F, hcomm, hi, hs⟩
  exact hR.symm (hasSameHatGroups_of_mapPairs (hsame _ hA₃) (hsame _ hA₁)
    (Δ.pairData 0 3 (by decide)) (Δ.pairData 0 1 (by decide))
    (fun o₁ => (hmap o₁).imp fun o₃ ho => key o₁ o₃ ho)
    fun o₃ => (hmap' o₃).imp fun o₁ ho => key o₁ o₃ ho)

/-- **The small translates of upper circles with a witness** have their hat groups, from squares
and the signed triangle maps on the surface of the diagram. -/
theorem eventually_hasSameHatGroups_translate (hR : IsMoveRelation HasSameHatGroups)
    (hsq : ∀ P : BasedDiagram, P.IsAdmissible → HasHatSquareZero P)
    (hmaps : HasHatTranslateMaps D) (hc : IsDiagramFamily D (bandCurve G 0))
    (hx : CurveFamily.Crosses D.lower (bandCurve G 0)) (hQ : Q.Finite)
    (hwit : IsCircleWitness (range D.w) Q D.lower (bandCurve G 0))
    (hG : IsBandFamily (range D.w ∪ Q) G)
    (hoff : ∀ i u, Real.sin u = 0 → G i (u, 0) ∉ circleSet D.lower) :
    ∀ᶠ c in 𝓝[≠] (0 : ℝ), ∀ (hc' : IsDiagramFamily D (bandCurve G (c, 0)))
      (hx' : CurveFamily.Crosses D.lower (bandCurve G (c, 0))),
      HasSameHatGroups (withCircles (isDiagramFamily_lower D) hc hx)
        (withCircles (isDiagramFamily_lower D) hc' hx') := by
  have hG' : IsBandFamily (range D.w ∪ ((∅ : Finset D.Surface) : Set D.Surface) ∪ Q) G := by
    rwa [Finset.coe_empty, union_empty]
  have hc₀ : ∀ i, range (bandCurve G 0 i) = range fun t => G i (t, 0) := hG.range_bandCurve_zero
  -- the translates by the sine with a phase
  have hphase : ∀ ψ : ℝ, (∀ t, Real.sin (t - ψ) = 0 → Real.sin t = 0) →
      ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ (Y : Fin D.d → Circle → D.Surface) (hY : IsDiagramFamily D Y)
        (hxY : CurveFamily.Crosses D.lower Y),
        (∀ i, range (Y i) = range fun t => G i (t, η * Real.sin (t - ψ))) →
        HasSameHatGroups (withCircles (isDiagramFamily_lower D) hc hx)
          (withCircles (isDiagramFamily_lower D) hY hxY) := by
    intro ψ hψ
    obtain ⟨δ, r, φ, η₀, hη₀, hφ, h⟩ := exists_isBandModel_phase
      (z := ((∅ : Finset D.Surface) : Set D.Surface)) hc hx
      hQ hwit hG' hc₀ (ψ := ψ) fun i t ht => hoff i t (hψ t ht)
    set G' : Fin D.d → ℝ × ℝ → D.Surface := fun i p => G i (p.1 + δ, p.2)
    have hshift : Surjective fun t : ℝ => t + δ := fun t => ⟨t - δ, sub_add_cancel t δ⟩
    filter_upwards [eventually_hasSameHatGroups_bandModel hR hsq hmaps hη₀ h,
      Ioo_mem_nhdsGT hη₀] with η hpair hη Y hY hxY hYr
    set M := h η hη
    set N := bandQuadruple M
    have hr₀ : range (range ∘ N.curve 1) = range (range ∘ bandCurve G 0) := by
      refine congrArg range (funext fun i => ?_)
      show range (bandCurve G' 0 i) = range (bandCurve G 0 i)
      rw [M.bands.range_bandCurve_zero, hc₀ i]
      exact hshift.range_comp fun t => G i (t, 0)
    have hr₂ : range (range ∘ N.curve 3) = range (range ∘ Y) := by
      refine congrArg range (funext fun i => ?_)
      show range (bandCurve G' (η * Real.cos φ, -(η * Real.sin φ)) i) = range (Y i)
      rw [M.bands.range_bandCurve, hYr i, ← hshift.range_comp fun t =>
        G i (t, η * Real.sin (t - ψ))]
      exact congrArg range (funext fun t => by
        simp only [G', comp_apply, FloerAnalysis.Isotopy.wave_phase]
        rw [show t + δ - ψ = t - φ by linarith])
    have hA₀ : (withCircles (isDiagramFamily_lower D) hc hx).IsAdmissible :=
      isAdmissible_withCircles _ _ hx hwit
    have hwY : IsCircleWitness (range D.w) Q D.lower Y := by
      obtain ⟨hd, F, F', hF, hF', hW⟩ := M.isCircleWitness 2
      have hset : circleSet Y = circleSet (N.curve 3) := by
        have := congrArg Set.sUnion hr₂
        simpa only [Set.sUnion_range, Function.comp_apply, circleSet] using this.symm
      exact ⟨by rw [hset]; exact hd, F, F', hF, hF'.trans hr₂, hW⟩
    have hA : (withCircles (isDiagramFamily_lower D) hY hxY).IsAdmissible :=
      isAdmissible_withCircles _ _ hxY hwY
    exact hR.trans (hR.trans
      (hR.of_range_eq (ha' := isDiagramFamily_lower D) (hc' := M.isDiagramFamily 0)
        (hx' := M.crosses 0) rfl hr₀ hA₀ (M.isAdmissible_pair 0)) (hpair hη))
      (hR.of_range_eq (ha := isDiagramFamily_lower D) (hc := M.isDiagramFamily 2)
        (hx := M.crosses 2) rfl hr₂.symm (M.isAdmissible_pair 2) hA)
  have hwave : ∀ c : ℝ, |c| < 1 → ∀ i,
      range (bandCurve G (c, 0) i) = range fun t => G i (t, c * Real.sin t) := fun c hc i => by
    rw [hG.range_bandCurve]
    exact congrArg range (funext fun t => by simp [FloerAnalysis.Isotopy.wave])
  have hsmall : ∀ᶠ c in 𝓝 (0 : ℝ), |c| < 1 :=
    (continuous_abs.tendsto (0 : ℝ)).eventually_lt_const (by simp)
  rw [← nhdsLT_sup_nhdsGT, eventually_sup]
  constructor
  · have hneg : Tendsto (fun c : ℝ => -c) (𝓝[<] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨(continuous_neg.tendsto' (0 : ℝ) 0 neg_zero).mono_left
        nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun c hc => mem_Ioi.2 (neg_pos.2 (mem_Iio.1 hc))⟩
    filter_upwards [hneg.eventually (hphase π fun t ht => by simpa [Real.sin_sub_pi] using ht),
      nhdsWithin_le_nhds hsmall] with c hc' hc1 hcY hxY
    refine hc' _ hcY hxY fun i => (hwave c hc1 i).trans (congrArg range (funext fun t => ?_))
    simp [Real.sin_sub_pi]
  · filter_upwards [hphase 0 fun t ht => by simpa using ht,
      nhdsWithin_le_nhds hsmall] with c hc' hc1 hcY hxY
    exact hc' _ hcY hxY fun i => (hwave c hc1 i).trans (congrArg range (funext fun t => by simp))

/-- **Small translates keep the hat groups** of diagrams with one basepoint, from squares and the
signed triangle maps. -/
theorem isTranslateInvariant_hasSameHatGroups (hR : IsMoveRelation HasSameHatGroups)
    (hsq : ∀ P : BasedDiagram, P.IsAdmissible → HasHatSquareZero P)
    (hmaps : ∀ D : BasedDiagram, D.k = 1 → HasHatTranslateMaps D) :
    IsTranslateInvariant (OneBasepoint HasSameHatGroups) := by
  intro D _ _ hc hx hQ hwit hG hoff
  by_cases hk : D.k = 1
  · exact (eventually_hasSameHatGroups_translate hR hsq (hmaps D hk) hc hx hQ hwit hG hoff).mono
      fun _ h hc' hx' => ⟨rfl, fun _ => h hc' hx'⟩
  · exact Eventually.of_forall fun _ _ _ => oneBasepoint_of_ne rfl hk

end FarFloer.Based.Isotopy

end
