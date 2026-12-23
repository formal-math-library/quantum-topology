import Canon.Lemmas.ComplementaryLemmas.ChernCharacter.Total
import Canon.Lemmas.FurtherNotions.ChernClass.Orbibundle

/-!
# The total space of a locally free sheaf is a complex vector bundle

The complex points of an affine scheme form a Hausdorff space. So the total space of the fibres of a
locally free sheaf has trivialisations over Hausdorff spaces.

## Main results

* `ComplementaryLemmas.ComplexBundle.t2Space_points`: the complex points of an affine open set.
* `ComplementaryLemmas.ComplexBundle.isComplexOrbibundle`: the bundle of a locally free sheaf.
-/

open CategoryTheory AlgebraicGeometry Scheme ClassicalLanglands.CurveBridge Topology

noncomputable section

namespace ComplementaryLemmas.ComplexBundle

variable {k : Type} [Field k] [Algebra k ℂ] {X : Scheme.{0}} {s : X ⟶ Spec (.of k)}
  {E : X.Modules} {U : X.Opens}

/-- The complex points of an affine open set form a Hausdorff space: regular functions separate
them. -/
theorem t2Space_points (hU : IsAffineOpen U) :
    T2Space {x : X.ValuedPoints s ℂ // ⊤ ≤ x.1 ⁻¹ᵁ U} := by
  refine .of_injective_continuous (f := fun x (f : Γ(X, U)) => ValuedPoints.eval (K := ℂ) f x.1 x.2)
    (fun x y h => Subtype.ext (Subtype.ext ?_)) (continuous_pi continuous_eval)
  have h1 : x.1.1.appLE U ⊤ x.2 = y.1.1.appLE U ⊤ y.2 := by
    rw [← cancel_mono (Scheme.ΓSpecIso (.of ℂ)).hom]
    exact CommRingCat.hom_ext (RingHom.ext (congrFun h))
  have : IsIso (isAffineOpen_top (Spec (.of ℂ))).fromSpec := by
    rw [IsAffineOpen.fromSpec_top]
    infer_instance
  rw [← cancel_epi (isAffineOpen_top (Spec (.of ℂ))).fromSpec,
    ← hU.SpecMap_appLE_fromSpec x.1.1 (isAffineOpen_top _) x.2, h1,
    hU.SpecMap_appLE_fromSpec y.1.1 (isAffineOpen_top _) y.2]

/-- **The total space of a locally free sheaf** is a complex vector bundle over the space of complex
points. -/
theorem isComplexOrbibundle {r : ℕ} (hE : E.IsLocallyFreeOfRank r) :
    IsComplexOrbibundle (proj s E) r := by
  have := hE.isVectorBundle.isQuasicoherent
  have hfr (x : X.ValuedPoints s ℂ) : ∃ (U : X.Opens) (_ : IsAffineOpen U) (_ : ⊤ ≤ x.1 ⁻¹ᵁ U)
      (e : Fin r → Γ(E, U)), IsFrame E e := by
    obtain ⟨U, hU, e, he⟩ := exists_frame_fin hE (x.1 (IsLocalRing.closedPoint ℂ))
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hU U.2
    exact ⟨V, hV, fun y _ => by rwa [Subsingleton.elim y (IsLocalRing.closedPoint ℂ)], _,
      he.restrict hVU⟩
  choose U hU hx e he using hfr
  have hL (b) (u : X.ValuedPoints s ℂ) (hu : ⊤ ≤ u.1 ⁻¹ᵁ U b) :
      ∃ L : (Fin r → ℂ) ≃ₗ[ℂ] ComplexFibre s E u, ∀ y, combination (e b) (⟨u, hu⟩, y) = ⟨u, L y⟩ :=
    ⟨.ofBijective (Fintype.linearCombination ℂ fun i => ComplexFibre.value hu (e b i))
      (ComplexFibre.bijective_frame u (he b) hu), fun _ => rfl⟩
  refine ⟨fun b => {x : X.ValuedPoints s ℂ // ⊤ ≤ x.1 ⁻¹ᵁ U b}, fun _ => inferInstance,
    fun b => ⟨_, continuous_subtype_val⟩, fun b => ⟨_, continuous_combination (e b)⟩,
    fun b => ⟨t2Space_points (hU b), ⟨⟨b, hx b⟩, rfl⟩, (isOpen_points _).isOpenMap_subtype_val,
      (isOpenEmbedding_combination (he b)).isOpenMap, Set.ext fun v => ⟨?_, ?_⟩, fun _ _ => rfl,
      fun a u y => (smul_combination (e b) a (u, y)).symm, ?_⟩, ?_⟩
  · rintro ⟨q, rfl⟩
    exact ⟨q.1, rfl⟩
  · rintro ⟨⟨x, hx⟩, rfl : x = v.point⟩
    exact exists_combination_eq (he b) hx
  · let _ : MulAction Unit {x : X.ValuedPoints s ℂ // ⊤ ≤ x.1 ⁻¹ᵁ U b} :=
      { smul _ u := u, one_smul _ := rfl, mul_smul _ _ _ := rfl }
    exact ⟨Unit, inferInstance, inferInstance, inferInstance, ⟨fun _ => continuous_id⟩, 1,
      fun u v => Subtype.ext_iff.symm.trans ⟨fun h => ⟨1, h⟩, fun ⟨_, h⟩ => h⟩,
      fun u v y z => (isOpenEmbedding_combination (he b)).injective.eq_iff.trans
        (Prod.mk_inj.trans ⟨fun h => ⟨1, h⟩, fun ⟨_, h⟩ => h⟩)⟩
  · rintro b b' ⟨u, hu⟩ ⟨u', hu'⟩ h
    obtain rfl : u = u' := h
    obtain ⟨L, hL₁⟩ := hL b u hu
    obtain ⟨L', hL₂⟩ := hL b' u hu'
    refine ⟨L.trans L'.symm, fun y => (hL₁ y).trans (.trans ?_ (hL₂ _).symm)⟩
    rw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]

end ComplementaryLemmas.ComplexBundle
