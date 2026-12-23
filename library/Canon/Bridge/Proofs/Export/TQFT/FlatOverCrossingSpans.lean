/-
Crossing spans of a splitting for links that are flat only over the collars of the curves.
-/
import Canon.Bridge.Proofs.Export.TQFT.CollarLinks
import Canon.Bridge.Proofs.Export.TQFT.CrossingSpans
import Canon.Bridge.Proofs.Export.TQFT.RelativeResolution

/-!
# Inadmissible regions for links flat over the collars

A link of the thickened Heegaard surface without double points in its shadow over the curves of a
pants decomposition and crossing them transversally has, when the crossing numbers round one pair
of pants are inadmissible, a vector in the span of the systems of curves with fewer crossings and
the same signs.

## Main results

* `Export.mem_span_of_not_admissible_of_bands`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Export

open Canon Skein.OtherBridge

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F] [CompactSpace F] [ConnectedSpace F]
  {g : ℕ} {k : ℕ} (P : Knot.Link (𝓡 2) F k) (S : _root_.Surface.ClosedOriented F g)
  (s : WRT.HeegaardSplitting S.orientation g) {K : Type*} [Field K] {A : Kˣ}

/-- **An inadmissible pair of pants reduces the crossing numbers**, for a link given by bands
whose shadow has no double point over the curves. -/
theorem mem_span_of_not_admissible_of_bands (hk : 1 < k)
    (hP : _root_.Surface.IsPantsDecomposition (Set.range fun e => Set.range (P e)))
    (D : Fin k → Set SphereThree)
    (hD : ∀ e, Manifold3.IsProperDisc
      (X := ((s.upper : Set SphereThree)ᶜ : Set SphereThree)) (Subtype.val ⁻¹' D e))
    (hDH : ∀ e, D e ⊆ (s.upper : Set SphereThree)ᶜ)
    (hDP : ∀ e, D e ∩ ((s.lower : Set SphereThree) ∪ s.upper)ᶜ =
      (fun x => s.bicollar (x, 0)) '' Set.range (P e))
    {N : ℕ} (hN : Odd N) (hN3 : 3 ≤ N) (hA : IsPrimitiveRoot (A : K) N)
    (β : Fin k → Circle × ℝ → F) (hβ : ∀ e, Topology.IsOpenEmbedding (β e))
    (hβP : ∀ e t, β e (Circle.exp t, 0) = P e t)
    (hβd : Pairwise fun e e' => Disjoint (Set.range (β e)) (Set.range (β e')))
    (U : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ))
    {n : ℕ} {b : Fin n → ℝ × ℝ → F × ℝ} (hb : Skein.IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ)) b)
    (hU : (U : Set (F × ℝ)) = Skein.bandSet b)
    (hflat : ∀ i j t t', (b i (t, 0)).1 ∈ ⋃ e, Set.range (P e) →
      (b i (t, 0)).1 = (b j (t', 0)).1 → i = j ∧ ∃ z : ℤ, t' = t + z)
    (htrans : ∀ i e a c, (b i (a, 0)).1 = P e c → LinearIndependent ℝ
      ![(mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun t => (b i (t, 0)).1) a (1 : ℝ) : EuclideanSpace ℝ (Fin 2)),
        mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (P e) c (1 : ℝ)])
    (m : Fin k → ℕ)
    (hmL : ∀ e, m e = ((⋃ i, Set.range fun t => (b i (t, 0)).1) ∩ Set.range (P e)).ncard)
    (hm : ∀ e, Even (m e) ∧ m e ≤ N - 2)
    (q : Fin 3 → Fin k × Bool) (hq : Function.Injective q)
    (hqs : ∀ l, connectedComponentIn P.carrierᶜ (β (q l).1 (1, bif (q l).2 then 1 else -1)) =
      connectedComponentIn P.carrierᶜ (β (q 0).1 (1, bif (q 0).2 then 1 else -1)))
    (hadm : ¬ TuraevViro.Admissible N (m (q 0).1) (m (q 1).1) (m (q 2).1)) :
    WRT.skeinOperator s K A
        (Skein.SkeinModule.mk (Skein.thickenedOrientation S.orientation) K A U)
        (WRT.BHMVSpace.ofLink s K A ∅) ∈
      Submodule.span K {v : WRT.BHMVSpace s K A |
        ∃ (n' : ℕ) (C' : Knot.Link (𝓡 2) F n'),
          (∀ i e a c, C' i a = P e c → LinearIndependent ℝ
            ![(mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (C' i) a (1 : ℝ) : EuclideanSpace ℝ (Fin 2)),
              mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (P e) c (1 : ℝ)]) ∧
          collarSign s C' = linkCollarSign s (L := U) ⟨hb, hU⟩ ∧
          (fun e => (C'.carrier ∩ Set.range (P e)).ncard) < m ∧
          WRT.skeinOperator s K A (Skein.curveClass S.orientation K A C'.carrier)
            (WRT.BHMVSpace.ofLink s K A ∅) = v} := by
  obtain ⟨e, c, hc, Θ, hec, hΘ⟩ := exists_collar_operator_ofLink s K A
  obtain ⟨h, hPd⟩ := isPantsDecomposition_linkDiagram S.orientation.toOther P hP
  choose d hd using fun i => exists_isMeridianDisc_of_isProperDisc s e hec hc (componentCurve P i)
    (D i) (hD i) (hDH i) ((hDP i).trans (by rw [range_componentCurve]))
  obtain ⟨L, hcls, η, hη⟩ := exists_thickeningClass_of_bands hb U hU
  have hfst : ∀ i t, (L.curve i t).1 = (b (η i) (t, 0)).1 := fun i t => congrArg Prod.fst (hη i t)
  have hsup : (linkDiagram P h).support = P.carrier :=
    iUnion_congr fun i => range_componentCurve P i
  have hshadow : L.shadow = ⋃ i, Set.range fun t => (b i (t, 0)).1 := by
    ext x
    simp only [Canon.FramedLink.mem_shadow, mem_iUnion, mem_range, hfst]
    exact ⟨fun ⟨i, t, ht⟩ => ⟨η i, t, ht⟩,
      fun ⟨i, t, ht⟩ => ⟨η.symm i, t, by rwa [η.apply_symm_apply]⟩⟩
  have hnum : crossingNumbers (linkDiagram P h) L = m := funext fun i => by
    show (L.shadow ∩ (componentCurve P i).range).ncard = m i
    rw [hshadow]
    exact (congrArg (fun X => ((⋃ j, Set.range fun t => (b j (t, 0)).1) ∩ X).ncard)
      (range_componentCurve P i)).trans (hmL i).symm
  have htr : ∀ j, L.IsShadowTransverse ((linkDiagram P h).component j) := by
    intro j i a t hat
    have hli : LinearIndependent ℝ (M := EuclideanSpace ℝ (Fin 2))
        ![(mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun u => (b (η i) (u, 0)).1) a (1 : ℝ) :
            EuclideanSpace ℝ (Fin 2)),
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (P j) (2 * Real.pi * t) (1 : ℝ) : EuclideanSpace ℝ (Fin 2))] :=
      htrans (η i) j a (2 * Real.pi * t) ((hfst i a).symm.trans hat)
    show LinearIndependent ℝ
      ![(L.shadowVelocity (𝓡 2) Prod.fst i a : EuclideanSpace ℝ (Fin 2)),
        (componentCurve P j).velocity t]
    have hw : ((componentCurve P j).velocity t : EuclideanSpace ℝ (Fin 2)) =
        (2 * Real.pi) • (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (P j) (2 * Real.pi * t) (1 : ℝ) :
          EuclideanSpace ℝ (Fin 2)) := velocity_componentCurve P j t
    have hv : (L.shadowVelocity (𝓡 2) Prod.fst i a : EuclideanSpace ℝ (Fin 2)) =
        mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun u => (b (η i) (u, 0)).1) a (1 : ℝ) := by
      show (curveVelocity (𝓡 2) (fun u => (L.curve i u).1) a : EuclideanSpace ℝ (Fin 2)) = _
      rw [show (fun u => (L.curve i u).1) = fun u => (b (η i) (u, 0)).1 from funext (hfst i)]
      rfl
    rw [hv, hw]
    refine (LinearIndependent.pair_iff (R := ℝ) (M := EuclideanSpace ℝ (Fin 2))).2
      fun x y hxy => ?_
    let v : EuclideanSpace ℝ (Fin 2) :=
      mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (P j) (2 * Real.pi * t) (1 : ℝ)
    have hv2 : y • (2 * Real.pi) • v = (y * (2 * Real.pi)) • v := smul_smul y (2 * Real.pi) v
    obtain ⟨h1, h2⟩ :=
      (LinearIndependent.pair_iff (R := ℝ) (M := EuclideanSpace ℝ (Fin 2))).1 hli x _
        ((congrArg (fun w : EuclideanSpace ℝ (Fin 2) => _ + w) hv2).symm.trans hxy)
    exact ⟨h1, (mul_eq_zero.1 h2).resolve_right Real.two_pi_pos.ne'⟩
  have hinj : InjOn Prod.fst (L.image ∩ Prod.fst ⁻¹' (linkDiagram P h).support) := by
    rintro y ⟨hy, hyP⟩ z ⟨hz, -⟩ hyz
    obtain ⟨i, a, rfl⟩ := Canon.FramedLink.mem_image_iff.1 hy
    obtain ⟨j, a', rfl⟩ := Canon.FramedLink.mem_image_iff.1 hz
    rw [mem_preimage, hsup, hfst] at hyP
    obtain ⟨hij, z', rfl⟩ := hflat (η i) (η j) a a' hyP (by rw [← hfst, ← hfst, hyz])
    obtain rfl := η.injective hij
    simpa using ((L.periodic_curve i).int_mul z' a).symm
  obtain ⟨b₀, hb₀, hbd⟩ := (linkDiagram P h).exists_bands S.orientation.toOther
  have hcore : ∀ i, (range fun z => β i (z, 0)) = ((linkDiagram P h).component i).range := by
    intro i
    refine Eq.trans ?_ (range_componentCurve P i).symm
    ext y
    exact ⟨fun ⟨z, hz⟩ => ⟨Complex.arg (z : ℂ), by rw [← hβP, Circle.exp_arg]; exact hz⟩,
      fun ⟨t, ht⟩ => ⟨Circle.exp t, (hβP i t).trans ht⟩⟩
  choose τ hτ using fun i => exists_sideRegion_eq_collarSide hb₀ hbd hβ hβd hcore i
  have key := Submodule.mem_map_of_mem (f := Θ)
    (collarVector_mk_mem_crossingSpan_lt hc hPd hk hd hN hN3 hA hb₀ hbd htr hinj
      (fun i => by rw [hnum]; exact hm i) (q := fun l => ((q l).1, τ (q l).1 (q l).2))
      (fun l l' hl => hq (Prod.ext_iff.2 ⟨(Prod.ext_iff.1 hl).1, by
        have h1 := (Prod.ext_iff.1 hl).1
        have h2 := (Prod.ext_iff.1 hl).2
        simp only at h1 h2
        rw [h1] at h2
        exact (τ _).injective h2⟩))
      (fun l => by
        refine (hτ _ _).trans (Eq.trans ?_ (hτ _ _).symm)
        rw [hsup]
        exact hqs l)
      (fun hadm' => hadm (by
        rw [hnum] at hadm'
        dsimp only at hadm'
        obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, he, hs⟩ := hadm'
        exact ⟨by omega, by omega, by omega, b1, b2, b3, he, by omega⟩)))
  rw [← hΘ L U hcls, hnum] at key
  exact map_crossingSpan_le s P hc Θ
    (fun L' hL' => (by
      obtain ⟨W, hWc, hW⟩ := exists_mk_eq_curveClass_shadow S.orientation K A hL'
      rw [hW, hΘ L' W hWc]))
    h (fun C' L' η' hη' hσ => funext fun f => by
      rw [collarSign_eq_windingSign s e hc.contMDiff.continuous hec C' η' hη' f,
        linkCollarSign_eq_windingSign s e hc.contMDiff.continuous hec ⟨hb, hU⟩ η hη f]
      exact windingSign_eq_of_collarSigns_eq s e hc hσ f)
    (· < m) key

end Export

end
