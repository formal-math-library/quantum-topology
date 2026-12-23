/-
Lemmas only: a middle class of a winding triple is a hook of the signed knot complex.
-/
import Canon.Lemmas.FloerApplications.LensSpace.Integral.Proofs.ClassComplex
import Canon.Lemmas.FloerApplications.LensSpace.Integral.Proofs.SelectedMaps
import Canon.Lemmas.FloerApplications.LensSpace.Integral.Proofs.SignedKnotHooks
import Canon.Lemmas.FloerApplications.LensSpace.Integral.Proofs.WindingTriangular
import Canon.Lemmas.FloerApplications.LensSpace.Integral.SignedHookGlue

/-!
# A middle class and a hook, with signs

Let a regular family over good paths of a winding triple have one triangle beside each generator.
Then the two signed maps of the selected triangles glue on a middle class `t` to an isomorphism
over the integers with the hook of `t` of the signed knot complex, read between its places
(Ozsváth and Szabó, Theorem 4.4, with signs).

## Main results

* `FarFloer.LensSpace.isLevel_coreGrading`: the levels of the knot's diagram.
* `FarFloer.LensSpace.exists_class_equiv_hook`: the isomorphism.
-/

open Set Function Finsupp HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Surgery
open FarFloer.Signs FarFloer.ContactIndependence
open scoped Manifold ContDiff Real ENNReal

noncomputable section

namespace FarFloer.LensSpace

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} (F : WindingFrame S d) {a b : ℕ} {Hb H : Fin d → ℝ → ℝ}
  (hW : IsWindingData (F.band F.μ) F.lower F.core F.longFamily (F.level F.μ) F.μ F.s₀
    (fun _ => id) F.map Hb H)

include hW in
/-- **The levels of the knot's diagram** are those of the cores' lifts. -/
theorem isLevel_coreGrading :
    ((F.tripleW a b).pair 0 2 (by decide)).IsLevel {F.zPoint}
      (fun v => F.coreGrading Hb v.1) := by
  intro x y φ c n hw hz
  have := WindingFrame.level_coreGrading (a := a) (b := b) hW x y φ c _ (hw ⟨0, one_pos⟩)
    (hz _ (Finset.mem_singleton_self _))
  rw [Int.cast_id]
  exact this.symm.trans (Finset.sum_singleton (fun p => n p - c) F.zPoint).symm

variable (Δ : MultiAnalyticData (F.tripleW a b)) (hz : F.zPoint ∈ Δ.marked)
  [Fact ((1 : ℝ≥0∞) ≤ 4)] (hadm : ((F.tripleZ a b).pair 0 1 (by decide)).IsAdmissible)
  {J : Fin 3 → Fin 3 → (F.tripleW a b).PathOn}
  (hJ : ∀ i j (h : i < j), Δ.IsGoodPath 4 i j h.ne (J i j))
  (hJz : ∀ i j (h : i < j), (F.zData Δ hz).IsGoodPath 4 i j h.ne (J i j))
  {K : EndomorphismFamily 𝓘(ℝ, Fin (F.tripleW a b).d → ℂ)
    (SymmetricProductSpace (F.tripleW a b).Surface (F.tripleW a b).d)}
  (hK : Δ.IsRegularFamily 4 J 0 1 2 K)
  {oab : CoherentOrientation {P : (F.tripleW a b).PathOn |
      (Δ.pairData 0 1 (show (0 : Fin 3) ≠ 1 by decide)).IsPath P}
    (torus (range ∘ (F.tripleW a b).curve 0)) (torus (range ∘ (F.tripleW a b).curve 1))}
  {obc : CoherentOrientation {P : (F.tripleW a b).PathOn |
      (Δ.pairData 1 2 (show (1 : Fin 3) ≠ 2 by decide)).IsPath P}
    (torus (range ∘ (F.tripleW a b).curve 1)) (torus (range ∘ (F.tripleW a b).curve 2))}
  {oac : CoherentOrientation {P : (F.tripleW a b).PathOn |
      (Δ.pairData 0 2 (show (0 : Fin 3) ≠ 2 by decide)).IsPath P}
    (torus (range ∘ (F.tripleW a b).curve 0)) (torus (range ∘ (F.tripleW a b).curve 2))}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin (F.tripleW a b).d → ℂ)
    (SymmetricProductSpace (F.tripleW a b).Surface (F.tripleW a b).d))}
  {G : Set ((F.tripleW a b).Generator 0 1)}
  (o : TriangleOrientation oab obc oac (J 0 1) (J 1 2) (J 0 2) 𝒦 G) (hKmem : K ∈ 𝒦)

include hW hz hadm hJ hJz hK o hKmem in
/-- **A middle class is a hook, with signs.** -/
theorem exists_class_equiv_hook (hends : HasSignedEnds)
    (hcycW : blockedDifferential (D := (F.tripleW a b).pair 1 2 (by decide)) ∅ obc (J 1 2)
      (single (F.thetaGenerator a b) 1) = 0)
    (hcycZ : blockedDifferential (D := (F.tripleZ a b).pair 1 2 (by decide)) ∅ obc (J 1 2)
      (single (F.thetaGenerator a b) 1) = 0)
    {M : (F.tripleW a b).Generator 0 2 → ℤ}
    (hM : ∀ (x y : (F.tripleW a b).Generator 0 2) (φ : (F.tripleW a b).DiscClass x y) (μ n : ℤ),
      IsMaslovIndex (range ∘ (F.tripleW a b).curve 0) (range ∘ (F.tripleW a b).curve 2) φ μ →
        IsClassMultiplicity (range ∘ (F.tripleW a b).curve 0) (range ∘ (F.tripleW a b).curve 2)
          F.wPoint φ n → μ - 2 * n = M x - M y)
    (hnull : ∀ f : S → ℤ, IsPeriodicDomain univ (circleSet F.lower)
      (circleSet (F.winding a b)) (range (F.tripleZ a b).w) f →
        ∀ q ∉ circleSet F.lower ∪ circleSet (F.winding a b), f q = 0)
    (hone : ∀ (r : ℝ) (hr : |r| ≤ 1 / 4) (hr0 : r ≠ 0) (σ : Fin d → Circle) (k : ℕ),
      IsCrossingTuple (range ∘ F.lower) F.core σ → k ≤ a + b →
      ((r = -(1 / 4) ∧ a ≤ k) ∨ (r = 1 / 4 ∧ k ≤ a)) →
      ∀ (x : (F.tripleAt a b hr hr0).Generator 0 1) (y : (F.tripleAt a b hr hr0).Generator 1 2)
        (v : (F.tripleAt a b hr hr0).Generator 0 2),
        x.1 = SymmetricProductSpace.mk (fun j =>
          F.winding a b j (windingTuple (fun _ => id) F.μ (1 / 2) (1 / 4) a b F.s₀ σ k j)) →
        y.1 = F.theta a b → v.1 = SymmetricProductSpace.mk (fun j => F.core j (σ j)) →
        (trianglesVanishingAt (F.tripleAt a b hr hr0) 0 1 2 K x.1 y.1 v.1
          (F.diagTestPoints a b σ k hr hr0)).ncard = 1)
    {Q K' : Set S} {circ : S → Fin d} {lo hi : S → ℝ}
    {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S}
    (hfar : HS.IsFarData F.lower F.core Q K' circ lo hi ch q) (hHK : Disjoint F.halfBands K')
    (hwQ : F.band F.μ (F.s₀, -(3 / 4)) ∈ Q) (hzQ : F.band F.μ (F.s₀, 3 / 4) ∈ Q)
    (hfadm : IsAdmissibleDiagram univ F.lower F.core {F.band F.μ (F.s₀, -(3 / 4))} ∧
      IsAdmissibleDiagram univ F.lower F.core {F.band F.μ (F.s₀, 3 / 4)})
    {L : Type*} {lab : (F.tripleW a b).Generator 0 1 → L} {l : L}
    (hlab : ∀ x y : (F.tripleW a b).Generator 0 1,
      Nonempty (WhitneyClass (torus (range ∘ F.lower)) (torus (range ∘ F.winding a b)) x.1 y.1) →
        lab y = lab x)
    {t : ℤ} (E : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)) ≃
      {x // lab x ∈ ({l} : Set L)})
    (hE : ∀ v, ∃ (σ : Fin d → Circle) (k : ℕ), IsCrossingTuple (range ∘ F.lower) F.core σ ∧
      v.1 = SymmetricProductSpace.mk (fun j => F.core j (σ j)) ∧ k ≤ a + b ∧
      t = (k : ℤ) - a - baseTurns F.s₀ F.μ Hb σ ∧
      (E v).1.1 = SymmetricProductSpace.mk fun j => F.winding a b j
        (windingTuple (fun _ => id) F.μ (1 / 2) (1 / 4) a b F.s₀ σ k j))
    (δ : ({x // lab x ∈ ({l} : Set L)} →₀ ℤ) →ₗ[ℤ] ({x // lab x ∈ ({l} : Set L)} →₀ ℤ))
    (hδ : ∀ x y : {x // lab x ∈ ({l} : Set L)}, δ (single x 1) y =
      blockedDifferential (D := (F.tripleW a b).pair 0 1 (by decide)) ∅ oab (J 0 1)
        (single x.1 1) y.1)
    (Hk : ((F.tripleW a b).Generator 0 2 →₀ ℤ) →ₗ[ℤ] ((F.tripleW a b).Generator 0 2 →₀ ℤ))
    (hHk : ∀ v w, Hk (single v 1) w =
      signedKnotEntry (D := (F.tripleW a b).pair 0 2 (by decide)) oac (J 0 2)
        (v, min 0 (t - F.coreGrading Hb v.1)) (w, min 0 (t - F.coreGrading Hb w.1))) :
    ∃ E' : ({x // lab x ∈ ({l} : Set L)} →₀ ℤ) ≃ₗ[ℤ] ((F.tripleW a b).Generator 0 2 →₀ ℤ),
      ∀ u, E' (δ u) = Hk (E' u) := by
  classical
  obtain ⟨Pw, Pz, hcw, hcz, hwne, hzne, hagree, hw1, hz1⟩ := exists_selectedMaps F Δ hz hadm hJ
    hJz hK hW o hKmem hends hcycW hcycZ t
  obtain ⟨-, T, -, hfam⟩ := id hK
  set D02 := (F.tripleW a b).pair 0 2 (by decide)
  have : Subsingleton (Fin D02.k) := inferInstanceAs (Subsingleton (Fin 1))
  have : Finite ((F.tripleW a b).Generator 0 2) := D02.finite_generator
  have hzoff : F.zPoint ∉ ⋃ k, range (D02.lower k) ∪ range (D02.upper k) := fun h => by
    obtain ⟨k, hk | hk⟩ := mem_iUnion.1 h
    · exact F.notMem_lower (by norm_num) (mem_iUnion.2 ⟨k, hk⟩)
    · exact F.notMem_core (by norm_num) (by norm_num) (mem_iUnion.2 ⟨k, hk⟩)
  set A : (F.tripleW a b).Generator 0 2 → ℤ := fun v => F.coreGrading Hb v.1
  set D := signedKnotDifferential (D := D02) oac (J 0 2) ℤ with hDdef
  have hDapp : ∀ p q, D (single p 1) q = signedKnotEntry (D := D02) oac (J 0 2) p q := fun p q =>
    (signedKnotDifferential_single_apply (D := D02) oac (J 0 2) ⟨0, one_pos⟩ hM ℤ p q).trans
      Int.cast_id
  -- the lines of the column and of the row
  have hline : ∀ (pos : (F.tripleW a b).Generator 0 2 → (F.tripleW a b).Generator 0 2 × ℤ)
      (dH : ((F.tripleW a b).Generator 0 2 →₀ ℤ) →ₗ[ℤ] ((F.tripleW a b).Generator 0 2 →₀ ℤ)),
      (∀ x y, D (single (pos x) 1) (pos y) = dH (single x 1) y) →
      ∀ (v : (F.tripleW a b).Generator 0 2 →₀ ℤ) g, D (mapDomain pos v) (pos g) = dH v g := by
    intro pos dH h v g
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add u w hu hw => simp only [mapDomain_add, map_add, Finsupp.add_apply, hu, hw]
    | single x c =>
      rw [mapDomain_single, ← smul_single_one x c, ← smul_single_one (pos x) c, map_smul,
        map_smul, Finsupp.smul_apply, Finsupp.smul_apply, h]
  have hcol : ∀ v g, D (mapDomain (fun y => (y, (0 : ℤ))) v) (g, 0) =
      blockedDifferential (D := D02) ∅ oac (J 0 2) v g :=
    hline _ _ fun x y => (hDapp _ _).trans (signedKnotEntry_column (D := D02) oac (J 0 2) 0)
  have hrow : ∀ v g, D (mapDomain (fun y => (y, t - A y)) v) (g, t - A g) =
      blockedDifferential (D := (F.tripleZ a b).pair 0 2 (by decide)) ∅ oac (J 0 2) v g :=
    hline _ _ fun x y => by
      rw [hDapp, signedKnotEntry_row (D := D02) oac (J 0 2) hzoff ⟨0, one_pos⟩
        (isLevel_coreGrading F hW) t]
      refine Eq.trans ?_ (blockedDifferential_single_apply
        (D := (F.tripleZ a b).pair 0 2 (by decide)) oac (J 0 2) x y).symm
      exact congrArg (oac.signedCount (J 0 2) x y) (funext fun φ => propext (and_congr_right'
        ⟨fun h => ⟨h, fun p hp => absurd hp (Finset.notMem_empty p)⟩, fun h => h.1⟩))
  -- the class inside the surgery's complex
  let ι := lmapDomain ℤ ℤ
    (Subtype.val : {x // lab x ∈ ({l} : Set L)} → (F.tripleW a b).Generator 0 1)
  have hι : ∀ x, ι (single x 1) = single x.1 1 := fun x => by simp [ι, mapDomain_single]
  have hιδ : ∀ x, ι (δ (single x 1)) =
      blockedDifferential (D := (F.tripleW a b).pair 0 1 (by decide)) ∅ oab (J 0 1)
        (single x.1 1) := fun x => by
    refine Finsupp.ext fun y => ?_
    by_cases hy : lab y ∈ ({l} : Set L)
    · exact (mapDomain_apply Subtype.val_injective _
        (⟨y, hy⟩ : {x // lab x ∈ ({l} : Set L)})).trans (hδ x ⟨y, hy⟩)
    · refine (mapDomain_of_notMem_range _ _
        (by rintro ⟨⟨z, hz⟩, rfl⟩; exact hy hz)).trans ?_
      symm
      by_contra hne
      exact hy ((eq_of_blockedDifferential_ne_zero
        (D := (F.tripleW a b).pair 0 1 (by decide)) oab lab hlab hne).trans x.2)
  refine exists_equiv_hook_of_twoMaps (D := D) (A := A) (s := t) (δ := δ) E.symm Hk
    (fun x y => (hHk x y).trans (hDapp _ _).symm) (Pw ∘ₗ ι) (Pz ∘ₗ ι) (fun p q hne => ?_)
    (fun x g hne => ?_) (fun x g hne => ?_) (fun x g hg => ?_) (fun x => ?_)
    (Rel := fun x y => F.JoinsBelow Hb a b t (E.symm x) (E.symm y) ∨
      F.JoinsAbove Hb a b t (E.symm x) (E.symm y))
    (fun x y hxy hne => joins_of_nonempty_selected E hE Δ hfam hW hxy ?_)
    (not_transGen_joins E hfar hHK hwQ hzQ hfadm) (fun x g _ => ?_) fun x g _ => ?_
  · exact filtered_of_signedKnotDifferential_ne_zero (D := D02) oac ⟨0, one_pos⟩ hM ℤ
      (Δ.pairData 0 2 (show (0 : Fin 3) ≠ 2 by decide)) (hJ 0 2 (by decide)).path hzoff
      (isLevel_coreGrading F hW) hne
  · rw [LinearMap.comp_apply, hι] at hne
    exact (hwne _ _ hne).1
  · rw [LinearMap.comp_apply, hι] at hne
    exact (hzne _ _ hne).1
  · simp only [LinearMap.comp_apply, hι]
    exact hagree _ _ hg
  · have h := natCard_selected_diag E hE Δ hfam hW hz hnull hone x
    simp only [LinearMap.comp_apply, hι, A]
    by_cases hA : F.coreGrading Hb (E.symm x).1 ≤ t
    · simp only [hA, ↓reduceIte] at h ⊢
      exact (iff_of_eq (congrArg IsUnit (if_pos hA))).2 (hw1 _ _ h)
    · simp only [hA, ↓reduceIte] at h ⊢
      exact (iff_of_eq (congrArg IsUnit (if_neg hA))).2 (hz1 _ _ h)
  · simp only [LinearMap.comp_apply, hι, A] at hne
    by_cases hA : F.coreGrading Hb (E.symm y).1 ≤ t
    · simp only [hA, ↓reduceIte] at hne ⊢
      exact (hwne _ _ fun h0 => hne ((if_pos hA).trans h0)).2
    · simp only [hA, ↓reduceIte] at hne ⊢
      exact (hzne _ _ fun h0 => hne ((if_neg hA).trans h0)).2
  · simp only [LinearMap.comp_apply, hι, hιδ]
    exact (hcol _ g).trans (DFunLike.congr_fun (LinearMap.congr_fun hcw (single x.1 1)) g)
  · simp only [LinearMap.comp_apply, hι, hιδ]
    refine (hrow _ g).trans ((DFunLike.congr_fun (LinearMap.congr_fun hcz (single x.1 1)) g).trans
      ?_)
    exact DFunLike.congr_fun (congrArg Pz (LinearMap.congr_fun
      (blockedDifferential_tripleZ_eq F a b oab (J 0 1)) (single x.1 1))) g

end FarFloer.LensSpace

end
