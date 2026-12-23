/-
Isotopies of a disc times a torus lift to periodic isotopies.
-/
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Isotopic
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Strip
import Canon.Lemmas.PL.SelectionInverse
import Canon.StatementNotions.PLFields
import Mathlib.Topology.Homotopy.Lifting

/-!
# Isotopies of a disc times a torus

Let `q` be the universal covering of a compact piecewise-linear manifold by a disc times a Euclidean
space, with the lattice as group of the covering.  If a periodic homeomorphism lifts one of the
manifold that is isotopic to the identity, it is isotopic to the identity as a periodic map.

## Main results

* `KirbySiebenmann.isIsotopic_of_isIsotopicToId`.
-/

open Set Topology PLBlob unitInterval

noncomputable section

namespace KirbySiebenmann

variable {ι : Type*} [Fintype ι] {S : Set ι} {k : ℕ} {M : Manifold k} {q : strip S → M}

omit [Fintype ι] in
/-- The strip is convex. -/
theorem convex_strip (S : Set ι) : Convex ℝ (strip S) := fun _ hx _ hy _ _ ha hb hab i hi =>
  convex_Icc (0 : ℝ) 1 (hx i hi) (hy i hi) ha hb hab

/-- Lifts of piecewise-linear maps are piecewise linear. -/
theorem isAffineSelectionAt_lift (hq : IsCoveringMap q) (hPL : IsPL q) {X V : Type*}
    [TopologicalSpace X] [AddCommGroup V] [Module ℝ V] {κ : X → V} {g : X → strip S} {x : X}
    (hg : PL.IsAffineSelectionAt κ (fun y => (q (g y) : Fin M.ambientDim → ℝ)) x)
    (hc : ContinuousAt g x) : PL.IsAffineSelectionAt κ (fun y => (g y : ι → ℝ)) x := by
  obtain ⟨e, he, hqe⟩ := hq.isLocalHomeomorph (g x)
  refine PL.IsAffineSelectionAt.comp (f' := g) (κ := fun y => (q y : Fin M.ambientDim → ℝ))
    (((isPL_iff.1 hPL).2 (g x)).inverse (κ := Unit) (C := fun _ => strip S)
      (fun _ => convex_strip S) (iUnion_const _).symm (e.open_source.mem_nhds he)
      (continuous_subtype_val.comp hPL.continuous).continuousOn fun y hy z hz h =>
        e.injOn hy hz ?_) hg hc
  rw [← hqe]
  exact Subtype.ext h

/-- The **universal covering** of a manifold by a disc times a Euclidean space, with the lattice as
its group. -/
structure IsTorusCovering (q : strip S → M) : Prop where
  isCoveringMap : IsCoveringMap q
  surjective : Function.Surjective q
  isPL : IsPL q
  apply_eq_iff (x y : strip S) : q x = q y ↔
    ∃ v : ι → ℤ, (∀ i ∉ S, v i = 0) ∧ (y : ι → ℝ) = x + fun i => (v i : ℝ)
  mem_rim_iff (x : strip S) : q x ∈ M.rim ↔ ∃ i ∉ S, (x : ι → ℝ) i ∉ Ioo (0 : ℝ) 1

omit [Fintype ι] in
/-- The translations along the torus preserve the strip. -/
theorem add_mem_strip {x : ι → ℝ} (hx : x ∈ strip S) {v : ι → ℤ} (hv : ∀ i ∉ S, v i = 0) :
    (x + fun i => (v i : ℝ)) ∈ strip S := fun i hi => by simpa [hv i hi] using hx i hi

/-- **Lifted isotopies.**  If a periodic homeomorphism lifts a homeomorphism of the manifold that is
isotopic to the identity, it is isotopic to the identity. -/
theorem isIsotopic_of_isIsotopicToId (hq : IsTorusCovering q)
    {f : (ι → ℝ) ≃ₜ (ι → ℝ)} (hf : f ∈ torusGroup S) {e : M.Homeo M}
    (he : ∀ x : strip S, e (q x) = q ⟨f x, apply_mem_strip hf x.2⟩) (hi : IsIsotopicToId e) :
    IsIsotopic S 1 f := by
  obtain ⟨H, hH, h0, h1, hb⟩ := hi
  let j (p : I × strip S) : (M.carrier ×ˢ Icc (0 : ℝ) 1 : Set _) :=
    ⟨((q p.2 : Fin M.ambientDim → ℝ), (p.1 : ℝ)), (q p.2).2, p.1.2⟩
  have hqc := hq.isPL.continuous
  have hj : Continuous j := by fun_prop
  let K : C(I × strip S, M) := ⟨fun p => H p.1 (q p.2), hH.continuous.comp hj⟩
  have hK (x : strip S) : K (0, x) = q x := h0 (q x)
  let L : C(I × strip S, strip S) := hq.isCoveringMap.liftHomotopy K (.id _) hK
  have hL (t : I) (x : strip S) : q (L (t, x)) = H t (q x) :=
    congrFun (hq.isCoveringMap.liftHomotopy_lifts K (.id _) hK) (t, x)
  have hL0 (x : strip S) : L (0, x) = x := hq.isCoveringMap.liftHomotopy_zero K (.id _) hK x
  have hLb (t : I) : FixesBoundary fun x => L (t, x) := fun x hx => by
    refine (hq.isCoveringMap.const_of_comp (g := fun t => L (t, x)) (by fun_prop) (fun s s' => ?_) t
      0).trans (hL0 x)
    rw [hL, hL, hb s _ ((hq.mem_rim_iff x).2 hx), hb s' _ ((hq.mem_rim_iff x).2 hx)]
  have hLv (t : I) (x : strip S) {v : ι → ℤ} (hv : ∀ i ∉ S, v i = 0) :
      L (t, ⟨_, add_mem_strip x.2 hv⟩) = ⟨_, add_mem_strip (L (t, x)).2 hv⟩ := by
    refine congrFun (hq.isCoveringMap.eq_of_comp_eq
      (g₁ := fun t => L (t, ⟨_, add_mem_strip x.2 hv⟩))
      (g₂ := fun t => ⟨_, add_mem_strip (L (t, x)).2 hv⟩) (by fun_prop) (by fun_prop)
      (funext fun t => ?_) 0 ?_) t
    · have h1 (y : strip S) : q ⟨_, add_mem_strip y.2 hv⟩ = q y :=
        ((hq.apply_eq_iff y _).2 ⟨v, hv, rfl⟩).symm
      simp only [Function.comp_apply, hL, h1]
    · simp only [hL0]
  have hbij (t : I) : Function.Bijective fun x => L (t, x) := by
    refine ⟨fun x y h => ?_, fun z => ?_⟩
    · have h' : q x = q y := EquivLike.injective (H t) (by rw [← hL, ← hL]; exact congrArg q h)
      obtain ⟨v, hv, hy⟩ := (hq.apply_eq_iff x y).1 h'
      obtain rfl : y = ⟨_, add_mem_strip x.2 hv⟩ := Subtype.ext hy
      have h2 := congrArg Subtype.val (h.trans (hLv t x hv))
      have h3 : (fun i => (v i : ℝ)) = 0 := by simpa using h2
      exact Subtype.ext (by simp [h3])
    · obtain ⟨m, hm⟩ := EquivLike.surjective (H t) (q z)
      obtain ⟨x, rfl⟩ := hq.surjective m
      obtain ⟨v, hv, hz⟩ := (hq.apply_eq_iff (L (t, x)) z).1 ((hL t x).trans hm)
      exact ⟨_, (hLv t x hv).trans (Subtype.ext hz.symm)⟩
  have hloc (t : I) : IsLocalHomeomorph fun x => L (t, x) := by
    refine IsLocalHomeomorph.of_comp (g := q) ?_ hq.isCoveringMap.isLocalHomeomorph (by fun_prop)
    have h : q ∘ (fun x => L (t, x)) = H t ∘ q := funext fun x => hL t x
    rw [h]
    exact (H t).toHomeomorph.isLocalHomeomorph.comp hq.isCoveringMap.isLocalHomeomorph
  let E (t : I) : strip S ≃ₜ strip S := (Equiv.ofBijective _ (hbij t)).toHomeomorphOfContinuousOpen
    (hloc t).continuous (hloc t).isOpenMap
  have hE (t : I) (x : strip S) : E t x = L (t, x) := rfl
  have hEb (t : I) : FixesBoundary (E t) := hLb t
  obtain ⟨w, hw0, hfw⟩ : ∃ w : ι → ℝ, (S ≠ univ → w = 0) ∧
      ∀ x : strip S, f x = (L (1, x) : ι → ℝ) + w := by
    have h2 : PreconnectedSpace (strip S) :=
      isPreconnected_iff_preconnectedSpace.1 (convex_strip S).isPreconnected
    have h3 (x : strip S) : q (L (1, x)) = q ⟨f x, apply_mem_strip hf x.2⟩ :=
      (hL 1 x).trans ((h1 _).trans (he x))
    let a : strip S := ⟨0, fun i _ => by simp⟩
    obtain ⟨v, hv, ha⟩ := (hq.apply_eq_iff _ _).1 (h3 a)
    refine ⟨fun i => v i, fun hS => ?_, fun x => congrArg Subtype.val (congrFun
      (hq.isCoveringMap.eq_of_comp_eq (g₁ := fun x : strip S => ⟨f x, apply_mem_strip hf x.2⟩)
        (g₂ := fun x => ⟨_, add_mem_strip (L (1, x)).2 hv⟩) (by fun_prop) (by fun_prop)
        (funext fun x => (h3 x).symm.trans ((hq.apply_eq_iff _ _).2 ⟨v, hv, rfl⟩)) a
        (Subtype.ext ha)) x)⟩
    obtain ⟨i, hi⟩ := (ne_univ_iff_exists_notMem S).1 hS
    have h4 : (L (1, a) : ι → ℝ) = a := congrArg Subtype.val (hLb 1 a ⟨i, hi, by simp [a]⟩)
    exact left_eq_add.1 ((hf.2.2 a i hi (by simp [a])).symm.trans (ha.trans (by rw [h4])))
  let F (p : ℝ × (ι → ℝ)) : ι → ℝ := extendMap (E (projIcc 0 1 zero_le_one p.1)) p.2 +
    (projIcc (0 : ℝ) 1 zero_le_one p.1 : ℝ) • w
  let r (p : ℝ × (ι → ℝ)) : I × strip S := (projIcc 0 1 zero_le_one p.1, toStrip S p.2)
  have hr : Continuous r := (continuous_projIcc.comp continuous_fst).prodMk
    (continuous_toStrip.comp continuous_snd)
  have hFc : Continuous F := ((continuous_snd.sub (continuous_subtype_val.comp
    (continuous_snd.comp hr))).add (continuous_subtype_val.comp (L.continuous.comp hr))).add
      ((continuous_subtype_val.comp (continuous_fst.comp hr)).smul continuous_const)
  have hLs (p : I × strip S) : PL.IsAffineSelectionAt
      (fun p : I × strip S => ((p.1 : ℝ), (p.2 : ι → ℝ))) (fun p => (L p : ι → ℝ)) p := by
    refine isAffineSelectionAt_lift hq.isCoveringMap hq.isPL ?_ L.continuous.continuousAt
    have h2 : PL.IsAffineSelectionAt (fun p : I × strip S => ((p.1 : ℝ), (p.2 : ι → ℝ)))
        (fun p => (j p : (Fin M.ambientDim → ℝ) × ℝ)) p :=
      (((isPL_iff.1 hq.isPL).2 p.2).comp (f' := Prod.snd)
        (PL.isAffineSelectionAt_of_eventually_eq_affine AffineMap.snd (.of_forall fun _ => rfl))
          continuousAt_snd).prodMk
        (PL.isAffineSelectionAt_of_eventually_eq_affine AffineMap.fst (.of_forall fun _ => rfl))
    exact (((isPL_iff.1 hH).2 (j p)).comp (f' := j) h2 hj.continuousAt).congr_of_eventuallyEq
      (.of_forall fun p => congrArg Subtype.val (hL p.1 p.2))
  have hFs (p : ℝ × (ι → ℝ)) : PL.IsAffineSelectionAt id F p := by
    have h2 : PL.IsAffineSelectionAt id Prod.snd p :=
      PL.isAffineSelectionAt_of_eventually_eq_affine AffineMap.snd (.of_forall fun _ => rfl)
    have h3 := (isAffineSelectionAt_toStrip (S := S) p.2).comp (f' := Prod.snd) h2 continuousAt_snd
    have h4 : PL.IsAffineSelectionAt id (fun p : ℝ × (ι → ℝ) => p.1) p :=
      PL.isAffineSelectionAt_of_eventually_eq_affine AffineMap.fst (.of_forall fun _ => rfl)
    exact ((h2.sub h3).add ((hLs (r p)).comp (f' := r) (h4.projIcc.prodMk h3)
      hr.continuousAt)).add (h4.projIcc.smul_const _)
  refine isIsotopic_iff.2 ⟨F, hFc, hFs, fun t => ⟨(extendStrip (E (projIcc 0 1 zero_le_one t))
    (hEb _)).trans (.addRight ((projIcc (0 : ℝ) 1 zero_le_one t : ℝ) • w)),
      ⟨fun x => ?_, fun v x hv => ?_, fun x i hi hx => ?_⟩, fun _ => rfl⟩, fun x => ?_, fun x => ?_⟩
  · exact (hFs (t, x)).comp (f' := fun y => (t, y))
      ((PL.isAffineSelectionAt_const t).prodMk (PL.isAffineSelectionAt_affine (AffineMap.id ℝ _)))
      (by fun_prop)
  · refine (congrArg (· + _) ?_).trans (add_right_comm _ _ _)
    by_cases hx : x ∈ strip S
    · lift x to strip S using hx
      exact (extendMap_coe _ (⟨_, add_mem_strip x.2 hv⟩ : strip S)).trans ((congrArg Subtype.val
        (hLv _ x hv)).trans (congrArg (· + _) (extendMap_coe (E (projIcc 0 1 _ t)) x).symm))
    · obtain ⟨i, hi, h⟩ := exists_notMem_Ioo hx
      exact ((hEb _).extendMap_of_exists ⟨i, hi, by simpa [hv i hi] using h⟩).trans
        (congrArg (· + _) ((hEb _).extendMap_of_exists ⟨i, hi, h⟩).symm)
  · refine (congrArg₂ (· + ·) ((hEb _).extendMap_of_exists ⟨i, hi, hx⟩) ?_).trans (add_zero x)
    rw [hw0 fun h => hi (h ▸ mem_univ i), smul_zero]
    rfl
  · have h : projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := projIcc_left zero_le_one
    simp only [F, extendMap, hE, h, hL0, sub_add_cancel, Icc.coe_zero, zero_smul, add_zero]
    rfl
  · have h : projIcc (0 : ℝ) 1 zero_le_one 1 = 1 := projIcc_right zero_le_one
    simp only [F, h, Icc.coe_one, one_smul]
    by_cases hx : x ∈ strip S
    · exact (congrArg (· + _) (extendMap_coe (E 1) ⟨x, hx⟩)).trans (hfw ⟨x, hx⟩).symm
    · obtain ⟨i, hi, hi'⟩ := exists_notMem_Ioo hx
      rw [hw0 fun h => hi (h ▸ mem_univ i), add_zero, hf.2.2 x i hi hi']
      exact (hEb _).extendMap_of_exists ⟨i, hi, hi'⟩

end KirbySiebenmann

end
