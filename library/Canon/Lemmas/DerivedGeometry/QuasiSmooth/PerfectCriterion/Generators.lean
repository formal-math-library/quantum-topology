import Canon.Lemmas.DerivedGeometry.DGModule.BaseChangeQuasiIso
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Amplitude.Existence
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.PerfectCriterion.Classes

/-!
# A finite module onto the differentials in low degrees

For cycles whose classes generate `H₀`, with finitely generated classes of pairs, a semifree
module on one generator for each cycle in degree zero and one for each generating pair in degree
one maps to the differentials with a cone without homology in degrees zero and one.

* `DerivedGeometry.Amplitude.exists_finite_cone_vanishing`.
-/

universe u

open CategoryTheory

namespace DerivedGeometry.Amplitude

open SemifreeModule

variable {k : Type u} [CommRing k] {A : CommDGAlgCat.{u} k}

/-- Two layers of generators, those of the upper layer with given boundaries in the lower one. -/
noncomputable def twoLayers {n m : ℕ} (v : Fin m → Fin n → A.obj.carrier)
    (hv : ∀ j i, v j i ∈ A.obj.deg 0) (G : FreeGenerators A) : SemifreeModule A.obj where
  basis := ULift.{u} (Fin n ⊕ Fin m)
  degree p := Sum.elim (fun _ => 0) (fun _ => 1) p.down
  rank p := Sum.elim (fun _ => 0) (fun _ => 1) p.down
  differential p := Sum.elim (fun _ => 0)
    (fun j => ∑ i, Finsupp.single (ULift.up (Sum.inl i)) (v j i)) p.down
  differential_mem := by
    classical
    rintro ⟨l | j⟩ q
    · exact zero_mem _
    · simp only [Sum.elim_inr, Finsupp.finsetSum_apply]
      refine sum_mem fun i _ => ?_
      rw [Finsupp.single_apply]
      split_ifs with h
      · subst h
        simpa using hv j i
      · exact zero_mem _
  rank_lt := by
    rintro ⟨l | j⟩ ⟨l' | j'⟩ h
    · exact absurd rfl h
    · exact absurd rfl h
    · exact Nat.one_pos
    · refine absurd ?_ h
      simp [Finsupp.finsetSum_apply]
  differential_sq := by
    rintro ⟨l | j⟩
    · exact map_zero _
    · simp only [Sum.elim_inr, map_sum, extendD_single, Sum.elim_inl, smul_zero, add_zero]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [G.eq_zero_of_neg (by omega : (0 : ℤ) - 1 < 0) (A.obj.d_mem (hv j i)),
        Finsupp.single_zero]

variable [Algebra ℚ k] (G : FreeGenerators A) {n : ℕ} (x : Fin n → A.zeroCycles)

/-- The differential of a cycle of degree zero, in coordinates. -/
noncomputable abbrev zeroValue (i : Fin n) : G.Index →₀ A.obj.carrier := G.partialD (x i).1

theorem zeroValue_mem (i : Fin n) :
    zeroValue G x i ∈ G.differentialsModule.degSubgroup 0 := fun j => G.partialD_mem (x i).2.1 j

theorem chainClass_zeroValue (i : Fin n) :
    G.chainClass (zeroValue G x i) = G.linearPart (x i).1 :=
  Finsupp.ext fun j => G.classZero_partialD _ j

theorem chainD_eq_zero {y : G.Index →₀ A.obj.carrier}
    (hy : y ∈ G.differentialsModule.degSubgroup 0) : G.chainD y = 0 :=
  Finsupp.ext fun j => G.eq_zero_of_neg (show (0 : ℤ) - 1 - G.degree j < 0 by omega)
    (G.differentialsModule.extendD_mem hy j)

/-- A pair lifts to an element of degree one with the prescribed differential. -/
theorem exists_pair_lift {ω : G.LinearModule} {u : Fin n → A.zeroHomology}
    (h : IsPair G x ω u) (b : Fin n → A.obj.carrier) (hb : ∀ i, b i ∈ A.obj.deg 0)
    (hbu : ∀ i, G.classZero (b i) = u i) :
    ∃ y : G.Index →₀ A.obj.carrier, y ∈ G.differentialsModule.degSubgroup 1 ∧
      G.chainClass y = ω ∧ G.chainD y = ∑ i, b i • zeroValue G x i := by
  obtain ⟨y, hy, hyc⟩ := G.exists_chainClass_eq h.1
  have hsum : ∑ i, b i • zeroValue G x i ∈ G.differentialsModule.degSubgroup 0 :=
    sum_mem fun i _ => by
      have := G.differentialsModule.toDGModule.smul_mem (hb i) (zeroValue_mem G x i)
      rwa [zero_add] at this
  obtain ⟨c, hc, hdc, hcz⟩ := G.exists_chainD_eq_of_chainClass_eq_zero
    (x := G.chainD y - ∑ i, b i • zeroValue G x i)
    (sub_mem (G.differentialsModule.extendD_mem hy) hsum) (by
      rw [map_sub, G.chainClass_chainD, hyc, map_sum, h.2, sub_eq_zero]
      exact Finset.sum_congr rfl fun i _ => by rw [G.chainClass_smul, hbu, chainClass_zeroValue])
  exact ⟨y - c, sub_mem hy hc, by rw [map_sub, hyc, hcz, sub_zero],
    by rw [map_sub, hdc, sub_sub_cancel]⟩

variable {m : ℕ} (b : Fin m → Fin n → A.obj.carrier) (hb : ∀ j i, b j i ∈ A.obj.deg 0)
  (ω : Fin m → G.Index →₀ A.obj.carrier)
  (hω : ∀ j, ω j ∈ G.differentialsModule.degSubgroup 1)
  (hωd : ∀ j, G.chainD (ω j) = ∑ i, b j i • zeroValue G x i)

omit [Algebra ℚ k] in
/-- The generator of the lower layer. -/
abbrev lowerIndex (i : Fin n) : (twoLayers b hb G).basis := ULift.up (Sum.inl i)

omit [Algebra ℚ k] in
/-- The generator of the upper layer. -/
abbrev upperIndex (j : Fin m) : (twoLayers b hb G).basis := ULift.up (Sum.inr j)

omit [Algebra ℚ k] in
theorem twoLayers_apply_eq_zero {l : ℤ} {v : (twoLayers b hb G).basis →₀ A.obj.carrier}
    (hv : v ∈ (twoLayers b hb G).degSubgroup l) (hl : l < 0) : v = 0 :=
  Finsupp.ext fun p => apply_eq_zero_of_generators_of_lt G _ hv (by
    rcases p with ⟨_ | _⟩ <;> simp [twoLayers] <;> omega)

omit [Algebra ℚ k] in
theorem twoLayers_d_eq_zero {v : (twoLayers b hb G).basis →₀ A.obj.carrier}
    (hv : v ∈ (twoLayers b hb G).degSubgroup 0) :
    extendD A.obj (twoLayers b hb G).differential v = 0 :=
  twoLayers_apply_eq_zero G b hb ((twoLayers b hb G).extendD_mem hv) (by omega)

omit [Algebra ℚ k] in
theorem twoLayers_d_single_inr (j : Fin m) {c : A.obj.carrier} (hc : c ∈ A.obj.deg 0) :
    extendD A.obj (twoLayers b hb G).differential (Finsupp.single (upperIndex G b hb j) c) =
      ∑ i, Finsupp.single (lowerIndex G b hb i) (c * b j i) := by
  rw [extendD_single, G.eq_zero_of_neg (by omega : (0 : ℤ) - 1 < 0) (A.obj.d_mem hc),
    Finsupp.single_zero, zero_add, Twist.twist_apply hc, Int.negOnePow_zero, Units.val_one,
    one_smul]
  show c • ∑ i, Finsupp.single (lowerIndex G b hb i) (b j i) = _
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => Finsupp.smul_single _ _ _

include hωd in
theorem chainD_layer (p : (twoLayers b hb G).basis) :
    G.chainD (Sum.elim (zeroValue G x) ω p.down) =
      Finsupp.linearCombination A.obj.carrier
        (fun q : (twoLayers b hb G).basis => Sum.elim (zeroValue G x) ω q.down)
        ((twoLayers b hb G).differential p) := by
  rcases p with ⟨l | j⟩
  · exact (chainD_eq_zero G (zeroValue_mem G x l)).trans (map_zero _).symm
  · refine (hωd j).trans (Eq.symm ?_)
    show Finsupp.linearCombination A.obj.carrier
      (fun q : (twoLayers b hb G).basis => Sum.elim (zeroValue G x) ω q.down)
      (∑ i, Finsupp.single (lowerIndex G b hb i) (b j i)) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => Finsupp.linearCombination_single ..

include hω in
theorem layer_mem (p : (twoLayers b hb G).basis) :
    Sum.elim (zeroValue G x) ω p.down ∈
      G.differentialsModule.degSubgroup ((twoLayers b hb G).degree p) := by
  rcases p with ⟨l | j⟩
  exacts [zeroValue_mem G x l, hω j]

/-- The map of the two layers to the differentials. -/
noncomputable def layersMap :
    (twoLayers b hb G).toDGModule ⟶ G.differentialsModule.toDGModule :=
  (twoLayers b hb G).lift (fun p => Sum.elim (zeroValue G x) ω p.down)
    (layer_mem G x b hb ω hω) (chainD_layer G x b hb ω hωd)

/-- That map on combinations. -/
noncomputable abbrev layersValue :
    ((twoLayers b hb G).basis →₀ A.obj.carrier) →ₗ[A.obj.carrier] (G.Index →₀ A.obj.carrier) :=
  combMap (layersMap G x b hb ω hω hωd)

theorem layersValue_inl (i : Fin n) (a : A.obj.carrier) :
    layersValue G x b hb ω hω hωd (Finsupp.single (lowerIndex G b hb i) a) =
      a • zeroValue G x i := by
  show Finsupp.linearCombination A.obj.carrier
    (fun q : (twoLayers b hb G).basis => Sum.elim (zeroValue G x) ω q.down) (Finsupp.single _ a) = _
  rw [Finsupp.linearCombination_single]
  rfl

theorem layersValue_inr (j : Fin m) (a : A.obj.carrier) :
    layersValue G x b hb ω hω hωd (Finsupp.single (upperIndex G b hb j) a) = a • ω j := by
  show Finsupp.linearCombination A.obj.carrier
    (fun q : (twoLayers b hb G).basis => Sum.elim (zeroValue G x) ω q.down) (Finsupp.single _ a) = _
  rw [Finsupp.linearCombination_single]
  rfl

theorem chainD_layersValue (v : (twoLayers b hb G).basis →₀ A.obj.carrier) :
    G.chainD (layersValue G x b hb ω hω hωd v) =
      layersValue G x b hb ω hω hωd (extendD A.obj (twoLayers b hb G).differential v) :=
  ((layersMap G x b hb ω hω hωd).map_d v).symm

/-- The elements of degree zero are reached up to boundaries. -/
theorem exists_eq_chainD_add_layersValue (hx : Function.Surjective (Presentation.classMap x))
    {y : G.Index →₀ A.obj.carrier} (hy : y ∈ G.differentialsModule.degSubgroup 0) :
    ∃ Y : G.Index →₀ A.obj.carrier, Y ∈ G.differentialsModule.degSubgroup 1 ∧
      ∃ V ∈ (twoLayers b hb G).degSubgroup 0,
        y = G.chainD Y + layersValue G x b hb ω hω hωd V := by
  obtain ⟨t, ht⟩ := surjective_pairDiff G x hx ⟨G.chainClass y, G.chainClass_mem hy⟩
  have ht' := congrArg Subtype.val ht
  rw [coe_pairDiff] at ht'
  obtain ⟨Y, hY, hYc⟩ := G.exists_chainClass_eq t.1.2
  choose e he hec using fun i => G.exists_classZero_eq (t.2 i)
  let V : (twoLayers b hb G).basis →₀ A.obj.carrier :=
    -∑ i, Finsupp.single (lowerIndex G b hb i) (e i)
  have hV : V ∈ (twoLayers b hb G).degSubgroup 0 :=
    neg_mem (sum_mem fun i _ => (twoLayers b hb G).single_mem (he i) (by simp [twoLayers]))
  have hRV : layersValue G x b hb ω hω hωd V = -∑ i, e i • zeroValue G x i := by
    rw [map_neg, map_sum]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ => layersValue_inl G x b hb ω hω hωd i _)
  obtain ⟨c, hc, hdc, -⟩ := G.exists_chainD_eq_of_chainClass_eq_zero
    (x := y - (G.chainD Y + layersValue G x b hb ω hω hωd V))
    (sub_mem hy (add_mem (G.differentialsModule.extendD_mem hY)
      ((layersMap G x b hb ω hω hωd).map_mem hV))) (by
      rw [map_sub, map_add, G.chainClass_chainD, hYc, hRV, map_neg, map_sum, sub_eq_zero]
      refine ht'.symm.trans ?_
      rw [sub_eq_add_neg]
      refine congrArg (fun t : G.LinearModule => _ + -t) (Finset.sum_congr rfl fun i _ => ?_)
      rw [G.chainClass_smul, hec, chainClass_zeroValue])
  exact ⟨Y + c, add_mem hY hc, V, hV, by rw [map_add, hdc]; abel⟩

/-- A cycle of degree one on the generators of degree zero comes from a boundary of the cone. -/
theorem exists_eq_chainD_add_layersValue_of_supported
    (hx : Function.Surjective (Presentation.classMap x)) {y : G.Index →₀ A.obj.carrier}
    (hy : y ∈ G.differentialsModule.degSubgroup 1) (hd : G.chainD y = 0)
    (hsupp : ∀ i, G.degree i ≠ 0 → y i = 0) :
    ∃ Y : G.Index →₀ A.obj.carrier, Y ∈ G.differentialsModule.degSubgroup 2 ∧
      ∃ V ∈ (twoLayers b hb G).degSubgroup 1,
        y = G.chainD Y + layersValue G x b hb ω hω hωd V ∧
          extendD A.obj (twoLayers b hb G).differential V = 0 := by
  classical
  have hdeg : ∀ i ∈ y.support, G.degree i = 0 := fun i hi =>
    by_contra fun h => Finsupp.mem_support_iff.1 hi (hsupp i h)
  have hsum : G.chainD y = ∑ l ∈ y.support, Finsupp.single l (A.obj.d (y l)) := by
    conv_lhs => rw [← y.sum_single, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [extendD_single, show G.partialD (A.obj.d (G.gen l)) = 0 from Finsupp.ext fun j =>
      G.eq_zero_of_neg (by have := hdeg l hl; omega)
        (G.partialD_mem (A.obj.d_mem (G.gen_mem l)) j), smul_zero, add_zero]
  have hgen : ∀ i ∈ y.support, ∃ Y : G.Index →₀ A.obj.carrier,
      Y ∈ G.differentialsModule.degSubgroup 2 ∧ ∃ V ∈ (twoLayers b hb G).degSubgroup 1,
        Finsupp.single i (y i) = G.chainD Y + layersValue G x b hb ω hω hωd V ∧
          extendD A.obj (twoLayers b hb G).differential V = 0 := by
    intro i hi
    have ham : y i ∈ A.obj.deg 1 := G.apply_mem_deg hy i (by simp [hdeg i hi])
    have had : A.obj.d (y i) = 0 := by
      have := DFunLike.congr_fun (hsum.symm.trans hd) i
      rwa [Finsupp.finsetSum_apply, Finset.sum_eq_single i
        (fun l _ hl => Finsupp.single_eq_of_ne (Ne.symm hl)) (fun h => absurd hi h),
        Finsupp.single_eq_same] at this
    let one : G.Index →₀ A.obj.carrier := Finsupp.single i 1
    obtain ⟨Y, hY, V, hV, e⟩ := exists_eq_chainD_add_layersValue G x b hb ω hω hωd hx (y := one)
      (G.differentialsModule.single_mem (SetLike.one_mem_graded A.obj.deg)
        (by simp [FreeGenerators.differentialsModule, hdeg i hi]))
    have hV' : y i • V ∈ (twoLayers b hb G).degSubgroup (1 + 0) :=
      (twoLayers b hb G).toDGModule.smul_mem ham hV
    rw [add_zero] at hV'
    refine ⟨-(y i • Y), neg_mem (G.differentialsModule.toDGModule.smul_mem ham hY), y i • V,
      hV', ?_, ?_⟩
    · rw [map_neg, extendD_smul, had, zero_smul, zero_add, Twist.twist_apply ham,
        Int.negOnePow_one, Units.val_neg, Units.val_one, neg_smul, one_smul, neg_smul, neg_neg,
        map_smul, ← smul_add, ← e]
      exact (Finsupp.smul_single' _ _ _).symm ▸ (by rw [mul_one])
    · rw [extendD_smul, had, zero_smul, zero_add, twoLayers_d_eq_zero G b hb hV, smul_zero]
  choose Ys hYs Vs hVs heq hVd using hgen
  refine ⟨∑ i ∈ y.support.attach, Ys i.1 i.2, sum_mem fun i _ => hYs _ _,
    ∑ i ∈ y.support.attach, Vs i.1 i.2, sum_mem fun i _ => hVs _ _, ?_, ?_⟩
  · rw [map_sum, map_sum, ← Finset.sum_add_distrib]
    refine Eq.trans ?_ (Finset.sum_congr rfl fun i _ => heq i.1 i.2)
    exact y.sum_single.symm.trans
      (Finset.sum_attach y.support fun i => Finsupp.single i (y i)).symm
  · rw [map_sum]
    exact Finset.sum_eq_zero fun i _ => hVd i.1 i.2

/-- A pair of classes in the span of the chosen ones is, up to an element with vanishing classes
of coefficients, the image of an element with the prescribed boundary. -/
theorem exists_layers_primitive {c : Fin m → A.zeroHomology} {β : Fin n → A.obj.carrier}
    (hβ : ∀ i, β i ∈ A.obj.deg 0)
    (hc : ∀ i, G.classZero (β i) + ∑ j, c j * G.classZero (b j i) = 0) :
    ∃ W ∈ (twoLayers b hb G).degSubgroup 1,
      extendD A.obj (twoLayers b hb G).differential W =
          -∑ i, Finsupp.single (lowerIndex G b hb i) (β i) ∧
        G.chainClass (layersValue G x b hb ω hω hωd W) = ∑ j, c j • G.chainClass (ω j) := by
  choose γ hγ hγc using fun j => G.exists_classZero_eq (c j)
  have hg : ∀ i, ∃ g ∈ A.obj.deg 1, A.obj.d g = β i + ∑ j, γ j * b j i := fun i => by
    have hm : β i + ∑ j, γ j * b j i ∈ A.obj.deg 0 :=
      add_mem (hβ i) (sum_mem fun j _ => by
        simpa using SetLike.mul_mem_graded (hγ j) (hb j i))
    refine (G.classZero_eq_zero_iff hm).1 ?_
    rw [map_add, map_sum]
    simp only [map_mul, hγc]
    exact hc i
  choose g hg hdg using hg
  let W₁ : (twoLayers b hb G).basis →₀ A.obj.carrier :=
    ∑ j, Finsupp.single (upperIndex G b hb j) (γ j)
  let W₀ : (twoLayers b hb G).basis →₀ A.obj.carrier :=
    ∑ i, Finsupp.single (lowerIndex G b hb i) (g i)
  refine ⟨W₁ - W₀,
    sub_mem (sum_mem fun j _ => (twoLayers b hb G).single_mem (hγ j) (by simp [twoLayers]))
      (sum_mem fun i _ => (twoLayers b hb G).single_mem (hg i) (by simp [twoLayers])), ?_, ?_⟩
  · have e : ∀ i, extendD A.obj (twoLayers b hb G).differential
        (Finsupp.single (lowerIndex G b hb i) (g i)) =
          Finsupp.single (lowerIndex G b hb i) (A.obj.d (g i)) := fun i => by
      rw [extendD_single]
      show _ + Twist.twist A.obj (g i) • (0 : (twoLayers b hb G).basis →₀ A.obj.carrier) = _
      rw [smul_zero, add_zero]
    rw [map_sub, map_sum, map_sum,
      Finset.sum_congr rfl fun j _ => twoLayers_d_single_inr G b hb j (hγ j),
      Finset.sum_congr rfl fun i _ => e i, Finset.sum_comm, ← Finset.sum_sub_distrib,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finsupp.single_finsetSum, ← Finsupp.single_sub, ← Finsupp.single_neg, hdg,
      sub_add_cancel_right]
  · have e : G.chainClass (layersValue G x b hb ω hω hωd W₀) = 0 := by
      rw [map_sum, map_sum]
      exact Finset.sum_eq_zero fun i _ => by
        rw [layersValue_inl, G.chainClass_smul, G.classZero_of_ne one_ne_zero (hg i), zero_smul]
    rw [map_sub, map_sub, e, sub_zero, map_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [layersValue_inr, G.chainClass_smul, hγc]

/-- The classes of a cycle of degree one of the cone are in the span of the chosen pairs. -/
theorem exists_pair_combination {gens : Fin m → LinearMap.ker (pairDiff G x)}
    (hgens : Submodule.span A.zeroHomology
      (Set.range fun j => (LinearMap.range (pairBoundary G x)).mkQ (gens j)) = ⊤)
    {z : G.LinearModule} {v : Fin n → A.zeroHomology} (h : IsPair G x z v) :
    ∃ (c : Fin m → A.zeroHomology) (η : G.LinearModule), η ∈ G.linearPiece 2 ∧
      z = ∑ j, c j • (gens j).1.1.1 + G.linearD η ∧ ∀ i, v i = ∑ j, c j * (gens j).1.2 i := by
  let p₀ : LinearMap.ker (pairDiff G x) := ⟨(⟨z, h.1⟩, v), (mem_ker_pairDiff G x).2 h⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun A.zeroHomology).1
    (hgens ▸ Submodule.mem_top : (LinearMap.range (pairBoundary G x)).mkQ p₀ ∈
      Submodule.span A.zeroHomology
        (Set.range fun j => (LinearMap.range (pairBoundary G x)).mkQ (gens j)))
  have hdiff : p₀ - ∑ j, c j • gens j ∈ LinearMap.range (pairBoundary G x) := by
    rw [← Submodule.Quotient.eq, ← Submodule.mkQ_apply, ← Submodule.mkQ_apply, map_sum, ← hc]
    exact Finset.sum_congr rfl fun j _ => (map_smul _ _ _).symm
  obtain ⟨η, hη⟩ := hdiff
  refine ⟨c, η.1, η.2, ?_, fun i => ?_⟩
  · have h := congrArg (fun t : LinearMap.ker (pairDiff G x) => t.1.1.1) hη
    simp [pairBoundary, FreeGenerators.coe_linearDiff, p₀, Prod.fst_sum] at h
    rw [h, add_sub_cancel]
  · have h := congrArg (fun t : LinearMap.ker (pairDiff G x) => t.1.2 i) hη
    simp [pairBoundary, p₀, Prod.snd_sum] at h
    exact sub_eq_zero.1 h.symm

/-- The cone of the map of the layers has no homology in degree zero. -/
theorem homologyVanishes_cone_zero (hx : Function.Surjective (Presentation.classMap x)) :
    (cone (layersMap G x b hb ω hω hωd)).toDGModule.HomologyVanishes 0 := fun z hz => by
  obtain ⟨y, hy, v, hv, rfl⟩ := exists_eq_conePair (layersMap G x b hb ω hω hωd) hz.1
  obtain rfl : v = 0 := twoLayers_apply_eq_zero G b hb hv (by omega)
  obtain ⟨Y, hY, V, hV, rfl⟩ := exists_eq_chainD_add_layersValue G x b hb ω hω hωd hx hy
  refine ⟨conePair Y V, conePair_mem _ hY (by simpa using hV),
    (extendD_conePair (layersMap G x b hb ω hω hωd) Y V).trans (congrArg₂ conePair rfl ?_)⟩
  exact (neg_eq_zero (α := (twoLayers b hb G).basis →₀ A.obj.carrier)).2
    (twoLayers_d_eq_zero G b hb hV)

/-- If the pairs generate, the cone has no homology in degree one. -/
theorem homologyVanishes_cone_one (hx : Function.Surjective (Presentation.classMap x))
    {gens : Fin m → LinearMap.ker (pairDiff G x)}
    (hgens : Submodule.span A.zeroHomology
      (Set.range fun j => (LinearMap.range (pairBoundary G x)).mkQ (gens j)) = ⊤)
    (hωc : ∀ j, G.chainClass (ω j) = (gens j).1.1.1)
    (hbu : ∀ j i, G.classZero (b j i) = (gens j).1.2 i) :
    (cone (layersMap G x b hb ω hω hωd)).toDGModule.HomologyVanishes 1 := fun z hz => by
  classical
  obtain ⟨y, hy, v, hv, rfl⟩ := exists_eq_conePair (layersMap G x b hb ω hω hωd) hz.1
  obtain ⟨y, rfl⟩ : ∃ y' : G.Index →₀ A.obj.carrier, y' = y := ⟨y, rfl⟩
  obtain ⟨hyv₀, -⟩ := conePair_injective
    (((extendD_conePair (layersMap G x b hb ω hω hωd) y v).symm.trans hz.2).trans
      conePair_zero.symm)
  rw [sub_self] at hv
  have hyv : G.chainD y + layersValue G x b hb ω hω hωd v = 0 := hyv₀
  let β : Fin n → A.obj.carrier := fun i => v (lowerIndex G b hb i)
  have hβ : ∀ i, β i ∈ A.obj.deg 0 := fun i => by
    have := hv (lowerIndex G b hb i)
    rwa [show (0 : ℤ) - (twoLayers b hb G).degree (lowerIndex G b hb i) = 0 from sub_zero _]
      at this
  have hvsum : v = ∑ i, Finsupp.single (lowerIndex G b hb i) (β i) := by
    refine Finsupp.ext fun p => ?_
    rw [Finsupp.finsetSum_apply]
    rcases p with ⟨l | j⟩
    · exact (Finsupp.single_eq_same (a := lowerIndex G b hb l) (b := β l)).symm.trans
        (Finset.sum_eq_single l (fun i _ hi => Finsupp.single_eq_of_ne fun e => hi
          (Sum.inl_injective (congrArg ULift.down e)).symm)
          fun h => absurd (Finset.mem_univ l) h).symm
    · exact (apply_eq_zero_of_generators_of_lt G _ hv (i := upperIndex G b hb j)
        (show (0 : ℤ) < 1 from one_pos)).trans (Finset.sum_eq_zero fun i _ =>
          Finsupp.single_eq_of_ne fun e => Sum.inr_ne_inl (congrArg ULift.down e)).symm
  have hp : IsPair G x (G.chainClass y) fun i => -G.classZero (β i) := by
    refine ⟨G.chainClass_mem hy, ?_⟩
    have h := congrArg G.chainClass hyv
    rw [map_add, map_zero, G.chainClass_chainD] at h
    rw [eq_neg_of_add_eq_zero_left h, hvsum, map_sum, map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [layersValue_inl, G.chainClass_smul, chainClass_zeroValue, neg_smul]
  obtain ⟨c, η, hη, hcy, hcv⟩ := exists_pair_combination G x hgens hp
  obtain ⟨W, hW, hWd, hWc⟩ := exists_layers_primitive G x b hb ω hω hωd hβ (c := c)
    fun i => by simp only [hbu, ← hcv i, add_neg_cancel]
  obtain ⟨η', hη', hηc⟩ := G.exists_chainClass_eq hη
  let R := layersValue G x b hb ω hω hωd
  obtain ⟨y', hy', hsupp⟩ := G.exists_sub_chainD_supported (x := y - R W - G.chainD η')
    (sub_mem (sub_mem hy ((layersMap G x b hb ω hω hωd).map_mem hW))
      (G.differentialsModule.extendD_mem hη'))
    (by
      rw [map_sub, map_sub, hWc, G.chainClass_chainD, hηc, hcy]
      simp only [hωc]
      abel)
  obtain ⟨Y, hY, V, hV, heq, hVd⟩ :=
    exists_eq_chainD_add_layersValue_of_supported G x b hb ω hω hωd hx
      (y := y - R W - G.chainD η' - G.chainD y')
      (sub_mem (sub_mem (sub_mem hy ((layersMap G x b hb ω hω hωd).map_mem hW))
        (G.differentialsModule.extendD_mem hη')) (G.differentialsModule.extendD_mem hy'))
      (by
        rw [map_sub, map_sub, map_sub, chainD_layersValue, hWd, map_neg, ← hvsum,
          G.chainD_chainD η', G.chainD_chainD y',
          sub_zero, sub_zero, sub_neg_eq_add]
        exact hyv) hsupp
  refine ⟨conePair (η' + y' + Y) (W + V), conePair_mem _ (add_mem (add_mem hη' hy') hY)
    (by simpa using add_mem hW hV),
    (extendD_conePair (layersMap G x b hb ω hω hωd) _ _).trans (congrArg₂ conePair ?_ ?_)⟩
  · show G.chainD (η' + y' + Y) + R (W + V) = y
    rw [map_add, map_add, map_add]
    have : y = y - R W - G.chainD η' - G.chainD y' + G.chainD y' + G.chainD η' + R W := by abel
    rw [this, heq]
    abel
  · rw [map_add, hVd, add_zero, hWd, ← hvsum, neg_neg]

omit b hb ω hω hωd

/-- A map of a finite semifree module to the differentials whose cone has no homology in degrees
zero and one. -/
theorem exists_finite_cone_vanishing [IsNoetherianRing A.zeroHomology]
    (hx : Function.Surjective (Presentation.classMap x)) (hfin : IsFiniteDegreeOne G) :
    ∃ (P : SemifreeModule A.obj) (r : P.toDGModule ⟶ G.differentialsModule.toDGModule),
      Finite P.basis ∧ (cone r).toDGModule.HomologyVanishes 0 ∧
        (cone r).toDGModule.HomologyVanishes 1 := by
  have := finite_pairClasses G x hfin
  obtain ⟨m, cls, hcls⟩ := Module.Finite.exists_fin (R := A.zeroHomology) (M := PairClasses G x)
  choose gens hgens using fun j => Submodule.Quotient.mk_surjective _ (cls j)
  have hspan : Submodule.span A.zeroHomology
      (Set.range fun j => (LinearMap.range (pairBoundary G x)).mkQ (gens j)) = ⊤ := by
    simp only [Submodule.mkQ_apply, hgens]
    exact hcls
  choose b hb hbu using fun (j : Fin m) (i : Fin n) => G.exists_classZero_eq ((gens j).1.2 i)
  choose ω hω hωc hωd using fun j =>
    exists_pair_lift G x ((mem_ker_pairDiff G x).1 (gens j).2) (b j) (hb j) (hbu j)
  exact ⟨twoLayers b hb G, layersMap G x b hb ω hω hωd,
    inferInstanceAs (Finite (ULift.{u} (Fin n ⊕ Fin m))),
    homologyVanishes_cone_zero G x b hb ω hω hωd hx,
    homologyVanishes_cone_one G x b hb ω hω hωd hx hspan hωc hbu⟩

end DerivedGeometry.Amplitude
