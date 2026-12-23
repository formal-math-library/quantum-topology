/-
Separating spheres and decompositions into sums.
-/
import Canon.Bridge.Proofs.KneserMilnor.Summands
import Canon.Bridge.Proofs.KneserMilnor.TopGlue
import Canon.Lemmas.Surface.DiscClassification
import Canon.TopManifold.PrimeDecomposition

/-!
# Separating spheres and connected sums

* `KneserMilnor.exists_polarChart`: a bicollar of a sphere in polar coordinates.
* `KneserMilnor.boundsBall_of_mapsTo_range`: a sphere with a band in a coordinate space bounds a
  ball.
* `KneserMilnor.exists_isConnectedSum_of_separating`: a separating sphere splits an oriented
  manifold as a sum, and bounds a ball if a summand is a three-sphere.
* `KneserMilnor.boundsBall_of_isPrime`: in a prime manifold separating spheres bound balls.
-/

open Set Metric Filter Function Topology TopManifold

noncomputable section

universe u

namespace KneserMilnor

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev S2 := sphere (0 : E3) 1

private theorem one_lt_rank : 1 < Module.rank ℝ E3 := by
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num

private instance : Nonempty S2 := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype

/-- The length of a vector given in exponential polar coordinates. -/
theorem norm_exp_smul (v : S2) (t : ℝ) : ‖Real.exp t • (v : E3)‖ = Real.exp t := by
  rw [norm_smul, mem_sphere_zero_iff_norm.1 v.2, mul_one, Real.norm_of_nonneg (Real.exp_pos t).le]

/-- A point given in exponential polar coordinates is not the origin. -/
theorem exp_smul_ne_zero (v : S2) (t : ℝ) : Real.exp t • (v : E3) ≠ 0 := fun h => by
  simpa [h, (Real.exp_pos t).ne] using norm_exp_smul v t

/-- The inversion in exponential polar coordinates. -/
theorem inversion_exp_smul (v : S2) (t : ℝ) :
    EuclideanGeometry.inversion (0 : E3) 1 (Real.exp t • (v : E3)) = Real.exp (-t) • (v : E3) := by
  rw [EuclideanGeometry.inversion_def]
  simp only [vsub_eq_sub, sub_zero, vadd_eq_add, add_zero, dist_zero_right, norm_exp_smul,
    smul_smul]
  congr 1
  rw [Real.exp_neg]
  field_simp

variable {X : Type*} [TopologicalSpace X] {c : S2 × ℝ → X}

/-- A bicollar of a sphere, read in polar coordinates, is a punctured chart. -/
theorem exists_polarChart (hc : IsOpenEmbedding c) :
    ∃ κ : E3 → X, IsOpenEmbedding (({0}ᶜ : Set E3).domRestrict κ) ∧
      ∀ (v : S2) (t : ℝ), κ (Real.exp t • (v : E3)) = c (v, t) := by
  classical
  obtain ⟨h, hh⟩ := Manifold3.RoundSphere.exists_homeomorph_radial E3
  let κ : E3 → X := fun x => if hx : x ≠ 0 then c (h.symm ⟨x, hx⟩) else c (Classical.arbitrary _)
  refine ⟨κ, ?_, fun v t => ?_⟩
  · rw [show ({0}ᶜ : Set E3).domRestrict κ = c ∘ h.symm from funext fun x => dif_pos x.2]
    exact hc.comp h.symm.isOpenEmbedding
  · simp only [κ, dif_pos (exp_smul_ne_zero v t)]
    exact congrArg c (h.symm_apply_eq.2 (Subtype.ext (hh v t).symm))

omit [TopologicalSpace X] in
/-- The images of round sets under a polar chart are bands of the bicollar. -/
theorem image_polarChart {κ : E3 → X}
    (hκ : ∀ (v : S2) (t : ℝ), κ (Real.exp t • (v : E3)) = c (v, t))
    {T : Set E3} {J : Set ℝ} (h : ∀ (v : S2) t, Real.exp t • (v : E3) ∈ T ↔ t ∈ J) :
    κ '' (T \ {0}) = c '' univ ×ˢ J := by
  ext x
  constructor
  · rintro ⟨w, ⟨hw, hw0⟩, rfl⟩
    obtain ⟨v, hv⟩ := Schoenflies.exists_eq_exp_log_norm_smul hw0
    rw [hv] at hw ⊢
    exact ⟨(v, _), ⟨trivial, (h v _).1 hw⟩, (hκ v _).symm⟩
  · rintro ⟨⟨v, t⟩, ⟨-, ht⟩, rfl⟩
    exact ⟨_, ⟨(h v t).2 ht, exp_smul_ne_zero v t⟩, hκ v t⟩

omit [TopologicalSpace X] in
/-- A polar chart fills the bicollar. -/
theorem image_polarChart_compl {κ : E3 → X}
    (hκ : ∀ (v : S2) (t : ℝ), κ (Real.exp t • (v : E3)) = c (v, t)) : κ '' {0}ᶜ = range c := by
  rw [← image_univ, ← univ_prod_univ, ← image_polarChart hκ (T := univ) (J := univ)
    fun _ _ => iff_of_true trivial trivial, compl_eq_univ_sdiff]

omit [TopologicalSpace X] in
/-- A polar chart carries the unit sphere to the middle sphere. -/
theorem image_polarChart_sphere {κ : E3 → X}
    (hκ : ∀ (v : S2) (t : ℝ), κ (Real.exp t • (v : E3)) = c (v, t)) :
    κ '' sphere 0 1 = range fun v : S2 => c (v, 0) := by
  have h1 : ∀ v : S2, κ v = c (v, 0) := fun v => by simpa using hκ v 0
  ext x
  exact ⟨fun ⟨w, hw, hx⟩ => ⟨⟨w, hw⟩, (h1 ⟨w, hw⟩).symm.trans hx⟩,
    fun ⟨v, hx⟩ => ⟨v, v.2, (h1 v).trans hx⟩⟩

/-- The bicollar with its sides exchanged. -/
theorem isOpenEmbedding_flip (hc : IsOpenEmbedding c) :
    IsOpenEmbedding fun q : S2 × ℝ => c (q.1, -q.2) :=
  hc.comp (IsOpenEmbedding.id.prodMap (Homeomorph.neg ℝ).isOpenEmbedding)

/-- A sphere with a band inside a coordinate space bounds a ball. -/
theorem boundsBall_of_mapsTo_range [T2Space X] {h : E3 → X} (hh : IsOpenEmbedding h)
    (hc : IsOpenEmbedding c) {a : ℝ} (ha : 0 < a)
    (hband : ∀ v t, |t| < a → c (v, t) ∈ range h) :
    Manifold3.BoundsBall (range fun v : S2 => c (v, 0)) := by
  let cb : S2 × Ioo (-1 : ℝ) 1 → X := fun q => c (q.1, a * q.2)
  have hcb : IsOpenEmbedding cb :=
    hc.comp (IsOpenEmbedding.id.prodMap ((Homeomorph.mulLeft₀ a ha.ne').isOpenEmbedding.comp
      isOpen_Ioo.isOpenEmbedding_subtypeVal))
  have hmem : ∀ q : S2 × Ioo (-1 : ℝ) 1, cb q ∈ range h := fun q => hband _ _ (by
    rw [abs_mul, abs_of_pos ha]
    exact mul_lt_of_lt_one_right ha (abs_lt.2 q.2.2))
  choose cE hcE using hmem
  have hcEo : IsOpenEmbedding cE := IsOpenEmbedding.of_comp cE hh
    (by rw [show h ∘ cE = cb from funext hcE]; exact hcb)
  obtain ⟨D, hD, hfr, -, -, -, φ, hφ⟩ := Canon.exists_ball_of_collar one_lt_rank hcEo
  have hfront : ∀ y : D, (y : E3) ∈ interior D ↔ ‖(φ y : E3)‖ < 1 := fun y => by
    rw [(mem_closedBall_zero_iff.1 (φ y).2).lt_iff_ne, ne_eq, hφ y, frontier, Set.mem_sdiff,
      hD.isClosed.closure_eq]
    simp [y.2]
  refine ⟨fun y => h (φ.symm y), hh.isEmbedding.comp
    (IsEmbedding.subtypeVal.comp φ.symm.isEmbedding), ?_, ?_⟩
  · convert hh.isOpenMap _ (isOpen_interior (s := D)) using 1
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨_, (hfront _).2 (by rwa [φ.apply_symm_apply]), rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨φ ⟨z, interior_subset hz⟩, (hfront ⟨z, interior_subset hz⟩).1 hz, by simp⟩
  · have h0 : ∀ u, h (cE (u, ⟨0, by simp⟩)) = c (u, 0) := fun u => by simp [hcE, cb]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨u, hu⟩ := hfr.subset ((hφ (φ.symm y)).1 (by rwa [φ.apply_symm_apply]))
      exact ⟨u, by simp only [← hu, h0]⟩
    · rintro ⟨u, rfl⟩
      have hm : cE (u, ⟨0, by simp⟩) ∈ frontier D := hfr ▸ mem_range_self u
      exact ⟨φ ⟨_, hD.isClosed.frontier_subset hm⟩, (hφ _).2 hm, by simp [h0]⟩

section Sums

variable {N : OrientedManifold.{u} 3} {c : S2 × ℝ → N.carrier}

/-- A side of a separating sphere, with its bicollar, capped by a ball. -/
theorem exists_capped_side [CompactSpace N.carrier] (hc : IsOpenEmbedding c) {P Q : Set N.carrier}
    (hP : IsOpen P) (hQ : IsOpen Q) (hPQ : Disjoint P Q)
    (hu : P ∪ Q = (range fun v : S2 => c (v, 0))ᶜ) (hPc : IsPreconnected P)
    (hp : ∀ v t, 0 < t → c (v, t) ∈ P) (hq : ∀ v t, t < 0 → c (v, t) ∈ Q) {κ : E3 → N.carrier}
    (hκ : IsOpenEmbedding (({0}ᶜ : Set E3).domRestrict κ))
    (hκc : ∀ (v : S2) (t : ℝ), κ (Real.exp t • (v : E3)) = c (v, t)) :
    ∃ (A : OrientedManifold.{u} 3) (i : E3 → A.carrier) (j : A.carrier → N.carrier),
      CompactSpace A.carrier ∧ ConnectedSpace A.carrier ∧ IsOpenEmbedding i ∧
        IsOpenEmbedding (({i 0}ᶜ : Set A.carrier).domRestrict j) ∧
        j '' {i 0}ᶜ = P ∪ range c ∧ (∀ x, x ≠ 0 → j (i x) = κ x) ∧
        A.orientation.PreservesOn N.orientation j {i 0}ᶜ := by
  have hB : κ '' (closedBall 0 1 \ {0}) = c '' univ ×ˢ Iic 0 :=
    image_polarChart hκc fun v t => by
      rw [mem_closedBall_zero_iff, norm_exp_smul, Real.exp_le_one_iff, mem_Iic]
  have hB' : κ '' (ball 0 1 \ {0}) = c '' univ ×ˢ Iio 0 :=
    image_polarChart hκc fun v t => by
      rw [mem_ball_zero_iff, norm_exp_smul, Real.exp_lt_one_iff, mem_Iio]
  have hmid : ∀ v, c (v, 0) ∉ P ∧ c (v, 0) ∉ Q := fun v =>
    ⟨fun h => hu.subset (mem_union_left Q h) ⟨v, rfl⟩,
      fun h => hu.subset (mem_union_right P h) ⟨v, rfl⟩⟩
  have hend : closure (κ '' (closedBall 0 1 \ {0})) ∩ (P ∪ range c) ⊆
      κ '' (closedBall 0 1 \ {0}) := by
    rw [hB]
    have hsub : c '' univ ×ˢ Iic 0 ⊆ Pᶜ := by
      rintro _ ⟨⟨v, t⟩, ⟨-, ht⟩, rfl⟩
      rcases (mem_Iic.1 ht).lt_or_eq with h | h
      · exact disjoint_right.1 hPQ (hq v t h)
      · cases h; exact (hmid v).1
    rintro x ⟨hx, hx'⟩
    have hxP := (hP.isClosed_compl.closure_subset_iff.2 hsub) hx
    obtain ⟨⟨v, t⟩, rfl⟩ := hx'.resolve_left hxP
    exact ⟨(v, t), ⟨trivial, not_lt.1 fun h => hxP (hp v t h)⟩, rfl⟩
  obtain ⟨A, i, j, hi, hj, hjW, hji, hjo⟩ := exists_capped (M := N) (W := P ∪ range c)
    (hP.union hc.isOpen_range) hκ
    ((image_polarChart_compl hκc).subset.trans subset_union_right) hend
  have hclosed : IsClosed ((P ∪ range c) \ κ '' (ball 0 1 \ {0})) := by
    rw [hB', show (P ∪ range c) \ c '' univ ×ˢ Iio 0 = Qᶜ from ?_]
    · exact hQ.isClosed_compl
    ext x
    constructor
    · rintro ⟨hxP | ⟨⟨v, t⟩, rfl⟩, hxB⟩
      · exact disjoint_left.1 hPQ hxP
      · rcases lt_trichotomy t 0 with h | h | h
        · exact absurd ⟨(v, t), ⟨trivial, h⟩, rfl⟩ hxB
        · cases h; exact (hmid v).2
        · exact disjoint_left.1 hPQ (hp v t h)
    · intro hxQ
      refine ⟨?_, fun ⟨⟨v, t⟩, ⟨_, ht⟩, hx⟩ => hxQ (hx ▸ hq v t ht)⟩
      by_cases hS : x ∈ range fun v : S2 => c (v, 0)
      · obtain ⟨v, rfl⟩ := hS
        exact .inr (mem_range_self _)
      · exact .inl ((hu.symm ▸ hS : x ∈ P ∪ Q).resolve_right hxQ)
  have hW : IsPreconnected (P ∪ range c) := by
    have : PreconnectedSpace S2 :=
      Subtype.preconnectedSpace (isPreconnected_sphere one_lt_rank 0 1)
    obtain ⟨v⟩ : Nonempty S2 := inferInstance
    exact hPc.union (c (v, 1)) (hp v 1 one_pos) (mem_range_self _)
      (isPreconnected_range hc.continuous)
  exact ⟨A, i, j, compactSpace_of_capped hi hj hjW hji hclosed,
    connectedSpace_of_capped hi hj hjW hW, hi, hj, hjW, hji, hjo⟩

/-- A separating sphere splits a manifold as a sum, and it bounds a ball if one of the summands
is a three-sphere. -/
theorem exists_isConnectedSum_of_separating [CompactSpace N.carrier] [ConnectedSpace N.carrier]
    (hc : IsOpenEmbedding c) (hsep : ¬IsPreconnected (range fun v : S2 => c (v, 0))ᶜ) :
    ∃ A B : OrientedManifold.{u} 3, CompactSpace A.carrier ∧ ConnectedSpace A.carrier ∧
      CompactSpace B.carrier ∧ ConnectedSpace B.carrier ∧ IsConnectedSum A B N ∧
        (Nonempty (A.carrier ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∨
            Nonempty (B.carrier ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
          Manifold3.BoundsBall (range fun v : S2 => c (v, 0))) := by
  have := N.isTopologicalManifold.t2Space
  obtain ⟨P, Q, hP, hQ, hPQ, hu, hPc, hQc, hp, hq⟩ := exists_sides hc hsep
  obtain ⟨κ, hκ, hκc⟩ := exists_polarChart hc
  obtain ⟨κ', hκ', hκc'⟩ := exists_polarChart (isOpenEmbedding_flip hc)
  have hr : range (fun q : S2 × ℝ => c (q.1, -q.2)) = range c :=
    ((Homeomorph.refl S2).prodCongr (Homeomorph.neg ℝ)).surjective.range_comp c
  have hmid : (range fun v : S2 => c (v, -(0 : ℝ))) = range fun v : S2 => c (v, 0) := by simp
  obtain ⟨A, i, j, hA, hA', hi, hj, hjW, hji, hjo⟩ :=
    exists_capped_side hc hP hQ hPQ hu hPc hp hq hκ hκc
  obtain ⟨B, k, l, hB, hB', hk, hl, hlW, hlk, hlo⟩ :=
    exists_capped_side (isOpenEmbedding_flip hc) hQ hP hPQ.symm
      (by rw [union_comm, hu, hmid]) hQc
      (fun v t ht => hq v _ (neg_lt_zero.2 ht)) (fun v t ht => hp v _ (neg_pos.2 ht)) hκ' hκc'
  rw [hr] at hlW
  have himg : j '' (i '' {0}ᶜ) = range c := by
    rw [← image_polarChart_compl hκc, image_image]
    exact image_congr fun x hx => hji x hx
  refine ⟨A, B, hA, hA', hB, hB', ⟨i, k, j, l, hi, hk, hj, hl, hjo, hlo, ?_, ?_, ?_⟩, ?_⟩
  · refine eq_univ_of_forall fun x => ?_
    rw [hjW, hlW]
    by_cases hS : x ∈ range fun v : S2 => c (v, 0)
    · obtain ⟨v, rfl⟩ := hS
      exact .inl (.inr (mem_range_self _))
    · exact (hu.symm ▸ hS : x ∈ P ∪ Q).imp .inl .inl
  · rw [hjW, hlW, himg, ← inter_union_distrib_right, hPQ.inter_eq, empty_union]
  · intro x hx
    obtain ⟨v, hv⟩ := Schoenflies.exists_eq_exp_log_norm_smul hx
    rw [hji x hx, hv, inversion_exp_smul, hlk _ (exp_smul_ne_zero _ _), hκc, hκc', neg_neg]
  · have hsph : ∀ {A : Type u} (i : E3 → A) (j : A → N.carrier) (κ : E3 → N.carrier),
        (∀ x, x ≠ 0 → j (i x) = κ x) → j '' (i '' sphere 0 1) = κ '' sphere 0 1 :=
      fun i j κ h => by
        rw [image_image]
        exact image_congr fun x hx => h x (ne_of_mem_sphere hx one_ne_zero)
    rintro (⟨⟨e⟩⟩ | ⟨⟨e⟩⟩)
    · rw [← image_polarChart_sphere hκc, ← hsph i j κ hji]
      exact boundsBall_of_summand e hi hj
    · rw [← hmid, ← image_polarChart_sphere (c := fun q : S2 × ℝ => c (q.1, -q.2)) hκc',
        ← hsph k l κ' hlk]
      exact boundsBall_of_summand e hk hl

/-- In a prime manifold every separating sphere bounds a ball. -/
theorem boundsBall_of_isPrime [CompactSpace N.carrier] [ConnectedSpace N.carrier]
    (hN : TopManifold.IsPrime N) (hc : IsOpenEmbedding c)
    (hsep : ¬IsPreconnected (range fun v : S2 => c (v, 0))ᶜ) :
    Manifold3.BoundsBall (range fun v : S2 => c (v, 0)) := by
  obtain ⟨A, B, -, hA, -, hB, hs, hball⟩ := exists_isConnectedSum_of_separating hc hsep
  exact hball (hN.2 A B hA hB hs)

end Sums

end KneserMilnor
