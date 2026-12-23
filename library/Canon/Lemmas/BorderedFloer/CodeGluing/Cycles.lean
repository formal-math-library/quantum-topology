/-
Cycles in the closure of a disc of faces bound sums of its faces.
-/
import Canon.Lemmas.BorderedFloer.CodeGluing.Euler
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Cycles in a disc

Let a union of faces of a code be connected, with a boundary and with Euler characteristic one.
The boundary map from faces to arcs is then injective and the one from arcs to crossings has a
range of codimension at most one, so by counting dimensions every cycle of arcs modulo two is the
boundary of a sum of the faces.

## Main statements

* `BorderedFloer.CodeGluing.exists_faces_of_cycle`: cycles in a disc are boundaries.
-/

namespace BorderedFloer.CodeGluing

open Finset Function HeegaardFloer FloerAnalysis.CodeDarts

variable {m : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {S : Finset (Fin m × ZMod 4)}

/-- One end of each arc in the closure of `S`. -/
noncomputable def arcReps (edge : Fin m × ZMod 4 → Fin m × ZMod 4)
    (S : Finset (Fin m × ZMod 4)) : Finset (Fin m × ZMod 4) :=
  (ends S).filter fun d => Fintype.equivFin _ d < Fintype.equivFin _ (edge d)

/-- The other ends are the partners of the chosen ones. -/
theorem image_edge_arcReps (hedge : ∀ d, edge (edge d) = d) (hne : ∀ d, edge d ≠ d)
    (hS : ∀ d, faceNext edge d ∈ S ↔ d ∈ S) :
    (arcReps edge S).image edge =
      (ends S).filter fun d => ¬ Fintype.equivFin _ d < Fintype.equivFin _ (edge d) := by
  ext d
  simp only [arcReps, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨c, ⟨hc, hlt⟩, rfl⟩
    exact ⟨edge_mem_ends hedge hS hc, by rw [hedge]; exact lt_asymm hlt⟩
  · rintro ⟨hd, hlt⟩
    refine ⟨edge d, ⟨edge_mem_ends hedge hS hd, ?_⟩, hedge d⟩
    rw [hedge]
    exact lt_of_le_of_ne (not_lt.1 hlt) fun e => hne d ((Fintype.equivFin _).injective e)

/-- A sum over the ends is a sum over arcs of sums over their two ends. -/
theorem sum_ends_eq (hedge : ∀ d, edge (edge d) = d) (hne : ∀ d, edge d ≠ d)
    (hS : ∀ d, faceNext edge d ∈ S ↔ d ∈ S) {A : Type*} [AddCommMonoid A]
    (f : Fin m × ZMod 4 → A) :
    ∑ d ∈ ends S, f d = ∑ d ∈ arcReps edge S, (f d + f (edge d)) := by
  rw [Finset.sum_add_distrib, ← Finset.sum_filter_add_sum_filter_not (ends S)
    (fun d => Fintype.equivFin _ d < Fintype.equivFin _ (edge d)),
    ← image_edge_arcReps hedge hne hS,
    Finset.sum_image fun a _ b _ e => by rw [← hedge a, e, hedge]]
  rfl

/-- The boundary of a sum of arcs. -/
noncomputable def arcBoundary (edge : Fin m × ZMod 4 → Fin m × ZMod 4)
    (S : Finset (Fin m × ZMod 4)) :
    (↥(arcReps edge S) → ZMod 2) →ₗ[ZMod 2] ↥(S.image Prod.fst) → ZMod 2 :=
  Matrix.mulVecLin (Matrix.of fun (v : ↥(S.image Prod.fst)) (d : ↥(arcReps edge S)) =>
    (if d.1.1 = v.1 then 1 else 0) + if (edge d.1).1 = v.1 then (1 : ZMod 2) else 0)

/-- The boundary of a symmetric function of the ends adds up its values at each crossing. -/
theorem arcBoundary_apply (hedge : ∀ d, edge (edge d) = d) (hne : ∀ d, edge d ≠ d)
    (hS : ∀ d, faceNext edge d ∈ S ↔ d ∈ S) {g : Fin m × ZMod 4 → ZMod 2}
    (hsymm : ∀ d, g (edge d) = g d) (hzero : ∀ d, d ∉ ends S → g d = 0)
    (v : ↥(S.image Prod.fst)) :
    arcBoundary edge S (fun d => g d.1) v = ∑ k, g (v.1, k) := by
  have h1 : ∑ k, g (v.1, k) = ∑ d ∈ ends S, if d.1 = v.1 then g d else 0 := by
    have h2 : (∑ d ∈ ends S, if d.1 = v.1 then g d else 0) = ∑ d, if d.1 = v.1 then g d else 0 :=
      Finset.sum_subset (Finset.subset_univ _) fun d _ hd => by rw [hzero d hd]; simp
    rw [h2, Fintype.sum_prod_type, Finset.sum_comm]
    simp
  rw [h1, sum_ends_eq hedge hne hS, ← Finset.sum_coe_sort, arcBoundary, Matrix.mulVecLin_apply]
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [hsymm, add_mul, ite_mul, ite_mul, one_mul, zero_mul]

/-- The corner function of a sum of faces. -/
noncomputable def cornerValue (edge : Fin m × ZMod 4 → Fin m × ZMod 4)
    (S : Finset (Fin m × ZMod 4)) (t : ↥(S.image (faceOf edge)) → ZMod 2)
    (c : Fin m × ZMod 4) : ZMod 2 :=
  if h : c ∈ S then t ⟨faceOf edge c, Finset.mem_image_of_mem _ h⟩ else 0

/-- It is constant on every face. -/
theorem cornerValue_faceNext (hedge : ∀ d, edge (edge d) = d)
    (hS : ∀ d, faceNext edge d ∈ S ↔ d ∈ S) (t : ↥(S.image (faceOf edge)) → ZMod 2)
    (d : Fin m × ZMod 4) :
    cornerValue edge S t (faceNext edge d) = cornerValue edge S t d := by
  have e : faceOf edge (faceNext edge d) = faceOf edge d :=
    faceOf_eq_of_mem hedge ((mem_faceOf_iff hedge).2 ⟨1, rfl⟩)
  by_cases h : d ∈ S
  · rw [cornerValue, cornerValue, dif_pos h, dif_pos ((hS d).2 h)]
    exact congrArg t (Subtype.ext e)
  · rw [cornerValue, cornerValue, dif_neg h, dif_neg (mt (hS d).1 h)]

/-- The boundary of a sum of faces, on the chosen ends. -/
noncomputable def faceBoundary (edge : Fin m × ZMod 4 → Fin m × ZMod 4)
    (S : Finset (Fin m × ZMod 4)) :
    (↥(S.image (faceOf edge)) → ZMod 2) →ₗ[ZMod 2] ↥(arcReps edge S) → ZMod 2 where
  toFun t d := cornerValue edge S t d.1 + cornerValue edge S t (d.1.1, d.1.2 - 1)
  map_add' s t := by
    funext d
    simp only [cornerValue, Pi.add_apply]
    split_ifs <;> abel
  map_smul' c t := by
    funext d
    simp only [cornerValue, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> ring

/-- **In a connected union of faces of Euler characteristic one with a boundary, every cycle
modulo two is the boundary of a sum of faces.** -/
theorem exists_faces_of_cycle (hedge : ∀ d, edge (edge d) = d) (hne : ∀ d, edge d ≠ d)
    (hS : ∀ d, faceNext edge d ∈ S ↔ d ∈ S) (hdisc : IsEmbeddedDisc edge S)
    (hbd : ∃ d, ¬ (d ∈ S ↔ (d.1, d.2 - 1) ∈ S))
    {z : Fin m × ZMod 4 → ZMod 2} (hsymm : ∀ d, z (edge d) = z d)
    (hzero : ∀ d, d ∉ ends S → z d = 0) (hcycle : ∀ p, ∑ k, z (p, k) = 0) :
    ∃ T : Fin m × ZMod 4 → ZMod 2, (∀ d, T (faceNext edge d) = T d) ∧ (∀ d, d ∉ S → T d = 0) ∧
      ∀ d, z d = T d + T (d.1, d.2 - 1) := by
  classical
  obtain ⟨hχ, -, d₀, hd₀, hgrow⟩ := hdisc
  have hconn := (iterate_grow_eq_iff_forall hd₀).1 hgrow
  have hflip : ∀ T : Fin m × ZMod 4 → ZMod 2, (∀ d, T (faceNext edge d) = T d) → ∀ d,
      T (edge d) + T ((edge d).1, (edge d).2 - 1) = T d + T (d.1, d.2 - 1) := fun T hT d => by
    have e : T (d.1, d.2 - 1) = T (edge d) := by
      rw [← hT (edge d), faceNext, hedge]
    rw [show ((edge d).1, (edge d).2 - 1) = faceNext edge d from rfl, hT, e, add_comm]
  have hback : ∀ g : Fin m × ZMod 4 → ZMod 2, (∀ d, g (edge d) = g d) →
      (∀ d, d ∉ ends S → g d = 0) → (∀ d ∈ arcReps edge S, g d = 0) → ∀ d, g d = 0 := by
    intro g hg hg0 hgr d
    by_cases hd : d ∈ ends S
    · by_cases hlt : Fintype.equivFin _ d < Fintype.equivFin _ (edge d)
      · exact hgr d (Finset.mem_filter.2 ⟨hd, hlt⟩)
      · have hd' : d ∈ (arcReps edge S).image edge := by
          rw [image_edge_arcReps hedge hne hS]
          exact Finset.mem_filter.2 ⟨hd, hlt⟩
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hd'
        rw [hg]
        exact hgr c hc
    · exact hg0 d hd
  have houtside : ∀ T : Fin m × ZMod 4 → ZMod 2, (∀ d, d ∉ S → T d = 0) →
      ∀ d, d ∉ ends S → T d + T (d.1, d.2 - 1) = 0 := fun T hT d hd => by
    simp only [ends, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hd
    rw [hT d hd.1, hT _ hd.2, add_zero]
  have hnotMem : ∀ t d, d ∉ S → cornerValue edge S t d = 0 := fun t d hd => dif_neg hd
  -- the faces inject
  have hinj : Injective (faceBoundary edge S) := by
    refine (injective_iff_map_eq_zero _).2 fun t ht => ?_
    have hT := cornerValue_faceNext hedge hS t
    have hall := hback (fun d => cornerValue edge S t d + cornerValue edge S t (d.1, d.2 - 1))
      (hflip _ hT) (houtside _ (hnotMem t)) fun d hd => congrFun ht ⟨d, hd⟩
    have heq : ∀ d : Fin m × ZMod 4,
        cornerValue edge S t d = cornerValue edge S t (d.1, d.2 - 1) := fun d =>
      CharTwo.add_eq_zero.1 (hall d)
    have hconst : ∀ a ∈ S, cornerValue edge S t a = cornerValue edge S t d₀ := by
      refine hconn (fun a => cornerValue edge S t a = cornerValue edge S t d₀) rfl
        fun a _ b _ hab ha => ?_
      rcases hab with e | e | e
      · rw [← ha, e, heq (b.1, b.2 + 1), add_sub_cancel_right]
      · rw [← ha, e, ← heq b]
      · rw [← ha, ← e, hT]
    have hzero₀ : cornerValue edge S t d₀ = 0 := by
      obtain ⟨d, hd⟩ := hbd
      by_cases hdS : d ∈ S
      · rw [← hconst d hdS, heq, hnotMem t _ fun h => hd (iff_of_true hdS h)]
      · have hd' : (d.1, d.2 - 1) ∈ S := by_contra fun h => hd (iff_of_false hdS h)
        rw [← hconst _ hd', ← heq, hnotMem t _ hdS]
    funext ⟨Φ, hΦ⟩
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hΦ
    have := (hconst c hc).trans hzero₀
    rwa [cornerValue, dif_pos hc] at this
  -- faces bound cycles
  have hle : LinearMap.range (faceBoundary edge S) ≤ LinearMap.ker (arcBoundary edge S) := by
    rintro _ ⟨t, rfl⟩
    refine LinearMap.mem_ker.2 (funext fun v => ?_)
    refine (arcBoundary_apply hedge hne hS (hflip _ (cornerValue_faceNext hedge hS t))
      (houtside _ (hnotMem t)) v).trans ?_
    rw [Finset.sum_add_distrib, Fintype.sum_equiv (Equiv.subRight (1 : ZMod 4))
      (fun k => cornerValue edge S t (v.1, k - 1)) (fun k => cornerValue edge S t (v.1, k))
      fun k => rfl]
    exact CharTwo.add_self_eq_zero _
  -- the boundaries of arcs fill a hyperplane
  let δ : ↥(S.image Prod.fst) → ↥(S.image Prod.fst) → ZMod 2 := fun v => Pi.single v 1
  let v₀ : ↥(S.image Prod.fst) := ⟨d₀.1, Finset.mem_image_of_mem _ hd₀⟩
  have hrange : ∀ v, δ v + δ v₀ ∈ LinearMap.range (arcBoundary edge S) := by
    have hQ : ∀ a ∈ S, ∀ v : ↥(S.image Prod.fst), v.1 = a.1 →
        δ v + δ v₀ ∈ LinearMap.range (arcBoundary edge S) := by
      refine hconn _ (fun v hv => ?_) fun a haS b _ hab ha v hv => ?_
      · rw [show v = v₀ from Subtype.ext hv, ZModModule.add_self]
        exact zero_mem _
      rcases hab with e | e | e
      · exact ha v (hv.trans (by rw [e]))
      · exact ha v (hv.trans (by rw [e]))
      · let u : ↥(S.image Prod.fst) := ⟨a.1, Finset.mem_image_of_mem _ haS⟩
        have hedgev : δ u + δ v ∈ LinearMap.range (arcBoundary edge S) := by
          let χ : Fin m × ZMod 4 → ZMod 2 := fun c => if c = a ∨ c = edge a then 1 else 0
          have hχsymm : ∀ c, χ (edge c) = χ c := fun c => if_congr ⟨fun h => h.symm.imp
              (fun h => by rw [← hedge c, h, hedge]) (fun h => by rw [← h, hedge]),
            fun h => h.symm.imp (fun h => by rw [h, hedge]) (fun h => by rw [h])⟩ rfl rfl
          have hχzero : ∀ c, c ∉ ends S → χ c = 0 := fun c hc => if_neg fun h => hc <| by
            have ha' : a ∈ ends S := Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl haS⟩
            rcases h with rfl | rfl
            · exact ha'
            · exact edge_mem_ends hedge hS ha'
          refine ⟨fun d => χ d.1, funext fun w => ?_⟩
          rw [arcBoundary_apply hedge hne hS hχsymm hχzero]
          have hb : (edge a).1 = b.1 := show (faceNext edge a).1 = b.1 by rw [e]
          have hsplit : ∀ c, (if c = a ∨ c = edge a then (1 : ZMod 2) else 0) =
              (if c = a then 1 else 0) + if c = edge a then 1 else 0 := fun c => by
            by_cases hc : c = a <;> simp [hc, (hne a).symm]
          have hval : ∀ c : Fin m × ZMod 4,
              (∑ k, if (w.1, k) = c then (1 : ZMod 2) else 0) = if w.1 = c.1 then 1 else 0 := by
            intro c
            by_cases hw : w.1 = c.1 <;> simp [Prod.ext_iff, hw]
          simp only [χ, hsplit, Finset.sum_add_distrib, hval, Pi.add_apply, δ, u, Pi.single_apply,
            Subtype.ext_iff, hv, hb]
        have := add_mem hedgev (ha u rfl)
        rwa [show δ u + δ v + (δ u + δ v₀) = δ v + δ v₀ from by
          linear_combination (norm := abel) ZModModule.add_self (δ u)] at this
    intro v
    obtain ⟨a, ha, hav⟩ := Finset.mem_image.1 v.2
    exact hQ a ha v hav.symm
  have htop : LinearMap.range (arcBoundary edge S) ⊔ Submodule.span (ZMod 2) {δ v₀} = ⊤ := by
    refine eq_top_iff.2 fun f _ => ?_
    rw [pi_eq_sum_univ' f]
    refine sum_mem fun v _ => Submodule.smul_mem _ _ ?_
    have := Submodule.add_mem_sup (hrange v)
      (Submodule.mem_span_singleton_self (R := ZMod 2) (δ v₀))
    rwa [add_assoc, ZModModule.add_self, add_zero] at this
  have hrank : (S.image Prod.fst).card ≤
      Module.finrank (ZMod 2) (LinearMap.range (arcBoundary edge S)) + 1 := by
    have h1 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {δ v₀}) ≤ 1 :=
      (finrank_span_le_card _).trans (by simp)
    have h2 := Submodule.finrank_add_le_finrank_add_finrank (LinearMap.range (arcBoundary edge S))
      (Submodule.span (ZMod 2) {δ v₀})
    rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h2
    omega
  have hker := (arcBoundary edge S).finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hker
  have hhalf : (ends S).card = 2 * (arcReps edge S).card := by
    rw [Finset.card_eq_sum_ones, sum_ends_eq hedge hne hS, Finset.sum_const, smul_eq_mul, mul_comm]
  have himage : LinearMap.range (faceBoundary edge S) = LinearMap.ker (arcBoundary edge S) := by
    refine Submodule.eq_of_le_of_finrank_le hle ?_
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    rw [ends] at hhalf
    omega
  have hz : (fun d : ↥(arcReps edge S) => z d.1) ∈ LinearMap.ker (arcBoundary edge S) :=
    LinearMap.mem_ker.2 (funext fun v =>
      (arcBoundary_apply hedge hne hS hsymm hzero v).trans (hcycle v.1))
  obtain ⟨t, ht⟩ := himage ▸ hz
  have hT := cornerValue_faceNext hedge hS t
  refine ⟨cornerValue edge S t, hT, hnotMem t, fun d => CharTwo.add_eq_zero.1 ?_⟩
  refine hback (fun d => z d + (cornerValue edge S t d + cornerValue edge S t (d.1, d.2 - 1)))
    (fun c => ?_) (fun c hc => ?_) (fun c hc => ?_) d
  · rw [hsymm, hflip _ hT]
  · rw [hzero c hc, houtside _ (hnotMem t) c hc, add_zero]
  · exact CharTwo.add_eq_zero.2 (congrFun ht ⟨c, hc⟩).symm

end BorderedFloer.CodeGluing
