/-
A tubed surface of two halves collapsed onto one half.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.DoubledHalves
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Lemmas.FundamentalGroup.VanKampen

/-!
# A tubed surface collapsed onto a half

Tubed along a strand, a surface of two halves is their union with an annulus.  Killing the second
half and the circle at the end of the tube on the first maps its group to that of the first half
with this circle killed.

## Main results

* `CyclicSurgery.Split.DoubledHalves.exists_halfCollapse`: the homomorphism.
-/

open Set Function Topology FundamentalGroup
open Path.Homotopic.Quotient renaming mk → qmk

noncomputable section

namespace CyclicSurgery.Split

variable {M : Type} [TopologicalSpace M] (S : Split M)

/-- A loop that runs along a circle lies in the kernel of that circle, at any base point. -/
theorem cast_map_mem_circleKernel {A : Set M} {L : Set ℕ} {k : ℕ} (hk : k ∈ L)
    (f : C(Circle, A)) (hf : ∀ u, (f u : M) = S.circle k u) {p : A} {y : Circle} (h : p = f y)
    (q : Path y y) :
    fromPath (qmk ((q.map f.continuous).cast h h)) ∈ S.circleKernel p L := by
  subst h
  refine Subgroup.subset_normalClosure ⟨k, hk, f, hf, y, Path.refl _, q, congrArg fromPath ?_⟩
  simp

namespace DoubledHalves

variable {S} (H : S.DoubledHalves)

/-- **The collapse onto the first half.** The loops of the second half die and those of the first
keep their classes modulo the killed circles, among them the end of the tube. -/
theorem exists_halfCollapse [T2Space M] (i : ℕ) {L : Set ℕ} (hL : 2 * i + 1 ∈ L)
    (x : S.tubedAt (2 * i + 1)) :
    ∃ (p : H.half true) (χ : FundamentalGroup (S.tubedAt (2 * i + 1)) x →*
        FundamentalGroup (H.half true) p ⧸ S.circleKernel p L),
      (∀ g : C(Circle, S.tubedAt (2 * i + 1)), (∀ u, (g u : M) ∈ H.half false) →
        ∀ y, RepresentsLoop y g → χ y = 1) ∧
      ∀ (g : C(Circle, S.tubedAt (2 * i + 1))) (g' : C(Circle, H.half true)),
        (∀ u, (g' u : M) = g u) → ∀ y c, RepresentsLoop y g → RepresentsLoop c g' →
          IsConj (χ y) (QuotientGroup.mk c) := by
  classical
  have h := H.annulusHalves i
  generalize 2 * i + 1 = l at hL x h ⊢
  obtain ⟨G, -, hG1, -, hGfix, hGtube⟩ := h.exists_push
  have hdisj : ∀ {m : M}, m ∈ H.half true → m ∉ H.half false := fun hm =>
    disjoint_left.1 H.disjoint hm
  let U : Set (S.tubedAt l) := {y | (y : M) ∉ H.half false}
  let V : Set (S.tubedAt l) := {y | (y : M) ∉ H.half true}
  -- the retraction of the part off the second half, along the annulus onto the circle
  let r : C(U, H.half true) :=
    ⟨fun y => ⟨G (1, y), hG1 y⟩, (continuous_subtype_val.comp
      (G.continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  let γ : C(Circle, H.half true) := h.leftCircle
  have hγ : Injective γ := fun u v e => congrArg Prod.fst
    (S.injOn_tubeMap l (x₁ := (u, (l : ℝ))) ⟨trivial, by simp⟩ (x₂ := (v, (l : ℝ)))
      ⟨trivial, by simp⟩ (congrArg Subtype.val e))
  have hrange : ∀ y : ↥(U ∩ V), r ⟨y.1, y.2.1⟩ ∈ range γ := fun ⟨y, hb, ha⟩ => by
    obtain ⟨z, rfl⟩ := h.exists_tubePoint_eq y ha hb
    refine ⟨z.1, Subtype.ext ?_⟩
    show S.circle l z.1 = (G (1, ⟨S.tubePoint z, hb⟩) : M)
    rw [hGtube, ← h.coe_tubePoint_height]
    exact congrArg (fun t => (S.tubePoint (z.1, t) : M)) (Subtype.ext (by simp))
  let e := (γ.continuous.isClosedEmbedding hγ).isEmbedding.toHomeomorph
  let π : C(↥(U ∩ V), Circle) := ⟨fun y => e.symm ⟨_, hrange y⟩,
    e.symm.continuous.comp ((r.continuous.comp (continuous_inclusion inter_subset_left)).subtype_mk
      hrange)⟩
  have hrπ : ∀ y : ↥(U ∩ V), r ⟨y.1, y.2.1⟩ = γ (π y) := fun y =>
    (congrArg Subtype.val (e.apply_symm_apply ⟨_, hrange y⟩)).symm
  -- the homomorphism at a point of the open annulus
  obtain ⟨w, hwU, hwV⟩ := h.isPathConnected_inter.nonempty
  set p : H.half true := r ⟨w, hwU⟩
  set N := S.circleKernel p L
  let f : FundamentalGroup U ⟨w, hwU⟩ →* FundamentalGroup (H.half true) p ⧸ N :=
    (QuotientGroup.mk' N).comp (FundamentalGroup.map r ⟨w, hwU⟩)
  obtain ⟨φ, ⟨hU, hV⟩, -⟩ := existsUnique_monoidHom_of_isOpen_union (U := U) (V := V)
    ((H.isClosed false).isOpen_compl.preimage continuous_subtype_val)
    ((H.isClosed true).isOpen_compl.preimage continuous_subtype_val)
    (eq_univ_of_forall fun y => by
      by_cases hy : (y : M) ∈ H.half false
      · exact .inr fun hm => hdisj hm hy
      · exact .inl hy)
    h.isPathConnected_compl_right h.symm.isPathConnected_compl_right h.isPathConnected_inter
    hwU hwV f 1 fun c => by
      obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective c
      refine (QuotientGroup.eq_one_iff _).2 ?_
      show fromPath (qmk ((q.map (continuous_inclusion inter_subset_left)).map r.continuous)) ∈ N
      convert S.cast_map_mem_circleKernel hL γ (fun u => rfl) (hrπ ⟨w, hwU, hwV⟩)
        (q.map π.continuous) using 3
      exact Path.ext (funext fun t => hrπ (q t))
  have : PathConnectedSpace U :=
    isPathConnected_iff_pathConnectedSpace.1 h.isPathConnected_compl_right
  have : PathConnectedSpace V :=
    isPathConnected_iff_pathConnectedSpace.1 h.symm.isPathConnected_compl_right
  have := isPathConnected_iff_pathConnectedSpace.1 h.isPathConnected_tubedAt
  set q := PathConnectedSpace.somePath x w
  refine ⟨p, φ.comp (fundamentalGroupMulEquivOfPath q).toMonoidHom,
    fun g hg y hy => ?_, fun g g' hgg y c hy hc => ?_⟩
  · let gV : C(Circle, V) :=
      ⟨fun u => ⟨g u, fun hm => hdisj hm (hg u)⟩, g.continuous.subtype_mk _⟩
    obtain ⟨z, hz⟩ := exists_representsLoop (⟨w, hwV⟩ : V) gV
    obtain ⟨a, ha⟩ := isConj_iff.1 ((hz.map ⟨Subtype.val, continuous_subtype_val⟩).isConj
      (γ := g) ((representsLoop_mulEquivOfPath_iff q).2 hy))
    show φ (fundamentalGroupMulEquivOfPath q y) = 1
    have hz1 : φ (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ ⟨w, hwV⟩ z) = 1 :=
      DFunLike.congr_fun hV z
    rw [← ha, map_mul, map_mul, map_inv]
    erw [hz1]
    rw [mul_one, mul_inv_cancel]
  · let gU : C(Circle, U) :=
      ⟨fun u => ⟨g u, hdisj (hgg u ▸ (g' u).2)⟩, g.continuous.subtype_mk _⟩
    obtain ⟨z, hz⟩ := exists_representsLoop (⟨w, hwU⟩ : U) gU
    have h1 := φ.map_isConj ((hz.map ⟨Subtype.val, continuous_subtype_val⟩).isConj
      (γ := g) ((representsLoop_mulEquivOfPath_iff q).2 hy))
    have hz1 : φ (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ ⟨w, hwU⟩ z) = f z :=
      DFunLike.congr_fun hU z
    erw [hz1] at h1
    have hrg : r.comp gU = g' := ContinuousMap.ext fun u => Subtype.ext
      ((congrArg Subtype.val (hGfix 1 (gU u) (hgg u ▸ (g' u).2))).trans (hgg u).symm)
    exact h1.symm.trans ((QuotientGroup.mk' N).map_isConj ((hrg ▸ hz.map r).isConj hc))

end DoubledHalves

end CyclicSurgery.Split

end
