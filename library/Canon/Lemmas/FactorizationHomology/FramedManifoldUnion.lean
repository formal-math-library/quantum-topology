import Canon.Lemmas.FactorizationHomology.FramedManifoldEmbedding
import Mathlib.Topology.Constructions.SumProd

/-!
# A framed manifold as the disjoint union of two disjoint open parts

## Main definitions and results

* `FactorizationHomology.Emb1.ofPart`: the inclusion of the part of a framed manifold over an
  open set in the part over a larger one.
* `FactorizationHomology.FramedManifold.sumParts`: the part over the union of two disjoint open
  sets is homeomorphic to the sum of the two parts.
* `FactorizationHomology.Emb1.existsUnique_glueParts`: framed embeddings of the two parts with disjoint
  images extend to exactly one framed embedding of their union.
-/

open Topology
open scoped ContDiff unitInterval

noncomputable section

namespace FactorizationHomology

variable {n : ℕ}

namespace FramedManifold

theorem support_restrict_subset (M : FramedManifold n) {U W : Set (Inf n)} (hU : IsOpen U)
    (hW : IsOpen W) (h : U ⊆ W) : (M.restrict U hU).support ⊆ (M.restrict W hW).support :=
  fun _ hy => (M.mem_support_restrict_iff hW _).2
    ((M.mem_support_restrict_iff hU _).1 hy |>.imp_right fun hy' => h hy')

theorem isOpenEmbedding_inclusion_restrict (M : FramedManifold n) {U W : Set (Inf n)}
    (hU : IsOpen U) (hW : IsOpen W) (h : U ⊆ W) :
    IsOpenEmbedding (Set.inclusion (M.support_restrict_subset hU hW h)) := by
  refine ⟨IsEmbedding.inclusion _, ?_⟩
  have : Set.range (Set.inclusion (M.support_restrict_subset hU hW h)) = Subtype.val ⁻¹' U := by
    rw [Set.range_inclusion]
    ext y
    exact ⟨fun hy => ((M.mem_support_restrict_iff hU _).1 hy).2,
      fun hy => (M.mem_support_restrict_iff hU _).2 ⟨((M.mem_support_restrict_iff hW _).1 y.2).1, hy⟩⟩
  rw [this]
  exact hU.preimage continuous_subtype_val

end FramedManifold

/-- The inclusion of the part of a framed manifold over an open set in the part over a larger
open set. -/
def Emb1.ofPart (M : FramedManifold n) {U W : Set (Inf n)} (hU : IsOpen U) (hW : IsOpen W)
    (h : U ⊆ W) :
    Emb1 (Sum.inr (M.restrict U hU) : Piece n) (Sum.inr (M.restrict W hW)) :=
  Emb1.incl _ _ (fun _ hg => ⟨hg.1, h hg.2⟩) (M.isOpenEmbedding_inclusion_restrict hU hW h)

theorem Emb1.ofPart_path_apply (M : FramedManifold n) {U W : Set (Inf n)} (hU : IsOpen U)
    (hW : IsOpen W) (h : U ⊆ W) (q : (M.restrict U hU).support × I) :
    (Emb1.ofPart M hU hW h).path q = 1 := rfl

namespace FramedManifold

variable (M : FramedManifold n) {U V : Set (Inf n)} (hU : IsOpen U) (hV : IsOpen V)
  (hUV : Disjoint U V)

/-- The map from the sum of the parts over `U` and `V` to the part over `U ∪ V`. -/
def sumPartsMap :
    (M.restrict U hU).support ⊕ (M.restrict V hV).support →
      (M.restrict (U ∪ V) (hU.union hV)).support :=
  Sum.elim (Emb1.ofPart M hU (hU.union hV) Set.subset_union_left).map
    (Emb1.ofPart M hV (hU.union hV) Set.subset_union_right).map

include hUV in
theorem isHomeomorph_sumPartsMap : IsHomeomorph (M.sumPartsMap hU hV) := by
  refine ⟨continuous_sum_dom.2 ⟨ContinuousMap.continuous _, ContinuousMap.continuous _⟩,
    isOpenMap_sum.2 ⟨(Emb1.ofPart M hU _ Set.subset_union_left).isOpenEmbedding_map.isOpenMap,
      (Emb1.ofPart M hV _ Set.subset_union_right).isOpenEmbedding_map.isOpenMap⟩, ?_, ?_⟩
  · rintro (a | a) (b | b) hab <;> have hab' : (a : Inf n) = b := (congrArg Subtype.val hab :)
    · exact congrArg Sum.inl (Subtype.ext hab')
    · exact (Set.disjoint_left.1 hUV ((M.mem_support_restrict_iff hU _).1 a.2).2
        (hab' ▸ ((M.mem_support_restrict_iff hV _).1 b.2).2)).elim
    · exact (Set.disjoint_left.1 hUV (hab' ▸ ((M.mem_support_restrict_iff hU _).1 b.2).2)
        ((M.mem_support_restrict_iff hV _).1 a.2).2).elim
    · exact congrArg Sum.inr (Subtype.ext hab')
  · intro y
    obtain ⟨hy, hy'⟩ := (M.mem_support_restrict_iff (hU.union hV) _).1 y.2
    rcases hy' with h | h
    · exact ⟨Sum.inl ⟨y, (M.mem_support_restrict_iff hU _).2 ⟨hy, h⟩⟩, Subtype.ext rfl⟩
    · exact ⟨Sum.inr ⟨y, (M.mem_support_restrict_iff hV _).2 ⟨hy, h⟩⟩, Subtype.ext rfl⟩

/-- The part over the union of two disjoint open sets is the sum of the two parts. -/
def sumParts :
    (M.restrict U hU).support ⊕ (M.restrict V hV).support ≃ₜ
      (M.restrict (U ∪ V) (hU.union hV)).support :=
  (M.isHomeomorph_sumPartsMap hU hV hUV).homeomorph

theorem sumParts_apply (q : (M.restrict U hU).support ⊕ (M.restrict V hV).support) :
    M.sumParts hU hV hUV q = M.sumPartsMap hU hV q := rfl

theorem sumParts_symm_of_mem_left (q : (M.restrict (U ∪ V) (hU.union hV)).support)
    (h : (q : Inf n) ∈ U) :
    (M.sumParts hU hV hUV).symm q = Sum.inl ⟨q, (M.mem_support_restrict_iff hU _).2
      ⟨((M.mem_support_restrict_iff (hU.union hV) _).1 q.2).1, h⟩⟩ := by
  rw [Homeomorph.symm_apply_eq]
  rfl

theorem sumParts_symm_of_mem_right (q : (M.restrict (U ∪ V) (hU.union hV)).support)
    (h : (q : Inf n) ∈ V) :
    (M.sumParts hU hV hUV).symm q = Sum.inr ⟨q, (M.mem_support_restrict_iff hV _).2
      ⟨((M.mem_support_restrict_iff (hU.union hV) _).1 q.2).1, h⟩⟩ := by
  rw [Homeomorph.symm_apply_eq]
  rfl

end FramedManifold

namespace Emb1

variable {M : FramedManifold n} {U V : Set (Inf n)} {hU : IsOpen U} {hV : IsOpen V}
  (hUV : Disjoint U V) {Q : Piece n}

/-- The map of the glued embedding. -/
def gluePartsMap (a : Emb1 (Sum.inr (M.restrict U hU) : Piece n) Q)
    (b : Emb1 (Sum.inr (M.restrict V hV) : Piece n) Q) :
    C((M.restrict (U ∪ V) (hU.union hV)).support, Q.pts) :=
  ⟨Sum.elim a.map b.map ∘ (M.sumParts hU hV hUV).symm,
    (a.map.continuous.sumElim b.map.continuous).comp (Homeomorph.continuous _)⟩

/-- The paths of the glued embedding. -/
def gluePartsPath (a : Emb1 (Sum.inr (M.restrict U hU) : Piece n) Q)
    (b : Emb1 (Sum.inr (M.restrict V hV) : Piece n) Q) :
    C((M.restrict (U ∪ V) (hU.union hV)).support × I, GLn n) :=
  ⟨fun q => Sum.elim a.path b.path
      (Homeomorph.sumProdDistrib ((M.sumParts hU hV hUV).symm q.1, q.2)),
    (a.path.continuous.sumElim b.path.continuous).comp
      ((Homeomorph.continuous _).comp
        (((Homeomorph.continuous _).comp continuous_fst).prodMk continuous_snd))⟩

/-- The map of points and the paths of the glued embedding form a framed embedding. -/
theorem isEmb1_glueParts (a : Emb1 (Sum.inr (M.restrict U hU) : Piece n) Q)
    (b : Emb1 (Sum.inr (M.restrict V hV) : Piece n) Q)
    (hab : Disjoint (Set.range a.map) (Set.range b.map)) :
    IsEmb1 (Sum.inr (M.restrict (U ∪ V) (hU.union hV))) Q (gluePartsMap hUV a b)
      (gluePartsPath hUV a b) := by
  refine ⟨?_, fun p => ?_, fun r O f g hO hf hg => ?_⟩
  · have h : IsOpenEmbedding (Sum.elim a.map b.map) :=
      IsOpenEmbedding.of_continuous_injective_isOpenMap
        (a.map.continuous.sumElim b.map.continuous)
        (a.injective_map.sumElim b.injective_map fun x y hxy =>
          Set.disjoint_left.1 hab ⟨x, rfl⟩ ⟨y, hxy.symm⟩)
        (isOpenMap_sum.2 ⟨a.isOpenEmbedding_map.isOpenMap, b.isOpenEmbedding_map.isOpenMap⟩)
    exact h.comp (Homeomorph.isOpenEmbedding _)
  · change Sum.elim a.path b.path
      (Homeomorph.sumProdDistrib ((M.sumParts hU hV hUV).symm p, (0 : I))) = 1
    rcases (M.sumParts hU hV hUV).symm p with x | x
    · exact a.2.2.1 x
    · exact b.2.2.1 x
  classical
  have hfc : ContinuousOn (fun y => toInf r n (f y)) O :=
    (continuous_toInf r n).comp_continuousOn hf.continuousOn
  have hgy : ∀ y : O, ((g y : Inf n)) = toInf r n (f y) := hg
  let OU := O ∩ (fun y => toInf r n (f y)) ⁻¹' U
  let OV := O ∩ (fun y => toInf r n (f y)) ⁻¹' V
  have hOU : IsOpen OU := hfc.isOpen_inter_preimage hO hU
  have hOV : IsOpen OV := hfc.isOpen_inter_preimage hO hV
  have hW : ∀ y : O, (g y : Inf n) ∈ U ∪ V := fun y =>
    ((M.mem_support_restrict_iff (hU.union hV) _).1 (g y).2).2
  let gU : OU → (M.restrict U hU).support := fun y => ⟨g ⟨y, y.2.1⟩,
    (M.mem_support_restrict_iff hU _).2
      ⟨((M.mem_support_restrict_iff (hU.union hV) _).1 (g _).2).1, (hgy _).symm ▸ y.2.2⟩⟩
  let gV : OV → (M.restrict V hV).support := fun y => ⟨g ⟨y, y.2.1⟩,
    (M.mem_support_restrict_iff hV _).2
      ⟨((M.mem_support_restrict_iff (hU.union hV) _).1 (g _).2).1, (hgy _).symm ▸ y.2.2⟩⟩
  obtain ⟨s, fa, hfa, ha⟩ :=
    a.2.2.2 r OU f gU hOU (hf.mono Set.inter_subset_left) fun y => hgy ⟨y, y.2.1⟩
  obtain ⟨s', fb, hfb, hb⟩ :=
    b.2.2.2 r OV f gV hOV (hf.mono Set.inter_subset_left) fun y => hgy ⟨y, y.2.1⟩
  let f' : (Fin n → ℝ) → (Fin (max s s') → ℝ) × (Fin n → ℝ) := fun y =>
    if y ∈ OU then padCLM s (max s s') n (fa y) else padCLM s' (max s s') n (fb y)
  have hnot : ∀ y ∈ OV, y ∉ OU := fun y hy hy' => Set.disjoint_left.1 hUV hy'.2 hy.2
  have hevU : ∀ y ∈ OU, f' =ᶠ[𝓝 y] padCLM s (max s s') n ∘ fa := fun y hy =>
    Filter.eventually_of_mem (hOU.mem_nhds hy) fun z hz => if_pos hz
  have hevV : ∀ y ∈ OV, f' =ᶠ[𝓝 y] padCLM s' (max s s') n ∘ fb := fun y hy =>
    Filter.eventually_of_mem (hOV.mem_nhds hy) fun z hz => if_neg (hnot z hz)
  have hcases : ∀ y : O, (y : Fin n → ℝ) ∈ OU ∨ (y : Fin n → ℝ) ∈ OV := fun y =>
    (hW y).imp (fun h => ⟨y.2, show toInf r n (f y) ∈ U by rwa [← hgy y]⟩)
      fun h => ⟨y.2, show toInf r n (f y) ∈ V by rwa [← hgy y]⟩
  refine ⟨max s s', f', fun y hy => ?_, fun y => ?_⟩
  · rcases hcases ⟨y, hy⟩ with h | h
    · exact ((((padCLM s _ n).contDiff.contDiffAt).comp y
        (hfa.contDiffAt (hOU.mem_nhds h))).congr_of_eventuallyEq (hevU y h)).contDiffWithinAt
    · exact ((((padCLM s' _ n).contDiff.contDiffAt).comp y
        (hfb.contDiffAt (hOV.mem_nhds h))).congr_of_eventuallyEq (hevV y h)).contDiffWithinAt
  · rcases hcases y with h | h
    · have hyU : (g y : Inf n) ∈ U := (hgy y).symm ▸ h.2
      have hm : gluePartsMap hUV a b (g y) = a.map (gU ⟨y, h⟩) :=
        congrArg (Sum.elim a.map b.map) (M.sumParts_symm_of_mem_left hU hV hUV (g y) hyU)
      have hp : gluePartsPath hUV a b (g y, 1) = a.path (gU ⟨y, h⟩, 1) :=
        congrArg (fun q => Sum.elim a.path b.path (Homeomorph.sumProdDistrib (q, (1 : I))))
          (M.sumParts_symm_of_mem_left hU hV hUV (g y) hyU)
      have hd := ((padCLM s (max s s') n).hasFDerivAt.comp y.1
        ((hfa.contDiffAt (hOU.mem_nhds h)).differentiableAt
          (by simp)).hasFDerivAt).congr_of_eventuallyEq (hevU y h)
      refine ⟨?_, fun v w hw => ?_⟩
      · rw [hm, (hevU y h).eq_of_nhds, Function.comp_apply, toInf_padCLM (le_max_left _ _)]
        exact (ha ⟨y, h⟩).1
      · rw [hm, hp, hd.fderiv, ContinuousLinearMap.comp_apply, toInf_padCLM (le_max_left _ _)]
        exact (ha ⟨y, h⟩).2 v w ⟨hw.1, hyU⟩
    · have hyV : (g y : Inf n) ∈ V := (hgy y).symm ▸ h.2
      have hm : gluePartsMap hUV a b (g y) = b.map (gV ⟨y, h⟩) :=
        congrArg (Sum.elim a.map b.map) (M.sumParts_symm_of_mem_right hU hV hUV (g y) hyV)
      have hp : gluePartsPath hUV a b (g y, 1) = b.path (gV ⟨y, h⟩, 1) :=
        congrArg (fun q => Sum.elim a.path b.path (Homeomorph.sumProdDistrib (q, (1 : I))))
          (M.sumParts_symm_of_mem_right hU hV hUV (g y) hyV)
      have hd := ((padCLM s' (max s s') n).hasFDerivAt.comp y.1
        ((hfb.contDiffAt (hOV.mem_nhds h)).differentiableAt
          (by simp)).hasFDerivAt).congr_of_eventuallyEq (hevV y h)
      refine ⟨?_, fun v w hw => ?_⟩
      · rw [hm, (hevV y h).eq_of_nhds, Function.comp_apply, toInf_padCLM (le_max_right _ _)]
        exact (hb ⟨y, h⟩).1
      · rw [hm, hp, hd.fderiv, ContinuousLinearMap.comp_apply, toInf_padCLM (le_max_right _ _)]
        exact (hb ⟨y, h⟩).2 v w ⟨hw.1, hyV⟩

include hUV in
/-- Framed embeddings of two disjoint open parts of a framed manifold in a piece with disjoint
images are the restrictions of exactly one framed embedding of the union of the parts, and a
framed embedding of the union restricts to embeddings with disjoint images. -/
theorem existsUnique_glueParts (a : Emb1 (Sum.inr (M.restrict U hU) : Piece n) Q)
    (b : Emb1 (Sum.inr (M.restrict V hV) : Piece n) Q)
    (hab : Disjoint (Set.range a.map) (Set.range b.map)) :
    ∃! e : Emb1 (Sum.inr (M.restrict (U ∪ V) (hU.union hV)) : Piece n) Q,
      e.comp (ofPart M hU (hU.union hV) Set.subset_union_left) = a ∧
        e.comp (ofPart M hV (hU.union hV) Set.subset_union_right) = b := by
  let e : Emb1 (Sum.inr (M.restrict (U ∪ V) (hU.union hV)) : Piece n) Q :=
    ⟨(gluePartsMap hUV a b, gluePartsPath hUV a b), isEmb1_glueParts hUV a b hab⟩
  have hl : ∀ x : (M.restrict U hU).support, (M.sumParts hU hV hUV).symm
      ((ofPart M hU (hU.union hV) Set.subset_union_left).map x) = Sum.inl x := fun x =>
    (M.sumParts hU hV hUV).symm_apply_apply (Sum.inl x)
  have hr : ∀ x : (M.restrict V hV).support, (M.sumParts hU hV hUV).symm
      ((ofPart M hV (hU.union hV) Set.subset_union_right).map x) = Sum.inr x := fun x =>
    (M.sumParts hU hV hUV).symm_apply_apply (Sum.inr x)
  refine ⟨e, ⟨ext (ContinuousMap.ext fun x => congrArg (Sum.elim a.map b.map) (hl x))
      (ContinuousMap.ext fun q => ?_),
    ext (ContinuousMap.ext fun x => congrArg (Sum.elim a.map b.map) (hr x))
      (ContinuousMap.ext fun q => ?_)⟩, fun e' he' => ?_⟩
  · obtain ⟨x, t⟩ := q
    rw [comp_path_apply, ofPart_path_apply, mul_one]
    exact congrArg (fun q => Sum.elim a.path b.path (Homeomorph.sumProdDistrib (q, t))) (hl x)
  · obtain ⟨x, t⟩ := q
    rw [comp_path_apply, ofPart_path_apply, mul_one]
    exact congrArg (fun q => Sum.elim a.path b.path (Homeomorph.sumProdDistrib (q, t))) (hr x)
  · refine ext (ContinuousMap.ext fun x => ?_) (ContinuousMap.ext fun q => ?_)
    · obtain ⟨(z | z), rfl⟩ := (M.sumParts hU hV hUV).surjective x
      · exact (congrArg (fun ε => ε.map z) he'.1).trans
          (congrArg (Sum.elim a.map b.map)
            ((M.sumParts hU hV hUV).symm_apply_apply (Sum.inl z))).symm
      · exact (congrArg (fun ε => ε.map z) he'.2).trans
          (congrArg (Sum.elim a.map b.map)
            ((M.sumParts hU hV hUV).symm_apply_apply (Sum.inr z))).symm
    · obtain ⟨x, t⟩ := q
      obtain ⟨(z | z), rfl⟩ := (M.sumParts hU hV hUV).surjective x
      · change _ = Sum.elim a.path b.path (Homeomorph.sumProdDistrib (_, t))
        rw [(M.sumParts hU hV hUV).symm_apply_apply]
        change _ = a.path (z, t)
        rw [← he'.1, comp_path_apply, ofPart_path_apply, mul_one]
        rfl
      · change _ = Sum.elim a.path b.path (Homeomorph.sumProdDistrib (_, t))
        rw [(M.sumParts hU hV hUV).symm_apply_apply]
        change _ = b.path (z, t)
        rw [← he'.2, comp_path_apply, ofPart_path_apply, mul_one]
        rfl

end Emb1

end FactorizationHomology
