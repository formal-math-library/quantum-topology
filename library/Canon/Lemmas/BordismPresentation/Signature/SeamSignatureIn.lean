/-
The signature of a closed manifold made of two bounding manifolds, and of its cuts along the seam.
-/
import Canon.Lemmas.BordismPresentation.Signature.SignatureIn
import Canon.Lemmas.Bordism.SignatureInvariance
import Canon.Bordism.TwoGluing
import Canon.Lemmas.BordismPresentation.Signature.PieceGluing.SeamTriple

/-!
# The signature of a closed manifold made of two bounding manifolds

A closed oriented 4-manifold `V = W ∪ -W'` glued along the boundaries has as signature the
difference of the signatures of `W` and `W'`.  It has the signature of each open part `U` which
with the two-sided collar of the seam covers `V` and contains one level of the collar; for
instance `U` may be `V` slit along a closed part of the seam.

## Main results

* `BordismPresentation.SignatureLayer.signatureIn_univ_eq_sub_of_isSeamGluing`.
* `BordismPresentation.SignatureLayer.signatureIn_compl_seam_eq`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Module AlgebraicTopology BordismB

noncomputable section

namespace BordismPresentation.SignatureLayer

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  {o : Manifold.Orientation I P} {P' : Type} [TopologicalSpace P'] [ChartedSpace H P']
  [IsManifold I ∞ P'] {o' : Manifold.Orientation I P'}
  {W : Bounding I P o} {W' : Bounding I P' o'} {φ : P ≃ₘ^∞⟮I, I⟯ P'}
  {V : Type} [TopologicalSpace V] [T2Space V] [CompactSpace V]
  [ChartedSpace (ModelProd (EuclideanHalfSpace 1) H) V] [IsManifold ((𝓡∂ 1).prod I) ∞ V]
  {oV : Manifold.Orientation ((𝓡∂ 1).prod I) V} {k : W.carrier → V} {k' : W'.carrier → V}
  (h : IsSeamGluing ((𝓡∂ 1).prod I) I W.collar (W'.collar ∘ Prod.map id φ) W.orientation
    (-W'.orientation) oV k k')

/-- The points of the interior are off the end of the collar. -/
theorem notMem_collar_image_of_mem_core (W : Bounding I P o) {w : W.carrier} (hw : w ∈ W.core) :
    w ∉ W.collar '' {p | p.1.1 0 = 0} := fun hm => hw (W.boundary_eq.ge hm)

include h

omit [T2Space V] [CompactSpace V] in
/-- The two-sided collar of the seam is an open embedding. -/
theorem isOpenEmbedding_seamBicollar_closed :
    Topology.IsOpenEmbedding (seamBicollar W.collar (W'.collar ∘ Prod.map id φ) k k') :=
  Signature.isOpenEmbedding_seamBicollar_of_isSeamGluing h W.isLocalDiffeomorph_collar
    W.injective_collar
    (((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).prodCongr
      φ).isLocalDiffeomorph_comp_diffeomorph_iff.2 W'.isLocalDiffeomorph_collar)
    (W'.injective_collar.comp (injective_id.prodMap φ.injective))

omit h [TopologicalSpace V] [T2Space V] [CompactSpace V]
  [ChartedSpace (ModelProd (EuclideanHalfSpace 1) H) V] [IsManifold ((𝓡∂ 1).prod I) ∞ V] in
/-- The seam is the level zero of the two-sided collar. -/
theorem seamBicollar_zero (x : P) :
    seamBicollar W.collar (W'.collar ∘ Prod.map id φ) k k' (0, x) =
      k (W.collar (Manifold.halfLineMk 0, x)) := by
  rw [seamBicollar, if_pos le_rfl, neg_zero]

variable
  (hO : IsOrientation fun (z : singularChain V 4) x => Manifold.IsLocalCycleAt oV z x)

/-- An open part which with the collar of the seam covers the manifold, and contains a level of
that collar, has the signature of the manifold. -/
theorem signatureIn_univ_eq_of_level {U : Set V} (hU : IsOpen U)
    (hcov : U ∪ range (seamBicollar W.collar (W'.collar ∘ Prod.map id φ) k k') = univ) {c : ℝ}
    (hc : ∀ x : P, seamBicollar W.collar (W'.collar ∘ Prod.map id φ) k k' (c, x) ∈ U) :
    signatureIn hO (k := 1 + 1) rfl univ = signatureIn hO (k := 1 + 1) rfl U := by
  have hb := isOpenEmbedding_seamBicollar_closed h
  set b := seamBicollar W.collar (W'.collar ∘ Prod.map id φ) k k'
  let e := hb.isEmbedding.toHomeomorph
  let G : C(unitInterval × range b, V) :=
    ⟨fun q => b ((1 - (q.1 : ℝ)) * (e.symm q.2).1 + (q.1 : ℝ) * c, (e.symm q.2).2),
      hb.continuous.comp (by fun_prop)⟩
  refine signatureIn_univ_eq hO (by norm_num) rfl even_two hU hb.isOpen_range hcov G
    (fun x => ?_) fun x => ?_
  · show b _ = x.1
    simp only [Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
    exact congrArg Subtype.val (e.apply_symm_apply x)
  · show b _ ∈ U
    simp only [Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
    exact hc _

/-- **The signature of a closed manifold made of two bounding manifolds.** -/
theorem signatureIn_univ_eq_sub_of_isSeamGluing (hE : finrank ℝ E = 3) {s s' : ℤ}
    (hs : Manifold.IsSignature 1 W.orientation s)
    (hs' : Manifold.IsSignature 1 W'.orientation s')
    (hV : ∀ v : V, ((𝓡∂ 1).prod I).IsInteriorPoint v) :
    signatureIn hO (k := 1 + 1) rfl univ = s - s' := by
  have hb := isOpenEmbedding_seamBicollar_closed h
  set b := seamBicollar W.collar (W'.collar ∘ Prod.map id φ) k k'
  obtain ⟨⟨hkc, hkc'⟩, ⟨hki, hki'⟩, ⟨hcov, hagree⟩, hl, hl', -⟩ := id h
  have hd : ∀ w ∈ W.core, IsLocalDiffeomorphAt ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ k w ∧
      W.orientation.PreservesAt oV k w := fun w hw => hl w (notMem_collar_image_of_mem_core W hw)
  have hd' : ∀ w ∈ W'.core, IsLocalDiffeomorphAt ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ k' w ∧
      (-W'.orientation).PreservesAt oV k' w := fun w hw => hl' w <| by
    rintro ⟨p, hp, rfl⟩
    exact hw (W'.boundary_eq.ge ⟨(p.1, φ p.2), hp, rfl⟩)
  have h₁ := W.signature_eq_sigPos_sub_sigNeg hE hV hO W.orientation ⟨k, hkc⟩ hki hd hs
  have h₂ := W'.signature_eq_sigPos_sub_sigNeg hE hV hO (-W'.orientation) ⟨k', hkc'⟩ hki' hd'
    hs'.neg_orientation
  have hU : IsOpen (k '' W.core) := IsLocalDiffeomorphAt.isOpen_image_of_forall
    (ModelWithCorners.isClosed_boundary (n := ∞) (by simp)).isOpen_compl fun w hw => (hd w hw).1
  have hU' : IsOpen (k' '' W'.core) := IsLocalDiffeomorphAt.isOpen_image_of_forall
    (ModelWithCorners.isClosed_boundary (n := ∞) (by simp)).isOpen_compl fun w hw => (hd' w hw).1
  have hdisj : Disjoint (k '' W.core) (k' '' W'.core) := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨a', -, ha'⟩
    obtain ⟨y, rfl, -⟩ := (hagree a a').1 ha'.symm
    exact ha ((W.collar_mem_boundary_iff _ y).2 (Manifold.halfLineCoord_mk_of_nonneg le_rfl))
  have hcov' : k '' W.core ∪ k' '' W'.core ∪ range b = univ := by
    refine eq_univ_of_forall fun v => ?_
    rcases hcov.ge (mem_univ v) with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · by_cases ha : a ∈ W.core
      · exact Or.inl (Or.inl ⟨a, ha, rfl⟩)
      · obtain ⟨⟨t, x⟩, ht, rfl⟩ := W.boundary_eq.le (not_not.1 ha)
        have ht' : Manifold.halfLineCoord t = 0 := ht
        refine Or.inr ⟨(0, x), (seamBicollar_zero x).trans ?_⟩
        rw [← ht', Manifold.halfLineMk_coord]
    · by_cases ha : a ∈ W'.core
      · exact Or.inl (Or.inr ⟨a, ha, rfl⟩)
      · obtain ⟨⟨t, x⟩, ht, rfl⟩ := W'.boundary_eq.le (not_not.1 ha)
        have ht' : Manifold.halfLineCoord t = 0 := ht
        refine Or.inr ⟨(0, φ.symm x), (seamBicollar_zero _).trans ?_⟩
        rw [(hagree _ _).2 ⟨φ.symm x, rfl, rfl⟩]
        simp [← ht', Manifold.halfLineMk_coord]
  let e := hb.isEmbedding.toHomeomorph
  let G : C(unitInterval × range b, V) :=
    ⟨fun q => b ((1 - (q.1 : ℝ)) * (e.symm q.2).1 + (q.1 : ℝ) * (-1), (e.symm q.2).2),
      hb.continuous.comp (by fun_prop)⟩
  rw [signatureIn_univ_eq_add hO (by norm_num) rfl even_two hU hU' hb.isOpen_range hcov' hdisj G
    (fun x => ?_) fun x => ?_]
  · rw [ContinuousMap.coe_mk] at h₁ h₂
    rw [h₁, sub_eq_add_neg, h₂]
    rfl
  · show b _ = x.1
    simp only [Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
    exact congrArg Subtype.val (e.apply_symm_apply x)
  · refine Or.inl ⟨W.collar (Manifold.halfLineMk 1, (e.symm x).2),
      W.collar_mem_core one_pos _, ?_⟩
    show _ = b _
    simp [b, seamBicollar]

/-- **Slitting along a closed part of the seam does not change the signature.** -/
theorem signatureIn_compl_seam_eq {A : Set P} (hA : IsClosed A) :
    signatureIn hO (k := 1 + 1) rfl
        ((fun x => k (W.collar (Manifold.halfLineMk 0, x))) '' A)ᶜ =
      signatureIn hO (k := 1 + 1) rfl univ := by
  have := W.compactSpace_boundary
  have hb := isOpenEmbedding_seamBicollar_closed h
  have himg : (fun x => k (W.collar (Manifold.halfLineMk 0, x))) '' A =
      (fun x => seamBicollar W.collar (W'.collar ∘ Prod.map id φ) k k' (0, x)) '' A :=
    image_congr fun x _ => (seamBicollar_zero x).symm
  rw [himg]
  refine (signatureIn_univ_eq_of_level h hO
    (hA.isCompact.image (hb.continuous.comp (by fun_prop))).isClosed.isOpen_compl ?_
    (c := 1) fun x => ?_).symm
  · refine eq_univ_of_forall fun v => ?_
    by_cases hv : v ∈ range (seamBicollar W.collar (W'.collar ∘ Prod.map id φ) k k')
    · exact Or.inr hv
    · exact Or.inl fun ⟨x, _, hx⟩ => hv ⟨_, hx⟩
  · rintro ⟨y, -, hy⟩
    exact zero_ne_one (congrArg Prod.fst (hb.injective hy))

end BordismPresentation.SignatureLayer
