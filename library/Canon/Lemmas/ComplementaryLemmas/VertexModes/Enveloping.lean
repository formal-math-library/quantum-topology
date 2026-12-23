import Canon.Algebra.Vertex.FieldTheory.VertexAlgebra
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Topology.Algebra.Ring.Ideal

/-!
# The enveloping algebra of a graded vertex algebra

The modes in the enveloping algebra satisfy the relations of the modes of a module, and the
enveloping algebra is universal among the complete topological algebras with such modes.
-/

open VertexOperator Topology Uniformity UniformSpace
open VertexAlgebra.EnvelopingAlgebra (leftIdeal)

noncomputable section

namespace ComplementaryLemmas.VertexAlgebra

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {A : VertexAlgebra R V}
  (g : A.Grading)

/-- The modes of a given vector tend to zero. -/
theorem exists_ofMode_mem_leftIdeal (a : V) (N : ℤ) :
    ∃ K : ℤ, ∀ n, K ≤ n → ofMode A g n a ∈ leftIdeal A g N := by
  have ha : a ∈ ⨆ m, g.piece m := g.isInternal.submodule_iSup_eq_top ▸ Submodule.mem_top
  induction ha using Submodule.iSup_induction' with
  | mem m a ha => exact ⟨N + m, fun n hn => VertexModes.mem_modeIdeal ha hn⟩
  | zero => exact ⟨0, fun n _ => by rw [map_zero]; exact zero_mem _⟩
  | add a a' _ _ h h' =>
    obtain ⟨K, hK⟩ := h
    obtain ⟨K', hK'⟩ := h'
    exact ⟨max K K', fun n hn => by
      rw [map_add]
      exact add_mem (hK n (le_of_max_le_left hn)) (hK' n (le_of_max_le_right hn))⟩

/-- The terms of a normally ordered product tend to zero. -/
theorem summable_normalOrderedMode (a b : V) (n : ℤ) :
    Summable fun k : ℤ => if k < 0 then completedMode g a k * completedMode g b (n - k - 1)
      else completedMode g b (n - k - 1) * completedMode g a k := by
  let t (k : ℤ) : ModeAlgebra A g := if k < 0 then ofMode A g k a * ofMode A g (n - k - 1) b
    else ofMode A g (n - k - 1) b * ofMode A g k a
  have ht : (fun k : ℤ => if k < 0 then completedMode g a k * completedMode g b (n - k - 1)
      else completedMode g b (n - k - 1) * completedMode g a k) = fun k => (t k : Completion _) := by
    funext k
    simp only [t, completedMode]
    split_ifs
    · exact (Completion.coe_mul _ _).symm
    · exact (Completion.coe_mul _ _).symm
  rw [ht]
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
  have h0 : Filter.Tendsto t Filter.cofinite (𝓝 0) := by
    refine (isBasis_leftIdeal A g).hasBasis_nhds_zero.tendsto_right_iff.2 fun N _ => ?_
    obtain ⟨K, hK⟩ := exists_ofMode_mem_leftIdeal g a N
    obtain ⟨K', hK'⟩ := exists_ofMode_mem_leftIdeal g b N
    refine (Set.finite_Icc (min 0 (n - K')) (max 0 K)).subset fun k hk => ?_
    by_contra hkI
    refine hk ?_
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hkI
    change t k ∈ leftIdeal A g N
    simp only [t]
    split_ifs with hk0
    · exact Ideal.mul_mem_left _ _ (hK' _ (by omega))
    · exact Ideal.mul_mem_left _ _ (hK _ (by omega))
  rw [← Completion.coe_zero]
  exact (Completion.continuous_coe _).continuousAt.tendsto.comp h0

theorem hasSum_normalOrderedMode (a b : V) (n : ℤ) :
    HasSum (fun k : ℤ => if k < 0 then completedMode g a k * completedMode g b (n - k - 1)
      else completedMode g b (n - k - 1) * completedMode g a k) (normalOrderedMode g a b n) :=
  (summable_normalOrderedMode g a b n).hasSum

/-- The ideal of relations is closed. -/
theorem isClosed_relationIdeal : IsClosed (relationIdeal g : Set (CompletedModeAlgebra A g)) := by
  rw [relationIdeal, Submodule.coe_sInf]
  exact isClosed_biInter fun I hI => hI.2.1

theorem completedMode_vacuum_sub_one_mem :
    completedMode g A.vacuum (-1) - 1 ∈ relationIdeal g :=
  Submodule.mem_sInf.2 fun _ hI => hI.2.2.1

theorem completedMode_sub_normalOrderedMode_mem (a b : V) (n : ℤ) :
    completedMode g (((A.Y a)[[-1]]) b) n - normalOrderedMode g a b n ∈ relationIdeal g :=
  Submodule.mem_sInf.2 fun _ hI => hI.2.2.2 a b n

/-- The projection of the completion onto the enveloping algebra. -/
def mkEnveloping : CompletedModeAlgebra A g →ₐ[R] A.EnvelopingAlgebra g :=
  Ideal.Quotient.mkₐ R (relationIdeal g)

theorem mkEnveloping_completedMode (a : V) (n : ℤ) :
    mkEnveloping g (completedMode g a n) = envelopingMode g a n := rfl

theorem continuous_mkEnveloping : Continuous (mkEnveloping g) := continuous_quot_mk

theorem isOpenQuotientMap_mkEnveloping : IsOpenQuotientMap (mkEnveloping g) :=
  QuotientAddGroup.isOpenQuotientMap_mk (N := (relationIdeal g).toAddSubgroup)

instance : IsTopologicalRing (A.EnvelopingAlgebra g) where
  __ := QuotientAddGroup.instIsTopologicalAddGroup (relationIdeal g).toAddSubgroup
  continuous_mul := ((isOpenQuotientMap_mkEnveloping g).prodMap
    (isOpenQuotientMap_mkEnveloping g)).isQuotientMap.continuous_iff.2
      ((continuous_mkEnveloping g).comp continuous_mul)

instance : T2Space (A.EnvelopingAlgebra g) := by
  have : IsClosed ((relationIdeal g).toAddSubgroup : Set (CompletedModeAlgebra A g)) :=
    isClosed_relationIdeal g
  exact inferInstanceAs (T2Space (CompletedModeAlgebra A g ⧸ (relationIdeal g).toAddSubgroup))

/-- The vacuum gives the unit. -/
theorem envelopingMode_vacuum : envelopingMode g A.vacuum (-1) = 1 :=
  sub_eq_zero.1 (Ideal.Quotient.eq_zero_iff_mem.2 (completedMode_vacuum_sub_one_mem g))

/-- The modes of `a₍₋₁₎ b` are those of the normally ordered product. -/
theorem hasSum_envelopingMode (a b : V) (n : ℤ) :
    HasSum (fun k : ℤ => if k < 0 then envelopingMode g a k * envelopingMode g b (n - k - 1)
      else envelopingMode g b (n - k - 1) * envelopingMode g a k)
      (envelopingMode g (((A.Y a)[[-1]]) b) n) := by
  have h := (hasSum_normalOrderedMode g a b n).map (mkEnveloping g) (continuous_mkEnveloping g)
  have h' : mkEnveloping g (normalOrderedMode g a b n) =
      envelopingMode g (((A.Y a)[[-1]]) b) n :=
    (sub_eq_zero.1 (Ideal.Quotient.eq_zero_iff_mem.2
      (completedMode_sub_normalOrderedMode_mem g a b n))).symm
  rw [← h']
  convert h using 2 with k
  simp only [Function.comp_apply]
  split_ifs <;> rw [map_mul] <;> rfl

instance : (𝓤 (CompletedModeAlgebra A g)).IsCountablyGenerated := by
  have h := (isBasis_leftIdeal A g).hasBasis_nhds_zero.hasBasis_of_isDenseInducing
    Completion.isDenseInducing_coe
  rw [Completion.coe_zero] at h
  have := h.isCountablyGenerated
  exact IsUniformAddGroup.uniformity_countably_generated

/-- The enveloping algebra is complete. -/
theorem completeSpace_envelopingAlgebra :
    @CompleteSpace (A.EnvelopingAlgebra g) (IsTopologicalAddGroup.rightUniformSpace _) :=
  QuotientAddGroup.completeSpace_right (CompletedModeAlgebra A g) (relationIdeal g).toAddSubgroup

/-- The modes of `T a` are those of the derivative. -/
theorem ofMode_translation (a : V) (n : ℤ) :
    ofMode A g n (A.translation a) = -n • ofMode A g (n - 1) a := by
  have h : A.fourierMode (A.translation a) n + n • A.fourierMode a (n - 1) = 0 := by
    simp only [_root_.VertexAlgebra.fourierMode]
    rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add, Submodule.Quotient.mk_eq_zero]
    exact ⟨Finsupp.single n a, by rw [Finsupp.lsum_single]; simp⟩
  have h' := congrArg ((mkModeAlgebra A g).toLinearMap ∘ₗ TensorAlgebra.ι R) h
  rw [map_add, map_zsmul, map_zero] at h'
  rw [neg_smul]
  exact eq_neg_of_add_eq_zero_left h'

section Lift

variable {S : Type*} [Ring S] [Algebra R S] (φ : ℤ → V →ₗ[R] S)
  (hT : ∀ (a : V) (n : ℤ), φ n (A.translation a) = -n • φ (n - 1) a)
  (hc : ∀ (a b : V) (m k : ℤ), φ m a * φ k b - φ k b * φ m a =
    ∑ᶠ j : ℕ, (Ring.choose m j : ℤ) • φ (m + k - j) (((A.Y a)[[j]]) b))

/-- The linear map on the Fourier coefficients. -/
def liftModes : A.FourierModes →ₗ[R] S :=
  Submodule.liftQ _ (Finsupp.lsum ℕ φ) (by
    rw [LinearMap.range_le_ker_iff]
    refine Finsupp.lhom_ext fun n a => ?_
    rw [LinearMap.comp_apply, Finsupp.lsum_single, LinearMap.add_apply, map_add,
      LinearMap.comp_apply, LinearMap.smul_apply, map_zsmul, Finsupp.lsingle_apply,
      Finsupp.lsingle_apply, Finsupp.lsum_single, Finsupp.lsum_single, hT, neg_smul,
      neg_add_cancel, LinearMap.zero_apply])

theorem liftModes_fourierMode (a : V) (n : ℤ) :
    liftModes φ hT (A.fourierMode a n) = φ n a := by
  simp [liftModes, _root_.VertexAlgebra.fourierMode]

/-- The homomorphism from the universal enveloping algebra. -/
def liftModeAlgebra : ModeAlgebra A g →ₐ[R] S :=
  RingQuot.liftAlgHom R ⟨TensorAlgebra.lift R (liftModes φ hT), by
    rintro _ _ ⟨a, b, m, k, rfl, rfl⟩
    rw [map_sub, map_mul, map_mul, TensorAlgebra.lift_ι_apply, TensorAlgebra.lift_ι_apply,
      TensorAlgebra.lift_ι_apply, liftModes_fourierMode, liftModes_fourierMode, hc]
    have h := (liftModes φ hT).toAddMonoidHom.map_finsum (finite_support_bracket A a b m k)
    refine Eq.trans (finsum_congr fun j => ?_) h.symm
    exact ((map_zsmul (liftModes φ hT) _ _).trans
      (congrArg _ (liftModes_fourierMode φ hT _ _))).symm⟩

theorem liftModeAlgebra_ofMode (n : ℤ) (a : V) :
    liftModeAlgebra g φ hT hc (ofMode A g n a) = φ n a :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans
    ((TensorAlgebra.lift_ι_apply _ _).trans (liftModes_fourierMode φ hT a n))

/-- The left ideals of the modes go into each other. -/
theorem liftModeAlgebra_mem_modeIdeal {N : ℤ} {x : ModeAlgebra A g} (hx : x ∈ leftIdeal A g N) :
    liftModeAlgebra g φ hT hc x ∈ VertexModes.modeIdeal g φ N := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, n, a, ha, hn, rfl⟩ := hx
    rw [liftModeAlgebra_ofMode]
    exact VertexModes.mem_modeIdeal ha hn
  | zero =>
    rw [map_zero]
    exact zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | smul c x _ hx =>
    rw [smul_eq_mul, map_mul]
    exact Submodule.smul_mem _ _ hx

variable [UniformSpace S] [IsUniformAddGroup S] [IsTopologicalRing S]
  (hs : ∀ U ∈ 𝓝 (0 : S), ∃ N : ℤ, (VertexModes.modeIdeal g φ N : Set S) ⊆ U)

omit [IsUniformAddGroup S] in
include hs in
theorem continuous_liftModeAlgebra : Continuous (liftModeAlgebra g φ hT hc) := by
  refine continuous_of_continuousAt_zero (liftModeAlgebra g φ hT hc) ?_
  rw [ContinuousAt, map_zero]
  intro U hU
  obtain ⟨N, hN⟩ := hs U hU
  exact Filter.mem_map.2 (Filter.mem_of_superset
    ((isBasis_leftIdeal A g).hasBasis_nhds_zero.mem_of_mem (i := N) trivial)
    fun x hx => hN (liftModeAlgebra_mem_modeIdeal g φ hT hc hx))

variable [CompleteSpace S] [T2Space S]

/-- The homomorphism from the completion. -/
def liftCompleted : CompletedModeAlgebra A g →+* S :=
  Completion.extensionHom (liftModeAlgebra g φ hT hc : ModeAlgebra A g →+* S)
    (continuous_liftModeAlgebra g φ hT hc hs)

theorem liftCompleted_coe (x : ModeAlgebra A g) :
    liftCompleted g φ hT hc hs x = liftModeAlgebra g φ hT hc x :=
  Completion.extensionHom_coe _ _ x

theorem liftCompleted_completedMode (a : V) (n : ℤ) :
    liftCompleted g φ hT hc hs (completedMode g a n) = φ n a :=
  (liftCompleted_coe g φ hT hc hs _).trans (liftModeAlgebra_ofMode g φ hT hc n a)

theorem continuous_liftCompleted : Continuous (liftCompleted g φ hT hc hs) :=
  Completion.continuous_extension

variable (hv : φ (-1) A.vacuum = 1)
  (ho : ∀ (a b : V) (n : ℤ), HasSum (fun k : ℤ => if k < 0 then φ k a * φ (n - k - 1) b
    else φ (n - k - 1) b * φ k a) (φ n (((A.Y a)[[-1]]) b)))

include hv ho in
theorem relationIdeal_le_ker : relationIdeal g ≤ RingHom.ker (liftCompleted g φ hT hc hs) := by
  refine sInf_le ⟨inferInstance, ?_, ?_, fun a b n => ?_⟩
  · exact isClosed_singleton.preimage (continuous_liftCompleted g φ hT hc hs)
  · rw [RingHom.mem_ker, map_sub, map_one, liftCompleted_completedMode, hv, sub_self]
  · rw [RingHom.mem_ker, map_sub, liftCompleted_completedMode, sub_eq_zero]
    refine (ho a b n).unique ?_
    convert (hasSum_normalOrderedMode g a b n).map (liftCompleted g φ hT hc hs)
      (continuous_liftCompleted g φ hT hc hs) using 2 with k
    simp only [Function.comp_apply]
    split_ifs <;>
      rw [map_mul, liftCompleted_completedMode, liftCompleted_completedMode]

/-- The homomorphism from the enveloping algebra given by modes that satisfy the relations. -/
def liftEnveloping : A.EnvelopingAlgebra g →ₐ[R] S where
  __ := Ideal.Quotient.lift (relationIdeal g) (liftCompleted g φ hT hc hs)
    fun _ hx => relationIdeal_le_ker g φ hT hc hs hv ho hx
  commutes' r := (liftCompleted_coe g φ hT hc hs _).trans
    ((liftModeAlgebra g φ hT hc).commutes r)

theorem liftEnveloping_envelopingMode (a : V) (n : ℤ) :
    liftEnveloping g φ hT hc hs hv ho (envelopingMode g a n) = φ n a :=
  liftCompleted_completedMode g φ hT hc hs a n

theorem continuous_liftEnveloping : Continuous (liftEnveloping g φ hT hc hs hv ho) :=
  (isOpenQuotientMap_mkEnveloping g).isQuotientMap.continuous_iff.2
    (continuous_liftCompleted g φ hT hc hs)

end Lift

/-- The homomorphism from the universal enveloping algebra to the enveloping algebra. -/
def toEnveloping : ModeAlgebra A g →ₐ[R] A.EnvelopingAlgebra g where
  __ := (mkEnveloping g).toRingHom.comp Completion.coeRingHom
  commutes' _ := rfl

theorem toEnveloping_ofMode (a : V) (n : ℤ) :
    toEnveloping g (ofMode A g n a) = envelopingMode g a n := rfl

theorem continuous_toEnveloping : Continuous (toEnveloping g) :=
  (continuous_mkEnveloping g).comp (Completion.continuous_coe _)

theorem denseRange_toEnveloping : DenseRange (toEnveloping g) :=
  (isOpenQuotientMap_mkEnveloping g).surjective.denseRange.comp
    Completion.denseRange_coe (continuous_mkEnveloping g)

/-- The modes of `T a` in the enveloping algebra. -/
theorem envelopingMode_translation (a : V) (n : ℤ) :
    envelopingMode g (A.translation a) n = -n • envelopingMode g a (n - 1) := by
  rw [← toEnveloping_ofMode, ofMode_translation, map_zsmul, toEnveloping_ofMode]

/-- The commutator formula in the enveloping algebra. -/
theorem envelopingMode_commutator (a b : V) (m k : ℤ) :
    envelopingMode g a m * envelopingMode g b k - envelopingMode g b k * envelopingMode g a m =
      ∑ᶠ j : ℕ, (Ring.choose m j : ℤ) • envelopingMode g (((A.Y a)[[j]]) b) (m + k - j) := by
  have h := congrArg (toEnveloping g) (ofMode_commutator A g a b m k)
  rw [map_sub, map_mul, map_mul] at h
  refine h.trans (((toEnveloping g : ModeAlgebra A g →+ A.EnvelopingAlgebra g).map_finsum
    ((finite_support_bracket A a b m k).subset fun j hj hj0 => hj ?_)).trans
      (finsum_congr fun j => map_zsmul (toEnveloping g) _ _))
  have h0 := congrArg ((mkModeAlgebra A g).toLinearMap ∘ₗ TensorAlgebra.ι R) hj0
  rw [map_zsmul, map_zero] at h0
  exact h0

/-- The modes tend to zero in the enveloping algebra, uniformly in the vectors of the same degree:
the left ideals generated by them are arbitrarily small. -/
theorem exists_modeIdeal_subset {U : Set (A.EnvelopingAlgebra g)} (hU : U ∈ 𝓝 0) :
    ∃ N : ℤ, (VertexModes.modeIdeal g (fun n => (toEnveloping g).toLinearMap ∘ₗ ofMode A g n) N :
      Set (A.EnvelopingAlgebra g)) ⊆ U := by
  obtain ⟨C, hC, hCc, hCU⟩ := exists_mem_nhds_isClosed_subset hU
  have h0 := (continuous_toEnveloping g).continuousAt.preimage_mem_nhds (by rwa [map_zero])
  obtain ⟨N, -, hN⟩ := (isBasis_leftIdeal A g).hasBasis_nhds_zero.mem_iff.1 h0
  have hJ : closure (toEnveloping g '' leftIdeal A g N) ⊆ U :=
    (closure_minimal (Set.image_subset_iff.2 hN) hCc).trans hCU
  refine ⟨N, fun x hx => hJ ?_⟩
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, n, a, ha, hn, rfl⟩ := hx
    exact subset_closure ⟨_, VertexModes.mem_modeIdeal ha hn, rfl⟩
  | zero => exact subset_closure ⟨0, zero_mem _, map_zero _⟩
  | add x y _ _ hx hy =>
    refine map_mem_closure₂ continuous_add hx hy ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact ⟨x + y, add_mem hx hy, map_add _ _ _⟩
  | smul c x _ hx =>
    refine map_mem_closure₂ (s := Set.range (toEnveloping g)) continuous_mul
      (denseRange_toEnveloping g c) hx ?_
    rintro _ ⟨c, rfl⟩ _ ⟨x, hx, rfl⟩
    exact ⟨c * x, Ideal.mul_mem_left _ c hx, map_mul _ _ _⟩

/-- Continuous homomorphisms from the enveloping algebra are determined by the modes. -/
theorem hom_ext {S : Type*} [Ring S] [Algebra R S] [TopologicalSpace S] [T2Space S]
    {f f' : A.EnvelopingAlgebra g →ₐ[R] S} (hf : Continuous f) (hf' : Continuous f')
    (h : ∀ a n, f (envelopingMode g a n) = f' (envelopingMode g a n)) : f = f' := by
  have hq : f.comp (toEnveloping g) = f'.comp (toEnveloping g) :=
    AlgHom.ext_of_adjoin_eq_top (adjoin_ofMode A g) (by
      rintro _ ⟨⟨n, a⟩, rfl⟩
      exact h a n)
  exact DFunLike.coe_injective
    ((denseRange_toEnveloping g).equalizer hf hf' (congrArg DFunLike.coe hq))

/-- The enveloping algebra is universal among the complete and separated topological algebras with
elements that satisfy the relations of the modes and tend to zero uniformly in the vectors of the
same degree. -/
theorem existsUnique_hom {S : Type*} [Ring S] [Algebra R S] [UniformSpace S] [IsUniformAddGroup S]
    [IsTopologicalRing S] [CompleteSpace S] [T2Space S] (φ : ℤ → V →ₗ[R] S)
    (hT : ∀ (a : V) (n : ℤ), φ n (A.translation a) = -n • φ (n - 1) a)
    (hc : ∀ (a b : V) (m k : ℤ), φ m a * φ k b - φ k b * φ m a =
      ∑ᶠ j : ℕ, (Ring.choose m j : ℤ) • φ (m + k - j) (((A.Y a)[[j]]) b))
    (hs : ∀ U ∈ 𝓝 (0 : S), ∃ N : ℤ, (VertexModes.modeIdeal g φ N : Set S) ⊆ U)
    (hv : φ (-1) A.vacuum = 1)
    (ho : ∀ (a b : V) (n : ℤ), HasSum (fun k : ℤ => if k < 0 then φ k a * φ (n - k - 1) b
      else φ (n - k - 1) b * φ k a) (φ n (((A.Y a)[[-1]]) b))) :
    ∃! f : A.EnvelopingAlgebra g →ₐ[R] S, Continuous f ∧
      ∀ a n, f (envelopingMode g a n) = φ n a :=
  ⟨liftEnveloping g φ hT hc hs hv ho, ⟨continuous_liftEnveloping g φ hT hc hs hv ho,
    liftEnveloping_envelopingMode g φ hT hc hs hv ho⟩, fun f hf => hom_ext g hf.1
      (continuous_liftEnveloping g φ hT hc hs hv ho) fun a n => by
        rw [hf.2, liftEnveloping_envelopingMode]⟩

end ComplementaryLemmas.VertexAlgebra
