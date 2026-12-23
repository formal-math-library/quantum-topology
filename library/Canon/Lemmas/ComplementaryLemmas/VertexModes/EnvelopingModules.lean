import Canon.Lemmas.ComplementaryLemmas.PointwiseEnd
import Canon.Lemmas.ComplementaryLemmas.VertexModes.Enveloping
import Canon.Lemmas.ComplementaryLemmas.VertexModes.Relations

/-!
# Modules over the enveloping algebra of a graded vertex algebra

A module over a graded vertex algebra on which the modes vanish uniformly in the degree is the same
as a continuous module over its enveloping algebra.
-/

open VertexOperator VertexOperator.Local Topology

noncomputable section

namespace ComplementaryLemmas.VertexAlgebra

variable {R V M : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup M] [Module R M]
  {A : VertexAlgebra R V} (g : A.Grading)

/-- A finite sum over the integers splits into those over the negative and the other ones. -/
theorem finsum_int {W : Type*} [AddCommGroup W] {f : ℤ → W} (hf : f.support.Finite) :
    ∑ᶠ k, f k = ∑ᶠ j : ℕ, f (-1 - j) + ∑ᶠ j : ℕ, f j := by
  have h : Set.range (fun j : ℕ => -1 - (j : ℤ)) ∪ Set.range (fun j : ℕ => (j : ℤ)) = Set.univ := by
    refine Set.eq_univ_of_forall fun k => ?_
    rcases lt_or_ge k 0 with hk | hk
    · exact Or.inl ⟨(-1 - k).toNat, by dsimp only; omega⟩
    · exact Or.inr ⟨k.toNat, by dsimp only; omega⟩
  rw [← finsum_mem_univ, ← h, finsum_mem_union' ?_ (hf.subset Set.inter_subset_right)
    (hf.subset Set.inter_subset_right), finsum_mem_range, finsum_mem_range]
  · exact fun i j hij => by simpa using hij
  · exact fun i j hij => by simpa using hij
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
    dsimp only at hj
    omega

/-- The modes of a linear family of fields as endomorphisms. -/
def fieldMode (Y : V →ₗ[R] VertexOperator R M) (n : ℤ) : V →ₗ[R] PointwiseEnd R M :=
  (LinearMap.proj n : (ℤ → Module.End R M) →ₗ[R] Module.End R M) ∘ₗ ncoeff ∘ₗ Y

theorem eval_fieldMode (Y : V →ₗ[R] VertexOperator R M) (n : ℤ) (a : V) (v : M) :
    PointwiseEnd.eval (fieldMode Y n a) v = ((Y a)[[n]]) v := rfl

/-- The terms of a normally ordered product of two fields vanish at a given vector, up to finitely
many. -/
theorem finite_support_normalOrder (F G : VertexOperator R M) (n : ℤ) (v : M) :
    (Function.support fun k : ℤ => if k < 0 then (F[[k]]) ((G[[n - k - 1]]) v)
      else (G[[n - k - 1]]) ((F[[k]]) v)).Finite := by
  obtain ⟨K, hK⟩ := exists_ncoeff_eq_zero F v
  obtain ⟨K', hK'⟩ := exists_ncoeff_eq_zero G v
  refine (Set.finite_Icc (min 0 (n - K')) (max 0 K)).subset fun k hk => ?_
  by_contra hkI
  refine hk ?_
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hkI
  dsimp only
  split_ifs with hk0
  · rw [hK' _ (by omega), map_zero]
  · rw [hK _ (by omega), map_zero]

theorem finsum_normalOrder (F G : VertexOperator R M) (n : ℤ) (v : M) :
    ∑ᶠ k : ℤ, (if k < 0 then (F[[k]]) ((G[[n - k - 1]]) v) else (G[[n - k - 1]]) ((F[[k]]) v)) =
      ∑ᶠ j : ℕ, ((F[[-1 - j]]) ((G[[n + j]]) v)) + ∑ᶠ j : ℕ, ((G[[n - 1 - j]]) ((F[[j]]) v)) := by
  rw [finsum_int (finite_support_normalOrder F G n v)]
  refine congrArg₂ _ (finsum_congr fun j => ?_) (finsum_congr fun j => ?_)
  · rw [if_pos (by omega), show n - (-1 - (j : ℤ)) - 1 = n + j by ring]
  · rw [if_neg (by omega), show n - (j : ℤ) - 1 = n - 1 - j by ring]

variable [IsAddTorsionFree V] [IsAddTorsionFree M]

omit [IsAddTorsionFree V] [IsAddTorsionFree M] in
theorem finite_support_commutator {W : Type*} [AddCommGroup W] [Module R W]
    (F : VertexOperator R V) (b : V) (c : ℕ → ℤ) (φ : ℕ → V →ₗ[R] W) :
    (Function.support fun j : ℕ => c j • φ j ((F[[j]]) b)).Finite := by
  obtain ⟨K, hK⟩ := exists_ncoeff_eq_zero F b
  refine (Set.finite_Iio K.toNat).subset fun j hj => Set.mem_Iio.2 ?_
  by_contra hjK
  exact hj (by dsimp only; rw [hK _ (by omega), map_zero, smul_zero])

omit [IsAddTorsionFree V] [IsAddTorsionFree M] in
theorem eval_normalOrder (Y : V →ₗ[R] VertexOperator R M) (a b : V) (n k : ℤ) (v : M) :
    PointwiseEnd.eval (if k < 0 then fieldMode Y k a * fieldMode Y (n - k - 1) b else
      fieldMode Y (n - k - 1) b * fieldMode Y k a) v =
    if k < 0 then ((Y a)[[k]]) (((Y b)[[n - k - 1]]) v)
      else ((Y b)[[n - k - 1]]) (((Y a)[[k]]) v) := by
  split_ifs <;> rfl

/-- The fields of a module, at each vector of which the modes vanish uniformly in the degree, are
those of a continuous module over the enveloping algebra, and conversely. -/
theorem exists_vertexModule_iff_exists_hom (Y : V →ₗ[R] VertexOperator R M) :
    ((∃ N : VertexModule A M, N.Y = Y) ∧ ∀ v : M, ∃ K : ℤ, ∀ (m n : ℤ) (a : V), a ∈ g.piece m →
      K + m ≤ n → ((Y a)[[n]]) v = 0) ↔
    ∃ f : A.EnvelopingAlgebra g →ₐ[R] PointwiseEnd R M, Continuous f ∧
      ∀ a n, f (envelopingMode g a n) = fieldMode Y n a := by
  rw [VertexModes.exists_vertexModule_iff]
  constructor
  · rintro ⟨⟨hv, hT, hc, ho⟩, hs⟩
    refine (existsUnique_hom g (fieldMode Y) hT (fun a b m k => PointwiseEnd.ext fun v => ?_)
      (fun U hU => ?_) (hv (-1)) fun a b n => ?_).exists
    · exact (hc a b m k v).trans ((PointwiseEnd.evalAt v).map_finsum (finite_support_commutator
        (A.Y a) b (fun j => Ring.choose m j) fun j => fieldMode Y (m + k - j))).symm
    · obtain ⟨s, hsU⟩ := PointwiseEnd.exists_finset_of_mem_nhds hU
      choose K hK using hs
      obtain ⟨L, hL⟩ := (s.image K).bddAbove
      refine ⟨L, fun x hx => hsU fun v hv => ?_⟩
      have hKL : K v ≤ L := hL (Finset.mem_coe.2 (Finset.mem_image_of_mem K hv))
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨m, n, a, ha, hn, rfl⟩ := hx
        exact hK v m n a ha (by omega)
      | zero => rfl
      | add x y _ _ hx hy => exact (congrArg₂ _ hx hy).trans (add_zero 0)
      | smul c x _ hx =>
        rw [smul_eq_mul, PointwiseEnd.eval_mul, hx]
        exact map_zero (show Module.End R M from c)
    · refine (PointwiseEnd.hasSum_iff fun v => ?_).2 fun v => ?_
      · simp only [eval_normalOrder]
        exact finite_support_normalOrder _ _ n v
      · simp only [eval_normalOrder]
        rw [finsum_normalOrder]
        exact ho a b n v
  · rintro ⟨f, hf, hfm⟩
    have hT (a : V) (n : ℤ) : (Y (A.translation a))[[n]] = -n • (Y a)[[n - 1]] := by
      have h := congrArg f (envelopingMode_translation g a n)
      rw [map_zsmul, hfm, hfm] at h
      exact h
    refine ⟨⟨fun n => ?_, hT, fun a b m n c => ?_, fun a b n c => ?_⟩, fun v => ?_⟩
    · split_ifs with hn
      · have h := congrArg f (envelopingMode_vacuum g)
        rw [map_one, hfm] at h
        rw [hn]
        exact h
      · have h := hT A.vacuum (n + 1)
        rw [A.translation_vacuum, map_zero, map_zero, add_sub_cancel_right] at h
        ext v
        have h' := LinearMap.congr_fun h v
        rw [LinearMap.smul_apply, eq_comm] at h'
        exact (IsAddTorsionFree.zsmul_eq_zero_iff_right (by omega)).1 h'
    · have h := congrArg (fun x => PointwiseEnd.eval (f x) c) (envelopingMode_commutator g a b m n)
      rw [map_sub, map_mul, map_mul, hfm, hfm] at h
      refine Eq.trans h ((((PointwiseEnd.evalAt c).comp (f : _ →+ PointwiseEnd R M)).map_finsum
        (finite_support_commutator (A.Y a) b (fun j => Ring.choose m j) fun j =>
          (toEnveloping g).toLinearMap ∘ₗ ofMode A g (m + n - j))).trans (finsum_congr fun j => ?_))
      have hj : f (Ring.choose m j • envelopingMode g (((A.Y a)[[j]]) b) (m + n - j)) =
          Ring.choose m j • fieldMode Y (m + n - j) (((A.Y a)[[j]]) b) := by
        rw [map_zsmul, hfm]
      exact congrArg (fun x => PointwiseEnd.eval x c) hj
    · have h := (hasSum_envelopingMode g a b n).map f hf
      have hfk (k : ℤ) : f (if k < 0 then envelopingMode g a k * envelopingMode g b (n - k - 1)
          else envelopingMode g b (n - k - 1) * envelopingMode g a k) =
          if k < 0 then fieldMode Y k a * fieldMode Y (n - k - 1) b else
            fieldMode Y (n - k - 1) b * fieldMode Y k a := by
        split_ifs <;> rw [map_mul, hfm, hfm]
      simp only [Function.comp_def, hfk, hfm] at h
      rw [PointwiseEnd.hasSum_iff fun v => by
        simp only [eval_normalOrder]
        exact finite_support_normalOrder _ _ n v] at h
      rw [← finsum_normalOrder, ← eval_fieldMode, h]
      simp only [eval_normalOrder]
    · have hU := hf.continuousAt.preimage_mem_nhds (x := 0) (t := {x | PointwiseEnd.eval x v = 0})
        (by rw [map_zero]; exact PointwiseEnd.setOf_eval_eq_zero_mem_nhds v)
      obtain ⟨K, hK⟩ := exists_modeIdeal_subset g hU
      refine ⟨K, fun m n a ha hn => ?_⟩
      have h : PointwiseEnd.eval (f (envelopingMode g a n)) v = 0 :=
        hK (VertexModes.mem_modeIdeal ha hn)
      rwa [hfm] at h

omit [IsAddTorsionFree M] in
/-- A vertex algebra whose degrees are bounded below is a continuous module over its enveloping
algebra. -/
theorem exists_hom_adjoint {K : ℤ} (hK : ∀ m < K, g.piece m = ⊥) :
    ∃ f : A.EnvelopingAlgebra g →ₐ[R] PointwiseEnd R V, Continuous f ∧
      ∀ a n, f (envelopingMode g a n) = fieldMode A.Y n a := by
  refine (exists_vertexModule_iff_exists_hom g A.Y).1 ⟨⟨VertexModes.adjoint A, rfl⟩, fun v => ?_⟩
  have hv : v ∈ ⨆ m, g.piece m := g.isInternal.submodule_iSup_eq_top ▸ Submodule.mem_top
  induction hv using Submodule.iSup_induction' with
  | mem l v hv =>
    refine ⟨l - K, fun m n a ha hn => ?_⟩
    have h := g.ncoeff_mem m l n a v ha hv
    rwa [hK _ (by omega), Submodule.mem_bot] at h
  | zero => exact ⟨0, fun m n a _ _ => map_zero _⟩
  | add v v' _ _ h h' =>
    obtain ⟨N, hN⟩ := h
    obtain ⟨N', hN'⟩ := h'
    refine ⟨max N N', fun m n a ha hn => ?_⟩
    rw [map_add, hN m n a ha (by omega), hN' m n a ha (by omega), add_zero]

/-- The vectors of a vertex algebra whose degrees are bounded below embed into its enveloping
algebra. -/
theorem envelopingMode_neg_one_injective {K : ℤ} (hK : ∀ m < K, g.piece m = ⊥) :
    Function.Injective fun a => envelopingMode g a (-1) := by
  obtain ⟨f, -, hf⟩ := exists_hom_adjoint g hK
  intro a b hab
  have h := congrArg (fun x => PointwiseEnd.eval (f x) A.vacuum) hab
  dsimp only at h
  rwa [hf, hf, eval_fieldMode, eval_fieldMode, A.ncoeff_neg_one_vacuum,
    A.ncoeff_neg_one_vacuum] at h

end ComplementaryLemmas.VertexAlgebra
