/-
Frames of a graded complex adapted to a lift of its cohomology.
-/
import Canon.Lemmas.FieldTheory.BVBFV.ResidualBasis

/-!
# Frames of a complex and their Berezinians

Let `D` lower the degree of a graded space by one and let `Φ` lift the cohomology, so that the
cycles of each degree are the disjoint sum of `im Φ` and the boundaries.  A family `E` completing
the cycles to a basis gives the frame `Φ u, E, D E`.  Two such frames differ by a Berezinian of
absolute value one (`BVBFV.abs_berezinian_frames`), since the change of `E` modulo cycles enters
twice, in adjacent degrees: this is the torsion of the complex.

## Main definitions

* `BVBFV.frameFamily Φ D u E k`: the vectors `Φ u, E, D E` of degree `k`.

## Main results

* `BVBFV.exists_frame_basis`, `BVBFV.card_frame`, `BVBFV.top_le_ker_sup_span`.
* `BVBFV.abs_berezinian_frames`
-/

open Module

noncomputable section

namespace BVBFV

variable {V : ℤ → Type*} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  {V₀ : ℤ → Type*} [∀ g, AddCommGroup (V₀ g)] [∀ g, Module ℝ (V₀ g)]

/-- The frame `Φ u, E, D E` of degree `k`. -/
def frameFamily (Φ : ∀ g, V₀ g →ₗ[ℝ] V g) (D : ∀ g k, V g →ₗ[ℝ] V k) (u : GradedBasis V₀)
    {ι : ℤ → Type*} (E : ∀ k, ι k → V k) (k : ℤ) :
    Fin (finrank ℝ (V₀ k)) ⊕ ι k ⊕ ι (k + 1) → V k :=
  Sum.elim (fun i => Φ k (u k i)) (Sum.elim (E k) fun r => D (k + 1) k (E (k + 1) r))

variable {Φ : ∀ g, V₀ g →ₗ[ℝ] V g} {D : ∀ g k, V g →ₗ[ℝ] V k}

theorem ker_succ (k : ℤ) :
    LinearMap.ker (D (k + 1) k) = LinearMap.ker (D (k + 1) (k + 1 - 1)) := by
  have : ∀ j, j = k → LinearMap.ker (D (k + 1) k) = LinearMap.ker (D (k + 1) j) := by
    rintro j rfl
    rfl
  exact this _ (by ring)

variable (hker : ∀ g, LinearMap.ker (D g (g - 1)) =
    LinearMap.range (Φ g) ⊔ LinearMap.range (D (g + 1) g))
  (hdisj : ∀ g, Disjoint (LinearMap.range (Φ g)) (LinearMap.range (D (g + 1) g)))
  (hΦ : ∀ g, Function.Injective (Φ g)) (u : GradedBasis V₀)
  {ι : ℤ → Type*} [∀ k, Fintype (ι k)] {E : ∀ k, ι k → V k}
  (hind : ∀ k, ∀ c : ι k → ℝ, D k (k - 1) (∑ r, c r • E k r) = 0 → c = 0)
  (hspan : ∀ k, ⊤ ≤ LinearMap.ker (D k (k - 1)) ⊔ Submodule.span ℝ (Set.range (E k)))

include hker in
theorem differential_frame_eq_zero (k : ℤ) (x : V₀ k) : D k (k - 1) (Φ k x) = 0 := by
  rw [← LinearMap.mem_ker, hker]
  exact Submodule.mem_sup_left ⟨x, rfl⟩

include hker in
theorem differential_differential_eq_zero (k : ℤ) (v : V (k + 1)) :
    D k (k - 1) (D (k + 1) k v) = 0 := by
  rw [← LinearMap.mem_ker, hker]
  exact Submodule.mem_sup_right ⟨v, rfl⟩

include hker hdisj hΦ hind hspan in
/-- The vectors of a frame form a basis. -/
theorem exists_frame_basis (k : ℤ) :
    ∃ F : Basis (Fin (finrank ℝ (V₀ k)) ⊕ ι k ⊕ ι (k + 1)) ℝ (V k),
      ⇑F = frameFamily Φ D u E k := by
  have hli : LinearIndependent ℝ (frameFamily Φ D u E k) := by
    refine Fintype.linearIndependent_iff.2 fun c hc => ?_
    simp only [Fintype.sum_sum_type, frameFamily, Sum.elim_inl, Sum.elim_inr, ← map_smul,
      ← map_sum] at hc
    have hc' := congrArg (D k (k - 1)) hc
    simp only [map_add, map_zero, differential_frame_eq_zero hker,
      differential_differential_eq_zero hker, zero_add, add_zero] at hc'
    have hE : (fun r => c (.inr (.inl r))) = 0 := hind k _ hc'
    have hE' : ∑ r, c (.inr (.inl r)) • E k r = 0 := by simp [congrFun hE]
    rw [hE', zero_add] at hc
    have hmem : Φ k (∑ i, c (.inl i) • u k i) ∈ LinearMap.range (D (k + 1) k) :=
      ⟨-∑ r, c (.inr (.inr r)) • E (k + 1) r, by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left hc).symm⟩
    have hu := Submodule.disjoint_def.1 (hdisj k) _ ⟨_, rfl⟩ hmem
    rw [hu, zero_add, ← LinearMap.mem_ker, ker_succ, LinearMap.mem_ker] at hc
    have h₀ := Fintype.linearIndependent_iff.1 (u k).linearIndependent _
      ((map_eq_zero_iff _ (hΦ k)).1 hu)
    rintro (i | r | r)
    · exact h₀ i
    · exact congrFun hE r
    · exact congrFun (hind (k + 1) _ hc) r
  refine ⟨Basis.mk hli fun v _ => ?_, Basis.coe_mk _ _⟩
  set S := Submodule.span ℝ (Set.range (frameFamily Φ D u E k))
  have hΦS : LinearMap.range (Φ k) ≤ S := by
    rintro _ ⟨x, rfl⟩
    rw [← (u k).sum_repr x, map_sum]
    exact Submodule.sum_mem _ fun i _ => by
      rw [map_smul]
      exact S.smul_mem _ (Submodule.subset_span ⟨.inl i, rfl⟩)
  have hDS : LinearMap.range (D (k + 1) k) ≤ S := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨z, hz, y, hy, rfl⟩ := Submodule.mem_sup.1 (hspan (k + 1) (Submodule.mem_top (x := x)))
    rw [map_add, show D (k + 1) k z = 0 by rwa [← LinearMap.mem_ker, ker_succ], zero_add]
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hy
    rw [map_sum]
    exact Submodule.sum_mem _ fun r _ => by
      rw [map_smul]
      exact S.smul_mem _ (Submodule.subset_span ⟨.inr (.inr r), rfl⟩)
  obtain ⟨z, hz, y, hy, rfl⟩ := Submodule.mem_sup.1 (hspan k (Submodule.mem_top (x := v)))
  refine S.add_mem ?_ ?_
  · rw [hker] at hz
    exact sup_le hΦS hDS hz
  · have hsub : Set.range (E k) ⊆ Set.range (frameFamily Φ D u E k) := by
      rintro _ ⟨r, rfl⟩
      exact ⟨.inr (.inl r), rfl⟩
    exact Submodule.span_mono hsub hy

omit [∀ k, Fintype (ι k)] in
include hker in
/-- A basis whose members are those of the frame shows that `E` completes the cycles. -/
theorem top_le_ker_sup_span {w : GradedBasis V}
    (hw : ∀ k, Set.range (w k) ⊆ Set.range (frameFamily Φ D u E k)) (k : ℤ) :
    ⊤ ≤ LinearMap.ker (D k (k - 1)) ⊔ Submodule.span ℝ (Set.range (E k)) := by
  rw [← (w k).span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  obtain ⟨z, hz⟩ := hw k ⟨i, rfl⟩
  rw [← hz]
  rcases z with i | x | x
  · exact Submodule.mem_sup_left (differential_frame_eq_zero hker k _)
  · exact Submodule.mem_sup_right (Submodule.subset_span ⟨x, rfl⟩)
  · exact Submodule.mem_sup_left (differential_differential_eq_zero hker k _)

include hind hspan in
/-- A completion of the cycles is a basis of the quotient by them. -/
theorem exists_quotient_basis (k : ℤ) :
    ∃ B : Basis (ι k) ℝ (V k ⧸ LinearMap.ker (D k (k - 1))),
      ∀ r, B r = Submodule.Quotient.mk (E k r) := by
  have hli : LinearIndependent ℝ fun r => (LinearMap.ker (D k (k - 1))).mkQ (E k r) := by
    refine Fintype.linearIndependent_iff.2 fun c hc => congrFun (hind k c ?_)
    simp only [← map_smul, ← map_sum] at hc
    exact (Submodule.Quotient.mk_eq_zero _).1 hc
  refine ⟨Basis.mk hli fun x _ => ?_, fun r => Basis.mk_apply _ _ r⟩
  obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ x
  obtain ⟨z, hz, y, hy, rfl⟩ := Submodule.mem_sup.1 (hspan k (Submodule.mem_top (x := v)))
  rw [map_add, show (LinearMap.ker (D k (k - 1))).mkQ z = 0 from
    (Submodule.Quotient.mk_eq_zero _).2 hz, zero_add]
  rw [show Set.range (fun r => (LinearMap.ker (D k (k - 1))).mkQ (E k r)) =
    (LinearMap.ker (D k (k - 1))).mkQ '' Set.range (E k) from Set.range_comp _ _,
    Submodule.span_image]
  exact ⟨y, hy, rfl⟩

include hind hspan in
/-- The number of vectors completing the cycles. -/
theorem card_frame (k : ℤ) :
    Fintype.card (ι k) = finrank ℝ (V k ⧸ LinearMap.ker (D k (k - 1))) := by
  obtain ⟨B, -⟩ := exists_quotient_basis hind hspan k
  exact (finrank_eq_card_basis B).symm

/-- Bases with the same members have a change of determinant one, up to sign. -/
theorem abs_det_eq_of_range_subset {X : Type*} [AddCommGroup X] [Module ℝ X] {μ ν : Type*}
    [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν] (F : Basis μ ℝ X) (w : Basis ν ℝ X)
    (h : Set.range F ⊆ Set.range w) (σ : μ ≃ ν) :
    ∀ z : Basis ν ℝ X, |z.det w| = |z.det (F.reindex σ)| := fun z => by
  have h1 := abs_det_eq_of_mem_range (F.reindex σ) w LinearMap.id Function.injective_id fun i => by
    rw [LinearMap.id_apply]
    exact h (by rw [Basis.reindex_apply]; exact ⟨_, rfl⟩)
  rw [LinearMap.det_id, abs_one] at h1
  rw [← z.det_mul_det (F.reindex σ) w, abs_mul, h1, mul_one]

variable {ι' : ℤ → Type*} [∀ k, Fintype (ι' k)] {E' : ∀ k, ι' k → V k}
  (hind' : ∀ k, ∀ c : ι' k → ℝ, D k (k - 1) (∑ r, c r • E' k r) = 0 → c = 0)
  (hspan' : ∀ k, ⊤ ≤ LinearMap.ker (D k (k - 1)) ⊔ Submodule.span ℝ (Set.range (E' k)))

include hker hdisj hΦ hind hspan hind' hspan' in
/-- **Two frames differ by a Berezinian of absolute value one.** -/
theorem abs_berezinian_frames (hfin : {g | Nontrivial (V g)}.Finite) {w w' : GradedBasis V}
    (hw : ∀ k, Set.range (w k) = Set.range (frameFamily Φ D u E k))
    (hw' : ∀ k, Set.range (w' k) = Set.range (frameFamily Φ D u E' k)) :
    |berezinian w w'| = 1 := by
  classical
  choose F hF using exists_frame_basis hker hdisj hΦ u hind hspan
  choose B hB using exists_quotient_basis hind hspan
  choose B' hB' using exists_quotient_basis hind' hspan'
  -- the second family on the indices of the first
  let τ : ∀ k, ι k ≃ ι' k := fun k => (B k).indexEquiv (B' k)
  let E'' : ∀ k, ι k → V k := fun k => E' k ∘ τ k
  have hrange : ∀ k, Set.range (frameFamily Φ D u E'' k) = Set.range (frameFamily Φ D u E' k) := by
    intro k
    have : frameFamily Φ D u E'' k = frameFamily Φ D u E' k ∘
        (Equiv.refl _).sumCongr ((τ k).sumCongr (τ (k + 1))) := by
      funext x
      rcases x with i | r | r <;> rfl
    rw [this, EquivLike.range_comp]
  set a : ℤ → ℝ := fun k => |(B k).det ((B' k).reindex (τ k).symm)| with ha
  have ha0 : ∀ k, a k ≠ 0 := fun k => abs_ne_zero.2 ((B k).isUnit_det _).ne_zero
  have ha1 : ∀ k, Subsingleton (V k) → a k = 1 := fun k hk => by
    have : Subsingleton (V k ⧸ LinearMap.ker (D k (k - 1))) :=
      Function.Surjective.subsingleton (Submodule.mkQ_surjective _)
    have : IsEmpty (ι k) := ⟨fun r => (B k).ne_zero r (Subsingleton.elim _ _)⟩
    simp [ha]
  have key : ∀ k, |(w k).det (w' k)| = a k * a (k + 1) := by
    intro k
    obtain ⟨F', hF'⟩ := exists_frame_basis hker hdisj hΦ u (E := E'')
      (fun j c hc => by
        have := hind' j (c ∘ (τ j).symm) (by
          refine Eq.trans (congrArg _ ?_) hc
          exact Fintype.sum_equiv (τ j).symm _ _ fun r => by simp [E''])
        funext r
        simpa using congrFun this (τ j r))
      (fun j => by
        rw [show Set.range (E'' j) = Set.range (E' j) from EquivLike.range_comp _ _]
        exact hspan' j) k
    let σ : Fin (finrank ℝ (V₀ k)) ⊕ ι k ⊕ ι (k + 1) ≃ Fin (finrank ℝ (V k)) :=
      (F k).indexEquiv (w k)
    rw [abs_det_eq_of_range_subset F' (w' k) (by rw [hF', hrange, hw']) σ,
      ← (w k).det_mul_det ((F k).reindex σ), abs_mul,
      abs_det_eq_of_mem_range (w k) ((F k).reindex σ) LinearMap.id Function.injective_id
        (fun i => by
          rw [LinearMap.id_apply, Basis.range_reindex, hF, ← hw]
          exact ⟨i, rfl⟩),
      LinearMap.det_id, abs_one, one_mul,
      show ((F k).reindex σ).det (F'.reindex σ) = (F k).det F' by
        rw [Basis.det_reindex]; congr 1; funext i; simp]
    set M : Matrix (ι k) (ι k) ℝ := (B k).toMatrix ((B' k).reindex (τ k).symm)
    set M' : Matrix (ι (k + 1)) (ι (k + 1)) ℝ :=
      (B (k + 1)).toMatrix ((B' (k + 1)).reindex (τ (k + 1)).symm)
    have hB'' : ∀ j r, Submodule.Quotient.mk (E'' j r) = (B' j).reindex (τ j).symm r := fun j r => by
      simp [E'', hB']
    -- coordinates in the frame
    have hmid : ∀ v r, (F k).repr v (.inr (.inl r)) = (B k).repr (Submodule.Quotient.mk v) r := by
      intro v r
      refine LinearMap.congr_fun ((F k).ext (f₁ := (F k).coord (.inr (.inl r)))
        (f₂ := (B k).coord r ∘ₗ (LinearMap.ker (D k (k - 1))).mkQ) fun x => ?_) v
      rw [Basis.coord_apply, Basis.repr_self]
      rcases x with i | s | s <;> simp only [hF, frameFamily, Sum.elim_inl, Sum.elim_inr,
        LinearMap.comp_apply, Submodule.mkQ_apply, Basis.coord_apply]
      · rw [(Submodule.Quotient.mk_eq_zero _).2 (differential_frame_eq_zero hker k _)]
        simp
      · rw [← hB, Basis.repr_self]
        simp [Finsupp.single_apply]
      · rw [(Submodule.Quotient.mk_eq_zero _).2 (differential_differential_eq_zero hker k _)]
        simp
    have hlast : ∀ v r, (F k).repr (D (k + 1) k v) (.inr (.inr r)) =
        (B (k + 1)).repr (Submodule.Quotient.mk v) r := by
      intro v r
      refine LinearMap.congr_fun ((F (k + 1)).ext
        (f₁ := (F k).coord (.inr (.inr r)) ∘ₗ D (k + 1) k)
        (f₂ := (B (k + 1)).coord r ∘ₗ (LinearMap.ker (D (k + 1) (k + 1 - 1))).mkQ) fun x => ?_) v
      rcases x with i | s | s <;> simp only [hF, frameFamily, Sum.elim_inl, Sum.elim_inr,
        LinearMap.comp_apply, Submodule.mkQ_apply, Basis.coord_apply]
      · rw [(Submodule.Quotient.mk_eq_zero _).2 (differential_frame_eq_zero hker _ _),
          show D (k + 1) k (Φ (k + 1) (u (k + 1) i)) = 0 by
            rw [← LinearMap.mem_ker, ker_succ]; exact differential_frame_eq_zero hker _ _]
        simp
      · rw [← hB, Basis.repr_self, show D (k + 1) k (E (k + 1) s) = F k (.inr (.inr s)) by
          rw [hF]; rfl, Basis.repr_self]
        simp [Finsupp.single_apply]
      · rw [(Submodule.Quotient.mk_eq_zero _).2 (differential_differential_eq_zero hker _ _),
          show D (k + 1) k (D (k + 1 + 1) (k + 1) (E (k + 1 + 1) s)) = 0 by
            rw [← LinearMap.mem_ker, ker_succ]; exact differential_differential_eq_zero hker _ _]
        simp
    have hmat : (F k).toMatrix F' = Matrix.fromBlocks 1
        (Matrix.of fun i c => (F k).toMatrix F' (.inl i) (.inr c)) 0
        (Matrix.fromBlocks M 0
          (Matrix.of fun s c => (F k).toMatrix F' (.inr (.inr s)) (.inr (.inl c))) M') := by
      have hu' : ∀ i, F' (.inl i) = F k (.inl i) := fun i => by rw [hF, hF']; rfl
      ext i j
      rcases j with j | j | j
      · rw [Basis.toMatrix_apply, hu', Basis.repr_self]
        rcases i with i | i | i <;> simp [Matrix.one_apply, Finsupp.single_apply, eq_comm]
      · rcases i with i | i | i <;> simp only [Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁,
          Matrix.of_apply]
        rw [Basis.toMatrix_apply, hmid, hF', frameFamily, Sum.elim_inr, Sum.elim_inl, hB'']
        rfl
      · rcases i with i | i | i <;> simp only [Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₂,
          Matrix.of_apply, Matrix.zero_apply]
        · rw [Basis.toMatrix_apply, hmid, hF', frameFamily, Sum.elim_inr, Sum.elim_inr,
            (Submodule.Quotient.mk_eq_zero _).2 (differential_differential_eq_zero hker k _)]
          simp
        · rw [Basis.toMatrix_apply, hF', frameFamily, Sum.elim_inr, Sum.elim_inr, hlast, hB'']
          rfl
    rw [Basis.det_apply, hmat, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul,
      Matrix.det_fromBlocks_zero₁₂, abs_mul]
    rfl
  have hsupp : ∀ f : ℤ → ℤ, (Function.mulSupport fun k => a k ^ f k).Finite := fun f =>
    hfin.subset fun k hk => by
      by_contra h
      refine hk ?_
      change a k ^ f k = 1
      rw [ha1 k (not_nontrivial_iff_subsingleton.1 h), one_zpow]
  let sgn : ℤ → ℤ := fun k => ((k.negOnePow : ℤˣ) : ℤ)
  have hsum : ∀ k, sgn k = -sgn (k + 1) := fun k => by
    simp only [sgn, Int.negOnePow_succ, Units.val_neg, neg_neg]
  rw [berezinian_eq_prod w w' (s := hfin.toFinset) fun g hg => hfin.mem_toFinset.2 hg,
    Finset.abs_prod]
  simp only [abs_zpow, key, mul_zpow]
  have hfull : ∏ k ∈ hfin.toFinset, a k ^ sgn k * a (k + 1) ^ sgn k =
      ∏ᶠ k, a k ^ sgn k * a (k + 1) ^ sgn k := by
    refine (finprod_eq_prod_of_mulSupport_subset _ fun k hk => ?_).symm
    by_contra h
    have hk' : Subsingleton (V k) := not_nontrivial_iff_subsingleton.1 fun hn =>
      h (hfin.mem_toFinset.2 hn)
    refine hk ?_
    change a k ^ sgn k * a (k + 1) ^ sgn k = 1
    rw [← mul_zpow, ← key k]
    have : IsEmpty (Fin (finrank ℝ (V k))) := ⟨fun i => (w k).ne_zero i (Subsingleton.elim _ _)⟩
    simp
  rw [hfull, finprod_mul_distrib (hsupp sgn)]
  · rw [show (∏ᶠ k, a (k + 1) ^ sgn k) = ∏ᶠ k, a k ^ (-sgn k) from
      (finprod_congr fun k => by rw [hsum k]; rfl).trans (finprod_comp_equiv (Equiv.addRight (1 : ℤ))
        (f := fun k => a k ^ (-sgn k))), ← finprod_mul_distrib (hsupp sgn) (hsupp _)]
    exact finprod_eq_one_of_forall_eq_one fun k => by
      rw [zpow_neg, mul_inv_cancel₀ (zpow_ne_zero _ (ha0 k))]
  · refine ((hfin.image fun k => k - 1)).subset fun k hk => ⟨k + 1, ?_, by ring⟩
    by_contra h
    refine hk ?_
    change a (k + 1) ^ sgn k = 1
    rw [ha1 _ (not_nontrivial_iff_subsingleton.1 h), one_zpow]

end BVBFV
