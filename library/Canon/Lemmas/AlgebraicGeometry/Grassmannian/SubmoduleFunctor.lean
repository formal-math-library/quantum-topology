import Canon.Lemmas.AlgebraicGeometry.Grassmannian.DoubleSubmodule
import Canon.Lemmas.AlgebraicGeometry.Grassmannian.Relative

/-!
# Closed families of projective quotients of all ranks over a scheme

Let `Y` be a scheme over `k` and let `C` be a closed condition on pairs of a point `x` of `Y` in
`A` and a submodule `N` of `A^ι` which implies that `A^ι ⧸ N` is projective.  The rank of the
quotient need not be constant.  The pairs satisfying `C` are the points of a scheme projective
over `Y`: `N` is sent to the point `N × orth N` of a single Grassmannian.

## Main result

* `Grassmannian.exists_projective_submoduleFunctor`
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Matrix

universe u

namespace Grassmannian

section Split

variable {A : Type u} [CommRing A] {ι : Type u} [Fintype ι] [DecidableEq ι]

variable (A ι) in
/-- The projection of `A^(ι ⊕ ι)` to the first summand, as a matrix. -/
def fstMatrix : Matrix (ι ⊕ ι) (ι ⊕ ι) A :=
  Matrix.fromBlocks 1 0 0 0

lemma fstMatrix_mulVec (v : ι ⊕ ι → A) :
    fstMatrix A ι *ᵥ v = Sum.elim (v ∘ Sum.inl) (0 : ι → A) := by
  rw [fstMatrix]
  conv_lhs => rw [← Sum.elim_comp_inl_inr v, Matrix.fromBlocks_mulVec]
  simp

/-- `M` splits along the two summands and its halves are orthogonal. -/
def IsSplitOrthogonal (M : Submodule A (ι ⊕ ι → A)) : Prop :=
  (∀ v ∈ M, fstMatrix A ι *ᵥ v ∈ M) ∧ ∀ v ∈ M, ∀ w ∈ M, (v ∘ Sum.inl) ⬝ᵥ (w ∘ Sum.inr) = 0

lemma isSplitOrthogonal_doubleSubmodule (N : Submodule A (ι → A)) :
    IsSplitOrthogonal (doubleSubmodule N) := by
  refine ⟨fun v hv ↦ ?_, fun v hv w hw ↦ ?_⟩
  · rw [fstMatrix_mulVec, mem_doubleSubmodule, Sum.elim_comp_inl, Sum.elim_comp_inr]
    exact ⟨hv.1, zero_mem _⟩
  · rw [dotProduct_comm]
    exact mem_orth.1 hw.2 _ hv.1

/-- A split orthogonal submodule of full rank is `N × orth N` for a submodule `N` with projective
quotient. -/
theorem exists_eq_doubleSubmodule {M : Submodule A (ι ⊕ ι → A)}
    (hM : IsLocallyPresented (Fintype.card ι) M) (h : IsSplitOrthogonal M) :
    ∃ N : Submodule A (ι → A), Module.Projective A ((ι → A) ⧸ N) ∧ M = doubleSubmodule N := by
  have hproj := hM.quotient_properties.2.1
  let inl : (ι → A) →ₗ[A] (ι ⊕ ι → A) :=
    { toFun := fun v ↦ Sum.elim v (0 : ι → A)
      map_add' := fun a b ↦ by ext (i | i) <;> simp
      map_smul' := fun c a ↦ by ext (i | i) <;> simp }
  let N : Submodule A (ι → A) := M.comap inl
  have hfst : ∀ v ∈ M, LinearMap.funLeft A A Sum.inl v ∈ N := fun v hv ↦ by
    have := h.1 v hv
    rwa [fstMatrix_mulVec] at this
  have hN : Module.Projective A ((ι → A) ⧸ N) := by
    refine Module.Projective.of_split (N.mapQ M inl le_rfl)
      (M.mapQ N (LinearMap.funLeft A A Sum.inl) hfst) (LinearMap.ext fun x ↦ ?_)
    obtain ⟨x, rfl⟩ := N.mkQ_surjective x
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply, LinearMap.id_apply]
    exact congrArg _ (funext fun i ↦ rfl)
  refine ⟨N, hN, ?_⟩
  have hle : M ≤ doubleSubmodule N := fun v hv ↦ ⟨hfst v hv, fun u hu ↦ by
    have := h.2 _ hu v hv
    rwa [dotProduct_comm] at this⟩
  refine eq_of_forall_exists fun p ↦ ?_
  obtain ⟨g, hg, L, hL⟩ := hM p
  obtain ⟨g', hg', L', hL'⟩ := isLocallyPresented_doubleSubmodule N p
  refine ⟨g * g', fun hmem ↦ (p.2.mem_or_mem hmem).elim hg hg', ?_⟩
  let _ : Algebra (Localization.Away g) (Localization.Away (g * g')) :=
    (IsLocalization.Away.awayToAwayRight (S := Localization.Away g) g g').toAlgebra
  let _ : Algebra (Localization.Away g') (Localization.Away (g * g')) :=
    (IsLocalization.Away.awayToAwayLeft (S := Localization.Away g') g' g).toAlgebra
  have : IsScalarTower A (Localization.Away g) (Localization.Away (g * g')) :=
    IsScalarTower.of_algebraMap_eq fun a ↦
      (IsLocalization.Away.awayToAwayRight_eq g g' a).symm
  have : IsScalarTower A (Localization.Away g') (Localization.Away (g * g')) :=
    IsScalarTower.of_algebraMap_eq fun a ↦
      (IsLocalization.Away.awayToAwayLeft_eq g' g a).symm
  have e1 := hL.map (Localization.Away (g * g'))
  have e2 := hL'.map (Localization.Away (g * g'))
  rw [extendSubmodule_extendSubmodule] at e1 e2
  exact e1.eq_of_le e2 (Submodule.span_mono (Set.image_mono hle))

/-- An ideal decides when a point becomes split orthogonal. -/
theorem exists_ideal_isSplitOrthogonal (M : Submodule A (ι ⊕ ι → A))
    [Module.Projective A ((ι ⊕ ι → A) ⧸ M)] :
    ∃ I : Ideal A, ∀ (B : Type u) [CommRing B] [Algebra A B],
      IsSplitOrthogonal (extendSubmodule B M) ↔ I ≤ RingHom.ker (algebraMap A B) := by
  obtain ⟨I, hI⟩ := exists_ideal_stable_extendSubmodule.{u, u} M {fstMatrix A ι}
  refine ⟨I ⊔ Ideal.span {a | ∃ v ∈ M, ∃ w ∈ M, a = (v ∘ Sum.inl) ⬝ᵥ (w ∘ Sum.inr)},
    fun B _ _ ↦ ?_⟩
  rw [sup_le_iff, ← hI B, Ideal.span_le, IsSplitOrthogonal]
  have hmat : (fstMatrix A ι).map (algebraMap A B) = fstMatrix B ι := by
    simp [fstMatrix, Matrix.fromBlocks_map]
  refine and_congr ?_ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simp only [Set.mem_singleton_iff, forall_eq, hmat]
  · rintro _ ⟨v, hv, w, hw, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, RingHom.map_dotProduct]
    exact h _ (vectorMap_mem_extendSubmodule (B := B) hv) _
      (vectorMap_mem_extendSubmodule (B := B) hw)
  · have hgen : ∀ v ∈ M, ∀ w ∈ extendSubmodule B M,
        (vectorMap B v ∘ Sum.inl) ⬝ᵥ (w ∘ Sum.inr) = 0 := fun v hv w hw ↦ by
      rw [extendSubmodule] at hw
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨w, hw, rfl⟩ := hw
        show (algebraMap A B ∘ (v ∘ Sum.inl)) ⬝ᵥ (algebraMap A B ∘ (w ∘ Sum.inr)) = 0
        rw [← RingHom.map_dotProduct]
        exact RingHom.mem_ker.1 (h ⟨v, hv, w, hw, rfl⟩)
      | zero => exact dotProduct_zero _
      | add a b _ _ ha hb =>
        show _ ⬝ᵥ ((a ∘ Sum.inr) + (b ∘ Sum.inr)) = 0
        rw [dotProduct_add, ha, hb, add_zero]
      | smul c a _ ha =>
        show _ ⬝ᵥ (c • (a ∘ Sum.inr)) = 0
        rw [dotProduct_smul, ha, smul_zero]
    intro v hv w hw
    rw [extendSubmodule] at hv
    induction hv using Submodule.span_induction with
    | mem v hv => obtain ⟨v, hv, rfl⟩ := hv; exact hgen v hv w hw
    | zero => exact zero_dotProduct _
    | add a b _ _ ha hb =>
      show ((a ∘ Sum.inl) + (b ∘ Sum.inl)) ⬝ᵥ _ = 0
      rw [add_dotProduct, ha, hb, add_zero]
    | smul c a _ ha =>
      show (c • (a ∘ Sum.inl)) ⬝ᵥ _ = 0
      rw [smul_dotProduct, ha, smul_zero]

end Split

variable {k : Type u} [CommRing k] {ι : Type u} [Fintype ι] {Y : Scheme.{u}}
  {p : Y ⟶ Spec (.of k)}

/-- A closed condition on pairs `(x, N)`, carried to the points `N × orth N`, is still closed. -/
lemma exists_ideal_doubleCondition
    (C : ∀ (A : Type u) [CommRing A] [Algebra k A], BasePoint p A → Submodule A (ι → A) → Prop)
    (hC : ∀ (A : Type u) [CommRing A] [Algebra k A] (x : BasePoint p A)
      (N : Submodule A (ι → A)), Module.Projective A ((ι → A) ⧸ N) → ∃ I : Ideal A,
        ∀ (B : Type u) [CommRing B] [Algebra k B] [Algebra A B] [IsScalarTower k A B],
          C B (x.map (IsScalarTower.toAlgHom k A B)) (extendSubmodule B N) ↔
            I ≤ RingHom.ker (algebraMap A B))
    (A : Type u) [CommRing A] [Algebra k A] (x : BasePoint p A) (M : Submodule A (ι ⊕ ι → A))
    (hM : IsLocallyPresented (Fintype.card ι) M) :
    ∃ I : Ideal A, ∀ (B : Type u) [CommRing B] [Algebra k B] [Algebra A B] [IsScalarTower k A B],
      (∃ N, C B (x.map (IsScalarTower.toAlgHom k A B)) N ∧
          extendSubmodule B M = doubleSubmodule N) ↔
        I ≤ RingHom.ker (algebraMap A B) := by
  classical
  have := hM.quotient_properties.2.1
  obtain ⟨I, hI⟩ := exists_ideal_isSplitOrthogonal M
  have hsplit : IsSplitOrthogonal (extendSubmodule (A ⧸ I) M) :=
    (hI _).2 (Ideal.Quotient.algebraMap_eq I ▸ Ideal.mk_ker.ge)
  obtain ⟨N, hN, hMN⟩ :=
    exists_eq_doubleSubmodule (isLocallyPresented_extendSubmodule hM (A ⧸ I)) hsplit
  obtain ⟨J, hJ⟩ := hC (A ⧸ I) (x.map (IsScalarTower.toAlgHom k A (A ⧸ I))) N hN
  refine ⟨J.comap (Ideal.Quotient.mk I), fun B _ _ _ _ ↦ ⟨?_, fun h ↦ ?_⟩⟩
  all_goals have hI' : ∀ h : I ≤ RingHom.ker (algebraMap A B),
      ∃ θ : (A ⧸ I) →+* B, θ.comp (algebraMap A (A ⧸ I)) = algebraMap A B := fun h ↦
    ⟨Ideal.Quotient.lift I (algebraMap A B) h, RingHom.ext fun a ↦ Ideal.Quotient.lift_mk I _ h⟩
  · rintro ⟨N', hCN', hN'⟩
    have hle : I ≤ RingHom.ker (algebraMap A B) :=
      (hI B).1 (hN' ▸ isSplitOrthogonal_doubleSubmodule N')
    obtain ⟨θ, hθ⟩ := hI' hle
    let _ : Algebra (A ⧸ I) B := θ.toAlgebra
    have : IsScalarTower A (A ⧸ I) B := IsScalarTower.of_algebraMap_eq' hθ.symm
    have : IsScalarTower k (A ⧸ I) B := IsScalarTower.of_algebraMap_eq' <| by
      rw [IsScalarTower.algebraMap_eq k A B, IsScalarTower.algebraMap_eq k A (A ⧸ I),
        ← RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq A (A ⧸ I) B]
    rw [← extendSubmodule_extendSubmodule (B := A ⧸ I) B M, hMN,
      extendSubmodule_doubleSubmodule] at hN'
    rw [← doubleSubmodule_injective hN'] at hCN'
    have hx : (x.map (IsScalarTower.toAlgHom k A (A ⧸ I))).map
        (IsScalarTower.toAlgHom k (A ⧸ I) B) = x.map (IsScalarTower.toAlgHom k A B) := by
      refine Subtype.ext ?_
      show Spec.map (CommRingCat.ofHom θ) ≫ Spec.map (CommRingCat.ofHom (algebraMap A (A ⧸ I))) ≫
        x.1 = Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ x.1
      rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, hθ]
    rw [← hx, hJ B] at hCN'
    intro a ha
    rw [RingHom.mem_ker, IsScalarTower.algebraMap_apply A (A ⧸ I) B]
    exact hCN' ha
  · have hle : I ≤ RingHom.ker (algebraMap A B) := fun a ha ↦ h <| by
      rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 ha]
      exact zero_mem J
    obtain ⟨θ, hθ⟩ := hI' hle
    let _ : Algebra (A ⧸ I) B := θ.toAlgebra
    have : IsScalarTower A (A ⧸ I) B := IsScalarTower.of_algebraMap_eq' hθ.symm
    have : IsScalarTower k (A ⧸ I) B := IsScalarTower.of_algebraMap_eq' <| by
      rw [IsScalarTower.algebraMap_eq k A B, IsScalarTower.algebraMap_eq k A (A ⧸ I),
        ← RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq A (A ⧸ I) B]
    have hJle : J ≤ RingHom.ker (algebraMap (A ⧸ I) B) := fun b hb ↦ by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
      rw [RingHom.mem_ker, ← Ideal.Quotient.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
      exact h hb
    refine ⟨extendSubmodule B N, ?_, ?_⟩
    · have hx : (x.map (IsScalarTower.toAlgHom k A (A ⧸ I))).map
          (IsScalarTower.toAlgHom k (A ⧸ I) B) = x.map (IsScalarTower.toAlgHom k A B) := by
        refine Subtype.ext ?_
        show Spec.map (CommRingCat.ofHom θ) ≫
          Spec.map (CommRingCat.ofHom (algebraMap A (A ⧸ I))) ≫ x.1 =
            Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ x.1
        rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, hθ]
      rw [← hx]
      exact (hJ B).2 hJle
    · rw [← extendSubmodule_extendSubmodule (B := A ⧸ I) B M, hMN,
        extendSubmodule_doubleSubmodule]

/-- **Closed families of projective quotients are projective over the base.**  A closed condition
`C` on pairs of a point of `Y` and a submodule of `A^ι`, implying a projective quotient, is
represented by a scheme projective over `Y`, naturally in the ring. -/
theorem exists_projective_submoduleFunctor
    (C : ∀ (A : Type u) [CommRing A] [Algebra k A], BasePoint p A → Submodule A (ι → A) → Prop)
    (hproj : ∀ (A : Type u) [CommRing A] [Algebra k A] (x : BasePoint p A)
      (N : Submodule A (ι → A)), C A x N → Module.Projective A ((ι → A) ⧸ N))
    (hC : ∀ (A : Type u) [CommRing A] [Algebra k A] (x : BasePoint p A)
      (N : Submodule A (ι → A)), Module.Projective A ((ι → A) ⧸ N) → ∃ I : Ideal A,
        ∀ (B : Type u) [CommRing B] [Algebra k B] [Algebra A B] [IsScalarTower k A B],
          C B (x.map (IsScalarTower.toAlgHom k A B)) (extendSubmodule B N) ↔
            I ≤ RingHom.ker (algebraMap A B)) :
    ∃ (Z : Scheme.{u}) (q : Z ⟶ Y),
      (∃ (n : ℕ) (g : Z ⟶ pullback p (projectiveSpaceToBase n k)),
        IsClosedImmersion g ∧ g ≫ pullback.fst _ _ = q) ∧
      ∃ e : ∀ (A : Type u) [CommRing A] [Algebra k A], BasePoint (q ≫ p) A ≃
          {xN : BasePoint p A × Submodule A (ι → A) // C A xN.1 xN.2},
        (∀ (A : Type u) [CommRing A] [Algebra k A] (h : BasePoint (q ≫ p) A),
          (e A h).1.1.1 = h.1 ≫ q) ∧
        ∀ (A B : Type u) [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [Algebra A B]
          [IsScalarTower k A B] (h : BasePoint (q ≫ p) A),
          (e B (h.map (IsScalarTower.toAlgHom k A B))).1.2 = extendSubmodule B (e A h).1.2 := by
  classical
  obtain ⟨Z, i, hi, ⟨n, g, hg, hgq⟩, hZ⟩ := exists_projective_of_closedCondition
    (ι := ι ⊕ ι) (Fintype.card ι) p (fun A _ _ x M ↦ ∃ N, C A x N ∧ M = doubleSubmodule N)
    fun A _ _ x M hM ↦ exists_ideal_doubleCondition C hC A x M hM
  let q : Z ⟶ Y := i ≫ pullback.fst _ _
  -- the two halves of a point of `Z`
  have hbase : ∀ (A : Type u) [CommRing A] [Algebra k A] (h : BasePoint (q ≫ p) A),
      (h.1 ≫ q) ≫ p = Spec.map (CommRingCat.ofHom (algebraMap k A)) ∧
      (h.1 ≫ i ≫ pullback.snd _ _) ≫ toBase k (ι ⊕ ι) (Fintype.card ι) =
        Spec.map (CommRingCat.ofHom (algebraMap k A)) := by
    intro A _ _ h
    refine ⟨by rw [Category.assoc, h.2], ?_⟩
    simp only [Category.assoc, ← pullback.condition]
    exact (congrArg (h.1 ≫ ·) (Category.assoc _ _ _).symm).trans h.2
  have hfac : ∀ (A : Type u) [CommRing A] [Algebra k A] (h : BasePoint (q ≫ p) A),
      ∃ N, C A ⟨h.1 ≫ q, (hbase A h).1⟩ N ∧
        (pointsEquiv k (ι ⊕ ι) (Fintype.card ι) A ⟨_, (hbase A h).2⟩).1 = doubleSubmodule N :=
    fun A _ _ h ↦ (hZ A ⟨h.1 ≫ q, (hbase A h).1⟩ ⟨_, (hbase A h).2⟩).1 ⟨h.1, pullback.hom_ext
      (by rw [pullback.lift_fst, Category.assoc]) (by rw [pullback.lift_snd, Category.assoc])⟩
  let toPair : ∀ (A : Type u) [CommRing A] [Algebra k A], BasePoint (q ≫ p) A →
      {xN : BasePoint p A × Submodule A (ι → A) // C A xN.1 xN.2} := fun A _ _ h ↦
    ⟨(⟨h.1 ≫ q, (hbase A h).1⟩, (hfac A h).choose), (hfac A h).choose_spec.1⟩
  have hbij : ∀ (A : Type u) [CommRing A] [Algebra k A], Function.Bijective (toPair A) := by
    intro A _ _
    refine ⟨fun h h' e ↦ Subtype.ext ?_, fun xN ↦ ?_⟩
    · have e1 : h.1 ≫ q = h'.1 ≫ q := congrArg (fun z ↦ z.1.1.1) e
      have e2 : (hfac A h).choose = (hfac A h').choose := congrArg (fun z ↦ z.1.2) e
      rw [← cancel_mono i]
      refine pullback.hom_ext ((Category.assoc _ _ _).trans (e1.trans (Category.assoc _ _ _).symm)) ?_
      have := (hfac A h).choose_spec.2
      rw [e2, ← (hfac A h').choose_spec.2] at this
      refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      exact congrArg Subtype.val ((pointsEquiv k (ι ⊕ ι) (Fintype.card ι) A).injective
        (Subtype.ext this))
    · obtain ⟨⟨x, N⟩, hN⟩ := xN
      have := hproj A x N hN
      let φ := (pointsEquiv k (ι ⊕ ι) (Fintype.card ι) A).symm
        ⟨doubleSubmodule N, isLocallyPresented_doubleSubmodule N⟩
      have hφ : (pointsEquiv k (ι ⊕ ι) (Fintype.card ι) A φ).1 = doubleSubmodule N :=
        congrArg Subtype.val (Equiv.apply_symm_apply _ _)
      obtain ⟨h, hh⟩ := (hZ A x φ).2 ⟨N, hN, hφ⟩
      have hq : h ≫ q = x.1 := by
        rw [← Category.assoc, hh, pullback.lift_fst]
      have hh' : h ≫ i ≫ pullback.snd _ _ = φ.1 := by
        rw [← Category.assoc, hh, pullback.lift_snd]
      have hmem : h ≫ q ≫ p = Spec.map (CommRingCat.ofHom (algebraMap k A)) := by
        rw [← Category.assoc, hq, x.2]
      refine ⟨⟨h, hmem⟩, Subtype.ext (Prod.ext (Subtype.ext hq) (doubleSubmodule_injective ?_))⟩
      rw [← (hfac A ⟨h, hmem⟩).choose_spec.2, ← hφ]
      exact congrArg (fun z ↦ (pointsEquiv k (ι ⊕ ι) (Fintype.card ι) A z).1) (Subtype.ext hh')
  refine ⟨Z, q, ⟨n, g, hg, hgq⟩, fun A _ _ ↦ Equiv.ofBijective _ (hbij A), fun A _ _ h ↦ rfl,
    fun A B _ _ _ _ _ _ h ↦ ?_⟩
  have := hproj A _ _ (hfac A h).choose_spec.1
  refine doubleSubmodule_injective ?_
  have e1 := (hfac B (h.map (IsScalarTower.toAlgHom k A B))).choose_spec.2
  refine e1.symm.trans ?_
  have e2 := pointsEquiv_map (IsScalarTower.toAlgHom k A B) ⟨_, (hbase A h).2⟩
    (by rw [← Category.assoc (Spec.map _) h.1]
        exact (hbase B (h.map (IsScalarTower.toAlgHom k A B))).2)
  refine Eq.trans ?_ ((extendSubmodule_doubleSubmodule (hfac A h).choose B).trans rfl)
  rw [← (hfac A h).choose_spec.2]
  refine Eq.trans ?_ e2
  exact congrArg (fun z ↦ (pointsEquiv k (ι ⊕ ι) (Fintype.card ι) B z).1)
    (Subtype.ext (Category.assoc _ _ _))

end Grassmannian
