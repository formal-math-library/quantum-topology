import Canon.Lemmas.Bordism.Torus.HandleInvertible
import Canon.Lemmas.Bordism.Torus.HandleTwo
import Canon.Lemmas.Bordism.Torus.ProductComap
import Canon.Lemmas.Bordism.Torus.SlabHandlePiece

/-!
# Handles for every choice of signs

A permutation of the coordinates turns a diagonal quadratic form with signs into
`σ (-|θ|² + x² + |w|²)`, `σ` a sign that occurs at least as often as the other.  In dimension at
least three `w` then has dimension at least one, and in dimension two the form is that of a ball or
of a saddle.  Invertible pole regions for these functions give invertible handles.

## Main definitions

* `HigherBord.TorusHandle.signSplit`: the coordinates sorted by their signs.

## Main results

* `HigherBord.TorusHandle.hasInvertibleHandles_of_poleRegions`: the handles from the pole regions.
* `HigherBord.hasInvertibleHandles_of_closedInvertible`: the handles from the closed products of
  spheres and the middle objects, from dimension three on.
* `HigherBord.hasInvertibleHandles_of_saddleInvertible`: the handles of surfaces from the circles
  and the saddles.
-/

open Bundle Set Function CategoryTheory Simplicial Opposite HigherCat HigherCat.TwoFold
open scoped ContDiff

noncomputable section

namespace HigherBord.TorusHandle

variable {n j l : ℕ}

/-- The coordinates listed by `eA` and `eB`, the first one of `eB` apart. -/
def signSplit {p : Fin n → Prop} (eA : Fin j ≃ {i // ¬p i}) (eB : Fin (l + 1) ≃ {i // p i}) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin j) × (ℝ × EuclideanSpace ℝ (Fin l)) where
  toFun u := (WithLp.toLp 2 fun a => u (eA a), u (eB 0), WithLp.toLp 2 fun b => u (eB b.succ))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The sorting loses no coordinate. -/
theorem injective_signSplit {p : Fin n → Prop} (eA : Fin j ≃ {i // ¬p i})
    (eB : Fin (l + 1) ≃ {i // p i}) : Injective (signSplit eA eB) := by
  intro u v h
  refine PiLp.ext fun i => ?_
  by_cases hp : p i
  · obtain ⟨b, hb⟩ := eB.surjective ⟨i, hp⟩
    rw [show i = (eB b : Fin n) from (congrArg Subtype.val hb).symm]
    induction b using Fin.cases with
    | zero => exact congrArg (fun z => z.2.1) h
    | succ b => exact congrArg (fun z => z.2.2 b) h
  · obtain ⟨a, ha⟩ := eA.surjective ⟨i, hp⟩
    rw [show i = (eA a : Fin n) from (congrArg Subtype.val ha).symm]
    exact congrArg (fun z => z.1 a) h

/-- The sorted coordinates. -/
theorem signSplit_apply {p : Fin n → Prop} (eA : Fin j ≃ {i // ¬p i})
    (eB : Fin (l + 1) ≃ {i // p i}) (u : EuclideanSpace ℝ (Fin n)) :
    signSplit eA eB u =
      (WithLp.toLp 2 fun a => u (eA a), u (eB 0), WithLp.toLp 2 fun b => u (eB b.succ)) :=
  rfl

/-- With the coordinates of sign `σ` listed by `eB`, the form is `σ (-|θ|² + x² + |w|²)`. -/
theorem poleQuadratic_signSplit {σ : ℝ} {w : Fin n → ℝ} (hw : ∀ i, w i = 1 ∨ w i = -1)
    (hσ : σ = 1 ∨ σ = -1) (eA : Fin j ≃ {i // ¬w i = σ}) (eB : Fin (l + 1) ≃ {i // w i = σ})
    (u : EuclideanSpace ℝ (Fin n)) :
    poleQuadratic σ (signSplit eA eB u) = ∑ i, w i * u i ^ 2 := by
  classical
  have hA : ∀ a, w (eA a) = -σ := fun a => by
    have := (eA a).2
    rcases hw (eA a) with h | h <;> rcases hσ with rfl | rfl <;> simp_all
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => w i = σ) fun i => w i * u i ^ 2,
    ← eB.sum_comp, ← eA.sum_comp, Fin.sum_univ_succ]
  simp only [(eB _).2, hA, poleQuadratic, signSplit_apply,
    EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, neg_mul, Finset.sum_neg_distrib,
    ← Finset.mul_sum]
  ring

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)}
  {Z : (symmMonoidalFun (PBordStrGamma F E n (1 + 1)) C).Obj}

/-- **Invertible pole regions give invertible handles.** -/
theorem hasInvertibleHandles_of_poleRegions (hC : IsSymmetricMonoidalComplete C) (hn : 1 ≤ n)
    (hpole : ∀ (j l : ℕ) (σ : ℝ), n = j + l + 1 → j ≤ l + 1 → (σ = 1 ∨ σ = -1) →
      ∃ (G : EuclideanSpace ℝ (Fin j) × (ℝ × EuclideanSpace ℝ (Fin l)) → ℝ)
        (hG : ContDiff ℝ ∞ G), (∀ y, -3 < G y) ∧ G 0 < 0 ∧
        IsCompact {y | |poleQuadratic σ y| ≤ 1 ∧ G y ≤ 1} ∧
        (∀ y, |poleQuadratic σ y| ≤ 1 → |G y| ≤ 1 / 4 →
          Surjective ((fderiv ℝ G y).prod (fderiv ℝ (poleQuadratic σ) y))) ∧
        ∀ M : StructuredSubset F E n (EuclideanSpace ℝ (Fin j) × (ℝ × EuclideanSpace ℝ (Fin l))),
          M.carrier = univ → ∀ h : M.Fits (fun y => ![G y, poleQuadratic σ y]) handleCuts,
            InvVert C Z (M.cell _ (contDiff_pair hG (contDiff_poleQuadratic σ)) _ h)) :
    HasInvertibleHandles C Z := by
  classical
  intro w hw
  obtain ⟨σ, hσ, hcard⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ n ≤ 2 * Fintype.card {i // w i = σ} := by
    by_contra hne
    have h1 := not_le.1 fun h => hne ⟨1, Or.inl rfl, h⟩
    have h2 := not_le.1 fun h => hne ⟨-1, Or.inr rfl, h⟩
    have h := Fintype.card_subtype_compl (fun i => w i = 1)
    rw [Fintype.card_congr (Equiv.subtypeEquivRight (p := fun i => ¬w i = 1)
      (q := fun i => w i = -1) fun i => by rcases hw i with h | h <;> rw [h] <;> norm_num),
      Fintype.card_fin] at h
    omega
  obtain ⟨l, hl⟩ : ∃ l, Fintype.card {i // w i = σ} = l + 1 :=
    Nat.exists_eq_add_of_le' (by omega)
  obtain ⟨j, hj⟩ : ∃ j, Fintype.card {i // ¬w i = σ} = j := ⟨_, rfl⟩
  have hnj : n = j + l + 1 := by
    have h := Fintype.card_subtype_compl (fun i => w i = σ)
    have := Fintype.card_subtype_le (fun i => w i = σ)
    rw [Fintype.card_fin] at h this
    omega
  let eA := (Fintype.equivFinOfCardEq hj).symm
  let eB := (Fintype.equivFinOfCardEq hl).symm
  let L : EuclideanSpace ℝ (Fin n) ≃L[ℝ]
      EuclideanSpace ℝ (Fin j) × (ℝ × EuclideanSpace ℝ (Fin l)) :=
    ((signSplit eA eB).linearEquivOfInjective (injective_signSplit eA eB)
      (by simp only [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
          omega)).toContinuousLinearEquiv
  have hQ : ∀ u, poleQuadratic σ (L u) = ∑ i, w i * u i ^ 2 :=
    poleQuadratic_signSplit hw hσ eA eB
  have hQ' : (fun u : EuclideanSpace ℝ (Fin n) => ∑ i, w i * u i ^ 2) = poleQuadratic σ ∘ L :=
    funext fun u => (hQ u).symm
  obtain ⟨G, hG, hlow, h0, hR, hsub, hinv⟩ := hpole j l σ hnj (by omega) hσ
  refine ⟨G ∘ L, hG.comp L.contDiff, fun u => hlow _, by simpa using h0, ?_, fun u hu hu' => ?_,
    fun N hN h => ?_⟩
  · simp only [← hQ]
    exact L.toHomeomorph.isCompact_preimage.2 hR
  · rw [← hQ] at hu
    rw [hQ', fderiv_comp u (hG.differentiable (by simp) _) L.differentiableAt,
      fderiv_comp u ((contDiff_poleQuadratic σ).differentiable (by simp) _) L.differentiableAt,
      L.fderiv]
    exact fun z => let ⟨v, hv⟩ := hsub _ hu hu' z
      ⟨L.symm v, by simpa using hv⟩
  · have hcuts : Cuts.around (Cuts.two (-9 / 2) 0 (by norm_num))
        (Cuts.two (-3 / 4) (3 / 4) (by norm_num)) (show (0 : ℝ) < 1 / 4 by norm_num) =
          handleCuts := by
      refine Cuts.ext_ends (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩,
        Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩) (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩,
        Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩)
      · show (-9 / 2 - 1 / 4 : ℝ) = -(19 / 4); norm_num
      · show (0 - 1 / 4 : ℝ) = -(1 / 4); norm_num
      · show (-3 / 4 - 1 / 4 : ℝ) = -1; norm_num
      · show (3 / 4 - 1 / 4 : ℝ) = 1 / 2; norm_num
      · show (-9 / 2 + 1 / 4 : ℝ) = -(17 / 4); norm_num
      · show (0 + 1 / 4 : ℝ) = 1 / 4; norm_num
      · show (-3 / 4 + 1 / 4 : ℝ) = -(1 / 2); norm_num
      · show (3 / 4 + 1 / 4 : ℝ) = 1; norm_num
    let M : StructuredSubset F E n
        (EuclideanSpace ℝ (Fin j) × (ℝ × EuclideanSpace ℝ (Fin l))) :=
      N.comap (M := univ) (g := L.symm)
        (L := fun _ => (L.symm : _ →L[ℝ] EuclideanSpace ℝ (Fin n)))
        (isSubmanifold_univ_of_finrank (L.toLinearEquiv.finrank_eq.symm.trans
          finrank_euclideanSpace_fin))
        (fun v _ => hN ▸ mem_univ _)
        (fun v _ u _ => by rw [StructuredSubset.tangentSpace_carrier_eq_top hN]; trivial)
        (fun v _ u _ hu => L.symm.injective (hu.trans (map_zero _).symm))
        L.symm.continuous.continuousOn continuousOn_const
    let f' : EuclideanSpace ℝ (Fin n) → Fin (1 + 1) → ℝ :=
      pairMap (G ∘ L) fun u => ∑ i, w i * u i ^ 2
    have hff : ∀ y, f' (L.symm y) = ![G y, poleQuadratic σ y] := fun y => by
      simp [f', pairMap, ← hQ]
    have hMfit : M.Fits (fun y => ![G y, poleQuadratic σ y]) handleCuts :=
      StructuredSubset.Fits.transport (hcuts ▸ h) (N' := M) L.contDiff (fun v _ => mem_univ _)
        (fun v _ => hN ▸ mem_univ _) (fun v _ => L.apply_symm_apply v)
        (contDiff_pairMap (hG.comp L.contDiff) (contDiff_sum_mul_sq w))
        (contDiff_pair hG (contDiff_poleQuadratic σ))
        (fun v _ => (hff (L v)).symm.trans (congrArg f' (L.symm_apply_apply v)))
    refine (invVert_congr hC ?_).1 (hinv M rfl hMfit)
    refine (StructuredSubset.piZero_mk_cell_eq_of_transport M N L.symm.contDiff L.contDiff
      (fun v _ => hN ▸ mem_univ _) (fun v _ => mem_univ _) (fun v _ => L.apply_symm_apply v)
      (fun v _ => L.symm_apply_apply v) (fun v u u' hu' => ?_)
      _ (contDiff_pairMap (hG.comp L.contDiff) (contDiff_sum_mul_sq w))
      (fun y _ => hff y) hMfit).trans ?_
    · refine N.total_congr rfl (hu'.trans ?_)
      rw [L.symm.fderiv]
      rfl
    · exact congrArg SSet.π₀.mk (N.cell_congr _ h rfl hcuts.symm)

/-- **The handles are invertible**, given invertible closed products of spheres and invertible
middle objects. -/
theorem _root_.HigherBord.hasInvertibleHandles_of_closedInvertible
    (hC : IsSymmetricMonoidalComplete C) (hn : 3 ≤ n)
    (hP : ∀ (ι : Type) [Fintype ι] (a : ι → ℕ), n = ∑ k, a k + 1 → Torus.ClosedInvertible Z a)
    (hM : ∀ i m : ℕ, n = i + m + 3 → Torus.MiddleInvertible Z (sideDims i) (m + 1)) :
    HasInvertibleHandles C Z := by
  refine hasInvertibleHandles_of_poleRegions hC (by omega) fun j l σ hnj hl hσ => ?_
  rcases j with _ | i
  · exact ⟨ballRegion, contDiff_ballRegion, lt_ballRegion, by rw [ballRegion_zero]; norm_num,
      isCompact_ballHandle, fun y hQ h => surjective_ballHandle hσ hQ h,
      fun M hM' h => invVert_cell_ballHandle hC hσ (by omega)
        (fun ι _ a ha => hP ι a (by omega)) M hM' h⟩
  · obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
    exact ⟨torusRegion, contDiff_torusRegion, lt_torusRegion,
      by rw [torusRegion_zero]; norm_num, isCompact_torusHandle hσ,
      fun y _ h => surjective_torusHandle hσ h,
      fun M hM' h => invVert_cell_torusHandle hC hσ (by omega)
        (fun ι _ a ha => hP ι a (by omega)) (hM i m (by omega)) M hM' h⟩

/-- **The handles of surfaces are invertible**, given invertible circles and saddles. -/
theorem _root_.HigherBord.hasInvertibleHandles_of_saddleInvertible {κ : Type} [Fintype κ]
    [IsEmpty κ] {a : κ → ℕ} (hC : IsSymmetricMonoidalComplete C) (hn : n = ∑ k, a k + 2)
    (hP : ∀ (ι : Type) [Fintype ι] (b : ι → ℕ), n = ∑ k, b k + 1 → Torus.ClosedInvertible Z b)
    (hS : Torus.SaddleInvertible Z a) : HasInvertibleHandles C Z := by
  have ha : ∑ k, a k = 0 := Fintype.sum_empty _
  refine hasInvertibleHandles_of_poleRegions hC (by omega) fun j l σ hnj hl hσ => ?_
  rcases j with _ | i
  · exact ⟨ballRegion, contDiff_ballRegion, lt_ballRegion, by rw [ballRegion_zero]; norm_num,
      isCompact_ballHandle, fun y hQ h => surjective_ballHandle hσ hQ h,
      fun M hM' h => invVert_cell_ballHandle hC hσ (by omega)
        (fun ι _ b hb => hP ι b (by omega)) M hM' h⟩
  · obtain ⟨rfl, rfl⟩ : i = 0 ∧ l = 0 := by omega
    exact ⟨saddleRegion, contDiff_saddleRegion, lt_saddleRegion,
      by rw [saddleRegion_zero]; norm_num, isCompact_saddleHandle hσ,
      fun y hQ h => surjective_saddleHandle hσ hQ h,
      fun M hM' h => invVert_cell_saddleHandle hC hσ hn
        (fun ι _ b hb => hP ι b (by omega)) hS M hM' h⟩

end HigherBord.TorusHandle
