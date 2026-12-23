import Canon.Bridge.Proofs.Manifold3.Ohtsuki.CutSum
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.ForgetBrackets
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.SurgeryLinking
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Pair

/-!
# Cut sums are brackets of algebraically split links

Surgery on the kept strands of a pure braid presents a homology sphere. In it the cut strands form
an algebraically split link with framings `±1` when their linking matrix over the others, the
Schur complement, is diagonal with such entries. So the alternating sum over the deleted cut
strands lies in the filtration step given by their number.

## Main results

* `Canon.BraidGroup.isUnit_det_block_of_schur`
* `Canon.BraidGroup.cutSum_mem`: the criterion.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Real

namespace Canon.BraidGroup

open BraidWord Link Link.IsOpenTubeFamily Matrix

variable {n : ℕ}

/-- A unimodular matrix whose Schur complement over the rows outside `S` is diagonal with unit
entries stays unimodular without a subset of `S`. -/
theorem isUnit_det_block_of_schur {κ : Type*} [Fintype κ] [DecidableEq κ] {A : Matrix κ κ ℤ}
    (hA : IsUnit A.det) {S U : Finset κ} (hU : U ⊆ S) (x : κ → κ → ℤ) (ε : κ → ℤ)
    (hx : ∀ p ∈ S, ∀ q ∈ S, x p q = 0)
    (hε : ∀ p ∈ S, A *ᵥ (Pi.single p 1 - x p) = Pi.single p (ε p)) :
    IsUnit (A.toSquareBlockProp fun i => i ∉ U).det := by
  set X : Matrix κ κ ℤ := Matrix.of fun q p => if p ∈ S then x p q else 0 with hX
  have hXX : X * X = 0 := Matrix.ext fun q p => by
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun r _ => ?_
    by_cases hr : r ∈ S <;> by_cases hp : p ∈ S <;> simp [X, hr, hp, hx]
  have hV : IsUnit (1 - X).det := IsUnit.of_mul_eq_one (1 + X).det (by
    rw [← det_mul, show (1 - X) * (1 + X) = 1 - X * X by noncomm_ring, hXX, sub_zero, det_one])
  set M := A * (1 - X) with hM
  have hcol : ∀ p ∈ S, ∀ q, M q p = if q = p then ε p else 0 := fun p hp q => by
    rw [← Pi.single_apply p (ε p) q, ← hε p hp]
    simp only [M, mul_apply, mulVec, dotProduct]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [X, hp, Matrix.one_apply, Pi.single_apply, eq_comm]
  have hMdet : IsUnit M.det := by rw [hM, det_mul]; exact hA.mul hV
  rw [Matrix.twoBlockTriangular_det' M (fun i => i ∉ U) (fun i hi j hj => by
    rw [hcol j (hU (not_not.1 hj)) i, if_neg fun e : i = j => hi (e.symm ▸ not_not.1 hj)])] at hMdet
  refine isUnit_of_mul_isUnit_left (y := ((1 - X).toSquareBlockProp fun i => i ∉ U).det) ?_
  rw [← det_mul]
  refine (congrArg (fun W : Matrix _ _ ℤ => IsUnit W.det) (Matrix.ext fun i j => ?_)).mpr
    (isUnit_of_mul_isUnit_left hMdet)
  simp only [Matrix.mul_apply, toSquareBlockProp_def, of_apply, M]
  rw [← Finset.sum_subtype (Finset.univ.filter fun r => r ∉ U) (by simp)
    fun r => A i r * (1 - X) r j]
  refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_
  have hrU : r ∈ U := by simpa using hr
  rw [Matrix.sub_apply, one_apply_ne fun e : r = (j : κ) => j.2 (e ▸ hrU)]
  by_cases hj : (j : κ) ∈ S <;> simp [X, hj, hx _ _ r (hU hrU)]

/-- **Cut sums are brackets.** A pure braid with a linking matrix presents a homology sphere and
every strand in `S` is, up to a combination of the strands outside, orthogonal to all of them with
square `±1`. Then the cut sum of `S` lies in the filtration step `#S`. -/
theorem cutSum_mem (β : pureBraidGroup n) {φ : Fin n → ℤ} (S : Finset (Fin n))
    {A₀ : Matrix (Fin n) (Fin n) ℤ} (hd : ∀ p, A₀ p p = φ p)
    (hcount : ∀ p q, p ≠ q → crossingCount (β : BraidGroup n) id s(p, q) = 2 * A₀ p q)
    (hdet : IsUnit A₀.det)
    (hS : ∀ p ∈ S, ∃ x : Fin n → ℤ, (∀ q ∈ S, x q = 0) ∧ ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      A₀ *ᵥ (Pi.single p 1 - x) = Pi.single p ε) :
    cutSum φ S β ∈ algebraicallySplitFiltration ℚ S.card := by
  classical
  obtain ⟨x, hx, ε, hε, hvec⟩ : ∃ x : Fin n → Fin n → ℤ, (∀ p ∈ S, ∀ q ∈ S, x p q = 0) ∧
      ∃ ε : Fin n → ℤ, (∀ p ∈ S, ε p = 1 ∨ ε p = -1) ∧
        ∀ p ∈ S, A₀ *ᵥ (Pi.single p 1 - x p) = Pi.single p (ε p) := by
    choose! x hx ε hε hv using hS
    exact ⟨x, hx, ε, hε, hv⟩
  have hπ : toPerm (β : BraidGroup n) = 1 := MonoidHom.mem_ker.1 β.2
  obtain ⟨c, L, ν, hν, w, hw, f, M₀, hc, hwn, hM₀, -⟩ :=
    (exists_isClosureClass_iff (f := id) ⟨fun p => by simp [hπ],
      fun S _ a b (h : a = b) => by rw [h]⟩ surjective_id hd
      fun j k hjk => (hcount j k hjk).symm).2 hdet
  have hf : Bijective f := ⟨fun a b hab => by
    obtain ⟨k, hk⟩ := (hc.apply_eq_iff a b).1 hab
    simpa [hπ] using hk, hc.surjective⟩
  let e : Fin n ≃ Fin L.numComponents := Equiv.ofBijective f hf
  let F : SpatialFramedLink := ⟨L, w, hw⟩
  let A := F.linkingMatrix
  have hA : ∀ p q, A (e p) (e q) = A₀ p q := fun p q => by
    rcases eq_or_ne p q with rfl | hpq
    · exact (dif_pos rfl).trans ((hwn p).trans (hd p).symm)
    · have hne := e.injective.ne hpq
      have h₁ := (hcount p q hpq).symm.trans
        (((crossingCount_comp (β : BraidGroup n) id hf.1 s(p, q)).symm.trans
          (hc.crossingCount_eq hne)).trans (congrArg (2 * ·) ((dif_neg hne).trans rfl)))
      exact (dif_neg hne).trans (mul_left_cancel₀ two_ne_zero h₁).symm
  obtain ⟨T, hT, hl⟩ := L.exists_orientedTubes F.framingNumber
  -- the result of surgery on all components but those of the strands in a subset of `S`
  have hex : ∀ U, U ⊆ S → ∃ N : OrientedHomologySphere,
      IsFramedSurgery (ManifoldOrientation.sphere 3) N.orientation
        (fun i : ↥Uᶜ => sphereTube T (e i)) ∧
      closureClass (forgetStrands U β : BraidGroup n) (cutFraming φ U) =
        Finsupp.single N.toClass 1 := fun U hU => by
    let C := Uᶜ.map e.toEmbedding
    obtain ⟨w', hw', hn⟩ := SpatialFramedLink.exists_framingNumber_eq_apply (L.sublink C)
      fun a => F.framingNumber (C.orderEmbOfFin rfl a)
    let G : SpatialFramedLink := ⟨L.sublink C, w', hw'⟩
    have hTG : G.toLink.HasTubeFramings (fun a => T (C.orderEmbOfFin rfl a)) G.framingNumber :=
      (show G.framingNumber = _ from funext hn) ▸ hT.sublink C
    have hmem : ∀ i, i ∈ C ↔ e.symm i ∉ U := fun i =>
      Finset.mem_map_equiv.trans Finset.mem_compl
    have hG : IsUnit G.linkingMatrix.det := by
      let r : Fin C.card ≃ {p // p ∉ U} := (C.orderIsoOfFin rfl).toEquiv.trans
        (e.symm.subtypeEquiv hmem)
      have he : ∀ a, e (r a) = C.orderEmbOfFin rfl a := fun a => e.apply_symm_apply _
      rw [show G.linkingMatrix = (A₀.toSquareBlockProp fun p => p ∉ U).submatrix r r from
        Matrix.ext fun a b => by
          show G.linkingMatrix a b = A₀ (r a) (r b)
          refine Eq.trans ?_ ((congrArg₂ A (he a) (he b)).symm.trans (hA _ _))
          rcases eq_or_ne a b with rfl | hab
          · exact ((dif_pos rfl).trans (hn a)).trans (dif_pos rfl).symm
          · exact (dif_neg hab).trans ((show G.toLink.linkingNumber hab =
              L.linkingNumber ((C.orderEmbOfFin rfl).injective.ne hab) from rfl).trans
              (dif_neg ((C.orderEmbOfFin rfl).injective.ne hab)).symm)]
      refine (congrArg IsUnit (Matrix.det_submatrix_equiv_self r _)).mpr ?_
      exact isUnit_det_block_of_schur hdet hU x ε hx hvec
    obtain ⟨M, ψ, σ, g⟩ := hTG.1.exists_isSurgeryGluing
    refine ⟨⟨M, G.isIntegralHomologySphere_of_isUnit_det hTG g hG⟩, ?_, ?_⟩
    · let r : ↥Uᶜ ≃ Fin C.card :=
        (e.subtypeEquiv fun a => (Finset.mem_map' e.toEmbedding).symm).trans
          (C.orderIsoOfFin rfl).symm.toEquiv
      have h := (g.isFramedSurgery (isFramedLinkTubes_sublink hl C)).reindex r
      convert h using 1
      funext i
      show sphereTube T (e i) = sphereTube T (C.orderEmbOfFin rfl (r i))
      congr 1
      exact (congrArg Subtype.val ((C.orderIsoOfFin rfl).apply_symm_apply
        ⟨e i, Finset.mem_map_of_mem e.toEmbedding i.2⟩)).symm
    · refine closureClass_forgetStrands_eq β (cutFraming φ U) U
        (fun p hp => .inl (if_pos hp)) hc G
        (C.orderEmbOfFin rfl) (C.orderEmbOfFin rfl).injective (fun _ => rfl) (fun p => ?_)
        (fun i p hip => ?_) _ ⟨G, SpatialFramedLink.isIsotopicUnoriented_refl G, _, ψ, σ, hTG, g⟩
      · refine (Iff.of_eq (congrArg (f p ∈ ·) (Finset.range_orderEmbOfFin C rfl))).trans ?_
        exact (hmem _).trans (not_congr (iff_of_eq (congrArg (· ∈ U) (e.symm_apply_apply p))))
      · have hpU : p ∉ U := fun hpU => (hmem _).1 (C.orderEmbOfFin_mem rfl i)
          (by rw [hip]; exact (e.symm_apply_apply p).symm ▸ hpU)
        rw [hn, hip, cutFraming, if_neg hpU]
        exact hwn p
  choose N hN hcls using hex
  -- the sphere presented by the other strands, and the marked tubes in it
  obtain ⟨σ₀, ψ₀, h₀⟩ := hN S subset_rfl
  let m : Fin S.card → Fin n := fun i => S.orderEmbOfFin rfl i
  have hm : ∀ i, m i ∈ S := S.orderEmbOfFin_mem rfl
  have hminj : Injective m := (S.orderEmbOfFin rfl).injective
  let τ : Fin S.card → Circle × ℂ → SphereThree := fun i => sphereTube T (e (m i))
  have hlτ : IsFramedLinkTubes (ManifoldOrientation.sphere 3) τ :=
    ⟨fun i => hl.tube _, fun a b hab => hl.disjoint (e.injective.ne (hminj.ne hab)), inferInstance⟩
  have hsub : ∀ i, range (τ i) ⊆ (⋃ a : ↥Sᶜ, coreCircle (sphereTube T (e a)))ᶜ := fun i x hx hm' => by
    obtain ⟨a, ha⟩ := mem_iUnion.1 hm'
    exact disjoint_left.1 (hl.disjoint (e.injective.ne
      fun h : m i = a => Finset.mem_compl.1 a.2 (h ▸ hm i))) hx (coreCircle_subset_range _ ha)
  let M : OrientedHomologySphere := N S subset_rfl
  have hsym : ∀ a b, A a b = A b a := fun a b => F.isSymm_linkingMatrix.apply b a
  -- the linking numbers of a marked component are those of a combination of longitudes
  have hcomb : ∀ i k,
      A (e (m i)) k - (if k = e (m i) then ε (m i) else 0) =
        ∑ a : ↥Sᶜ, x (m i) a * A (e a) k := fun i k => by
    obtain ⟨q, rfl⟩ := e.surjective k
    have hv := congrFun (hvec _ (hm i)) q
    rw [mulVec_sub, mulVec_single_one, Pi.sub_apply, Pi.single_apply] at hv
    have hsum : ∑ a : ↥Sᶜ, x (m i) a * A (e a) (e q) = (A₀ *ᵥ x (m i)) q := by
      rw [Finset.sum_coe_sort Sᶜ fun a => x (m i) a * A (e a) (e q),
        Finset.sum_subset (Finset.subset_univ _) fun a _ ha => by
          rw [hx _ (hm i) a (by simpa using ha), zero_mul]]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [mul_comm, hsym, hA]
    rw [hsum, hsym, hA,
      if_congr e.injective.eq_iff rfl rfl]
    simp only [Matrix.col_apply] at hv
    linarith
  have himage : IsUnitFramedSplitLink M.orientation fun i => ψ₀ ∘ τ i :=
    F.isUnitFramedSplitLink_surgery hT hl h₀ (μ := fun i => e (m i))
      (e.injective.comp hminj) (fun i a h => Finset.mem_compl.1 a.2 (e.injective h ▸ hm i))
      (fun i => (hε _ (hm i))) fun i k => hcomb i k
  -- a set of marked components added to the others
  let rest : Finset (Fin S.card) → Finset (Fin n) := fun X =>
    S \ X.map (S.orderEmbOfFin rfl).toEmbedding
  have hsurg : ∀ X : Finset (Fin S.card), IsFramedSurgery M.orientation
      (N (rest X) Finset.sdiff_subset).orientation fun i : X => ψ₀ ∘ τ i := fun X => by
    let k : ↥Sᶜ ⊕ X → ↥(rest X)ᶜ :=
      Sum.elim (fun a => ⟨a, by
        simp only [rest, Finset.mem_compl, Finset.mem_sdiff]
        exact fun h => Finset.mem_compl.1 a.2 h.1⟩) fun x => ⟨m x, by
        simp only [rest, Finset.mem_compl, Finset.mem_sdiff]
        exact fun h => h.2 (Finset.mem_map_of_mem _ x.2)⟩
    have hk : Bijective k := by
      refine ⟨Injective.sumElim (fun a b h => Subtype.ext (congrArg Subtype.val h :))
        (fun a b h => Subtype.ext (hminj (congrArg Subtype.val h :)))
        fun a x h => Finset.mem_compl.1 a.2 ((congrArg Subtype.val h : (a : Fin n) = m x) ▸ hm x),
        fun ⟨p, hp⟩ => ?_⟩
      by_cases hpS : p ∈ S
      · obtain ⟨q, hq, hqp⟩ : ∃ q ∈ X, m q = p := by
          by_contra hne
          exact Finset.mem_compl.1 hp (Finset.mem_sdiff.2 ⟨hpS, fun h => by
            obtain ⟨q, hq, hqp⟩ := Finset.mem_map.1 h
            exact hne ⟨q, hq, hqp⟩⟩)
        exact ⟨.inr ⟨q, hq⟩, Subtype.ext hqp⟩
      · exact ⟨.inl ⟨p, Finset.mem_compl.2 hpS⟩, rfl⟩
    obtain ⟨σ₂, ψ₂, h₂⟩ := (hN (rest X) Finset.sdiff_subset).reindex (Equiv.ofBijective k hk)
    have he₂ : (fun i : ↥(rest X)ᶜ => sphereTube T (e i)) ∘ Equiv.ofBijective k hk =
        Sum.elim (fun a : ↥Sᶜ => sphereTube T (e a)) fun x : X => τ x := by
      funext c
      cases c <;> rfl
    rw [he₂] at h₂
    obtain ⟨θ, hθ⟩ := h₀.sublink h₂
    exact ⟨_, θ, hθ⟩
  have heq : cutSum φ S β = (-1 : ℚ) ^ S.card •
      surgeryAlternatingSum ℚ (fun X => N (rest X) Finset.sdiff_subset) := by
    rw [cutSum, surgeryAlternatingSum, Finset.smul_sum]
    refine Finset.sum_nbij' (fun U => Finset.univ.filter fun i => m i ∉ U) rest
      (fun U _ => Finset.mem_univ _) (fun X _ => Finset.mem_powerset.2 Finset.sdiff_subset)
      (fun U hU => ?_) (fun X _ => ?_) fun U hU => ?_
    · ext p
      simp only [rest, Finset.mem_sdiff, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
        true_and]
      refine ⟨fun ⟨hp, hne⟩ => ?_, fun hp => ⟨Finset.mem_powerset.1 hU hp, ?_⟩⟩
      · obtain ⟨i, rfl⟩ := (Set.ext_iff.1 (S.range_orderEmbOfFin rfl) p).2 hp
        by_contra h
        exact hne ⟨i, h, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact hi hp
    · ext i
      simp [rest, m, hminj.eq_iff, S.orderEmbOfFin_mem]
    · have hU' := Finset.mem_powerset.1 hU
      let X := Finset.univ.filter fun i => m i ∉ U
      have hrest : rest X = U := by
        ext p
        simp only [rest, X, Finset.mem_sdiff, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
          true_and]
        refine ⟨fun ⟨hp, hne⟩ => ?_, fun hp => ⟨hU' hp, ?_⟩⟩
        · obtain ⟨i, rfl⟩ := (Set.ext_iff.1 (S.range_orderEmbOfFin rfl) p).2 hp
          by_contra h
          exact hne ⟨i, h, rfl⟩
        · rintro ⟨i, hi, rfl⟩
          exact hi hp
      have hcard : X.card + U.card = S.card := by
        have h : (S \ U).card = X.card := by
          rw [← Finset.card_map (f := (S.orderEmbOfFin rfl).toEmbedding) (s := X)]
          conv_lhs => rw [← hrest, Finset.sdiff_sdiff_eq_self (by
            intro p hp
            obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hp
            exact hm i)]
        rw [← h, Finset.card_sdiff_of_subset hU']
        have := Finset.card_le_card hU'
        omega
      have hsign : (-1 : ℚ) ^ S.card * (-1) ^ X.card = (-1) ^ U.card :=
        calc (-1 : ℚ) ^ S.card * (-1) ^ X.card = (-1) ^ (X.card + U.card) * (-1) ^ X.card := by
              rw [hcard]
          _ = (-1) ^ U.card := by
              rw [← pow_add, show X.card + U.card + X.card = U.card + 2 * X.card by omega, pow_add,
                pow_mul, neg_one_sq, one_pow, mul_one]
      show _ = (-1 : ℚ) ^ S.card • Finsupp.single (N (rest X) _).toClass ((-1 : ℚ) ^ X.card)
      simp only [Finsupp.smul_single, smul_eq_mul, hsign, hrest, hcls U hU', mul_one]
  rw [heq]
  exact Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨M, fun i => ψ₀ ∘ τ i, fun X => N (rest X) Finset.sdiff_subset, himage, hsurg, rfl⟩)


end Canon.BraidGroup

end
