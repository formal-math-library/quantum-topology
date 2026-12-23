/-
The faces at the boundary are the perturbation of the boundary operator.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.BoundaryFaces.SplitFace

/-!
# The sum of the faces at the boundary

The boundary vertices of a cluster are those of a set of composite variables and the bulk ones
an arbitrary non-empty set.  Summed over them, the faces of the graphs are minus the coefficient
of the perturbation of the boundary operator on the state.

## Main definitions

* `BVBFV.collapseSum`: the constants of the collapsing subgraphs times their outer graphs.

## Main results

* `BVBFV.coeff_collapseTerm_feynmanState`: a term of the boundary operator on the state.
* `BVBFV.boundaryFaceSum_eq`: **the faces at the boundary.**

This file contains lemmas and auxiliary definitions only.
-/

open Function
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {G : GaugeData n P.M P.N} {ι : Type}
  {V : Interaction n P.M ι}

open Classical in
/-- The face of a stratum is that of its cluster. -/
theorem graphFaceValue_inl {K : ℕ} {τ : Fin K → V.Monomial} {l : List (G.variables ι).Point}
    {Γ : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length} (hΓ : IsGraph V G τ l Γ)
    (T : BoundaryStratum K (boundaryCount G l)) :
    graphFaceValue Γ (Sum.inl T) = clusterFaceValue T.bulk T.side Γ := by
  have hL : valueList G (graphPointFactors Γ) =
      fun x y => (graphFactors V G τ l Γ x y).map Prod.fst := by
    funext x y
    rw [graphFactors_eq_map_slots Γ (block_eq_none_of_isGraph hΓ), List.map_map]
    exact map_value_graphPointFactors Γ x y
  simp only [graphFaceValue, clusterFaceValue, stratumFace, hL, Complex.ofReal_one, one_mul]

/-- A cluster of the boundary vertices of a part of a split list has the face of that part. -/
theorem clusterFaceValue_side {K : ℕ} {τ : Fin K → V.Monomial}
    {S R l : List (G.variables ι).Point} (L : ListSplit S R l)
    {B : Finset (Fin (boundaryCount G l))} (hin : ∀ b, L.inner.vertex b ∈ B)
    (hout : ∀ c, L.outer.vertex c ∉ B) {k' o : ℕ} (σ : Fin (k' + 1) ⊕ Fin o ≃ Fin K)
    (Γ : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) :
    clusterFaceValue σ (finSumEquivOfFinset (s := B) rfl rfl) Γ =
      clusterFaceValue σ L.vertexEquiv Γ := by
  classical
  have key : ∀ {a b a' b' : ℕ} (π : Fin a ⊕ Fin b ≃ Fin (boundaryCount G l))
      (π' : Fin a' ⊕ Fin b' ≃ Fin (boundaryCount G l)) (ha : a = a') (hb : b = b'),
      (∀ z, π z = π' (z.map (Fin.cast ha) (Fin.cast hb))) →
      clusterFaceValue σ π Γ = clusterFaceValue σ π' Γ := by
    intro a b a' b' π π' ha hb h
    subst ha hb
    obtain rfl : π = π' := Equiv.ext fun z => (h z).trans (by simp)
    rfl
  have hcard : ∀ {m : ℕ} (f : Fin m → Fin (boundaryCount G l)) (s : Finset _), Injective f →
      (∀ i, f i ∈ s) → (∀ z ∈ s, ∃ i, f i = z) → s.card = m := by
    intro m f s hf hmem hsurj
    rw [← Finset.card_fin m]
    exact (Finset.card_bij (fun i _ => f i) (fun i _ => hmem i) (fun i _ j _ h => hf h)
      fun z hz => (hsurj z hz).imp fun i hi => ⟨Finset.mem_univ i, hi⟩).symm
  have hs : ∀ z ∈ B, ∃ i, L.inner.vertex i = z := fun z hz => by
    obtain ⟨i | i, rfl⟩ := L.bijective_vertex.2 z
    · exact ⟨i, rfl⟩
    · exact absurd hz (hout i)
  have hs' : ∀ z ∈ Bᶜ, ∃ i, L.outer.vertex i = z := fun z hz => by
    obtain ⟨i | i, rfl⟩ := L.bijective_vertex.2 z
    · exact absurd (hin i) (Finset.mem_compl.1 hz)
    · exact ⟨i, rfl⟩
  have hout' : ∀ c, L.outer.vertex c ∈ Bᶜ := fun c => Finset.mem_compl.2 (hout c)
  have h1 := hcard _ B L.inner.strictMono_vertex.injective hin hs
  have h2 := hcard _ Bᶜ L.outer.strictMono_vertex.injective hout' hs'
  refine key _ _ h1 h2 ?_
  rintro (i | i)
  · rw [finSumEquivOfFinset_inl]
    exact (congrFun (Finset.orderEmbOfFin_unique (f := L.inner.vertex ∘ Fin.cast h1) rfl
      (fun _ => hin _) fun a b h => L.inner.strictMono_vertex h) i).symm
  · rw [finSumEquivOfFinset_inr]
    exact (congrFun (Finset.orderEmbOfFin_unique (f := L.outer.vertex ∘ Fin.cast h2) rfl
      (fun _ => hout' _) fun a b h => L.outer.strictMono_vertex h) i).symm

variable (G) in
/-- The variables at the positions in `A`. -/
abbrev insideList {l : List (G.variables ι).Point} (A : Finset (Fin l.length)) :
    List (G.variables ι).Point :=
  ((List.finRange l.length).filter fun a => a ∈ A).map l.get

variable (G) in
/-- The variables at the other positions. -/
abbrev outsideList {l : List (G.variables ι).Point} (A : Finset (Fin l.length)) :
    List (G.variables ι).Point :=
  ((List.finRange l.length).filter fun a => a ∉ A).map l.get

variable (V) in
open Classical in
/-- The constants of the subgraphs that may collapse on the part `inA`, with `k' + 1` bulk vertices
and the composite variables at `A`, times their outer graphs with `o` bulk vertices. -/
def collapseSum (k' o : ℕ) (inA : Bool) (l : List (G.variables ι).Point)
    (A : Finset (Fin l.length)) : LaurentPolynomial ℂ :=
  ∑ τi : Fin (k' + 1) → V.Monomial, ∑ τo : Fin o → V.Monomial,
    ∑ Q ∈ Finset.univ.filter (IsCollapsedGraph V G τi (insideList G A) inA),
      (ListSplit.ofFinset l A).collapseFactor Q inA *
        outerGraphSum P.orientation P.boundaryOrientation τo (externalFields Q) inA
          (boundaryFaceForm V G (insideList G A) τi Q P.boundaryOrientation inA) (outsideList G A)

open Classical in
/-- The state after a collapse, for the gauge data of Stokes' theorem. -/
theorem coeff_collapsedValue_of_isStokesGaugeData (hG : IsStokesGaugeData P G) {inA : Bool}
    {q r : ℕ} {σ : (y : P.N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ} {w : Fin r → _}
    {J : List _} {R : List (G.variables ι).Point}
    (hσ : σ ∈ sideForms n P.N (bif inA then G.aPart else G.aPartᶜ) q)
    (hw : List.ofFn w = J.map fun i => if inA then Sum.inr i else Sum.inl i) (o : ℕ) :
    PowerSeries.coeff o (collapsedValue G P.boundaryOrientation inA J q σ
        (feynmanState V G P.orientation P.boundaryOrientation) R) =
      (o.factorial : ℂ)⁻¹ • ∑ τ : Fin o → V.Monomial,
        outerGraphSum P.orientation P.boundaryOrientation τ w inA σ R :=
  coeff_collapsedValue_feynmanState hG.deg_le (hG.feynmanStateConverges V) hσ hw o

open Classical in
/-- **A term of the boundary operator on the state.** -/
theorem coeff_collapseTerm_feynmanState (hG : IsStokesGaugeData P G) (k' o : ℕ)
    (l : List (G.variables ι).Point) :
    PowerSeries.coeff o (collapseTerm V G P.boundaryOrientation k'
        (feynmanState V G P.orientation P.boundaryOrientation) l) =
      (((k' + 1).factorial : ℂ)⁻¹ * (o.factorial : ℂ)⁻¹) •
        ∑ inA : Bool,
          ∑ A ∈ (Finset.univ : Finset (Fin l.length)).powerset.filter (fun A =>
              ∀ a ∈ A, ∃ J, CompositeIndex.block? (l.get a).1 = some (inA, J)),
            collapseSum V k' o inA l A := by
  simp only [collapseTerm, collapseSum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun inA _ => Finset.sum_congr rfl fun A hA => ?_
  refine Finset.sum_congr rfl fun τi _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Q hQ => ?_
  have hA' := (Finset.mem_filter.1 hA).2
  have hQ' := (Finset.mem_filter.1 hQ).2
  have hS : ∀ x ∈ insideList G A, ∃ J, CompositeIndex.block? x.1 = some (inA, J) := fun x hx => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    exact hA' a (by simpa using (List.mem_filter.1 ha).2)
  have hw : List.ofFn (externalFields Q) = (externalWord V G τi (insideList G A) Q).map
      fun i => if inA then Sum.inr i else Sum.inl i := by
    rw [externalWord, List.map_map]
    refine Eq.trans (List.ofFn_getElem_eq_map _ HalfEdge.field) (List.map_congr_left fun h hh => ?_)
    obtain ⟨i, hi⟩ := hQ'.2 h ((mem_externalInsertions h).1 hh)
    cases inA <;> simp [hi]
  have hlen : (externalWord V G τi (insideList G A) Q).length = externalCount Q := by
    simp [externalWord, externalCount]
  have hσ := (boundaryFacesAreSmooth_of_isSmoothOnTwoPoints V hG.incl_eq hG.smooth_eta
    hG.isClopen_aPart P.boundaryOrientation inA k' τi (insideList G A) Q hS hQ').2
  rw [coeff_constantCoefficient_mul,
    coeff_collapsedValue_of_isStokesGaugeData hG hσ hw o, mul_smul_comm, Finset.mul_sum,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun τo _ => ?_
  rw [← smul_mul_assoc, ← smul_mul_assoc]
  refine congrArg (· * _) ?_
  rw [smul_hbarMonomial, ListSplit.collapseFactor, smul_hbarMonomial, hlen]
  congr 1
  have hord : ListSplit.orderSign (ListSplit.ofFinset l A) = sortingSign
      (((List.finRange l.length).filter (fun a => a ∈ A) ++
        (List.finRange l.length).filter fun a => a ∉ A).map
          fun a => ((G.variables ι).degree (l.get a).1, a.1)) := by
    have hmap : ∀ (Ps : List (Fin l.length)) (hP : Ps.Pairwise (· < ·)),
        (List.finRange (Ps.map l.get).length).map (fun c => variableItem l
          ((VariableEmbedding.ofPositions l Ps hP).position c)) =
        Ps.map fun a => ((G.variables ι).degree (l.get a).1, a.1) := fun Ps hP => by
      refine List.ext_getElem (by simp) fun i _ _ => ?_
      simp [VariableEmbedding.ofPositions, variableItem, parameterDegree]
    rw [ListSplit.orderSign, List.map_append]
    exact congrArg sortingSign (congrArg₂ (· ++ ·) (hmap _ ((List.pairwise_lt_finRange _).filter _))
      (hmap _ ((List.pairwise_lt_finRange _).filter _)))
  rw [ListSplit.collapseSign, hord, externalTotal]
  push_cast
  ring

open Classical in
/-- **The faces at the boundary are minus the perturbation of the boundary operator on the
state.** -/
theorem boundaryFaceSum_eq (hG : IsStokesGaugeData P G) (hB : IsBoundaryAdapted P G) (K : ℕ)
    (l : List (G.variables ι).Point) :
    boundaryFaceSum V K l = - PowerSeries.coeff K (perturbativeBoundaryOperator V G
      P.boundaryOrientation (feynmanState V G P.orientation P.boundaryOrientation) l) := by
  have hsplit : ∀ (Sv : Finset (Fin K)) (hSv : Sv.Nonempty) (Sy : Finset (Fin (boundaryCount G l))),
      ∑ τ : Fin K → V.Monomial, ∑ Γ ∈ Finset.univ.filter (IsGraph V G τ l),
        hbarMonomial ((-1) ^ (n + 1) * Complex.I * graphConstant Γ *
          graphFaceValue Γ (Sum.inl ⟨(Sv, Sy), hSv⟩)) (graphExponent Γ + 1) =
      - ∑ inA : Bool,
        if (∀ a ∈ Sy.image (boundaryPositions G l).get, ∃ J,
            CompositeIndex.block? (l.get a).1 = some (inA, J)) then
          collapseSum V (Sv.card - 1) (Svᶜ).card inA l (Sy.image (boundaryPositions G l).get)
        else 0 := by
    intro Sv hSv Sy
    set T : BoundaryStratum K (boundaryCount G l) := ⟨(Sv, Sy), hSv⟩
    set A := Sy.image (boundaryPositions G l).get
    set L := ListSplit.ofFinset l A
    have hget : Injective (boundaryPositions G l).get :=
      List.nodup_iff_injective_get.1 ((List.nodup_finRange _).filter _)
    have hmem : ∀ b, b ∈ Sy ↔ (boundaryPositions G l).get b ∈ A := fun b =>
      ⟨fun h => Finset.mem_image.2 ⟨b, h, rfl⟩, fun h => by
        obtain ⟨c, hc, e⟩ := Finset.mem_image.1 h
        exact hget e ▸ hc⟩
    have hin : ∀ b, L.inner.vertex b ∈ Sy := fun b => by
      rw [hmem, L.inner.get_vertex]
      exact of_decide_eq_true (List.mem_filter.1 (List.get_mem
        ((List.finRange l.length).filter fun a => a ∈ A) (Fin.cast (List.length_map _)
          ((boundaryPositions G (insideList G A)).get b)))).2
    have hout : ∀ c, L.outer.vertex c ∉ Sy := fun c => by
      rw [hmem, L.outer.get_vertex]
      exact of_decide_eq_true (List.mem_filter.1 (List.get_mem
        ((List.finRange l.length).filter fun a => a ∉ A) (Fin.cast (List.length_map _)
          ((boundaryPositions G (outsideList G A)).get c)))).2
    have hall : ∀ inA : Bool,
        (∀ a ∈ A, ∃ J, CompositeIndex.block? (l.get a).1 = some (inA, J)) ↔
          ∀ x ∈ insideList G A, ∃ J, CompositeIndex.block? x.1 = some (inA, J) := fun inA => by
      simp [insideList]
    have hS : ∀ c, (CompositeIndex.block? ((insideList G A).get c).1).isSome := fun c => by
      obtain ⟨a, ha, he⟩ := List.mem_map.1 (List.get_mem (insideList G A) c)
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 (show a ∈ A by simpa using (List.mem_filter.1 ha).2)
      rw [← he]
      exact isSome_block_boundaryPositions b
    have e : ∀ τ : Fin K → V.Monomial, ∑ Γ ∈ Finset.univ.filter (IsGraph V G τ l),
        hbarMonomial ((-1) ^ (n + 1) * Complex.I * graphConstant Γ *
          graphFaceValue Γ (Sum.inl T)) (graphExponent Γ + 1) = _ := fun τ =>
      (Finset.sum_congr rfl fun Γ hΓ => by
        rw [graphFaceValue_inl (Finset.mem_filter.1 hΓ).2]
        rw [show clusterFaceValue T.bulk T.side Γ = _ from
          clusterFaceValue_side L hin hout T.bulk Γ]).trans
        (L.sum_clusterFaceValue T.bulk (τ := τ) hG hB hS)
    simp only [e, Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun inA _ => ?_)
    simp only [← hall]
    split_ifs with h
    swap
    · exact Finset.sum_const_zero
    simp only [collapseSum]
    rw [← Fintype.sum_prod_type (f := fun z : (Fin (Sv.card - 1 + 1) → V.Monomial) ×
      (Fin (Svᶜ).card → V.Monomial) => ∑ Q ∈ Finset.univ.filter
        (IsCollapsedGraph V G z.1 (insideList G A) inA),
        L.collapseFactor Q inA * outerGraphSum P.orientation P.boundaryOrientation z.2
          (externalFields Q) inA
          (boundaryFaceForm V G (insideList G A) z.1 Q P.boundaryOrientation inA) (outsideList G A))]
    exact Fintype.sum_equiv ((Equiv.arrowCongr T.bulk.symm (Equiv.refl _)).trans
      (Equiv.sumArrowEquivProdArrow _ _ _)) _ _ fun τ => rfl
  set Ψ : ℕ → LaurentPolynomial ℂ := fun c => ∑ inA : Bool,
    ∑ A ∈ (Finset.univ : Finset (Fin l.length)).powerset.filter (fun A =>
        ∀ a ∈ A, ∃ J, CompositeIndex.block? (l.get a).1 = some (inA, J)),
      collapseSum V (c - 1) (K - c) inA l A
  have hSy : ∀ (Sv : Finset (Fin K)), ∑ Sy : Finset (Fin (boundaryCount G l)), ∑ inA : Bool,
      (if (∀ a ∈ Sy.image (boundaryPositions G l).get, ∃ J,
          CompositeIndex.block? (l.get a).1 = some (inA, J)) then
        collapseSum V (Sv.card - 1) (Svᶜ).card inA l (Sy.image (boundaryPositions G l).get)
      else 0) = Ψ Sv.card := by
    intro Sv
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun inA _ => ?_
    rw [← Finset.sum_filter, Finset.card_compl, Fintype.card_fin]
    have hget : Injective (boundaryPositions G l).get :=
      List.nodup_iff_injective_get.1 ((List.nodup_finRange _).filter _)
    refine Finset.sum_bij (fun Sy _ => Sy.image (boundaryPositions G l).get)
      (fun Sy h => by simpa using (Finset.mem_filter.1 h).2)
      (fun Sy _ Sy' _ h => Finset.image_injective hget h) (fun A hA => ?_) fun _ _ => rfl
    have hA' := (Finset.mem_filter.1 hA).2
    refine ⟨A.preimage (boundaryPositions G l).get hget.injOn, ?_, ?_⟩
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun a ha => ?_⟩
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
      exact hA' _ (Finset.mem_preimage.1 hb)
    · ext a
      refine Finset.mem_image.trans ⟨fun ⟨b, hb, e⟩ => e ▸ Finset.mem_preimage.1 hb, fun ha => ?_⟩
      obtain ⟨J, hJ⟩ := hA' a ha
      obtain ⟨b, rfl⟩ := List.get_of_mem (show a ∈ boundaryPositions G l from
        List.mem_filter.2 ⟨List.mem_finRange a, by rw [hJ]; rfl⟩)
      exact ⟨b, Finset.mem_preimage.2 ha, rfl⟩
  calc boundaryFaceSum V K l
      = (K.factorial : ℂ)⁻¹ • ∑ T : BoundaryStratum K (boundaryCount G l),
          ∑ τ : Fin K → V.Monomial, ∑ Γ ∈ Finset.univ.filter (IsGraph V G τ l),
            hbarMonomial ((-1) ^ (n + 1) * Complex.I * graphConstant Γ *
              graphFaceValue Γ (Sum.inl T)) (graphExponent Γ + 1) := by
        simp only [boundaryFaceSum, Finset.mul_sum, hbarMonomial_sum]
        rw [Finset.sum_comm (γ := BoundaryStratum K (boundaryCount G l))]
        exact congrArg (_ • ·) (Finset.sum_congr rfl fun τ _ => Finset.sum_comm)
    _ = (K.factorial : ℂ)⁻¹ • ∑ Sv ∈ Finset.univ.filter (fun Sv : Finset (Fin K) => Sv.Nonempty),
          - Ψ Sv.card := by
        congr 1
        rw [← Finset.sum_subtype (Finset.univ.filter fun T : Finset (Fin K) ×
          Finset (Fin (boundaryCount G l)) => T.1.Nonempty) (fun x => by simp)
          (fun T => if hT : T.1.Nonempty then
            ∑ τ : Fin K → V.Monomial, ∑ Γ ∈ Finset.univ.filter (IsGraph V G τ l),
              hbarMonomial ((-1) ^ (n + 1) * Complex.I * graphConstant Γ *
                graphFaceValue Γ (Sum.inl ⟨T, hT⟩)) (graphExponent Γ + 1) else 0) |>.trans
          (Finset.sum_congr rfl fun T _ => dif_pos T.2),
          show (Finset.univ.filter fun T : Finset (Fin K) × Finset (Fin (boundaryCount G l)) =>
            T.1.Nonempty) = (Finset.univ.filter fun Sv : Finset (Fin K) => Sv.Nonempty) ×ˢ
              Finset.univ by ext; simp, Finset.sum_product]
        refine Finset.sum_congr rfl fun Sv hSv => ?_
        rw [← hSy Sv, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun Sy _ => ?_
        rw [dif_pos (Finset.mem_filter.1 hSv).2, hsplit]
    _ = _ := by
        rw [perturbativeBoundaryOperator, PowerSeries.coeff_mk, Finset.sum_neg_distrib, smul_neg]
        congr 1
        rw [Finset.sum_filter, show (Finset.univ : Finset (Finset (Fin K))) =
          (Finset.univ : Finset (Fin K)).powerset by simp,
          Finset.sum_powerset, Finset.card_univ, Fintype.card_fin, Finset.sum_range_succ']
        simp only [Finset.powersetCard_zero, Finset.sum_singleton, Finset.not_nonempty_empty,
          if_false, add_zero]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun k' hk => ?_
        have hk' := Finset.mem_range.1 hk
        rw [Finset.sum_congr rfl fun Sv hSv => by
            rw [if_pos (Finset.card_pos.1 ((Finset.mem_powersetCard.1 hSv).2 ▸ Nat.succ_pos k')),
              (Finset.mem_powersetCard.1 hSv).2],
          Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          coeff_collapseTerm_feynmanState hG, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
        refine congrArg₂ (· • ·) ?_ (by simp only [Ψ, Nat.add_sub_cancel])
        have h := Nat.choose_mul_factorial_mul_factorial (show k' + 1 ≤ K by omega)
        rw [← h]
        have : (K.choose (k' + 1) : ℂ) ≠ 0 := by
          exact_mod_cast (Nat.choose_pos (show k' + 1 ≤ K by omega)).ne'
        push_cast
        field_simp

end BVBFV
