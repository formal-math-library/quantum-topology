import Canon.CobordismSingularities.Structured.Proofs.Collar.SumOver
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.Gluing

/-!
# Families of manifolds over a family on a set of parameters

A family of compact manifolds over a family of bordisms can be given on a set of parameters only:
its pairs over those parameters form a fibrewise submanifold over the set.  On all parameters
these are the families over the family; they pull back along maps of parameters and they are
glued along finitely many closed sets.

## Main definitions

* `CobordismSingularities.Collar.IsFamilyOverOn d e M R Q`: a family over `M` on `Q`.

## Main results

* `CobordismSingularities.Collar.isFamilyOverOn_univ_iff`: the families over `M`.
* `CobordismSingularities.Collar.IsFamilyOverOn.of_comap`: pullbacks.
* `CobordismSingularities.Collar.IsFamilyOverOn.of_closedCover`: gluing.
* `CobordismSingularities.Collar.IsFamilyOverOn.of_leftInverse`: moved families.
-/

open Filter Function Set Topology Canon Canon.Bordism

noncomputable section

namespace CobordismSingularities.Collar

variable {n l l' d e r : ℕ} {M : Set (Point n l)} {R : Set (Point n l × (Fin r → ℝ))}
  {Q Q' : Set (TopologicalSimplex l)}

/-- The pairs over the parameters of `Q` in the chart of the first `N` coordinates. -/
def totalChartOn (N : ℕ) (R : Set (Point n l × (Fin r → ℝ))) (Q : Set (TopologicalSimplex l)) :
    Set ((((Fin N → ℝ) × (Fin n → ℝ)) × (Fin r → ℝ)) × Q) :=
  Prod.map id Subtype.val ⁻¹' totalChart N R

/-- The pairs `R` over the parameters of `Q` form a family of compact `e`-dimensional manifolds
over the family `M` of dimension `d`, smooth along `M` and continuous in the parameter. -/
structure IsFamilyOverOn (d e : ℕ) (M : Set (Point n l)) (R : Set (Point n l × (Fin r → ℝ)))
    (Q : Set (TopologicalSimplex l)) : Prop where
  mem : ∀ x ∈ R, x.1.2 ∈ Q → x.1 ∈ M
  chart : ∃ N, (∀ w ∈ M, w.2 ∈ Q → ∀ j, N ≤ j → w.1.1 j = 0) ∧
    IsFibrewiseSubmanifold (d + e) (totalChartOn N R Q)
  lift : ∀ x ∈ R, x.1.2 ∈ Q → ∀ v ∈ verticalTangent M x.1, ∃ y ∈ overTangent R x, y.1 = v
  isClosed : ∀ x ∈ closure (R ∩ (fun z : Point n l × (Fin r → ℝ) ↦ z.1.2) ⁻¹' Q),
    x.1 ∈ M → x ∈ R
  bounded : Bornology.IsBounded (Prod.snd '' (R ∩ (fun z : Point n l × (Fin r → ℝ) ↦ z.1.2) ⁻¹' Q))

/-- A family over `M` is one on every set of parameters. -/
theorem IsFamilyOver.isFamilyOverOn (h : IsFamilyOver d e M R) (Q : Set (TopologicalSimplex l)) :
    IsFamilyOverOn d e M R Q where
  mem x hx _ := h.mem x hx
  chart :=
    let ⟨N, hN, hfam⟩ := h.chart
    ⟨N, fun w hw _ ↦ hN w hw, hfam.preimage continuous_subtype_val⟩
  lift x hx _ := h.lift x hx
  isClosed x hx := h.isClosed x (closure_mono inter_subset_left hx)
  bounded := h.bounded.subset (image_mono inter_subset_left)

/-- On all parameters the families on a set are the families over `M`. -/
theorem isFamilyOverOn_univ_iff : IsFamilyOverOn d e M R univ ↔ IsFamilyOver d e M R := by
  refine ⟨fun h ↦ ⟨fun x hx ↦ h.mem x hx trivial, ?_, fun x hx ↦ h.lift x hx trivial,
    fun x hx ↦ h.isClosed x (by simpa using hx), by simpa using h.bounded⟩,
    fun h ↦ h.isFamilyOverOn _⟩
  obtain ⟨N, hN, hfam⟩ := h.chart
  exact ⟨N, fun w hw ↦ hN w hw trivial, IsFibrewiseSubmanifold.of_closedCover
    (C := fun _ : Unit ↦ (univ : Set (TopologicalSimplex l))) (fun _ ↦ isClosed_univ)
    (fun t ↦ ⟨(), trivial⟩) fun _ ↦ hfam⟩

/-- The tangent pairs depend only on the member at the parameter. -/
theorem overTangent_eq_of_fibre {R' : Set (Point n l' × (Fin r → ℝ))}
    {x : Point n l × (Fin r → ℝ)} {s : TopologicalSimplex l'}
    (h : fibreOver R x.1.2 = fibreOver R' s) :
    overTangent R x = overTangent R' ((x.1.1, s), x.2) := by
  rw [overTangent, overTangent, h]

/-- **Pullbacks.** Pairs which over each parameter of a set are those of a family over the image
of the parameter under a continuous map form a family on the set. -/
theorem IsFamilyOverOn.of_comap {M' : Set (Point n l')} {R' : Set (Point n l' × (Fin r → ℝ))}
    {S : Set (TopologicalSimplex l')} (h : IsFamilyOverOn d e M' R' S)
    (c : C(TopologicalSimplex l, TopologicalSimplex l')) (hc : MapsTo c Q S)
    (hM : ∀ w : Point n l, w.2 ∈ Q → (w ∈ M ↔ (w.1, c w.2) ∈ M'))
    (hR : ∀ x : Point n l × (Fin r → ℝ), x.1.2 ∈ Q → (x ∈ R ↔ ((x.1.1, c x.1.2), x.2) ∈ R'))
    (hQ : IsClosed Q) : IsFamilyOverOn d e M R Q where
  mem x hx hxQ := (hM _ hxQ).2 (h.mem _ ((hR x hxQ).1 hx) (hc hxQ))
  chart := by
    obtain ⟨N, hN, hfam⟩ := h.chart
    refine ⟨N, fun w hw hwQ ↦ hN (w.1, c w.2) ((hM w hwQ).1 hw) (hc hwQ), ?_⟩
    convert hfam.preimage (f := fun t : Q ↦ (⟨c t, hc t.2⟩ : S))
      ((c.continuous.comp continuous_subtype_val).subtype_mk _) using 1
    ext ⟨v, t⟩
    exact hR (inclPoint N (v.1, t.1), v.2) t.2
  lift x hx hxQ v hv := by
    have hfM : fibre M x.1.2 = fibre M' (c x.1.2) := Set.ext fun a ↦ hM (a, x.1.2) hxQ
    have hfR : fibreOver R x.1.2 = fibreOver R' (c x.1.2) :=
      Set.ext fun a ↦ hR ((a.1, x.1.2), a.2) hxQ
    rw [verticalTangent, hfM] at hv
    rw [overTangent_eq_of_fibre hfR]
    exact h.lift ((x.1.1, c x.1.2), x.2) ((hR x hxQ).1 hx) (hc hxQ) v hv
  isClosed x hx hxM := by
    have hxQ : x.1.2 ∈ Q :=
      (hQ.preimage (continuous_snd.comp continuous_fst)).closure_subset
        (closure_mono inter_subset_right hx)
    refine (hR x hxQ).2 (h.isClosed _ ?_ ((hM _ hxQ).1 hxM))
    exact map_mem_closure (f := fun z : Point n l × (Fin r → ℝ) ↦ ((z.1.1, c z.1.2), z.2))
      (by fun_prop) hx fun z hz ↦ ⟨(hR z hz.2).1 hz.1, hc hz.2⟩
  bounded := h.bounded.subset <| by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨((z.1.1, c z.1.2), z.2), ⟨(hR z hz.2).1 hz.1, hc hz.2⟩, rfl⟩

/-- The chart may be enlarged. -/
theorem IsFamilyOverOn.exists_chart_le (h : IsFamilyOverOn d e M R Q) :
    ∃ N₀, ∀ N, N₀ ≤ N → (∀ w ∈ M, w.2 ∈ Q → ∀ j, N ≤ j → w.1.1 j = 0) ∧
      IsFibrewiseSubmanifold (d + e) (totalChartOn N R Q) := by
  obtain ⟨N₀, hzero, hfam⟩ := h.chart
  refine ⟨N₀, fun N hle ↦ ⟨fun w hw hwQ j hj ↦ hzero w hw hwQ j (hle.trans hj), ?_⟩⟩
  let g := (projPair n r N).comp (inclPair n r N₀)
  let g' := (projPair n r N₀).comp (inclPair n r N)
  have hincl : ∀ v : ((Fin N₀ → ℝ) × (Fin n → ℝ)) × (Fin r → ℝ),
      inclPair n r N (g v) = inclPair n r N₀ v := fun v ↦ by
    refine Prod.ext (Prod.ext (funext fun j ↦ ?_) rfl) rfl
    by_cases hj : j < N
    · simp [g, inclPair, projPair, inclLinear, projLinear, hj]
    · simp [g, inclPair, projPair, inclLinear, projLinear, hj,
        show ¬ j < N₀ from fun h ↦ hj (h.trans_le hle)]
  have hback : ∀ v, g' (g v) = v := fun v ↦ by
    show projPair n r N₀ (inclPair n r N (g v)) = v
    rw [hincl, projPair_inclPair]
  have hpt : ∀ (v : ((Fin N₀ → ℝ) × (Fin n → ℝ)) × (Fin r → ℝ)) (s : TopologicalSimplex l),
      (inclPoint N ((g v).1, s), (g v).2) = (inclPoint N₀ (v.1, s), v.2) := fun v s ↦ by
    have h₁ : inclLinear n N (g v).1 = inclLinear n N₀ v.1 := congrArg Prod.fst (hincl v)
    have h₂ : (g v).2 = v.2 := congrArg Prod.snd (hincl v)
    rw [inclPoint_eq, inclPoint_eq, h₁, h₂]
  convert hfam.image_of_retraction g g' hback using 1
  ext ⟨v, s⟩
  constructor
  · intro hv
    have hv' : (inclPoint N (v.1, s.1), v.2) ∈ R := hv
    obtain ⟨⟨v₀, s₀⟩, he⟩ := exists_inclPoint (hzero _ (h.mem _ hv' s.2) s.2)
    have hs₀ : s₀ = s.1 := congrArg Prod.snd he
    subst hs₀
    have hmem : (inclPoint N₀ (v₀, s.1), v.2) ∈ R := by rw [he]; exact hv'
    refine ⟨((v₀, v.2), s), hmem, Prod.ext ?_ rfl⟩
    have h' : inclPoint N ((g (v₀, v.2)).1, s.1) = inclPoint N (v.1, s.1) :=
      (congrArg Prod.fst (hpt (v₀, v.2) s.1)).trans he
    exact Prod.ext ((Prod.ext_iff.1 (inclPoint_injective h')).1)
      (congrArg Prod.snd (hpt (v₀, v.2) s.1) :)
  · rintro ⟨⟨v₀, s₀⟩, hv₀, hv⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hv
    show (inclPoint N ((g v₀).1, s₀.1), (g v₀).2) ∈ R
    rw [hpt]
    exact hv₀

/-- **Gluing.** Pairs which form families on finitely many closed sets of parameters form one on
their union. -/
theorem IsFamilyOverOn.of_closedCover {ι : Type*} [Finite ι] {C : ι → Set (TopologicalSimplex l)}
    (hC : ∀ i, IsClosed (C i)) (h : ∀ i, IsFamilyOverOn d e M R (C i)) :
    IsFamilyOverOn d e M R (⋃ i, C i) where
  mem x hx hxQ :=
    let ⟨i, hi⟩ := mem_iUnion.1 hxQ
    (h i).mem x hx hi
  chart := by
    cases nonempty_fintype ι
    choose N₀ hN₀ using fun i ↦ (h i).exists_chart_le
    let N := Finset.univ.sup N₀
    have hN := fun i ↦ hN₀ i N (Finset.le_sup (Finset.mem_univ i))
    refine ⟨N, fun w hw hwQ ↦ ?_, IsFibrewiseSubmanifold.of_closedCover
      (C := fun i ↦ Subtype.val ⁻¹' C i) (fun i ↦ (hC i).preimage continuous_subtype_val)
      (fun t ↦ let ⟨i, hi⟩ := mem_iUnion.1 t.2; ⟨i, hi⟩) fun i ↦ ?_⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hwQ
      exact (hN i).1 w hw hi
    · exact (hN i).2.preimage
        (f := fun t : (Subtype.val ⁻¹' C i : Set (⋃ i, C i)) ↦ (⟨t.1.1, t.2⟩ : C i))
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
  lift x hx hxQ :=
    let ⟨i, hi⟩ := mem_iUnion.1 hxQ
    (h i).lift x hx hi
  isClosed x hx hxM := by
    rw [preimage_iUnion, inter_iUnion, closure_iUnion_of_finite] at hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact (h i).isClosed x hi hxM
  bounded := by
    rw [preimage_iUnion, inter_iUnion, image_iUnion]
    exact Bornology.isBounded_iUnion.2 fun i ↦ (h i).bounded

/-- The member of the moved pairs is the moved member. -/
theorem fibreOver_of_leftInverse {r' : ℕ} {R' : Set (Point n l × (Fin r' → ℝ))}
    (L : (Fin r → ℝ) →L[ℝ] (Fin r' → ℝ))
    (hR' : ∀ x : Point n l × (Fin r' → ℝ), x.1.2 ∈ Q → (x ∈ R' ↔ ∃ u, L u = x.2 ∧ (x.1, u) ∈ R))
    {s : TopologicalSimplex l} (hs : s ∈ Q) :
    fibreOver R' s = ((ContinuousLinearMap.id ℝ (Ambient n)).prodMap L) '' fibreOver R s := by
  ext ⟨v, u'⟩
  constructor
  · intro h
    obtain ⟨u, hu, hmem⟩ := (hR' ((v, s), u') hs).1 h
    exact ⟨(v, u), hmem, Prod.ext rfl hu⟩
  · rintro ⟨⟨w, u⟩, hmem, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
    exact (hR' ((w, s), L u) hs).2 ⟨u, rfl, hmem⟩

/-- Linear maps with a left inverse carry tangent pairs to tangent pairs. -/
theorem mem_overTangent_of_leftInverse {r' : ℕ} {R' : Set (Point n l × (Fin r' → ℝ))}
    (L : (Fin r → ℝ) →L[ℝ] (Fin r' → ℝ)) (G : (Fin r' → ℝ) →L[ℝ] (Fin r → ℝ))
    (hGL : ∀ u, G (L u) = u)
    (hR' : ∀ x : Point n l × (Fin r' → ℝ), x.1.2 ∈ Q → (x ∈ R' ↔ ∃ u, L u = x.2 ∧ (x.1, u) ∈ R))
    {x : Point n l × (Fin r → ℝ)} (hx : x.1.2 ∈ Q) {y : Ambient n × (Fin r → ℝ)}
    (hy : y ∈ overTangent R x) : (y.1, L y.2) ∈ overTangent R' (x.1, L x.2) := by
  have h : fibreOver R' x.1.2 =
      ((ContinuousLinearMap.id ℝ (Ambient n)).prodMap L) '' fibreOver R x.1.2 :=
    fibreOver_of_leftInverse L hR' hx
  rw [overTangent] at hy ⊢
  rw [h, show (x.1.1, L x.2) =
    ((ContinuousLinearMap.id ℝ (Ambient n)).prodMap L) (x.1.1, x.2) from rfl,
    tangentConeAt_image ((ContinuousLinearMap.id ℝ (Ambient n)).prodMap L)
      ((ContinuousLinearMap.id ℝ (Ambient n)).prodMap G)
      (fun v ↦ Prod.ext rfl (hGL v.2)), ← ContinuousLinearMap.coe_coe, Submodule.span_image]
  exact ⟨y, hy, rfl⟩

/-- **Moved families.** The image of a family on a set under a linear map with a left inverse is
a family on it. -/
theorem IsFamilyOverOn.of_leftInverse {r' : ℕ} (h : IsFamilyOverOn d e M R Q) (hQ : IsClosed Q)
    {R' : Set (Point n l × (Fin r' → ℝ))}
    (L : (Fin r → ℝ) →L[ℝ] (Fin r' → ℝ)) (G : (Fin r' → ℝ) →L[ℝ] (Fin r → ℝ))
    (hGL : ∀ u, G (L u) = u)
    (hR' : ∀ x : Point n l × (Fin r' → ℝ), x.1.2 ∈ Q → (x ∈ R' ↔ ∃ u, L u = x.2 ∧ (x.1, u) ∈ R)) :
    IsFamilyOverOn d e M R' Q where
  mem x hx hxQ :=
    let ⟨u, _, hu⟩ := (hR' x hxQ).1 hx
    h.mem (x.1, u) hu hxQ
  chart := by
    obtain ⟨N, hN, hfam⟩ := h.chart
    refine ⟨N, hN, ?_⟩
    convert hfam.image_of_retraction ((ContinuousLinearMap.id ℝ _).prodMap L)
      ((ContinuousLinearMap.id ℝ _).prodMap G) (fun v ↦ Prod.ext rfl (hGL v.2)) using 1
    ext ⟨⟨v, u'⟩, s⟩
    constructor
    · intro hv
      obtain ⟨u, hu, hmem⟩ := (hR' (inclPoint N (v, s.1), u') s.2).1 hv
      exact ⟨((v, u), s), hmem, Prod.ext (Prod.ext rfl hu) rfl⟩
    · rintro ⟨⟨⟨v₀, u⟩, s₀⟩, hmem, he⟩
      obtain rfl : v₀ = v := (congrArg (fun q ↦ q.1.1) he :)
      obtain rfl : L u = u' := (congrArg (fun q ↦ q.1.2) he :)
      obtain rfl : s₀ = s := (congrArg Prod.snd he :)
      exact (hR' (inclPoint N (v₀, s₀.1), L u) s₀.2).2 ⟨u, rfl, hmem⟩
  lift x hx hxQ v hv := by
    obtain ⟨u, hu, hmem⟩ := (hR' x hxQ).1 hx
    obtain ⟨y, hy, hyv⟩ := h.lift (x.1, u) hmem hxQ v hv
    refine ⟨(y.1, L y.2), ?_, hyv⟩
    have h' := mem_overTangent_of_leftInverse L G hGL hR' (x := (x.1, u)) hxQ hy
    rwa [show x = (x.1, L u) from Prod.ext rfl hu.symm]
  isClosed x hx hxM := by
    have hxQ : x.1.2 ∈ Q :=
      (hQ.preimage (continuous_snd.comp continuous_fst)).closure_subset
        (closure_mono inter_subset_right hx)
    have hfix : L (G x.2) = x.2 := by
      have hcl : IsClosed {z : Point n l × (Fin r' → ℝ) | L (G z.2) = z.2} :=
        isClosed_eq (by fun_prop) continuous_snd
      refine hcl.closure_subset (closure_mono ?_ hx)
      rintro z ⟨hz, hzQ⟩
      obtain ⟨u, hu, -⟩ := (hR' z hzQ).1 hz
      rw [mem_ofPred_eq, ← hu, hGL]
    refine (hR' x hxQ).2 ⟨G x.2, hfix, h.isClosed _ ?_ hxM⟩
    refine map_mem_closure (f := fun z : Point n l × (Fin r' → ℝ) ↦ (z.1, G z.2)) (by fun_prop) hx
      fun z hz ↦ ?_
    obtain ⟨u, hu, hmem⟩ := (hR' z hz.2).1 hz.1
    exact ⟨show (z.1, G z.2) ∈ R by rw [← hu, hGL]; exact hmem, hz.2⟩
  bounded := by
    refine (L.lipschitz.isBounded_image h.bounded).subset ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨u, hu, hmem⟩ := (hR' z hz.2).1 hz.1
    exact ⟨u, ⟨(z.1, u), ⟨hmem, hz.2⟩, rfl⟩, hu⟩

end CobordismSingularities.Collar
