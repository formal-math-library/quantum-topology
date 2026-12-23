import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Level
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Suspension
import Canon.CobordismGeneral.Slices.Proofs.Setting

/-!
# Products of bordisms with the last interval

An `n`-dimensional family with sliced values gives a framed family one dimension higher: its
product with the unit interval, all intervals of the new last direction equal to it.  Over the
value `(e, b)` the `a`-th vector of the frame has part `e a` along the level and last time `b a`.

## Main definitions

* `CobordismGeneral.Slices.suspFamily`: the product of a family with fields.
* `CobordismGeneral.Slices.suspension`: the products as a map of diagrams.
* `CobordismGeneral.Slices.toRegular`: the same, into the bordisms without critical points.

## Main results

* `CobordismGeneral.Slices.verticalTangent_suspPart`: the tangent spaces of products.
* `CobordismGeneral.Slices.isRegular_suspFamily`: they have no critical point of the last time.
-/

open CategoryTheory Simplicial Opposite Set HigherCat Canon.Bordism
open CobordismLow (Opens.fieldBord Opens.value)
open CobordismLow.Slices (IsRegular regularSub unitIntervals)

open Matrix

noncomputable section

namespace CobordismGeneral.Slices

variable {n m m' l : ℕ} {k k' : Fin (n + 1) → ℕ} {a b : SimplexCategory}

/-- A vector without its last time. -/
def dropVec : Ambient (n + 1) →ₗ[ℝ] Ambient n where
  toFun e := (e.1, fun j ↦ e.2 j.castSucc)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A point without its last time. -/
def dropPoint (p : Point (n + 1) l) : Point n l := (dropVec p.1, p.2)

/-- Forgetting the last time is continuous. -/
theorem continuous_dropPoint : Continuous (dropPoint (n := n) (l := l)) :=
  (((continuous_fst.comp continuous_fst)).prodMk
    (continuous_pi fun j ↦
      (continuous_apply j.castSucc).comp (continuous_snd.comp continuous_fst))).prodMk
    continuous_snd

/-- A grid with unit intervals in a further, last direction. -/
def suspGrid (I : IntervalGrid (fun j : Fin n ↦ k j.castSucc) l) : IntervalGrid k l :=
  fun i ↦ Fin.lastCases (unitIntervals _ l) (fun j ↦ I j) i

/-- The last direction of a product grid. -/
theorem suspGrid_last (I : IntervalGrid (fun j : Fin n ↦ k j.castSucc) l) :
    suspGrid I (Fin.last n) = unitIntervals (k (Fin.last n)) l :=
  Fin.lastCases_last

/-- The earlier directions of a product grid. -/
theorem suspGrid_castSucc (I : IntervalGrid (fun j : Fin n ↦ k j.castSucc) l) (j : Fin n) :
    (suspGrid I j.castSucc : IntervalFamily (k j.castSucc) l) = I j :=
  Fin.lastCases_castSucc (motive := fun i ↦ IntervalFamily (k i) l) j

/-- A point lies over the box of a product grid when its last time lies in the unit interval and
the point under it lies over the box. -/
theorem mem_box_suspGrid (I : IntervalGrid (fun j : Fin n ↦ k j.castSucc) l)
    (p : Point (n + 1) l) : timeParam p ∈ (suspGrid I).box ↔
      p.1.2 (Fin.last n) ∈ Ioo (0 : ℝ) 1 ∧ timeParam (dropPoint p) ∈ I.box := by
  refine ⟨fun h ↦ ⟨?_, fun j ↦ ?_⟩, fun h ↦ Fin.lastCases ?_ fun j ↦ ?_⟩
  · have := h (Fin.last n)
    rwa [suspGrid_last] at this
  · have := h j.castSucc
    rwa [suspGrid_castSucc] at this
  · rw [suspGrid_last]
    exact h.1
  · rw [suspGrid_castSucc]
    exact h.2 j

/-- The product of a family with the open unit interval in the last time. -/
def suspPart (M : Set (Point n l)) : Set (Point (n + 1) l) :=
  {p | p.1.2 (Fin.last n) ∈ Ioo (0 : ℝ) 1 ∧ dropPoint p ∈ M}

/-- The product with the interval, in coordinates. -/
theorem exists_chart_suspPart {I : IntervalGrid (fun j : Fin n ↦ k j.castSucc) l}
    {M : Set (Point n l)} (hM : IsBordismFamily I M) :
    ∃ N : ℕ, (∀ p ∈ suspPart M, ∀ j, N ≤ j → p.1.1 j = 0) ∧
      IsFibrewiseSubmanifold (n + 1) (inclPoint N ⁻¹' suspPart M) ∧
      ∀ p ∈ suspPart M, verticalTangent (suspPart M) p =
        (verticalTangent M (dropPoint p)).comap dropVec := by
  obtain ⟨N, hN, hfam⟩ := hM.exists_chart
  have hN' : ∀ p ∈ suspPart M, ∀ j, N ≤ j → p.1.1 j = 0 := fun p hp ↦ hN (dropPoint p) hp.2
  let L : (Fin N → ℝ) × (Fin (n + 1) → ℝ) →L[ℝ] (Fin N → ℝ) × (Fin n → ℝ) :=
    (ContinuousLinearMap.fst ℝ _ _).prod
      (ContinuousLinearMap.pi fun j ↦ (ContinuousLinearMap.proj j.castSucc).comp
        (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin (n + 1) → ℝ)))
  let Ψ : ((Fin N → ℝ) × (Fin (n + 1) → ℝ)) × Canon.TopologicalSimplex l →
      (Fin N → ℝ) × (Fin n → ℝ) := fun q ↦ L q.1
  let V : Set (((Fin N → ℝ) × (Fin (n + 1) → ℝ)) × Canon.TopologicalSimplex l) :=
    {q | q.1.2 (Fin.last n) ∈ Ioo (0 : ℝ) 1}
  have hV : IsOpen V := isOpen_Ioo.preimage (by fun_prop)
  have hdΨ : ∀ q, fibreDeriv Ψ q = L := fun q ↦ L.fderiv
  have hL : ∀ w, ∃ v, L v = w := fun w ↦
    ⟨(w.1, Fin.snoc w.2 0), Prod.ext rfl (funext fun j ↦ by simp [L])⟩
  obtain ⟨hsub, htan⟩ := hfam.preimage_transverse (d' := n + 1) continuous_id hV
    (Ψ := Ψ) ((IsSmoothAlongFibres.of_contDiff L.contDiff).mono fun _ _ ↦ mem_univ _)
    (by simp; omega) fun q _ _ ↦ by
      refine eq_top_iff.2 fun w _ ↦ Submodule.mem_sup_left ?_
      rw [hdΨ]
      exact hL w
  have hpt : ∀ q, dropPoint (inclPoint (l := l) N q) = inclPoint N (Ψ q, q.2) := fun q ↦ rfl
  have hset : inclPoint N ⁻¹' suspPart M =
      V ∩ (fun q ↦ (Ψ q, id q.2)) ⁻¹' (inclPoint N ⁻¹' M) := rfl
  refine ⟨N, hN', hset ▸ hsub, fun p hp ↦ ?_⟩
  obtain ⟨q, rfl⟩ := exists_inclPoint (hN' p hp)
  rw [verticalTangent_inclPoint hN', hpt, verticalTangent_inclPoint hN]
  refine (congrArg _ (htan q hp)).trans (Submodule.ext fun e ↦ ⟨?_, fun he ↦ ?_⟩)
  · rintro ⟨v, hv, rfl⟩
    refine ⟨fibreDeriv Ψ q v, hv, ?_⟩
    rw [hdΨ]
    exact Prod.ext (funext fun j ↦ by by_cases hj : j < N <;> simp [inclLinear, dropVec, L, hj])
      (funext fun _ ↦ by simp [inclLinear, dropVec, L])
  · obtain ⟨c, hc, hec⟩ := he
    have hd : fibreDeriv Ψ q (c.1, e.2) = c := by
      rw [hdΨ]
      exact Prod.ext rfl (funext fun j ↦
        (congrFun (congrArg Prod.snd hec) j).symm.trans (by rfl))
    refine ⟨(c.1, e.2), show fibreDeriv Ψ q (c.1, e.2) ∈ _ from hd.symm ▸ hc, ?_⟩
    exact Prod.ext (Eq.trans (b := ((inclLinear n N).toLinearMap c).1)
      (funext fun j ↦ by by_cases hj : j < N <;> simp [inclLinear, hj])
      (congrArg Prod.fst hec :)) rfl

/-- The tangent spaces of a product are the preimages of those of the family. -/
theorem verticalTangent_suspPart {I : IntervalGrid (fun j : Fin n ↦ k j.castSucc) l}
    {M : Set (Point n l)} (hM : IsBordismFamily I M) {p : Point (n + 1) l}
    (hp : p ∈ suspPart M) :
    verticalTangent (suspPart M) p = (verticalTangent M (dropPoint p)).comap dropVec :=
  let ⟨_, _, _, h⟩ := exists_chart_suspPart hM
  h p hp

/-- The vertical vector of the last time. -/
def lastVec (r : ℝ) : Ambient (n + 1) := (0, Pi.single (Fin.last n) r)

/-- The vertical vector of the last time lies over zero. -/
theorem dropVec_lastVec (r : ℝ) : dropVec (lastVec (n := n) r) = 0 :=
  Prod.ext rfl (funext fun j ↦ by simp [dropVec, lastVec, Fin.castSucc_ne_last])

/-- A vector with a given last time. -/
def upVec (e : Ambient n) (r : ℝ) : Ambient (n + 1) :=
  (e.1, Fin.snoc (α := fun _ ↦ ℝ) e.2 r)

/-- A vector with a given last time lies over the vector. -/
theorem dropVec_upVec (e : Ambient n) (r : ℝ) : dropVec (upVec e r) = e :=
  Prod.ext rfl (funext fun j ↦ Fin.snoc_castSucc (α := fun _ ↦ ℝ) r e.2 j)

/-- The last time of a vector with a given last time. -/
theorem upVec_last (e : Ambient n) (r : ℝ) : (upVec e r).2 (Fin.last n) = r :=
  Fin.snoc_last (α := fun _ ↦ ℝ) r e.2

/-- The earlier times of a vector with a given last time. -/
theorem upVec_castSucc (e : Ambient n) (r : ℝ) (j : Fin n) :
    (upVec e r).2 j.castSucc = e.2 j :=
  Fin.snoc_castSucc (α := fun _ ↦ ℝ) r e.2 j

/-- The product of a family with the interval is a family one dimension higher. -/
theorem isBordismFamily_suspPart {I : IntervalGrid (fun j : Fin n ↦ k j.castSucc) l}
    {M : Set (Point n l)} (hM : IsBordismFamily I M) :
    IsBordismFamily (suspGrid I) (suspPart M) := by
  obtain ⟨N, hN, hfam, htan⟩ := exists_chart_suspPart hM
  have hclosed : ∀ p ∈ closure (suspPart M), timeParam p ∈ (suspGrid I).box →
      p ∈ suspPart M := fun p hp hb ↦ by
    obtain ⟨h₁, h₀⟩ := (mem_box_suspGrid I p).1 hb
    exact ⟨h₁, hM.isClosed _ (map_mem_closure continuous_dropPoint hp fun q hq ↦ hq.2) h₀⟩
  have hbdd : Bornology.IsBounded ((fun p : Point (n + 1) l ↦ p.1.1) '' suspPart M) :=
    hM.bounded.subset <| by
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨_, hp.2, rfl⟩
  refine
    { mem_box := fun p hp ↦ (mem_box_suspGrid I p).2 ⟨hp.1, hM.mem_box _ hp.2⟩
      exists_chart := ⟨N, hN, hfam⟩
      isClosed := hclosed
      proper := fun K hK hKb ↦ isCompact_of_isClosed_of_bounded hclosed hbdd hK hKb
      bounded := hbdd
      submersive := fun p hp ↦ Fin.lastCases (fun j _ w ↦ ?_) fun i j hj w ↦ ?_ }
  · refine ⟨lastVec (w (Fin.last n)), ?_, fun i hi ↦ ?_⟩
    · rw [htan p hp, Submodule.mem_comap, dropVec_lastVec]
      exact Submodule.zero_mem _
    · obtain rfl : i = Fin.last n := le_antisymm (Fin.le_last i) hi
      exact Pi.single_eq_same _ _
  · rw [suspGrid_castSucc] at hj
    obtain ⟨c, hc, hcw⟩ := hM.submersive (dropPoint p) hp.2 i j hj fun i' ↦ w i'.castSucc
    refine ⟨upVec c (w (Fin.last n)), ?_, Fin.lastCases (fun _ ↦ ?_) fun i' hi' ↦ ?_⟩
    · rw [htan p hp, Submodule.mem_comap, dropVec_upVec]
      exact hc
    · exact upVec_last _ _
    · exact (upVec_castSucc _ _ i').trans (hcw i' (Fin.castSucc_le_castSucc_iff.1 hi'))

/-- The labelled products of a labelled family with the interval. -/
def suspBordism (σ : BordismFamily n m (fun j : Fin n ↦ k j.castSucc) l) :
    BordismFamily (n + 1) m k l where
  intervals := suspGrid σ.intervals
  part β := suspPart (σ.part β)
  isBordismFamily β := isBordismFamily_suspPart (σ.isBordismFamily β)
  disjoint _ _ hne :=
    Set.disjoint_left.2 fun _ hp hq ↦ Set.disjoint_left.1 (σ.disjoint hne) hp.2 hq.2

/-- The union of the parts of a product is the product of the union. -/
theorem total_suspBordism (σ : BordismFamily n m (fun j : Fin n ↦ k j.castSucc) l) :
    (suspBordism σ : BordismFamily (n + 1) m k l).total = suspPart σ.total := by
  ext p
  simp only [BordismFamily.total, suspBordism, suspPart, mem_iUnion, mem_ofPred_eq]
  exact exists_and_left

/-- The products of families of curves are those of `CobordismLow.Slices`. -/
theorem suspBordism_one {k : Fin 2 → ℕ}
    (σ : BordismFamily 1 m (fun j : Fin 1 ↦ k j.castSucc) l) :
    (suspBordism σ : BordismFamily 2 m k l) = CobordismLow.Slices.suspBordism σ := by
  have hd : ∀ p : Point 2 l, dropPoint p = CobordismLow.Slices.dropPoint p := fun p ↦
    Prod.ext (Prod.ext rfl (funext fun j ↦ by
      obtain rfl : j = 0 := Subsingleton.elim _ _
      rfl)) rfl
  refine BordismFamily.ext (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
    (funext fun β ↦ Set.ext fun p ↦ ?_)
  exact and_congr Iff.rfl (by rw [hd])

/-- The frame of a product with given parts along the level and last times. -/
def suspFrame (x : (slicedType n).Value) (i : Fin (n + 1)) : Ambient (n + 1) :=
  upVec (x.1 i) (x.2.1 i)

/-- The frame of a product lies over the parts along the level. -/
theorem dropVec_suspFrame (x : (slicedType n).Value) (i : Fin (n + 1)) :
    dropVec (suspFrame x i) = x.1 i :=
  dropVec_upVec _ _

/-- The last times of the frame of a product. -/
theorem suspFrame_last (x : (slicedType n).Value) (i : Fin (n + 1)) :
    (suspFrame x i).2 (Fin.last n) = x.2.1 i :=
  upVec_last _ _

/-- Over a tangent vector of a curve and last times `b`, the frame of `CobordismLow.Slices` is
the one with the multiples by `(b 1, -b 0) / (b 0 ^ 2 + b 1 ^ 2)` as parts along the level. -/
theorem suspFrame_one (e : Ambient 1) (b : LastTimes 1) :
    CobordismLow.Slices.suspFrame (fun _ ↦ e, b) =
      suspFrame (fun i ↦ (![b.1 1, -b.1 0] i / (b.1 0 ^ 2 + b.1 1 ^ 2)) • e, b) :=
  funext fun _ ↦ Prod.ext rfl (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))

/-- The frames of products vary continuously. -/
theorem continuous_suspFrame : Continuous (suspFrame (n := n)) := by
  refine continuous_pi fun i ↦ ?_
  have he : Continuous fun x : (slicedType n).Value ↦ x.1 i :=
    (continuous_apply i).comp continuous_fst
  exact he.fst.prodMk (Continuous.finSnoc he.snd
    ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)))

/-- The frame over an admissible value is independent. -/
theorem linearIndependent_suspFrame {W : Submodule ℝ (Ambient n)}
    (x : (slicedType n).Value) (hx : (slicedType n).IsAdmissible W x) :
    LinearIndependent ℝ (suspFrame x) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hge : ∑ i, g i • x.1 i = 0 := by
    have := congrArg dropVec hg
    simpa only [map_sum, map_smul, dropVec_suspFrame, map_zero] using this
  obtain ⟨c, rfl⟩ := hx.2.2 g hge
  have ht : c * (x.2.1 ⬝ᵥ x.2.1) = 0 := by
    have := congrFun (congrArg Prod.snd hg) (Fin.last n)
    simp only [Prod.snd_sum, Finset.sum_apply, Prod.smul_snd, Pi.smul_apply, suspFrame_last,
      smul_eq_mul, Prod.snd_zero, Pi.zero_apply] at this
    rw [dotProduct, Finset.mul_sum]
    refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) this
    ring
  intro i
  simp [(mul_eq_zero.1 ht).resolve_right fun h ↦ x.2.2 (dotProduct_self_eq_zero.1 h)]

/-- The point of a family under a point of its product. -/
def suspBase (σ : BordismFamily n m (fun j : Fin n ↦ k j.castSucc) a.len)
    (p : (suspBordism σ : BordismFamily (n + 1) m k a.len).total) : σ.total :=
  ⟨dropPoint p.1, ((total_suspBordism σ).le p.2).2⟩

/-- The framing of a product given by sliced values on the family. -/
def suspFraming
    (σ : StructuredFamily (fieldStructure (slicedType n)) m
      (fun j : Fin n ↦ k j.castSucc) a) :
    Framing (suspBordism σ.family : BordismFamily (n + 1) m k a.len).total where
  vec p := suspFrame (Opens.value σ (suspBase σ.family p))
  continuous_vec := continuous_suspFrame.comp
    ((σ.str : TangentField _ σ.family.total).continuous_value.comp
      ((continuous_dropPoint.comp continuous_subtype_val).subtype_mk _))
  linearIndependent p := linearIndependent_suspFrame _
    ((σ.str : TangentField _ σ.family.total).isAdmissible (suspBase σ.family p))
  span_eq p := by
    have hx := (σ.str : TangentField _ σ.family.total).isAdmissible (suspBase σ.family p)
    obtain ⟨hd, hfin⟩ :=
      (suspBordism σ.family : BordismFamily (n + 1) m k a.len).finrank_verticalTangent_total p.2
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨i, rfl⟩
      have ht : verticalTangent (suspBordism σ.family : BordismFamily (n + 1) m k a.len).total
          p.1 = (verticalTangent σ.family.total (dropPoint p.1)).comap dropVec :=
        (congrArg (fun T ↦ verticalTangent T p.1) (total_suspBordism σ.family)).trans
          (verticalTangent_suspPart σ.family.isBordismFamily_total
            ((total_suspBordism σ.family).le p.2))
      rw [ht]
      change dropVec (suspFrame (Opens.value σ (suspBase σ.family p)) i) ∈
        verticalTangent σ.family.total (dropPoint p.1)
      rw [dropVec_suspFrame]
      exact hx.1.le (Submodule.subset_span (mem_range_self i))
    · exact (finrank_span_eq_card (linearIndependent_suspFrame _ hx)).trans
        ((Fintype.card_fin (n + 1)).trans hd.symm)

/-- The product with the interval of a family with sliced values. -/
def suspFamily
    (σ : StructuredFamily (fieldStructure (slicedType n)) m
      (fun j : Fin n ↦ k j.castSucc) a) :
    StructuredFamily (framingStructure (n + 1)) m k a :=
  ⟨suspBordism σ.family, suspFraming σ⟩

/-- Products with the interval have no critical point of the last time. -/
theorem isRegular_suspFamily
    (σ : StructuredFamily (fieldStructure (slicedType n)) m
      (fun j : Fin n ↦ k j.castSucc) a) :
    IsRegular (suspFamily σ : StructuredFamily (framingStructure (n + 1)) m k a).family := by
  intro p hp w
  refine ⟨lastVec (w (Fin.last n)), ?_, fun i hi ↦ ?_⟩
  · change _ ∈ verticalTangent (suspBordism σ.family : BordismFamily (n + 1) m k a.len).total p
    rw [total_suspBordism, verticalTangent_suspPart σ.family.isBordismFamily_total
      ((total_suspBordism σ.family).le hp), Submodule.mem_comap, dropVec_lastVec]
    exact Submodule.zero_mem _
  · obtain rfl : i = Fin.last n := le_antisymm (Fin.le_last i) hi
    exact Pi.single_eq_same _ _

/-- Products commute with reindexing. -/
theorem suspFamily_reindex
    (σ : StructuredFamily (fieldStructure (slicedType n)) m
      (fun j : Fin n ↦ k j.castSucc) b)
    (φ : Fin m → Option (Fin m')) (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b) :
    (suspFamily (σ.reindex φ (fun j ↦ g j.castSucc) f) : StructuredFamily _ m' k' a) =
      (suspFamily σ).reindex φ g f := by
  have hI : suspGrid (σ.family.intervals.reindex (fun j ↦ g j.castSucc) f) =
      (suspGrid σ.family.intervals).reindex g f := funext <| Fin.lastCases (by
        simp only [IntervalGrid.reindex, suspGrid_last]
        rfl) fun j ↦ by
        simp only [IntervalGrid.reindex, suspGrid_castSucc]
  refine StructuredFamily.eq_of_vec_eq (BordismFamily.ext hI
    (funext fun β' ↦ Set.ext fun p ↦ ?_)) fun p hp hp' ↦ rfl
  change (p.1.2 (Fin.last n) ∈ Ioo (0 : ℝ) 1 ∧ timeParam (dropPoint p) ∈
      (σ.family.intervals.reindex (fun j ↦ g j.castSucc) f).box ∧
      ∃ β, φ β = some β' ∧
        ((dropPoint p).1, Canon.TopologicalSimplex.map f p.2) ∈ σ.family.part β) ↔
    timeParam p ∈ ((suspGrid σ.family.intervals).reindex g f).box ∧
      ∃ β, φ β = some β' ∧ (p.1.2 (Fin.last n) ∈ Ioo (0 : ℝ) 1 ∧
        ((dropPoint p).1, Canon.TopologicalSimplex.map f p.2) ∈ σ.family.part β)
  rw [← hI, mem_box_suspGrid]
  exact ⟨fun ⟨h₁, h₂, β, hβ, h⟩ ↦ ⟨⟨h₁, h₂⟩, β, hβ, h₁, h⟩,
    fun ⟨⟨h₁, h₂⟩, β, hβ, _, h⟩ ↦ ⟨h₁, h₂, β, hβ, h⟩⟩

/-- The products with the interval, as a map of diagrams. -/
def suspension : forgetLast n ⋙ Opens.fieldBord (slicedType n) ⟶
    Functor.uncurry.obj (CobordismLow.continuousBord (n + 1)) where
  app d :=
    { app := fun L ↦ ↾fun σ ↦ suspFamily (k := fun i ↦ (d.2.unop i).len) (a := L.unop) σ
      naturality := fun L L' f ↦ by
        ext σ
        exact suspFamily_reindex (k := fun i ↦ (d.2.unop i).len) (b := L.unop) σ
          some (fun _ ↦ OrderHom.id) f.unop }
  naturality d d' u := by
    ext L σ
    refine Eq.trans ?_ (CobordismLow.Opens.gammaSpace_map_apply u _).symm
    refine (congrArg (suspFamily (k := fun i ↦ (d'.2.unop i).len) (a := L.unop))
      (CobordismLow.Opens.fieldBord_map_apply ((forgetLast n).map u) σ)).trans ?_
    exact suspFamily_reindex (k := fun i ↦ (d.2.unop i).len) (b := L.unop) σ _
      (fun i ↦ (u.2.unop i).toOrderHom) (𝟙 _)

/-- The products with the interval, into the bordisms without critical points of the last time. -/
def toRegular : forgetLast n ⋙ Opens.fieldBord (slicedType n) ⟶
    (regularSub (framingStructure (n + 1))).toDiagram :=
  CobordismLow.Local.Sub.lift suspension _ fun {d L} σ ↦
    isRegular_suspFamily (k := fun i ↦ (d.2.unop i).len) (a := L.unop) σ

end CobordismGeneral.Slices
