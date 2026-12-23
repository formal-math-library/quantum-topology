import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Setting
import Canon.CobordismLow.Powers.Proofs.Continuous

/-!
# Products of coloured curves with an interval

A family of curves with framings coloured by nonzero vectors of the plane gives a family of
framed surfaces: the products with the unit interval, with all intervals of the new direction
equal to it. At a point over a curve with tangent vector `e` and colour `b` the `a`-th vector of
the frame has last time `b a`, and the vectors are chosen so that `b 1` times the first minus
`b 0` times the second is `e`, without last time. The products are natural in the indices.

## Main definitions

* `CobordismLow.Slices.suspFamily`: the product of a family with fields.
* `CobordismLow.Slices.suspension`: the products as a map of diagrams in two directions.

## Main results

* `CobordismLow.Slices.verticalTangent_suspPart`: the tangent spaces of products.
-/

open CategoryTheory Simplicial Opposite Set HigherCat Canon.Bordism

noncomputable section

namespace CobordismLow.Slices

variable {m m' l : ℕ} {k k' : Fin 2 → ℕ} {a b : SimplexCategory}

/-- A vector without its last time. -/
def dropVec : Ambient 2 →ₗ[ℝ] Ambient 1 where
  toFun e := (e.1, fun _ ↦ e.2 0)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A point without its last time. -/
def dropPoint (p : Point 2 l) : Point 1 l := (dropVec p.1, p.2)

/-- Forgetting the last time is continuous. -/
theorem continuous_dropPoint : Continuous (dropPoint (l := l)) :=
  (((continuous_fst.comp continuous_fst).prodMk
    (continuous_pi fun _ ↦
      (continuous_apply 0).comp (continuous_snd.comp continuous_fst)))).prodMk
    continuous_snd

/-- The constant family of unit intervals. -/
def unitIntervals (r l : ℕ) : IntervalFamily r l where
  lo _ _ := 0
  hi _ _ := 1
  continuous_lo _ := continuous_const
  continuous_hi _ := continuous_const
  lo_lt_hi _ _ := one_pos
  monotone_lo _ := monotone_const
  monotone_hi _ := monotone_const

/-- A grid in one direction, with unit intervals in a second. -/
def suspGrid (I : IntervalGrid (fun j : Fin 1 ↦ k j.castSucc) l) : IntervalGrid k l :=
  Fin.cases (I 0) fun _ ↦ unitIntervals _ l

/-- The second direction of a product grid. -/
theorem suspGrid_one (I : IntervalGrid (fun j : Fin 1 ↦ k j.castSucc) l) :
    suspGrid I 1 = unitIntervals (k 1) l :=
  rfl

/-- A point lies over the box of a product grid when its last time lies in the unit interval and
the point under it lies over the box. -/
theorem mem_box_suspGrid (I : IntervalGrid (fun j : Fin 1 ↦ k j.castSucc) l) (p : Point 2 l) :
    timeParam p ∈ (suspGrid I).box ↔
      p.1.2 1 ∈ Ioo (0 : ℝ) 1 ∧ timeParam (dropPoint p) ∈ I.box := by
  refine ⟨fun h ↦ ⟨h 1, fun j ↦ ?_⟩, fun h ↦ Fin.forall_fin_two.2 ⟨h.2 0, h.1⟩⟩
  obtain rfl : j = 0 := Subsingleton.elim _ _
  exact h 0

/-- The product of a family of curves with the open unit interval. -/
def suspPart (M : Set (Point 1 l)) : Set (Point 2 l) :=
  {p | p.1.2 1 ∈ Ioo (0 : ℝ) 1 ∧ dropPoint p ∈ M}

/-- The product with the interval, in coordinates. -/
theorem exists_chart_suspPart {I : IntervalGrid (fun j : Fin 1 ↦ k j.castSucc) l}
    {M : Set (Point 1 l)} (hM : IsBordismFamily I M) :
    ∃ N : ℕ, (∀ p ∈ suspPart M, ∀ j, N ≤ j → p.1.1 j = 0) ∧
      IsFibrewiseSubmanifold 2 (inclPoint N ⁻¹' suspPart M) ∧
      ∀ p ∈ suspPart M, verticalTangent (suspPart M) p =
        (verticalTangent M (dropPoint p)).comap dropVec := by
  obtain ⟨N, hN, hfam⟩ := hM.exists_chart
  have hN' : ∀ p ∈ suspPart M, ∀ j, N ≤ j → p.1.1 j = 0 := fun p hp ↦ hN (dropPoint p) hp.2
  let L : (Fin N → ℝ) × (Fin 2 → ℝ) →L[ℝ] (Fin N → ℝ) × (Fin 1 → ℝ) :=
    (ContinuousLinearMap.fst ℝ _ _).prod
      (ContinuousLinearMap.pi fun _ ↦ (ContinuousLinearMap.proj 0).comp
        (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin 2 → ℝ)))
  let Ψ : ((Fin N → ℝ) × (Fin 2 → ℝ)) × Canon.TopologicalSimplex l →
      (Fin N → ℝ) × (Fin 1 → ℝ) := fun q ↦ L q.1
  let V : Set (((Fin N → ℝ) × (Fin 2 → ℝ)) × Canon.TopologicalSimplex l) :=
    {q | q.1.2 1 ∈ Ioo (0 : ℝ) 1}
  have hV : IsOpen V := isOpen_Ioo.preimage (by fun_prop)
  have hdΨ : ∀ q, fibreDeriv Ψ q = L := fun q ↦ L.fderiv
  have hL : ∀ w, ∃ v, L v = w := fun w ↦
    ⟨(w.1, ![w.2 0, 0]), Prod.ext rfl (funext fun j ↦ by simp [L, Subsingleton.elim j 0])⟩
  obtain ⟨hsub, htan⟩ := hfam.preimage_transverse (d' := 2) continuous_id hV
    (Ψ := Ψ) ((IsSmoothAlongFibres.of_contDiff L.contDiff).mono fun _ _ ↦ mem_univ _)
    (by simp; ring) fun q _ _ ↦ by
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
    exact Prod.ext (Eq.trans (b := ((inclLinear 1 N).toLinearMap c).1)
      (funext fun j ↦ by by_cases hj : j < N <;> simp [inclLinear, hj])
      (congrArg Prod.fst hec :)) rfl

/-- The tangent spaces of a product are the preimages of those of the curves. -/
theorem verticalTangent_suspPart {I : IntervalGrid (fun j : Fin 1 ↦ k j.castSucc) l}
    {M : Set (Point 1 l)} (hM : IsBordismFamily I M) {p : Point 2 l} (hp : p ∈ suspPart M) :
    verticalTangent (suspPart M) p = (verticalTangent M (dropPoint p)).comap dropVec :=
  let ⟨_, _, _, h⟩ := exists_chart_suspPart hM
  h p hp

/-- The product of a family of curves with the interval is a family of surfaces. -/
theorem isBordismFamily_suspPart {I : IntervalGrid (fun j : Fin 1 ↦ k j.castSucc) l}
    {M : Set (Point 1 l)} (hM : IsBordismFamily I M) :
    IsBordismFamily (suspGrid I) (suspPart M) := by
  obtain ⟨N, hN, hfam, htan⟩ := exists_chart_suspPart hM
  have hclosed : ∀ p ∈ closure (suspPart M), timeParam p ∈ (suspGrid I).box → p ∈ suspPart M :=
    fun p hp hb ↦ by
      obtain ⟨h₁, h₀⟩ := (mem_box_suspGrid I p).1 hb
      exact ⟨h₁, hM.isClosed _ (map_mem_closure continuous_dropPoint hp fun q hq ↦ hq.2) h₀⟩
  have hbdd : Bornology.IsBounded ((fun p : Point 2 l ↦ p.1.1) '' suspPart M) :=
    hM.bounded.subset <| by
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨_, hp.2, rfl⟩
  refine
    { mem_box := fun p hp ↦ (mem_box_suspGrid I p).2 ⟨hp.1, hM.mem_box _ hp.2⟩
      exists_chart := ⟨N, hN, hfam⟩
      isClosed := hclosed
      proper := fun K hK hKb ↦ isCompact_of_isClosed_of_bounded hclosed hbdd hK hKb
      bounded := hbdd
      submersive := fun p hp ↦ Fin.forall_fin_two.2 ⟨fun j hj w ↦ ?_, fun j hj w ↦ ?_⟩ }
  · obtain ⟨c, hc, hcw⟩ := hM.submersive (dropPoint p) hp.2 0 j hj fun _ ↦ w 0
    refine ⟨(c.1, w), ?_, fun _ _ ↦ rfl⟩
    rw [htan p hp, Submodule.mem_comap]
    exact (Prod.ext rfl (funext fun i ↦ by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact (hcw 0 le_rfl).symm) : dropVec (c.1, w) = c) ▸ hc
  · refine ⟨(0, ![0, w 1]), ?_, fun i hi ↦ ?_⟩
    · rw [htan p hp, Submodule.mem_comap]
      exact (Prod.ext rfl (funext fun _ ↦ rfl) : dropVec (0, ![0, w 1]) = 0) ▸
        Submodule.zero_mem _
    · obtain rfl : i = 1 := le_antisymm (Fin.le_last i) hi
      rfl

/-- The labelled products of a labelled family of curves with the interval. -/
def suspBordism (σ : BordismFamily 1 m (fun j : Fin 1 ↦ k j.castSucc) l) :
    BordismFamily 2 m k l where
  intervals := suspGrid σ.intervals
  part β := suspPart (σ.part β)
  isBordismFamily β := isBordismFamily_suspPart (σ.isBordismFamily β)
  disjoint _ _ hne :=
    Set.disjoint_left.2 fun _ hp hq ↦ Set.disjoint_left.1 (σ.disjoint hne) hp.2 hq.2

/-- The union of the parts of a product is the product of the union. -/
theorem total_suspBordism (σ : BordismFamily 1 m (fun j : Fin 1 ↦ k j.castSucc) l) :
    (suspBordism σ : BordismFamily 2 m k l).total = suspPart σ.total := by
  ext p
  simp only [BordismFamily.total, suspBordism, suspPart, mem_iUnion, mem_ofPred_eq]
  exact exists_and_left

/-- The frame of a product over a tangent vector of a curve and a nonzero vector of the plane. -/
def suspFrame (x : (colouredFrameType Directions).Value) (i : Fin 2) : Ambient 2 :=
  let b : Fin 2 → ℝ := x.2.1
  let c : ℝ := ![b 1, -b 0] i / (b 0 ^ 2 + b 1 ^ 2)
  (c • (x.1 0).1, ![c * (x.1 0).2 0, b i])

/-- The square of the length of a nonzero vector of the plane is positive. -/
theorem sq_add_sq_pos (b : Directions) : 0 < b.1 0 ^ 2 + b.1 1 ^ 2 := by
  by_contra h
  refine b.2 (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)) <;>
    exact eq_zero_of_pow_eq_zero (n := 2) (le_antisymm
      (by nlinarith [sq_nonneg (b.1 0), sq_nonneg (b.1 1)]) (sq_nonneg _))

/-- The frames of products vary continuously. -/
theorem continuous_suspFrame : Continuous suspFrame := by
  have hb : Continuous fun x : (colouredFrameType Directions).Value ↦ x.2.1 :=
    continuous_subtype_val.comp continuous_snd
  have he : Continuous fun x : (colouredFrameType Directions).Value ↦ x.1 0 :=
    (continuous_apply 0).comp continuous_fst
  refine continuous_pi fun i ↦ ?_
  have hc : Continuous fun x : (colouredFrameType Directions).Value ↦
      ![x.2.1 1, -x.2.1 0] i / (x.2.1 0 ^ 2 + x.2.1 1 ^ 2) :=
    Continuous.div ((continuous_apply i).comp (Continuous.finCons ((continuous_apply 1).comp hb)
        (Continuous.finCons ((continuous_apply 0).comp hb).neg continuous_const)))
      ((((continuous_apply 0).comp hb).pow 2).add (((continuous_apply 1).comp hb).pow 2))
      fun x ↦ (sq_add_sq_pos x.2).ne'
  refine (hc.smul he.fst).prodMk (continuous_pi (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
  · exact hc.mul ((continuous_apply 0).comp he.snd)
  · exact (continuous_apply i).comp hb

/-- The frame over a nonzero vector is independent. -/
theorem linearIndependent_suspFrame (x : (colouredFrameType Directions).Value)
    (hx : x.1 0 ≠ 0) : LinearIndependent ℝ (suspFrame x) := by
  obtain ⟨v, b⟩ := x
  have hd := sq_add_sq_pos b
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_two] at hg
  have ht : g 0 * b.1 0 + g 1 * b.1 1 = 0 := by
    simpa [suspFrame] using congrFun (congrArg Prod.snd hg) 1
  set s : ℝ := g 0 * b.1 1 - g 1 * b.1 0
  have hsv : s • v 0 = 0 := by
    have h₁ := congrArg Prod.fst hg
    have h₂ := congrFun (congrArg Prod.snd hg) 0
    refine Prod.ext ?_ (funext fun j ↦ ?_)
    · funext q
      have := congrFun h₁ q
      simp [suspFrame] at this
      field_simp at this
      show s * (v 0).1 q = 0
      linear_combination this
    · obtain rfl : j = 0 := Subsingleton.elim _ _
      simp [suspFrame] at h₂
      field_simp at h₂
      show s * (v 0).2 0 = 0
      linear_combination h₂
  have hs0 : g 0 * b.1 1 - g 1 * b.1 0 = 0 :=
    (smul_eq_zero.1 hsv).resolve_right hx
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · refine (mul_eq_zero.1 ?_).resolve_right hd.ne'
    linear_combination b.1 0 * ht + b.1 1 * hs0
  · refine (mul_eq_zero.1 ?_).resolve_right hd.ne'
    linear_combination b.1 1 * ht - b.1 0 * hs0

/-- The frame lies in the preimage of a space containing the tangent vector. -/
theorem suspFrame_mem {W : Submodule ℝ (Ambient 1)} (x : (colouredFrameType Directions).Value)
    (hx : x.1 0 ∈ W) (i : Fin 2) : suspFrame x i ∈ W.comap dropVec := by
  show dropVec (suspFrame x i) ∈ W
  convert W.smul_mem (![x.2.1 1, -x.2.1 0] i / (x.2.1 0 ^ 2 + x.2.1 1 ^ 2)) hx using 1
  refine Prod.ext rfl (funext fun j ↦ ?_)
  obtain rfl : j = 0 := Subsingleton.elim _ _
  rfl

/-- The point of a family of curves under a point of its product. -/
def suspBase (σ : BordismFamily 1 m (fun j : Fin 1 ↦ k j.castSucc) a.len)
    (p : (suspBordism σ : BordismFamily 2 m k a.len).total) : σ.total :=
  ⟨dropPoint p.1, ((total_suspBordism σ).le p.2).2⟩

/-- The framing of a product given by a coloured framing of the curves. -/
def suspFraming
    (σ : StructuredFamily (fieldStructure (colouredFrameType Directions)) m
      (fun j : Fin 1 ↦ k j.castSucc) a) :
    Framing (suspBordism σ.family : BordismFamily 2 m k a.len).total where
  vec p := suspFrame (Opens.value σ (suspBase σ.family p))
  continuous_vec := continuous_suspFrame.comp
    ((σ.str : TangentField _ σ.family.total).continuous_value.comp
      ((continuous_dropPoint.comp continuous_subtype_val).subtype_mk _))
  linearIndependent p := linearIndependent_suspFrame _
    (((σ.str : TangentField _ σ.family.total).isAdmissible (suspBase σ.family p)).1.1.ne_zero 0)
  span_eq p := by
    have hx := ((σ.str : TangentField _ σ.family.total).isAdmissible (suspBase σ.family p)).1
    obtain ⟨hd, hfin⟩ :=
      (suspBordism σ.family : BordismFamily 2 m k a.len).finrank_verticalTangent_total p.2
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨i, rfl⟩
      have ht : verticalTangent (suspBordism σ.family : BordismFamily 2 m k a.len).total p.1 =
          (verticalTangent σ.family.total (dropPoint p.1)).comap dropVec :=
        (congrArg (fun T ↦ verticalTangent T p.1) (total_suspBordism σ.family)).trans
          (verticalTangent_suspPart σ.family.isBordismFamily_total
            ((total_suspBordism σ.family).le p.2))
      exact ht.symm ▸ suspFrame_mem _ (hx.2 0) i
    · exact (finrank_span_eq_card (linearIndependent_suspFrame _ (hx.1.ne_zero 0))).trans
        ((Fintype.card_fin 2).trans hd.symm)

/-- The product with the interval of a family of curves with coloured framings. -/
def suspFamily
    (σ : StructuredFamily (fieldStructure (colouredFrameType Directions)) m
      (fun j : Fin 1 ↦ k j.castSucc) a) : StructuredFamily (framingStructure 2) m k a :=
  ⟨suspBordism σ.family, suspFraming σ⟩

/-- Products commute with reindexing. -/
theorem suspFamily_reindex
    (σ : StructuredFamily (fieldStructure (colouredFrameType Directions)) m
      (fun j : Fin 1 ↦ k j.castSucc) b)
    (φ : Fin m → Option (Fin m')) (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b) :
    (suspFamily (σ.reindex φ (fun j ↦ g j.castSucc) f) : StructuredFamily _ m' k' a) =
      (suspFamily σ).reindex φ g f := by
  have hI : suspGrid (σ.family.intervals.reindex (fun j ↦ g j.castSucc) f) =
      (suspGrid σ.family.intervals).reindex g f := funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  refine StructuredFamily.eq_of_vec_eq (BordismFamily.ext hI
    (funext fun β' ↦ Set.ext fun p ↦ ?_)) fun p hp hp' ↦ rfl
  show (p.1.2 1 ∈ Ioo (0 : ℝ) 1 ∧ timeParam (dropPoint p) ∈
      (σ.family.intervals.reindex (fun j ↦ g j.castSucc) f).box ∧
      ∃ β, φ β = some β' ∧
        ((dropPoint p).1, Canon.TopologicalSimplex.map f p.2) ∈ σ.family.part β) ↔
    timeParam p ∈ ((suspGrid σ.family.intervals).reindex g f).box ∧
      ∃ β, φ β = some β' ∧ (p.1.2 1 ∈ Ioo (0 : ℝ) 1 ∧
        ((dropPoint p).1, Canon.TopologicalSimplex.map f p.2) ∈ σ.family.part β)
  rw [← hI, mem_box_suspGrid]
  exact ⟨fun ⟨h₁, h₂, β, hβ, h⟩ ↦ ⟨⟨h₁, h₂⟩, β, hβ, h₁, h⟩,
    fun ⟨⟨h₁, h₂⟩, β, hβ, _, h⟩ ↦ ⟨h₁, h₂, β, hβ, h⟩⟩

/-- The products of coloured curves with the interval, as a map of diagrams on the indices in two
directions. -/
def suspension : forgetLast ⋙ Opens.fieldBord (colouredFrameType Directions) ⟶
    Functor.uncurry.obj (continuousBord 2) where
  app d :=
    { app := fun L ↦ ↾fun σ ↦ suspFamily (k := fun i ↦ (d.2.unop i).len) (a := L.unop) σ
      naturality := fun L L' f ↦ by
        ext σ
        exact suspFamily_reindex (k := fun i ↦ (d.2.unop i).len) (b := L.unop) σ
          some (fun _ ↦ OrderHom.id) f.unop }
  naturality d d' u := by
    ext L σ
    refine Eq.trans ?_ (Opens.gammaSpace_map_apply u _).symm
    refine (congrArg (suspFamily (k := fun i ↦ (d'.2.unop i).len) (a := L.unop))
      (Opens.fieldBord_map_apply (forgetLast.map u) σ)).trans ?_
    exact suspFamily_reindex (k := fun i ↦ (d.2.unop i).len) (b := L.unop) σ _
      (fun i ↦ (u.2.unop i).toOrderHom) (𝟙 _)

end CobordismLow.Slices
