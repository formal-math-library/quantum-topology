import Canon.CobordismSingularities.Structured.Datum
import Canon.Lemmas.Bordism.Higher.FramedPoint
import Canon.Lemmas.CobordismSingularities.Structured.LengthZero
import Canon.Lemmas.CobordismSingularities.Structured.Stratum

/-!
# Two data of length one with constant links

## Main definitions

* `CobordismSingularities.SimpleData.emptyDatum n`: one label, the link empty.
* `CobordismSingularities.SimpleData.pointDatum`: one label in dimension one, the link a point
  whose value is the radial component: the end of the half-interval.
-/

namespace CobordismSingularities.SimpleData

open CategoryTheory Simplicial Opposite Bundle HigherBord HigherCat

open scoped ContDiff

/-- The constant family at the origin is smooth. -/
theorem isSmoothFamily_origin {A : Type} [TopologicalSpace A] (U : Set A) (r r' : ℕ) :
    IsSmoothFamily U fun (_ : A) (_ : Fin r → ℝ) => (0 : Fin r' → ℝ) :=
  ⟨fun _ _ => contDiff_const, fun q => by
    simpa [iteratedFDeriv_fun_zero] using
      (continuousOn_const : ContinuousOn (fun _ : A × (Fin r → ℝ) =>
        (0 : (Fin r → ℝ) [×q]→L[ℝ] (Fin r' → ℝ))) (U ×ˢ Set.univ))⟩

/-- Trivial bundles over points with all links empty. -/
noncomputable def emptyLinks (n k : ℕ) : StructuredShape (n + k) k :=
  ⟨fun j => { Base := PUnit, Fiber := Trivial PUnit (EuclideanSpace ℝ (Fin (n + k - (j : ℕ)))) },
    fun _ _ => ∅, fun _ _ _ => ∅⟩

/-- The datum of one stratum of dimension `n` with empty link under a regular stratum of dimension
`n + 1`. -/
noncomputable def emptyDatum (n : ℕ) : StructuredSingularityDatum (n + 1) 1 where
  length_le := Nat.le_add_left 1 n
  bundle := (emptyLinks n 1).1
  link := (emptyLinks n 1).2.1
  linkWall := (emptyLinks n 1).2.2
  isLink i α := by
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    refine (StructuredShape.isStratified_zero_iff _ _ _ _).2 ?_
    have e : ((emptyLinks n 1).frameCylinder 0 α 0 : Set _) = ∅ :=
      Set.eq_empty_of_forall_notMem fun z ⟨_, _, _, _, _, hz⟩ => hz.elim
    show IsBundleStratum 0 _ fun _ : Fin 1 => (emptyLinks n 1).frameCylinder 0 α 0
    rw [e]
    exact isBundleStratum_empty _
  isLinkBundle i := by
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    refine ⟨fun j => ?_, fun i' => i'.elim0, fun i' => i'.elim0,
      fun x₀ => ⟨Set.univ, 0, 1, isOpen_univ, trivial, one_pos, fun j => ?_, fun α _ => ?_⟩⟩
    · have : IsEmpty ↥(Prod.fst '' (StructuredShape.link
          ⟨(emptyLinks n 1).1, (emptyLinks n 1).2.1, (emptyLinks n 1).2.2⟩ 0 j)) :=
        ⟨fun ⟨_, _, h, _⟩ => h.elim⟩
      refine ⟨isEmptyElim, continuous_of_const isEmptyElim, ?_⟩
      rw [Set.range_eq_empty]
      rfl
    · have e : ∀ q, (q : _ × PointVector) ∉ (emptyLinks n 1).linkVectors 0 j := fun q hq => by
        obtain ⟨w, hw, -⟩ := hq
        exact hw.elim
      exact ⟨fun _ => (0 : PointVector), fun _ => (0 : PointVector), continuousOn_const,
        continuousOn_const,
        fun x _ => ⟨fun q hq => (e _ hq).elim, fun q hq => (e _ hq).elim⟩, fun _ _ => 0,
        isSmoothFamily_origin _ 0 0,
        fun x _ q hq => (e _ hq).elim⟩
    · exact ⟨fun i' => i'.elim0, fun i' => i'.elim0⟩

/-- Trivial bundles over points with the origin, valued in the radial component, as link. -/
noncomputable def pointShape : StructuredShape 1 1 :=
  ⟨fun j => { Base := PUnit, Fiber := Trivial PUnit (EuclideanSpace ℝ (Fin (1 - (j : ℕ)))) },
    fun _ _ => {q | q.1.1 = 0 ∧ q.2 = ⟨PUnit.unit, WithLp.toLp 2 fun _ => q.1.2.1⟩},
    fun _ _ _ => ∅⟩

/-- The points and vectors of the link: the origin at rest. -/
theorem linkVectors_pointShape (x : (pointShape.bundle (Fin.succ 0)).Base) (q : PointVector) :
    (x, q) ∈ pointShape.linkVectors 0 0 ↔ q = 0 := by
  constructor
  · rintro ⟨z, ⟨h1, -⟩, he⟩
    exact (congrArg Prod.snd he).symm.trans h1
  · rintro rfl
    exact ⟨(((0 : PointVector), ((0 : ℝ), (⟨x, (0 : EuclideanSpace ℝ (Fin 0))⟩ :
        (pointShape.bundle (Fin.succ 0)).Total))),
      (⟨PUnit.unit, WithLp.toLp 2 fun _ => (0 : ℝ)⟩ : (pointShape.bundle 0).Total)),
      ⟨rfl, rfl⟩, Prod.ext (show x = x from rfl) rfl⟩

/-- The point is a fibre. -/
theorem isLinkFibre_pointShape
    (α : OrthonormalFrameB (1 - (((0 : Fin 1) : ℕ) + 1)) (pointShape.bundle (Fin.succ 0)).Fiber) :
    pointShape.IsLinkFibre 0 α := by
  let τ : StrSimplex (EuclideanSpace ℝ (Fin 1)) (Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 0 1 1
      (fun d => (morphismIndex 1 0 d).len) 0 :=
    StrSimplex.box (linkIntervals 1 0) PUnit.unit (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm
  refine (StructuredShape.isStratified_zero_iff _ _ _ _).2 ?_
  have h : IsBundleStratum (j := 0) 0 (linkIntervals 1 0) fun _ : Fin 1 => τ.graphInf :=
    (isBundleStratum_zero_iff (j := 0) _ _).2 ⟨⟨0, fun _ => ⟨τ, rfl, rfl⟩⟩,
      Subsingleton.pairwise⟩
  have e : τ.graphInf = pointShape.frameCylinder 0 α 0 := by
    ext z
    refine (StrSimplex.mem_graphInf_box _ _ _ z).trans ⟨?_, ?_⟩
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨h2, fun d hd => absurd hd (Nat.not_lt_zero _), z.1.2.2 0, 0, funext fun d => ?_,
        Prod.ext h1 h3, h4.trans ?_⟩
      · simp [linkDirection, Fin.fin_one_eq_zero d]
      · exact congrArg (fun v => (⟨PUnit.unit, WithLp.toLp 2 v⟩ : (pointShape.bundle 0).Total))
          (funext fun d => congrArg z.1.2.2 (Fin.fin_one_eq_zero d))
    · rintro ⟨h2, -, b, v, hv, h1, h4⟩
      refine ⟨congrArg Prod.fst h1, h2, congrArg Prod.snd h1, h4.trans ?_⟩
      exact congrArg (fun u => (⟨PUnit.unit, WithLp.toLp 2 u⟩ : (pointShape.bundle 0).Total))
        (funext fun d => by
          show b = z.1.2.2 d
          rw [hv]
          simp [linkDirection, Fin.fin_one_eq_zero d])
  exact e ▸ h

/-- The point is a bundle of links. -/
theorem isLinkBundle_pointShape : pointShape.IsLinkBundle 0 := by
  refine ⟨fun j => ?_, fun i' => i'.elim0, fun i' => i'.elim0,
    fun x₀ => ⟨Set.univ, 0, 1, isOpen_univ, trivial, one_pos, fun j => ?_, fun α _ =>
      ⟨fun i' => i'.elim0, fun i' => i'.elim0⟩⟩⟩
  · obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    refine ⟨fun q => ⟨PUnit.unit, WithLp.toLp 2 fun _ => q.1.2.1⟩, ?_, ?_⟩
    · refine (Bundle.Trivial.isInducing_toProd PUnit _).continuous_iff.2
        (continuous_const.prodMk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ =>
          continuous_fst.comp (continuous_snd.comp continuous_subtype_val))))
    · ext z
      constructor
      · intro hz
        exact ⟨⟨z.1, z, hz, rfl⟩, Prod.ext rfl hz.2.symm⟩
      · rintro ⟨⟨q, w, hw, rfl⟩, rfl⟩
        exact ⟨hw.1, rfl⟩
  · obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    have h0 : (0 : ℕ → ℝ) = extendZero 0 (0 : Fin 0 → ℝ) := funext fun i => by simp [extendZero]
    refine ⟨fun _ => (0 : PointVector), fun _ => (0 : PointVector), continuousOn_const,
      continuousOn_const, fun x _ => ⟨fun q hq => ?_, fun q hq => ?_⟩, fun _ _ => 0,
      isSmoothFamily_origin _ 0 0, fun x _ q hq => ⟨0, 0, ?_, ?_⟩⟩
    · exact ⟨(linkVectors_pointShape x _).2 rfl, ((linkVectors_pointShape _ q).1 hq).symm⟩
    · exact ⟨(linkVectors_pointShape _ _).2 rfl, ((linkVectors_pointShape x q).1 hq).symm⟩
    · exact ((linkVectors_pointShape _ q).1 hq).trans (Prod.ext h0 h0)
    · exact Prod.ext h0 (h0.trans (by simp))

/-- The datum of the end of the half-interval in dimension one, as one with spaces of labels. -/
noncomputable def pointDatum : StructuredSingularityDatum 1 1 where
  length_le := le_rfl
  bundle := pointShape.1
  link := pointShape.2.1
  linkWall := pointShape.2.2
  isLink i α := by
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    exact isLinkFibre_pointShape α
  isLinkBundle i := by
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    exact isLinkBundle_pointShape

end CobordismSingularities.SimpleData
