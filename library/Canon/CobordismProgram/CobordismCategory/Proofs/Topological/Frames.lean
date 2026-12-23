import Canon.CobordismProgram.CobordismCategory.Proofs.Topological.GraphMember
import Canon.CobordismProgram.CobordismCategory.Proofs.Topological.LongFamily
import Canon.Lemmas.Checks.TangentialTypes.Frames

/-!
# Values of `θ`-structures as points of the space of frames

A value of a `θ`-structure at a tangent space in `ℝ^N` gives a point of `FrameSpace θ`, and this
point depends continuously on the value.

## Main definitions

* `CobordismProgram.Topological.valueFrame`: this point.
* `CobordismProgram.Topological.familyFrame`: this point along a family.

## Main results

* `CobordismProgram.Topological.continuous_valueFrame`
* `CobordismProgram.Topological.mem_memberGraph_iff`
* `CobordismProgram.Topological.isLongFamily_familyFrame`
-/

open Set Filter TopCat CobordismProgram.Submanifolds CobordismProgram.Theta
open CobordismProgram.Stages
open scoped Topology

noncomputable section

namespace CobordismProgram.Topological

variable {d N : ℕ} {X : Type} [TopologicalSpace X] {θ : C(X, infiniteGrassmannian d)}
  {W : Submodule ℝ (EuclideanSpace ℝ (Fin N))} {y : X × (ℕ → EuclideanSpace ℝ (Fin N))}

/-- A value of a `θ`-structure is an isomorphism of the plane of its point with the tangent space,
read in `ℝ^∞`. -/
theorem exists_equiv_of_isThetaValue (h : IsThetaValue θ W y) :
    ∃ L : (θ y.1).1 ≃ₗ[ℝ] W.map (finiteCoordinates N), ∀ m, ⇑(finiteCoordinates N (y.2 m)) =
      ⇑(L ⟨projColumn (θ y.1) m, (projColumn_spec _ m).1⟩ : ℕ →₀ ℝ) := by
  let g : (θ y.1).1 →ₗ[ℝ] (ℕ →₀ ℝ) :=
    (finiteCoordinates N ∘ₗ columnsMap y.2).domRestrict (θ y.1).1
  have hg : Function.Injective g := fun w w' hw ↦ by
    refine Subtype.ext (sub_eq_zero.1 (h.2.2 _ ((θ y.1).1.sub_mem w.2 w'.2) ?_))
    rw [map_sub]
    exact sub_eq_zero.2 (finiteCoordinates_injective N hw)
  have hr : LinearMap.range g = W.map (finiteCoordinates N) := by
    rw [LinearMap.range_domRestrict, Submodule.map_comp, h.2.1]
  exact ⟨(LinearEquiv.ofInjective g hg).trans (LinearEquiv.ofEq _ _ hr), fun m ↦
    congrArg (fun v ↦ ⇑(finiteCoordinates N v)) (h.1 m).symm⟩

/-- The tangent space of a value has dimension `d` in `ℝ^∞` too. -/
theorem rank_map_finiteCoordinates (h : IsThetaValue θ W y) :
    Module.rank ℝ (W.map (finiteCoordinates N)) = d := by
  rw [← Module.finrank_eq_rank, ← (W.equivMapOfInjective _
    (finiteCoordinates_injective N)).finrank_eq, h.finrank_eq]

/-- The point of the space of frames given by a value of a `θ`-structure. -/
def valueFrame (h : IsThetaValue θ W y) : FrameSpace θ :=
  ⟨(y.1, ⟨W.map (finiteCoordinates N), rank_map_finiteCoordinates h⟩,
    fun m ↦ ⇑(finiteCoordinates N (y.2 m))), exists_equiv_of_isThetaValue h⟩

/-- The tangent space of a value is spanned by its columns. -/
theorem span_range_eq_of_isThetaValue (h : IsThetaValue θ W y) :
    Submodule.span ℝ (range y.2) = W := by
  rw [← h.2.1, ← span_projColumn, Submodule.map_span, ← range_comp]
  exact congrArg (fun f ↦ Submodule.span ℝ (range f)) (funext fun m ↦ (h.1 m).symm)

variable {Z : Type*} [TopologicalSpace Z] {w : Z → Submodule ℝ (EuclideanSpace ℝ (Fin N))}
  {x : Z → X × (ℕ → EuclideanSpace ℝ (Fin N))}

/-- **Values as frames.** The point of the space of frames depends continuously on the value. -/
theorem continuous_valueFrame (hx : Continuous x) (h : ∀ z, IsThetaValue θ (w z) (x z)) :
    Continuous fun z ↦ valueFrame (h z) := by
  have hc : ∀ m, Continuous fun z ↦ (x z).2 m := fun m ↦
    (continuous_apply m).comp (continuous_snd.comp hx)
  have hf : ∀ m n, Continuous fun z ↦ finiteCoordinates N ((x z).2 m) n := fun m n ↦ by
    simp only [finiteCoordinates_apply]
    split
    · exact (PiLp.continuous_apply 2 _ _).comp (hc m)
    · exact continuous_const
  refine Continuous.subtype_mk ((continuous_fst.comp hx).prodMk (Continuous.prodMk ?_
    (continuous_pi fun m ↦ continuous_pi fun n ↦ hf m n))) _
  refine Checks.TangentialTypes.continuous_of_frames fun z₀ ↦ ?_
  obtain ⟨κ, a, -, hspan, hli⟩ := exists_linearIndependent' ℝ (x z₀).2
  rw [span_range_eq_of_isThetaValue (h z₀)] at hspan
  have := hli.finite
  have := Fintype.ofFinite κ
  let e : Fin d ≃ κ := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, ← finrank_span_eq_card hli, hspan, (h z₀).finrank_eq])
  have hopen := (isOpen_setOfPred_linearIndependent (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin N))
    (ι := Fin d)).preimage (continuous_pi fun i ↦ hc (a (e i)))
  refine ⟨N, _, fun z i ↦ finiteCoordinates N ((x z).2 (a (e i))), hopen, hli.comp e e.injective,
    fun i n ↦ (hf _ n).continuousOn, fun z _ i n hn ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [finiteCoordinates_apply, dif_neg (not_lt.2 hn)]
  · exact LinearIndependent.map' hz _ (LinearMap.ker_eq_bot.2 (finiteCoordinates_injective N))
  · have hz : LinearIndependent ℝ fun i ↦ (x z).2 (a (e i)) := hz
    have hw : Submodule.span ℝ (range fun i ↦ (x z).2 (a (e i))) = w z :=
      Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 (range_subset_iff.2 fun i ↦
        (h z).mem _)) (by rw [finrank_span_eq_card hz, Fintype.card_fin, (h z).finrank_eq])
    show (w z).map (finiteCoordinates N) = _
    rw [← hw, Submodule.map_span, ← range_comp]
    rfl

/-- The value of a point of the space of frames gives back this point. -/
theorem valueFrame_frameValue {y : FrameSpace θ}
    (hy : y.1.2.1.1 ≤ LinearMap.range (finiteCoordinates N))
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin N))} {w : (kind θ N).Value} (hw : w = frameValue θ N y)
    (h : IsThetaValue θ W w) : valueFrame h = y := by
  subst hw
  refine Subtype.ext (Prod.ext rfl (Prod.ext
    (Subtype.ext ((isThetaValue_frameValue_iff θ hy).1 h).symm) (funext fun m ↦ ?_)))
  obtain ⟨L, hL⟩ := y.2
  show ⇑(finiteCoordinates N (truncate N (y.1.2.2 m))) = y.1.2.2 m
  rw [hL m, finiteCoordinates_truncate (hy (L _).2)]

/-! ### Families -/

variable {T : Type*} [TopologicalSpace T] {v : T → Member (kind θ N)}
  (hv : Submanifolds.IsFamily (kind θ N) d univ v)

/-- The point of the space of frames at a point of a family. -/
def familyFrame (p : familyGraph v) : FrameSpace θ :=
  valueFrame (hv.isAdmissible p)

/-- It depends continuously on the point. -/
theorem continuous_familyFrame : Continuous (familyFrame hv) :=
  continuous_valueFrame hv.continuous_value hv.isAdmissible

/-- Equal values give equal points. -/
theorem familyFrame_congr {p q : familyGraph v} (h : v p.1.2 p.1.1 = v q.1.2 q.1.1) :
    familyFrame hv p = familyFrame hv q := by
  have key : ∀ {V W : Submodule ℝ (EuclideanSpace ℝ (Fin N))}
      {y z : X × (ℕ → EuclideanSpace ℝ (Fin N))} (hy : IsThetaValue θ V y)
      (hz : IsThetaValue θ W z), y = z → valueFrame hy = valueFrame hz := by
    rintro V W y _ hy hz rfl
    obtain rfl := (span_range_eq_of_isThetaValue hy).symm.trans (span_range_eq_of_isThetaValue hz)
    rfl
  exact key _ _ (fieldValue_congr h)

/-- Its plane is the tangent space. -/
theorem familyFrame_plane (p : familyGraph v) : (familyFrame hv p).1.2.1.1 =
    (tangentSpan (carrier (v p.1.2)) p.1.1).map (finiteCoordinates N) :=
  rfl

/-- The graph of a member consists of its points with these points of the space of frames. -/
theorem mem_memberGraph_iff {s : T} {z : (ℕ →₀ ℝ) × FrameSpace θ} :
    z ∈ memberGraph θ (v s) ↔ ∃ (e : EuclideanSpace ℝ (Fin N)) (h : (e, s) ∈ familyGraph v),
      z = (finiteCoordinates N e, familyFrame hv ⟨(e, s), h⟩) := by
  constructor
  · rintro ⟨e, y, hy, he, h₁, h₂, h₃⟩
    have hm : (e, s) ∈ familyGraph v := by
      show (v s e).isSome = true
      rw [hy]
      rfl
    obtain rfl : y = fieldValue v ⟨(e, s), hm⟩ :=
      Option.some_injective _ (hy.symm.trans (some_fieldValue v ⟨(e, s), hm⟩).symm)
    exact ⟨e, hm, Prod.ext he (Subtype.ext (Prod.ext h₁ (Prod.ext (Subtype.ext h₂) (funext h₃))))⟩
  · rintro ⟨e, h, rfl⟩
    exact ⟨e, fieldValue v ⟨(e, s), h⟩, (some_fieldValue v ⟨(e, s), h⟩).symm, rfl, rfl, rfl,
      fun _ ↦ rfl⟩

/-! ### Families of long manifolds -/

variable {T : Type} [TopologicalSpace T]

/-- The confined families are families of long manifolds over the space of frames. -/
theorem isLongFamily_familyFrame {v : T → Member (kind θ (N + 1))}
    (hv : (confinedClass (kind θ (N + 1)) d 1).IsMember v) :
    IsLongFamily (frames θ) (familyGraph v) (familyFrame hv.1) where
  isFibrewiseSubmanifold := hv.1.isSubmanifold
  isClosed := isClosed_of_closure_subset fun p hp ↦ hv.1.isClosed p hp trivial
  exists_bound s₀ r := by
    obtain ⟨C, hC⟩ := hv.2 s₀ r
    refine ⟨C, hC.mono fun s hs e he h₀ i ↦ hs e he (fun j hj ↦ ?_) i.succ (by simp)⟩
    obtain rfl : j = 0 := Fin.ext (Nat.lt_one_iff.1 hj)
    exact h₀
  continuous := continuous_familyFrame hv.1
  plane_eq := familyFrame_plane hv.1

/-- Where a member is invariant under translations in time so are its points in the space of
frames. -/
theorem isInvariantAt_familyFrame {v : T → Member (kind θ (N + 1))}
    (hv : Submanifolds.IsFamily (kind θ (N + 1)) d univ v) {s : T} {c ε : ℝ}
    (hc : ∀ (e : EuclideanSpace ℝ (Fin (N + 1))) x, |e 0 - c| < ε → |e 0 + x - c| < ε →
      v s (e + EuclideanSpace.single 0 x) = v s e) : IsInvariantAt (familyFrame hv) ε s c :=
  fun e x h₁ h₂ ↦ ⟨mem_familyGraph_congr (hc e x h₁ h₂), fun _ _ ↦
    familyFrame_congr hv (hc e x h₁ h₂)⟩

end CobordismProgram.Topological
