import Canon.CobordismLow.Structured.Proofs.Coproduct.Colour
import Canon.CobordismProgram.Wall.Proofs.Continuous.Comparison
import Canon.CobordismProgram.Wall.Proofs.OffWall.Shift
import Canon.Lemmas.CobordismProgram.DomainWall.Sides
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.SegalMapPaths

/-!
# The objects of the bordisms with a domain wall

An object has no point on the wall, as the wall is crossed keeping all times. So it is the union
of a negative and a positive part. A part on one side is moved, along the straight path that
shifts the coordinates of `ℝ^∞` by one and puts a constant of the same sign in front, to a framed
object put on that side of the wall.

## Main definitions

* `CobordismProgram.Wall.pushSide c u σ`: a family moved along the straight path
  (`OffWall.shiftMove`).

## Main results

* `CobordismProgram.Wall.fst_ne_zero_of_object`: objects have no point on the wall.
* `CobordismProgram.Wall.exists_π₀_mk_eq_sideInclusion`: a part on one side is a framed object
  put on that side, up to a path.
* `CobordismProgram.Wall.exists_split`: an object is the union of its parts on the two sides.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherBord
open CobordismLow (Opens.fieldBord)
open CobordismGeneral.Assembly (framesIso)
open CobordismProgram.Excision (sideSub IsAdmissible)

noncomputable section

namespace CobordismProgram.Wall

variable {n m l : ℕ} {a b : SimplexCategory}

/-- Continuous families of objects with frames as fields. -/
abbrev ObjectFamily (n m : ℕ) (a : SimplexCategory) : Type :=
  StructuredFamily (fieldStructure (frameType (n + 1) (n + 1))) m (fun _ : Fin (n + 1) ↦ 0) a

/-- Without points on the wall the side condition of the wall holds. -/
theorem isAdmissible_of_ne_zero {σ : ObjectFamily n m a}
    (h : ∀ p ∈ σ.family.total, p.1.1 0 ≠ 0) : IsAdmissible (wallSide n) σ :=
  ⟨fun p h0 ↦ absurd h0 (h p.1 p.2), fun _ _ p _ h0 ↦ absurd h0 (h p.1 p.2)⟩

/-- **Objects have no point on the wall.** -/
theorem fst_ne_zero_of_object {σ : ObjectFamily n m a} (h : IsAdmissible (wallSide n) σ)
    {p : Point (n + 1) a.len} (hp : p ∈ σ.family.total) : p.1.1 0 ≠ 0 := by
  intro h0
  obtain ⟨β, hβ⟩ := mem_iUnion.1 hp
  have hbox := (σ.family.isBordismFamily β).mem_box p hβ 0
  obtain ⟨hd, hfin⟩ := σ.family.finrank_verticalTangent_total hp
  let T := verticalTangent σ.family.total p
  let ψ : T →ₗ[ℝ] ℝ × (Fin (n + 1) → ℝ) :=
    { toFun := fun v ↦ (v.1.1 0, v.1.2)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hψ : Function.Surjective ψ := fun ⟨c, w⟩ ↦ by
    obtain ⟨v, hv, hv0, hvt⟩ := h.2 0 0 ⟨p, hp⟩ ⟨hbox.1.le, hbox.2.le⟩ h0 c w
    exact ⟨⟨v, hv⟩, Prod.ext hv0 (funext fun i ↦ hvt i (Fin.zero_le i))⟩
  have := LinearMap.finrank_le_finrank_of_injective (f := ψ.dualMap)
    (LinearMap.dualMap_injective_of_surjective hψ)
  simp only [Subspace.dual_finrank_eq, Module.finrank_prod, Module.finrank_self,
    Module.finrank_fin_fun, T, hd] at this
  omega

/-- A family moved along the straight path. -/
def pushSide (c : ℝ) (u : C(TopologicalSimplex a.len, unitInterval)) (σ : ObjectFamily n m a) :
    ObjectFamily n m a :=
  σ.move (OffWall.shiftMove c u) σ.family.intervals (OffWall.mapsGrid_shiftMove c u _)

/-- Moving along the path is natural in the simplex. -/
theorem pushSide_reindex (c : ℝ) (u : C(TopologicalSimplex b.len, unitInterval))
    (σ : ObjectFamily n m b) (f : a ⟶ b) :
    pushSide c (u.comp (TopologicalSimplex.map f)) (σ.reindex some (fun _ ↦ OrderHom.id) f) =
      (pushSide c u σ).reindex some (fun _ ↦ OrderHom.id) f :=
  StructuredFamily.move_reindex σ _ _ (OffWall.mapsGrid_shiftMove c u _) _ f _ _ _ rfl (fun _ ↦ rfl)
    (fun _ ↦ rfl) fun _ _ _ ↦ rfl

/-- At time zero nothing moves. -/
theorem pushSide_zero (c : ℝ) {u : C(TopologicalSimplex a.len, unitInterval)}
    (hu : ∀ s, (u s : ℝ) = 0) (σ : ObjectFamily n m a) : pushSide c u σ = σ :=
  StructuredFamily.move_eq_self rfl (fun s ↦ Subtype.ext (hu s))
    (fun s ↦ by simp [OffWall.shiftMove, hu]) fun _ _ _ ↦ rfl

/-- The moved points keep the sign of the constant. -/
theorem mul_fst_pos_pushSide {c : ℝ} (hc : c ≠ 0)
    (u : C(TopologicalSimplex a.len, unitInterval)) {σ : ObjectFamily n m a}
    (h : ∀ p ∈ σ.family.total, (u p.2 : ℝ) = 1 ∨ 0 < c * p.1.1 0) :
    ∀ p ∈ (pushSide c u σ).family.total, 0 < c * p.1.1 0 := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := (σ.family.total_move _ _ (OffWall.mapsGrid_shiftMove c u _) ▸ hp :)
  show 0 < c * ((1 - (u q.2 : ℝ)) * q.1.1 0 + c * u q.2)
  have h0 := (u q.2).2.1
  have h1 := (u q.2).2.2
  rcases h q hq with h | h
  · rw [h]
    nlinarith [mul_self_pos.2 hc]
  · rcases h1.lt_or_eq with h2 | h2
    · nlinarith [mul_pos h (sub_pos.2 h2), mul_self_nonneg c]
    · rw [h2]
      nlinarith [mul_self_pos.2 hc]

/-- The index of the objects of tuples of `m` bordisms. -/
abbrev objectIdx (n m : ℕ) : CobordismLow.Powers.Index (n + 1) :=
  ((m : HigherCat.SegalGamma), op (HigherCat.zeroIndex (n + 1)))

variable (n m) in
/-- The objects, moved to the side of `c`, as a map. -/
def pushSideMap (c : ℝ) (hc : c ≠ 0) :
    (Opens.fieldBord (frameType (n + 1) (n + 1))).obj (objectIdx n m) ⟶
      (sideSub (wallSide n)).toDiagram.obj (objectIdx n m) where
  app _ := ↾fun σ ↦ ⟨pushSide c (.const _ 1) σ, isAdmissible_of_ne_zero fun p hp ↦
    right_ne_zero_of_mul
      (mul_fst_pos_pushSide hc _ (fun _ _ ↦ .inl rfl) p hp).ne'⟩
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun σ ↦
    Subtype.ext (pushSide_reindex c (.const _ 1) σ f.unop)

/-- An object on one side is joined to itself moved to that side. -/
theorem π₀_mk_eq_pushSideMap {c : ℝ} (hc : c ≠ 0)
    (v : ((sideSub (wallSide n)).toDiagram.obj (objectIdx n m)) _⦋0⦌)
    (h : ∀ p ∈ (v.1 : ObjectFamily n m ⦋0⦌).family.total, 0 < c * p.1.1 0) :
    SSet.π₀.mk v = SSet.π₀.mk ((pushSideMap n m c hc).app (op ⦋0⦌) v.1) := by
  let f : ⦋1⦌ ⟶ ⦋0⦌ := SimplexCategory.const _ _ 0
  let σ : ObjectFamily n m ⦋0⦌ := v.1
  let u : C(TopologicalSimplex 1, unitInterval) :=
    edgeParam (L := op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
  let e := pushSide c u (σ.reindex some (fun _ ↦ OrderHom.id) f)
  have he : IsAdmissible (wallSide n) e := isAdmissible_of_ne_zero fun p hp ↦
    right_ne_zero_of_mul (mul_fst_pos_pushSide hc u (fun q hq ↦ .inr
      (h (q.1, TopologicalSimplex.map f q.2)
        (σ.family.isOpenPullback_reindex some (fun _ ↦ OrderHom.id) f q hq).1)) p hp).ne'
  have hface : ∀ j : Fin 2,
      e.reindex some (fun _ ↦ OrderHom.id) (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) =
        pushSide c (edgeParam (L := op ⦋0⦌)
          (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ j))) σ := fun j ↦ by
    refine (pushSide_reindex c u _ _).symm.trans (congrArg₂ (pushSide c) ?_ ?_)
    · exact (edgeParam_map (L := op ⦋1⦌) (L' := op ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))).symm.trans rfl
    · rw [StructuredFamily.reindex_reindex, Subsingleton.elim (_ ≫ f) (𝟙 _)]
      exact σ.reindex_id
  refine SSet.π₀.sound (SSet.Edge.mk (⟨e, he⟩ :
    ((sideSub (wallSide n)).toDiagram.obj (objectIdx n m)) _⦋1⦌) (Subtype.ext ?_) (Subtype.ext ?_))
  · refine Eq.trans ?_ ((hface 0).trans (pushSide_zero c (fun s ↦ ?_) σ))
    · exact congrArg (e.reindex some (fun _ ↦ OrderHom.id))
        (show SimplexCategory.δ 1 = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 by decide)
    · exact (edgeParam_const (L := op ⦋0⦌) 0 s).trans Nat.cast_zero
  · refine Eq.trans ?_ ((hface 1).trans (congrArg (pushSide c · σ) (ContinuousMap.ext fun s ↦ ?_)))
    · exact congrArg (e.reindex some (fun _ ↦ OrderHom.id))
        (show SimplexCategory.δ 0 = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 by decide)
    · exact Subtype.ext ((edgeParam_const (L := op ⦋0⦌) 1 s).trans (by simp))

/-- A framed tuple put on the side of `c` is the tuple moved to that side. -/
theorem toWallSide_sideTuple {c : ℝ} (hc : c ≠ 0)
    (q : StableStrTuple (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) (n + 1) m
      (fun _ ↦ 0) 0) :
    ((toWallSide n).app (objectIdx n m)).app (op ⦋0⦌) (sideTuple c hc q) =
      (pushSideMap n m c hc).app (op ⦋0⦌)
        (⟨(FramedTuple.toOfDim (a := ⦋0⦌) q).family,
          Framing.toTangentField (FramedTuple.toOfDim (a := ⦋0⦌) q).str⟩ :
            ObjectFamily n m ⦋0⦌) := by
  let σ : ObjectFamily n m ⦋0⦌ := ⟨(FramedTuple.toOfDim (a := ⦋0⦌) q).family,
    Framing.toTangentField (FramedTuple.toOfDim (a := ⦋0⦌) q).str⟩
  let x : FramedTuple (n + 1) m (fun _ ↦ 0) 0 := q.shift c
  have hpt : ∀ z : Point (n + 1) 0, FramedTuple.pointInf
      (((OffWall.shiftMove (n := n + 1) c (a := ⦋0⦌) (.const _ 1)).apply z).1, stdIncl 0 z.2) =
      ((shiftInf c z.1.1, (z.1.2, stdIncl 0 z.2)) : TotalInf (n + 1) 0) := fun z ↦ by
    refine Prod.ext (funext fun j ↦ ?_) rfl
    cases j <;> simp [AmbientMove.apply, OffWall.shiftMove, shiftMix, shiftInf]
  refine Subtype.ext ((CobordismLow.Coproduct.Colouring.eq_of_mem_iff
    (σ := (⟨(FramedTuple.toOfDim (a := ⦋0⦌) x).family,
      Framing.toTangentField (FramedTuple.toOfDim (a := ⦋0⦌) x).str⟩ : ObjectFamily n m ⦋0⦌))
    (τ := pushSide c (.const _ 1) σ) rfl (fun β p ↦ ?_) fun p hp hp' ↦ ?_) :)
  · show FramedTuple.pointInf (p.1, stdIncl 0 p.2) ∈ GraphInf.support _ _ (x.1.2 β) ↔ _
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, hzp⟩
      refine ⟨((z.1.1.1, z.1.1.2.1), p.2), ⟨z, hz, ?_⟩, ?_⟩
      · exact Prod.ext rfl (Prod.ext rfl (congrArg (fun y : TotalInf (n + 1) 0 ↦ y.2.2) hzp :))
      · refine Prod.ext ?_ rfl
        have h₁ := congrArg Prod.fst (hpt ((z.1.1.1, z.1.1.2.1), p.2))
        exact Prod.ext (h₁.trans (congrArg Prod.fst hzp :))
          (congrArg (fun y : TotalInf (n + 1) 0 ↦ y.2.1) hzp :)
    · rintro ⟨w, ⟨z, hz, hzw⟩, rfl⟩
      refine ⟨GraphInf.shift c z, ⟨z, hz, rfl⟩, Eq.trans ?_ (hpt w).symm⟩
      show ((shiftInf c z.1.1.1, z.1.1.2) : TotalInf (n + 1) 0) = _
      rw [show z.1.1 = FramedTuple.pointInf (w.1, stdIncl 0 w.2) from hzw]
  · obtain ⟨w, hw, rfl⟩ := (σ.family.total_move _ _ (OffWall.mapsGrid_shiftMove c _ _) ▸ hp' :)
    refine Eq.trans ?_ (StructuredFamily.value_move σ (OffWall.shiftMove c (.const _ 1))
      σ.family.intervals (OffWall.mapsGrid_shiftMove c _ _) w hw hp').symm
    funext j
    have hmem := FramedParamFamily.mem_total_of_mem_pull (g := stdIncl 0) hw
    obtain ⟨γ, hγ⟩ := (FramedTuple.existsUnique_vector q hmem j).exists.choose_spec
    refine FramedTuple.vec_eq_of_mem x
      ⟨_, FramedParamFamily.mem_total_of_mem_pull (g := stdIncl 0) hp⟩ (β := γ)
      ⟨_, hγ, Prod.ext (Prod.ext (hpt w).symm (Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)))
        rfl⟩
    · cases i <;>
        simp [AmbientMove.tangentMap, OffWall.shiftMove, shiftMix, shiftInf, GraphInf.shift,
          frameType]
      all_goals rfl
    · simp [AmbientMove.tangentMap, OffWall.shiftMove, GraphInf.shift, frameType]
      rfl

/-- **A part on one side is a framed object put on that side.** -/
theorem exists_π₀_mk_eq_sideInclusion {c : ℝ} (hc : c ≠ 0)
    (y : (((PBordFrWallGamma n (n + 1)).obj (1 : ℕ)).obj
      (op (HigherCat.zeroIndex (n + 1)))) _⦋0⦌)
    (v : ((sideSub (wallSide n)).toDiagram.obj (objectIdx n 1)) _⦋0⦌)
    (hy : SSet.π₀.mk (((toWallSide n).app (objectIdx n 1)).app (op ⦋0⦌) y) = SSet.π₀.mk v)
    (h : ∀ p ∈ (v.1 : ObjectFamily n 1 ⦋0⦌).family.total, 0 < c * p.1.1 0) :
    ∃ q, SSet.π₀.mk y = SSet.π₀.mk
      ((((PBordFrWallGamma.sideInclusion n (n + 1) c hc).app (1 : ℕ)).app
        (op (HigherCat.zeroIndex (n + 1)))).app (op ⦋0⦌) q) := by
  let φ := (((HigherBord.framedComparison (n + 1)).app (1 : ℕ)).app
    (op (HigherCat.zeroIndex (n + 1)))) ≫ (framesIso (n + 1)).hom.app (objectIdx n 1)
  obtain ⟨q, hq⟩ := ((isWeakEquivalence_framedComparison_app (n + 1) (1 : ℕ)
    (op (HigherCat.zeroIndex (n + 1)))).comp ((HigherCat.Bridge.isWeakEquivalence_iff _).1
      (Canon.IsWeakEquivalence.of_isIso ((framesIso (n + 1)).hom.app (objectIdx n 1))))
      ).bijective_mapπ₀.2 (SSet.π₀.mk v.1)
  obtain ⟨q, rfl⟩ := q.mk_surjective
  refine ⟨q, (isWeakEquivalence_toWallSide_app n (objectIdx n 1)).bijective_mapπ₀.1 ?_⟩
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  refine hy.trans ((π₀_mk_eq_pushSideMap hc v h).trans ?_)
  have e := congrArg (SSet.mapπ₀ (pushSideMap n 1 c hc)) hq.symm
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, SSet.mapπ₀_mk] at e
  exact e.trans (congrArg SSet.π₀.mk (toWallSide_sideTuple hc q).symm)

/-- The label of a side: `1` for the positive and `0` for the negative one. -/
def sideLabel (p : Point (n + 1) a.len) : Fin 2 := if 0 < p.1.1 0 then 1 else 0

/-- The sign of a label. -/
def sideSign (t : Fin 2) : ℝ := if t = 1 then 1 else -1

/-- The sign of a label is not zero. -/
theorem sideSign_ne_zero (t : Fin 2) : sideSign t ≠ 0 := by
  fin_cases t <;> simp [sideSign]

/-- Off the wall the label is locally constant. -/
theorem isLocallyConstant_sideLabel {σ : ObjectFamily n m a}
    (h : ∀ p ∈ σ.family.total, p.1.1 0 ≠ 0) :
    IsLocallyConstant fun p : σ.family.total ↦ sideLabel p.1 := by
  have hc : Continuous fun p : σ.family.total ↦ p.1.1.1 0 := by fun_prop
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun p ↦ ?_
  rcases (h p.1 p.2).lt_or_gt with hp | hp
  · filter_upwards [(isOpen_lt hc continuous_const).mem_nhds hp] with q hq
    simp [sideLabel, not_lt.2 hp.le, not_lt.2 (le_of_lt hq)]
  · filter_upwards [(isOpen_lt continuous_const hc).mem_nhds hp] with q hq
    simp [sideLabel, hp, show 0 < q.1.1.1 0 from hq]

/-- The fold of the two sides. -/
def foldSides : Canon.SegalGamma.mk 2 ⟶ Canon.SegalGamma.mk 1 := ⟨fun _ ↦ some 0⟩

/-- **An object is the union of its parts on the two sides.** -/
theorem exists_split (v : ((sideSub (wallSide n)).toDiagram.obj (objectIdx n 1)) _⦋0⦌) :
    ∃ w : ((sideSub (wallSide n)).toDiagram.obj (objectIdx n 2)) _⦋0⦌,
      StructuredFamily.reindex (w.1 : ObjectFamily n 2 ⦋0⦌) foldSides.toFun
          (fun _ ↦ OrderHom.id) (𝟙 _) = (v.1 : ObjectFamily n 1 ⦋0⦌) ∧
      ∀ β, ∀ p ∈ (StructuredFamily.reindex (w.1 : ObjectFamily n 2 ⦋0⦌)
          (Canon.SegalGamma.proj 2 β).toFun (fun _ ↦ OrderHom.id) (𝟙 _)).family.total,
        0 < sideSign β * p.1.1 0 := by
  let σ : ObjectFamily n 1 ⦋0⦌ := v.1
  have hne : ∀ p ∈ σ.family.total, p.1.1 0 ≠ 0 := fun p hp ↦ fst_ne_zero_of_object v.2 hp
  have hc := isLocallyConstant_sideLabel hne
  let τ : ObjectFamily n 2 ⦋0⦌ :=
    ⟨CobordismLow.Opens.relabelFamily σ.family _ (fun _ t ↦ some t) hc,
      (fieldStructure (frameType (n + 1) (n + 1))).pull
        (CobordismLow.Opens.isOpenPullback_relabelFamily hc) σ.str⟩
  have hτ : IsAdmissible (wallSide n) τ := isAdmissible_of_ne_zero fun p hp ↦
    hne p (CobordismLow.Opens.mem_total_of_mem_relabelFamily hc hp)
  refine ⟨⟨τ, hτ⟩, CobordismLow.Coproduct.Colouring.eq_of_mem_iff
    (σ := τ.reindex foldSides.toFun (fun _ ↦ OrderHom.id) (𝟙 ⦋0⦌)) (τ := σ)
    σ.family.intervals.reindex_id (fun β p ↦ ?_) (fun p hp hp' ↦ ?_), fun β p hp ↦ ?_⟩
  · obtain rfl := Subsingleton.elim β (0 : Fin 1)
    constructor
    · rintro ⟨-, j, -, β', hβ', -⟩
      obtain rfl := Subsingleton.elim β' (0 : Fin 1)
      simpa using hβ'
    · intro hp
      refine ⟨?_, sideLabel p, rfl, 0, by simpa using hp, ?_⟩
      · exact σ.family.intervals.reindex_id.symm ▸ (σ.family.isBordismFamily 0).mem_box p hp
      · simp
  · refine congrArg (σ.str : TangentField _ σ.family.total).value (Subtype.ext ?_)
    show (p.1, TopologicalSimplex.map (𝟙 ⦋0⦌) (TopologicalSimplex.map (𝟙 ⦋0⦌) p.2)) = p
    simp
  · obtain ⟨γ, hγ⟩ := mem_iUnion.1 hp
    obtain ⟨-, j, hj, β', hβ', hl⟩ := hγ
    obtain rfl : j = β := by
      by_contra hne'
      simp [Canon.SegalGamma.proj] at hj
      exact hne' hj.1
    simp only [TopologicalSimplex.map_id] at hβ' hl
    obtain rfl : sideLabel p = j := Option.some_injective _ hl
    rcases (hne p (σ.family.mem_total_of_mem_part hβ')).lt_or_gt with h | h <;>
      simp [sideSign, sideLabel, not_lt.2 h.le, h]

end CobordismProgram.Wall
