import Canon.Bridge.Proofs.HigherBord.Smoothing.FramedIntervals
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.TangentFields

/-!
# Members of families of bordisms with fields

A member with a field of some kind is a member with a value at each of its points.  Families of
these are the families of members whose values are admissible for the tangent spaces and vary
continuously over the total space.  They pull back, glue along finite closed covers, and follow
shrinkings and affine changes of time.

## Main definitions

* `CobordismLow.FieldMember D m k`: members with values.
* `CobordismLow.IsFieldMemberFamily`: their families.
* `CobordismLow.FieldMember.affineTime`: an affine change of time.
-/

open Set Filter Canon.Bordism HigherBord
open scoped Topology

namespace CobordismLow

variable {n m : ℕ} {k : Fin n → ℕ} {D : FieldType n} {P P' : Type} [TopologicalSpace P]
  [TopologicalSpace P']

/-- A member with a value at its points: no value is recorded elsewhere. -/
@[ext]
structure FieldMember (D : FieldType n) (m : ℕ) (k : Fin n → ℕ) where
  /-- The member. -/
  base : FamilyMember n m k
  /-- The values. -/
  value : Canon.Bordism.Ambient n → Option D.Value

/-- The total space of a family of members. -/
abbrev totalSet (v : P → FamilyMember n m k) : Set (Canon.Bordism.Ambient n × P) :=
  {p | p.1 ∈ (v p.2).union}

/-- Members with values form a family when the members do, there are values exactly on them, and
these vary continuously and are admissible for the tangent spaces. -/
structure IsFieldMemberFamily (v : P → FieldMember D m k) : Prop where
  isMemberFamily : IsMemberFamily n fun s ↦ (v s).base
  value_eq_none : ∀ s e, e ∉ (v s).base.union → (v s).value e = none
  exists_value : ∃ w : totalSet (fun s ↦ (v s).base) → D.Value, Continuous w ∧ ∀ p,
    (v p.1.2).value p.1.1 = some (w p) ∧
      D.IsAdmissible (Submodule.span ℝ (tangentConeAt ℝ (v p.1.2).base.union p.1.1)) (w p)

open Classical in
/-- The member function of a family of members with a function on its total space. -/
noncomputable def withValue (v : P → FamilyMember n m k) (w : totalSet v → D.Value) (s : P) :
    FieldMember D m k :=
  ⟨v s, fun e ↦ if h : e ∈ (v s).union then some (w ⟨(e, s), h⟩) else none⟩

/-- A family of members with continuous admissible values is a family of members with values. -/
theorem isFieldMemberFamily_withValue {v : P → FamilyMember n m k} (hv : IsMemberFamily n v)
    {w : totalSet v → D.Value} (hw : Continuous w)
    (hadm : ∀ p, D.IsAdmissible (Submodule.span ℝ (tangentConeAt ℝ (v p.1.2).union p.1.1)) (w p)) :
    IsFieldMemberFamily (withValue v w) where
  isMemberFamily := hv
  value_eq_none _ _ h := dif_neg h
  exists_value := ⟨w, hw, fun p ↦ ⟨dif_pos p.2, hadm p⟩⟩

/-- Families of members with values pull back along continuous maps. -/
theorem IsFieldMemberFamily.comp {v : P → FieldMember D m k} (hv : IsFieldMemberFamily v)
    (φ : C(P', P)) : IsFieldMemberFamily (v ∘ φ) where
  isMemberFamily := hv.isMemberFamily.comp φ
  value_eq_none s := hv.value_eq_none (φ s)
  exists_value := by
    obtain ⟨w, hw, hwv⟩ := hv.exists_value
    exact ⟨fun p ↦ w ⟨(p.1.1, φ p.1.2), p.2⟩,
      hw.comp (((continuous_fst.comp continuous_subtype_val).prodMk
      (φ.continuous.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _),
      fun p ↦ hwv ⟨(p.1.1, φ p.1.2), p.2⟩⟩

/-- Being a family of members with values is local for finite closed covers. -/
theorem IsFieldMemberFamily.of_closedCover {ι : Type} [Finite ι] {v : P → FieldMember D m k}
    (C : ι → Set P) (hC : ∀ j, IsClosed (C j)) (hcov : ∀ x, ∃ j, x ∈ C j)
    (hv : ∀ j, IsFieldMemberFamily fun x : C j ↦ v x) : IsFieldMemberFamily v where
  isMemberFamily := IsMemberFamily.of_closedCover C hC hcov fun j ↦ (hv j).isMemberFamily
  value_eq_none s := by
    obtain ⟨j, hj⟩ := hcov s
    exact (hv j).value_eq_none ⟨s, hj⟩
  exists_value := by
    choose w hw hwv using fun j ↦ (hv j).exists_value
    choose sel hsel using hcov
    refine ⟨fun p ↦ w (sel p.1.2) ⟨(p.1.1, ⟨p.1.2, hsel _⟩), p.2⟩, ?_, fun p ↦
      hwv (sel p.1.2) ⟨(p.1.1, ⟨p.1.2, hsel _⟩), p.2⟩⟩
    refine (locallyFinite_of_finite fun j ↦
      {p : totalSet (fun s ↦ (v s).base) | p.1.2 ∈ C j}).continuous
      (iUnion_eq_univ_iff.2 fun p ↦ ⟨sel p.1.2, hsel p.1.2⟩)
      (fun j ↦ (hC j).preimage (continuous_snd.comp continuous_subtype_val))
      fun j ↦ continuousOn_iff_continuous_domRestrict.2 ?_
    let i : {p : totalSet (fun s ↦ (v s).base) | p.1.2 ∈ C j} →
        totalSet (fun x : C j ↦ (v x).base) := fun x ↦ ⟨(x.1.1.1, ⟨x.1.1.2, x.2⟩), x.1.2⟩
    have hi : Continuous i := ((continuous_fst.comp
      (continuous_subtype_val.comp continuous_subtype_val)).prodMk ((continuous_snd.comp
        (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _)).subtype_mk _
    exact ((hw j).comp hi).congr fun x ↦ Option.some_injective _
      ((hwv j (i x)).1.symm.trans (hwv (sel x.1.1.2) ⟨(x.1.1.1, ⟨x.1.1.2, hsel _⟩), x.1.2⟩).1)

/-- A change of the intervals alone keeps families of members with values. -/
theorem IsFieldMemberFamily.congr_part {v : P → FieldMember D m k} (hv : IsFieldMemberFamily v)
    {b : P → FamilyMember n m k} (hb : IsMemberFamily n b)
    (hpart : ∀ s, (b s).part = (v s).base.part) :
    IsFieldMemberFamily fun s ↦ (⟨b s, (v s).value⟩ : FieldMember D m k) := by
  have hu : ∀ s, (b s).union = (v s).base.union := fun s ↦ by
    simp only [FamilyMember.union, hpart]
  obtain ⟨w, hw, hwv⟩ := hv.exists_value
  refine ⟨hb, fun s e he ↦ hv.value_eq_none s e (hu s ▸ he),
    ⟨fun p ↦ w ⟨p.1, (hu p.1.2).subset p.2⟩, hw.comp (continuous_subtype_val.subtype_mk _),
      fun p ↦ ?_⟩⟩
  show _ ∧ D.IsAdmissible (Submodule.span ℝ (tangentConeAt ℝ (b p.1.2).union p.1.1)) _
  rw [hu p.1.2]
  exact hwv ⟨p.1, (hu p.1.2).subset p.2⟩

/-- A member with values, with its intervals shrunk. -/
noncomputable def FieldMember.shrink (θ : ℝ) (μ : FieldMember D m k) : FieldMember D m k :=
  ⟨μ.base.shrink θ, μ.value⟩

/-- Shrinking keeps families of members with values. -/
theorem IsFieldMemberFamily.shrink {v : P → FieldMember D m k} (hv : IsFieldMemberFamily v)
    (θ : C(P, ℝ)) : IsFieldMemberFamily fun s ↦ (v s).shrink (θ s) :=
  hv.congr_part (hv.isMemberFamily.shrink θ) fun _ ↦ rfl

/-- A member with its times moved by an affine map and its values by the linear part. -/
noncomputable def FieldMember.affineTime (a b : Fin n → ℝ) (μ : FieldMember D m k) :
    FieldMember D m k :=
  ⟨μ.base.affineTime a b, fun e ↦
    (μ.value (affinePointTime a⁻¹ (-(b / a)) e)).map (D.map (timeScale a).toLinearMap)⟩

/-- The identical change of time. -/
theorem FieldMember.affineTime_one (μ : FieldMember D m k) : μ.affineTime 1 0 = μ := by
  refine FieldMember.ext μ.base.affineTime_one (funext fun e ↦ ?_)
  have h : (timeScale (1 : Fin n → ℝ)).toLinearMap = LinearMap.id :=
    LinearMap.ext fun x ↦ Prod.ext rfl (funext fun i ↦ one_mul (x.2 i))
  simp [FieldMember.affineTime, affinePointTime, h, funext D.map_id]

/-- Affine changes of time keep families of members with values. -/
theorem IsFieldMemberFamily.affineTime {v : P → FieldMember D m k} (hv : IsFieldMemberFamily v)
    (a b : C(P, Fin n → ℝ)) (ha : ∀ s i, 0 < a s i) :
    IsFieldMemberFamily fun s ↦ (v s).affineTime (a s) (b s) := by
  have ha' : ∀ s i, a s i ≠ 0 := fun s i ↦ (ha s i).ne'
  obtain ⟨w, hw, hwv⟩ := hv.exists_value
  have hunion : ∀ s, ((v s).base.affineTime (a s) (b s)).union =
      affinePointTime (a s) (b s) '' (v s).base.union := fun s ↦ by
    simp [FamilyMember.union, FamilyMember.affineTime, image_iUnion]
  have hmem : ∀ s e, e ∈ ((v s).base.affineTime (a s) (b s)).union ↔
      affinePointTime (a s)⁻¹ (-(b s / a s)) e ∈ (v s).base.union := fun s e ↦ by
    rw [hunion]
    refine ⟨fun ⟨e₀, he₀, he⟩ ↦ ?_, fun h ↦ ⟨_, h, Prod.ext rfl (funext fun i ↦ ?_)⟩⟩
    · rwa [← he, affinePointTime_inv (ha' s)]
    · simp only [affinePointTime, Pi.inv_apply, Pi.neg_apply, Pi.div_apply]
      field_simp [ha' s i]
      ring
  let inv : totalSet (fun s ↦ (v s).base.affineTime (a s) (b s)) →
      totalSet (fun s ↦ (v s).base) := fun p ↦
    ⟨(affinePointTime (a p.1.2)⁻¹ (-(b p.1.2 / a p.1.2)) p.1.1, p.1.2), (hmem _ _).1 p.2⟩
  have hinv : Continuous inv := by
    refine (((continuous_fst.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_pi fun i ↦ ?_)).prodMk
        (continuous_snd.comp continuous_subtype_val)).subtype_mk _
    have hs : ∀ c : C(P, Fin n → ℝ),
        Continuous fun p : totalSet (fun s ↦ (v s).base.affineTime (a s) (b s)) ↦ c p.1.2 i :=
      fun c ↦ (continuous_apply i).comp
        (c.continuous.comp (continuous_snd.comp continuous_subtype_val))
    exact (((hs a).inv₀ fun p ↦ ha' p.1.2 i).mul ((continuous_apply i).comp (continuous_snd.comp
      (continuous_fst.comp continuous_subtype_val)))).add
        ((hs b).div (hs a) fun p ↦ ha' p.1.2 i).neg
  refine ⟨hv.isMemberFamily.affineTime a b ha, fun s e he ↦ ?_,
    ⟨fun p ↦ D.map (timeScale (a p.1.2)).toLinearMap (w (inv p)),
      D.continuous_map ?_ (hw.comp hinv), fun p ↦ ⟨?_, ?_⟩⟩⟩
  · show ((v s).value _).map _ = none
    rw [hv.value_eq_none s _ fun h ↦ he ((hmem s e).2 h)]
    rfl
  · refine Continuous.prodMk (continuous_fst.comp continuous_snd) (continuous_pi fun i ↦ ?_)
    exact ((continuous_apply i).comp (a.continuous.comp
      (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)))).mul
      ((continuous_apply i).comp (continuous_snd.comp continuous_snd))
  · show ((v _).value _).map _ = some _
    rw [(hwv (inv p)).1]
    rfl
  · obtain ⟨e₀, he₀, he⟩ := (hunion _).le p.2
    have h0 : (inv p).1.1 = e₀ := by
      show affinePointTime _ _ p.1.1 = e₀
      rw [← he, affinePointTime_inv (ha' _)]
    show D.IsAdmissible (Submodule.span ℝ (tangentConeAt ℝ
      ((v p.1.2).base.affineTime (a p.1.2) (b p.1.2)).union p.1.1)) _
    rw [hunion, ← he, span_tangentConeAt_affinePointTime (ha' _)]
    refine D.isAdmissible_map (h0 ▸ (hwv (inv p)).2) fun x _ y _ h ↦ ?_
    have h' := congrArg (affinePointTime ((a p.1.2)⁻¹) (-(0 / a p.1.2))) h
    rwa [show (timeScale (a p.1.2)).toLinearMap x = affinePointTime (a p.1.2) 0 x from
      Prod.ext rfl (funext fun i ↦ (add_zero _).symm),
      show (timeScale (a p.1.2)).toLinearMap y = affinePointTime (a p.1.2) 0 y from
      Prod.ext rfl (funext fun i ↦ (add_zero _).symm), affinePointTime_inv (ha' _),
      affinePointTime_inv (ha' _)] at h'

end CobordismLow
