import Canon.CobordismLow.Structured.Proofs.Continuous.FieldMember
import Canon.CobordismLow.Structured.Proofs.Continuous.Transport

/-!
# Smoothing families of bordisms with fields

Roomy families of members with fields of any kind, smooth on some faces, deform to smooth ones,
keeping them over the hyperplanes of these faces: the ends of the intervals are made smooth by
affine changes of time and moves of the inner end points, and then the values are carried along a
smoothing by the transport of tangent spaces.

## Main results

* `CobordismLow.exists_fieldSmoothing`
-/

open Set Filter Canon.Bordism HigherBord
open scoped Topology unitInterval

namespace CobordismLow

variable {n m l : ℕ} {k : Fin n → ℕ} {D : FieldType n}

/-- A member of a family of bordisms with smooth intervals carries its values along a smoothing. -/
theorem exists_fieldSmoothing_of_smoothIntervals (F : Finset (Fin (l + 1)))
    (v : ExtSimplex l → FieldMember D m k) (hv : IsFieldMemberFamily v)
    (hr : IsRoomyFamily fun s ↦ (v s).base) (hF : IsSmoothOnFaces n F fun s ↦ (v s).base)
    (hI : ∀ i j, ExtSimplex.IsSmooth (fun s ↦ (v s).base.lo i j) ∧
      ExtSimplex.IsSmooth fun s ↦ (v s).base.hi i j) :
    ∃ W : ExtSimplex l × I → FieldMember D m k, IsFieldMemberFamily W ∧
      (∀ s, W (s, 0) = v s) ∧
      (∃ p : StablePBordTuple n n m k l, p.toFamily.member = fun s ↦ (W (s, 1)).base) ∧
      IsRoomyFamily (fun s ↦ (W (s, 1)).base) ∧
      ∀ j ∈ F, ∀ (s : ExtSimplex l) (t : I), s.1 j = 0 → W (s, t) = v s := by
  obtain ⟨hb, hnone, w, hw, hwv⟩ := hv
  obtain ⟨G, hG⟩ : ∃ G : ParamFamily n n m k (ExtSimplex l), G.member = fun s ↦ (v s).base := hb
  have hmem : ∀ e s, (e, s) ∈ G.total ↔ e ∈ (v s).base.union := fun e s ↦ by
    rw [← ParamFamily.mem_union_member, congrFun hG s]
  have hr' : IsRoomyFamily G.member := hG ▸ hr
  have hF' : IsSmoothOnFaces n F G.member := hG ▸ hF
  have hI' : ∀ i j, ExtSimplex.IsSmooth (G.grid.lo i j) ∧
      ExtSimplex.IsSmooth (G.grid.hi i j) := fun i j ↦ by
    have h : ∀ s, (G.member s).lo i j = (v s).base.lo i j ∧
        (G.member s).hi i j = (v s).base.hi i j := fun s ↦ by rw [congrFun hG s]; exact ⟨rfl, rfl⟩
    rw [show (G.grid.lo i j : ExtSimplex l → ℝ) = fun s ↦ (v s).base.lo i j from
        funext fun s ↦ (h s).1,
      show (G.grid.hi i j : ExtSimplex l → ℝ) = fun s ↦ (v s).base.hi i j from
        funext fun s ↦ (h s).2]
    exact hI i j
  obtain ⟨W, ρ, L, hL, hLtan, hp, hWr, hW⟩ := exists_tupleTransport G F hr' hF' hI'
  let back : G.total → totalSet (fun s ↦ (v s).base) := fun x ↦ ⟨x.1, (hmem _ _).1 x.2⟩
  have hback : Continuous back := continuous_subtype_val.subtype_mk _
  let z : totalSet W.member → W.total := fun p ↦ ⟨p.1, ParamFamily.mem_union_member.1 p.2⟩
  have hz : Continuous z := continuous_subtype_val.subtype_mk _
  let u : totalSet W.member → D.Value := fun p ↦
    D.map (L (z p)).toLinearMap (w (back (ρ (z p))))
  have hu : Continuous u := D.continuous_map
    (hL.comp ((hz.comp continuous_fst).prodMk continuous_snd))
    (hw.comp (hback.comp (ρ.continuous.comp hz)))
  have hadm : ∀ x : G.total, D.IsAdmissible (paramTangent G.total x.1) (w (back x)) := fun x ↦ by
    rw [G.paramTangent_total_eq_span, congrFun hG x.1.2]
    exact (hwv (back x)).2
  have hfix : ∀ s t, (t = 0 ∨ ∃ j ∈ F, s.1 j = 0) → withValue W.member u (s, t) = v s := by
    intro s t hst
    obtain ⟨hm, hρ⟩ := hW s t hst
    rw [congrFun hG s] at hm
    refine FieldMember.ext hm (funext fun e ↦ ?_)
    by_cases he : e ∈ (W.member (s, t)).union
    · obtain ⟨hρe, hLe⟩ := hρ (z ⟨(e, (s, t)), he⟩) rfl
      refine (dif_pos he).trans ?_
      have he' : e ∈ (v s).base.union := hm ▸ he
      rw [(hwv ⟨(e, s), he'⟩).1]
      refine congrArg some ((D.map_congr (L' := LinearMap.id) (hadm _) hLe).trans ?_)
      rw [D.map_id]
      exact congrArg w (Subtype.ext hρe)
    · exact (dif_neg he).trans (hnone s e (hm ▸ he)).symm
  refine ⟨withValue W.member u, isFieldMemberFamily_withValue ⟨W, rfl⟩ hu fun p ↦ ?_,
    fun s ↦ hfix s 0 (Or.inl rfl), hp, hWr, fun j hj s t hs ↦ hfix s t (Or.inr ⟨j, hj, hs⟩)⟩
  rw [← W.paramTangent_total_eq_span, ← (hLtan (z p)).2]
  exact D.isAdmissible_map (hadm _) (hLtan (z p)).1

/-- Roomy families of members with values, smooth on some faces, deform to smooth ones, keeping
them over the hyperplanes of these faces. -/
theorem exists_fieldSmoothing (F : Finset (Fin (l + 1))) (v : ExtSimplex l → FieldMember D m k)
    (hv : IsFieldMemberFamily v) (hr : IsRoomyFamily fun s ↦ (v s).base)
    (hF : IsSmoothOnFaces n F fun s ↦ (v s).base) :
    ∃ W : ExtSimplex l × I → FieldMember D m k, IsFieldMemberFamily W ∧
      (∀ s, W (s, 0) = v s) ∧
      (∃ p : StablePBordTuple n n m k l, p.toFamily.member = fun s ↦ (W (s, 1)).base) ∧
      IsRoomyFamily (fun s ↦ (W (s, 1)).base) ∧
      ∀ j ∈ F, ∀ (s : ExtSimplex l) (t : I), s.1 j = 0 → W (s, t) = v s := by
  obtain ⟨a, b, ha, hab0, h₁r, h₁s, habF⟩ := exists_smoothOuterEnds hv.isMemberFamily hr hF
  let W₁ : ExtSimplex l × I → FieldMember D m k := fun q ↦ (v q.1).affineTime (a q) (b q)
  have hW₁ : IsFieldMemberFamily W₁ := (hv.comp ⟨Prod.fst, continuous_fst⟩).affineTime a b ha
  have h₁0 : ∀ s, W₁ (s, 0) = v s := fun s ↦ by
    show (v s).affineTime (a (s, 0)) (b (s, 0)) = v s
    rw [(hab0 s).1, (hab0 s).2, FieldMember.affineTime_one]
  have h₁F : ∀ j ∈ F, ∀ (s : ExtSimplex l) (t : I), s.1 j = 0 → W₁ (s, t) = v s :=
    fun j hj s t hs ↦ by
      show (v s).affineTime (a (s, t)) (b (s, t)) = v s
      rw [(habF j hj s t hs).1, (habF j hj s t hs).2, FieldMember.affineTime_one]
  have hF₁ : IsSmoothOnFaces n F fun s ↦ (W₁ (s, 1)).base :=
    IsSmoothOnFaces.congr hF fun j hj s hs ↦ congrArg FieldMember.base (h₁F j hj s 1 hs)
  have hv₁ : IsFieldMemberFamily fun s ↦ W₁ (s, 1) := hW₁.comp ⟨fun s ↦ (s, 1), by fun_prop⟩
  obtain ⟨B₂, hB₂, h₂0, h₂r, h₂s, h₂part, h₂F⟩ :=
    exists_smoothInnerEnds hv₁.isMemberFamily h₁r hF₁ h₁s
  let W₂ : ExtSimplex l × I → FieldMember D m k := fun q ↦ ⟨B₂ q, (W₁ (q.1, 1)).value⟩
  have hW₂ : IsFieldMemberFamily W₂ :=
    IsFieldMemberFamily.congr_part (hv₁.comp ⟨Prod.fst, continuous_fst⟩) hB₂ h₂part
  have h₂0' : ∀ s, W₂ (s, 0) = W₁ (s, 1) := fun s ↦ FieldMember.ext (h₂0 s) rfl
  have h₂F' : ∀ j ∈ F, ∀ (s : ExtSimplex l) (t : I), s.1 j = 0 → W₂ (s, t) = W₁ (s, 1) :=
    fun j hj s t hs ↦ FieldMember.ext (h₂F j hj s t hs) rfl
  have hF₂ : IsSmoothOnFaces n F fun s ↦ (W₂ (s, 1)).base :=
    IsSmoothOnFaces.congr hF₁ fun j hj s hs ↦ congrArg FieldMember.base (h₂F' j hj s 1 hs)
  obtain ⟨W₃, hW₃, h₃0, h₃s, h₃r, h₃F⟩ := exists_fieldSmoothing_of_smoothIntervals F _
    (hW₂.comp ⟨fun s ↦ (s, 1), by fun_prop⟩) h₂r hF₂ h₂s
  have concat : ∀ {U₁ U₂ : ExtSimplex l × I → FieldMember D m k},
      IsFieldMemberFamily U₁ → IsFieldMemberFamily U₂ → (∀ s, U₂ (s, 0) = U₁ (s, 1)) →
      ∃ U : ExtSimplex l × I → FieldMember D m k, IsFieldMemberFamily U ∧
        (∀ s, U (s, 0) = U₁ (s, 0)) ∧ (∀ s, U (s, 1) = U₂ (s, 1)) ∧
        ∀ s t, ∃ t', U (s, t) = U₁ (s, t') ∨ U (s, t) = U₂ (s, t') := fun h₁ h₂ h ↦
    exists_concat (IsFam := fun Q _ (v : Q → FieldMember D m k) ↦ IsFieldMemberFamily v)
      (fun hv φ ↦ hv.comp φ)
      (fun C hC hcov hv ↦ IsFieldMemberFamily.of_closedCover C hC hcov hv) h₁ h₂ h
  obtain ⟨W₁₂, hW₁₂, h0, h1, hmem⟩ := concat hW₁ hW₂ h₂0'
  obtain ⟨W, hW, hW0, hW1, hWmem⟩ := concat hW₁₂ hW₃ fun s ↦ (h₃0 s).trans (h1 s).symm
  refine ⟨W, hW, fun s ↦ by rw [hW0, h0, h₁0], ?_, ?_, fun j hj s t hs ↦ ?_⟩
  · simpa only [hW1] using h₃s
  · simpa only [hW1] using h₃r
  · have hA : ∀ t, W₁ (s, t) = v s := fun t ↦ h₁F j hj s t hs
    have hB : ∀ t, W₂ (s, t) = v s := fun t ↦ (h₂F' j hj s t hs).trans (hA 1)
    obtain ⟨t', ht' | ht'⟩ := hWmem s t
    · obtain ⟨t'', h | h⟩ := hmem s t'
      · rw [ht', h, hA]
      · rw [ht', h, hB]
    · rw [ht', h₃F j hj s t' hs]
      exact hB 1

end CobordismLow
