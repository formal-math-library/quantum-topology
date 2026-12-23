import Canon.Bridge.Proofs.HigherBord.Smoothing.FramedTuples
import Canon.CobordismProgram.Wall.Proofs.Continuous.InnerEnds
import Canon.CobordismProgram.Wall.Proofs.Continuous.Straighten
import Canon.CobordismProgram.Wall.Proofs.Continuous.Transport

/-!
# Smoothing families crossing the wall

A framed member crosses the wall when it does so inside its cuts and the last vector of the frame
points to the positive side there; it is exact when moreover the other vectors are tangent to the
wall.  A roomy family of such members with room along the wall, smooth and exact on some faces,
deforms among such members to a smooth exact one, keeping it over these faces: the intervals are
made smooth, then the members, and at the end the frames are straightened.

## Main definitions

* `CobordismProgram.Wall.IsWallMember`, `CobordismProgram.Wall.IsExactMember`

## Main results

* `CobordismProgram.Wall.exists_wallSmoothing`
-/

open Set Filter HigherBord
open scoped Topology unitInterval

noncomputable section

namespace CobordismProgram.Wall

variable {n m l : ℕ} {k : Fin (n + 1) → ℕ}

/-- A framed member crosses the wall inside its cuts and the last vector points to the positive
side at the wall. -/
structure IsWallMember (μ : FramedMember (n + 1) m k) : Prop where
  /-- At the wall the last vector points to the positive side. -/
  positive : ∀ e ∈ μ.base.union, e.1 0 = 0 → 0 < (μ.vec e (Fin.last n)).1 0
  /-- The wall is crossed inside the cuts. -/
  cutsWall : CutsWall μ.base 0

/-- At the wall all vectors but the last are tangent to it. -/
def IsExactMember (μ : FramedMember (n + 1) m k) : Prop :=
  ∀ e ∈ μ.base.union, e.1 0 = 0 → ∀ a, a ≠ Fin.last n → (μ.vec e a).1 0 = 0

/-- An affine change of time keeps a member crossing the wall. -/
theorem IsWallMember.affineTime {μ : FramedMember (n + 1) m k} (h : IsWallMember μ)
    {a b : Fin (n + 1) → ℝ} (ha : ∀ i, 0 < a i) : IsWallMember (μ.affineTime a b) := by
  refine ⟨fun e he h0 ↦ ?_, h.cutsWall.affineTime ha fun i ↦ by simp⟩
  have hu : (μ.base.affineTime a b).union = affinePointTime a b '' μ.base.union :=
    (image_iUnion (f := affinePointTime a b) (s := μ.base.part)).symm
  obtain ⟨e₀, he₀, rfl⟩ := hu.le he
  show 0 < (timeScale a (μ.vec _ _)).1 0
  rw [affinePointTime_inv (fun i ↦ (ha i).ne')]
  exact h.positive e₀ he₀ h0

/-- Making the intervals smooth, among members crossing the wall. -/
theorem exists_wallIntervals (F : Finset (Fin (l + 1)))
    (v : ExtSimplex l → FramedMember (n + 1) m k) (hv : IsFramedMemberFamily v)
    (hvm : ∀ s, IsWallMember (v s)) (hr : IsRoomyFamily fun s ↦ (v s).base)
    (hw : IsWallRoomy fun s ↦ (v s).base) (hF : IsSmoothOnFaces (n + 1) F fun s ↦ (v s).base) :
    ∃ W : ExtSimplex l × I → FramedMember (n + 1) m k, IsFramedMemberFamily W ∧
      (∀ q, IsWallMember (W q)) ∧ (∀ s, W (s, 0) = v s) ∧
      IsRoomyFamily (fun s ↦ (W (s, 1)).base) ∧ IsWallRoomy (fun s ↦ (W (s, 1)).base) ∧
      (∀ i j, ExtSimplex.IsSmooth (fun s ↦ (W (s, 1)).base.lo i j) ∧
        ExtSimplex.IsSmooth fun s ↦ (W (s, 1)).base.hi i j) ∧
      ∀ j ∈ F, ∀ (s : ExtSimplex l) (t : I), s.1 j = 0 → W (s, t) = v s := by
  obtain ⟨a, b, ha, hab0, h₁r, h₁s, habF⟩ := exists_smoothOuterEnds hv.isMemberFamily hr hF
  let W₁ : ExtSimplex l × I → FramedMember (n + 1) m k :=
    fun q ↦ (v q.1).affineTime (a q) (b q)
  have hW₁ : IsFramedMemberFamily W₁ := (hv.comp ⟨Prod.fst, continuous_fst⟩).affineTime a b ha
  have hfix : ∀ s t, a (s, t) = 1 ∧ b (s, t) = 0 → W₁ (s, t) = v s := fun s t h ↦ by
    show (v s).affineTime (a (s, t)) (b (s, t)) = v s
    rw [h.1, h.2, FramedMember.affineTime_one]
  have h₁F : ∀ j ∈ F, ∀ (s : ExtSimplex l) (t : I), s.1 j = 0 → W₁ (s, t) = v s :=
    fun j hj s t hs ↦ hfix s t (habF j hj s t hs)
  have hv₁ : IsFramedMemberFamily fun s ↦ W₁ (s, 1) := hW₁.comp ⟨fun s ↦ (s, 1), by fun_prop⟩
  have h₁w : IsWallRoomy fun s ↦ (W₁ (s, 1)).base :=
    hw.affineTime (a.comp ⟨fun s ↦ (s, 1), by fun_prop⟩) (b.comp ⟨fun s ↦ (s, 1), by fun_prop⟩)
      fun s i ↦ ha _ i
  obtain ⟨B, hB, hB0, h₂r, h₂w, h₂s, hBpart, hBF⟩ := exists_wallInnerEnds hv₁.isMemberFamily h₁r
    h₁w (hF.congr fun j hj s hs ↦ congrArg FramedMember.base (h₁F j hj s 1 hs)) h₁s
  let W₂ : ExtSimplex l × I → FramedMember (n + 1) m k := fun q ↦ ⟨B q, (W₁ (q.1, 1)).vec⟩
  have hunion : ∀ q, (B q).union = (W₁ (q.1, 1)).base.union := fun q ↦
    congrArg (fun p : Fin m → Set (Canon.Bordism.Ambient (n + 1)) ↦ ⋃ β, p β) (hBpart q)
  have hv₁' : IsFramedMemberFamily fun q : ExtSimplex l × I ↦ W₁ (q.1, 1) :=
    hv₁.comp ⟨Prod.fst, continuous_fst⟩
  have hW₂ : IsFramedMemberFamily W₂ := hB.framed
    (by simp only [hunion]; exact hv₁'.continuousOn_vec)
    (fun q e he ↦ by
      rw [hunion] at he ⊢
      exact hv₁'.isBasis_vec (s := q) he)
    fun q e he ↦ hv₁'.vec_eq_zero (s := q) (by rwa [hunion] at he)
  obtain ⟨W, hW, hW0, hW1, hWmem⟩ :=
    exists_concat (IsFam := fun Q _ (u : Q → FramedMember (n + 1) m k) ↦ IsFramedMemberFamily u)
      (fun h φ ↦ h.comp φ) (fun C hC hcov h ↦ IsFramedMemberFamily.of_closedCover C hC hcov h)
      hW₁ hW₂ fun s ↦ FramedMember.ext (hB0 s) rfl
  refine ⟨W, hW, fun ⟨s, t⟩ ↦ ?_, fun s ↦ (hW0 s).trans (hfix s 0 (hab0 s)), ?_, ?_, ?_,
    fun j hj s t hs ↦ ?_⟩
  · obtain ⟨t', h | h⟩ := hWmem s t
    · exact h ▸ (hvm s).affineTime (ha (s, t'))
    · exact h ▸ ⟨fun e he h0 ↦ ((hvm s).affineTime (ha (s, 1))).positive e
        ((hunion (s, t')).le he) h0, h₂w.cutsWall_zero (s, t')⟩
  · simpa only [hW1] using h₂r
  · simp only [hW1]
    exact h₂w.comp ⟨fun s ↦ (s, 1), by fun_prop⟩
  · simpa only [hW1] using h₂s
  · obtain ⟨t', h | h⟩ := hWmem s t
    · exact h.trans (h₁F j hj s t' hs)
    · have h₂ : W₂ (s, t') = W₁ (s, 1) := FramedMember.ext (hBF j hj s t' hs) rfl
      exact h.trans (h₂.trans (h₁F j hj s 1 hs))

/-- Carrying a family with smooth intervals to a smooth one, among members crossing the wall. -/
theorem exists_wallTransport (F : Finset (Fin (l + 1)))
    (v : ExtSimplex l → FramedMember (n + 1) m k) (hv : IsFramedMemberFamily v)
    (hvm : ∀ s, IsWallMember (v s)) (hr : IsRoomyFamily fun s ↦ (v s).base)
    (hw : IsWallRoomy fun s ↦ (v s).base) (hF : IsSmoothOnFaces (n + 1) F fun s ↦ (v s).base)
    (hI : ∀ i j, ExtSimplex.IsSmooth (fun s ↦ (v s).base.lo i j) ∧
      ExtSimplex.IsSmooth fun s ↦ (v s).base.hi i j) :
    ∃ W : ExtSimplex l × I → FramedMember (n + 1) m k, IsFramedMemberFamily W ∧
      (∀ q, IsWallMember (W q)) ∧ (∀ s, W (s, 0) = v s) ∧
      (∃ p : StablePBordTuple (n + 1) (n + 1) m k l,
        p.toFamily.member = fun s ↦ (W (s, 1)).base) ∧
      IsRoomyFamily (fun s ↦ (W (s, 1)).base) ∧ IsWallRoomy (fun s ↦ (W (s, 1)).base) ∧
      ∀ j ∈ F, ∀ (s : ExtSimplex l) (t : I), s.1 j = 0 → W (s, t) = v s := by
  classical
  obtain ⟨G, rfl⟩ := hv
  let X : Canon.Bordism.Ambient (n + 1) × ExtSimplex l → Fin (n + 1) →
      Canon.Bordism.Ambient (n + 1) := fun p ↦ (G.member p.2).vec p.1
  have hX : ∀ p (hp : p ∈ G.1.total), X p = G.2.vec ⟨p, hp⟩ := fun p hp ↦ G.member_vec hp
  obtain ⟨W, Y, hYc, hY, hWw, hp, hWr, hWfix⟩ := exists_wallTupleSmoothing G.1 F hr hw hF
    (fun i j ↦ hI i j) X
    ((IsFramedMemberFamily.continuousOn_vec ⟨G, rfl⟩).mono fun p hp ↦
      ParamFamily.mem_union_member.2 hp)
    (fun p hp ↦ (hX p hp).symm ▸ G.2.linearIndependent ⟨p, hp⟩)
    (fun p hp i ↦ by
      rw [hX p hp, ← G.2.span_eq ⟨p, hp⟩]
      exact Submodule.subset_span (mem_range_self i))
    fun p hp ↦ (hvm p.2).positive p.1 (ParamFamily.mem_union_member.2 hp)
  let vec : ExtSimplex l × I → Canon.Bordism.Ambient (n + 1) → Fin (n + 1) →
      Canon.Bordism.Ambient (n + 1) := fun q e ↦ if (e, q) ∈ W.total then Y (e, q) else 0
  have hfam : IsFramedMemberFamily fun q ↦
      (⟨W.member q, vec q⟩ : FramedMember (n + 1) m k) := by
    refine IsMemberFamily.framed ⟨W, rfl⟩ ?_ (fun q e he ↦ ?_) fun q e he ↦
      if_neg fun h ↦ he (ParamFamily.mem_union_member.2 h)
    · exact (hYc.congr fun p hp ↦ if_pos hp).mono fun p hp ↦ ParamFamily.mem_union_member.1 hp
    · have he' := ParamFamily.mem_union_member.1 he
      simp only [vec, he', if_true]
      obtain ⟨hli, hmem, -⟩ := hY _ he'
      refine ⟨hli, ?_⟩
      rw [← W.paramTangent_total_eq_span (e, q)]
      obtain ⟨_, hdim⟩ := W.finrank_paramTangent_total he'
      exact Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 (range_subset_iff.2 hmem))
        ((finrank_span_eq_card hli).trans ((Fintype.card_fin _).trans hdim.symm))
  have hfix : ∀ s t, (t = 0 ∨ ∃ j ∈ F, s.1 j = 0) →
      (⟨W.member (s, t), vec (s, t)⟩ : FramedMember (n + 1) m k) = G.member s := fun s t hst ↦ by
    obtain ⟨hm, hv⟩ := hWfix s t hst
    refine FramedMember.ext hm (funext fun e ↦ ?_)
    have hiff : (e, (s, t)) ∈ W.total ↔ (e, s) ∈ G.1.total :=
      (ParamFamily.sameMember_iff.2 hm).mem_total_iff e
    by_cases he : (e, s) ∈ G.1.total
    · exact (if_pos (hiff.2 he)).trans ((hv e he).trans rfl)
    · simp [vec, FramedParamFamily.member, he, mt hiff.1 he]
  refine ⟨fun q ↦ ⟨W.member q, vec q⟩, hfam, fun q ↦ ⟨fun e he h0 ↦ ?_, hWw.cutsWall_zero q⟩,
    fun s ↦ hfix s 0 (Or.inl rfl), hp, hWr, hWw.comp ⟨fun s ↦ (s, 1), by fun_prop⟩,
    fun j hj s t hs ↦ hfix s t (Or.inr ⟨j, hj, hs⟩)⟩
  have he' := ParamFamily.mem_union_member.1 he
  simp only [vec, he', if_true]
  exact (hY _ he').2.2 h0

/-- Straightening the frames, keeping them over faces on which they are exact. -/
theorem exists_wallStraightening (F : Finset (Fin (l + 1)))
    (v : ExtSimplex l → FramedMember (n + 1) m k) (hv : IsFramedMemberFamily v)
    (hvm : ∀ s, IsWallMember (v s))
    (hF : ∀ j ∈ F, ∀ s : ExtSimplex l, s.1 j = 0 → IsExactMember (v s)) :
    ∃ W : ExtSimplex l × I → FramedMember (n + 1) m k, IsFramedMemberFamily W ∧
      (∀ q, IsWallMember (W q)) ∧ (∀ q, (W q).base = (v q.1).base) ∧ (∀ s, W (s, 0) = v s) ∧
      (∀ s, IsExactMember (W (s, 1))) ∧
      ∀ j ∈ F, ∀ (s : ExtSimplex l) (t : I), s.1 j = 0 → W (s, t) = v s := by
  classical
  let u : ExtSimplex l → ℝ := fun s ↦ ∏ j ∈ F, |s.1 j|
  have hu : Continuous u := continuous_finsetProd _ fun j _ ↦
    ((continuous_apply j).comp continuous_subtype_val).abs
  have hu0 : ∀ s, 0 ≤ u s := fun s ↦ Finset.prod_nonneg fun j _ ↦ abs_nonneg _
  have huz : ∀ s, u s = 0 ↔ ∃ j ∈ F, s.1 j = 0 := fun s ↦ by simp [u, Finset.prod_eq_zero_iff]
  let w : ExtSimplex l × I → Canon.Bordism.Ambient (n + 1) → Fin (n + 1) →
      Canon.Bordism.Ambient (n + 1) :=
    fun q e ↦ straighten q.2 (u q.1) (e.1 0) ((v q.1).vec e)
  have hv' : IsFramedMemberFamily fun q : ExtSimplex l × I ↦ v q.1 :=
    hv.comp ⟨Prod.fst, continuous_fst⟩
  have hfam : IsFramedMemberFamily fun q ↦
      (⟨(v q.1).base, w q⟩ : FramedMember (n + 1) m k) := by
    refine hv'.isMemberFamily.framed ?_ (fun q e he ↦ ?_) fun q e he ↦ ?_
    · exact continuousOn_straighten
        (t := fun p : Canon.Bordism.Ambient (n + 1) × (ExtSimplex l × I) ↦ (p.2.2 : ℝ))
        (u := fun p ↦ u p.2.1) (x := fun p ↦ p.1.1 0) (by fun_prop) (by fun_prop) (by fun_prop)
        hv'.continuousOn_vec (fun p _ ↦ hu0 _) (fun p hp ↦ (hvm p.2.1).positive p.1 hp)
        fun p hp h0 hu' ↦ by
          obtain ⟨j, hj, hs⟩ := (huz _).1 hu'
          exact hF j hj _ hs p.1 hp h0
    · obtain ⟨hli, hspan⟩ := hv'.isBasis_vec (s := q) he
      exact ⟨linearIndependent_straighten hli, span_straighten.trans hspan⟩
    · show straighten _ _ _ ((v q.1).vec e) = 0
      rw [hv'.vec_eq_zero (s := q) he]
      ext1 a
      simp [straighten]
  refine ⟨_, hfam, fun q ↦ ⟨fun e he h0 ↦ ?_, (hvm q.1).cutsWall⟩, fun q ↦ rfl,
    fun s ↦ FramedMember.ext rfl (funext fun e ↦ by simp [w, straighten_zero_time]),
    fun s e he h0 a ha ↦ ?_, fun j hj s t hs ↦ FramedMember.ext rfl (funext fun e ↦ ?_)⟩
  · show 0 < (straighten _ _ _ ((v q.1).vec e) (Fin.last n)).1 0
    rw [straighten_last]
    exact (hvm q.1).positive e he h0
  · show (straighten ((1 : I) : ℝ) (u s) (e.1 0) ((v s).vec e) a).1 0 = 0
    rcases (hu0 s).eq_or_lt' with h | h
    · obtain ⟨j, hj, hs⟩ := (huz s).1 h
      rw [h, straighten_zero_damp]
      exact hF j hj s hs e he h0 a ha
    · rw [h0]
      exact straighten_fst_zero ((hvm s).positive e he h0) h ha
  · simp [w, (huz s).2 ⟨j, hj, hs⟩, straighten_zero_damp]

/-- **Smoothing families crossing the wall.** Roomy families with room along the wall of members
crossing it, smooth and exact on some faces, deform among such members to smooth exact roomy ones,
keeping them over the hyperplanes of these faces. -/
theorem exists_wallSmoothing (F : Finset (Fin (l + 1)))
    (v : ExtSimplex l → FramedMember (n + 1) m k) (hv : IsFramedMemberFamily v)
    (hvm : ∀ s, IsWallMember (v s)) (hr : IsRoomyFamily fun s ↦ (v s).base)
    (hw : IsWallRoomy fun s ↦ (v s).base) (hF : IsSmoothOnFaces (n + 1) F fun s ↦ (v s).base)
    (hFexact : ∀ j ∈ F, ∀ s : ExtSimplex l, s.1 j = 0 → IsExactMember (v s)) :
    ∃ W : ExtSimplex l × I → FramedMember (n + 1) m k, IsFramedMemberFamily W ∧
      (∀ q, IsWallMember (W q)) ∧ (∀ s, W (s, 0) = v s) ∧
      (∃ p : StablePBordTuple (n + 1) (n + 1) m k l,
        p.toFamily.member = fun s ↦ (W (s, 1)).base) ∧
      (∀ s, IsExactMember (W (s, 1))) ∧
      IsRoomyFamily (fun s ↦ (W (s, 1)).base) ∧ IsWallRoomy (fun s ↦ (W (s, 1)).base) ∧
      ∀ j ∈ F, ∀ (s : ExtSimplex l) (t : I), s.1 j = 0 → W (s, t) = v s := by
  obtain ⟨W₁, hW₁, h₁m, h₁0, h₁r, h₁w, h₁I, h₁F⟩ := exists_wallIntervals F v hv hvm hr hw hF
  obtain ⟨W₂, hW₂, h₂m, h₂0, h₂s, h₂r, h₂w, h₂F⟩ := exists_wallTransport F (fun s ↦ W₁ (s, 1))
    (hW₁.comp ⟨fun s ↦ (s, 1), by fun_prop⟩) (fun s ↦ h₁m _) h₁r h₁w
    (hF.congr fun j hj s hs ↦ congrArg FramedMember.base (h₁F j hj s 1 hs)) h₁I
  have hface : ∀ j ∈ F, ∀ s : ExtSimplex l, s.1 j = 0 → W₂ (s, 1) = v s := fun j hj s hs ↦
    (h₂F j hj s 1 hs).trans (h₁F j hj s 1 hs)
  obtain ⟨W₃, hW₃, h₃m, h₃b, h₃0, h₃e, h₃F⟩ := exists_wallStraightening F (fun s ↦ W₂ (s, 1))
    (hW₂.comp ⟨fun s ↦ (s, 1), by fun_prop⟩) (fun s ↦ h₂m _)
    fun j hj s hs ↦ (hface j hj s hs).symm ▸ hFexact j hj s hs
  have concat : ∀ {U₁ U₂ : ExtSimplex l × I → FramedMember (n + 1) m k},
      (IsFramedMemberFamily U₁ ∧ ∀ q, IsWallMember (U₁ q)) →
      (IsFramedMemberFamily U₂ ∧ ∀ q, IsWallMember (U₂ q)) →
      (∀ s, U₂ (s, 0) = U₁ (s, 1)) → ∃ U : ExtSimplex l × I → FramedMember (n + 1) m k,
        (IsFramedMemberFamily U ∧ ∀ q, IsWallMember (U q)) ∧
        (∀ s, U (s, 0) = U₁ (s, 0)) ∧ (∀ s, U (s, 1) = U₂ (s, 1)) ∧
        ∀ s t, ∃ t', U (s, t) = U₁ (s, t') ∨ U (s, t) = U₂ (s, t') := fun h₁ h₂ h ↦
    exists_concat (IsFam := fun Q _ (u : Q → FramedMember (n + 1) m k) ↦
        IsFramedMemberFamily u ∧ ∀ q, IsWallMember (u q))
      (fun h φ ↦ ⟨h.1.comp φ, fun q ↦ h.2 (φ q)⟩)
      (fun C hC hcov h ↦ ⟨.of_closedCover C hC hcov fun j ↦ (h j).1, fun q ↦
        let ⟨j, hj⟩ := hcov q; (h j).2 ⟨q, hj⟩⟩) h₁ h₂ h
  obtain ⟨W₁₂, hW₁₂, h0, h1, hmem⟩ := concat ⟨hW₁, h₁m⟩ ⟨hW₂, h₂m⟩ h₂0
  obtain ⟨W, hW, hW0, hW1, hWmem⟩ :=
    concat hW₁₂ ⟨hW₃, h₃m⟩ fun s ↦ (h₃0 s).trans (h1 s).symm
  refine ⟨W, hW.1, hW.2, fun s ↦ by rw [hW0, h0, h₁0], ?_, fun s ↦ hW1 s ▸ h₃e s, ?_, ?_,
    fun j hj s t hs ↦ ?_⟩
  · simpa only [hW1, h₃b] using h₂s
  · simpa only [hW1, h₃b] using h₂r
  · simpa only [hW1, h₃b] using h₂w
  · obtain ⟨t', h | h⟩ := hWmem s t
    · obtain ⟨t'', h' | h'⟩ := hmem s t'
      · rw [h, h', h₁F j hj s t'' hs]
      · rw [h, h', h₂F j hj s t'' hs, h₁F j hj s 1 hs]
    · rw [h, h₃F j hj s t' hs, hface j hj s hs]

end CobordismProgram.Wall
