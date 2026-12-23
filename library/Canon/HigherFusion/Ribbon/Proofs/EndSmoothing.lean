import Canon.HigherFusion.Ribbon.Proofs.EndDiagram
import Canon.TangleGeneral.Continuous.Proofs.Model

/-!
# Smoothing keeps the ends of labels

When families of labelled tangles are smoothed, the points of the labels at a parameter are
carried along from the labels at the same parameter.  So where all labels at a parameter end at
one point, the smoothed families keep it.

## Main results

* `HigherFusion.exists_endSmoothing`
-/

open Set Canon.Bordism HigherBord
open TangleGeneral.Continuous
open TangleGeneral.Labels (PathSpace)
open scoped unitInterval

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace HigherFusion

variable {k n l : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k n)}
  {K : Fin (k + n) → ℕ}

/-- A family with smooth intervals deforms to a smooth one with the same ends of labels. -/
theorem exists_endSmoothing_of_smoothIntervals (F : Finset (Fin (l + 1)))
    (v : ExtSimplex l → TangMember π K) (hv : IsTangFamily v)
    (hr : IsRoomyFamily fun s ↦ (v s).base) (hF : IsSmoothOnFaces n F fun s ↦ (v s).base)
    (hI : ∀ i j, ExtSimplex.IsSmooth (fun s ↦ (v s).base.lo i j) ∧
      ExtSimplex.IsSmooth fun s ↦ (v s).base.hi i j)
    {γ : ExtSimplex l → X} (hγ : ∀ s, EndsAt (γ s) (v s)) :
    ∃ W : ExtSimplex l × I → TangMember π K, IsTangFamily W ∧
      (∀ q, EndsAt (γ q.1) (W q)) ∧ (∀ s, W (s, 0) = v s) ∧
      (∃ p : StablePBordTuple n (k + n) 1 K l,
        p.toFamily.member = fun s ↦ (W (s, 1)).base) ∧
      IsRoomyFamily (fun s ↦ (W (s, 1)).base) ∧
      ∀ j ∈ F, ∀ (s : ExtSimplex l) (t : I), s.1 j = 0 → W (s, t) = v s := by
  obtain ⟨G, hG⟩ : ∃ G : ParamFamily n (k + n) 1 K (ExtSimplex l),
      G.member = fun s ↦ (v s).base := hv.isMemberFamily
  have hN : ∀ β, IsParamFamilyIn n 0 G.grid (G.part β) := fun β ↦ by
    obtain ⟨N, hN⟩ := G.isFamily β
    exact isParamFamilyIn_zero hN fun p hp ↦ hv.fst_eq_zero p.2 p.1
      (congrFun hG p.2 ▸ ParamFamily.mem_union_member.2 (mem_iUnion.2 ⟨β, hp⟩))
  have hI' : ∀ i j, ExtSimplex.IsSmooth (G.grid.lo i j) ∧
      ExtSimplex.IsSmooth (G.grid.hi i j) := fun i j ↦ by
    have h : ∀ s, (G.member s).lo i j = (v s).base.lo i j ∧
        (G.member s).hi i j = (v s).base.hi i j := fun s ↦ by rw [congrFun hG s]; exact ⟨rfl, rfl⟩
    rw [show (G.grid.lo i j : ExtSimplex l → ℝ) = fun s ↦ (v s).base.lo i j from
        funext fun s ↦ (h s).1,
      show (G.grid.hi i j : ExtSimplex l → ℝ) = fun s ↦ (v s).base.hi i j from
        funext fun s ↦ (h s).2]
    exact hI i j
  obtain ⟨pt, hpt, hval⟩ := hv.exists_labelPoints hG
  obtain ⟨W, ρ, L, hWN, hL, hLp, -, hLρ, hp, hWr, -, hρs, hW⟩ :=
    exists_tupleTransport_member G hN F (hG ▸ hr) (hG ▸ hF) hI'
      (fun _ _ (_ : X) ↦ True) (fun _ _ _ _ _ _ ↦ Iff.rfl) (by intros; exact isOpen_const) pt hpt
      (fun _ ↦ trivial) (fun _ _ _ ↦ True) (by intros; exact isOpen_const)
      fun _ ↦ trivial
  obtain ⟨u, hu, hub, hul, hfix⟩ := hv.exists_follow_transport hG hval W hWN ρ hL hLp hLρ
  have hkeep : ∀ s t, (t = 0 ∨ ∃ j ∈ F, s.1 j = 0) → u (s, t) = v s := fun s t hst ↦
    hfix (s, t) s (hW s t hst).1 (hW s t hst).2
  refine ⟨u, hu, fun q e z hz ↦ ?_, fun s ↦ hkeep s 0 (Or.inl rfl), ?_, ?_,
    fun j hj s t hs ↦ hkeep s t (Or.inr ⟨j, hj, hs⟩)⟩
  · have he : (e, q) ∈ W.total := ParamFamily.mem_union_member.1 (hub q ▸ hu.mem_union hz)
    have h := hul q e
    rw [hz, memberValues, dif_pos he] at h
    have h' := hval (ρ ⟨(e, q), he⟩).1.2 (ρ ⟨(e, q), he⟩).1.1
    rw [memberValues, dif_pos (ρ ⟨(e, q), he⟩).2, Option.map_eq_some_iff] at h'
    obtain ⟨z', hz', hzp⟩ := h'
    rw [show z.1.1 = z'.1.1 from (Option.some_injective _ h).trans hzp.symm, ← hρs ⟨(e, q), he⟩]
    exact hγ _ _ z' hz'
  · simpa only [hub] using hp
  · simp only [hub]
    exact hWr.comp ⟨fun s ↦ (s, 1), by fun_prop⟩

/-- **Roomy families whose labels at each parameter end at one point deform to smooth ones of
the same kind**, keeping them over the hyperplanes of the faces where they are smooth. -/
theorem exists_endSmoothing (F : Finset (Fin (l + 1))) (v : ExtSimplex l → TangMember π K)
    (hv : IsTangFamily v) (hr : IsRoomyFamily fun s ↦ (v s).base)
    (hF : IsSmoothOnFaces n F fun s ↦ (v s).base)
    {γ : ExtSimplex l → X} (hγ : ∀ s, EndsAt (γ s) (v s)) :
    ∃ W : ExtSimplex l × I → TangMember π K, IsTangFamily W ∧
      (∀ q, EndsAt (γ q.1) (W q)) ∧ (∀ s, W (s, 0) = v s) ∧
      (∃ p : StablePBordTuple n (k + n) 1 K l,
        p.toFamily.member = fun s ↦ (W (s, 1)).base) ∧
      IsRoomyFamily (fun s ↦ (W (s, 1)).base) ∧
      ∀ j ∈ F, ∀ (s : ExtSimplex l) (t : I), s.1 j = 0 → W (s, t) = v s := by
  -- outer ends
  obtain ⟨a, b, ha, hab0, h₁r, h₁s, habF⟩ := exists_smoothOuterEnds hv.isMemberFamily hr hF
  let W₁ : ExtSimplex l × I → TangMember π K := fun q ↦ (v q.1).affineTime (a q) (b q)
  have hW₁ : IsTangFamily W₁ :=
    IsTangFamily.affineTime (hv.comp ⟨Prod.fst, continuous_fst⟩) a b ha
  have h₁e : ∀ q, EndsAt (γ q.1) (W₁ q) := fun q e z hz ↦ by
    obtain ⟨z', hz', rfl⟩ := Option.map_eq_some_iff.1 hz
    exact hγ q.1 _ z' hz'
  have h₁0 : ∀ s, W₁ (s, 0) = v s := fun s ↦ by
    change (v s).affineTime (a (s, 0)) (b (s, 0)) = v s
    rw [(hab0 s).1, (hab0 s).2, TangMember.affineTime_one]
  have h₁F : ∀ j ∈ F, ∀ (s : ExtSimplex l) (t : I), s.1 j = 0 → W₁ (s, t) = v s :=
    fun j hj s t hs ↦ by
      change (v s).affineTime (a (s, t)) (b (s, t)) = v s
      rw [(habF j hj s t hs).1, (habF j hj s t hs).2, TangMember.affineTime_one]
  have hF₁ : IsSmoothOnFaces n F fun s ↦ (W₁ (s, 1)).base :=
    IsSmoothOnFaces.congr hF fun j hj s hs ↦ congrArg TangMember.base (h₁F j hj s 1 hs)
  have hv₁ : IsTangFamily fun s ↦ W₁ (s, 1) := hW₁.comp ⟨fun s ↦ (s, 1), by fun_prop⟩
  -- inner ends
  obtain ⟨B₂, hB₂, h₂0, h₂r, h₂s, h₂part, h₂F⟩ :=
    exists_smoothInnerEnds hv₁.isMemberFamily h₁r hF₁ h₁s
  let W₂ : ExtSimplex l × I → TangMember π K := fun q ↦ ⟨B₂ q, (W₁ (q.1, 1)).label⟩
  have hW₂ : IsTangFamily W₂ :=
    (hv₁.comp ⟨Prod.fst, continuous_fst⟩).congr_part hB₂ h₂part
  have h₂0' : ∀ s, W₂ (s, 0) = W₁ (s, 1) := fun s ↦ TangMember.ext (h₂0 s) rfl
  have h₂F' : ∀ j ∈ F, ∀ (s : ExtSimplex l) (t : I), s.1 j = 0 → W₂ (s, t) = W₁ (s, 1) :=
    fun j hj s t hs ↦ TangMember.ext (h₂F j hj s t hs) rfl
  have hF₂ : IsSmoothOnFaces n F fun s ↦ (W₂ (s, 1)).base :=
    IsSmoothOnFaces.congr hF₁ fun j hj s hs ↦ congrArg TangMember.base (h₂F' j hj s 1 hs)
  -- smooth intervals
  obtain ⟨W₃, hW₃, h₃e, h₃0, h₃s, h₃r, h₃F⟩ := exists_endSmoothing_of_smoothIntervals F _
    (hW₂.comp ⟨fun s ↦ (s, 1), by fun_prop⟩) h₂r hF₂ h₂s fun s ↦ h₁e (s, 1)
  -- one after the other
  obtain ⟨W₁₂, hW₁₂, h0, h1, hmem⟩ := exists_concat (IsFam := fun _ _ u ↦ IsTangFamily u)
    (fun h φ ↦ h.comp φ) IsTangFamily.of_closedCover hW₁ hW₂ h₂0'
  obtain ⟨W, hW, hW0, hW1, hWmem⟩ := exists_concat (IsFam := fun _ _ u ↦ IsTangFamily u)
    (fun h φ ↦ h.comp φ) IsTangFamily.of_closedCover hW₁₂ hW₃
    fun s ↦ (h₃0 s).trans (h1 s).symm
  have hcases : ∀ s t, ∃ t', W (s, t) = W₁ (s, t') ∨ W (s, t) = W₂ (s, t') ∨
      W (s, t) = W₃ (s, t') := fun s t ↦ by
    obtain ⟨t', h | h⟩ := hWmem s t
    · obtain ⟨t'', h' | h'⟩ := hmem s t'
      · exact ⟨t'', Or.inl (h.trans h')⟩
      · exact ⟨t'', Or.inr (Or.inl (h.trans h'))⟩
    · exact ⟨t', Or.inr (Or.inr h)⟩
  refine ⟨W, hW, fun q ↦ ?_, fun s ↦ by rw [hW0, h0, h₁0], ?_, ?_, fun j hj s t hs ↦ ?_⟩
  · obtain ⟨t', h | h | h⟩ := hcases q.1 q.2 <;> rw [show W q = _ from h]
    exacts [h₁e (q.1, t'), h₁e (q.1, 1), h₃e (q.1, t')]
  · simpa only [hW1] using h₃s
  · simpa only [hW1] using h₃r
  · have hA : ∀ t, W₁ (s, t) = v s := fun t ↦ h₁F j hj s t hs
    obtain ⟨t', h | h | h⟩ := hcases s t <;> rw [h]
    · exact hA t'
    · exact (h₂F' j hj s t' hs).trans (hA 1)
    · exact (h₃F j hj s t' hs).trans ((h₂F' j hj s 1 hs).trans (hA 1))

end HigherFusion

end
