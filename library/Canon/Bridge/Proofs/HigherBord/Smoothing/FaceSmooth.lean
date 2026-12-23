import Canon.Bridge.Proofs.HigherBord.Comparison.Model
import Canon.Bridge.Proofs.HigherBord.Smoothing.Hyperplanes

/-!
# Families which are smooth on faces

A family over an extended simplex which is smooth on the faces avoiding some vertices has its end
points smooth along smooth maps into their hyperplanes; deformations of families are composed.

## Main results

* `HigherBord.exists_face_lift`
* `HigherBord.contDiff_endpoint_comp`
* `HigherBord.IsMemberFamily.concat`
-/

open Set
open scoped ContDiff

namespace HigherBord

variable {n d m l : ℕ} {k : Fin d → ℕ}

/-- A family over an extended simplex is smooth on the faces avoiding the vertices in `F`. -/
def IsSmoothOnFaces (n : ℕ) (F : Finset (Fin (l + 1)))
    (v : ExtSimplex l → FamilyMember d m k) : Prop :=
  ∀ j ∈ F, ∀ (l' : ℕ) (f : Fin (l' + 1) →o Fin (l + 1)), j ∉ range f →
    ∃ p : StablePBordTuple n d m k l', p.toFamily.member = v ∘ ExtSimplex.map f

/-- A family with the same members on the hyperplanes is smooth on the same faces. -/
theorem IsSmoothOnFaces.congr {F : Finset (Fin (l + 1))} {v w : ExtSimplex l → FamilyMember d m k}
    (hv : IsSmoothOnFaces n F v) (h : ∀ j ∈ F, ∀ s : ExtSimplex l, s.1 j = 0 → w s = v s) :
    IsSmoothOnFaces n F w := fun j hj l' f hf ↦ by
  obtain ⟨p, hp⟩ := hv j hj l' f hf
  exact ⟨p, hp.trans (funext fun t ↦
    (h j hj _ (ExtSimplex.map_eq_zero_of_notMem_range t hf)).symm)⟩

/-- A smooth map into a face hyperplane lifts smoothly to the face. -/
theorem exists_face_lift {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {j : Fin (l + 1)}
    {γ : X → ExtSimplex l} (hγ : ContDiff ℝ ∞ fun x ↦ (γ x).1) (hγj : ∀ x, (γ x).1 j = 0) :
    ∃ (l' : ℕ) (f : Fin (l' + 1) →o Fin (l + 1)) (γ' : X → ExtSimplex l'), j ∉ range f ∧
      ContDiff ℝ ∞ (fun x ↦ (γ' x).1) ∧ ∀ x, ExtSimplex.map f (γ' x) = γ x := by
  rcases l with _ | l'
  · exact absurd ((γ 0).2.symm.trans ((Fin.sum_univ_one _).trans
      (Fin.fin_one_eq_zero j ▸ hγj 0))) one_ne_zero
  · have hf : Function.Injective (Fin.succAboveOrderEmb j).toOrderHom :=
      (Fin.succAboveOrderEmb j).injective
    choose γ' h1 h2 using fun x ↦ ExtSimplex.exists_map_eq hf (γ x) fun i hi ↦ by
      obtain rfl : i = j := by
        by_contra h
        exact hi (Fin.exists_succAbove_eq h)
      exact hγj x
    refine ⟨l', (Fin.succAboveOrderEmb j).toOrderHom, γ',
      fun ⟨i, hi⟩ ↦ Fin.succAbove_ne j i hi, ?_, h1⟩
    rw [show (fun x ↦ (γ' x).1) = fun x i ↦ (γ x).1 (j.succAbove i) from funext h2]
    exact contDiff_pi.2 fun i ↦ (contDiff_apply ℝ ℝ _).comp hγ

/-- The end points of a family which is smooth on faces are smooth along smooth maps into their
hyperplanes. -/
theorem contDiff_endpoint_comp {F : Finset (Fin (l + 1))} {v : ExtSimplex l → FamilyMember d m k}
    (hv : IsSmoothOnFaces n F v) {j : Fin (l + 1)} (hj : j ∈ F) {γ : (Fin l → ℝ) → ExtSimplex l}
    (hγ : ContDiff ℝ ∞ fun x ↦ (γ x).1) (hγj : ∀ x, (γ x).1 j = 0) (i : Fin d)
    (t : Fin (k i + 1)) :
    ContDiff ℝ ∞ (fun x ↦ (v (γ x)).lo i t) ∧ ContDiff ℝ ∞ (fun x ↦ (v (γ x)).hi i t) := by
  obtain ⟨l', f, γ', hf, hγ', hlift⟩ := exists_face_lift hγ hγj
  obtain ⟨p, hp⟩ := hv j hj l' f hf
  have h : ∀ x, v (γ x) = p.toFamily.member (γ' x) := fun x ↦ by
    rw [hp, Function.comp_apply, hlift]
  simp only [h]
  exact ⟨((p.1.1 i).smooth_a t).contDiff_comp hγ', ((p.1.1 i).smooth_b t).contDiff_comp hγ'⟩

/-- For a notion of family which pulls back and is local for finite closed covers, two
deformations of which the second starts at the end of the first compose. -/
theorem exists_concat {M : Type} {IsFam : ∀ (Q : Type) [TopologicalSpace Q], (Q → M) → Prop}
    (hcomp : ∀ {Q Q' : Type} [TopologicalSpace Q] [TopologicalSpace Q'] {v : Q → M},
      IsFam Q v → ∀ φ : C(Q', Q), IsFam Q' (v ∘ φ))
    (hcover : ∀ {Q ι : Type} [TopologicalSpace Q] [Finite ι] {v : Q → M} (C : ι → Set Q),
      (∀ j, IsClosed (C j)) → (∀ x, ∃ j, x ∈ C j) → (∀ j, IsFam (C j) fun x ↦ v x) → IsFam Q v)
    {P : Type} [TopologicalSpace P] {W₁ W₂ : P × unitInterval → M} (h₁ : IsFam _ W₁)
    (h₂ : IsFam _ W₂) (h : ∀ s, W₂ (s, 0) = W₁ (s, 1)) :
    ∃ W : P × unitInterval → M, IsFam _ W ∧
      (∀ s, W (s, 0) = W₁ (s, 0)) ∧ (∀ s, W (s, 1) = W₂ (s, 1)) ∧
      ∀ s t, ∃ t', W (s, t) = W₁ (s, t') ∨ W (s, t) = W₂ (s, t') := by
  let a : C(P × unitInterval, P × unitInterval) :=
    ⟨fun q ↦ (q.1, projIcc 0 1 zero_le_one (2 * (q.2 : ℝ))), by fun_prop⟩
  let b : C(P × unitInterval, P × unitInterval) :=
    ⟨fun q ↦ (q.1, projIcc 0 1 zero_le_one (2 * (q.2 : ℝ) - 1)), by fun_prop⟩
  let W : P × unitInterval → M :=
    fun q ↦ if (q.2 : ℝ) ≤ 1 / 2 then W₁ (a q) else W₂ (b q)
  let C : Bool → Set (P × unitInterval) := fun o ↦
    bif o then {q | (q.2 : ℝ) ≤ 1 / 2} else {q | 1 / 2 ≤ (q.2 : ℝ)}
  refine ⟨W, hcover C ?_ ?_ ?_, fun s ↦ ?_, fun s ↦ ?_, fun s t ↦ ?_⟩
  · rintro (_ | _)
    · exact isClosed_le continuous_const (by fun_prop)
    · exact isClosed_le (by fun_prop) continuous_const
  · intro q
    rcases le_total (q.2 : ℝ) (1 / 2) with hq | hq
    exacts [⟨true, hq⟩, ⟨false, hq⟩]
  · rintro (_ | _)
    · rw [show (fun x : C false ↦ W x) =
          W₂ ∘ (b.comp ⟨Subtype.val, continuous_subtype_val⟩ : C(C false, P × unitInterval)) from
        funext fun x ↦ by
          have hx : 1 / 2 ≤ ((x.1).2 : ℝ) := x.2
          by_cases hle : ((x.1).2 : ℝ) ≤ 1 / 2
          · have he : ((x.1).2 : ℝ) = 1 / 2 := le_antisymm hle hx
            have ha : a x.1 = (x.1.1, 1) := Prod.ext rfl
              ((congrArg (projIcc 0 1 zero_le_one) (by rw [he]; norm_num)).trans
                (projIcc_right zero_le_one))
            have hb : b x.1 = (x.1.1, 0) := Prod.ext rfl
              ((congrArg (projIcc 0 1 zero_le_one) (by rw [he]; norm_num)).trans
                (projIcc_left zero_le_one))
            simp only [W, hle, if_true, ha]
            show _ = W₂ (b x.1)
            rw [hb, h]
          · simp only [W, hle, if_false]
            rfl]
      exact hcomp h₂ _
    · rw [show (fun x : C true ↦ W x) =
          W₁ ∘ (a.comp ⟨Subtype.val, continuous_subtype_val⟩ : C(C true, P × unitInterval)) from
        funext fun x ↦ if_pos x.2]
      exact hcomp h₁ _
  · have : a (s, 0) = (s, 0) := Prod.ext rfl
      ((congrArg (projIcc 0 1 zero_le_one) (by simp)).trans (projIcc_left zero_le_one))
    simp [W, this]
  · have : b (s, 1) = (s, 1) := Prod.ext rfl
      ((congrArg (projIcc 0 1 zero_le_one) (by norm_num)).trans (projIcc_right zero_le_one))
    simp [W, this]
    norm_num
  · by_cases hle : (t : ℝ) ≤ 1 / 2
    · exact ⟨(a (s, t)).2, Or.inl (if_pos hle)⟩
    · exact ⟨(b (s, t)).2, Or.inr (if_neg hle)⟩

/-- Two deformations of families of which the second starts at the end of the first compose. -/
theorem IsMemberFamily.concat {P : Type} [TopologicalSpace P]
    {W₁ W₂ : P × unitInterval → FamilyMember d m k} (h₁ : IsMemberFamily n W₁)
    (h₂ : IsMemberFamily n W₂) (h : ∀ s, W₂ (s, 0) = W₁ (s, 1)) :
    ∃ W : P × unitInterval → FamilyMember d m k, IsMemberFamily n W ∧
      (∀ s, W (s, 0) = W₁ (s, 0)) ∧ (∀ s, W (s, 1) = W₂ (s, 1)) ∧
      ∀ s t, ∃ t', W (s, t) = W₁ (s, t') ∨ W (s, t) = W₂ (s, t') :=
  exists_concat (IsFam := fun Q _ (v : Q → FamilyMember d m k) ↦ IsMemberFamily n v)
    (fun hv φ ↦ hv.comp φ) (fun C hC hcov hv ↦ IsMemberFamily.of_closedCover C hC hcov hv) h₁ h₂ h

end HigherBord
