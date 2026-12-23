import Canon.CobordismProgram.Wall.Proofs.Continuous.Smoothing

/-!
# Smooth families crossing the wall model continuous ones

Framed members crossing the wall form a model of families: the continuous families are those of
such members, the smooth ones come from tuples of bordisms and are exact along the wall, and the
roomy ones have room for the cuts and along the wall.  So restriction from smooth exact families
over extended simplices to continuous families over topological simplices is a weak equivalence.

## Main definitions

* `CobordismProgram.Wall.wallModel`: the model.
-/

open Set HigherBord

noncomputable section

namespace CobordismProgram.Wall

variable {n m : ℕ} {k : Fin (n + 1) → ℕ}

/-- Shrinking keeps members of families crossing the wall. -/
theorem IsWallMember.shrink {P : Type} [TopologicalSpace P] {v : P → FramedMember (n + 1) m k}
    (hv : IsFramedMemberFamily v) {s : P} (h : IsWallMember (v s)) (θ : ℝ) :
    IsWallMember ((v s).shrink θ) :=
  ⟨h.positive, cutsWall_shrink hv.isMemberFamily h.cutsWall θ⟩

variable (n m k) in
/-- The model of families of framed members crossing the wall; the smooth ones are exact. -/
def wallModel : FamilyModel where
  Member := FramedMember (n + 1) m k
  IsFamily v := IsFramedMemberFamily v ∧ ∀ s, IsWallMember (v s)
  isFamily_comp hv φ := ⟨hv.1.comp φ, fun s ↦ hv.2 (φ s)⟩
  isFamily_glue C hC hcov hv :=
    ⟨.of_closedCover C hC hcov fun j ↦ (hv j).1, fun s ↦
      let ⟨j, hj⟩ := hcov s; (hv j).2 ⟨s, hj⟩⟩
  IsSmooth {l} v := (IsFramedMemberFamily v ∧ ∀ s, IsWallMember (v s)) ∧
    (∃ p : StablePBordTuple (n + 1) (n + 1) m k l, p.toFamily.member = fun s ↦ (v s).base) ∧
      ∀ s, IsExactMember (v s)
  isFamily_of_isSmooth hv := hv.1
  isSmooth_comp := fun ⟨hv, ⟨p, hp⟩, he⟩ f ↦
    ⟨⟨hv.1.comp ⟨_, ExtSimplex.continuous_map f⟩, fun s ↦ hv.2 _⟩, ⟨p.spatial f, by
      rw [StablePBordTuple.toFamily_spatial, ParamFamily.member_pull, hp]
      rfl⟩, fun s ↦ he _⟩
  IsRoomy v := IsRoomyFamily (fun s ↦ (v s).base) ∧ IsWallRoomy fun s ↦ (v s).base
  isRoomy_comp hv φ := ⟨hv.1.comp φ, hv.2.comp φ⟩
  isRoomy_glue C hC hcov hv :=
    ⟨.of_closedCover C hC hcov fun j ↦ (hv j).1, .of_closedCover C hC hcov fun j ↦ (hv j).2⟩
  shrink := FramedMember.shrink
  shrink_zero μ := FramedMember.ext (FamilyMember.shrink_zero μ.base) rfl
  isFamily_shrink hv θ := ⟨hv.1.shrink θ, fun s ↦ (hv.2 s).shrink hv.1 (θ s)⟩
  isSmooth_shrink := fun ⟨hv, ⟨p, hp⟩, he⟩ c ↦
    ⟨⟨hv.1.shrink (FamilyModel.affineMap c), fun s ↦ (hv.2 s).shrink hv.1 _⟩, by
      obtain ⟨q, hq⟩ := p.exists_shrink c
      refine ⟨q, hq.trans (funext fun s ↦ ?_)⟩
      show (p.toFamily.member s).shrink _ = _
      rw [congrFun hp s]
      rfl, he⟩
  isRoomy_shrink_one hv := ⟨hv.1.isMemberFamily.isRoomyFamily_shrink_one,
    isWallRoomy_shrink_one hv.1.isMemberFamily fun s ↦ (hv.2 s).cutsWall⟩
  isRoomy_shrink hv hr θ := ⟨hv.1.isMemberFamily.isRoomyFamily_shrink hr.1 θ, fun s₀ ↦
    (hr.2 s₀).imp fun _ h ↦
      ⟨h.1, h.2.mono fun s hs ↦ cutsWall_shrink hv.1.isMemberFamily hs (θ s)⟩⟩
  exists_smoothing {l v} F hv hr hF := by
    have hFexact : ∀ j ∈ F, ∀ s : ExtSimplex l, s.1 j = 0 → IsExactMember (v s) := by
      intro j hj s hs
      obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := by
        rcases l with _ | l'
        · exact absurd (s.2.symm.trans ((Fin.sum_univ_one _).trans
            (Fin.fin_one_eq_zero j ▸ hs))) one_ne_zero
        · exact ⟨l', rfl⟩
      obtain ⟨t, ht, -⟩ := ExtSimplex.exists_map_eq (Fin.succAboveOrderEmb j).injective s
        fun i hi ↦ by
          obtain rfl : i = j := by_contra fun h ↦ hi (Fin.exists_succAbove_eq h)
          exact hs
      exact ht ▸ (hF j hj l' (Fin.succAboveOrderEmb j).toOrderHom
        fun ⟨i, hi⟩ ↦ Fin.succAbove_ne j i hi).2.2 t
    obtain ⟨W, hW, hWm, h0, hs1, he, hr1, hw1, hfix⟩ :=
      exists_wallSmoothing F v hv.1 hv.2 hr.1 hr.2
        (fun j hj l' f hf ↦ (hF j hj l' f hf).2.1) hFexact
    exact ⟨W, ⟨hW, hWm⟩, h0,
      ⟨⟨hW.comp ⟨fun s ↦ (s, 1), by fun_prop⟩, fun s ↦ hWm _⟩, hs1, he⟩, ⟨hr1, hw1⟩, hfix⟩

end CobordismProgram.Wall
