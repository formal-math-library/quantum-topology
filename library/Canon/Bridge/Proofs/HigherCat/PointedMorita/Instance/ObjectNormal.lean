import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.CompanionTwist
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.ObjectData
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.SnakeAlgebra

/-!
# Duals of an object from invertible snakes

When the two vertical snakes of an object with companions are only invertible, the coevaluation
is followed by the inverse of the first snake.  Its binding squares are pasted with an invertible
square over the difference, which exists because a composite of the companions is the identity up
to a globular isomorphism.  The companions and their unit composite do not change.

## Main results

* `HigherCat.PointedMorita.ObjectCompanions.exists_objectDuals`: the dual with exact yankings.
-/

universe u

open CategoryTheory Simplicial

namespace HigherCat.PointedMorita

namespace SquareData

variable {C : SquareData.{u}} {n : ℕ}

/-- A left inverse is equal to a right inverse. -/
theorem eq_of_comp_eq_one {f g x : C.Mor n} (h : C.tgt g = C.src f) (k : C.tgt f = C.src x)
    (e : C.comp g f h = C.one (C.src g)) (e' : C.comp f x k = C.one (C.src f)) : g = x :=
  calc g = C.comp g (C.comp f x k) (h.trans (C.src_comp _ _ _).symm) := by
        rw [C.comp_congr rfl e', C.comp_one']
    _ = C.comp (C.comp g f h) x ((C.tgt_comp _ _ _).trans k) := (C.assoc _ _ _ _ _).symm
    _ = x := by rw [C.comp_congr e rfl, C.one_comp']

end SquareData

namespace ObjectCompanions

open SquareData

variable {C : SquareCalculus.{u}} {P : PathClass C} {B : C.Ob 0} (L : ObjectCompanions P B)

/-- The pairing of an object and its partner. -/
def pairing : Pairing C.toSquareData 0 :=
  ⟨B, L.σB, L.e, L.c, L.src_e, L.tgt_e, L.src_c, L.tgt_c⟩

/-- Duals with the same companions. -/
theorem exists_objectDuals (h : C.IsIso L.pairing.snake) (h' : C.IsIso L.pairing.snake') :
    ∃ D : ObjectDuals P B, D.σB = L.σB ∧ D.e = L.e ∧ D.e₁ = L.e₁ ∧ D.c₁ = L.c₁ := by
  obtain ⟨η, ηs, ηt, hη, eεη, hD⟩ := L.pairing.exists_isDual h h'
  change C.src η = B at ηs
  change C.tgt η = B at ηt
  have hy : (L.pairing.slideT η ηs ηt).snake = C.one B := hD.snake_eq
  have hy' : (L.pairing.slideT η ηs ηt).snake' = C.one L.σB := hD.snake'_eq
  set ε := L.pairing.snake
  have εη : C.tgt ε = C.src η := (Pairing.tgt_snake _).trans ηs.symm
  have hε : C.IsIso ε := h
  change C.comp ε η _ = C.one B at eεη
  have cη : C.tgt L.c = C.src (C.tenM (C.one L.σB) η) := by
    rw [L.tgt_c, C.src_tenM, C.src_one, ηs]
  -- the invertible square with sides `1` and `ε`
  have hfg : C.tgt (C.tenM (C.one B) L.c) = C.src (C.tenM L.e (C.one B)) := by
    simp only [C.tgt_tenM, C.src_tenM, C.tgt_one, C.src_one, L.tgt_c, L.src_e, C.ten_assoc]
  have hdeg : C.comp (C.degM 1 (C.tenM (C.one B) L.c)) (C.degM 1 (C.tenM L.e (C.one B)))
      (by rw [C.tgt_degM, C.src_degM, hfg]) = C.degM 1 ε :=
    (C.resM_comp _ _ _ hfg).symm
  have hf : C.degM 1 (C.tenM (C.one B) L.c) =
      C.tenM (C.one (C.deg 1 B)) (C.degM 1 L.c) := by
    rw [C.degM_tenM, C.degM_one]
  have hg : C.degM 1 (C.tenM L.e (C.one B)) =
      C.tenM (C.degM 1 L.e) (C.one (C.deg 1 B)) := by
    rw [C.degM_tenM, C.degM_one]
  have kB : C.tgt (C.one (C.deg 1 B)) = C.src (C.one (C.deg 1 B)) := by
    rw [C.tgt_one, C.src_one]
  obtain ⟨a, as, at', hai, a₀, a₁⟩ := C.exists_isIso_side (x := B)
    (y := C.ten B (C.ten L.σB B)) (f := C.tenM (C.one B) L.c)
    (g := C.tenM L.e (C.one B))
    (by simp only [C.src_tenM, C.src_one, L.src_c, C.ten_unit])
    (by simp only [C.tgt_tenM, C.tgt_one, L.tgt_c])
    (by simp only [C.tgt_tenM, C.tgt_one, L.tgt_e, C.unit_ten]) hfg hε
    (h₁ := C.ten (C.deg 1 B) L.c₁) (h₂ := C.ten L.e₁ (C.deg 1 B))
    (p := C.tenM (C.one (C.deg 1 B)) L.bc) (p' := C.tenM (C.one (C.deg 1 B)) L.bc')
    (q := C.tenM L.b (C.one (C.deg 1 B))) (q' := C.tenM L.b' (C.one (C.deg 1 B)))
    (by simp only [C.src_tenM, C.src_one, L.src_bc])
    (by simp only [C.tgt_tenM, C.tgt_one, L.tgt_bc, C.deg_ten])
    (by simp only [C.resM_tenM, C.resM_one, C.res_deg, C.deg_zero, L.bc₀])
    (by simp only [C.resM_tenM, C.resM_one, C.res_deg, C.deg_zero, L.bc₁, C.tenM_one])
    (by simp only [C.src_tenM, C.src_one, L.src_bc', C.ten_unit])
    (by simp only [C.tgt_tenM, C.tgt_one, L.tgt_bc'])
    (by simp only [C.resM_tenM, C.resM_one, C.res_deg, C.deg_zero, L.bc'₀, C.tenM_one, C.ten_unit])
    (by simp only [C.resM_tenM, C.resM_one, C.res_deg, C.deg_zero, L.bc'₁])
    (by simp only [C.src_tenM, C.src_one, L.src_b])
    (by simp only [C.tgt_tenM, C.tgt_one, L.tgt_b, C.unit_ten])
    (by simp only [C.resM_tenM, C.resM_one, C.res_deg, C.deg_zero, L.b₀])
    (by simp only [C.src_tenM, C.src_one, L.src_b', C.deg_ten, C.ten_assoc])
    (by simp only [C.tgt_tenM, C.tgt_one, L.tgt_b'])
    (by simp only [C.resM_tenM, C.resM_one, C.res_deg, C.deg_zero, L.b'₀, C.tenM_one, C.ten_assoc])
    (by simp only [C.resM_tenM, C.resM_one, C.res_deg, C.deg_zero, L.b'₁])
    (fun h k => by
      obtain ⟨i, ki, hi, ei⟩ := L.pasting_bc (by rw [L.tgt_bc', L.src_bc])
      have k₁ : C.tgt (C.tenM (C.one (C.deg 1 B)) i) =
          C.src (C.degM 1 (C.tenM (C.one B) L.c)) := by
        simp only [hf, C.tgt_tenM, C.src_tenM, C.tgt_one, C.src_one, ki]
      have e : C.comp _ _ h = C.comp _ _ k₁ :=
        (C.tenM_comp _ _ _ _ kB (by rw [L.tgt_bc', L.src_bc])).symm.trans
          ((congrArg₂ C.tenM (C.one_comp' kB) ei).trans ((congrArg (C.tenM · _)
            (C.one_comp' kB).symm).trans ((C.tenM_comp _ _ _ _ kB ki).trans
              (C.comp_congr rfl hf.symm _))))
      rw [C.comp_congr e rfl k, C.assoc _ _ _ k₁ (by rw [C.tgt_degM, C.src_degM, hfg]),
        C.comp_congr rfl hdeg]
      exact ((C.isIso_one _).tenM hi).comp (hε.resM _) _)
    (fun h k => by
      obtain ⟨j, kj, hj, ej⟩ := L.pasting_b (by rw [L.tgt_b', L.src_b])
      have k₁ : C.tgt (C.degM 1 (C.tenM L.e (C.one B))) =
          C.src (C.tenM j (C.one (C.deg 1 B))) := by
        simp only [hg, C.tgt_tenM, C.src_tenM, C.tgt_one, C.src_one, kj]
      have e : C.comp _ _ h = C.comp _ _ k₁ :=
        (C.tenM_comp _ _ _ _ (by rw [L.tgt_b', L.src_b]) kB).symm.trans
          ((congrArg₂ C.tenM ej (C.one_comp' kB)).trans ((congrArg (C.tenM _)
            (C.one_comp' kB).symm).trans ((C.tenM_comp _ _ _ _ kj kB).trans
              (C.comp_congr hg.symm rfl _))))
      rw [C.comp_congr rfl e k, ← C.assoc _ _ _ (by rw [C.tgt_degM, C.src_degM, hfg]) k₁,
        C.comp_congr hdeg rfl]
      exact (hε.resM _).comp (hj.tenM (C.isIso_one _)) _)
    L.hasUnitPath.hasUnitComposite
  -- whiskered by the second chain and composed with the companion
  let s := C.tenM (C.one (C.deg 1 L.σB)) a
  have hc₁ : C.res (vtx ![1]) L.c₁ = C.ten L.σB B := by
    rw [← L.src_bc, ← C.src_resM, L.bc₁, C.src_one]
  have hc₀ : C.res (vtx ![0]) L.c₁ = C.unit 0 := by
    rw [← L.src_bc, ← C.src_resM, L.bc₀, L.src_c]
  have edge₁ : C.res (vtx ![0, 1]) (C.res (vtx ![0, 1, 1]) L.c₁) = L.c₁ := by
    rw [C.res_res, vtx_comp_vtx]
    exact (congrArg (C.res · L.c₁) (by decide : vtx (m := 1) (n := 1) _ _ = 𝟙 _)).trans (C.res_id _)
  have edge₂ : C.res (vtx ![1, 2]) (C.res (vtx ![0, 1, 1]) L.c₁) =
      C.ten (C.deg 1 L.σB) (C.deg 1 B) := by
    rw [C.res_res, C.res_eq_deg _ (vtx ![1]) (by decide), hc₁, C.deg_ten]
  have s₀ : C.resM (vtx ![0]) s = C.one (C.ten L.σB B) := by
    simp only [s, C.resM_tenM, C.resM_one, C.res_deg, C.deg_zero, a₀, C.tenM_one]
  have s₁ : C.resM (vtx ![1]) s = C.tenM (C.one L.σB) ε := by
    simp only [s, C.resM_tenM, C.resM_one, C.res_deg, C.deg_zero, a₁]
    rfl
  obtain ⟨W, Ws, Wt, W₁, W₂⟩ := C.exists_lift isCover_two (C.res (vtx ![0, 1, 1]) L.c₁)
    (C.res (vtx ![0, 1, 1]) L.c₁) (C.one L.c₁) s
    (by rw [C.src_one, edge₁]) (by rw [C.tgt_one, edge₁])
    (by rw [edge₂, C.src_tenM, C.src_one, as]) (by rw [edge₂, C.tgt_tenM, C.tgt_one, at'])
    (by rw [C.resM_one, hc₁, s₀])
  have hW : C.IsIso W :=
    C.isIso_of_cover isCover_two _ (W₁ ▸ C.isIso_one _) (W₂ ▸ (C.isIso_one _).tenM hai)
  let V := C.resM (vtx ![0, 2]) W
  have edge₃ : C.res (vtx ![0, 2]) (C.res (vtx ![0, 1, 1]) L.c₁) = L.c₁ := by
    rw [C.res_res, vtx_comp_vtx]
    exact (congrArg (C.res · L.c₁) (by decide : vtx (m := 1) (n := 1) _ _ = 𝟙 _)).trans (C.res_id _)
  have Vs : C.src V = L.c₁ := by rw [C.src_resM, Ws, edge₃]
  have Vt : C.tgt V = L.c₁ := by rw [C.tgt_resM, Wt, edge₃]
  have V₀ : C.resM (vtx ![0]) V = C.one (C.unit 0) := by
    have e := congrArg (C.resM (vtx ![0])) W₁
    rw [C.resM_one, hc₀, C.resM_resM] at e
    rw [C.resM_resM]
    exact (congrArg (C.resM · W) (by decide)).trans e
  have V₁ : C.resM (vtx ![1]) V = C.tenM (C.one L.σB) ε := by
    have e := congrArg (C.resM (vtx ![1])) W₂
    rw [s₁, C.resM_resM] at e
    rw [C.resM_resM]
    exact (congrArg (C.resM · W) (by decide)).trans e
  -- the new coevaluation and binding squares
  obtain ⟨V', hV', hV't, hV'i, eV', -⟩ := (hW.resM (vtx ![0, 2])).exists_inv
  have V's : C.src V' = L.c₁ := hV'.symm.trans Vt
  replace hV't : C.tgt V' = L.c₁ := hV't.trans Vs
  have V'₀ : C.resM (vtx ![0]) V' = C.one (C.unit 0) := by
    have e := congrArg (C.resM (vtx ![0])) eV'
    rw [C.resM_one, Vs, hc₀] at e
    obtain ⟨h', e'⟩ := resM_comp_eq (vtx ![0]) hV' V₀ rfl
    exact (C.one_comp' h').symm.trans (e'.symm.trans e)
  have e₁ : ∀ k, C.comp V' V k = C.one L.c₁ := fun k => by
    obtain ⟨g, k₁, k₂, eg, eg'⟩ := hW.resM (vtx ![0, 2])
    obtain rfl : g = V' := eq_of_comp_eq_one k₂ hV' (by rw [eg', ← k₁]) eV'
    rw [eg', Vt]
  have εs : C.src ε = B := Pairing.src_snake _
  have hεη : C.tgt (C.tenM (C.one L.σB) ε) = C.src (C.tenM (C.one L.σB) η) := by
    rw [C.tgt_tenM, C.src_tenM, C.tgt_one, C.src_one, εη]
  have eσ : ∀ k, C.comp (C.tenM (C.one L.σB) ε) (C.tenM (C.one L.σB) η) k =
      C.one (C.ten L.σB B) := fun k => by
    rw [← C.tenM_one_comp _ _ _ εη, eεη, C.tenM_one]
  have V'₁ : C.resM (vtx ![1]) V' = C.tenM (C.one L.σB) η := by
    obtain ⟨k, e⟩ := resM_comp_eq (vtx ![1]) (hV't.trans Vs.symm) rfl V₁
    rw [e₁, C.resM_one, hc₁] at e
    refine eq_of_comp_eq_one k hεη (e.symm.trans ?_) ?_
    · rw [C.src_resM, V's, hc₁]
    · rw [eσ, C.src_tenM, C.src_one, εs]
  have kη : C.tgt L.bc = C.src (C.degM 1 (C.tenM (C.one L.σB) η)) := by
    rw [L.tgt_bc, C.src_degM, C.src_tenM, C.src_one, ηs]
  have kV : C.tgt V = C.src (C.comp L.bc _ kη) := by rw [C.src_comp, L.src_bc, Vt]
  have kV' : C.tgt L.bc' = C.src V' := by rw [L.tgt_bc', V's]
  refine ⟨{
    L with
    c := C.comp L.c _ cη
    src_c := (C.src_comp _ _ _).trans L.src_c
    tgt_c := by rw [C.tgt_comp, C.tgt_tenM, C.tgt_one, ηt]
    yanking := fun _ => hy, yanking' := fun _ => hy'
    bc := C.comp V (C.comp L.bc _ kη) kV, bc' := C.comp L.bc' V' kV'
    src_bc := (C.src_comp _ _ _).trans Vs
    tgt_bc := by rw [C.tgt_comp, C.tgt_comp, C.tgt_degM, C.tgt_tenM, C.tgt_one, ηt]
    bc₀ := ?_, bc₁ := ?_
    src_bc' := (C.src_comp _ _ _).trans L.src_bc'
    tgt_bc' := (C.tgt_comp _ _ _).trans hV't
    bc'₀ := C.resM_comp_eq_one _ kV' L.bc'₀ V'₀
    bc'₁ := ?_
    pasting_bc := fun h => ?_ }, rfl, rfl, rfl, rfl⟩
  · obtain ⟨h, e⟩ := resM_comp_eq (vtx ![0]) kη L.bc₀ ((C.resM_degM _ _).trans (C.degM_zero _))
    obtain ⟨h', e'⟩ := resM_comp_eq (vtx ![0]) kV V₀ e
    rw [e', C.one_comp']
  · obtain ⟨h, e⟩ := resM_comp_eq (vtx ![1]) kη L.bc₁ ((C.resM_degM _ _).trans (C.degM_zero _))
    obtain ⟨h', e'⟩ := resM_comp_eq (vtx ![1]) kV V₁ (e.trans (C.one_comp' h))
    rw [e', eσ]
  · obtain ⟨h', e'⟩ := resM_comp_eq (vtx ![1]) kV' L.bc'₁ V'₁
    exact e'
  obtain ⟨i, ki, hi, ei⟩ := L.pasting_bc (by rw [L.tgt_bc', L.src_bc])
  refine ⟨i, ki.trans (by rw [C.src_degM, C.src_degM, C.src_comp]), hi, ?_⟩
  have kk : C.tgt V' = C.src V := hV't.trans Vs.symm
  rw [C.assoc L.bc' V' _ kV' (by rw [C.src_comp]; exact kk),
    C.comp_congr rfl ((C.assoc V' V _ kk kV).symm.trans
      ((C.comp_congr (e₁ _) rfl _).trans (C.one_comp' _))),
    ← C.assoc L.bc' L.bc _ (by rw [L.tgt_bc', L.src_bc]) kη, C.comp_congr ei rfl,
    C.assoc _ _ _ ki (by rw [C.tgt_degM, C.src_degM, cη])]
  exact C.comp_congr rfl (C.resM_comp _ _ _ cη).symm _

end ObjectCompanions

end HigherCat.PointedMorita
