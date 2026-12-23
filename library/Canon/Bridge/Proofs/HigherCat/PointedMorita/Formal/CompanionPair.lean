import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.SquareTools
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.ObjectData

/-!
# Pairs of companions

Vertical arrows `f : x → y` and `g : y → x` with composite the identity, each with a companion
edge and two binding squares.  The pastings along composites of the companions are then split,
and invertible when some composite is a unit composite.  Tensoring with points gives such a pair
again, and the duals of an object give two of them.

## Main definitions and results

* `HigherCat.PointedMorita.SquareCalculus.CompanionPair`, `.whisker`
* `HigherCat.PointedMorita.SquareCalculus.CompanionPair.isSplitEpi_long`, `.isIso_long`,
  `.isIso_long'`
* `HigherCat.PointedMorita.ObjectDuals.companionPair`, `.companionPair'`
-/

universe u

open CategoryTheory Simplicial

namespace HigherCat.PointedMorita

namespace SquareCalculus

open SquareData

variable (C : SquareCalculus.{u})

/-- Vertical arrows with composite the identity, their companions and binding squares. -/
structure CompanionPair (x y : C.Ob 0) (f g : C.Mor 0) (h₁ h₂ : C.Ob 1) (p p' q q' : C.Mor 1) :
    Prop where
  src_f : C.src f = x
  tgt_f : C.tgt f = y
  src_g : C.src g = y
  tgt_g : C.tgt g = x
  comp_eq : ∀ h, C.comp f g h = C.one x
  src_p : C.src p = h₁
  tgt_p : C.tgt p = C.deg 1 y
  p₀ : C.resM (vtx ![0]) p = f
  p₁ : C.resM (vtx ![1]) p = C.one y
  src_p' : C.src p' = C.deg 1 x
  tgt_p' : C.tgt p' = h₁
  p'₀ : C.resM (vtx ![0]) p' = C.one x
  p'₁ : C.resM (vtx ![1]) p' = f
  src_q : C.src q = h₂
  tgt_q : C.tgt q = C.deg 1 x
  q₀ : C.resM (vtx ![0]) q = g
  q₁ : C.resM (vtx ![1]) q = C.one x
  src_q' : C.src q' = C.deg 1 y
  tgt_q' : C.tgt q' = h₂
  q'₀ : C.resM (vtx ![0]) q' = C.one y
  q'₁ : C.resM (vtx ![1]) q' = g
  paste_p : ∀ h, ∃ (i : C.Mor 1) (k : C.tgt i = C.src (C.degM 1 f)),
    C.IsIso i ∧ C.comp p' p h = C.comp i (C.degM 1 f) k
  paste_q : ∀ h, ∃ (j : C.Mor 1) (k : C.tgt (C.degM 1 g) = C.src j),
    C.IsIso j ∧ C.comp q' q h = C.comp (C.degM 1 g) j k

namespace CompanionPair

variable {C} {x y : C.Ob 0} {f g : C.Mor 0} {h₁ h₂ : C.Ob 1} {p p' q q' : C.Mor 1}
  (D : C.CompanionPair x y f g h₁ h₂ p p' q q')

include D

/-- The arrows compose. -/
theorem tgt_f_eq : C.tgt f = C.src g :=
  D.tgt_f.trans D.src_g.symm

/-- The degenerate arrows compose to the identity. -/
theorem degM_comp (n : ℕ) :
    ∃ h, C.comp (C.degM n f) (C.degM n g) h = C.one (C.deg n x) := by
  refine ⟨by rw [C.tgt_degM, C.src_degM, D.tgt_f_eq], ?_⟩
  exact (C.resM_comp _ f g D.tgt_f_eq).symm.trans ((congrArg (C.resM _) (D.comp_eq _)).trans
    (C.resM_one _ x))

/-- The pasting of the first companion followed by the second arrow is invertible. -/
theorem isIso_paste_p (h k) : C.IsIso (C.comp (C.comp p' p h) (C.degM 1 g) k) := by
  obtain ⟨i, ki, hi, e⟩ := D.paste_p h
  obtain ⟨hd, ed⟩ := D.degM_comp 1
  rw [C.comp_congr e rfl k, C.assoc i _ _ ki hd, C.comp_congr rfl ed, C.comp_one']
  exact hi

/-- The first arrow followed by the pasting of the second companion is invertible. -/
theorem isIso_paste_q (h k) : C.IsIso (C.comp (C.degM 1 f) (C.comp q' q h) k) := by
  obtain ⟨j, kj, hj, e⟩ := D.paste_q h
  obtain ⟨hd, ed⟩ := D.degM_comp 1
  rw [C.comp_congr rfl e k, ← C.assoc _ _ j hd kj, C.comp_congr ed rfl, C.one_comp']
  exact hj

/-- A pasting along a composite of the companions becomes invertible after an arrow with identity
sides out of the identity. -/
theorem exists_isIso_comp_long (Z : C.Mor 2) (hpg : C.tgt p = C.src (C.degM 1 g))
    (Z₁ : C.resM (vtx ![0, 1]) Z = C.comp p (C.degM 1 g) hpg)
    (Z₂ : C.resM (vtx ![1, 2]) Z = q) :
    ∃ (l : C.Mor 1) (h : C.tgt l = C.src (C.resM (vtx ![0, 2]) Z)), C.src l = C.deg 1 x ∧
      C.resM (vtx ![0]) l = C.one x ∧ C.resM (vtx ![1]) l = C.one x ∧
      C.IsIso (C.comp l (C.resM (vtx ![0, 2]) Z) h) :=
  C.exists_isIso_comp_long_of_companions D.tgt_f_eq (D.comp_eq _)
    D.src_p D.src_p' D.tgt_p' D.p'₀ D.p'₁ D.src_q D.src_q' D.tgt_q' D.q'₀ D.q'₁ D.src_f D.tgt_f
    D.isIso_paste_p D.isIso_paste_q Z hpg Z₁ Z₂

/-- A pasting along a composite of the companions is split. -/
theorem isSplitEpi_long (Z : C.Mor 2) (hpg : C.tgt p = C.src (C.degM 1 g))
    (Z₁ : C.resM (vtx ![0, 1]) Z = C.comp p (C.degM 1 g) hpg)
    (Z₂ : C.resM (vtx ![1, 2]) Z = q) : C.IsSplitEpi (C.resM (vtx ![0, 2]) Z) := by
  obtain ⟨l, h, -, -, -, hl⟩ := D.exists_isIso_comp_long Z hpg Z₁ Z₂
  exact IsIso.isSplitEpi_right hl

/-- A pasting along a composite of the companions is invertible when some composite is a unit
composite. -/
theorem isIso_long (hK : C.HasUnitComposite x h₁ h₂) (Z : C.Mor 2) (Zt : C.tgt Z = C.deg 2 x)
    (hpg : C.tgt p = C.src (C.degM 1 g))
    (Z₁ : C.resM (vtx ![0, 1]) Z = C.comp p (C.degM 1 g) hpg)
    (Z₂ : C.resM (vtx ![1, 2]) Z = q) : C.IsIso (C.resM (vtx ![0, 2]) Z) :=
  C.isIso_long_of_companions D.tgt_f_eq (D.comp_eq _) D.src_p D.p₀ D.src_p' D.tgt_p' D.p'₀
    D.p'₁ D.src_q D.src_q' D.tgt_q' D.q'₀ D.q'₁ D.src_f D.tgt_f D.isIso_paste_p
    D.isIso_paste_q hK Z Zt hpg Z₁ Z₂

/-- A pasting into a composite of the companions is invertible when some composite is a unit
composite. -/
theorem isIso_long' (hK : C.HasUnitComposite x h₁ h₂) (Z' : C.Mor 2)
    (hfq : C.tgt (C.degM 1 f) = C.src q')
    (Z₁' : C.resM (vtx ![0, 1]) Z' = p')
    (Z₂' : C.resM (vtx ![1, 2]) Z' = C.comp (C.degM 1 f) q' hfq) :
    C.IsIso (C.resM (vtx ![0, 2]) Z') := by
  have hpg : C.tgt p = C.src (C.degM 1 g) := by rw [D.tgt_p, C.src_degM, D.src_g]
  obtain ⟨Z, Zs', Zt, Z₁, Z₂⟩ := C.exists_lift isCover_two (C.tgt Z') (C.deg 2 x)
    (C.comp p (C.degM 1 g) hpg) q
    (by rw [C.src_comp, D.src_p, ← C.tgt_resM, Z₁', D.tgt_p'])
    (by rw [C.tgt_comp, C.tgt_degM, D.tgt_g, C.res_deg])
    (by rw [D.src_q, ← C.tgt_resM, Z₂', C.tgt_comp, D.tgt_q'])
    (by rw [D.tgt_q, C.res_deg]) (by
      obtain ⟨h', e⟩ := resM_comp_eq (vtx (n := 1) ![1]) hpg D.p₁
        ((C.resM_degM _ g).trans (C.degM_zero g))
      rw [e, C.one_comp', D.q₀])
  have k : C.tgt Z' = C.src Z := Zs'.symm
  have hlong : C.IsIso (C.comp Z' Z k) := by
    refine C.isIso_of_cover isCover_two _ ?_ ?_
    · obtain ⟨h', e⟩ := resM_comp_eq (vtx ![0, 1]) k Z₁' Z₁
      rw [e, ← C.assoc p' p _ (by rw [D.tgt_p', D.src_p]) hpg]
      exact D.isIso_paste_p _ _
    · obtain ⟨h', e⟩ := resM_comp_eq (vtx ![1, 2]) k Z₂' Z₂
      rw [e, C.assoc _ q' q hfq (by rw [D.tgt_q', D.src_q])]
      exact D.isIso_paste_q _ _
  have e := C.resM_comp (vtx ![0, 2]) Z' Z k
  exact IsIso.of_comp_right (D.isIso_long hK Z Zt hpg Z₁ Z₂) (e ▸ hlong.resM (vtx ![0, 2]))

omit D in
/-- Tensoring the composite of two arrows with points. -/
theorem whisker_comp {n : ℕ} {u v : C.Mor n} (h : C.tgt u = C.src v) (s t : C.Ob n) :
    ∃ k, C.tenM (C.tenM (C.one s) (C.comp u v h)) (C.one t) =
      C.comp (C.tenM (C.tenM (C.one s) u) (C.one t)) (C.tenM (C.tenM (C.one s) v) (C.one t))
        k := by
  have h₁ : C.tgt (C.one s) = C.src (C.one s) := (C.tgt_one s).trans (C.src_one s).symm
  have h₂ : C.tgt (C.one t) = C.src (C.one t) := (C.tgt_one t).trans (C.src_one t).symm
  have h₃ : C.tgt (C.tenM (C.one s) u) = C.src (C.tenM (C.one s) v) := by
    rw [C.tgt_tenM, C.src_tenM, C.tgt_one, C.src_one, h]
  refine ⟨by rw [C.tgt_tenM, C.src_tenM, h₂, h₃], ?_⟩
  rw [← C.tenM_comp _ _ _ _ h₃ h₂, ← C.tenM_comp _ _ _ _ h₁ h, C.comp_one', C.comp_one']

/-- Tensoring with points on both sides. -/
theorem whisker (s t : C.Ob 0) :
    C.CompanionPair (C.ten (C.ten s x) t) (C.ten (C.ten s y) t)
      (C.tenM (C.tenM (C.one s) f) (C.one t)) (C.tenM (C.tenM (C.one s) g) (C.one t))
      (C.ten (C.ten (C.deg 1 s) h₁) (C.deg 1 t)) (C.ten (C.ten (C.deg 1 s) h₂) (C.deg 1 t))
      (C.tenM (C.tenM (C.one (C.deg 1 s)) p) (C.one (C.deg 1 t)))
      (C.tenM (C.tenM (C.one (C.deg 1 s)) p') (C.one (C.deg 1 t)))
      (C.tenM (C.tenM (C.one (C.deg 1 s)) q) (C.one (C.deg 1 t)))
      (C.tenM (C.tenM (C.one (C.deg 1 s)) q') (C.one (C.deg 1 t))) where
  src_f := by rw [C.src_tenM, C.src_tenM, C.src_one, C.src_one, D.src_f]
  tgt_f := by rw [C.tgt_tenM, C.tgt_tenM, C.tgt_one, C.tgt_one, D.tgt_f]
  src_g := by rw [C.src_tenM, C.src_tenM, C.src_one, C.src_one, D.src_g]
  tgt_g := by rw [C.tgt_tenM, C.tgt_tenM, C.tgt_one, C.tgt_one, D.tgt_g]
  comp_eq h := by
    obtain ⟨k, e⟩ := whisker_comp D.tgt_f_eq s t
    rw [D.comp_eq, C.tenM_one, C.tenM_one] at e
    exact e.symm
  src_p := by rw [C.src_tenM, C.src_tenM, C.src_one, C.src_one, D.src_p]
  tgt_p := by rw [C.tgt_tenM, C.tgt_tenM, C.tgt_one, C.tgt_one, D.tgt_p, C.deg_ten, C.deg_ten]
  p₀ := by simp only [C.resM_tenM, C.resM_one, C.res_deg, C.deg_zero, D.p₀]
  p₁ := by simp only [C.resM_tenM, C.resM_one, C.res_deg, C.deg_zero, D.p₁, C.tenM_one]
  src_p' := by rw [C.src_tenM, C.src_tenM, C.src_one, C.src_one, D.src_p', C.deg_ten, C.deg_ten]
  tgt_p' := by rw [C.tgt_tenM, C.tgt_tenM, C.tgt_one, C.tgt_one, D.tgt_p']
  p'₀ := by simp only [C.resM_tenM, C.resM_one, C.res_deg, C.deg_zero, D.p'₀, C.tenM_one]
  p'₁ := by simp only [C.resM_tenM, C.resM_one, C.res_deg, C.deg_zero, D.p'₁]
  src_q := by rw [C.src_tenM, C.src_tenM, C.src_one, C.src_one, D.src_q]
  tgt_q := by rw [C.tgt_tenM, C.tgt_tenM, C.tgt_one, C.tgt_one, D.tgt_q, C.deg_ten, C.deg_ten]
  q₀ := by simp only [C.resM_tenM, C.resM_one, C.res_deg, C.deg_zero, D.q₀]
  q₁ := by simp only [C.resM_tenM, C.resM_one, C.res_deg, C.deg_zero, D.q₁, C.tenM_one]
  src_q' := by rw [C.src_tenM, C.src_tenM, C.src_one, C.src_one, D.src_q', C.deg_ten, C.deg_ten]
  tgt_q' := by rw [C.tgt_tenM, C.tgt_tenM, C.tgt_one, C.tgt_one, D.tgt_q']
  q'₀ := by simp only [C.resM_tenM, C.resM_one, C.res_deg, C.deg_zero, D.q'₀, C.tenM_one]
  q'₁ := by simp only [C.resM_tenM, C.resM_one, C.res_deg, C.deg_zero, D.q'₁]
  paste_p h := by
    have hp : C.tgt p' = C.src p := D.tgt_p'.trans D.src_p.symm
    obtain ⟨i, ki, hi, e⟩ := D.paste_p hp
    obtain ⟨k₁, e₁⟩ := whisker_comp hp (C.deg 1 s) (C.deg 1 t)
    obtain ⟨k₂, e₂⟩ := whisker_comp ki (C.deg 1 s) (C.deg 1 t)
    rw [e] at e₁
    have hd : C.tenM (C.tenM (C.one (C.deg 1 s)) (C.degM 1 f)) (C.one (C.deg 1 t)) =
        C.degM 1 (C.tenM (C.tenM (C.one s) f) (C.one t)) := by
      rw [C.degM_tenM, C.degM_tenM, C.degM_one, C.degM_one]
    exact ⟨_, k₂.trans (congrArg C.src hd), ((C.isIso_one _).tenM hi).tenM (C.isIso_one _),
      e₁.symm.trans (e₂.trans (C.comp_congr rfl hd _))⟩
  paste_q h := by
    have hq : C.tgt q' = C.src q := D.tgt_q'.trans D.src_q.symm
    obtain ⟨j, kj, hj, e⟩ := D.paste_q hq
    obtain ⟨k₁, e₁⟩ := whisker_comp hq (C.deg 1 s) (C.deg 1 t)
    obtain ⟨k₂, e₂⟩ := whisker_comp kj (C.deg 1 s) (C.deg 1 t)
    rw [e] at e₁
    have hd : C.tenM (C.tenM (C.one (C.deg 1 s)) (C.degM 1 g)) (C.one (C.deg 1 t)) =
        C.degM 1 (C.tenM (C.tenM (C.one s) g) (C.one t)) := by
      rw [C.degM_tenM, C.degM_tenM, C.degM_one, C.degM_one]
    exact ⟨_, (congrArg C.tgt hd).symm.trans k₂,
      ((C.isIso_one _).tenM hj).tenM (C.isIso_one _),
      e₁.symm.trans (e₂.trans (C.comp_congr hd rfl _))⟩

end CompanionPair

end SquareCalculus

namespace ObjectDuals

open SquareData

variable {C : SquareCalculus.{u}} {P : PathClass C} {X : C.Ob 0} (D : ObjectDuals P X)

/-- The companions of the two arrows of the first yanking. -/
theorem companionPair :
    C.CompanionPair X (C.ten X (C.ten D.σB X)) (C.tenM (C.one X) D.c) (C.tenM D.e (C.one X))
      (C.ten (C.deg 1 X) D.c₁) (C.ten D.e₁ (C.deg 1 X))
      (C.tenM (C.one (C.deg 1 X)) D.bc) (C.tenM (C.one (C.deg 1 X)) D.bc')
      (C.tenM D.b (C.one (C.deg 1 X))) (C.tenM D.b' (C.one (C.deg 1 X))) where
  src_f := by rw [C.src_tenM, C.src_one, D.src_c, C.ten_unit]
  tgt_f := by rw [C.tgt_tenM, C.tgt_one, D.tgt_c]
  src_g := by rw [C.src_tenM, C.src_one, D.src_e, C.ten_assoc]
  tgt_g := by rw [C.tgt_tenM, C.tgt_one, D.tgt_e, C.unit_ten]
  comp_eq := D.yanking
  src_p := by rw [C.src_tenM, C.src_one, D.src_bc]
  tgt_p := by rw [C.tgt_tenM, C.tgt_one, D.tgt_bc]; simp only [C.deg_ten]
  p₀ := by rw [C.resM_tenM, C.resM_one, C.res_deg, C.deg_zero, D.bc₀]
  p₁ := by rw [C.resM_tenM, C.resM_one, C.res_deg, C.deg_zero, D.bc₁, C.tenM_one]
  src_p' := by rw [C.src_tenM, C.src_one, D.src_bc', C.ten_unit]
  tgt_p' := by rw [C.tgt_tenM, C.tgt_one, D.tgt_bc']
  p'₀ := by rw [C.resM_tenM, C.resM_one, C.res_deg, C.deg_zero, D.bc'₀, C.tenM_unit]
  p'₁ := by rw [C.resM_tenM, C.resM_one, C.res_deg, C.deg_zero, D.bc'₁]
  src_q := by rw [C.src_tenM, C.src_one, D.src_b]
  tgt_q := by rw [C.tgt_tenM, C.tgt_one, D.tgt_b, C.unit_ten]
  q₀ := by rw [C.resM_tenM, C.resM_one, C.res_deg, C.deg_zero, D.b₀]
  q₁ := by rw [C.resM_tenM, C.resM_one, C.res_deg, C.deg_zero, D.b₁, C.unit_tenM]
  src_q' := by rw [C.src_tenM, C.src_one, D.src_b']; simp only [C.deg_ten, C.ten_assoc]
  tgt_q' := by rw [C.tgt_tenM, C.tgt_one, D.tgt_b']
  q'₀ := by rw [C.resM_tenM, C.resM_one, C.res_deg, C.deg_zero, D.b'₀, C.tenM_one, C.ten_assoc]
  q'₁ := by rw [C.resM_tenM, C.resM_one, C.res_deg, C.deg_zero, D.b'₁]
  paste_p h := by
    have h' : C.tgt D.bc' = C.src D.bc := D.tgt_bc'.trans D.src_bc.symm
    obtain ⟨i, ki, hi, e⟩ := D.pasting_bc h'
    have hd : C.tenM (C.one (C.deg 1 X)) (C.degM 1 D.c) = C.degM 1 (C.tenM (C.one X) D.c) := by
      rw [C.degM_tenM, C.degM_one]
    have k : C.tgt (C.one (C.deg 1 X)) = C.src (C.one (C.deg 1 X)) := by rw [C.tgt_one, C.src_one]
    refine ⟨C.tenM (C.one (C.deg 1 X)) i, ?_, (C.isIso_one _).tenM hi, ((C.tenM_comp _ _ _ _ k h').symm.trans ?_).trans
      (C.comp_congr rfl hd ?_)⟩
    · rw [← hd, C.tgt_tenM, C.src_tenM, k, ki]
    · rw [e, C.tenM_comp _ _ _ _ k ki]
  paste_q h := by
    have h' : C.tgt D.b' = C.src D.b := D.tgt_b'.trans D.src_b.symm
    obtain ⟨j, kj, hj, e⟩ := D.pasting_b h'
    have hd : C.tenM (C.degM 1 D.e) (C.one (C.deg 1 X)) = C.degM 1 (C.tenM D.e (C.one X)) := by
      rw [C.degM_tenM, C.degM_one]
    have k : C.tgt (C.one (C.deg 1 X)) = C.src (C.one (C.deg 1 X)) := by rw [C.tgt_one, C.src_one]
    refine ⟨C.tenM j (C.one (C.deg 1 X)), ?_, hj.tenM (C.isIso_one _), ((C.tenM_comp _ _ _ _ h' k).symm.trans ?_).trans
      (C.comp_congr hd rfl ?_)⟩
    · rw [← hd, C.tgt_tenM, C.src_tenM, k, kj]
    · rw [e, C.tenM_comp _ _ _ _ kj k]

/-- The companions of the two arrows of the second yanking. -/
theorem companionPair' :
    C.CompanionPair D.σB (C.ten D.σB (C.ten X D.σB)) (C.tenM D.c (C.one D.σB))
      (C.tenM (C.one D.σB) D.e) (C.ten D.c₁ (C.deg 1 D.σB)) (C.ten (C.deg 1 D.σB) D.e₁)
      (C.tenM D.bc (C.one (C.deg 1 D.σB))) (C.tenM D.bc' (C.one (C.deg 1 D.σB)))
      (C.tenM (C.one (C.deg 1 D.σB)) D.b) (C.tenM (C.one (C.deg 1 D.σB)) D.b') where
  src_f := by rw [C.src_tenM, C.src_one, D.src_c, C.unit_ten]
  tgt_f := by rw [C.tgt_tenM, C.tgt_one, D.tgt_c, C.ten_assoc]
  src_g := by rw [C.src_tenM, C.src_one, D.src_e]
  tgt_g := by rw [C.tgt_tenM, C.tgt_one, D.tgt_e, C.ten_unit]
  comp_eq := D.yanking'
  src_p := by rw [C.src_tenM, C.src_one, D.src_bc]
  tgt_p := by rw [C.tgt_tenM, C.tgt_one, D.tgt_bc]; simp only [C.deg_ten, C.ten_assoc]
  p₀ := by rw [C.resM_tenM, C.resM_one, C.res_deg, C.deg_zero, D.bc₀]
  p₁ := by rw [C.resM_tenM, C.resM_one, C.res_deg, C.deg_zero, D.bc₁, C.tenM_one, C.ten_assoc]
  src_p' := by rw [C.src_tenM, C.src_one, D.src_bc', C.unit_ten]
  tgt_p' := by rw [C.tgt_tenM, C.tgt_one, D.tgt_bc']
  p'₀ := by rw [C.resM_tenM, C.resM_one, C.res_deg, C.deg_zero, D.bc'₀, C.unit_tenM]
  p'₁ := by rw [C.resM_tenM, C.resM_one, C.res_deg, C.deg_zero, D.bc'₁]
  src_q := by rw [C.src_tenM, C.src_one, D.src_b]
  tgt_q := by rw [C.tgt_tenM, C.tgt_one, D.tgt_b, C.ten_unit]
  q₀ := by rw [C.resM_tenM, C.resM_one, C.res_deg, C.deg_zero, D.b₀]
  q₁ := by rw [C.resM_tenM, C.resM_one, C.res_deg, C.deg_zero, D.b₁, C.tenM_unit]
  src_q' := by rw [C.src_tenM, C.src_one, D.src_b']; simp only [C.deg_ten]
  tgt_q' := by rw [C.tgt_tenM, C.tgt_one, D.tgt_b']
  q'₀ := by rw [C.resM_tenM, C.resM_one, C.res_deg, C.deg_zero, D.b'₀, C.tenM_one]
  q'₁ := by rw [C.resM_tenM, C.resM_one, C.res_deg, C.deg_zero, D.b'₁]
  paste_p h := by
    have h' : C.tgt D.bc' = C.src D.bc := D.tgt_bc'.trans D.src_bc.symm
    obtain ⟨i, ki, hi, e⟩ := D.pasting_bc h'
    have hd : C.tenM (C.degM 1 D.c) (C.one (C.deg 1 D.σB)) =
        C.degM 1 (C.tenM D.c (C.one D.σB)) := by rw [C.degM_tenM, C.degM_one]
    have k : C.tgt (C.one (C.deg 1 D.σB)) = C.src (C.one (C.deg 1 D.σB)) := by
      rw [C.tgt_one, C.src_one]
    refine ⟨C.tenM i (C.one (C.deg 1 D.σB)), ?_, hi.tenM (C.isIso_one _), ((C.tenM_comp _ _ _ _ h' k).symm.trans ?_).trans
      (C.comp_congr rfl hd ?_)⟩
    · rw [← hd, C.tgt_tenM, C.src_tenM, k, ki]
    · rw [e, C.tenM_comp _ _ _ _ ki k]
  paste_q h := by
    have h' : C.tgt D.b' = C.src D.b := D.tgt_b'.trans D.src_b.symm
    obtain ⟨j, kj, hj, e⟩ := D.pasting_b h'
    have hd : C.tenM (C.one (C.deg 1 D.σB)) (C.degM 1 D.e) =
        C.degM 1 (C.tenM (C.one D.σB) D.e) := by rw [C.degM_tenM, C.degM_one]
    have k : C.tgt (C.one (C.deg 1 D.σB)) = C.src (C.one (C.deg 1 D.σB)) := by
      rw [C.tgt_one, C.src_one]
    refine ⟨C.tenM (C.one (C.deg 1 D.σB)) j, ?_, (C.isIso_one _).tenM hj, ((C.tenM_comp _ _ _ _ k h').symm.trans ?_).trans
      (C.comp_congr hd rfl ?_)⟩
    · rw [← hd, C.tgt_tenM, C.src_tenM, k, kj]
    · rw [e, C.tenM_comp _ _ _ _ k kj]

end ObjectDuals

end HigherCat.PointedMorita
