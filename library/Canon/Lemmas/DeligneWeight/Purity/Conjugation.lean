/-
Conjugation of logarithmic forms is conjugation of their residues.
-/
import Canon.Lemmas.DeligneWeight.Purity.ResidueComplex

/-!
# Conjugation of residues

On the cohomology of a graded piece of the logarithmic forms there is the complex conjugation of the
smooth forms.  The residues identify this cohomology with that of the multiple points of the
divisor.  The conjugations agree if near each point the conjugate of a closed logarithmic form with
a residue is cohomologous to one with the conjugate residue.

## Main definitions

* `FurtherNotions.DeligneWeight.LocalComplex.Residues L M F R S m`: the complexes `L` of logarithmic
  forms, `M` of those with their canonical truncations, `F` of smooth forms, `R` of logarithmic
  forms with their residues and `S` of the residues.
* `FurtherNotions.DeligneWeight.LocalComplex.Residues.IsConjugation`: the condition on the conjugations.

## Main results

* `FurtherNotions.DeligneWeight.LocalComplex.Residues.isLocalQuasiIso_truncatedForm`
* `FurtherNotions.DeligneWeight.LocalComplex.Residues.IsConjugation.of_exists`: it is enough to know the
  conjugates of some forms.
-/

open Topology Set

namespace FurtherNotions.DeligneWeight.LocalComplex

universe u v₁ v₂ v₃ v₄ v₅

/-- **Residues of logarithmic forms** with `m` poles.  The complex `L` consists of the logarithmic
forms, `M` of the same forms with their canonical truncations, `F` of the smooth forms off the
divisor, `R` of the logarithmic forms with their residues and `S` of the residues. -/
structure Residues {X : Type u} [TopologicalSpace X] (L : LocalComplex.{u, v₁} X)
    (M : LocalComplex.{u, v₂} X) (F : LocalComplex.{u, v₃} X) (R : LocalComplex.{u, v₄} X)
    (S : LocalComplex.{u, v₅} X) (m : ℤ) where
  /-- The truncated logarithmic forms are logarithmic. -/
  toLog : M.Hom L
  /-- The truncated logarithmic forms are smooth. -/
  toSmooth : M.Hom F.truncate
  /-- The form of which one has the residue. -/
  form : R.A →+ M.A
  /-- The residue. -/
  residue : R.Hom S
  form_d : ∀ z, form (R.d z) = M.d (form z)
  toLog_form_mem : ∀ {V n k z}, z ∈ R.P V n k → toLog.f (form z) ∈ L.P V n k
  mem_of_mem : ∀ {V n k w}, toLog.f w ∈ L.P V n k → toSmooth.f w ∈ F.truncate.P V n k →
    w ∈ M.P V n k
  /-- A form that vanishes is logarithmic. -/
  toLog_mem : ∀ {V n k w}, toSmooth.f w ∈ F.P V n (-1) → toLog.f w ∈ L.P V n k
  /-- Each logarithmic form has a residue. -/
  exists_form_eq : ∀ {x N n w}, N ∈ 𝓝 x → toLog.f w ∈ L.P N n m →
    ∃ N' ∈ 𝓝 x, ∃ z ∈ R.P N' n m, form z = w
  /-- The residue of a form with fewer poles is zero. -/
  mem_of_toLog_mem : ∀ {V n z}, z ∈ R.P V n m → toLog.f (form z) ∈ L.P V n (m - 1) →
    z ∈ R.P V n (m - 1)
  /-- Only forms of degree at least `m` have a residue. -/
  residue_mem : ∀ {V n c}, n < m → c ∈ S.P V n m → c ∈ S.P V n (m - 1)

namespace Residues

variable {X : Type u} [TopologicalSpace X] {L : LocalComplex.{u, v₁} X}
  {M : LocalComplex.{u, v₂} X} {F : LocalComplex.{u, v₃} X} {R : LocalComplex.{u, v₄} X}
  {S : LocalComplex.{u, v₅} X} {m : ℤ} (H : Residues L M F R S m)

/-- The logarithmic form of which one has the residue. -/
def log : R.Hom L where
  f := H.toLog.f.comp H.form
  f_d z := (congrArg H.toLog.f (H.form_d z)).trans (H.toLog.f_d _)
  f_mem := H.toLog_form_mem

/-- The closed logarithmic forms of degree `m`, with their residues. -/
def relation : ResidueRelation F S m where
  rel V := (R.P V m m ⊓ ((F.P V m 0).comap (H.toSmooth.f.comp H.form) ⊓
    (F.P V (m + 1) (-1)).comap (F.d.comp (H.toSmooth.f.comp H.form)))).map
      ((H.toSmooth.f.comp H.form).prod H.residue.f)
  anti V V' h := AddSubgroup.map_mono fun z hz =>
    ⟨R.anti h hz.1, F.anti h hz.2.1, F.anti h hz.2.2⟩
  fst_mem := by
    rintro V - ⟨z, hz, rfl⟩
    exact hz.2.1
  d_fst_mem := by
    rintro V - ⟨z, hz, rfl⟩
    exact hz.2.2
  snd_mem := by
    rintro V - ⟨z, hz, rfl⟩
    exact H.residue.f_mem hz.1
  d_snd_mem := by
    rintro V - ⟨z, hz, rfl⟩
    have h : H.toSmooth.f (H.form (R.d z)) ∈ F.P V (m + 1) (-1) := by
      rw [H.form_d, H.toSmooth.f_d]
      exact hz.2.2
    have := H.residue.f_mem (H.mem_of_toLog_mem (R.d_mem hz.1) (H.toLog_mem h))
    rwa [H.residue.f_d] at this

variable {H} {x : X}

/-- If the logarithmic forms and the smooth forms have the same cohomology near each point, each
closed smooth form of degree `m` has a residue. -/
theorem exists_mem_near (h : H.toSmooth.IsLocalQuasiIso m) {N : Set X} (hN : N ∈ 𝓝 x)
    {w : F.A} (hw : w ∈ F.P N m 0) (hdw : F.d w ∈ F.P N (m + 1) (-1)) :
    ∃ c, (w, c) ∈ H.relation.near x := by
  obtain ⟨N₁, hN₁, c, hc, h₁⟩ := h x N hN m (0, w)
    ⟨zero_mem _, hw, fun h => absurd h (lt_irrefl m), fun _ => hdw⟩
    ⟨by
      show -M.d 0 ∈ M.P N (m + 1 + 1) (m - 1)
      rw [map_zero, neg_zero]
      exact zero_mem _, by
      show H.toSmooth.f 0 + F.d w ∈ F.truncate.P N (m + 1) (m - 1)
      rw [map_zero, zero_add]
      exact mem_truncate_of_vanish hdw⟩
  have hc₁ : c.1 ∈ M.P N₁ m m := by simpa using hc.1
  have hd : M.d c.1 ∈ M.P N₁ (m + 1) (m - 1) := by
    have : 0 - -M.d c.1 ∈ M.P N₁ (m + 1) (m - 1) := h₁.1
    simpa using this
  have hcw : w - (H.toSmooth.f c.1 + F.d c.2) ∈ F.truncate.P N₁ m (m - 1) := h₁.2
  obtain ⟨N₂, hN₂, z, hz, hzc⟩ := H.exists_form_eq hN₁ (H.toLog.f_mem hc₁)
  have h₃ : H.toSmooth.f (H.form z) ∈ F.P (N₁ ∩ N₂) m 0 := by
    rw [hzc]
    exact F.anti inter_subset_left (H.toSmooth.f_mem hc₁).1
  have h₄ : F.d (H.toSmooth.f (H.form z)) ∈ F.P (N₁ ∩ N₂) (m + 1) (-1) := by
    rw [hzc, show F.d (H.toSmooth.f c.1) = H.toSmooth.f (M.d c.1) from (H.toSmooth.f_d _).symm]
    exact F.anti inter_subset_left ((H.toSmooth.f_mem hd).2.1 (by omega))
  have h₅ : w - H.toSmooth.f (H.form z) - F.d c.2 ∈ F.P (N₁ ∩ N₂) m (-1) := by
    rw [hzc, sub_sub]
    exact F.anti inter_subset_left (hcw.2.1 (by omega))
  have h₆ : H.residue.f z - H.residue.f z ∈ S.P (N₁ ∩ N₂) m (m - 1) := by
    rw [sub_self]
    exact zero_mem _
  exact ⟨H.residue.f z, N₁ ∩ N₂, Filter.inter_mem hN₁ hN₂, _,
    ⟨z, ⟨R.anti inter_subset_right hz, h₃, h₄⟩, rfl⟩, c.2, F.anti inter_subset_left hc.2.1, h₅, h₆⟩

/-- If the logarithmic forms and the smooth forms have the same cohomology near each point, only
zero is a residue of zero. -/
theorem exists_mem_of_near_zero (h : H.toSmooth.IsLocalQuasiIso m) {c : S.A}
    (hc : (0, c) ∈ H.relation.near x) : ∃ N ∈ 𝓝 x, c ∈ S.P N m (m - 1) := by
  obtain ⟨N, hN, -, ⟨z, ⟨hz, hz₁, hz₂⟩, rfl⟩, u, hu, h₁, h₂⟩ := hc
  have hz₁ : H.toSmooth.f (H.form z) ∈ F.P N m 0 := hz₁
  have hz₂ : F.d (H.toSmooth.f (H.form z)) ∈ F.P N (m + 1) (-1) := hz₂
  have h₁ : 0 - H.toSmooth.f (H.form z) - F.d u ∈ F.P N m (-1) := h₁
  have h₂ : c - H.residue.f z ∈ S.P N m (m - 1) := h₂
  have hd : H.toSmooth.f (M.d (H.form z)) ∈ F.P N (m + 1) (-1) := by
    rw [H.toSmooth.f_d]
    exact hz₂
  have h₁' : H.toSmooth.f (H.form z) + F.d u ∈ F.P N m (-1) := by
    convert neg_mem h₁ using 1
    abel
  obtain ⟨N₁, hN₁, b, hb, h₃⟩ := h x N hN (m - 1) (H.form z, u)
    ⟨H.mem_of_mem (by simpa using H.toLog_form_mem hz) (by
      rw [sub_add_cancel]
      exact ⟨hz₁, fun h => absurd h (lt_irrefl m), fun _ => hz₂⟩), mem_truncate_of_lt hu (by omega)⟩
    ⟨by
      show -M.d (H.form z) ∈ M.P N (m - 1 + 1 + 1) (m - 1)
      rw [sub_add_cancel]
      exact neg_mem (H.mem_of_mem (H.toLog_mem hd) (mem_truncate_of_vanish hd)), by
      show H.toSmooth.f (H.form z) + F.d u ∈ F.truncate.P N (m - 1 + 1) (m - 1)
      rw [sub_add_cancel]
      exact mem_truncate_of_vanish h₁'⟩
  have hb₁ : b.1 ∈ M.P N₁ (m - 1) m := by simpa using hb.1
  have hzb : H.form z + M.d b.1 ∈ M.P N₁ m (m - 1) := by
    have : H.form z - -M.d b.1 ∈ M.P N₁ (m - 1 + 1) (m - 1) := h₃.1
    simpa using this
  obtain ⟨N₂, hN₂, y, hy, hyb⟩ := H.exists_form_eq hN₁ (H.toLog.f_mem hb₁)
  refine ⟨N ∩ N₁ ∩ N₂, Filter.inter_mem (Filter.inter_mem hN hN₁) hN₂, ?_⟩
  have hl₁ : N ∩ N₁ ∩ N₂ ⊆ N := inter_subset_left.trans inter_subset_left
  have hl₂ : N ∩ N₁ ∩ N₂ ⊆ N₁ := inter_subset_left.trans inter_subset_right
  have h₄ : R.d y ∈ R.P (N ∩ N₁ ∩ N₂) m m := by
    simpa using R.d_mem (R.anti inter_subset_right hy)
  have h₅ := H.residue.f_mem <| H.mem_of_toLog_mem (add_mem (R.anti hl₁ hz) h₄) <| by
    rw [map_add, H.form_d, hyb]
    exact L.anti hl₂ (H.toLog.f_mem hzb)
  have h₆ : S.d (H.residue.f y) ∈ S.P (N ∩ N₁ ∩ N₂) m (m - 1) := by
    simpa using S.d_mem
      (H.residue_mem (by omega) (S.anti inter_subset_right (H.residue.f_mem hy)))
  rw [map_add, H.residue.f_d] at h₅
  have := add_mem (S.anti hl₁ h₂) (sub_mem h₅ h₆)
  rwa [add_sub_cancel_right, sub_add_cancel] at this

variable (H) in
/-- The truncated logarithmic forms with their residues. -/
abbrev truncated : LocalComplex X where
  A := R.A
  d := R.d
  P V n k := R.P V n (min k m) ⊓
    (F.truncate.P V n (min k m)).comap (H.toSmooth.f.comp H.form)
  d_d := R.d_d
  anti h _ _ _ hz := ⟨R.anti h hz.1, F.truncate.anti h hz.2⟩
  mono h _ hz := ⟨R.mono (by omega) hz.1, F.truncate.mono (by omega) hz.2⟩
  d_mem {V n k z} hz := ⟨R.d_mem hz.1, by
    have : H.toSmooth.f (H.form (R.d z)) ∈ F.truncate.P V (n + 1) (min k m) := by
      rw [H.form_d, H.toSmooth.f_d]
      exact F.truncate.d_mem hz.2
    exact this⟩
  mem_empty hz _ := ⟨R.mem_empty hz.1 _, F.truncate.mem_empty hz.2 _⟩

variable (H) in
/-- The truncated logarithmic forms of which one has the residues. -/
def truncatedForm : H.truncated.Hom M where
  f := H.form
  f_d := H.form_d
  f_mem hz := H.mem_of_mem (L.mono (by omega) (H.toLog_form_mem hz.1))
    (F.truncate.mono (by omega) hz.2)

variable (H) in
/-- The truncated logarithmic forms with their residues are logarithmic forms with residues. -/
def truncatedIncl : H.truncated.Hom R where
  f := AddMonoidHom.id _
  f_d _ := rfl
  f_mem hz := R.mono (by omega) hz.1

variable (H) in
/-- The truncated logarithmic forms with their residues are truncated smooth forms with residues. -/
def truncatedSmooth : H.truncated.Hom H.relation.complex where
  f := (H.toSmooth.f.comp H.form).prod H.residue.f
  f_d z := Prod.ext ((congrArg H.toSmooth.f (H.form_d z)).trans (H.toSmooth.f_d _))
    (H.residue.f_d z)
  f_mem {V n k z} hz := by
    have hk : min k m ≤ m := min_le_right _ _
    have hz₂ : H.toSmooth.f (H.form z) ∈ F.truncate.P V n (min k m) := hz.2
    simp only [AddSubgroup.mem_inf, AddSubgroup.mem_iInf]
    refine ⟨⟨hz₂, S.mono (by omega) (H.residue.f_mem hz.1)⟩, fun x hx =>
      ⟨fun hn => ?_, fun hn => ⟨V, mem_interior_iff_mem_nhds.1 hx, ?_⟩⟩⟩
    · subst hn
      refine ⟨V, mem_interior_iff_mem_nhds.1 hx, _,
        ⟨z, ⟨R.mono hk hz.1, hz₂.1, hz₂.2.2 hk⟩, rfl⟩, 0, zero_mem _, ?_⟩
      simp [zero_mem]
    · rcases lt_or_gt_of_ne hn with hn | hn
      · exact H.residue_mem hn (S.mono hk (H.residue.f_mem hz.1))
      · exact H.residue.f_mem (H.mem_of_toLog_mem (R.mono hk hz.1)
          (H.toLog_mem (hz₂.2.1 (by omega))))

/-- The residues do not change the cohomology of the truncated logarithmic forms. -/
theorem isLocalQuasiIso_truncatedForm : H.truncatedForm.IsLocalQuasiIso m := by
  rintro x N hN n ⟨p, w⟩ ⟨hp, hw⟩ ⟨-, hpw⟩
  have hp : p ∈ H.truncated.P N (n + 1) m := hp
  have hw : w ∈ M.P N n m := hw
  have hpw : H.form p + M.d w ∈ M.P N (n + 1) (m - 1) := hpw
  obtain ⟨N₁, hN₁, z, hz, rfl⟩ := H.exists_form_eq hN (H.toLog.f_mem hw)
  have hz' : z ∈ H.truncated.P (N ∩ N₁) n m :=
    ⟨R.anti inter_subset_right (by simpa using hz),
      F.truncate.anti inter_subset_left (by simpa using H.toSmooth.f_mem hw)⟩
  have hpz : H.form (p + R.d z) ∈ M.P (N ∩ N₁) (n + 1) (m - 1) := by
    rw [map_add, H.form_d]
    exact M.anti inter_subset_left hpw
  have h₁ : p + R.d z ∈ H.truncated.P (N ∩ N₁) (n + 1) (m - 1) := by
    have := add_mem (H.truncated.anti inter_subset_left hp) (H.truncated.d_mem hz')
    have h := H.mem_of_toLog_mem (by simpa using this.1) (H.toLog.f_mem hpz)
    exact ⟨by simpa using h, by simpa using H.toSmooth.f_mem hpz⟩
  refine ⟨N ∩ N₁, Filter.inter_mem hN hN₁, (z, 0), ⟨by simpa using hz', zero_mem _⟩, ?_, ?_⟩
  · have h₂ : p - -R.d z ∈ H.truncated.P (N ∩ N₁) (n + 1) (m - 1) := by
      rwa [sub_neg_eq_add]
    exact h₂
  · have h₂ : H.form z - (H.form z + M.d 0) ∈ M.P (N ∩ N₁) n (m - 1) := by
      rw [map_zero, add_zero, sub_self]
      exact zero_mem _
    exact h₂

section Conjugation

variable {cF : F.Hom F} {cS : S.Hom S}

variable (H cF cS) in
/-- Near each point **the conjugate of a closed logarithmic form** with a residue is a form with the
conjugate residue. -/
def IsConjugation : Prop :=
  ∀ (x : X), ∀ N ∈ 𝓝 x, ∀ p ∈ H.relation.rel N, (cF.f p.1, cS.f p.2) ∈ H.relation.near x

/-- The conjugate of a form with a residue that is the sum of a form with the residue `p.2` and of a
coboundary. -/
theorem conj_mem_near {p q : F.A × S.A} {N : Set X} (hN : N ∈ 𝓝 x)
    (hq : (cF.f q.1, cS.f q.2) ∈ H.relation.near x) {u : F.A} (hu : u ∈ F.P N (m - 1) 0)
    (h₁ : p.1 - q.1 - F.d u ∈ F.P N m (-1)) (h₂ : p.2 - q.2 ∈ S.P N m (m - 1)) :
    (cF.f p.1, cS.f p.2) ∈ H.relation.near x := by
  have h : (cF.f (p.1 - q.1), cS.f (p.2 - q.2)) ∈ H.relation.near x :=
    ⟨N, hN, 0, zero_mem _, cF.f u, cF.f_mem hu, by
      have := cF.f_mem h₁
      rw [map_sub, cF.f_d] at this
      simpa using this, by simpa using cS.f_mem h₂⟩
  simpa using add_mem hq h

/-- The conjugate of a closed form with a residue is a form with the conjugate residue. -/
theorem IsConjugation.map_mem_near (h : H.IsConjugation cF cS) {p : F.A × S.A}
    (hp : p ∈ H.relation.near x) : (cF.f p.1, cS.f p.2) ∈ H.relation.near x :=
  let ⟨N, hN, q, hq, _, hu, h₁, h₂⟩ := hp
  conj_mem_near hN (h x N hN q hq) hu h₁ h₂

/-- It is enough to know the conjugates of some closed forms with residues, if near each point all
the others are cohomologous to these. -/
theorem IsConjugation.of_exists (hm : H.toSmooth.IsLocalQuasiIso m)
    (h : ∀ (x : X), ∀ N ∈ 𝓝 x, ∀ w ∈ F.P N m 0, F.d w ∈ F.P N (m + 1) (-1) →
      ∃ q ∈ H.relation.near x, (cF.f q.1, cS.f q.2) ∈ H.relation.near x ∧
        ∃ N' ∈ 𝓝 x, ∃ u ∈ F.P N' (m - 1) 0, w - q.1 - F.d u ∈ F.P N' m (-1)) :
    H.IsConjugation cF cS := by
  intro x N hN p hp
  obtain ⟨q, hq, hcq, N₁, hN₁, u, hu, h₁⟩ :=
    h x N hN p.1 (H.relation.fst_mem hp) (H.relation.d_fst_mem hp)
  obtain ⟨N₂, hN₂, h₂⟩ := exists_mem_of_near_zero hm (x := x) (c := p.2 - q.2) <| by
    have hu' : (p.1 - q.1, (0 : S.A)) ∈ H.relation.near x :=
      ⟨N₁, hN₁, 0, zero_mem _, u, hu, by simpa using h₁, by simp [zero_mem]⟩
    have hsub : p - q - (p.1 - q.1, 0) = (0, p.2 - q.2) := Prod.ext (sub_self _) (sub_zero _)
    exact hsub ▸ sub_mem (sub_mem (ResidueRelation.mem_near hN hp) hq) hu'
  exact conj_mem_near (Filter.inter_mem hN₁ hN₂) hcq (F.anti inter_subset_left hu)
    (F.anti inter_subset_left h₁) (S.anti inter_subset_right h₂)

/-- The conjugation of the truncated smooth forms with their residues. -/
def conjugate (h : H.IsConjugation cF cS) : H.relation.complex.Hom H.relation.complex where
  f := cF.f.prodMap cS.f
  f_d p := Prod.ext (cF.f_d _) (cS.f_d _)
  f_mem {V n k p} hp := by
    simp only [AddSubgroup.mem_inf, AddSubgroup.mem_iInf] at hp ⊢
    exact ⟨⟨cF.truncate.f_mem hp.1.1, cS.f_mem hp.1.2⟩, fun x hx =>
      ⟨fun hn => h.map_mem_near ((hp.2 x hx).1 hn), fun hn =>
        let ⟨N, hN, h⟩ := (hp.2 x hx).2 hn
        ⟨N, hN, cS.f_mem h⟩⟩⟩

end Conjugation

end Residues

end FurtherNotions.DeligneWeight.LocalComplex
