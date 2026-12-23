/-
Global functions on the varieties of chains.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.StepCharts
import Canon.Lemmas.LaurentPolynomial.TwoChart
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Global functions on the varieties of chains

Over any ring `A` the extensions of a chain `L₀` by one step form a bundle of projective lines.
A natural function of the extensions over the `A`-algebras is an element of `A`: on the line over a
chart it is a polynomial in `t` and one in `t⁻¹`, so a constant, and the constants glue.  Hence a
natural function of chains is a complex number, and so is one of the chains in the correspondence
of a cap; these are the endomorphisms of the kernels of the identity and of a cap.

## Main results

* `Localization.eq_of_forall_exists_away`: equality is local.
* `CautisKamnitzer.Chain.exists_nhds_isFramedBy_update`: the two charts over a chart cover.
* `CautisKamnitzer.Chain.existsUnique_of_extension`: functions on the bundle come from the base.
* `CautisKamnitzer.Chain.existsUnique_of_natural`: natural functions of chains are constants.
* `CautisKamnitzer.Chain.existsUnique_of_natural_cap`: the same on the correspondence of a cap.
-/

noncomputable section

/-- Equality in a ring is local. -/
theorem Localization.eq_of_forall_exists_away {A : Type*} [CommRing A] {a b : A}
    (h : ∀ q : PrimeSpectrum A, ∃ g ∉ q.asIdeal,
      algebraMap A (Localization.Away g) a = algebraMap A (Localization.Away g) b) : a = b := by
  choose g hg he using h
  refine algebraMap_injective_of_span_eq_top (Set.range g) ?_ (funext ?_)
  · by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    exact hg ⟨m, hm.isPrime⟩ (hle (Ideal.subset_span ⟨_, rfl⟩))
  · rintro ⟨_, q, rfl⟩
    exact he q

namespace CautisKamnitzer.Chain

open Submodule LaurentPolynomial
open Polynomial (toLaurent)

variable {A : Type} [CommRing A] {N n : ℕ}

/-- Equal steps of two letters over a unit. -/
theorem step_eq_step_unit {hn : n < N} {w w₀ w₁ : ℕ → Fin 2} (h₀ : ∀ l < n, w₀ l = w l)
    (h₁ : ∀ l < n, w₁ l = w l) (e₀ : w₀ n = 0) (e₁ : w₁ n = 1) {L : Chain A N n}
    {M : Matrix (Fin 2 × Fin N) (Fin n) A}
    (hM : (L.space (Fin.last n)).IsFrameMatrix (stack w hn.le) M) {t s : A} (hts : t * s = 1) :
    L.step (hn := hn) (isFrameMatrix_congr (hn := hn) h₀ hM) t =
      L.step (hn := hn) (isFrameMatrix_congr (hn := hn) h₁ hM) s := by
  have hv : stepVector w₀ hn M t = t • stepVector w₁ hn M s := by
    rw [stepVector, stepVector, stack_congr hn.le h₀, stack_congr hn.le h₁, height_congr h₀,
      height_congr h₁, ← map_smul, e₀, e₁]
    congr 1
    funext c
    fin_cases c <;> simp [stepValues, hts]
  refine ext_truncate ((truncate_step _ _ _).trans (truncate_step _ _ _).symm) ?_
  rw [step_space_last, step_space_last, hv, span_singleton_smul_eq (IsUnit.of_mul_eq_one s hts)]

/-- Near every prime a chain whose truncation is framed by a word is framed by that word with one
of the two last letters. -/
theorem exists_nhds_isFramedBy_update (hn : n < N) {L : Chain A N (n + 1)} {w : ℕ → Fin 2}
    (hw : L.truncate.IsFramedBy (stackFrame w hn.le)) (q : PrimeSpectrum A) :
    ∃ g ∉ q.asIdeal, ∃ c : Fin 2, (L.map (algebraMap A (Localization.Away g))).IsFramedBy
      (stackFrame (Function.update w n c) (Nat.succ_le_of_lt hn)) := by
  obtain ⟨g₁, hg₁, w', hw'⟩ := exists_isFramedBy_stackFrame (Nat.succ_le_of_lt hn) L q
  let B := Localization.Away g₁
  let f := algebraMap A B
  obtain ⟨K, hK⟩ : ∃ K : Matrix (Fin 2 × Fin N) (Fin (n + 1)) B,
      ((L.map f).space (Fin.last (n + 1))).IsFrameMatrix (stack w' (Nat.succ_le_of_lt hn)) K :=
    hw' (Fin.last (n + 1))
  obtain ⟨p, hp⟩ : q ∈ Set.range (PrimeSpectrum.comap f) := by
    rw [PrimeSpectrum.localization_away_comap_range B g₁]
    exact hg₁
  let φ : B →+* p.asIdeal.ResidueField := algebraMap B _
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin 2 × Fin N) (Fin n) p.asIdeal.ResidueField,
      (((L.map f).map φ).truncate.space (Fin.last n)).IsFrameMatrix (stack w hn.le) M :=
    ((hw.map f).map φ) (Fin.last n)
  obtain ⟨c, t, hct⟩ := exists_eq_step (hn := hn) hM
  let s := stack (Function.update w n c) (Nat.succ_le_of_lt hn)
  have hfr : (((L.map f).map φ).space (Fin.last (n + 1))).IsFramed s := by
    rw [hct, step_space_last]
    exact ⟨_, isFrameMatrix_step (hn := hn)
      (isFrameMatrix_congr (hn := hn) (fun _ hl => Function.update_of_ne hl.ne _ _) hM) t⟩
  have hu : IsUnit (φ (K.submatrix s id).det) := by
    obtain ⟨K', hK'⟩ := hfr
    have h := (hK.coordMap φ).isUnit_det hK'
    rwa [Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at h
  have hd : (K.submatrix s id).det ∉ p.asIdeal := fun hd =>
    hu.ne_zero (Ideal.algebraMap_residueField_eq_zero.2 hd)
  obtain ⟨k, ⟨⟨_, m, rfl⟩, hk⟩⟩ : ∃ k : A, ∃ y : Submonoid.powers g₁,
      (K.submatrix s id).det * f y = f k := by
    obtain ⟨⟨k, y⟩, hky⟩ := IsLocalization.surj (Submonoid.powers g₁) (K.submatrix s id).det
    exact ⟨k, y, hky⟩
  have hgp : f g₁ ∉ p.asIdeal := fun h =>
    p.2.ne_top (Ideal.eq_top_of_isUnit_mem _ h (IsLocalization.Away.algebraMap_isUnit g₁))
  have hkq : k ∉ q.asIdeal := by
    rw [← hp, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, ← hk]
    exact fun h => (p.2.mem_or_mem h).elim hd fun h => hgp (p.2.mem_of_pow_mem m (map_pow f g₁ m ▸ h))
  refine ⟨g₁ * k, fun h => (q.2.mem_or_mem h).elim hg₁ hkq, c, ?_⟩
  let e : B →+* Localization.Away (g₁ * k) := IsLocalization.Away.awayToAwayRight g₁ k
  have he : e.comp f = algebraMap A _ :=
    RingHom.ext fun x => IsLocalization.Away.awayToAwayRight_eq g₁ k x
  have hue : IsUnit (e (K.submatrix s id).det) := by
    refine isUnit_of_mul_isUnit_left (y := e (f (g₁ ^ m))) ?_
    rw [← map_mul, hk, ← RingHom.comp_apply, he]
    exact isUnit_of_dvd_unit (map_dvd _ (dvd_mul_left k g₁))
      (IsLocalization.Away.algebraMap_isUnit (g₁ * k))
  rw [← he, ← map_map, isFramedBy_stackFrame_succ _ hn]
  refine ⟨((hw.map f).map e).congr (hn := hn) fun l hl => Function.update_of_ne hl.ne _ _, ?_⟩
  refine (hK.coordMap e).isFramed_iff.2 ?_
  rw [Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact hue

/-- Functions of the extensions of `L₀` over the algebras of `A`. -/
abbrev ExtensionFun (L₀ : Chain A N n) : Type 1 :=
  ∀ (B : Type) [CommRing B] (f : A →+* B) (L : Chain B N (n + 1)), L.truncate = L₀.map f → B

/-- A function of extensions commutes with base change. -/
def ExtensionFun.IsNatural {L₀ : Chain A N n} (φ : ExtensionFun L₀) : Prop :=
  ∀ (B B' : Type) [CommRing B] [CommRing B'] (f : A →+* B) (h : B →+* B') (L : Chain B N (n + 1))
    (hL : L.truncate = L₀.map f) (hL' : (L.map h).truncate = L₀.map (h.comp f)),
    φ B' (h.comp f) (L.map h) hL' = h (φ B f L hL)

variable {L₀ : Chain A N n} {φ : ExtensionFun L₀}

/-- A function of extensions depends only on the map and the chain. -/
theorem ExtensionFun.congr {B : Type} [CommRing B] {f f' : A →+* B} {L L' : Chain B N (n + 1)}
    (hf : f = f') (hL : L = L') (h : L.truncate = L₀.map f) (h' : L'.truncate = L₀.map f') :
    φ B f L h = φ B f' L' h' := by
  subst hf hL
  rfl

/-- A function natural in the algebra is a constant on the line over a chart. -/
theorem exists_eq_of_framed (hφ : φ.IsNatural) (hn : n < N) {w : ℕ → Fin 2}
    (hw : L₀.IsFramedBy (stackFrame w hn.le)) :
    ∃ a : A, ∀ (B : Type) [CommRing B] (f : A →+* B) (L : Chain B N (n + 1))
      (hL : L.truncate = L₀.map f), φ B f L hL = f a := by
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin 2 × Fin N) (Fin n) A,
      (L₀.space (Fin.last n)).IsFrameMatrix (stack w hn.le) M := hw (Fin.last n)
  have hc : ∀ c, ∀ l < n, Function.update w n c l = w l :=
    fun c l hl => Function.update_of_ne hl.ne _ _
  have hMC : ((L₀.map (Polynomial.C : A →+* Polynomial A)).space (Fin.last n)).IsFrameMatrix
      (stack w hn.le) (M.map Polynomial.C) := hM.coordMap _
  let line (c : Fin 2) : Chain (Polynomial A) N (n + 1) :=
    (L₀.map Polynomial.C).step (hn := hn) (isFrameMatrix_congr (hn := hn) (hc c) hMC) Polynomial.X
  have hline (c : Fin 2) : (line c).truncate = L₀.map Polynomial.C := truncate_step _ _ _
  let p (c : Fin 2) : Polynomial A := φ (Polynomial A) Polynomial.C (line c) (hline c)
  -- the value on any point of one of the two lines
  have hval {B : Type} [CommRing B] (f : A →+* B) (c : Fin 2) (t : B) (L : Chain B N (n + 1))
      (hL : L.truncate = L₀.map f) (hMf : ((L₀.map f).space (Fin.last n)).IsFrameMatrix
        (stack (Function.update w n c) hn.le) (M.map f))
      (heq : L = (L₀.map f).step (hn := hn) hMf t) :
      φ B f L hL = Polynomial.eval₂ f t (p c) := by
    have hcomp : (Polynomial.eval₂RingHom f t).comp Polynomial.C = f :=
      RingHom.ext fun x => Polynomial.eval₂_C _ _
    have hX : Polynomial.eval₂RingHom f t Polynomial.X = t := Polynomial.eval₂_X _ _
    have hM'' : (M.map Polynomial.C).map (Polynomial.eval₂RingHom f t) = M.map f :=
      Matrix.ext fun i j => RingHom.congr_fun hcomp (M i j)
    have hmap : (line c).map (Polynomial.eval₂RingHom f t) = L := by
      have key := step_map (hn := hn) (Polynomial.eval₂RingHom f t)
        (isFrameMatrix_congr (hn := hn) (hc c) hMC) Polynomial.X
      rw [heq]
      exact key.trans (step_congr (hn := hn) _ hMf (by rw [map_map, hcomp]) hM'' hX)
    have htr : ((line c).map (Polynomial.eval₂RingHom f t)).truncate =
        L₀.map ((Polynomial.eval₂RingHom f t).comp Polynomial.C) := by
      rw [truncate_map, hline, map_map]
    exact (ExtensionFun.congr hcomp.symm hmap.symm hL htr).trans (hφ _ _ _ _ _ (hline c) htr)
  -- the two lines meet over the Laurent polynomials
  have h01 : toLaurent (p 0) - T 0 * invert (toLaurent (p 1)) = 0 := by
    let f : A →+* LaurentPolynomial A := LaurentPolynomial.C
    have hMf (c : Fin 2) : ((L₀.map f).space (Fin.last n)).IsFrameMatrix
        (stack (Function.update w n c) hn.le) (M.map f) :=
      isFrameMatrix_congr (hn := hn) (hc c) (hM.coordMap f)
    let L := (L₀.map f).step (hn := hn) (hMf 0) (T 1)
    have hL : L.truncate = L₀.map f := truncate_step _ _ _
    have e₀ := hval f 0 (T 1) L hL (hMf 0) rfl
    have e₁ := hval f 1 (T (-1)) L hL (hMf 1) (step_eq_step_unit (hn := hn) (hc 0) (hc 1)
      (Function.update_self ..) (Function.update_self ..) (hM.coordMap f)
      (by rw [← T_add, add_neg_cancel, T_zero]))
    have h₀ : ∀ q : Polynomial A, Polynomial.eval₂ f (T 1) q = toLaurent q := fun q => by
      induction q using Polynomial.induction_on with
      | C a => simp [f]
      | add a b ha hb => simp [Polynomial.eval₂_add, ha, hb]
      | monomial k a h => simp [f, Polynomial.eval₂_mul, Polynomial.eval₂_pow]
    have h₁ : ∀ q : Polynomial A, Polynomial.eval₂ f (T (-1)) q = invert (toLaurent q) := fun q => by
      induction q using Polynomial.induction_on with
      | C a => simp [f]
      | add a b ha hb => simp [Polynomial.eval₂_add, ha, hb]
      | monomial k a h => simp [f, Polynomial.eval₂_mul, Polynomial.eval₂_pow]
    rw [h₀] at e₀
    rw [h₁] at e₁
    rw [← e₀, ← e₁, T_zero, one_mul, sub_self]
  obtain ⟨a, ha₀, ha₁⟩ := twoChart_eq_zero_iff.1 h01
  refine ⟨a, fun B _ f L hL => Localization.eq_of_forall_exists_away fun q => ?_⟩
  obtain ⟨g, hg, c, hgc⟩ :=
    exists_nhds_isFramedBy_update hn (L := L) (w := w) (by rw [hL]; exact hw.map f) q
  refine ⟨g, hg, ?_⟩
  set h := algebraMap B (Localization.Away g)
  have hL' : (L.map h).truncate = L₀.map (h.comp f) := by rw [truncate_map, hL, map_map]
  obtain ⟨hLt, hLl⟩ := (isFramedBy_stackFrame_succ _ hn _).1 hgc
  have hMf : ((L₀.map (h.comp f)).space (Fin.last n)).IsFrameMatrix
      (stack (Function.update w n c) hn.le) (M.map (h.comp f)) :=
    isFrameMatrix_congr (hn := hn) (hc c) (hM.coordMap _)
  have hMt : ((L.map h).truncate.space (Fin.last n)).IsFrameMatrix
      (stack (Function.update w n c) hn.le) (M.map (h.comp f)) := by rw [hL']; exact hMf
  obtain ⟨t, ht⟩ := exists_space_last_eq (hn := hn) hMt hLl
  have heq : L.map h = (L₀.map (h.comp f)).step (hn := hn) hMf t :=
    ext_truncate (hL'.trans (truncate_step _ _ _).symm) (by
      rw [step_space_last, ht, hL'])
  rw [← hφ B _ f h L hL hL', hval (h.comp f) c t _ hL' hMf heq]
  fin_cases c <;> simp [ha₀, ha₁]

/-- **Functions on the bundle of extensions come from the base.** -/
theorem existsUnique_of_extension (hφ : φ.IsNatural) (hn : n < N) :
    ∃! a : A, ∀ (B : Type) [CommRing B] (f : A →+* B) (L : Chain B N (n + 1))
      (hL : L.truncate = L₀.map f), φ B f L hL = f a := by
  -- framed charts of the base
  let S : Set A := {g | ∃ w : ℕ → Fin 2,
    (L₀.map (algebraMap A (Localization.Away g))).IsFramedBy (stackFrame w hn.le)}
  have hS : ∀ q : PrimeSpectrum A, ∃ g ∈ S, g ∉ q.asIdeal := fun q => by
    obtain ⟨g, hg, w, hw⟩ := exists_isFramedBy_stackFrame hn.le L₀ q
    exact ⟨g, ⟨w, hw⟩, hg⟩
  have hspan : Ideal.span S = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨g, hgS, hg⟩ := hS ⟨m, hm.isPrime⟩
    exact hg (hle (Ideal.subset_span hgS))
  have hlocal : ∀ g : S, ∃ a : Localization.Away g.1, ∀ (B : Type) [CommRing B]
      (f : Localization.Away g.1 →+* B) (L : Chain B N (n + 1))
      (hL : L.truncate = L₀.map (f.comp (algebraMap A _))),
      φ B (f.comp (algebraMap A _)) L hL = f a := by
    rintro ⟨g, w, hw⟩
    let ψ : ExtensionFun (L₀.map (algebraMap A (Localization.Away g))) :=
      fun B _ f L hL => φ B (f.comp (algebraMap A _)) L (hL.trans (map_map _ _ _))
    have hψ : ψ.IsNatural := fun B B' _ _ f h L hL hL' => by
      exact hφ B B' (f.comp (algebraMap A _)) h L (hL.trans (map_map _ _ _))
        (hL'.trans ((map_map _ _ _).trans (by rw [RingHom.comp_assoc])))
    obtain ⟨a, ha⟩ := exists_eq_of_framed hψ hn hw
    exact ⟨a, fun B _ f L hL => ha B f L (hL.trans (map_map _ _ _).symm)⟩
  choose a ha using hlocal
  -- a section over a framed chart, to compare values
  have hsec : ∀ (B : Type) [CommRing B] (f : A →+* B) (w : ℕ → Fin 2),
      (L₀.map f).IsFramedBy (stackFrame w hn.le) →
        ∃ L : Chain B N (n + 1), L.truncate = L₀.map f := by
    intro B _ f w hw
    obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin 2 × Fin N) (Fin n) B,
        ((L₀.map f).space (Fin.last n)).IsFrameMatrix (stack w hn.le) M := hw (Fin.last n)
    exact ⟨_, truncate_step (hn := hn) _ hM 0⟩
  obtain ⟨r, hr, -⟩ := Localization.existsUnique_algebraMap_eq_of_span_eq_top S hspan a
    fun g g' => by
      set eR : Localization.Away g.1 →+* Localization.Away (g.1 * g'.1) :=
        IsLocalization.Away.awayToAwayRight g.1 g'.1
      set eL : Localization.Away g'.1 →+* Localization.Away (g.1 * g'.1) :=
        IsLocalization.Away.awayToAwayLeft g'.1 g.1
      have hR : eR.comp (algebraMap A _) = algebraMap A _ :=
        RingHom.ext fun x => IsLocalization.Away.awayToAwayRight_eq g.1 g'.1 x
      have hL' : eL.comp (algebraMap A _) = algebraMap A _ :=
        RingHom.ext fun x => IsLocalization.Away.awayToAwayLeft_eq g'.1 g.1 x
      obtain ⟨w, hw⟩ := g.2
      obtain ⟨L, hL⟩ := hsec _ (algebraMap A (Localization.Away (g.1 * g'.1))) w (by
        rw [← hR, ← map_map]; exact hw.map eR)
      rw [← ha g _ eR L (by rw [hR]; exact hL), ← ha g' _ eL L (by rw [hL']; exact hL)]
      exact ExtensionFun.congr (hR.trans hL'.symm) rfl _ _
  refine ⟨r, fun B _ f L hL => Localization.eq_of_forall_exists_away fun q => ?_, fun r' hr' => ?_⟩
  · obtain ⟨g, hgS, hg⟩ := hS (PrimeSpectrum.comap f q)
    refine ⟨f g, hg, ?_⟩
    set h := algebraMap B (Localization.Away (f g))
    let F : Localization.Away g →+* Localization.Away (f g) := IsLocalization.Away.map _ _ f g
    have hF : F.comp (algebraMap A _) = h.comp f := IsLocalization.map_comp _
    have hLh : (L.map h).truncate = L₀.map (h.comp f) := by rw [truncate_map, hL, map_map]
    rw [← hφ B _ f h L hL hLh, ExtensionFun.congr (φ := φ) hF.symm rfl hLh (by rw [hF]; exact hLh),
      ha ⟨g, hgS⟩ _ F _ (by rw [hF]; exact hLh), ← hr ⟨g, hgS⟩, ← RingHom.comp_apply, hF,
      RingHom.comp_apply]
  · refine Localization.algebraMap_injective_of_span_eq_top S hspan (funext fun g => ?_)
    obtain ⟨w, hw⟩ := g.2
    obtain ⟨L, hL⟩ := hsec _ (algebraMap A (Localization.Away g.1)) w hw
    change algebraMap A _ r' = algebraMap A _ r
    rw [← hr' _ _ L hL, hr g]
    have hid : (RingHom.id _).comp (algebraMap A (Localization.Away g.1)) = algebraMap A _ :=
      RingHom.id_comp _
    exact (ExtensionFun.congr hid.symm rfl hL (by rw [hid]; exact hL)).trans
      (ha g _ (RingHom.id _) L (by rw [hid]; exact hL))

section Complex

/-- Functions of the chains over complex algebras. -/
abbrev ChainFun (N n : ℕ) : Type 1 :=
  ∀ (A : Type) [CommRing A] [Algebra ℂ A], Chain A N n → A

/-- A function of chains commutes with base change. -/
def ChainFun.IsNatural (φ : ChainFun N n) : Prop :=
  ∀ (A B : Type) [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B] (f : A →ₐ[ℂ] B)
    (L : Chain A N n), φ B (L.map f.toRingHom) = f (φ A L)

/-- **Natural functions of chains are constants.** -/
theorem existsUnique_of_natural {n : ℕ} {φ : ChainFun N n} (hn : n ≤ N) (hφ : φ.IsNatural) :
    ∃! a : ℂ, ∀ (A : Type) [CommRing A] [Algebra ℂ A] (L : Chain A N n),
      φ A L = algebraMap ℂ A a := by
  obtain ⟨L₀, -, -⟩ := exists_isFramedBy_pair (N := N) (fun _ => 0) (fun _ => 0) hn
  suffices ∃ a : ℂ, ∀ (A : Type) [CommRing A] [Algebra ℂ A] (L : Chain A N n),
      φ A L = algebraMap ℂ A a by
    obtain ⟨a, ha⟩ := this
    exact ⟨a, ha, fun b hb => ((hb ℂ L₀).symm.trans (ha ℂ L₀))⟩
  clear L₀
  induction n with
  | zero =>
    obtain ⟨L₀, -, -⟩ := exists_isFramedBy_pair (N := N) (fun _ => 0) (fun _ => 0) hn
    refine ⟨φ ℂ L₀, fun A _ _ L => ?_⟩
    rw [subsingleton_zero.elim L (L₀.map (Algebra.ofId ℂ A).toRingHom)]
    exact hφ ℂ A (Algebra.ofId ℂ A) L₀
  | succ n ih =>
    let φ' (A : Type) [CommRing A] [Algebra ℂ A] (L₀ : Chain A N n) : ExtensionFun L₀ :=
      fun B _ f L _ => @φ B _ (f.comp (algebraMap ℂ A)).toAlgebra L
    have hφ' : ∀ (A : Type) [CommRing A] [Algebra ℂ A] (L₀ : Chain A N n),
        (φ' A L₀).IsNatural := by
      intro A _ _ L₀ B B' _ _ f h L _ _
      let := (f.comp (algebraMap ℂ A)).toAlgebra
      let := ((h.comp f).comp (algebraMap ℂ A)).toAlgebra
      exact hφ B B' ⟨h, fun _ => rfl⟩ L
    choose a ha huniq using fun (A : Type) (_ : CommRing A) (_ : Algebra ℂ A)
      (L₀ : Chain A N n) => existsUnique_of_extension (hφ' A L₀) hn
    have hψ : ChainFun.IsNatural (fun A _ _ L₀ => a A _ _ L₀) := fun A B _ _ _ _ f L => by
      refine (huniq B _ _ _ _ fun B' _ g L' hL' => ?_).symm
      refine Eq.trans ?_ (ha A _ _ L B' (g.comp f.toRingHom) L' (hL'.trans (map_map _ _ _)))
      dsimp only [φ']
      congr 1
      refine Algebra.algebra_ext _ _ fun x => ?_
      exact congrArg g (f.commutes x).symm
    obtain ⟨c, hc⟩ := ih (φ := fun A _ _ L₀ => a A _ _ L₀) (Nat.le_of_succ_le hn) hψ
    refine ⟨c, fun A _ _ L => ?_⟩
    rw [← hc A L.truncate]
    refine Eq.trans ?_ (ha A _ _ L.truncate A (RingHom.id A) L L.truncate.map_id.symm)
    dsimp only [φ']
    congr 1
    exact Algebra.algebra_ext _ _ fun _ => rfl

variable {j : ℕ}

/-- Inserting a pair commutes with base change. -/
theorem insertPair_map {B : Type} [CommRing B] (M : Chain A N n) (L₁ : Chain A N (j + 1))
    (hj : j ≤ n) (hN : n + 2 ≤ N) (h : L₁.truncate = M.take hj) (f : A →+* B)
    (h' : (L₁.map f).truncate = (M.map f).take hj) :
    insertPair (M.map f) (L₁.map f) hj hN h' = (insertPair M L₁ hj hN h).map f :=
  ext_member fun k hk => by
    rcases Nat.lt_or_ge k (j + 1) with hkj | hkj
    · rw [member_map, member_insertPair_of_le _ _ hj hN h' (Nat.le_of_lt_succ hkj),
        member_insertPair_of_le _ _ hj hN h (Nat.le_of_lt_succ hkj), member_map]
    rcases hkj.eq_or_lt with rfl | hkj
    · rw [member_map, member_insertPair_succ _ _ hj hN h', member_insertPair_succ _ _ hj hN h,
        member_map]
    obtain ⟨l, rfl⟩ : ∃ l, k = l + 2 := ⟨k - 2, by omega⟩
    rw [member_map, member_insertPair_add_two _ _ hj hN h' (by omega) (by omega),
      member_insertPair_add_two _ _ hj hN h (by omega) (by omega), member_map,
      coordMap_comap_shift f (M.member_le_range_shift (by omega) (by omega))]

/-- Functions on the correspondence of the cap at `j`. -/
abbrev CapFun (N n j : ℕ) : Type 1 :=
  ∀ (A : Type) [CommRing A] [Algebra ℂ A] (L : Chain A N (n + 2)),
    L.member (j + 2) = (L.member j).comap (shift A N) → A

/-- A function on the correspondence commutes with base change. -/
def CapFun.IsNatural (φ : CapFun N n j) : Prop :=
  ∀ (A B : Type) [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B] (f : A →ₐ[ℂ] B)
    (L : Chain A N (n + 2)) (hL : L.member (j + 2) = (L.member j).comap (shift A N))
    (hL' : (L.map f.toRingHom).member (j + 2) =
      ((L.map f.toRingHom).member j).comap (shift B N)),
    φ B (L.map f.toRingHom) hL' = f (φ A L hL)

/-- **Natural functions on the correspondence of a cap are constants.** -/
theorem existsUnique_of_natural_cap {φ : CapFun N n j} (hj : j ≤ n) (hN : n + 2 ≤ N)
    (hφ : φ.IsNatural) :
    ∃! a : ℂ, ∀ (A : Type) [CommRing A] [Algebra ℂ A] (L : Chain A N (n + 2))
      (hL : L.member (j + 2) = (L.member j).comap (shift A N)), φ A L hL = algebraMap ℂ A a := by
  suffices ∃ a : ℂ, ∀ (A : Type) [CommRing A] [Algebra ℂ A] (L : Chain A N (n + 2))
      (hL : L.member (j + 2) = (L.member j).comap (shift A N)), φ A L hL = algebraMap ℂ A a by
    obtain ⟨a, ha⟩ := this
    obtain ⟨M, -, -⟩ := exists_isFramedBy_pair (N := N) (fun _ => 0) (fun _ => 0) (n := n) (by omega)
    obtain ⟨L₁, hL₁⟩ := exists_truncate_eq (K := ℂ) (show j < N by omega) (M.take hj)
    exact ⟨a, ha, fun b hb => (hb ℂ _ (insertPair_mem M L₁ hj hN hL₁)).symm.trans
      (ha ℂ _ (insertPair_mem M L₁ hj hN hL₁))⟩
  let φ' (A : Type) [CommRing A] [Algebra ℂ A] (M : Chain A N n) : ExtensionFun (M.take hj) :=
    fun B _ f L₁ h =>
      @φ B _ (f.comp (algebraMap ℂ A)).toAlgebra (insertPair (M.map f) L₁ hj hN h)
        (insertPair_mem (M.map f) L₁ hj hN h)
  have hcongr : ∀ {B : Type} [CommRing B] (i i' : Algebra ℂ B) (L L' : Chain B N (n + 2)) hL hL',
      @algebraMap ℂ B _ _ i = @algebraMap ℂ B _ _ i' → L = L' →
        @φ B _ i L hL = @φ B _ i' L' hL' := by
    intro B _ i i' L L' hL hL' hi he
    obtain rfl : i = i' := Algebra.algebra_ext _ _ (RingHom.congr_fun hi)
    subst he
    rfl
  have hφ' : ∀ (A : Type) [CommRing A] [Algebra ℂ A] (M : Chain A N n),
      (φ' A M).IsNatural := by
    intro A _ _ M B B' _ _ f h L₁ hL hL'
    let := (f.comp (algebraMap ℂ A)).toAlgebra
    let := ((h.comp f).comp (algebraMap ℂ A)).toAlgebra
    have hmem := member_map_eq_comap _ hj hN (insertPair_mem (M.map f) L₁ hj hN hL) h
    refine (hcongr _ _ _ _ _ hmem rfl ?_).trans (hφ B B' ⟨h, fun _ => rfl⟩ _ _ hmem)
    rw [← insertPair_map (M.map f) L₁ hj hN hL h (hL'.trans (by rw [← map_map]; rfl))]
    congr 1
    rw [map_map]
  choose a ha huniq using fun (A : Type) (_ : CommRing A) (_ : Algebra ℂ A)
    (M : Chain A N n) => existsUnique_of_extension (hφ' A M) (show j < N by omega)
  have hψ : ChainFun.IsNatural (fun A _ _ M => a A _ _ M) := fun A B _ _ _ _ f M => by
    refine (huniq B _ _ _ _ fun B' _ g L₁ hL₁ => ?_).symm
    have hL₁' : L₁.truncate = (M.take hj).map (g.comp f.toRingHom) :=
      hL₁.trans (map_map _ _ (M.take hj))
    refine Eq.trans ?_ (ha A _ _ M B' (g.comp f.toRingHom) L₁ hL₁')
    refine hcongr _ _ _ _ _ _ ?_ ?_
    · change g.comp (algebraMap ℂ B) = (g.comp f.toRingHom).comp (algebraMap ℂ A)
      rw [RingHom.comp_assoc, f.toRingHom_eq_coe, f.comp_algebraMap]
    · congr 1
      rw [map_map]
  obtain ⟨c, hc, -⟩ := existsUnique_of_natural (φ := fun A _ _ M => a A _ _ M)
    (show n ≤ N by omega) hψ
  refine ⟨c, fun A _ _ L hL => ?_⟩
  rw [← hc A (dropPair L hj hN hL)]
  have h : (L.take (show j + 1 ≤ n + 2 by omega)).truncate =
      ((dropPair L hj hN hL).take hj).map (RingHom.id A) := by
    rw [map_id, take_dropPair L hj hN hL]
  refine Eq.trans ?_ (ha A _ _ (dropPair L hj hN hL) A (RingHom.id A) _ h)
  refine hcongr _ _ _ _ _ _ rfl ?_
  refine (congrArg Subtype.val ((capEquiv A hj hN).left_inv ⟨L, hL⟩)).symm.trans ?_
  dsimp only [capEquiv]
  congr 1
  exact (map_id _).symm

end Complex

end CautisKamnitzer.Chain
