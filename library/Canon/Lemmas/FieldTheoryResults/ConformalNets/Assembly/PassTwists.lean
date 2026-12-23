/-
Twists for converted collapses.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.IdentitySectors
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Swap.ExtendedImplementer

/-!
# Twists for converted collapses

An implementer of a diffeomorphism supported inside the white part implements it on the algebra
of the standard interval of a defect, and likewise on the black side. So a twist for a collapse,
moved back by the implementer, is a twist for the collapse followed by the diffeomorphism.

## Main results

* `FieldTheoryResults.ConformalNets.white_implements`, `FieldTheoryResults.ConformalNets.black_implements`: what an
  implementer in a white or black interval does in the standard interval.
* `FieldTheoryResults.ConformalNets.Operations.IsLeftTwist.exists_moved`,
  `FieldTheoryResults.ConformalNets.Operations.IsRightTwist.exists_moved`: twists moved back.
-/

open Set VonNeumannAlgebra ConformalNet
open scoped ContDiff

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open BiInterval (standard)

variable {A B : Net} {D : BicolouredNet A B} {K : Interval} {g : Interval.Emb K K} {w : ℝ → ℝ}

/-- **An implementer inside the white part implements the continuation** in a defect. -/
theorem white_implements (hA : A.IsConformal) (hD : D.IsDefect) {a : (A.alg K).Elements}
    (ha : IsImplementer A g a) (hlo : -1 < K.lo) (hhi : K.hi < 0) (hw : ContDiff ℝ ∞ w)
    (hwd : ∀ x, 0 < deriv w x) (hfix : ∀ x, x ≤ K.lo ∨ K.hi ≤ x → w x = x)
    (hg : ∀ x : K.carrier, (g x : ℝ) = w x) (j : BiInterval.WhiteEmb K standard)
    (hj : ∀ t, (j.toFun t : ℝ) = t) :
    ∃ f : BiInterval.Emb standard standard, (∀ t, (f.toFun t : ℝ) = w t) ∧
      ∀ z, D.white j a * z = D.map f z * D.white j a := by
  obtain ⟨hmem, -⟩ := Sector.mapsTo_and_range_ofFun (I := standard.toInterval) hw hwd
    (hfix _ (.inl hlo.le)) (hfix _ (.inr (hhi.le.trans (zero_le_one : (0 : ℝ) ≤ 1))))
  let f : BiInterval.Emb standard standard :=
    ⟨Interval.Emb.ofFun w hw (fun x _ => (hwd x).ne') hmem, -K.hi, neg_pos.2 hhi,
      fun x hx => hfix _ (.inr (by linarith [(abs_lt.1 hx).1]))⟩
  obtain ⟨m, hKm, hm⟩ := exists_between hhi
  have hlt : standard.lo < m := hlo.trans (K.lt.trans hKm)
  let L : Interval := standard.toInterval.initial hlt
  let w₀ : BiInterval.WhiteEmb L standard := standard.initialWhite hlt hm
  let i : Interval.Emb K L := Interval.Emb.incl (I := K) (J := L) hlo.le hKm.le
  have hji : j = w₀.comp i := BiInterval.WhiteEmb.ext (funext fun t => Subtype.ext (hj t))
  have hw₀ : w₀.IsPreserving := iff_of_true (fun _ _ h => h) rfl
  obtain ⟨hmemL, -⟩ := Sector.mapsTo_and_range_ofFun (I := L) hw hwd
    (hfix _ (.inl hlo.le)) (hfix _ (.inr hKm.le))
  let θ : Interval.Emb L L := Interval.Emb.ofFun w hw (fun x _ => (hwd x).ne') hmemL
  let J : BiInterval := ⟨⟨m, 1, hm.trans one_pos⟩, hm, one_pos, true⟩
  let p : BiInterval.Emb J standard := BiInterval.Emb.incl (I := J) (J := standard) hlt.le le_rfl
  refine ⟨f, fun _ => rfl, fun z => Subtype.ext ?_⟩
  refine Sector.comp_eq_of_generated (f₁ := D.map p) (f₂ := D.white w₀)
    (π := (D.alg standard).alg.toStarSubalgebra.subtype)
    (π' := compHom (D.alg standard).alg.toStarSubalgebra.subtype (D.map f) (D.map_oriented f) rfl)
    (isNormalMap_subtype _) (D.map_oriented f).normal (D.map_oriented p).map_star
    (D.white_oriented w₀).map_star (hD.additivity_white p w₀ ?_) (D.white j a).1 (fun y => ?_)
    (fun y => ?_) z
  · rw [show p.toEmb.range = Icc m 1 from Subtype.range_coe,
      show w₀.toEmb.range = Icc (-1 : ℝ) m from Subtype.range_coe, union_comm]
    exact Icc_union_Icc_eq_Icc hlt.le (hm.trans one_pos).le
  · refine congrArg Subtype.val (?_ : D.white j a * D.map p y = D.map f (D.map p y) * D.white j a)
    have e : f.comp p = p := BiInterval.Emb.ext (funext fun t => Subtype.ext
      (hfix _ (.inr (hKm.le.trans t.2.1))))
    rw [← D.map_comp, e]
    refine (hD.locality_white p j (disjoint_left.2 fun t h h' => ?_) y a).symm
    have h₁ : t ∈ interior (Ici m) := interior_mono (by rintro _ ⟨s, rfl⟩; exact s.2.1) h
    have h₂ : t ∈ interior (Iic m) := interior_mono
      (by rintro _ ⟨s, rfl⟩; exact (hj s).trans_le (s.2.2.trans hKm.le)) h'
    rw [interior_Ici] at h₁
    rw [interior_Iic] at h₂
    exact lt_asymm (mem_Ioi.1 h₁) h₂
  · refine congrArg Subtype.val
      (?_ : D.white j a * D.white w₀ y = D.map f (D.white w₀ y) * D.white j a)
    have e : f.compWhite w₀ = w₀.comp θ :=
      BiInterval.WhiteEmb.ext (funext fun _ => Subtype.ext rfl)
    rw [← D.map_white, e, D.white_comp, hji, D.white_comp,
      ← (D.white_oriented w₀).map_mul hw₀, ← (D.white_oriented w₀).map_mul hw₀]
    refine congrArg (D.white w₀) ?_
    have h := ha.extend hA (J := L) (r := 0) (hlo.trans_eq (add_zero K.lo).symm)
      ((add_zero K.hi).trans_lt hKm)
      (i := i) (fun t => (add_zero _).symm) hw hwd
      (fun x => by simpa using hg x) (fun x hx => hfix x (by simpa using hx))
      (Interval.Emb.id L) θ (fun _ => rfl) y
    rwa [A.map_id] at h

/-- **An implementer inside the black part implements the continuation** in a defect. -/
theorem black_implements (hB : B.IsConformal) (hD : D.IsDefect) {a : (B.alg K).Elements}
    (ha : IsImplementer B g a) (hlo : 0 < K.lo) (hhi : K.hi < 1) (hw : ContDiff ℝ ∞ w)
    (hwd : ∀ x, 0 < deriv w x) (hfix : ∀ x, x ≤ K.lo ∨ K.hi ≤ x → w x = x)
    (hg : ∀ x : K.carrier, (g x : ℝ) = w x) (j : BiInterval.BlackEmb K standard)
    (hj : ∀ t, (j.toFun t : ℝ) = t) :
    ∃ f : BiInterval.Emb standard standard, (∀ t, (f.toFun t : ℝ) = w t) ∧
      ∀ z, D.black j a * z = D.map f z * D.black j a := by
  obtain ⟨hmem, -⟩ := Sector.mapsTo_and_range_ofFun (I := standard.toInterval) hw hwd
    (hfix _ (.inl ((show (-1 : ℝ) ≤ 0 by norm_num).trans hlo.le))) (hfix _ (.inr hhi.le))
  let f : BiInterval.Emb standard standard :=
    ⟨Interval.Emb.ofFun w hw (fun x _ => (hwd x).ne') hmem, K.lo, hlo,
      fun x hx => hfix _ (.inl (abs_lt.1 hx).2.le)⟩
  obtain ⟨m, hm, hKm⟩ := exists_between hlo
  have hlt : m < standard.hi := (hKm.trans K.lt).trans hhi
  let L : Interval := standard.toInterval.final hlt
  let w₀ : BiInterval.BlackEmb L standard := standard.finalBlack hm hlt
  let i : Interval.Emb K L := Interval.Emb.incl (I := K) (J := L) hKm.le hhi.le
  have hji : j = w₀.comp i := BiInterval.BlackEmb.ext (funext fun t => Subtype.ext (hj t))
  have hw₀ : w₀.IsPreserving := iff_of_true (fun _ _ h => h) rfl
  obtain ⟨hmemL, -⟩ := Sector.mapsTo_and_range_ofFun (I := L) hw hwd
    (hfix _ (.inl hKm.le)) (hfix _ (.inr hhi.le))
  let θ : Interval.Emb L L := Interval.Emb.ofFun w hw (fun x _ => (hwd x).ne') hmemL
  let J : BiInterval := ⟨⟨-1, m, by linarith⟩, neg_one_lt_zero, hm, true⟩
  let p : BiInterval.Emb J standard := BiInterval.Emb.incl (I := J) (J := standard) le_rfl hlt.le
  refine ⟨f, fun _ => rfl, fun z => Subtype.ext ?_⟩
  refine Sector.comp_eq_of_generated (f₁ := D.map p) (f₂ := D.black w₀)
    (π := (D.alg standard).alg.toStarSubalgebra.subtype)
    (π' := compHom (D.alg standard).alg.toStarSubalgebra.subtype (D.map f) (D.map_oriented f) rfl)
    (isNormalMap_subtype _) (D.map_oriented f).normal (D.map_oriented p).map_star
    (D.black_oriented w₀).map_star (hD.additivity_black p w₀ ?_) (D.black j a).1 (fun y => ?_)
    (fun y => ?_) z
  · rw [show p.toEmb.range = Icc (-1 : ℝ) m from Subtype.range_coe,
      show w₀.toEmb.range = Icc m 1 from Subtype.range_coe]
    exact Icc_union_Icc_eq_Icc (by linarith) hlt.le
  · refine congrArg Subtype.val (?_ : D.black j a * D.map p y = D.map f (D.map p y) * D.black j a)
    have e : f.comp p = p := BiInterval.Emb.ext (funext fun t => Subtype.ext
      (hfix _ (.inl (t.2.2.trans hKm.le))))
    rw [← D.map_comp, e]
    refine (hD.locality_black p j (disjoint_left.2 fun t h h' => ?_) y a).symm
    have h₁ : t ∈ interior (Iic m) := interior_mono (by rintro _ ⟨s, rfl⟩; exact s.2.2) h
    have h₂ : t ∈ interior (Ici m) := interior_mono
      (by rintro _ ⟨s, rfl⟩; exact hKm.le.trans (s.2.1.trans_eq (hj s).symm)) h'
    rw [interior_Iic] at h₁
    rw [interior_Ici] at h₂
    exact lt_asymm (mem_Ioi.1 h₂) h₁
  · refine congrArg Subtype.val
      (?_ : D.black j a * D.black w₀ y = D.map f (D.black w₀ y) * D.black j a)
    have e : f.compBlack w₀ = w₀.comp θ :=
      BiInterval.BlackEmb.ext (funext fun _ => Subtype.ext rfl)
    rw [← D.map_black, e, D.black_comp, hji, D.black_comp,
      ← (D.black_oriented w₀).map_mul hw₀, ← (D.black_oriented w₀).map_mul hw₀]
    refine congrArg (D.black w₀) ?_
    have h := ha.extend hB (J := L) (r := 0) (hKm.trans_eq (add_zero K.lo).symm)
      ((add_zero K.hi).trans_lt hhi)
      (i := i) (fun t => (add_zero _).symm) hw hwd
      (fun x => by simpa using hg x) (fun x hx => hfix x (by simpa using hx))
      (Interval.Emb.id L) θ (fun _ => rfl) y
    rwa [B.map_id] at h

/-- A map that a unitary implements is conjugation by it: it is bijective, and the adjoint
carries it back. -/
theorem bijective_of_mul_eq {M : VonNeumannAlgCat.{0}} {F : M.Elements → M.Elements}
    {v : M.Elements} (hv : v ∈ unitary M.Elements) (h : ∀ z, v * z = F z * v) :
    Function.Bijective F ∧ ∀ z, star v * F z = z * star v := by
  have hb : ∀ z, star v * F z = z * star v := fun z => by
    have hF : F z = v * z * star v := by
      rw [h, mul_assoc, Unitary.mul_star_self_of_mem hv, mul_one]
    rw [hF, ← mul_assoc, ← mul_assoc, Unitary.star_mul_self_of_mem hv, one_mul]
  refine ⟨⟨fun x y e => ?_, fun z => ⟨star v * z * v, ?_⟩⟩, hb⟩
  · have e' : x * star v = y * star v := by rw [← hb, ← hb, e]
    have := congrArg (· * v) e'
    simpa only [mul_assoc, Unitary.star_mul_self_of_mem hv, mul_one] using this
  · have e := congrArg (· * star v) (h (star v * z * v))
    simp only [← mul_assoc, Unitary.mul_star_self_of_mem hv, one_mul] at e
    rw [mul_assoc z, mul_assoc (F _), Unitary.mul_star_self_of_mem hv, mul_one, mul_one] at e
    exact e.symm

namespace Operations

variable {O : Operations}

/-- **Left twists moved back.** A left twist, moved back by implementers inside the white part,
is one for the collapse followed by the diffeomorphism they implement. -/
theorem IsLeftTwist.exists_moved {c c' : ℝ → ℝ} {hc : IsGapCollapse c} (hc' : IsGapCollapse c')
    {u : ∀ {A B : FiniteNet} (D : Defect A B),
      (O.standard D).space ≃ₗᵢ[ℂ] (O.leftUnit D).sector.space}
    (hu : O.IsLeftTwist hc u) (hlo : -1 < K.lo) (hhi : K.hi < 0) (hw : ContDiff ℝ ∞ w)
    (hwd : ∀ x, 0 < deriv w x) (hfix : ∀ x, x ≤ K.lo ∨ K.hi ≤ x → w x = x)
    (hg : ∀ x : K.carrier, (g x : ℝ) = w x) (hcc : ∀ y, c' y = w (c y))
    (a : ∀ A : FiniteNet, (A.net.alg K).Elements) (ha : ∀ A, IsImplementer A.net g (a A)) :
    ∃ u' : ∀ {A B : FiniteNet} (D : Defect A B),
        (O.standard D).space ≃ₗᵢ[ℂ] (O.leftUnit D).sector.space,
      O.IsLeftTwist hc' u' ∧ ∀ {A B : FiniteNet} (D : Defect A B)
        (j : BiInterval.WhiteEmb K BiInterval.standard), (∀ t, (j.toFun t : ℝ) = t) →
          ∀ v, u' D v = u D ((O.standard D).rep (D.net.white j (star (a A))) v) := by
  let j : BiInterval.WhiteEmb K BiInterval.standard :=
    ⟨Interval.Emb.incl hlo.le (hhi.le.trans zero_le_one), fun t => t.2.2.trans_lt hhi⟩
  have hj : j.IsPreserving := iff_of_true (fun _ _ h => h) rfl
  have hb : ∀ {A B : FiniteNet} (D : Defect A B),
      D.net.white j (star (a A)) ∈ unitary (D.net.alg BiInterval.standard).Elements :=
    fun {A B} D => Unitary.map_mem ((D.net.white_oriented j).toNormalStarAlgHom hj).toStarAlgHom
      (Unitary.star_mem (ha A).1)
  let R : ∀ {A B : FiniteNet} (D : Defect A B),
      (O.standard D).space ≃ₗᵢ[ℂ] (O.standard D).space := fun {A B} D =>
    Unitary.linearIsometryEquiv
      ⟨(O.standard D).rep (D.net.white j (star (a A))), Unitary.map_mem _ (hb D)⟩
  refine ⟨fun {A B} D => (R D).trans (u D), fun {A B} D => ?_, fun {A B} D j' hj' v => ?_⟩
  · obtain ⟨α, hα, hl, hr⟩ := hu D
    obtain ⟨f, hf, hv⟩ := white_implements A.isConformal D.isDefect (ha A) hlo hhi hw hwd hfix hg
      j (fun _ => rfl)
    have hva : D.net.white j (a A) ∈ unitary (D.net.alg BiInterval.standard).Elements :=
      Unitary.map_mem ((D.net.white_oriented j).toNormalStarAlgHom hj).toStarAlgHom (ha A).1
    obtain ⟨hf', hback⟩ := bijective_of_mul_eq hva hv
    refine ⟨((D.net.map_oriented f).toNormalStarAlgHom rfl).comp α,
      ⟨hf'.comp hα.1, fun x => ?_, fun y => ?_⟩, fun x v => ?_, fun y v => ?_⟩
    · show D.net.map f (α ((O.fusion (Defect.identity A) D).left BiInterval.standard x)) = _
      refine (congrArg (D.net.map f) (hα.2.1 x)).trans ((D.net.map_white f _ x).symm.trans ?_)
      exact congrArg (fun e => D.net.white e x) (BiInterval.WhiteEmb.ext (funext fun t =>
        Subtype.ext ((hf _).trans (hcc _).symm)))
    · show D.net.map f (α ((O.fusion (Defect.identity A) D).right BiInterval.standard y)) = _
      refine (congrArg (D.net.map f) (hα.2.2 y)).trans ((D.net.map_comp f _ y).symm.trans ?_)
      exact congrArg (fun e => D.net.map e y) (BiInterval.Emb.ext (funext fun t =>
        Subtype.ext ((hf _).trans (hcc _).symm)))
    · refine Eq.trans (congrArg (u D) ?_) (hl x (R D v))
      show (O.standard D).rep (D.net.white j (star (a A)))
          ((O.standard D).rep (D.net.map f (α x)) v) =
        (O.standard D).rep (α x) ((O.standard D).rep (D.net.white j (star (a A))) v)
      rw [← (O.standard D).rep_mul_apply, ← (O.standard D).rep_mul_apply,
        (D.net.white_oriented j).map_star]
      exact congrArg (fun z => (O.standard D).rep z v) (hback (α x))
    · exact (congrArg (u D) ((O.standard D).rep_right_comm _ _ v)).trans (hr y (R D v))
  · obtain rfl : j = j' := BiInterval.WhiteEmb.ext (funext fun t => Subtype.ext (hj' t).symm)
    rfl

/-- **Right twists moved back.** A right twist, moved back by implementers inside the black part,
is one for the collapse followed, in the mirror, by the diffeomorphism they implement. -/
theorem IsRightTwist.exists_moved {c c' : ℝ → ℝ} {hc : IsGapCollapse c} (hc' : IsGapCollapse c')
    {u : ∀ {A B : FiniteNet} (D : Defect A B),
      (O.standard D).space ≃ₗᵢ[ℂ] (O.rightUnit D).sector.space}
    (hu : O.IsRightTwist hc u) (hlo : 0 < K.lo) (hhi : K.hi < 1) (hw : ContDiff ℝ ∞ w)
    (hwd : ∀ x, 0 < deriv w x) (hfix : ∀ x, x ≤ K.lo ∨ K.hi ≤ x → w x = x)
    (hg : ∀ x : K.carrier, (g x : ℝ) = w x) (hcc : ∀ y, -c' y = w (-c y))
    (a : ∀ B : FiniteNet, (B.net.alg K).Elements) (ha : ∀ B, IsImplementer B.net g (a B)) :
    ∃ u' : ∀ {A B : FiniteNet} (D : Defect A B),
        (O.standard D).space ≃ₗᵢ[ℂ] (O.rightUnit D).sector.space,
      O.IsRightTwist hc' u' ∧ ∀ {A B : FiniteNet} (D : Defect A B)
        (j : BiInterval.BlackEmb K BiInterval.standard), (∀ t, (j.toFun t : ℝ) = t) →
          ∀ v, u' D v = u D ((O.standard D).rep (D.net.black j (star (a B))) v) := by
  let j : BiInterval.BlackEmb K BiInterval.standard :=
    ⟨Interval.Emb.incl ((show (-1 : ℝ) ≤ 0 by norm_num).trans hlo.le) hhi.le,
      fun t => hlo.trans_le t.2.1⟩
  have hj : j.IsPreserving := iff_of_true (fun _ _ h => h) rfl
  have hb : ∀ {A B : FiniteNet} (D : Defect A B),
      D.net.black j (star (a B)) ∈ unitary (D.net.alg BiInterval.standard).Elements :=
    fun {A B} D => Unitary.map_mem ((D.net.black_oriented j).toNormalStarAlgHom hj).toStarAlgHom
      (Unitary.star_mem (ha B).1)
  let R : ∀ {A B : FiniteNet} (D : Defect A B),
      (O.standard D).space ≃ₗᵢ[ℂ] (O.standard D).space := fun {A B} D =>
    Unitary.linearIsometryEquiv
      ⟨(O.standard D).rep (D.net.black j (star (a B))), Unitary.map_mem _ (hb D)⟩
  refine ⟨fun {A B} D => (R D).trans (u D), fun {A B} D => ?_, fun {A B} D j' hj' v => ?_⟩
  · obtain ⟨α, hα, hl, hr⟩ := hu D
    obtain ⟨f, hf, hv⟩ := black_implements B.isConformal D.isDefect (ha B) hlo hhi hw hwd hfix hg
      j (fun _ => rfl)
    have hva : D.net.black j (a B) ∈ unitary (D.net.alg BiInterval.standard).Elements :=
      Unitary.map_mem ((D.net.black_oriented j).toNormalStarAlgHom hj).toStarAlgHom (ha B).1
    obtain ⟨hf', hback⟩ := bijective_of_mul_eq hva hv
    refine ⟨((D.net.map_oriented f).toNormalStarAlgHom rfl).comp α,
      ⟨hf'.comp hα.1, fun x => ?_, fun y => ?_⟩, fun x v => ?_, fun y v => ?_⟩
    · show D.net.map f (α ((O.fusion D (Defect.identity B)).left BiInterval.standard x)) = _
      refine (congrArg (D.net.map f) (hα.2.1 x)).trans ((D.net.map_comp f _ x).symm.trans ?_)
      exact congrArg (fun e => D.net.map e x) (BiInterval.Emb.ext (funext fun t =>
        Subtype.ext ((hf _).trans (hcc _).symm)))
    · show D.net.map f (α ((O.fusion D (Defect.identity B)).right BiInterval.standard y)) = _
      refine (congrArg (D.net.map f) (hα.2.2 y)).trans ((D.net.map_black f _ y).symm.trans ?_)
      exact congrArg (fun e => D.net.black e y) (BiInterval.BlackEmb.ext (funext fun t =>
        Subtype.ext ((hf _).trans (hcc _).symm)))
    · refine Eq.trans (congrArg (u D) ?_) (hl x (R D v))
      show (O.standard D).rep (D.net.black j (star (a B)))
          ((O.standard D).rep (D.net.map f (α x)) v) =
        (O.standard D).rep (α x) ((O.standard D).rep (D.net.black j (star (a B))) v)
      rw [← (O.standard D).rep_mul_apply, ← (O.standard D).rep_mul_apply,
        (D.net.black_oriented j).map_star]
      exact congrArg (fun z => (O.standard D).rep z v) (hback (α x))
    · exact (congrArg (u D) ((O.standard D).rep_right_comm _ _ v)).trans (hr y (R D v))
  · obtain rfl : j = j' := BiInterval.BlackEmb.ext (funext fun t => Subtype.ext (hj' t).symm)
    rfl

end Operations

end FieldTheoryResults.ConformalNets

end
