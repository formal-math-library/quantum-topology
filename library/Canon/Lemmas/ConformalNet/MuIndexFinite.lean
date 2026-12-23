import Canon.ConformalNet.MuIndex
import Canon.Lemmas.ConformalNet.CircleDuality
import Canon.Lemmas.Subfactor.ExpectationTransport
import Canon.Lemmas.VonNeumann.FactorTypes

/-!
# Finite μ-index from an inclusion inside an interval

Cut an interval into three thirds `L`, `C`, `R`. By Haag duality on the circle an irreducible net
represents its algebra on a vacuum sector so that `A(L) ∨ A(R)` becomes the algebra of one pair of
opposite quarters and the relative commutant of `A(C)` the commutant of the other pair. Hence a
normal expectation of finite index between the two makes the μ-index finite.

## Main results

* `ConformalNet.Net.IsConformal.muIndex_ne_top_of_thirds`: this criterion.
-/

open Set VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

namespace Net

variable {A : Net} {I J K : Interval}

/-- An embedding with a two-sided inverse has a surjective map. -/
theorem map_surjective_of_inverse (A : Net) (f : Interval.Emb I J) (g : Interval.Emb J I)
    (h : f.comp g = Interval.Emb.id J) : Function.Surjective (A.map f) :=
  fun y => ⟨A.map g y, by rw [← A.map_comp, h, A.map_id]⟩

/-- Factoring an embedding through a bijection does not change the image of its map. -/
theorem range_map_comp (A : Net) (f : Interval.Emb J K) {e : Interval.Emb I J}
    (he : Function.Surjective (A.map e)) {g : Interval.Emb I K} (hg : g = f.comp e) :
    Set.range (A.map g) = Set.range (A.map f) := by
  subst hg
  rw [show ⇑(A.map (f.comp e)) = A.map f ∘ A.map e from funext (A.map_comp f e),
    he.range_comp]

/-- The affine identification of two intervals has a surjective map. -/
theorem surjective_map_affine (A : Net) (I J : Interval) :
    Function.Surjective (A.map (Interval.affine I J)) :=
  A.map_surjective_of_inverse _ _ (Interval.affine_comp_affine_self J I)

section Quarter

variable (hA : A.IsConformal) (h₁ : upperHalf.lo < -1 / 2) (h₂ : (-1 / 2 : ℝ) < upperHalf.hi)
  (S : StandardForm (A.alg upperHalf).alg)
  (Φ : (A.alg (upperHalf.final h₂).doubleHi).Elements →⋆ₐ[ℂ] (S.space →L[ℂ] S.space))
  (hΦn : IsNormalMap fun z => Φ z)
  (hΦσ : ∀ y, Φ (A.map (Interval.Emb.incl (I := upperHalf.final h₂)
      (J := (upperHalf.final h₂).doubleHi) (le_refl (-1 / 2 : ℝ))
      (show (1 : ℝ) ≤ 2 * 1 - -1 / 2 by norm_num)) y) =
    S.rep (A.map (Interval.Emb.incl (I := upperHalf.final h₂) (J := upperHalf) h₁.le
      (le_refl upperHalf.hi)) y))
  (hΦτ : ∀ y, Φ (A.map (upperHalf.final h₂).reflectHi y) =
    (S.right (A.map (Interval.Emb.incl (I := upperHalf.final h₂) (J := upperHalf) h₁.le
      (le_refl upperHalf.hi)) y)).unop)

include hΦσ hΦτ

/-- Both actions of the right quarter come from the middle `[1/2, 3/2]` of the double. -/
theorem mem_range_of_mem_quarter {T : S.space →L[ℂ] S.space}
    (hT : T ∈ A.mirroredActions S (Interval.Emb.incl (I := upperRight) (J := upperHalf)
      (show (-1 : ℝ) ≤ 1 / 2 by norm_num) (le_refl (1 : ℝ)))) :
    ∃ z, Φ (A.map (Interval.Emb.incl (I := ⟨1 / 2, 3 / 2, by norm_num⟩)
      (J := (upperHalf.final h₂).doubleHi) (show (-1 / 2 : ℝ) ≤ 1 / 2 by norm_num)
      (show (3 / 2 : ℝ) ≤ 2 * 1 - -1 / 2 by norm_num)) z) = T := by
  set incr : Interval.Emb upperRight (upperHalf.final h₂) :=
    Interval.Emb.incl (I := upperRight) (J := upperHalf.final h₂)
      (show (-1 / 2 : ℝ) ≤ 1 / 2 by norm_num) (le_refl (1 : ℝ))
  rcases hT with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · refine ⟨A.map (Interval.Emb.incl (I := upperRight) (J := ⟨1 / 2, 3 / 2, by norm_num⟩)
      (le_refl (1 / 2 : ℝ)) (show (1 : ℝ) ≤ 3 / 2 by norm_num)) w, ?_⟩
    rw [← A.map_comp]
    refine Eq.trans ?_ ((hΦσ (A.map incr w)).trans ?_)
    · rw [← A.map_comp]; rfl
    · rw [← A.map_comp]; rfl
  · refine ⟨A.map (Interval.Emb.reflect (I := upperRight) (J := ⟨1 / 2, 3 / 2, by norm_num⟩) 2
      (show (1 / 2 : ℝ) ≤ 2 - 1 by norm_num) (show 2 - (1 / 2 : ℝ) ≤ 3 / 2 by norm_num)) w, ?_⟩
    rw [← A.map_comp]
    refine Eq.trans ?_ ((hΦτ (A.map incr w)).trans ?_)
    · rw [← A.map_comp]
      exact congrArg (fun f => Φ (A.map f w)) (Interval.Emb.ext (funext fun t =>
        Subtype.ext (show 2 - (t : ℝ) = 2 * 1 - t by ring)))
    · rw [← A.map_comp]; rfl

include hA hΦn

/-- What commutes with both actions of the right quarter commutes with the middle `[1/2, 3/2]` of
the double. -/
theorem IsConformal.commute_of_commute_quarter (a : (A.alg (upperHalf.final h₂).doubleHi).Elements)
    (h : ∀ T ∈ A.mirroredActions S (Interval.Emb.incl (I := upperRight) (J := upperHalf)
      (show (-1 : ℝ) ≤ 1 / 2 by norm_num) (le_refl (1 : ℝ))), Commute T (Φ a)) :
    ∀ z, Commute (Φ a) (Φ (A.map (Interval.Emb.incl (I := ⟨1 / 2, 3 / 2, by norm_num⟩)
      (J := (upperHalf.final h₂).doubleHi) (show (-1 / 2 : ℝ) ≤ 1 / 2 by norm_num)
      (show (3 / 2 : ℝ) ≤ 2 * 1 - -1 / 2 by norm_num)) z)) := by
  set C₀ : Interval := ⟨1 / 2, 3 / 2, by norm_num⟩
  set qr : Interval.Emb upperRight upperHalf :=
    Interval.Emb.incl (show (-1 : ℝ) ≤ 1 / 2 by norm_num) (le_refl (1 : ℝ))
  set incC : Interval.Emb C₀ (upperHalf.final h₂).doubleHi :=
    Interval.Emb.incl (show (-1 / 2 : ℝ) ≤ 1 / 2 by norm_num)
      (show (3 / 2 : ℝ) ≤ 2 * 1 - -1 / 2 by norm_num)
  have hincC : incC.IsPreserving := Interval.Emb.isPreserving_incl _ _
  set σC : Interval.Emb upperRight C₀ := Interval.Emb.incl (le_refl (1 / 2 : ℝ))
    (show (1 : ℝ) ≤ 3 / 2 by norm_num)
  set τC : Interval.Emb upperRight C₀ := Interval.Emb.reflect 2
    (show (1 / 2 : ℝ) ≤ 2 - 1 by norm_num) (show 2 - (1 / 2 : ℝ) ≤ 3 / 2 by norm_num) with hτC
  have hcovC : σC.range ∪ τC.range = C₀.carrier := by
    rw [range_eq_Icc_of_forall_eq _ (fun _ => rfl)]
    ext t
    simp only [hτC, Interval.Emb.range, Set.mem_union, Set.mem_range, Interval.Emb.reflect,
      Interval.Emb.ofFun, Subtype.exists, Interval.carrier, mem_Icc, upperRight, C₀]
    constructor
    · rintro (⟨h, h'⟩ | ⟨a, ⟨h, h'⟩, rfl⟩) <;> exact ⟨by linarith, by linarith⟩
    · rintro ⟨h, h'⟩
      rcases le_total t 1 with ht | ht
      · exact .inl ⟨h, ht⟩
      · exact .inr ⟨2 - t, ⟨by linarith, by linarith⟩, by ring⟩
  set incr : Interval.Emb upperRight (upperHalf.final h₂) :=
    Interval.Emb.incl (I := upperRight) (J := upperHalf.final h₂)
      (show (-1 / 2 : ℝ) ≤ 1 / 2 by norm_num) (le_refl (1 : ℝ))
  have hσC : ∀ x, Φ (A.map incC (A.map σC x)) = S.rep (A.map qr x) := fun x => by
    rw [← A.map_comp, show incC.comp σC = (Interval.Emb.incl (I := upperHalf.final h₂)
      (J := (upperHalf.final h₂).doubleHi) (le_refl (-1 / 2 : ℝ))
      (show (1 : ℝ) ≤ 2 * 1 - -1 / 2 by norm_num)).comp incr from Interval.Emb.ext rfl,
      A.map_comp, hΦσ,
      ← A.map_comp]
    rfl
  have hτC' : ∀ x, Φ (A.map incC (A.map τC x)) = (S.right (A.map qr x)).unop := fun x => by
    rw [← A.map_comp, show incC.comp τC = (upperHalf.final h₂).reflectHi.comp incr from
      Interval.Emb.ext (funext fun t =>
      Subtype.ext (show 2 - (t : ℝ) = 2 * 1 - t by ring)), A.map_comp, hΦτ, ← A.map_comp]
    rfl
  have hs : ∀ T ∈ A.mirroredActions S qr, Commute T (Φ (star a)) := by
    intro T hT
    have h' := (h (star T) ?_).star_star
    · rwa [star_star, ← StarHomClass.map_star] at h'
    rcases hT with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · exact .inl ⟨star w, by simp only [A.map_star, StarHomClass.map_star]⟩
    · exact .inr ⟨star w, by simp only [A.map_star, StarHomClass.map_star, MulOpposite.unop_star]⟩
  have key := hA.commute_of_pieces σC τC hcovC (Φ.comp (A.mapHom incC hincC))
    (hΦn.comp (A.normalMapHom incC hincC)) (T := {Φ a, Φ (star a)})
    (by
      rintro _ (rfl | rfl)
      · exact .inr (StarHomClass.map_star Φ a).symm
      · exact .inl (by rw [← StarHomClass.map_star, star_star]))
    (fun w t ht => by
      show Commute t (Φ (A.map incC (A.map σC w)))
      rw [hσC]
      rcases ht with rfl | rfl
      · exact (h _ (.inl ⟨w, rfl⟩)).symm
      · exact (hs _ (.inl ⟨w, rfl⟩)).symm)
    (fun w t ht => by
      show Commute t (Φ (A.map incC (A.map τC w)))
      rw [hτC']
      rcases ht with rfl | rfl
      · exact (h _ (.inr ⟨w, rfl⟩)).symm
      · exact (hs _ (.inr ⟨w, rfl⟩)).symm)
  exact fun z => key z _ (.inl rfl)

end Quarter

/-- **Finite μ-index from thirds.**  For an irreducible conformal net, a normal conditional
expectation of finite index from the relative commutant of the middle third onto the algebra of
the outer thirds makes the μ-index finite. -/
theorem IsConformal.muIndex_ne_top_of_thirds (hA : A.IsConformal) (hirr : A.IsIrreducible)
    {J L C R : Interval} (l : Interval.Emb L J) (c : Interval.Emb C J) (r : Interval.Emb R J)
    (hl : ∀ t, (l t : ℝ) = t) (hc : ∀ t, (c t : ℝ) = t) (hr : ∀ t, (r t : ℝ) = t)
    (hLlo : L.lo = J.lo) (hLC : L.hi = C.lo) (hCR : C.hi = R.lo) (hRhi : R.hi = J.hi)
    (hlen : L.hi - L.lo = C.hi - C.lo) (hlen₂ : C.hi - C.lo = R.hi - R.lo)
    {M₀ : VonNeumannAlgebra (A.alg J).space}
    (hM₀ : ∀ T, T ∈ M₀ ↔ T ∈ (A.alg J).alg ∧ ∀ z, Commute T (A.map c z).1)
    {E : ((A.alg J).space →L[ℂ] (A.alg J).space) → (A.alg J).space →L[ℂ] (A.alg J).space}
    (hE : Subfactor.IsExpectation
      (generated (Set.range (fun x => (A.map l x).1) ∪ Set.range fun x => (A.map r x).1)) M₀ E)
    (hEn : Subfactor.IsNormalOn M₀ E)
    (hfin : Subfactor.kosakiIndex
      (generated (Set.range (fun x => (A.map l x).1) ∪ Set.range fun x => (A.map r x).1)) M₀ E
        ≠ ⊤) :
    A.muIndex ≠ ⊤ := by
  have h₁ : upperHalf.lo < -1 / 2 := show (-1 : ℝ) < -1 / 2 by norm_num
  have h₂ : (-1 / 2 : ℝ) < upperHalf.hi := show (-1 / 2 : ℝ) < 1 by norm_num
  obtain ⟨S, Φ, hΦn, hΦσ, hΦτ, hdual⟩ := hA.exists_rep_double h₁ h₂
  set g := Interval.affine J (upperHalf.final h₂).doubleHi with hgdef
  have hgp : g.IsPreserving := Interval.isPreserving_affine J (upperHalf.final h₂).doubleHi
  have hgval : ∀ t : J.carrier,
      (g t : ℝ) = -1 / 2 + ((t : ℝ) - J.lo) / (L.hi - L.lo) := fun t => by
    have h3 : J.hi - J.lo = 3 * (L.hi - L.lo) := by linarith
    rw [hgdef, Interval.coe_affine_apply]
    simp only [Interval.doubleHi, Interval.final, upperHalf, h3]
    field_simp [(sub_pos.2 L.lt).ne']
    ring
  -- the faithful representation of `A(J)` on the vacuum sector
  set χ := Φ.comp (A.mapHom g hgp) with hχdef
  have hχn : IsNormalMap fun z => χ z := hΦn.comp (A.normalMapHom g hgp)
  have hJ : Nontrivial (A.alg J).space :=
    Subfactor.nontrivial_of_kosakiIndex_ne_top hfin
  have hS : Nontrivial S.space := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have h1 : (1 : (A.alg upperHalf).Elements) = 0 :=
      S.rep_injective (ContinuousLinearMap.ext fun v => Subsingleton.elim _ _)
    have h2 := congrArg (A.map (Interval.affine upperHalf J)) h1
    rw [A.map_one, _root_.map_zero] at h2
    obtain ⟨v, hv⟩ := exists_ne (0 : (A.alg J).space)
    exact hv (congrArg (fun T : (A.alg J).Elements => T.1 v) h2)
  have hinj : Function.Injective χ :=
    IsNormalMap.injective_of_isFactorB χ hχn (isFactor_iff_isFactorB.1 (hirr J))
  have hgsurj : Function.Surjective (A.map g) := A.surjective_map_affine _ _
  -- the quarters of the circle
  set mid : Interval.Emb upperMiddle upperHalf :=
    Interval.Emb.incl (by norm_num [upperMiddle, upperHalf]) (by norm_num [upperMiddle, upperHalf])
  set incm : Interval.Emb upperMiddle (upperHalf.final h₂) :=
    Interval.Emb.incl (I := upperMiddle) (J := upperHalf.final h₂) (le_refl (-1 / 2 : ℝ))
      (show (1 / 2 : ℝ) ≤ 1 by norm_num)
  set σ : Interval.Emb (upperHalf.final h₂) (upperHalf.final h₂).doubleHi :=
    Interval.Emb.incl (le_refl (-1 / 2 : ℝ)) (show (1 : ℝ) ≤ 2 * 1 - -1 / 2 by norm_num)
  set τ : Interval.Emb (upperHalf.final h₂) (upperHalf.final h₂).doubleHi :=
    (upperHalf.final h₂).reflectHi
  have hL : Set.range (fun x => χ (A.map l x)) = Set.range fun x => S.rep (A.map mid x) := by
    have e : Set.range (A.map (g.comp l)) = Set.range (A.map (σ.comp incm)) :=
      A.range_map_comp _ (A.surjective_map_affine L upperMiddle)
        (Interval.Emb.ext (funext fun t => Subtype.ext (by
          show (g (l t) : ℝ) = Interval.affine L upperMiddle t
          rw [hgval, hl, Interval.coe_affine_apply]
          simp only [upperMiddle, hLlo]
          ring)))
    have : ∀ x, S.rep (A.map mid x) = Φ (A.map (σ.comp incm) x) := fun x => by
      rw [A.map_comp, hΦσ, ← A.map_comp]
      rfl
    simp only [hχdef, StarAlgHom.comp_apply, mapHom_apply, ← A.map_comp, this]
    exact (Set.range_comp Φ _).trans ((congrArg (Φ '' ·) e).trans (Set.range_comp Φ _).symm)
  have hR : Set.range (fun x => χ (A.map r x)) =
      Set.range fun x => (S.right (A.map mid x)).unop := by
    set flip : Interval.Emb upperMiddle upperMiddle :=
      Interval.Emb.reflect 0 (by norm_num [upperMiddle]) (by norm_num [upperMiddle])
    have hflip : flip.comp flip = Interval.Emb.id upperMiddle :=
      Interval.Emb.ext (funext fun t => Subtype.ext (sub_sub_cancel (0 : ℝ) (t : ℝ)))
    have hsurj : Function.Surjective (A.map (flip.comp (Interval.affine R upperMiddle))) := by
      rw [show ⇑(A.map (flip.comp (Interval.affine R upperMiddle))) =
        A.map flip ∘ A.map (Interval.affine R upperMiddle) from funext (A.map_comp _ _)]
      exact (A.map_surjective_of_inverse flip flip hflip).comp
        (A.surjective_map_affine R upperMiddle)
    have e : Set.range (A.map (g.comp r)) = Set.range (A.map (τ.comp incm)) :=
      A.range_map_comp _ hsurj (Interval.Emb.ext (funext fun t => Subtype.ext (by
          show (g (r t) : ℝ) = 2 * (1 : ℝ) - (0 - Interval.affine R upperMiddle t)
          rw [hgval, hr, Interval.coe_affine_apply]
          simp only [upperMiddle]
          rw [show L.hi - L.lo = R.hi - R.lo from hlen.trans hlen₂,
            show J.lo = R.lo - 2 * (R.hi - R.lo) by linarith]
          field_simp [(sub_pos.2 R.lt).ne']
          ring)))
    have : ∀ x, (S.right (A.map mid x)).unop = Φ (A.map (τ.comp incm) x) := fun x => by
      rw [A.map_comp, hΦτ, ← A.map_comp]
      rfl
    simp only [hχdef, StarAlgHom.comp_apply, mapHom_apply, ← A.map_comp, this]
    exact (Set.range_comp Φ _).trans ((congrArg (Φ '' ·) e).trans (Set.range_comp Φ _).symm)
  -- the middle third becomes the quarter around `1`
  set C₀ : Interval := ⟨1 / 2, 3 / 2, by norm_num⟩
  set ql : Interval.Emb upperLeft upperHalf :=
    Interval.Emb.incl (by norm_num [upperLeft, upperHalf]) (by norm_num [upperLeft, upperHalf])
  set qr : Interval.Emb upperRight upperHalf :=
    Interval.Emb.incl (by norm_num [upperRight, upperHalf]) (by norm_num [upperRight, upperHalf])
  set incC : Interval.Emb C₀ (upperHalf.final h₂).doubleHi :=
    Interval.Emb.incl (show (-1 / 2 : ℝ) ≤ 1 / 2 by norm_num)
    (show (3 / 2 : ℝ) ≤ 2 * 1 - -1 / 2 by norm_num)
  have hC : Set.range (A.map (g.comp c)) = Set.range (A.map incC) :=
    A.range_map_comp _ (A.surjective_map_affine C C₀)
      (Interval.Emb.ext (funext fun t => Subtype.ext (by
        show (g (c t) : ℝ) = Interval.affine C C₀ t
        rw [hgval, hc, Interval.coe_affine_apply]
        simp only [C₀]
        rw [hlen, show J.lo = C.lo - (C.hi - C.lo) by linarith]
        field_simp [(sub_pos.2 C.lt).ne']
        ring)))
  -- the relative commutant goes onto the commutant of the outer quarters
  set Mμ := (generated (A.mirroredActions S ql ∪ A.mirroredActions S qr)).commutant with hMμ
  have hMμ_iff : ∀ T, T ∈ Mμ ↔ ∀ g ∈ A.mirroredActions S ql ∪ A.mirroredActions S qr,
      Commute g T := by
    intro T
    rw [hMμ, mem_commutant_generated_iff]
    refine ⟨fun h g hg => (h g hg).1, fun h g hg => ⟨(h g hg).eq, (h (star g) ?_).eq⟩⟩
    simp only [mirroredActions, Set.mem_union, Set.mem_range] at hg ⊢
    rcases hg with (⟨w, rfl⟩ | ⟨w, rfl⟩) | (⟨w, rfl⟩ | ⟨w, rfl⟩)
    · exact .inl (.inl ⟨star w, by simp only [A.map_star, StarHomClass.map_star]⟩)
    · exact .inl (.inr ⟨star w, by
        simp only [A.map_star, StarHomClass.map_star, MulOpposite.unop_star]⟩)
    · exact .inr (.inl ⟨star w, by simp only [A.map_star, StarHomClass.map_star]⟩)
    · exact .inr (.inr ⟨star w, by
        simp only [A.map_star, StarHomClass.map_star, MulOpposite.unop_star]⟩)
  have hinto : ∀ x : (A.alg J).Elements, χ x ∈ Mμ ↔ x.1 ∈ M₀ := by
    intro x
    rw [hMμ_iff, hM₀, and_iff_right (show x.1 ∈ (A.alg J).alg from x.2)]
    constructor
    · intro h z
      have key := hA.commute_of_commute_quarter h₁ h₂ S Φ hΦn hΦσ hΦτ (A.map g x)
        fun g' hg' => h g' (.inr hg')
      obtain ⟨w, hw⟩ := hC.le ⟨z, A.map_comp g c z⟩
      have e : χ (A.map c z) = Φ (A.map incC w) := by
        rw [hw]; rfl
      have h' : Commute x (A.map c z) := hinj <| by
        rw [_root_.map_mul, _root_.map_mul, e]
        exact (key w).eq
      exact congrArg Subtype.val h'.eq
    · intro hx g' hg'
      rcases hg' with (⟨w, rfl⟩ | ⟨w, rfl⟩) | hg'
      · exact (hA.commute_double_initial h₁ h₂ S Φ hΦn hΦσ hΦτ w _).1
      · exact (hA.commute_double_initial h₁ h₂ S Φ hΦn hΦσ hΦτ w _).2
      · obtain ⟨z, rfl⟩ := A.mem_range_of_mem_quarter h₁ h₂ S Φ hΦσ hΦτ hg'
        obtain ⟨z', hz'⟩ := hC.ge ⟨z, rfl⟩
        rw [← hz', A.map_comp]
        exact ((show Commute x (A.map c z') from Subtype.ext (hx z').eq).map χ).symm
  -- transport of the expectation
  obtain ⟨F, hF, hFn, hFk⟩ := hE.exists_image_kosakiIndex χ hχn hinj
    (fun T hT => ((hM₀ T).1 hT).1) hinto fun T hT => by
      obtain ⟨d, hd⟩ := hdual T fun w => ⟨((hMμ_iff T).1 hT _ (.inl (.inl ⟨w, rfl⟩))).symm,
        ((hMμ_iff T).1 hT _ (.inl (.inr ⟨w, rfl⟩))).symm⟩
      obtain ⟨x, rfl⟩ := hgsurj d
      exact ⟨x, hd⟩
  have himage : χ '' {y | y.1 ∈ Set.range (fun x => (A.map l x).1) ∪
      Set.range fun x => (A.map r x).1} = A.mirroredActions S mid := by
    rw [mirroredActions, ← hL, ← hR]
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨y, ⟨x, hx⟩ | ⟨x, hx⟩, rfl⟩
      · exact .inl ⟨x, by rw [show y = A.map l x from Subtype.ext hx.symm]⟩
      · exact .inr ⟨x, by rw [show y = A.map r x from Subtype.ext hx.symm]⟩
    · rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩)
      · exact ⟨_, .inl ⟨x, rfl⟩, rfl⟩
      · exact ⟨_, .inr ⟨x, rfl⟩, rfl⟩
  rw [himage] at hF hFk
  refine ne_top_of_le_ne_top (hFk ▸ hfin :
    Subfactor.kosakiIndex (generated (A.mirroredActions S mid)) Mμ F ≠ ⊤) ?_
  exact iInf_le_of_le S (iInf₂_le_of_le F ⟨hF, hFn hEn⟩ le_rfl)

end Net

end ConformalNet
