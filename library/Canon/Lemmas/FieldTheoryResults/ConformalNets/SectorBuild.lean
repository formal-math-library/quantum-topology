/-
Sectors built from the two halves of the bicoloured circle.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SideExistence

/-!
# Sectors built from the two halves of the circle

A sector is determined by the actions of its two halves. Conversely, commuting normal actions of
the halves are those of a sector as soon as the white and the black intervals across their common
ends act: inner covariance then supplies the actions of all other intervals.

## Main results

* `FieldTheoryResults.ConformalNets.exists_sector`: the sector of two commuting halves.
* `FieldTheoryResults.ConformalNets.upper_injective`, `FieldTheoryResults.ConformalNets.lower_injective`: a faithful
  half makes all intervals around its defect point act faithfully.
-/

open Set VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

open BiInterval (standard isUpper_standard isLower_standard_reverse)

variable {A B : Net} {D E : BicolouredNet A B}

namespace SideData

variable {p : Bool} {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  (d : SideData D p X) {I K : BiInterval}

/-- A compatible action restricts to one. -/
theorem IsCompatible.restrict {π : (D.alg K).Elements →⋆ₐ[ℂ] (X →L[ℂ] X)}
    (hπ : d.IsCompatible K π) (f : BiInterval.Emb I K) (hf : ∀ t, (f.toFun t : ℝ) = t)
    (hp : f.IsPreserving) :
    d.IsCompatible I (compHom π (D.map f) (D.map_oriented f) hp) where
  normal := isNormalMap_comp (φ := fun y => D.map f y) (π := fun y => π y)
    (D.map_oriented f).normal hπ.normal
  map_white hJ g hg x := by
    show π (D.map f (D.white g x)) = _
    rw [← D.map_white]; exact hπ.map_white hJ _ (fun t => (hf _).trans (hg t)) x
  map_black hJ g hg x := by
    show π (D.map f (D.black g x)) = _
    rw [← D.map_black]; exact hπ.map_black hJ _ (fun t => (hf _).trans (hg t)) x
  map_half hM e e' he he' x := by
    show π (D.map f (D.map e x)) = _
    rw [← D.map_comp]
    exact hπ.map_half hM (f.comp e) e' (fun t => (hf _).trans (he t)) he' x

/-- A white interval beyond an interval around the defect point commutes with its action. -/
theorem IsCompatible.commute_white (hD : D.IsDefect) (hI₁ : -2 < I.lo) (hI₂ : I.hi < 2)
    {π : (D.alg I).Elements →⋆ₐ[ℂ] (X →L[ℂ] X)} (hπ : d.IsCompatible I π) {J : Interval}
    (hJ : J.IsWhite) (h : ∀ t : J.carrier, chart p (-2) (t : ℝ) ≤ I.lo) (y : (A.alg J).Elements)
    (x : (D.alg I).Elements) : Commute (d.white.rep J hJ y) (π x) := by
  refine hπ.commute d hD hI₁ hI₂ _ (fun K hK hKt z => ?_)
    (fun K hK _ z => d.white_black hJ hK y z)
    (fun e he z => d.white_act hJ rfl e he (fun t => (h t).trans (le_max_left _ _)) y z) x
  cases p
  · have h₁ : -2 - J.lo ≤ I.lo := h ⟨J.lo, J.lo_mem⟩
    have h₂ : I.lo ≤ -2 - K.hi := hKt ⟨K.hi, K.hi_mem⟩
    exact (d.white.comm hK hJ (by linarith) z y).symm
  · have h₁ : J.hi ≤ I.lo := h ⟨J.hi, J.hi_mem⟩
    have h₂ : I.lo ≤ K.lo := hKt ⟨K.lo, K.lo_mem⟩
    exact d.white.comm hJ hK (by linarith) y z

/-- A black interval beyond an interval around the defect point commutes with its action. -/
theorem IsCompatible.commute_black (hD : D.IsDefect) (hI₁ : -2 < I.lo) (hI₂ : I.hi < 2)
    {π : (D.alg I).Elements →⋆ₐ[ℂ] (X →L[ℂ] X)} (hπ : d.IsCompatible I π) {J : Interval}
    (hJ : J.IsBlack) (h : ∀ t : J.carrier, I.hi ≤ chart p 2 (t : ℝ)) (y : (B.alg J).Elements)
    (x : (D.alg I).Elements) : Commute (d.black.rep J hJ y) (π x) := by
  refine hπ.commute d hD hI₁ hI₂ _ (fun K hK _ z => (d.white_black hK hJ z y).symm)
    (fun K hK hKt z => ?_)
    (fun e he z => d.black_act hJ rfl e he (fun t => (min_le_left _ _).trans (h t)) y z) x
  cases p
  · have h₁ : I.hi ≤ 2 - J.hi := h ⟨J.hi, J.hi_mem⟩
    have h₂ : 2 - K.lo ≤ I.hi := hKt ⟨K.lo, K.lo_mem⟩
    exact d.black.comm hJ hK (by linarith) y z
  · have h₁ : I.hi ≤ J.lo := h ⟨J.lo, J.lo_mem⟩
    have h₂ : K.hi ≤ I.hi := hKt ⟨K.hi, K.hi_mem⟩
    exact (d.black.comm hK hJ (by linarith) z y).symm

end SideData

/-- Embeddings whose images overlap at most at one point have disjoint interiors of images. -/
theorem disjoint_interior_of_separated {I J L : Interval} (f : Interval.Emb I L)
    (g : Interval.Emb J L) {c : ℝ} (hf : ∀ t, (f t : ℝ) ≤ c) (hg : ∀ t, c ≤ (g t : ℝ)) :
    Disjoint (interior f.range) (interior g.range) := by
  refine Set.disjoint_left.2 fun t ht ht' => ?_
  have h₁ : interior f.range ⊆ Iio c := by
    rw [← interior_Iic]; exact interior_mono (by rintro _ ⟨s, rfl⟩; exact hf s)
  have h₂ : interior g.range ⊆ Ioi c := by
    rw [← interior_Ici]; exact interior_mono (by rintro _ ⟨s, rfl⟩; exact hg s)
  exact lt_asymm (a := t) (b := c) (h₁ ht) (h₂ ht')

section Build

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  (u : (D.alg standard).Elements →⋆ₐ[ℂ] (X →L[ℂ] X))
  (l : (E.alg standard.reverse).Elements →⋆ₐ[ℂ] (X →L[ℂ] X))

/-- A representation of a white interval that is the upper half on its parts right of `-1` and
the lower half on those left of it. -/
def IsWhiteAction (J : Interval) (π : (A.alg J).Elements →⋆ₐ[ℂ] (X →L[ℂ] X)) : Prop :=
  IsNormalMap (fun x => π x) ∧ ∀ (P : Interval) (f : Interval.Emb P J), (∀ t, (f t : ℝ) = t) →
    (∀ g : BiInterval.WhiteEmb P standard, (∀ t, (g.toFun t : ℝ) = t) →
      ∀ x, π (A.map f x) = u (D.white g x)) ∧
    ∀ g : BiInterval.WhiteEmb P standard.reverse, (∀ t, (g.toFun t : ℝ) = -2 - t) →
      ∀ x, π (A.map f x) = l (E.white g x)

/-- A representation of a black interval that is the upper half on its parts left of `1` and the
lower half on those right of it. -/
def IsBlackAction (J : Interval) (π : (B.alg J).Elements →⋆ₐ[ℂ] (X →L[ℂ] X)) : Prop :=
  IsNormalMap (fun x => π x) ∧ ∀ (P : Interval) (f : Interval.Emb P J), (∀ t, (f t : ℝ) = t) →
    (∀ g : BiInterval.BlackEmb P standard, (∀ t, (g.toFun t : ℝ) = t) →
      ∀ x, π (B.map f x) = u (D.black g x)) ∧
    ∀ g : BiInterval.BlackEmb P standard.reverse, (∀ t, (g.toFun t : ℝ) = 2 - t) →
      ∀ x, π (B.map f x) = l (E.black g x)

variable {u l}

/-- An operator that intertwines a white action on its parts in the halves intertwines it. -/
theorem IsWhiteAction.comp_eq {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    [CompleteSpace Y] (hA : A.IsConformal) {J : Interval} (hJ : J.IsWhite)
    {π : (A.alg J).Elements →⋆ₐ[ℂ] (X →L[ℂ] X)} (hπ : IsWhiteAction u l J π)
    {π' : (A.alg J).Elements →⋆ₐ[ℂ] (Y →L[ℂ] Y)} (hπ' : IsNormalMap fun x => π' x)
    (T : X →L[ℂ] Y)
    (hu : ∀ (P : Interval) (f : Interval.Emb P J) (g : BiInterval.WhiteEmb P standard),
      (∀ t, (f t : ℝ) = t) → (∀ t, (g.toFun t : ℝ) = t) →
        ∀ x, T ∘L u (D.white g x) = π' (A.map f x) ∘L T)
    (hl : ∀ (P : Interval) (f : Interval.Emb P J) (g : BiInterval.WhiteEmb P standard.reverse),
      (∀ t, (f t : ℝ) = t) → (∀ t, (g.toFun t : ℝ) = -2 - t) →
        ∀ x, T ∘L l (E.white g x) = π' (A.map f x) ∘L T)
    (z : (A.alg J).Elements) : T ∘L π z = π' z ∘L T := by
  refine comp_eq_of_cut hA hπ.1 hπ' T (-1) (fun P f hf hP x => ?_) z
  have hb := Net.bounds_of_forall_eq hf
  rcases hP with h | h
  · let g : BiInterval.WhiteEmb P standard.reverse :=
      BiInterval.WhiteEmb.below (hJ.1.trans_le hb.1) (show (-1 : ℝ) ≤ -2 - P.hi by linarith)
    rw [(hπ.2 P f hf).2 g (fun _ => rfl)]
    exact hl P f g hf (fun _ => rfl) x
  · let g : BiInterval.WhiteEmb P standard :=
      BiInterval.WhiteEmb.incl (show (-1 : ℝ) ≤ P.lo from h) (hb.2.trans_lt hJ.2)
    rw [(hπ.2 P f hf).1 g (fun _ => rfl)]
    exact hu P f g hf (fun _ => rfl) x

/-- An operator that intertwines a black action on its parts in the halves intertwines it. -/
theorem IsBlackAction.comp_eq {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    [CompleteSpace Y] (hB : B.IsConformal) {J : Interval} (hJ : J.IsBlack)
    {π : (B.alg J).Elements →⋆ₐ[ℂ] (X →L[ℂ] X)} (hπ : IsBlackAction u l J π)
    {π' : (B.alg J).Elements →⋆ₐ[ℂ] (Y →L[ℂ] Y)} (hπ' : IsNormalMap fun x => π' x)
    (T : X →L[ℂ] Y)
    (hu : ∀ (P : Interval) (f : Interval.Emb P J) (g : BiInterval.BlackEmb P standard),
      (∀ t, (f t : ℝ) = t) → (∀ t, (g.toFun t : ℝ) = t) →
        ∀ x, T ∘L u (D.black g x) = π' (B.map f x) ∘L T)
    (hl : ∀ (P : Interval) (f : Interval.Emb P J) (g : BiInterval.BlackEmb P standard.reverse),
      (∀ t, (f t : ℝ) = t) → (∀ t, (g.toFun t : ℝ) = 2 - t) →
        ∀ x, T ∘L l (E.black g x) = π' (B.map f x) ∘L T)
    (z : (B.alg J).Elements) : T ∘L π z = π' z ∘L T := by
  refine comp_eq_of_cut hB hπ.1 hπ' T 1 (fun P f hf hP x => ?_) z
  have hb := Net.bounds_of_forall_eq hf
  rcases hP with h | h
  · let g : BiInterval.BlackEmb P standard :=
      BiInterval.BlackEmb.incl (hJ.1.trans_le hb.1) (show P.hi ≤ (1 : ℝ) from h)
    rw [(hπ.2 P f hf).1 g (fun _ => rfl)]
    exact hu P f g hf (fun _ => rfl) x
  · let g : BiInterval.BlackEmb P standard.reverse :=
      BiInterval.BlackEmb.below (hb.2.trans_lt hJ.2) (show 2 - P.lo ≤ (1 : ℝ) by linarith)
    rw [(hπ.2 P f hf).2 g (fun _ => rfl)]
    exact hl P f g hf (fun _ => rfl) x

/-- **Two commuting halves with actions across their common ends are those of a sector.** -/
theorem exists_sector (hA : A.IsConformal) (hB : B.IsConformal) (hD : D.IsDefect)
    (hE : E.IsDefect) (hu : IsNormalMap fun x => u x) (hl : IsNormalMap fun x => l x)
    (hul : ∀ x y, Commute (u x) (l y))
    (hw : ∀ J : Interval, J.IsWhite → ∃ π, IsWhiteAction u l J π)
    (hb : ∀ J : Interval, J.IsBlack → ∃ π, IsBlackAction u l J π) :
    ∃ (L : Sector D E) (U : X ≃ₗᵢ[ℂ] L.space),
      (∀ x v, U (u x v) = L.upper _ isUpper_standard x (U v)) ∧
        ∀ y v, U (l y v) = L.lower _ isLower_standard_reverse y (U v) := by
  choose wr hwr using hw
  choose br hbr using hb
  have wcomm : ∀ (J : Interval) (hJ : J.IsWhite) (T : X →L[ℂ] X),
      (∀ (P : Interval) (g : BiInterval.WhiteEmb P standard), (∀ t, (g.toFun t : ℝ) = t) →
        J.lo ≤ P.lo → P.hi ≤ J.hi → ∀ x, Commute T (u (D.white g x))) →
      (∀ (P : Interval) (g : BiInterval.WhiteEmb P standard.reverse),
        (∀ t, (g.toFun t : ℝ) = -2 - t) →
        J.lo ≤ P.lo → P.hi ≤ J.hi → ∀ x, Commute T (l (E.white g x))) →
      ∀ z, Commute T (wr J hJ z) := fun J hJ T h₁ h₂ z =>
    (hwr J hJ).comp_eq hA hJ (hwr J hJ).1 T
      (fun P f g hf hg x => by
        rw [((hwr J hJ).2 P f hf).1 g hg]
        exact h₁ P g hg (Net.bounds_of_forall_eq hf).1 (Net.bounds_of_forall_eq hf).2 x)
      (fun P f g hf hg x => by
        rw [((hwr J hJ).2 P f hf).2 g hg]
        exact h₂ P g hg (Net.bounds_of_forall_eq hf).1 (Net.bounds_of_forall_eq hf).2 x) z
  have bcomm : ∀ (J : Interval) (hJ : J.IsBlack) (T : X →L[ℂ] X),
      (∀ (P : Interval) (g : BiInterval.BlackEmb P standard), (∀ t, (g.toFun t : ℝ) = t) →
        J.lo ≤ P.lo → P.hi ≤ J.hi → ∀ x, Commute T (u (D.black g x))) →
      (∀ (P : Interval) (g : BiInterval.BlackEmb P standard.reverse),
        (∀ t, (g.toFun t : ℝ) = 2 - t) →
        J.lo ≤ P.lo → P.hi ≤ J.hi → ∀ x, Commute T (l (E.black g x))) →
      ∀ z, Commute T (br J hJ z) := fun J hJ T h₁ h₂ z =>
    (hbr J hJ).comp_eq hB hJ (hbr J hJ).1 T
      (fun P f g hf hg x => by
        rw [((hbr J hJ).2 P f hf).1 g hg]
        exact h₁ P g hg (Net.bounds_of_forall_eq hf).1 (Net.bounds_of_forall_eq hf).2 x)
      (fun P f g hf hg x => by
        rw [((hbr J hJ).2 P f hf).2 g hg]
        exact h₂ P g hg (Net.bounds_of_forall_eq hf).1 (Net.bounds_of_forall_eq hf).2 x) z
  let W : IntervalRep A X (-2) 0 :=
    { rep := wr
      normal := fun J h => (hwr J h).1
      restrict := fun {J K} hJ hK f hf x => by
        have e := (hwr J hJ).comp_eq hA hJ
          (π' := (wr K hK).comp (A.mapHom f (Net.isPreserving_of_forall_eq hf)))
          ((hwr K hK).1.comp (A.normalMapHom f (Net.isPreserving_of_forall_eq hf)))
          (1 : X →L[ℂ] X) (fun P k g hk hg y => ?_) (fun P k g hk hg y => ?_) x
        · exact ((one_mul _).symm.trans (e.trans (mul_one _))).symm
        · refine (one_mul _).trans (Eq.trans ?_ (mul_one _).symm)
          show u (D.white g y) = wr K hK (A.map f (A.map k y))
          rw [← A.map_comp]
          exact (((hwr K hK).2 P _ (fun t => (hf _).trans (hk t))).1 g hg y).symm
        · refine (one_mul _).trans (Eq.trans ?_ (mul_one _).symm)
          show l (E.white g y) = wr K hK (A.map f (A.map k y))
          rw [← A.map_comp]
          exact (((hwr K hK).2 P _ (fun t => (hf _).trans (hk t))).2 g hg y).symm
      comm := fun {J K} hJ hK hJK x y => by
        refine wcomm K hK _ (fun Q g hg h₁ h₂ z => ?_) (fun Q g hg h₁ h₂ z => ?_) y
        · refine (wcomm J hJ (u (D.white g z)) (fun P k hk a₁ a₂ w => ?_)
            (fun P k hk a₁ a₂ w => hul _ _) x).symm
          refine (Commute.map ?_ u).symm
          exact hD.locality_white_white k g (disjoint_interior_of_separated _ _ (c := J.hi)
            (fun t => by rw [hk]; exact t.2.2.trans a₂)
            (fun t => by rw [hg]; exact (hJK.trans h₁).trans t.2.1)) w z
        · refine (wcomm J hJ (l (E.white g z)) (fun P k hk a₁ a₂ w => (hul _ _).symm)
            (fun P k hk a₁ a₂ w => ?_) x).symm
          refine Commute.map ?_ l
          exact hE.locality_white_white g k (disjoint_interior_of_separated _ _ (c := -2 - J.hi)
            (fun t => by rw [hg]; linarith [(t.2).1])
            (fun t => by rw [hk]; linarith [(t.2).2])) z w }
  let Bl : IntervalRep B X 0 2 :=
    { rep := br
      normal := fun J h => (hbr J h).1
      restrict := fun {J K} hJ hK f hf x => by
        have e := (hbr J hJ).comp_eq hB hJ
          (π' := (br K hK).comp (B.mapHom f (Net.isPreserving_of_forall_eq hf)))
          ((hbr K hK).1.comp (B.normalMapHom f (Net.isPreserving_of_forall_eq hf)))
          (1 : X →L[ℂ] X) (fun P k g hk hg y => ?_) (fun P k g hk hg y => ?_) x
        · exact ((one_mul _).symm.trans (e.trans (mul_one _))).symm
        · refine (one_mul _).trans (Eq.trans ?_ (mul_one _).symm)
          show u (D.black g y) = br K hK (B.map f (B.map k y))
          rw [← B.map_comp]
          exact (((hbr K hK).2 P _ (fun t => (hf _).trans (hk t))).1 g hg y).symm
        · refine (one_mul _).trans (Eq.trans ?_ (mul_one _).symm)
          show l (E.black g y) = br K hK (B.map f (B.map k y))
          rw [← B.map_comp]
          exact (((hbr K hK).2 P _ (fun t => (hf _).trans (hk t))).2 g hg y).symm
      comm := fun {J K} hJ hK hJK x y => by
        refine bcomm K hK _ (fun Q g hg h₁ h₂ z => ?_) (fun Q g hg h₁ h₂ z => ?_) y
        · refine (bcomm J hJ (u (D.black g z)) (fun P k hk a₁ a₂ w => ?_)
            (fun P k hk a₁ a₂ w => hul _ _) x).symm
          refine (Commute.map ?_ u).symm
          exact hD.locality_black_black k g (disjoint_interior_of_separated _ _ (c := J.hi)
            (fun t => by rw [hk]; exact t.2.2.trans a₂)
            (fun t => by rw [hg]; exact (hJK.trans h₁).trans t.2.1)) w z
        · refine (bcomm J hJ (l (E.black g z)) (fun P k hk a₁ a₂ w => (hul _ _).symm)
            (fun P k hk a₁ a₂ w => ?_) x).symm
          refine Commute.map ?_ l
          exact hE.locality_black_black g k (disjoint_interior_of_separated _ _ (c := 2 - J.hi)
            (fun t => by rw [hg]; linarith [(t.2).1])
            (fun t => by rw [hk]; linarith [(t.2).2])) z w }
  have hwb : ∀ {J K : Interval} (hJ : J.IsWhite) (hK : K.IsBlack) x y,
      Commute (wr J hJ x) (br K hK y) := fun {J K} hJ hK x y => by
    refine bcomm K hK _ (fun Q g hg _ _ z => ?_) (fun Q g hg _ _ z => ?_) y
    · refine (wcomm J hJ _ (fun P k hk _ _ w => ?_) (fun P k hk _ _ w => hul _ _) x).symm
      exact (Commute.map (hD.locality_white_black k g w z) u).symm
    · refine (wcomm J hJ _ (fun P k hk _ _ w => (hul _ _).symm) (fun P k hk _ _ w => ?_) x).symm
      exact (Commute.map (hE.locality_white_black k g w z) l).symm
  let dU : SideData D true X :=
    { act := u
      act_normal := hu
      white := W
      black := Bl
      act_white := fun {J} hJ g hg x => by
        have := ((hwr J hJ).2 J (Interval.Emb.id J) (fun _ => rfl)).1 g hg x
        rw [A.map_id] at this; exact this.symm
      act_black := fun {J} hJ g hg x => by
        have := ((hbr J hJ).2 J (Interval.Emb.id J) (fun _ => rfl)).1 g hg x
        rw [B.map_id] at this; exact this.symm
      white_black := hwb
      white_act := fun {J} hJ {K} hK e he h y x => by
        refine (wcomm J hJ _ (fun P k hk a₁ a₂ z => ?_) (fun P k hk a₁ a₂ z => hul _ _) y).symm
        have hJK : J.hi ≤ K.lo := h ⟨J.hi, J.hi_mem⟩
        exact Commute.map (hD.locality_white e k ((disjoint_interior_of_separated k.toEmb e.toEmb
          (c := J.hi) (fun t => by rw [hk]; exact t.2.2.trans a₂)
          (fun t => by show J.hi ≤ (e.toFun t : ℝ); rw [he]; exact hJK.trans t.2.1)).symm) x z) u
      black_act := fun {J} hJ {K} hK e he h y x => by
        refine (bcomm J hJ _ (fun P k hk a₁ a₂ z => ?_) (fun P k hk a₁ a₂ z => hul _ _) y).symm
        have hJK : K.hi ≤ J.lo := h ⟨J.lo, J.lo_mem⟩
        exact Commute.map (hD.locality_black e k (disjoint_interior_of_separated e.toEmb k.toEmb
          (c := J.lo) (fun t => by show (e.toFun t : ℝ) ≤ J.lo; rw [he]; exact t.2.2.trans hJK)
          (fun t => by rw [hk]; exact a₁.trans t.2.1)) x z) u }
  let dL : SideData E false X :=
    { act := l
      act_normal := hl
      white := W
      black := Bl
      act_white := fun {J} hJ g hg x => by
        have := ((hwr J hJ).2 J (Interval.Emb.id J) (fun _ => rfl)).2 g hg x
        rw [A.map_id] at this; exact this.symm
      act_black := fun {J} hJ g hg x => by
        have := ((hbr J hJ).2 J (Interval.Emb.id J) (fun _ => rfl)).2 g hg x
        rw [B.map_id] at this; exact this.symm
      white_black := hwb
      white_act := fun {J} hJ {K} hK e he h y x => by
        refine (wcomm J hJ _ (fun P k hk a₁ a₂ z => (hul _ _).symm) (fun P k hk a₁ a₂ z => ?_)
          y).symm
        have hJK : -2 - J.lo ≤ K.lo := h ⟨J.lo, J.lo_mem⟩
        exact Commute.map (hE.locality_white e k ((disjoint_interior_of_separated k.toEmb e.toEmb
          (c := K.lo) (fun t => by rw [hk]; linarith [(t.2).1])
          (fun t => by show K.lo ≤ (e.toFun t : ℝ); rw [he]; exact t.2.1)).symm) x z) l
      black_act := fun {J} hJ {K} hK e he h y x => by
        refine (bcomm J hJ _ (fun P k hk a₁ a₂ z => (hul _ _).symm) (fun P k hk a₁ a₂ z => ?_)
          y).symm
        have hJK : K.hi ≤ 2 - J.hi := h ⟨J.hi, J.hi_mem⟩
        exact Commute.map (hE.locality_black e k (disjoint_interior_of_separated e.toEmb k.toEmb
          (c := K.hi) (fun t => by show (e.toFun t : ℝ) ≤ K.hi; rw [he]; exact t.2.2)
          (fun t => by rw [hk]; linarith [(t.2).2])) x z) l }
  choose up hup using fun (I : BiInterval) (h : I.IsUpper) =>
    dU.exists_isCompatible hA hB hD I h.1 h.2.1 h.2.2
  choose lo hlo using fun (I : BiInterval) (h : I.IsLower) =>
    dL.exists_isCompatible hA hB hE I h.1 h.2.1 h.2.2
  let L : Sector D E :=
    { space := X
      white := wr
      black := br
      upper := up
      lower := lo
      white_normal := fun J h => (hwr J h).1
      black_normal := fun J h => (hbr J h).1
      upper_normal := fun I h => (hup I h).1.normal
      lower_normal := fun I h => (hlo I h).1.normal
      white_incl := fun hJ hK h₁ h₂ x =>
        W.restrict hJ hK (Interval.Emb.incl h₁ h₂) (fun _ => rfl) x
      black_incl := fun hJ hK h₁ h₂ x =>
        Bl.restrict hJ hK (Interval.Emb.incl h₁ h₂) (fun _ => rfl) x
      upper_incl := fun {I K} hI hK h₁ h₂ x => DFunLike.congr_fun
        ((((hup K hK).1).restrict dU (BiInterval.Emb.incl h₁ h₂) (fun _ => rfl)
          (hI.1.trans hK.1.symm)).eq dU hD hI.2.1 hI.2.2 (hup I hI).1) x
      lower_incl := fun {I K} hI hK h₁ h₂ x => DFunLike.congr_fun
        ((((hlo K hK).1).restrict dL (BiInterval.Emb.incl h₁ h₂) (fun _ => rfl)
          (hI.1.trans hK.1.symm)).eq dL hE hI.2.1 hI.2.2 (hlo I hI).1) x
      upper_white := fun hJ hI h x => (hup _ hI).1.map_white hJ _ (fun _ => rfl) x
      upper_black := fun hJ hI h x => (hup _ hI).1.map_black hJ _ (fun _ => rfl) x
      lower_white := fun hJ hI h x => (hlo _ hI).1.map_white hJ _ (fun _ => rfl) x
      lower_black := fun hJ hI h x => (hlo _ hI).1.map_black hJ _ (fun _ => rfl) x
      white_white_comm := fun hJ hK h x y => W.comm hJ hK h x y
      black_black_comm := fun hJ hK h x y => Bl.comm hJ hK h x y
      white_black_comm := fun hJ hK x y => hwb hJ hK x y
      white_upper_comm := fun {J I} hJ hI h x y => (hup I hI).1.commute_white dU hD hI.2.1 hI.2.2
        hJ (fun t => t.2.2.trans h) x y
      black_upper_comm := fun {J I} hJ hI h x y => (hup I hI).1.commute_black dU hD hI.2.1 hI.2.2
        hJ (fun t => h.trans t.2.1) x y
      white_lower_comm := fun {J I} hJ hI h x y => (hlo I hI).1.commute_white dL hE hI.2.1 hI.2.2
        hJ (fun t => show -2 - (t : ℝ) ≤ I.lo by linarith [(t.2).1]) x y
      black_lower_comm := fun {J I} hJ hI h x y => (hlo I hI).1.commute_black dL hE hI.2.1 hI.2.2
        hJ (fun t => show I.hi ≤ 2 - (t : ℝ) by linarith [(t.2).2]) x y
      upper_lower_comm := fun {I K} hI hK h₁ h₂ x y => by
        refine (hlo K hK).1.commute dL hE hK.2.1 hK.2.2 _ (fun J hJ hJt z => ?_)
          (fun J hJ hJt z => ?_) (fun e he z => ?_) y
        · have h : K.lo ≤ -2 - J.hi := hJt ⟨J.hi, J.hi_mem⟩
          exact ((hup I hI).1.commute_white dU hD hI.2.1 hI.2.2 hJ
            (fun t => show (t : ℝ) ≤ I.lo by linarith [(t.2).2]) z x).symm
        · have h : 2 - J.lo ≤ K.hi := hJt ⟨J.lo, J.lo_mem⟩
          exact ((hup I hI).1.commute_black dU hD hI.2.1 hI.2.2 hJ
            (fun t => show I.hi ≤ (t : ℝ) by linarith [(t.2).1]) z x).symm
        · refine ((hup I hI).1.commute dU hD hI.2.1 hI.2.2 _ (fun J hJ hJt w => ?_)
            (fun J hJ hJt w => ?_) (fun e' _ w => (hul _ _).symm) x).symm
          · refine (dL.white_act hJ rfl e he (fun t => ?_) w z).symm
            show -2 - (t : ℝ) ≤ max K.lo (-1)
            refine le_trans ?_ (le_max_left _ _)
            have : I.lo ≤ (t : ℝ) := hJt t
            linarith
          · refine (dL.black_act hJ rfl e he (fun t => ?_) w z).symm
            show min K.hi 1 ≤ 2 - (t : ℝ)
            refine le_trans (min_le_left _ _) ?_
            have : (t : ℝ) ≤ I.hi := hJt t
            linarith }
  refine ⟨L, LinearIsometryEquiv.refl ℂ X, fun x v => ?_, fun y v => ?_⟩
  · have h := (hup standard isUpper_standard).1.map_half rfl (BiInterval.Emb.id standard)
      (BiInterval.Emb.id standard) (fun _ => rfl) (fun _ => rfl) x
    rw [D.map_id] at h
    exact congrArg (fun T : X →L[ℂ] X => T v) (h.trans (congrArg u (D.map_id standard x))).symm
  · have h := (hlo standard.reverse isLower_standard_reverse).1.map_half rfl
      (BiInterval.Emb.id standard.reverse)
      (BiInterval.Emb.id standard.reverse) (fun _ => rfl) (fun _ => rfl) y
    rw [E.map_id] at h
    exact congrArg (fun T : X →L[ℂ] X => T v)
      (h.trans (congrArg l (E.map_id standard.reverse y))).symm

end Build

/-- The white intervals of a sector. -/
def whiteRep (H : Sector D E) : IntervalRep A H.space (-2) 0 where
  rep := H.white
  normal := H.white_normal
  restrict {J K} hJ hK f hf x := by
    have hb := Net.bounds_of_forall_eq hf
    rw [A.map_congr (g := Interval.Emb.incl hb.1 hb.2) (fun t => hf t) x]
    exact H.white_incl hJ hK hb.1 hb.2 x
  comm hJ hK h x y := H.white_white_comm hJ hK h x y

/-- The black intervals of a sector. -/
def blackRep (H : Sector D E) : IntervalRep B H.space 0 2 where
  rep := H.black
  normal := H.black_normal
  restrict {J K} hJ hK f hf x := by
    have hb := Net.bounds_of_forall_eq hf
    rw [B.map_congr (g := Interval.Emb.incl hb.1 hb.2) (fun t => hf t) x]
    exact H.black_incl hJ hK hb.1 hb.2 x
  comm hJ hK h x y := H.black_black_comm hJ hK h x y

/-- The upper side of a sector. -/
def upperSide (H : Sector D E) : SideData D true H.space where
  act := H.upper standard isUpper_standard
  act_normal := H.upper_normal _ _
  white := whiteRep H
  black := blackRep H
  act_white {J} hJ g hg x := by
    have h₁ : (-1 : ℝ) ≤ J.lo := by
      have := (g.toFun ⟨J.lo, J.lo_mem⟩).2.1
      rwa [hg] at this
    rw [white_congr D (g := BiInterval.WhiteEmb.incl h₁ hJ.2) hg]
    exact H.upper_white hJ isUpper_standard h₁ x
  act_black {J} hJ g hg x := by
    have h₁ : J.hi ≤ (1 : ℝ) := by
      have := (g.toFun ⟨J.hi, J.hi_mem⟩).2.2
      rwa [hg] at this
    rw [black_congr D (g := BiInterval.BlackEmb.incl hJ.1 h₁) hg]
    exact H.upper_black hJ isUpper_standard h₁ x
  white_black hJ hK x y := H.white_black_comm hJ hK x y
  white_act {J} hJ {K} hK e he h y x := by
    have h₁ : (-1 : ℝ) ≤ K.lo := by
      have := (e.toFun ⟨K.lo, K.toInterval.lo_mem⟩).2.1
      rwa [he] at this
    have h₂ : K.hi ≤ (1 : ℝ) := by
      have := (e.toFun ⟨K.hi, K.toInterval.hi_mem⟩).2.2
      rwa [he] at this
    have hK' : K.IsUpper := ⟨hK, by linarith, by linarith⟩
    show Commute (H.white J hJ y) (H.upper standard isUpper_standard (D.map e x))
    rw [show D.map e x = D.map (BiInterval.Emb.incl (I := K) (J := standard) h₁ h₂) x from
      map_congr D he x, H.upper_incl hK' isUpper_standard h₁ h₂]
    exact H.white_upper_comm hJ hK' (h ⟨J.hi, J.hi_mem⟩) y x
  black_act {J} hJ {K} hK e he h y x := by
    have h₁ : (-1 : ℝ) ≤ K.lo := by
      have := (e.toFun ⟨K.lo, K.toInterval.lo_mem⟩).2.1
      rwa [he] at this
    have h₂ : K.hi ≤ (1 : ℝ) := by
      have := (e.toFun ⟨K.hi, K.toInterval.hi_mem⟩).2.2
      rwa [he] at this
    have hK' : K.IsUpper := ⟨hK, by linarith, by linarith⟩
    show Commute (H.black J hJ y) (H.upper standard isUpper_standard (D.map e x))
    rw [show D.map e x = D.map (BiInterval.Emb.incl (I := K) (J := standard) h₁ h₂) x from
      map_congr D he x, H.upper_incl hK' isUpper_standard h₁ h₂]
    exact H.black_upper_comm hJ hK' (h ⟨J.lo, J.lo_mem⟩) y x

/-- The lower side of a sector. -/
def lowerSide (H : Sector D E) : SideData E false H.space where
  act := H.lower standard.reverse isLower_standard_reverse
  act_normal := H.lower_normal _ _
  white := whiteRep H
  black := blackRep H
  act_white {J} hJ g hg x := by
    have h₁ : (-1 : ℝ) ≤ -2 - J.hi := by
      have := (g.toFun ⟨J.hi, J.hi_mem⟩).2.1
      rwa [hg] at this
    rw [white_congr E (g := BiInterval.WhiteEmb.below hJ.1 h₁) hg]
    exact H.lower_white hJ isLower_standard_reverse h₁ x
  act_black {J} hJ g hg x := by
    have h₁ : 2 - J.lo ≤ (1 : ℝ) := by
      have := (g.toFun ⟨J.lo, J.lo_mem⟩).2.2
      rwa [hg] at this
    rw [black_congr E (g := BiInterval.BlackEmb.below hJ.2 h₁) hg]
    exact H.lower_black hJ isLower_standard_reverse h₁ x
  white_black hJ hK x y := H.white_black_comm hJ hK x y
  white_act {J} hJ {K} hK e he h y x := by
    have h₁ : (-1 : ℝ) ≤ K.lo := by
      have := (e.toFun ⟨K.lo, K.toInterval.lo_mem⟩).2.1
      rwa [he] at this
    have h₂ : K.hi ≤ (1 : ℝ) := by
      have := (e.toFun ⟨K.hi, K.toInterval.hi_mem⟩).2.2
      rwa [he] at this
    have hK' : K.IsLower := ⟨hK, by linarith, by linarith⟩
    show Commute (H.white J hJ y) (H.lower standard.reverse isLower_standard_reverse (E.map e x))
    rw [show E.map e x = E.map (BiInterval.Emb.incl (I := K) (J := standard.reverse) h₁ h₂) x from
      map_congr E he x, H.lower_incl hK' isLower_standard_reverse h₁ h₂]
    exact H.white_lower_comm hJ hK' (h ⟨J.lo, J.lo_mem⟩) y x
  black_act {J} hJ {K} hK e he h y x := by
    have h₁ : (-1 : ℝ) ≤ K.lo := by
      have := (e.toFun ⟨K.lo, K.toInterval.lo_mem⟩).2.1
      rwa [he] at this
    have h₂ : K.hi ≤ (1 : ℝ) := by
      have := (e.toFun ⟨K.hi, K.toInterval.hi_mem⟩).2.2
      rwa [he] at this
    have hK' : K.IsLower := ⟨hK, by linarith, by linarith⟩
    show Commute (H.black J hJ y) (H.lower standard.reverse isLower_standard_reverse (E.map e x))
    rw [show E.map e x = E.map (BiInterval.Emb.incl (I := K) (J := standard.reverse) h₁ h₂) x from
      map_congr E he x, H.lower_incl hK' isLower_standard_reverse h₁ h₂]
    exact H.black_lower_comm hJ hK' (h ⟨J.hi, J.hi_mem⟩) y x

/-- The intervals around the upper point of a sector act compatibly with its upper side. -/
theorem isCompatible_upper (H : Sector D E) {I : BiInterval} (hI : I.IsUpper) :
    (upperSide H).IsCompatible I (H.upper I hI) where
  normal := H.upper_normal I hI
  map_white {J} hJ g hg x := by
    have h₁ : I.lo ≤ J.lo := by
      have := (g.toFun ⟨J.lo, J.lo_mem⟩).2.1
      rwa [hg] at this
    rw [white_congr D (g := BiInterval.WhiteEmb.incl h₁ hJ.2) hg]
    exact H.upper_white hJ hI h₁ x
  map_black {J} hJ g hg x := by
    have h₁ : J.hi ≤ I.hi := by
      have := (g.toFun ⟨J.hi, J.hi_mem⟩).2.2
      rwa [hg] at this
    rw [black_congr D (g := BiInterval.BlackEmb.incl hJ.1 h₁) hg]
    exact H.upper_black hJ hI h₁ x
  map_half {K} hK e e' he he' x := by
    have a₁ := (e.toFun ⟨K.lo, K.toInterval.lo_mem⟩).2.1
    have a₂ := (e.toFun ⟨K.hi, K.toInterval.hi_mem⟩).2.2
    have b₁ := (e'.toFun ⟨K.lo, K.toInterval.lo_mem⟩).2.1
    have b₂ := (e'.toFun ⟨K.hi, K.toInterval.hi_mem⟩).2.2
    rw [he] at a₁ a₂
    rw [he'] at b₁ b₂
    have hK' : K.IsUpper := ⟨hK, hI.2.1.trans_le a₁, a₂.trans_lt hI.2.2⟩
    show H.upper I hI (D.map e x) = H.upper standard isUpper_standard (D.map e' x)
    rw [show D.map e x = D.map (BiInterval.Emb.incl (I := K) (J := I) a₁ a₂) x from
        map_congr D he x,
      show D.map e' x = D.map (BiInterval.Emb.incl (I := K) (J := standard) b₁ b₂) x from
        map_congr D he' x,
      H.upper_incl hK' hI a₁ a₂]
    exact (H.upper_incl hK' isUpper_standard b₁ b₂ x).symm

/-- The intervals around the lower point of a sector act compatibly with its lower side. -/
theorem isCompatible_lower (H : Sector D E) {I : BiInterval} (hI : I.IsLower) :
    (lowerSide H).IsCompatible I (H.lower I hI) where
  normal := H.lower_normal I hI
  map_white {J} hJ g hg x := by
    have h₁ : I.lo ≤ -2 - J.hi := by
      have := (g.toFun ⟨J.hi, J.hi_mem⟩).2.1
      rwa [hg] at this
    rw [white_congr E (g := BiInterval.WhiteEmb.below hJ.1 h₁) hg]
    exact H.lower_white hJ hI h₁ x
  map_black {J} hJ g hg x := by
    have h₁ : 2 - J.lo ≤ I.hi := by
      have := (g.toFun ⟨J.lo, J.lo_mem⟩).2.2
      rwa [hg] at this
    rw [black_congr E (g := BiInterval.BlackEmb.below hJ.2 h₁) hg]
    exact H.lower_black hJ hI h₁ x
  map_half {K} hK e e' he he' x := by
    have a₁ := (e.toFun ⟨K.lo, K.toInterval.lo_mem⟩).2.1
    have a₂ := (e.toFun ⟨K.hi, K.toInterval.hi_mem⟩).2.2
    have b₁ := (e'.toFun ⟨K.lo, K.toInterval.lo_mem⟩).2.1
    have b₂ := (e'.toFun ⟨K.hi, K.toInterval.hi_mem⟩).2.2
    rw [he] at a₁ a₂
    rw [he'] at b₁ b₂
    have hK' : K.IsLower := ⟨hK, hI.2.1.trans_le a₁, a₂.trans_lt hI.2.2⟩
    show H.lower I hI (E.map e x) = H.lower standard.reverse isLower_standard_reverse (E.map e' x)
    rw [show E.map e x = E.map (BiInterval.Emb.incl (I := K) (J := I) a₁ a₂) x from
        map_congr E he x,
      show E.map e' x = E.map (BiInterval.Emb.incl (I := K) (J := standard.reverse) b₁ b₂) x from
        map_congr E he' x,
      H.lower_incl hK' hI a₁ a₂]
    exact (H.lower_incl hK' isLower_standard_reverse b₁ b₂ x).symm

/-- A faithful upper half makes every interval around the upper point act faithfully. -/
theorem upper_injective (hA : A.IsConformal) (hB : B.IsConformal) (hD : D.IsDefect)
    (H : Sector D E) (h : Function.Injective (H.upper standard isUpper_standard))
    {I : BiInterval} (hI : I.IsUpper) : Function.Injective (H.upper I hI) := by
  obtain ⟨π, hπ, hi⟩ := (upperSide H).exists_isCompatible hA hB hD I hI.1 hI.2.1 hI.2.2
  rw [← hπ.eq (upperSide H) hD hI.2.1 hI.2.2 (isCompatible_upper H hI)]
  exact hi h

/-- A faithful lower half makes every interval around the lower point act faithfully. -/
theorem lower_injective (hA : A.IsConformal) (hB : B.IsConformal) (hE : E.IsDefect)
    (H : Sector D E) (h : Function.Injective (H.lower standard.reverse isLower_standard_reverse))
    {I : BiInterval} (hI : I.IsLower) : Function.Injective (H.lower I hI) := by
  obtain ⟨π, hπ, hi⟩ := (lowerSide H).exists_isCompatible hA hB hE I hI.1 hI.2.1 hI.2.2
  rw [← hπ.eq (lowerSide H) hE hI.2.1 hI.2.2 (isCompatible_lower H hI)]
  exact hi h

end FieldTheoryResults.ConformalNets
