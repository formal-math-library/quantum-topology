/-
The turn of a disc around a puncture.
-/
import Canon.FactorizationHomology.PunctureLoop
import Canon.Lemmas.FactorizationHomology.PuncturePush
import Mathlib.Topology.Homotopy.Path

/-!
# The turn around a puncture

A disc attached along the plane beside a puncture, carried around the puncture with that plane,
makes a loop of attaching embeddings.

* `Surface.exists_turnedPlanes`: the planes beside the puncture in all the turned charts.
* `Mfld2Op.exists_isPunctureTurn`, `Mfld2Op.isPunctureTurn_unique`: there is exactly one turn.
* `Mfld2Op.homotopic_isPunctureTurn_twoNearLoop`: with a first disc attached before, the turn is
  homotopic to the lift of the loop of the nearer of two discs.
-/

universe u

open CategoryTheory
open InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology

open IncreasingMap

namespace Surface

variable {S S' : Surface.{u} false} {e : Surface.plane.{u} false ⟶ S} {j : S' ⟶ S}
  {c : Surface.plane.{u} false ⟶ S'}

/-- The planes beside the puncture in all the turned charts, continuously in the angle. -/
theorem exists_turnedPlanes (h : IsPlaneBesidePuncture e j c) :
    ∃ C : ℝ → (Surface.plane.{u} false ⟶ S'), Continuous C ∧
      ∀ θ, IsPlaneBesidePuncture (planeRot θ ≫ e) j (C θ) := by
  obtain ⟨C, hC, hC'⟩ := exists_continuous_lift j
    (fun θ : ℝ => (punctureMap ≫ planeRot θ) ≫ e)
    ((Surface.continuous_comp false _ _ _).comp (((Surface.continuous_comp false _ _ _).comp
      (continuous_const.prodMk continuous_planeRot)).prodMk continuous_const))
    fun θ => range_comp_subset h.1 _ (punctureMap_planeRot_ne_zero θ)
  refine ⟨C, hC, fun θ => ⟨?_, (hC' θ).trans (Category.assoc _ _ _)⟩⟩
  exact h.1.trans (congrArg (fun x => ({(Surface.forget false).map e x}ᶜ : Set _))
    (forget_map_planeRot_zero θ).symm)

end Surface

namespace Mfld2Op

open Surface

variable {S S' : Surface.{u} false} {e : Surface.plane.{u} false ⟶ S} {j : S' ⟶ S}
  {c : Surface.plane.{u} false ⟶ S'}

/-- Turning the disc by a trivial angle does nothing. -/
theorem turnDiscHom_of_eq_id {θ : ℝ} (h : planeRot.{u} θ = 𝟙 _) :
    turnDiscHom S θ = 𝟙 (withDisk S) :=
  Subtype.ext (funext fun i => congrArg (fun m => (Sum.inr ⟨i, m⟩ :
    Fam.Component (withDisk S) (withDisk S) i)) (by fin_cases i; exacts [rfl, h]))

/-- Attaching along equal planes is the same. -/
theorem attachHom_congr {c c' : Surface.plane.{u} false ⟶ S} (h : c = c') (hc hc') :
    attachHom c hc = attachHom c' hc' := by
  subst h
  rfl

/-- Planes beside the puncture in charts that agree are equal. -/
theorem eq_of_isPlaneBesidePuncture {e' : Surface.plane.{u} false ⟶ S}
    {c' : Surface.plane.{u} false ⟶ S'} (h : IsPlaneBesidePuncture e j c)
    (h' : IsPlaneBesidePuncture e' j c') (he : e' = e) : c' = c :=
  hom_eq_of_comp_eq j (by rw [h'.2, h.2, he])

/-- There is a turn around the puncture. -/
theorem exists_isPunctureTurn (h : IsPlaneBesidePuncture e j c) (hc : IsProperAtEnd c) :
    ∃ γ : Path (attachHom c hc) (attachHom c hc), IsPunctureTurn e j c hc γ := by
  obtain ⟨C, hC, hC'⟩ := exists_turnedPlanes h
  have hp : ∀ θ, IsProperAtEnd (C θ) := fun θ =>
    isProperAtEnd_of_comp_eq (hC' θ).1 (hC' θ).2
  have hend : ∀ θ, planeRot.{u} θ = 𝟙 _ → planeRot.{u} (-θ) = 𝟙 _ →
      turnDiscHom S' (-θ) ≫ attachHom (C θ) (hp θ) = attachHom c hc := fun θ h₁ h₂ => by
    rw [turnDiscHom_of_eq_id h₂, Category.id_comp]
    exact attachHom_congr (eq_of_isPlaneBesidePuncture h (hC' θ)
      (by rw [h₁, Category.id_comp])) _ _
  refine ⟨{
    toFun := fun t => turnDiscHom S' (-(2 * Real.pi * t)) ≫
      attachHom (C (2 * Real.pi * t)) (hp _)
    continuous_toFun := ?_
    source' := hend _ (planeRot_eq_id (by simp) (by simp)) (planeRot_eq_id (by simp) (by simp))
    target' := hend _ (planeRot_eq_id (by simp) (by simp)) (planeRot_eq_id (by simp) (by simp)) },
    fun t => ⟨_, hp _, hC' _, rfl⟩⟩
  have hθ : Continuous fun t : unitInterval => 2 * Real.pi * (t : ℝ) :=
    continuous_const.mul continuous_subtype_val
  refine (Fam.continuous_comp_hom _ _ _).comp (Continuous.prodMk ?_ ?_)
  · refine Fam.Hom.continuous_ofIndexed (X := withDisk S') (Y := withDisk S') id
      (fun t : unitInterval => turnDiscComponent S' (-(2 * Real.pi * t)))
      (fun _ _ => Surface.injective_forget_false_map _)
      (fun _ _ _ hii' _ _ => Fam.sigma_mk_ne_of_fst hii'.ne _ _) fun i => ?_
    fin_cases i
    exacts [continuous_const, continuous_planeRot.comp hθ.neg]
  · refine Fam.Hom.continuous_ofIndexed (X := withDisk S') (Y := single S') (fun _ => 0)
      (fun t : unitInterval => pushComponent₂ (C (2 * Real.pi * t)) (hp _) squeeze
        fixesNonpos_squeeze beyond) (fun _ _ => Surface.injective_forget_false_map _)
      (fun t => pushComponent₂_ne _ (hp _) squeeze fixesNonpos_squeeze beyond squeeze_lt_beyond)
      fun i => ?_
    fin_cases i
    · exact continuous_push_turned h.1 _ hθ _ (fun t : unitInterval => (hC' _).2) (fun t => hp _) _
        (fun _ => fixesNonpos_squeeze) (squeeze.contDiff.continuous.comp continuous_snd)
    · exact (Surface.continuous_comp false _ _ _).comp
        (continuous_const.prodMk (hC.comp hθ))

/-- There is only one turn around the puncture. -/
theorem isPunctureTurn_unique {hc : IsProperAtEnd c}
    {γ γ' : Path (attachHom c hc) (attachHom c hc)} (hγ : IsPunctureTurn e j c hc γ)
    (hγ' : IsPunctureTurn e j c hc γ') : γ = γ' := by
  refine Path.ext (funext fun t => ?_)
  obtain ⟨c₁, hc₁, h₁, e₁⟩ := hγ t
  obtain ⟨c₂, hc₂, h₂, e₂⟩ := hγ' t
  rw [e₁, e₂, attachHom_congr (eq_of_isPlaneBesidePuncture h₂ h₁ rfl) hc₁ hc₂]

/-- The components of two discs in the punctured surface: the first in the collar `c`, pushed
along the collar `C`, and the second in the collar `C`, turned back by `θ`. -/
def turnedComponent (c C : Surface.plane.{u} false ⟶ S') (hC : IsProperAtEnd C) (θ : ℝ)
    (β : IncreasingMap) (hβ : β.FixesNonpos) (a₁ b a₂ : IncreasingMap) :
    ∀ i : Fin 2, twoPlanes.2 i ⟶ S' :=
  fun i => match i with
    | 0 => planeProd a₁ b ≫ c ≫ push C hC β hβ
    | 1 => planeRot (-θ) ≫ planeProd a₂ b ≫ C

/-- The condition under which the two discs are disjoint. -/
def TurnedDisjoint (β a₁ b a₂ : IncreasingMap) (θ : ℝ) : Prop :=
  (∀ x y, β x < a₂ y) ∨
    ((Real.cos θ = 1 ∧ Real.sin θ = 0) ∧ ∀ x y, β (a₁ x) < a₂ y) ∨
      ((∀ x, β x ≤ max 2 x) ∧ (∀ x, a₁ x < 2) ∧ (∀ y, |b y| < 1) ∧ ∀ x, 10 < a₂ x)

theorem turnedComponent_ne (h : IsPlaneBesidePuncture e j c)
    {C : Surface.plane.{u} false ⟶ S'} (hC : IsProperAtEnd C) {θ : ℝ}
    (hC' : IsPlaneBesidePuncture (planeRot θ ≫ e) j C) {β : IncreasingMap} (hβ : β.FixesNonpos)
    {a₁ b a₂ : IncreasingMap} (hd : TurnedDisjoint β a₁ b a₂ θ)
    (x x' : Surface.plane.{u} false) :
    (Surface.forget false).map (planeProd a₁ b ≫ c ≫ push C hC β hβ) x ≠
      (Surface.forget false).map (planeRot (-θ) ≫ planeProd a₂ b ≫ C) x' := by
  let q₁ := (Surface.forget false).map (planeProd a₁ b) x
  let y := (Surface.forget false).map (planeRot (-θ)) x'
  let q₂ := (Surface.forget false).map (planeProd a₂ b) y
  intro he
  replace he : (Surface.forget false).map (push C hC β hβ) ((Surface.forget false).map c q₁) =
      (Surface.forget false).map C q₂ := he
  rcases hd with hd | ⟨hθ, hd⟩ | ⟨hβ', h₁, hb, h₂⟩
  · exact forget_map_push_ne C hC hβ (a := a₂) (b := b) (fun u v => (hd u v).ne) _ y he
  · obtain rfl : C = c := eq_of_isPlaneBesidePuncture h hC'
      (by rw [planeRot_eq_id hθ.1 hθ.2, Category.id_comp])
    refine forget_map_planeProd_comp_ne C (a := a₁.comp β) (b := b.comp IncreasingMap.id)
      (a' := a₂) (b' := b) (fun u v => (hd u v).ne) x y (Eq.trans ?_ he)
    exact (DFunLike.congr_fun (congrArg Subtype.val (comp_push C hC β hβ)) q₁).symm
  · by_cases hq : (Surface.forget false).map c q₁ ∈ Set.range ((Surface.forget false).map C)
    swap
    · exact hq ⟨q₂, he.symm.trans (extendFun_of_notMem_range C _ hq)⟩
    obtain ⟨q, hq⟩ := hq
    have hq₂ : (Surface.forget false).map (planeProd β IncreasingMap.id) q = q₂ := by
      refine injective_forget_false_map C (Eq.trans ?_ he)
      exact (DFunLike.congr_fun (congrArg Subtype.val (comp_push C hC β hβ)) q).symm.trans
        (congrArg ((Surface.forget false).map (push C hC β hβ)) hq)
    have hd : sqDist ((Surface.forget false).map punctureMap q) =
        sqDist ((Surface.forget false).map punctureMap q₁) := by
      have hj : (Surface.forget false).map e ((Surface.forget false).map (planeRot θ)
            ((Surface.forget false).map punctureMap q)) =
          (Surface.forget false).map e ((Surface.forget false).map punctureMap q₁) :=
        (DFunLike.congr_fun (congrArg Subtype.val hC'.2) q).symm.trans
          ((congrArg ((Surface.forget false).map j) hq).trans
            (DFunLike.congr_fun (congrArg Subtype.val h.2) q₁))
      exact (sqDist_planeRot θ _).symm.trans
        (congrArg sqDist (injective_forget_false_map e hj))
    have e₀ : ModelDisk.toPlane q₂ 0 = β (ModelDisk.toPlane q 0) :=
      (congrArg (fun p => ModelDisk.toPlane p 0) hq₂.symm).trans
        (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0)
          (toPlane_forget_map_planeProd β IncreasingMap.id q))
    have e₁ : ModelDisk.toPlane q₂ 1 = ModelDisk.toPlane q 1 :=
      ((congrArg (fun p => ModelDisk.toPlane p 1) hq₂.symm).trans
        (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1)
          (toPlane_forget_map_planeProd β IncreasingMap.id q))).trans
            (PlaneMap.prod_apply_one _ _ _)
    have ha : 10 < ModelDisk.toPlane q₂ 0 := (h₂ _).trans_eq
      (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0)
        (toPlane_forget_map_planeProd a₂ b y)).symm
    have hle : ModelDisk.toPlane q₂ 0 ≤ ModelDisk.toPlane q 0 := by
      rcases le_max_iff.1 (e₀.trans_le (hβ' (ModelDisk.toPlane q 0))) with hm | hm
      · linarith
      · exact hm
    have hlt : sqDist ((Surface.forget false).map punctureMap q₂) <
        sqDist ((Surface.forget false).map punctureMap q₁) :=
      sqDist_lt
        ((congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0)
          (toPlane_forget_map_planeProd a₁ b x)).trans_lt (h₁ _))
        ((congrArg (fun v : EuclideanSpace ℝ (Fin 2) => |v 1|)
          (toPlane_forget_map_planeProd a₁ b x)).trans_lt (hb _)) ha
    have hge : sqDist ((Surface.forget false).map punctureMap q) ≤
        sqDist ((Surface.forget false).map punctureMap q₂) := by
      refine (sqDist_punctureMap q).trans_le (le_trans ?_ (sqDist_punctureMap q₂).symm.le)
      rw [e₁]
      gcongr
    linarith

/-- The two discs as a morphism into the punctured surface. -/
def turnedHom (h : IsPlaneBesidePuncture e j c) {C : Surface.plane.{u} false ⟶ S'}
    (hC : IsProperAtEnd C) {θ : ℝ} (hC' : IsPlaneBesidePuncture (planeRot θ ≫ e) j C)
    {β : IncreasingMap} (hβ : β.FixesNonpos) {a₁ b a₂ : IncreasingMap}
    (hd : TurnedDisjoint β a₁ b a₂ θ) : twoPlanes.{u} ⟶ single S' :=
  Fam.Hom.ofIndexed (fun _ => 0) (turnedComponent c C hC θ β hβ a₁ b a₂)
    (fun _ => injective_forget_false_map _) fun i i' hii' x x' => by
      obtain ⟨rfl, rfl⟩ := Disk2Op.fin_two_lt hii'
      exact Fam.sigma_mk_ne (turnedComponent_ne h hC hC' hβ hd x x')

theorem turnedHom_congr (h : IsPlaneBesidePuncture e j c) {C C' : Surface.plane.{u} false ⟶ S'}
    {hC : IsProperAtEnd C} {hC₁ : IsProperAtEnd C'} {θ θ' : ℝ}
    {hC' : IsPlaneBesidePuncture (planeRot θ ≫ e) j C}
    {hC'₁ : IsPlaneBesidePuncture (planeRot θ' ≫ e) j C'}
    {β β' : IncreasingMap} {hβ : β.FixesNonpos} {hβ' : β'.FixesNonpos}
    {a₁ a₁' b b' a₂ a₂' : IncreasingMap}
    {hd : TurnedDisjoint β a₁ b a₂ θ} {hd' : TurnedDisjoint β' a₁' b' a₂' θ'}
    (hr : planeRot.{u} θ = planeRot θ') (hr' : planeRot.{u} (-θ) = planeRot (-θ'))
    (h0 : planeProd.{u} a₁ b ≫ c ≫ push C hC β hβ = planeProd a₁' b' ≫ c ≫ push C' hC₁ β' hβ')
    (e₂ : a₂ = a₂') (eb : b = b') :
    turnedHom h hC hC' hβ hd = turnedHom h hC₁ hC'₁ hβ' hd' := by
  obtain rfl : C = C' := eq_of_isPlaneBesidePuncture hC'₁ hC' (by rw [hr])
  subst e₂ eb
  refine Fam.Hom.ofIndexed_congr _ (fun i => ?_) _ _ _ _
  fin_cases i
  · exact h0
  · change planeRot (-θ) ≫ _ = planeRot (-θ') ≫ _
    rw [hr']

/-- Where the chart is not turned, the two steps in the collar compose. -/
theorem planeProd_comp_push_of_eq (h : IsPlaneBesidePuncture e j c)
    {C : Surface.plane.{u} false ⟶ S'} (hC : IsProperAtEnd C) {θ : ℝ}
    (hC' : IsPlaneBesidePuncture (planeRot θ ≫ e) j C) (hθ : planeRot.{u} θ = 𝟙 _)
    {β : IncreasingMap} (hβ : β.FixesNonpos) (a b : IncreasingMap) :
    planeProd a b ≫ c ≫ push C hC β hβ = planeProd (a.comp β) b ≫ c := by
  obtain rfl : C = c := eq_of_isPlaneBesidePuncture h hC' (by rw [hθ, Category.id_comp])
  rw [comp_push, ← Category.assoc, planeProd_comp]
  rfl

/-- Families of the two discs are continuous. -/
theorem continuous_turnedHom (h : IsPlaneBesidePuncture e j c) {T : Type*} [TopologicalSpace T]
    {C : ℝ → (Surface.plane.{u} false ⟶ S')} (hC : Continuous C)
    (hC' : ∀ θ, IsPlaneBesidePuncture (planeRot θ ≫ e) j (C θ)) (hp : ∀ θ, IsProperAtEnd (C θ))
    (θ : T → ℝ) (β a₁ b a₂ : T → IncreasingMap) (hβ : ∀ t, (β t).FixesNonpos)
    (hd : ∀ t, TurnedDisjoint (β t) (a₁ t) (b t) (a₂ t) (θ t))
    (hθ : Continuous θ) (hβc : Continuous fun q : T × ℝ => β q.1 q.2)
    (h₁ : Continuous fun q : T × ℝ => a₁ q.1 q.2) (hb : Continuous fun q : T × ℝ => b q.1 q.2)
    (h₂ : Continuous fun q : T × ℝ => a₂ q.1 q.2) :
    Continuous fun t => turnedHom h (hp (θ t)) (hC' (θ t)) (hβ t) (hd t) := by
  refine Fam.Hom.continuous_ofIndexed (X := twoPlanes) (Y := single S') (fun _ => 0)
    (fun t => turnedComponent c (C (θ t)) (hp _) (θ t) (β t) (hβ t) (a₁ t) (b t) (a₂ t)) _ _
    fun i => ?_
  fin_cases i
  · exact (Surface.continuous_comp false _ _ _).comp ((continuous_planeProd _ _ h₁ hb).prodMk
      ((Surface.continuous_comp false _ _ _).comp (continuous_const.prodMk
        (continuous_push_turned h.1 θ hθ _ (fun t => (hC' (θ t)).2) (fun t => hp (θ t)) β hβ hβc))))
  · exact (Surface.continuous_comp false _ _ _).comp ((continuous_planeRot.comp hθ.neg).prodMk
      ((Surface.continuous_comp false _ _ _).comp
        ((continuous_planeProd _ _ h₂ hb).prodMk (hC.comp hθ))))

/-- A continuous family of loops with fixed ends is a homotopy. -/
theorem homotopic_of_family {Y : Type*} [TopologicalSpace Y] {a b : Y} {p q : Path a b}
    (F : unitInterval × unitInterval → Y) (hF : Continuous F) (h₀ : ∀ t, F (0, t) = p t)
    (h₁ : ∀ t, F (1, t) = q t) (ha : ∀ u, F (u, 0) = a) (hb : ∀ u, F (u, 1) = b) :
    p.Homotopic q :=
  ⟨{ toFun := F
     continuous_toFun := hF
     map_zero_left := h₀
     map_one_left := h₁
     prop' := fun u t ht => by
      rcases ht with rfl | rfl
      exacts [(ha u).trans p.source.symm, (hb u).trans p.target.symm] }⟩

/-- The interval coordinate of a number. -/
abbrev clampI (x : ℝ) : unitInterval := Set.projIcc 0 1 zero_le_one x

theorem mix_squeeze_le (t : unitInterval) (x : ℝ) :
    mix t squeeze IncreasingMap.id x ≤ max 2 x := by
  have := t.2.1
  have := t.2.2
  rw [mix_apply, id_apply]
  nlinarith [(squeeze_lt x).le.trans (le_max_left 2 x), le_max_right (2 : ℝ) x]

theorem farMap_lt_of_mix (t : unitInterval) (x : ℝ) :
    mix t squeeze IncreasingMap.id (farMap x) < 2 := by
  have h := mix_lt (t := t) (a := squeeze) (b := IncreasingMap.id) (x := farMap x) (A := 2)
    (B := 2) (squeeze_lt _) (farMap_lt x)
  linarith

theorem two_lt_mix_beyond (t : unitInterval) (y : ℝ) : 2 < mix t beyond nearMap y := by
  have h := lt_mix (t := t) (a := beyond) (b := nearMap) (x := y) (A := 2) (B := 2)
    (two_lt_beyond y) (by linarith [lt_nearMap y])
  linarith

theorem continuous_mix_param {T : Type*} [TopologicalSpace T] (p : T → unitInterval)
    (hp : Continuous p) (a b : IncreasingMap) :
    Continuous fun q : T × ℝ => mix (p q.1) a b q.2 :=
  (continuous_mix a b).comp ((hp.comp continuous_fst).prodMk continuous_snd)

/-- **The turn and the loop.**  With a first disc attached before, the turn around the puncture
is homotopic to the lift of the loop of the nearer of two discs. -/
theorem homotopic_isPunctureTurn_twoNearLoop (h : IsPlaneBesidePuncture e j c)
    {hc : IsProperAtEnd c} {γ : Path (attachHom c hc) (attachHom c hc)}
    (hγ : IsPunctureTurn e j c hc γ)
    (ℓ : Path (discsHom S' ≫ attachLeftHom c hc ≫ attachHom c hc)
      (discsHom S' ≫ attachLeftHom c hc ≫ attachHom c hc))
    (hℓ : ∀ t, ℓ t ≫ singleHom j = twoNearLoop e t) :
    (γ.map (f := fun g => discsHom S' ≫ attachLeftHom c hc ≫ g)
      ((Fam.continuous_comp_hom _ _ _).comp (continuous_const.prodMk
        ((Fam.continuous_comp_hom _ _ _).comp (continuous_const.prodMk continuous_id))))).Homotopic
      ℓ := by
  obtain ⟨C, hC, hC'⟩ := exists_turnedPlanes h
  have hp : ∀ θ, IsProperAtEnd (C θ) := fun θ =>
    isProperAtEnd_of_comp_eq (hC' θ).1 (hC' θ).2
  set Γ := γ.map (f := fun g => discsHom S' ≫ attachLeftHom c hc ≫ g) _ with hΓdef
  let F := fun (θ : ℝ) (p q : unitInterval)
      (hd : TurnedDisjoint (mix q squeeze IncreasingMap.id) (mix p beyond farMap)
        (mix p IncreasingMap.id bounded) (mix p beyond nearMap) θ) =>
    turnedHom h (hp θ) (hC' θ) (fixesNonpos_squeeze.mix fixesNonpos_id q) hd
  have hA : ∀ θ p, TurnedDisjoint (mix 0 squeeze IncreasingMap.id) (mix p beyond farMap)
      (mix p IncreasingMap.id bounded) (mix p beyond nearMap) θ := fun θ p => Or.inl fun x y => by
    rw [mix_zero]
    exact (squeeze_lt x).trans (two_lt_mix_beyond p y)
  -- the stage at the time `v` of changing the pushing
  have hv : ∀ (t : ℝ) (v : ℝ), (LoopTime.shrink t : ℝ) = 1 ∨ v ≤ (LoopTime.shrink t : ℝ) →
      TurnedDisjoint (mix (clampI (2 * v - 1)) squeeze IncreasingMap.id)
        (mix (clampI (2 * v)) beyond farMap) (mix (clampI (2 * v)) IncreasingMap.id bounded)
        (mix (clampI (2 * v)) beyond nearMap) (LoopTime.angle t) := by
    intro t v _
    rcases le_or_gt v (1 / 2) with h' | h'
    · rw [show clampI (2 * v - 1) = 0 from Set.projIcc_of_le_left _ (by linarith)]
      exact hA _ _
    · rw [show clampI (2 * v) = 1 from Set.projIcc_of_right_le _ (by linarith), mix_one, mix_one,
        mix_one]
      exact Or.inr (Or.inr ⟨mix_squeeze_le _, farMap_lt, abs_bounded_lt, lt_nearMap⟩)
  -- the last stage
  let r : unitInterval × unitInterval → unitInterval := fun z =>
    clampI ((1 - (z.1 : ℝ)) * clampI (2 * (LoopTime.shrink z.2 : ℝ)) +
      (z.1 : ℝ) * LoopTime.shrink z.2)
  let A : unitInterval × unitInterval → IncreasingMap := fun z =>
    mix z.1 ((mix (clampI (2 * (LoopTime.shrink z.2 : ℝ))) beyond farMap).comp
      (mix (clampI (2 * (LoopTime.shrink z.2 : ℝ) - 1)) squeeze IncreasingMap.id)) farMap
  have hA2 : ∀ z x, A z x < 2 := by
    intro z x
    refine (mix_lt (A := 2) (B := 2) ?_ (farMap_lt x)).trans_le (by linarith)
    rcases le_or_gt (LoopTime.shrink z.2 : ℝ) (1 / 2) with h' | h'
    · rw [comp_apply, show clampI (2 * (LoopTime.shrink z.2 : ℝ) - 1) = 0 from
        Set.projIcc_of_le_left _ (by linarith), mix_zero]
      exact squeeze_lt _
    · rw [comp_apply, show clampI (2 * (LoopTime.shrink z.2 : ℝ)) = 1 from
        Set.projIcc_of_right_le _ (by linarith), mix_one]
      exact farMap_lt_of_mix _ x
  have h3 : ∀ z : unitInterval × unitInterval, TurnedDisjoint IncreasingMap.id (A z)
      (mix (r z) IncreasingMap.id bounded) (mix (r z) beyond nearMap) (LoopTime.angle z.2) := by
    intro z
    rcases LoopTime.shrink_eq_one_or (z.2 : ℝ) with h' | h'
    · have hr : r z = 1 := by
        simp only [r, h', Set.Icc.coe_one, mul_one]
        rw [show clampI 2 = 1 from Set.projIcc_of_right_le _ (by norm_num)]
        refine Set.projIcc_of_right_le _ ?_
        simp
      rw [hr, mix_one, mix_one]
      exact Or.inr (Or.inr ⟨fun x => le_max_right 2 x, hA2 z, abs_bounded_lt, lt_nearMap⟩)
    · exact Or.inr (Or.inl ⟨h', fun x y => (hA2 z x).trans (two_lt_mix_beyond _ y)⟩)
  let θ₁ : unitInterval × unitInterval → ℝ := fun z =>
    (1 - (z.1 : ℝ)) * (2 * Real.pi * z.2) + (z.1 : ℝ) * LoopTime.angle z.2
  let K₁ : unitInterval × unitInterval → (twoPlanes.{u} ⟶ single S') := fun z =>
    F (θ₁ z) 0 0 (hA _ _)
  let v₂ : unitInterval × unitInterval → ℝ := fun z => (z.1 : ℝ) * LoopTime.shrink z.2
  have hv₂ : ∀ z, (LoopTime.shrink (z.2 : ℝ) : ℝ) = 1 ∨ v₂ z ≤ (LoopTime.shrink (z.2 : ℝ) : ℝ) :=
    fun z => Or.inr (mul_le_of_le_one_left (LoopTime.shrink _).2.1 z.1.2.2)
  let K₂ : unitInterval × unitInterval → (twoPlanes.{u} ⟶ single S') := fun z =>
    F (LoopTime.angle z.2) (clampI (2 * v₂ z)) (clampI (2 * v₂ z - 1)) (hv _ _ (hv₂ z))
  let K₃ : unitInterval × unitInterval → (twoPlanes.{u} ⟶ single S') := fun z =>
    turnedHom h (hp _) (hC' (LoopTime.angle z.2)) fixesNonpos_id (h3 z)
  have hcl : Continuous clampI := continuous_projIcc
  have hsc : Continuous fun z : unitInterval × unitInterval => (LoopTime.shrink z.2 : ℝ) :=
    continuous_subtype_val.comp (LoopTime.continuous_shrink.comp
      (continuous_subtype_val.comp continuous_snd))
  have hang : Continuous fun z : unitInterval × unitInterval => LoopTime.angle z.2 :=
    LoopTime.continuous_angle.comp (continuous_subtype_val.comp continuous_snd)
  have hu : Continuous fun z : unitInterval × unitInterval => (z.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have cK₁ : Continuous K₁ :=
    continuous_turnedHom h hC hC' hp θ₁ _ _ _ _ _ _ (by fun_prop)
      (continuous_mix_param _ continuous_const _ _) (continuous_mix_param _ continuous_const _ _)
      (continuous_mix_param _ continuous_const _ _) (continuous_mix_param _ continuous_const _ _)
  have hp₂ : Continuous fun z : unitInterval × unitInterval => clampI (2 * v₂ z) :=
    hcl.comp (continuous_const.mul (hu.mul hsc))
  have cK₂ : Continuous K₂ :=
    continuous_turnedHom h hC hC' hp _ _ _ _ _ _ _ hang
      (continuous_mix_param _ (hcl.comp ((continuous_const.mul (hu.mul hsc)).sub continuous_const))
        _ _)
      (continuous_mix_param _ hp₂ _ _) (continuous_mix_param _ hp₂ _ _)
      (continuous_mix_param _ hp₂ _ _)
  have hr : Continuous r :=
    hcl.comp (((continuous_const.sub hu).mul
      (continuous_subtype_val.comp (hcl.comp (continuous_const.mul hsc)))).add (hu.mul hsc))
  have hAc : Continuous fun q : (unitInterval × unitInterval) × ℝ => A q.1 q.2 := by
    have hP := continuous_mix_param (fun z : unitInterval × unitInterval =>
      clampI (2 * (LoopTime.shrink z.2 : ℝ))) (hcl.comp (continuous_const.mul hsc)) beyond farMap
    have hQ := continuous_mix_param (fun z : unitInterval × unitInterval =>
      clampI (2 * (LoopTime.shrink z.2 : ℝ) - 1))
      (hcl.comp ((continuous_const.mul hsc).sub continuous_const)) squeeze IncreasingMap.id
    have hu' : Continuous fun q : (unitInterval × unitInterval) × ℝ => (q.1.1 : ℝ) :=
      hu.comp continuous_fst
    exact (((continuous_const.sub hu').mul (hQ.comp (continuous_fst.prodMk hP))).add
      (hu'.mul (farMap.contDiff.continuous.comp continuous_snd)))
  have cK₃ : Continuous K₃ :=
    continuous_turnedHom h hC hC' hp _ _ _ _ _ _ _ hang continuous_snd hAc
      (continuous_mix_param _ hr _ _) (continuous_mix_param _ hr _ _)
  -- the ends
  have hrot : ∀ φ, φ = 0 ∨ φ = 2 * Real.pi →
      planeRot.{u} φ = 𝟙 _ ∧ planeRot.{u} (-φ) = 𝟙 _ := by
    rintro φ (rfl | rfl) <;>
      exact ⟨planeRot_eq_id (by simp) (by simp), planeRot_eq_id (by simp) (by simp)⟩
  have hstart : Γ 0 = discsHom S' ≫ attachLeftHom c hc ≫ attachHom c hc := Γ.source
  have hΓ : ∀ t, Γ t = K₁ (0, t) := by
    intro t
    obtain ⟨c', hc', hb, hγt⟩ := hγ t
    rw [hΓdef, Path.map_coe, Function.comp_apply, hγt]
    have hθ : θ₁ (0, t) = 2 * Real.pi * t := by simp [θ₁]
    obtain rfl : c' = C (θ₁ (0, t)) :=
      eq_of_isPlaneBesidePuncture (hC' _) hb (by rw [hθ])
    refine Subtype.ext (funext fun i => congrArg (fun m => (Sum.inr ⟨0, m⟩ :
      Fam.Component twoPlanes.{u} (single S') i)) ?_)
    fin_cases i
    · change 𝟙 _ ≫ (planeProd beyond IncreasingMap.id ≫ c) ≫ 𝟙 _ ≫
        push (C (θ₁ (0, t))) hc' squeeze fixesNonpos_squeeze = _
      rw [Category.id_comp, Category.id_comp, Category.assoc]
      change _ = planeProd _ _ ≫ c ≫ push _ _ _ _
      simp only [mix_zero]
    · change 𝟙 _ ≫ 𝟙 _ ≫ planeRot (-(2 * Real.pi * t)) ≫
        planeProd beyond IncreasingMap.id ≫ C (θ₁ (0, t)) = _
      rw [Category.id_comp, Category.id_comp]
      change _ = planeRot _ ≫ planeProd _ _ ≫ _
      simp only [mix_zero, hθ]
  have h01 : ∀ u, K₁ (u, 0) = K₁ (0, 0) ∧ K₁ (u, 1) = K₁ (0, 0) := fun u => by
    have hz : ∀ z : unitInterval × unitInterval, θ₁ z = 0 ∨ θ₁ z = 2 * Real.pi →
        K₁ z = K₁ (0, 0) := fun z hz => by
      obtain ⟨e₁, e₂⟩ := hrot _ hz
      obtain ⟨f₁, f₂⟩ := hrot (θ₁ (0, 0)) (Or.inl (by simp [θ₁]))
      refine turnedHom_congr h (e₁.trans f₁.symm) (e₂.trans f₂.symm) ?_ rfl rfl
      rw [planeProd_comp_push_of_eq h _ (hC' _) e₁, planeProd_comp_push_of_eq h _ (hC' _) f₁]
    refine ⟨hz _ (Or.inl ?_), hz _ (Or.inr ?_)⟩
    · simp [θ₁, LoopTime.angle_of_le]
    · simp [θ₁, LoopTime.angle_of_ge (by norm_num : (2 : ℝ) / 3 ≤ 1)]
      ring
  have hbase : K₁ (0, 0) = discsHom S' ≫ attachLeftHom c hc ≫ attachHom c hc :=
    (hΓ 0).symm.trans hstart
  let P₁ : Path (discsHom S' ≫ attachLeftHom c hc ≫ attachHom c hc) _ :=
    { toFun := fun t => K₁ (1, t)
      continuous_toFun := cK₁.comp (continuous_const.prodMk continuous_id)
      source' := (h01 1).1.trans hbase
      target' := (h01 1).2.trans hbase }
  have e₁ : Γ.Homotopic P₁ := homotopic_of_family K₁ cK₁ (fun t => (hΓ t).symm) (fun _ => rfl)
    (fun u => (h01 u).1.trans hbase) fun u => (h01 u).2.trans hbase
  have h12 : ∀ t, K₂ (0, t) = K₁ (1, t) := fun t => by
    have hθ : LoopTime.angle t = θ₁ (1, t) := by simp [θ₁]
    have hv0 : v₂ (0, t) = 0 := by simp [v₂]
    have e₀ : clampI (2 * v₂ (0, t)) = 0 := Set.projIcc_of_le_left _ (by rw [hv0]; simp)
    have e₀' : clampI (2 * v₂ (0, t) - 1) = 0 := Set.projIcc_of_le_left _ (by rw [hv0]; simp)
    simp only [K₁, K₂, F, e₀, e₀', hθ]
  have hend₂ : ∀ u, K₂ (u, 0) = K₂ (0, 0) ∧ K₂ (u, 1) = K₂ (0, 1) := fun u => by
    constructor <;>
      simp only [K₂, v₂, LoopTime.shrink_of_le le_rfl, LoopTime.shrink_of_ge le_rfl,
        Set.Icc.coe_zero, Set.Icc.coe_one, mul_zero]
  let P₂ : Path (discsHom S' ≫ attachLeftHom c hc ≫ attachHom c hc) _ :=
    { toFun := fun t => K₂ (1, t)
      continuous_toFun := cK₂.comp (continuous_const.prodMk continuous_id)
      source' := (hend₂ 1).1.trans ((h12 0).trans P₁.source)
      target' := (hend₂ 1).2.trans ((h12 1).trans P₁.target) }
  have e₂ : P₁.Homotopic P₂ := homotopic_of_family K₂ cK₂ h12 (fun _ => rfl)
    (fun u => (hend₂ u).1.trans ((h12 0).trans P₁.source))
    fun u => (hend₂ u).2.trans ((h12 1).trans P₁.target)
  have h23 : ∀ t, K₃ (0, t) = K₂ (1, t) := fun t => by
    have hv1 : v₂ (1, t) = LoopTime.shrink t := by simp [v₂]
    have hr0 : r (0, t) = clampI (2 * (LoopTime.shrink t : ℝ)) := by simp [r, clampI]
    have hA0 : A (0, t) = (mix (clampI (2 * (LoopTime.shrink t : ℝ))) beyond farMap).comp
        (mix (clampI (2 * (LoopTime.shrink t : ℝ) - 1)) squeeze IncreasingMap.id) := mix_zero _ _
    refine turnedHom_congr h rfl rfl ?_ (by rw [hr0, hv1]) (by rw [hr0, hv1])
    rw [push_id, Category.comp_id, hA0, hr0]
    simp only [hv1]
    rcases LoopTime.shrink_eq_one_or (t : ℝ) with h' | h'
    · have hp1 : clampI (2 * (LoopTime.shrink t : ℝ)) = 1 :=
        Set.projIcc_of_right_le _ (by rw [h', Set.Icc.coe_one]; norm_num)
      have hq1 : clampI (2 * (LoopTime.shrink t : ℝ) - 1) = 1 :=
        Set.projIcc_of_right_le _ (by rw [h', Set.Icc.coe_one]; norm_num)
      have hid : ∀ (a b β : IncreasingMap) (hβ : β.FixesNonpos), β = IncreasingMap.id →
          planeProd a b ≫ c ≫ push (C (LoopTime.angle t)) (hp _) β hβ = planeProd a b ≫ c := by
        rintro a b _ hβ rfl
        rw [push_id, Category.comp_id]
      refine Eq.trans ?_ (hid _ _ _ _ (by rw [hq1, mix_one])).symm
      rw [hp1, hq1, mix_one, mix_one, comp_id]
    · exact (planeProd_comp_push_of_eq h _ (hC' _) (planeRot_eq_id h'.1 h'.2) _ _ _).symm
  have hend₃ : ∀ u, K₃ (u, 0) = K₃ (0, 0) ∧ K₃ (u, 1) = K₃ (0, 1) := fun u => by
    have hA : ∀ z : unitInterval × unitInterval, LoopTime.shrink (z.2 : ℝ) = 0 →
        A z = farMap ∧ r z = 0 := fun z hz => by
      simp only [A, r, hz, Set.Icc.coe_zero, mul_zero]
      rw [show clampI (0 : ℝ) = 0 from Set.projIcc_of_le_left _ le_rfl,
        show clampI ((0 : ℝ) - 1) = 0 from Set.projIcc_of_le_left _ (by norm_num), mix_zero,
        mix_zero]
      refine ⟨IncreasingMap.ext fun x => by simp; ring, ?_⟩
      simp
    constructor
    · obtain ⟨a, b⟩ := hA (u, 0) (LoopTime.shrink_of_le le_rfl)
      obtain ⟨a', b'⟩ := hA (0, 0) (LoopTime.shrink_of_le le_rfl)
      exact turnedHom_congr h rfl rfl (by rw [a, b, a', b']) (by rw [b, b']) (by rw [b, b'])
    · obtain ⟨a, b⟩ := hA (u, 1) (LoopTime.shrink_of_ge le_rfl)
      obtain ⟨a', b'⟩ := hA (0, 1) (LoopTime.shrink_of_ge le_rfl)
      exact turnedHom_congr h rfl rfl (by rw [a, b, a', b']) (by rw [b, b']) (by rw [b, b'])
  have h3ℓ : ∀ t, K₃ (1, t) = ℓ t := fun t => by
    refine eq_of_comp_singleHom j (Eq.trans ?_ (hℓ t).symm)
    have hr1 : r (1, t) = LoopTime.shrink t := by simp [r, clampI, Set.projIcc_val]
    have hA1 : A (1, t) = farMap := mix_one _ _
    refine Subtype.ext (funext fun i => congrArg (fun m => (Sum.inr ⟨0, m⟩ :
      Fam.Component twoPlanes.{u} (single S) i)) ?_)
    fin_cases i
    · change (planeProd (A (1, t)) _ ≫ c ≫ push _ _ _ _) ≫ j = planeProd farMap _ ≫ _
      rw [hA1, hr1, push_id, Category.comp_id, Category.assoc, h.2]
    · change (planeRot _ ≫ planeProd _ _ ≫ C _) ≫ j = planeRot _ ≫ planeProd _ _ ≫ _
      rw [hr1, Category.assoc, Category.assoc, (hC' _).2]
  exact e₁.trans (e₂.trans (homotopic_of_family K₃ cK₃ h23 h3ℓ
    (fun u => (hend₃ u).1.trans ((h23 0).trans P₂.source))
    fun u => (hend₃ u).2.trans ((h23 1).trans P₂.target)))

end Mfld2Op

end FactorizationHomology
