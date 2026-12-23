/-
Tests for the invariance maps of transverse moves.
-/
import Canon.Khovanov.Plamenevskaya
import Canon.Khovanov.TransverseInvariance
import Canon.Lemmas.Diagram.PresentsTriangle
import Canon.Lemmas.Khovanov.KinkDecomposition
import Canon.Lemmas.Khovanov.Transverse.BigonCycleEquiv
import Canon.Lemmas.Khovanov.Transverse.CarriedCycle
import Canon.Lemmas.Khovanov.Transverse.CurlConfiguration
import Canon.Lemmas.Khovanov.Transverse.LabelAtTransport
import Canon.Lemmas.Khovanov.Transverse.MoveImages
import Canon.Lemmas.Khovanov.Transverse.MoveSigns
import Canon.Lemmas.Khovanov.Transverse.PairConfiguration
import Canon.Lemmas.Khovanov.Transverse.StepClass
import Canon.Lemmas.Khovanov.Transverse.TriangleMap
import Canon.Lemmas.Khovanov.Transverse.WritheSubCircles
import Canon.Lemmas.Lee.LoopPermutation

/-!
# Tests for `KhovanovB.IsTransverseInvarianceMap`

The identity is the relabelling that moves nothing and so an invariance map; composites of
invariance maps are invariance maps; maps induced by the same relation of cycles are equal.

A conjugation, a positive stabilisation and, by a second move, the cancellation `σ₁σ₁⁻¹` have
invariance maps, a braid relation of three letters has one that is a triangle map, and the
relation of a triangle leaves the part with the smoothing `1` at the last crossing alone; every
invariance map carries Plamenevskaya's class to plus or minus that class.  The relation of a curl
holds between the oriented resolutions labelled `x`, that of a bigon keeps cycles and carries the
sign of the degree, and the opposite corners bound the triangle after a third move.  Minus the
identity is no relabelling of the circle without crossings, and the crossing of a negative
stabilisation is in no position of a positive curl, so no invariance map joins the two closures.
-/

namespace KhovanovB.TransverseInvarianceSanity

open Diagram

variable {n m k : ℕ} {w : List (Fin (n - 1) × Bool)} {w' : List (Fin (m - 1) × Bool)}
  {w'' : List (Fin (k - 1) × Bool)}

/-- An enhanced state is determined by its smoothings and its labels at all points. -/
theorem ext_of_labelAt {D : PD} {S S' : EnhancedState D} (h : ∀ c, S'.state c = S.state c)
    (hd : ∀ c i, S'.labelAt (.inl (c, i)) = S.labelAt (.inl (c, i)))
    (hl : ∀ l, S'.labelAt (.inr l) = S.labelAt (.inr l)) : S' = S := by
  obtain ⟨s, f⟩ := S
  obtain ⟨s', f'⟩ := S'
  obtain rfl : s' = s := funext h
  refine congrArg (EnhancedState.mk _) (funext fun C => ?_)
  rcases C with ⟨d, hd'⟩ | l
  · have e : D.dartCircle s' d = Sum.inl ⟨d, hd'⟩ :=
      congrArg Sum.inl (Subtype.ext ((D.circleRoot_eq_self_iff s' d).2 hd'))
    rw [← e]
    exact hd d.1 d.2
  · exact hl l

/-- Property. Maps induced by one relation of cycles are equal. -/
theorem eq_of_isInducedBy {X Y : Σ D : PD, D.Orientation}
    {R : ℤ → (EnhancedState X.1 → ℤ) → (EnhancedState Y.1 → ℤ) → Prop}
    {e e' : HomologyIso X Y} (he : IsInducedBy R e) (he' : IsInducedBy R e') : e = e' := by
  funext i j
  refine LinearEquiv.ext fun c => ?_
  obtain ⟨z, z', hz, rfl⟩ := (he i j).1 c
  rw [(he i j).2 z z' hz, (he' i j).2 z z' hz]

/-- Example. The identity is the map of the relabelling that moves nothing. -/
theorem isRelabellingMap_refl (X : Σ D : PD, D.Orientation) :
    IsRelabellingMap (X := X) (Y := X) fun _ _ => LinearEquiv.refl ℤ _ := by
  refine ⟨Equiv.refl _, fun _ => 0, Equiv.refl _, fun c k => ?_, fun c k => by simp,
    fun c k => by simp, fun i j => ⟨fun c => ?_, fun z z' h => ?_⟩⟩
  · simp
  · obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ c
    refine ⟨z, z, fun S S' h1 h2 h3 => ?_, rfl⟩
    obtain rfl : S' = S := ext_of_labelAt h1 (fun c k => by simpa using h2 c k) h3
    rw [CubeRelabel.reorderSign_refl]
    simp
  · refine congrArg (cycleClass ℤ X.1 X.2 i j) (Subtype.ext (funext fun S => ?_))
    rw [h S S (fun _ => rfl) (fun c k => by simp) fun _ => rfl, CubeRelabel.reorderSign_refl]
    simp

/-- Property. Composites of invariance maps are invariance maps. -/
theorem IsTransverseInvarianceMap.comp
    {f : ∀ i j : ℤ, homology ℤ (Braid.closureDiagram w) (Braid.closureOrientation w) i j ≃ₗ[ℤ]
      homology ℤ (Braid.closureDiagram w') (Braid.closureOrientation w') i j}
    {g : ∀ i j : ℤ, homology ℤ (Braid.closureDiagram w') (Braid.closureOrientation w') i j ≃ₗ[ℤ]
      homology ℤ (Braid.closureDiagram w'') (Braid.closureOrientation w'') i j}
    (hf : IsTransverseInvarianceMap w w' f) (hg : IsTransverseInvarianceMap w' w'' g) :
    IsTransverseInvarianceMap w w'' fun i j => (f i j).trans (g i j) := by
  induction hg with
  | refl => exact hf
  | step h1 h2 ih =>
    exact IsTransverseInvarianceMap.step (f := fun i j => (f i j).trans (_ : _ ≃ₗ[ℤ] _)) (ih hf) h2

/-- The word of the stabilisation test: `σ₁σ₂` on three strands. -/
abbrev curlWord : List (Fin (3 - 1) × Bool) := [(0, true), (1, true)]

/-- The word of the test of the second move: `σ₁⁻¹σ₁σ₁` on two strands. -/
abbrev bigonWord : List (Fin (2 - 1) × Bool) := [(0, false), (0, true), (0, true)]

/-- The word of the test of the third move: `σ₁σ₂σ₂⁻¹` on three strands, that is, up to a cyclic
shift, `σ₂⁻¹σ₁σ₂`. -/
abbrev triangleWord : List (Fin (3 - 1) × Bool) := [(0, true), (1, true), (1, false)]

/-- The directions down the braid on a diagram with crossings smoothed along them. -/
abbrev downwards (d : ℕ × ZMod 4) : Bool := decide (d.2 = 0 ∨ d.2 = 3)

/-- The closure of `σ₁σ₂` without its last crossing, directed down the braid. -/
def curlSmoothed :
    ((Braid.closureDiagram curlWord).resolve (⟨1, by decide⟩ : Fin 2) true).Orientation where
  out d := downwards (d.1.val, d.2)
  out_edge := by unfold downwards; decide
  out_opp := by unfold downwards; decide
  loopDir _ := true

/-- Example. In the closure of `σ₁σ₂` the last crossing is that of a positive curl. -/
theorem isCurlPosition_stabilisation :
    IsCurlPosition (Braid.closureDiagram curlWord) (Braid.closureOrientation curlWord)
      (⟨1, by decide⟩ : Fin 2) curlSmoothed := by
  unfold IsCurlPosition
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- The closure of `σ₁⁻¹σ₁σ₁` without its first two crossings, directed down the braid. -/
def bigonSmoothed :
    (((Braid.closureDiagram bigonWord).resolve (⟨0, by decide⟩ : Fin 3) true).resolve
      (⟨0, by decide⟩ : Fin 2) false).Orientation where
  out d := downwards (d.1.val, d.2)
  out_edge := by unfold downwards; decide
  out_opp := by unfold downwards; decide
  loopDir _ := true

/-- The same diagram directed up the braid. -/
def bigonSmoothedUp :
    (((Braid.closureDiagram bigonWord).resolve (⟨0, by decide⟩ : Fin 3) true).resolve
      (⟨0, by decide⟩ : Fin 2) false).Orientation where
  out d := !bigonSmoothed.out d
  out_edge := by decide
  out_opp := by decide
  loopDir _ := true

/-- Example. The first two letters of `σ₁⁻¹σ₁σ₁` give a bigon between parallel strands, and the
diagram without it keeps the directions. -/
theorem isParallelBigonPosition_pair :
    IsParallelBigonPosition (Braid.closureDiagram bigonWord) (Braid.closureOrientation bigonWord)
      ((⟨1, by decide⟩ : Fin 3), 1) ((⟨0, by decide⟩ : Fin 3), 3) (⟨0, by decide⟩ : Fin 2)
      bigonSmoothed := by
  unfold IsParallelBigonPosition
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl, rfl, by decide, by decide⟩

/-- Non-example. The diagram without the bigon may not be directed against the braid. -/
theorem not_isParallelBigonPosition_up :
    ¬ IsParallelBigonPosition (Braid.closureDiagram bigonWord)
      (Braid.closureOrientation bigonWord) ((⟨1, by decide⟩ : Fin 3), 1)
      ((⟨0, by decide⟩ : Fin 3), 3) (⟨0, by decide⟩ : Fin 2) bigonSmoothedUp := by
  rintro ⟨-, -, -, -, -, -, -, h, -⟩
  revert h
  decide

/-- Example. The closure of `σ₁σ₂σ₂⁻¹` has a triangle in the position of Lee's proof, with the
last crossing negative. -/
theorem isTrianglePosition_relation :
    IsTrianglePosition (Braid.closureDiagram triangleWord) (Braid.closureOrientation triangleWord)
      (⟨0, by decide⟩ : Fin 3) (⟨1, by decide⟩ : Fin 3) (⟨2, by decide⟩ : Fin 3)
      ((⟨1, by decide⟩ : Fin 3), 1) ((⟨0, by decide⟩ : Fin 3), 0)
      ((⟨2, by decide⟩ : Fin 3), 3) := by
  unfold IsTrianglePosition
  refine ⟨rfl, rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩, by decide, by decide, by decide, by decide⟩

/-- Value. Without an exchange of crossings the identification of chains is the identity: it
keeps every smoothing and sends basis vectors to basis vectors, with coefficient `1`. -/
theorem isTriangleIdentification_refl (D : PD) (a c : D.Crossing) (x y z : D.Dart) :
    IsTriangleIdentification D D a a c x y z (Equiv.refl _) id LinearMap.id :=
  fun S _ => ⟨S, rfl, fun k => by simp, fun _ _ _ _ _ _ _ => rfl,
    fun l l' h => by rw [show l' = l from Fin.ext h]⟩

/-- Value. Without relabelling the corner opposite to `x` is the dart across the crossing on the
strand of `x`. -/
theorem oppositeCorner_refl (x : (Braid.closureDiagram triangleWord).Dart) :
    oppositeCorner (D' := Braid.closureDiagram triangleWord) (Equiv.refl _) (fun _ => 0) x =
      (Braid.closureDiagram triangleWord).opp x :=
  Prod.ext rfl (add_zero _)

/-- The word `σ₁σ₁⁻¹`, whose closure has a bigon between strands that pass the axis on its two
sides. -/
abbrev axisBigonWord : List (Fin (2 - 1) × Bool) := [(0, true), (0, false)]

/-- The diagram of two circles left by that bigon, with any directions. -/
def axisBigonSmoothed :
    (((Braid.closureDiagram axisBigonWord).resolve (⟨0, by decide⟩ : Fin 2) true).resolve
      (⟨0, by decide⟩ : Fin 1) false).Orientation where
  out d := downwards (d.1.val, d.2)
  out_edge := by unfold downwards; decide
  out_opp := by unfold downwards; decide
  loopDir _ := true

/-- Non-example. A bigon whose two sides run in opposite directions is no second move of a
braid. -/
theorem not_isParallelBigonPosition_axis :
    ¬ IsParallelBigonPosition (Braid.closureDiagram axisBigonWord)
      (Braid.closureOrientation axisBigonWord) ((⟨1, by decide⟩ : Fin 2), 0)
      ((⟨0, by decide⟩ : Fin 2), 0) (⟨0, by decide⟩ : Fin 1) axisBigonSmoothed := by
  rintro ⟨-, -, -, -, -, -, -, -, h⟩
  exact h (by decide)

/-- The word `σ₁σ₁⁻¹σ₁` on three strands, whose closure has a triangle around the axis. -/
abbrev axisTriangleWord : List (Fin (3 - 1) × Bool) := [(0, true), (0, false), (0, true)]

/-- Non-example. A triangle whose three sides run around in one sense is no third move of a
braid. -/
theorem not_isTrianglePosition_axis :
    ¬ IsTrianglePosition (Braid.closureDiagram axisTriangleWord)
      (Braid.closureOrientation axisTriangleWord)
      (⟨0, by decide⟩ : Fin 3) (⟨1, by decide⟩ : Fin 3) (⟨2, by decide⟩ : Fin 3)
      ((⟨1, by decide⟩ : Fin 3), 0) ((⟨0, by decide⟩ : Fin 3), 0)
      ((⟨2, by decide⟩ : Fin 3), 0) := by
  rintro ⟨-, -, -, -, -, -, -, -, h⟩
  revert h
  decide

/-- Property. A relabelling of codes that keeps the directions has a map. -/
theorem exists_isRelabellingMap {D D' : PD} {f : D.Crossing ≃ D'.Crossing}
    {r : D.Crossing → ZMod 4} (h : D.IsIsoVia D' f r) (o : D.Orientation) (o' : D'.Orientation)
    (ho : ∀ c k, o'.out (f c, k + r c) = o.out (c, k)) :
    ∃ e, IsRelabellingMap (X := ⟨D, o⟩) (Y := ⟨D', o'⟩) e := by
  have ho' : ∀ d, o'.out d = (h.mapOrientation o).out d := fun d => by
    obtain ⟨u, rfl⟩ := h.dartEquiv.surjective d
    rw [h.mapOrientation_out, h.dartEquiv_apply]
    exact ho u.1 u.2
  choose e he using exists_homologyEquiv_of_isIsoVia ℤ h o o' ho'
  refine ⟨e, f, r, finCongr h.loops_eq, h.2.1, h.2.2, ho, fun i j => ⟨fun c => ?_, ?_⟩⟩
  · obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ c
    obtain ⟨z', hz'⟩ := exists_shiftedCycles_carried h o o' ho' z
    refine ⟨z, z', fun S S' h1 h2 h3 => ?_, rfl⟩
    rw [EnhancedState.eq_isoEquiv h S S' h1 (fun u => h2 u.1 u.2) fun l l' hl => ?_]
    · simpa using hz' S
    · rw [show l' = finCongr h.loops_eq l from Fin.ext hl]
      exact h3 l
  · exact fun z z' hz => he i j z z' fun S => by
      simpa using hz S _ (EnhancedState.state_isoEquiv h S)
        (fun c k => EnhancedState.labelAt_isoEquiv_inl h S (c, k))
        fun l => EnhancedState.labelAt_isoEquiv_inr h S l _ rfl

/-- At a positive crossing the smoothing `1` has one positive crossing fewer and as many
negative ones. -/
theorem card_filter_sign_resolve {D' : PD} {o' : D'.Orientation} {a : D'.Crossing}
    {o : (D'.resolve a true).Orientation} (ho : ∀ k r, o.out (k, r) = o'.out (PD.skip a k, r))
    (hsa : D'.sign o' a = 1) (ε : ℤ) :
    (Finset.univ.filter fun c => D'.sign o' c = ε).card =
      (Finset.univ.filter fun k => (D'.resolve a true).sign o k = ε).card +
        if ε = 1 then 1 else 0 := by
  have hs : ∀ k, (D'.resolve a true).sign o k = D'.sign o' (PD.skip a k) := fun k => by
    simp only [PD.sign, ho]
    rfl
  have h : ((Finset.univ.filter fun c => D'.sign o' c = ε).erase a).card =
      (Finset.univ.filter fun k => (D'.resolve a true).sign o k = ε).card := by
    let g : (D'.resolve a true).Crossing → D'.Crossing := PD.skip a
    have hg : Function.Injective g := PD.skip_injective a
    rw [← Finset.card_image_of_injective _ hg]
    congr 1
    ext c
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨hne, hc⟩
      obtain ⟨k, hk⟩ := PD.exists_skip_eq a c hne
      exact ⟨k, (hs k).trans ((congrArg _ hk).trans hc), hk⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨PD.skip_ne a k, (hs k).symm.trans hk⟩
  rw [← h, Finset.card_erase_eq_ite]
  by_cases hε : ε = 1
  · subst hε
    have ha : a ∈ Finset.univ.filter fun c => D'.sign o' c = 1 := by simp [hsa]
    rw [if_pos ha, if_pos rfl]
    exact (Nat.sub_add_cancel (Finset.card_pos.2 ⟨a, ha⟩)).symm
  · rw [if_neg hε, if_neg (by simp [hsa, Ne.symm hε]), add_zero]

/-- Khovanov's isomorphism of a positive curl at the last crossing: every class has a
representative `y ⊗ 1 + x ⊗ x` and goes to the class of that cycle `x`. -/
theorem exists_curl {D' : PD} {o' : D'.Orientation} {a : D'.Crossing}
    {o : (D'.resolve a true).Orientation} (hpos : IsCurlPosition D' o' a o)
    (h : D'.resolve a false = (D'.resolve a true).addLoop) (i j : ℤ) :
    ∃ e : homology ℤ D' o' i j ≃ₗ[ℤ] homology ℤ (D'.resolve a true) o i j,
      (∀ (z : shiftedCycles ℤ D' o' i j) (y x : EnhancedState (D'.resolve a true) → ℤ),
        z.1 = resolveIncl ℤ D' a false
          (h ▸ circleTensor ℤ (D'.resolve a true) (y ⊗ₜ[ℤ] 1 + x ⊗ₜ[ℤ] DualNumber.eps)) →
        ∃ hx, e (cycleClass ℤ D' o' i j z) =
          cycleClass ℤ (D'.resolve a true) o i j ⟨x, hx⟩) ∧
      ∀ c, ∃ (z : shiftedCycles ℤ D' o' i j) (y x : EnhancedState (D'.resolve a true) → ℤ),
        z.1 = resolveIncl ℤ D' a false
          (h ▸ circleTensor ℤ (D'.resolve a true) (y ⊗ₜ[ℤ] 1 + x ⊗ₜ[ℤ] DualNumber.eps)) ∧
        cycleClass ℤ D' o' i j z = c := by
  have hsa : D'.sign o' a = 1 := PD.sign_eq_one_of_resolve_eq_addLoop h o'
  have hp := card_filter_sign_resolve hpos.2.2.2 hsa 1
  have hn := card_filter_sign_resolve hpos.2.2.2 hsa (-1)
  rw [if_pos rfl] at hp
  rw [if_neg (by decide), add_zero] at hn
  have hk := isParts_kink ℤ h
  have hd := isKinkDifferential_kink ℤ h D'.isPlanar hpos.1
  have key : ∀ I J p q : ℤ, p = I → q = J + 1 →
      ∃ e : bracketHomology ℤ D' I J ≃ₗ[ℤ] bracketHomology ℤ (D'.resolve a true) p q,
        (∀ z : ↥(LinearMap.ker (differential ℤ D') ⊓ bracketPiece ℤ D' I J),
          ∃ hx : kinkCoeff ℤ h true z.1 ∈ LinearMap.ker (differential ℤ (D'.resolve a true)) ⊓
              bracketPiece ℤ (D'.resolve a true) p q,
            e (Submodule.Quotient.mk z) = Submodule.Quotient.mk ⟨_, hx⟩) ∧
        ∀ c : bracketHomology ℤ D' I J,
          ∃ (z : ↥(LinearMap.ker (differential ℤ D') ⊓ bracketPiece ℤ D' I J))
            (y x : EnhancedState (D'.resolve a true) → ℤ),
            z.1 = resolveIncl ℤ D' a false
              (h ▸ circleTensor ℤ (D'.resolve a true) (y ⊗ₜ[ℤ] 1 + x ⊗ₜ[ℤ] DualNumber.eps)) ∧
            Submodule.Quotient.mk z = c := by
    rintro I J p q rfl rfl
    have hg := isGraded_kink ℤ h D'.isPlanar J
    obtain ⟨e, he⟩ := ReidemeisterI.exists_homologyEquiv hk hd hg p
    refine ⟨e, fun z => ?_, fun c => ?_⟩
    · have hx : kinkCoeff ℤ h true z.1 ∈ LinearMap.ker (differential ℤ (D'.resolve a true)) ⊓
          bracketPiece ℤ (D'.resolve a true) p (J + 1) :=
        ⟨LinearMap.mem_ker.2 (by
          rw [← ReidemeisterI.πₓ_d' hk hd, LinearMap.mem_ker.1 z.2.1, map_zero]),
          hg.πₓ_mem p _ z.2.2⟩
      exact ⟨hx, he z hx⟩
    · obtain ⟨⟨z, hzc, hzp⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      obtain ⟨hmem, hcyc, hbd⟩ :=
        ReidemeisterI.exists_cycle_sub_boundary hk hd (LinearMap.mem_ker.1 hzc)
      obtain ⟨y, x, hyx⟩ := ReidemeisterI.exists_eq_κ₁_add_κₓ hmem
      refine ⟨⟨_, LinearMap.mem_ker.2 hcyc, hg.proj₁_mem _ hzp⟩, y, x, ?_, ?_⟩
      · rw [resolveIncl_eqRec_circleTensor, map_add]
        exact hyx
      · symm
        refine (Submodule.Quotient.eq _).2 ⟨_, hg.htpy_mem _ (?_ : z ∈ _), hbd⟩
        rw [sub_add_cancel]
        exact hzp
  obtain ⟨e, he, hrep⟩ := key
    (i + (Finset.univ.filter fun c : Fin D'.numCrossings => D'.sign o' c = -1).card)
    (j - (Finset.univ.filter fun c : Fin D'.numCrossings => D'.sign o' c = 1).card +
      2 * (Finset.univ.filter fun c : Fin D'.numCrossings => D'.sign o' c = -1).card)
    (i + (Finset.univ.filter fun c : Fin (D'.resolve a true).numCrossings =>
      (D'.resolve a true).sign o c = -1).card)
    (j - (Finset.univ.filter fun c : Fin (D'.resolve a true).numCrossings =>
      (D'.resolve a true).sign o c = 1).card +
      2 * (Finset.univ.filter fun c : Fin (D'.resolve a true).numCrossings =>
      (D'.resolve a true).sign o c = -1).card)
    (by rw [hn]) (by rw [hn, hp]; push_cast; ring)
  refine ⟨e, fun z y x hz => ?_, hrep⟩
  obtain ⟨hx, hx'⟩ := he z
  have hρ : kinkCoeff ℤ h true z.1 = x := by
    rw [hz, resolveIncl_eqRec_circleTensor, map_add]
    exact ReidemeisterI.πₓ_κ₁_add_κₓ hk y x
  exact ⟨hρ ▸ hx, hx'.trans (congrArg _ (Subtype.ext hρ))⟩

/-- Property. A positive curl at the last crossing has a map. -/
theorem exists_isPositiveCurlMap {A : Σ D : PD, D.Orientation} {D' : PD} {o' : D'.Orientation}
    {a : D'.Crossing} {o : (D'.resolve a true).Orientation}
    (hpos : IsCurlPosition D' o' a o) (h : D'.resolve a false = (D'.resolve a true).addLoop)
    (hmove : PD.IsTransverseReidemeisterMove ⟨D'.resolve a true, o⟩ ⟨D', o'⟩)
    {ρ : HomologyIso A ⟨D'.resolve a true, o⟩} (hρ : IsRelabellingMap ρ) :
    ∃ Φ, IsPositiveCurlMap (A := A) (B := ⟨D', o'⟩) Φ := by
  choose e he using fun i j : ℤ => exists_curl hpos h i j
  refine ⟨HomologyIso.trans ρ (HomologyIso.trans (Y := ⟨D', o'⟩) (fun i j => (e i j).symm)
      fun _ _ => LinearEquiv.refl ℤ _),
    D', o', a, o, h, fun i j => (e i j).symm, hmove, hpos, fun i j => ⟨fun c => ?_, ?_⟩,
    ρ, _, hρ, isRelabellingMap_refl _, rfl⟩
  · obtain ⟨z, y, x, hz, hc⟩ := (he i j).2 ((e i j).symm c)
    obtain ⟨hx, hx'⟩ := (he i j).1 z y x hz
    exact ⟨⟨x, hx⟩, z, ⟨y, hz⟩, by rw [← hx', hc, LinearEquiv.apply_symm_apply]⟩
  · rintro z z' ⟨y, hy⟩
    obtain ⟨_, hx⟩ := (he i j).1 z' y z.1 hy
    exact (LinearEquiv.symm_apply_eq _).2 hx.symm

/-- Value. A positive curl relates the oriented resolution with all labels `x` to the oriented
resolution with all labels `x`: on the chains it is `ρ₁` that carries the one cycle to the other. -/
theorem curlRelation_allX {D' : PD} {o' : D'.Orientation} {a : D'.Crossing}
    {o : (D'.resolve a true).Orientation} (hpos : IsCurlPosition D' o' a o)
    (h : D'.resolve a false = (D'.resolve a true).addLoop) :
    curlRelation a h
      (Pi.single ⟨(D'.resolve a true).seifertResolution o, fun _ => true⟩ 1)
      (Pi.single ⟨D'.seifertResolution o', fun _ => true⟩ 1) := by
  refine ⟨0, ?_⟩
  rw [TensorProduct.zero_tmul, zero_add]
  exact (single_allX_eq_resolveIncl_circleTensor ℤ h o' o hpos.2.2.2
    (PD.sign_eq_one_of_resolve_eq_addLoop h o')).symm

/-- Value. The map of a positive curl sends the class of the oriented resolution with all labels
`x` to that class. -/
theorem apply_allX_of_isInducedBy_curl {D' : PD} {o' : D'.Orientation} {a : D'.Crossing}
    {o : (D'.resolve a true).Orientation} {h : D'.resolve a false = (D'.resolve a true).addLoop}
    (hpos : IsCurlPosition D' o' a o) {μ : HomologyIso ⟨D'.resolve a true, o⟩ ⟨D', o'⟩}
    (hμ : IsInducedBy (fun _ => curlRelation a h) μ)
    {i j : ℤ} (z : shiftedCycles ℤ (D'.resolve a true) o i j)
    (hz : z.1 = Pi.single ⟨(D'.resolve a true).seifertResolution o, fun _ => true⟩ 1)
    (z' : shiftedCycles ℤ D' o' i j)
    (hz' : z'.1 = Pi.single ⟨D'.seifertResolution o', fun _ => true⟩ 1) :
    μ i j (cycleClass ℤ (D'.resolve a true) o i j z) = cycleClass ℤ D' o' i j z' := by
  refine (hμ i j).2 z z' ?_
  rw [hz, hz']
  exact curlRelation_allX hpos h

/-- The closure of `σ₁` on two strands without its crossing, a circle. -/
def kinkSmoothed : ((Braid.closureDiagram (n := 2) [(0, true)]).resolve
    (⟨0, by decide⟩ : Fin 1) true).Orientation where
  out d := downwards (d.1.val, d.2)
  out_edge := by unfold downwards; decide
  out_opp := by unfold downwards; decide
  loopDir _ := true

/-- Example. The positive stabilisation of the braid on one strand to `σ₁` on two strands has an
invariance map, a first move. -/
theorem exists_isTransverseInvarianceMap_stabilisation :
    ∃ Φ, IsTransverseInvarianceMap (n := 1) (m := 2) [] [(0, true)] Φ := by
  have hpos : IsCurlPosition (Braid.closureDiagram (n := 2) [(0, true)])
      (Braid.closureOrientation [(0, true)]) (⟨0, by decide⟩ : Fin 1) kinkSmoothed := by
    unfold IsCurlPosition
    refine ⟨by decide, by decide, by decide, by decide⟩
  have hiso : (Braid.closureDiagram (n := 1) []).IsIsoVia
      ((Braid.closureDiagram (n := 2) [(0, true)]).resolve (⟨0, by decide⟩ : Fin 1) true)
      (finCongr (by decide)) fun _ => 0 :=
    ⟨by decide, fun c => c.elim0, fun c => c.elim0⟩
  obtain ⟨ρ, hρ⟩ := exists_isRelabellingMap hiso (Braid.closureOrientation []) kinkSmoothed
    fun c => c.elim0
  obtain ⟨Φ, hΦ⟩ := exists_isPositiveCurlMap hpos
    (Braid.resolve_last_false (n := 1) [] (0 : Fin 1) rfl) (by decide +kernel) hρ
  exact ⟨_, .step (.refl _) (Or.inl (Or.inr (Or.inl hΦ)))⟩

/-- Example. Moving the first letter of `σ₁σ₁⁻¹` to the end has an invariance map, which exchanges
the numbers of the two crossings. -/
theorem exists_isTransverseInvarianceMap_conjugation :
    ∃ Φ, IsTransverseInvarianceMap (n := 2) (m := 2) [(0, true), (0, false)]
      [(0, false), (0, true)] Φ := by
  have hiso : (Braid.closureDiagram (n := 2) [(0, true), (0, false)]).IsIsoVia
      (Braid.closureDiagram (n := 2) [(0, false), (0, true)]) (Equiv.swap 0 1 : Fin 2 ≃ Fin 2)
      fun _ => 0 := by
    unfold PD.IsIsoVia
    decide
  obtain ⟨Φ, hΦ⟩ := exists_isRelabellingMap hiso (Braid.closureOrientation _)
    (Braid.closureOrientation _) (by decide)
  exact ⟨_, .step (.refl _) (Or.inl (Or.inl hΦ))⟩

/-- Property. A bigon between parallel strands has a map in every position. -/
theorem exists_bigonMap {D' : PD} {o' : D'.Orientation} {a b : D'.Dart}
    {a' : (D'.resolve b.1 true).Crossing} {o : ((D'.resolve b.1 true).resolve a' false).Orientation}
    (hpos : IsParallelBigonPosition D' o' a b a' o) :
    ∃ μ : HomologyIso ⟨(D'.resolve b.1 true).resolve a' false, o⟩ ⟨D', o'⟩,
      IsInducedBy (bigonRelation a b a') μ := by
  obtain ⟨hab, hba, hoa, hob, hb, ha, ha', ho, -⟩ := hpos
  choose e he using fun i j => exists_bigon_cycleEquiv ℤ hab hba hoa hob hb ha ha' ho i j
  refine ⟨e, fun i j => ⟨fun c => ?_, fun z z' hz => ?_⟩⟩
  · obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ c
    obtain ⟨h, -⟩ := he i j z
    exact ⟨z, ⟨_, h⟩, rfl, rfl⟩
  · obtain ⟨h, hx⟩ := he i j z
    exact hx.trans (congrArg _ (Subtype.ext hz.symm))

/-- Property. A free cancellation at the end of a word is one transverse move. -/
theorem exists_stepMap_pair (v : List (Fin (n - 1) × Bool)) (l : Fin (n - 1)) :
    ∃ Φ : HomologyIso ⟨Braid.closureDiagram v, Braid.closureOrientation v⟩
      ⟨Braid.closureDiagram (v ++ [(l, true), (l, !true)]), Braid.closureOrientation _⟩,
      IsTransverseStepMap Φ := by
  have h0 : (Braid.pairDiagram v l true).numCrossings = v.length + 2 := by
    show (v ++ [(l, true), (l, !true)]).length = _
    simp
  set a' : ((Braid.pairDiagram v l true).resolve (Braid.pairNeg v l true) true).Crossing :=
    ⟨0, by show 0 < (Braid.pairDiagram v l true).numCrossings - 1; omega⟩
  have hres := Braid.resolve_resolve_pairDiagram v l true a' rfl
  have key : ∀ P, P = Braid.closureDiagram v → ∃ o : P.Orientation,
      (∀ c r, o.out (c, r) = decide (r = 0 ∨ r = 3)) ∧
      (⟨Braid.closureDiagram v, Braid.closureOrientation v⟩ : Σ D : PD, D.Orientation) = ⟨P, o⟩ ∧
        ∃ ρ, IsRelabellingMap (X := ⟨_, Braid.closureOrientation v⟩) (Y := ⟨P, o⟩) ρ := by
    rintro _ rfl
    exact ⟨Braid.closureOrientation v, fun _ _ => rfl, rfl, _, isRelabellingMap_refl _⟩
  obtain ⟨o, ho, heq, ρ, hρ⟩ := key _ hres
  have hren := ((Braid.closureDiagram (v ++ [(l, true), (l, !true)])).isIsoVia_renumber
    (Braid.pairShift v l true)).symm
  obtain ⟨ρ', hρ'⟩ := exists_isRelabellingMap hren (Braid.pairOrientation v l true)
    (Braid.closureOrientation (v ++ [(l, true), (l, !true)])) fun c r => by
      show decide (r + -0 = 0 ∨ r + -0 = 3) = decide (r = 0 ∨ r = 3)
      rw [neg_zero, add_zero]
  have hpos : IsParallelBigonPosition (Braid.pairDiagram v l true) (Braid.pairOrientation v l true)
      (Braid.pairOver v l true) (Braid.pairUnder v l true) a' o := by
    refine ⟨Braid.edge_pairOver v l true, Braid.edge_pairUnder v l true,
      Braid.isOver_pairOver v l true, Braid.isOver_pairUnder v l true, Braid.pairNeg_val v l true,
      Braid.pairPos_val v l true, rfl, fun c c' r _ => ho c r, ?_⟩
    show decide ((3 : ZMod 4) = 0 ∨ (3 : ZMod 4) = 3) ≠ decide ((1 : ZMod 4) = 0 ∨ (1 : ZMod 4) = 3)
    decide
  obtain ⟨μ, hμ⟩ := exists_bigonMap hpos
  exact ⟨ρ.trans (μ.trans ρ'), .inr (.inr (.inl ⟨Braid.pairDiagram v l true,
    Braid.pairOrientation v l true, Braid.pairOver v l true, Braid.pairUnder v l true, a', o, μ,
    ⟨.inr (.inl (true, true)), rfl, heq ▸ Braid.isOrientedReidemeisterMove_pairDiagram v l true⟩,
    hpos, hμ, ρ, ρ', hρ, hρ', rfl⟩))⟩

/-- Example. Inserting `σ₁σ₁⁻¹` into the trivial braid on two strands has an invariance map, a
second move: the number of negative crossings grows by one. -/
theorem exists_isTransverseInvarianceMap_pair :
    ∃ Φ, IsTransverseInvarianceMap (n := 2) (m := 2) [] [(0, true), (0, false)] Φ := by
  obtain ⟨Φ, hΦ⟩ := exists_stepMap_pair (n := 2) [] 0
  exact ⟨_, .step (.refl _) (Or.inl hΦ)⟩

/-- Non-example. Minus the identity is the map of no relabelling of the circle without crossings:
it sends the class of the circle labelled `x`, which is not zero, to its negative. -/
theorem not_isRelabellingMap_neg :
    ¬ IsRelabellingMap (X := ⟨Braid.closureDiagram (n := 1) [], Braid.closureOrientation []⟩)
      (Y := ⟨Braid.closureDiagram (n := 1) [], Braid.closureOrientation []⟩)
      fun _ _ => LinearEquiv.neg ℤ := by
  rintro ⟨f, r, σ, -, -, -, hI⟩
  set z : shiftedCycles ℤ (Braid.closureDiagram (n := 1) []) (Braid.closureOrientation []) 0 _ :=
    ⟨_, single_allX_mem_shiftedCycles ℤ _⟩ with hz
  have h := (hI 0 _).2 z z fun S S' h1 _ h3 => by
    obtain rfl : S' = S := ext_of_labelAt (fun c => c.elim0) (fun c => c.elim0) fun l => by
      have hσ : σ l = l := Subsingleton.elim (α := Fin 1) (σ l) l
      simpa [hσ] using h3 l
    rw [show f = Equiv.refl _ from Equiv.ext fun c => c.elim0, CubeRelabel.reorderSign_refl,
      one_mul]
  rw [LinearEquiv.neg_apply, neg_eq_iff_add_eq_zero, ← map_add] at h
  obtain ⟨v, hv, hvz⟩ := (Submodule.Quotient.mk_eq_zero _).1 h
  have h0 : v = 0 := funext fun S => by
    by_contra hS
    have h1 := (hv S hS).1
    have h2 : 0 ≤ S.height := by simp [EnhancedState.height]
    rw [Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun c => c.elim0)] at h1
    omega
  rw [h0, map_zero] at hvz
  have := congrFun hvz ⟨(Braid.closureDiagram (n := 1) []).seifertResolution
    (Braid.closureOrientation []), fun _ => true⟩
  simp [hz] at this

/-- Non-example. The crossing of the negative stabilisation to `σ₁⁻¹` has no circle in its
`0`-smoothing, so it is the curl of no positive first move. -/
theorem resolve_false_ne_addLoop_negativeKink :
    (Braid.closureDiagram (n := 2) [(0, false)]).resolve (⟨0, by decide⟩ : Fin 1) false ≠
      ((Braid.closureDiagram (n := 2) [(0, false)]).resolve
        (⟨0, by decide⟩ : Fin 1) true).addLoop := fun h =>
  absurd (PD.sign_eq_one_of_resolve_eq_addLoop h (Braid.closureOrientation [(0, false)]))
    (by decide)

/-- Non-example. No invariance map of transverse moves joins the trivial braid on one strand to
its negative stabilisation `σ₁⁻¹` on two strands, although both closures are unknots. -/
theorem not_isTransverseInvarianceMap_negativeStabilisation
    (Φ : ∀ i j : ℤ, homology ℤ (Braid.closureDiagram (n := 1) []) (Braid.closureOrientation _) i j
      ≃ₗ[ℤ] homology ℤ (Braid.closureDiagram (n := 2) [(0, false)])
        (Braid.closureOrientation _) i j) :
    ¬ IsTransverseInvarianceMap (n := 1) [] (m := 2) [(0, false)] Φ := fun h => by
  have h' := writhe_sub_eq_of_invarianceMap h
  revert h'
  decide

/-- Non-example. No map is an invariance map from the braid on one strand to its negative
stabilisation `σ₁⁻¹`: along transverse moves the writhe less the number of strands stays. -/
theorem not_isTransverseInvarianceMap_negative_stabilisation
    (Φ : ∀ i j : ℤ, homology ℤ (Braid.closureDiagram (n := 1) []) (Braid.closureOrientation [])
      i j ≃ₗ[ℤ] homology ℤ (Braid.closureDiagram (n := 2) [(0, false)])
        (Braid.closureOrientation [(0, false)]) i j) :
    ¬ IsTransverseInvarianceMap (n := 1) (m := 2) [] [(0, false)] Φ := fun h =>
  absurd (writhe_sub_eq_of_invarianceMap h) (by decide)

/-- Value. The map of a second move, in either version, sends the class of the oriented
resolution with all labels `x` to plus or minus that class, here in degree `0` to that class. -/
theorem apply_allX_of_isInducedBy_bigon {D' : PD} {o' : D'.Orientation} {a b : D'.Dart}
    {a' : (D'.resolve b.1 true).Crossing} {o : ((D'.resolve b.1 true).resolve a' false).Orientation}
    (hpos : IsParallelBigonPosition D' o' a b a' o)
    {μ : HomologyIso ⟨(D'.resolve b.1 true).resolve a' false, o⟩ ⟨D', o'⟩}
    (hμ : IsInducedBy (bigonRelation a b a') μ)
    {j : ℤ} (z : shiftedCycles ℤ ((D'.resolve b.1 true).resolve a' false) o 0 j)
    (hz : z.1 = Pi.single
      ⟨((D'.resolve b.1 true).resolve a' false).seifertResolution o, fun _ => true⟩ 1)
    (z' : shiftedCycles ℤ D' o' 0 j)
    (hz' : z'.1 = Pi.single ⟨D'.seifertResolution o', fun _ => true⟩ 1) :
    μ 0 j (cycleClass ℤ ((D'.resolve b.1 true).resolve a' false) o 0 j z) =
      cycleClass ℤ D' o' 0 j z' := by
  refine (hμ 0 j).2 z z' ?_
  obtain ⟨hab, hba, hoa, hob, hb, ha, ha', ho, hpar⟩ := hpos
  obtain ⟨hsb, hsa⟩ := PD.sign_of_parallel_bigon o' hab hba hoa hob hpar
  rw [hz, hz', bigonRelation, Int.negOnePow_zero, Units.val_one, one_smul]
  exact (reidemeisterII_image_allX ℤ D'.isPlanar b.1 a.1 hb ha a' ha' o' o ho hsb hsa _).symm

/-- Property. `ρ₂` sends cycles to cycles, with the shifts of the two diagrams: the correction
`ι (d_a z)` makes up for the component of the differential at `a`. -/
theorem bigonRelation_cycle {D' : PD} {o' : D'.Orientation} {a b : D'.Dart}
    {a' : (D'.resolve b.1 true).Crossing} {o : ((D'.resolve b.1 true).resolve a' false).Orientation}
    (hpos : IsParallelBigonPosition D' o' a b a' o) {i j : ℤ}
    (z : shiftedCycles ℤ ((D'.resolve b.1 true).resolve a' false) o i j)
    {z' : EnhancedState D' → ℤ} (hz' : bigonRelation a b a' i z.1 z') :
    z' ∈ shiftedCycles ℤ D' o' i j := by
  obtain ⟨hab, hba, hoa, hob, hb, ha, ha', ho, -⟩ := hpos
  obtain ⟨e, he⟩ := exists_bigon_cycleEquiv ℤ hab hba hoa hob hb ha ha' ho i j
  obtain ⟨h, -⟩ := he z
  exact hz'.symm ▸ h

/-- Property. `ρ₂` carries the sign of the homological degree: in the next degree a chain goes to
the negative of its image. -/
theorem bigonRelation_succ {D' : PD} (a b : D'.Dart) (a' : (D'.resolve b.1 true).Crossing) (i : ℤ)
    (z : EnhancedState ((D'.resolve b.1 true).resolve a' false) → ℤ)
    (z' : EnhancedState D' → ℤ) :
    bigonRelation a b a' (i + 1) z z' ↔ bigonRelation a b a' i z (-z') := by
  simp only [bigonRelation, Int.negOnePow_succ, Units.val_neg, neg_smul]
  rw [neg_eq_iff_eq_neg]

/-- Property. The corners opposite to those of a triangle are, in the same order, the corners of
the triangle after the third move: there `β'` splits off its circle. -/
theorem edge_rot_oppositeCorner {D D' : PD} {x y z : D.Dart} {f : D.Crossing ≃ D'.Crossing}
    {r : D.Crossing → ZMod 4} {Ψ : D.Dart → D'.Dart} (h : D.IsOmega3At D' x y z f r Ψ) :
    D'.edge (D'.rot (oppositeCorner f r x)) = oppositeCorner f r y := by
  obtain ⟨hxy, hyz, hxz, h1, -, -, -, -, hΨ, hedge, -⟩ := h
  have hu : Ψ y = D'.rot (oppositeCorner f r x) := by
    rw [hΨ, PD.trianglePerm_snd hxy hyz hxz]
    refine Prod.ext rfl ?_
    show x.2 + 1 + 2 + r x.1 = x.2 + 2 + r x.1 + 1
    ring
  have hv : Ψ (D.rot x) = oppositeCorner f r y := by
    rw [hΨ, PD.trianglePerm_rot_fst hxy hyz hxz]
    rfl
  have h1' : D.edge y = D.rot x := by rw [← h1, D.edge_edge]
  rw [← hu, hedge, h1', hv]

/-- Value. The relation of a triangle leaves the part with the smoothing `1` at the last crossing
to the isotopy alone, so with the identification the identity such a chain is related to
itself. -/
theorem triangleRelation_smoothedLast (D : PD) (a c : D.Crossing) (x y z : D.Dart)
    (r : D.Crossing → ZMod 4) (b₁ : (D.resolve c false).Crossing)
    (a₂ : ((D.resolve c false).resolve b₁ false).Crossing)
    {w : EnhancedState D → ℤ} (hw : w ∈ LinearMap.range (resolveIncl ℤ D c true)) :
    triangleRelation D D a a c x y z (Equiv.refl _) r id b₁ a₂ w w :=
  ⟨LinearMap.id, 0, w, isTriangleIdentification_refl D a c x y z, zero_mem _, hw, by simp,
    by simp⟩

/-- The word `σ₁σ₂σ₁⁻¹` on three strands. -/
abbrev relationLeft : List (Fin (3 - 1) × Bool) := [(0, true), (1, true), (0, false)]

/-- The word `σ₂⁻¹σ₁σ₂`, which is the same braid as `σ₁σ₂σ₁⁻¹`. -/
abbrev relationRight : List (Fin (3 - 1) × Bool) := [(1, false), (0, true), (1, true)]

/-- Example. The clause of the third move is satisfiable: the closures of `σ₁σ₂σ₁⁻¹` and
`σ₂⁻¹σ₁σ₂` are joined by a triangle map, and so by an invariance map. -/
theorem exists_isTriangleMap_braidRelation :
    ∃ Φ : HomologyIso ⟨Braid.closureDiagram relationLeft, Braid.closureOrientation relationLeft⟩
        ⟨Braid.closureDiagram relationRight, Braid.closureOrientation relationRight⟩,
      IsTriangleMap Φ ∧ IsTransverseInvarianceMap relationLeft relationRight Φ := by
  obtain ⟨Φ, hΦ⟩ := exists_isTriangleMap_relation (n := 3) [] 0 1 rfl
  exact ⟨Φ, hΦ, .step (.refl _) (Or.inl (Or.inr (Or.inr (Or.inr hΦ))))⟩

/-- Property. The main property of the passage: an invariance map from `w` to `w'` sends
`ψ(w)` to `ψ(w')` or to `-ψ(w')`. -/
theorem apply_plamenevskayaChain_eq_or_neg {Φ} (hΦ : IsTransverseInvarianceMap w w' Φ) {j : ℤ}
    (h : plamenevskayaChain ℤ w ∈
      shiftedCycles ℤ (Braid.closureDiagram w) (Braid.closureOrientation w) 0 j)
    (h' : plamenevskayaChain ℤ w' ∈
      shiftedCycles ℤ (Braid.closureDiagram w') (Braid.closureOrientation w') 0 j) :
    let ψ := cycleClass ℤ (Braid.closureDiagram w) (Braid.closureOrientation w) 0 j ⟨_, h⟩
    let ψ' := cycleClass ℤ (Braid.closureDiagram w') (Braid.closureOrientation w') 0 j ⟨_, h'⟩
    Φ 0 j ψ = ψ' ∨ Φ 0 j ψ = -ψ' :=
  hΦ.apply_plamenevskayaChain h h'

end KhovanovB.TransverseInvarianceSanity
