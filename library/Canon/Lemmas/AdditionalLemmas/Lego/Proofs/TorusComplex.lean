/-
The complex of moves of the torus with one hole is simply connected.
-/
import Canon.Lemmas.BordismPresentation.Markings.SmallSurfaces
import Canon.Lemmas.AdditionalLemmas.Lego.CubeLabels
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.Edges
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.FlatLabels
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.TorusMirror
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.TorusMoves
import Canon.Lemmas.AdditionalLemmas.Lego.TorusWords

/-!
# The complex of moves of the torus with one hole

The classes of the standard markings are the mapping classes, and the moves multiply them from the
right by few elements.  The relators express all moves by the left-handed twist about the curve and
the S-move, which generate the group with one more relator.

## Main results

* `AdditionalLemmas.Lego.IsFlat.eq_one`: flat labels which are trivial on these two moves are trivial.
* `AdditionalLemmas.Lego.isSimplyConnectedWith_eSurface`: the complex of the torus with one hole.
* `AdditionalLemmas.Lego.isSimplyConnectedType_torus`: the same for every surface of type `(1, 1)`.
-/

open scoped Manifold ContDiff
open Set Surface Surface.Planar
open BordismPresentation BordismPresentation.Markings BordismPresentation.OneHoledTorus
open Published3 (torusTwistA torusTwistB)

noncomputable section

namespace AdditionalLemmas.Lego

section Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {X : ESurface I S} {G : Type*} [Group G] {θ : StandardMarkingClass X → StandardMarkingClass X → G}

/-- A move backwards. -/
theorem Letter.Leads.symm {m : MoveKind} {x y : StandardMarkingClass X}
    (h : (Letter.fwd m).Leads x y) : (Letter.bwd m).Leads y x := by
  obtain ⟨M, N, hM, hN, h⟩ := h
  exact ⟨N, M, hN, hM, h⟩

/-- Flat labels may be changed by a function. -/
theorem IsFlat.gauge (hθ : IsFlat θ) (F : StandardMarkingClass X → G) :
    IsFlat fun x y => F x * θ x y * (F y)⁻¹ := by
  refine ⟨fun a => by simp [hθ.self], fun a b => ?_, fun {a L} p hp hL => ?_⟩
  · rw [← hθ.inv_eq a b]
    group
  · have key {a b : StandardMarkingClass X} {L : List (StandardMarkingClass X)}
        {p : (Surface.legoGraph X).Walk a b} (hL : RunsThrough L p) :
        (L.zipWith (fun x y => F x * θ x y * (F y)⁻¹) L.tail).prod =
          F a * (L.zipWith θ L.tail).prod * (F b)⁻¹ := by
      induction hL with
      | nil a => simp
      | cons hp hq ih =>
        simp only [List.tail_cons, List.zipWith_cons_cons, List.prod_cons] at ih ⊢
        rw [ih]
        group
    rw [key hL, hθ.cell p hp hL, mul_one, mul_inv_cancel]

/-- The labels of the sides of a triangle. -/
theorem IsFlat.eq_mul (hθ : IsFlat θ) {a b c : StandardMarkingClass X}
    (h : θ a b * θ b c * θ c a = 1) : θ a c = θ a b * θ b c := by
  rw [← hθ.inv_eq, eq_inv_of_mul_eq_one_left h]

/-- The constant labels are flat. -/
theorem isFlat_one : IsFlat fun _ _ : StandardMarkingClass X => (1 : G) :=
  ⟨fun _ => rfl, fun _ _ => mul_one 1, fun _ _ _ => List.prod_eq_one fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact List.getElem_zipWith⟩

end Gauge

variable {a b g h k t : homeoGroup eSurface.orientation (∅ : Set Body)} {M N : Marking eSurface}

/-- Markings with the same curve and point agree outside its pair of pants. -/
theorem agreeOutside_of_curves_eq (hM : M.curves = (imageMarking g marking).curves)
    (hN : N.curves = (imageMarking g marking).curves) (hp : M.points = N.points) :
    Marking.AgreeOutside ((g : Body ≃ₜ Body) '' (chart '' openHoledDisc 2 pantsHoles)) M N := by
  have hcut := isCutComponent_image g isCutComponent_chart
  have hreg : (g : Body ≃ₜ Body) '' (chart '' openHoledDisc 2 pantsHoles) =
      ((𝓡∂ 2).boundary Body ∪ ⋃₀ (imageMarking g marking).curves)ᶜ := by
    rw [image_chart_open]
    exact image_compl_cut g _
  have hs {N : Marking eSurface} (hN : N.curves = (imageMarking g marking).curves) :
      N.seams \ seamsIn N.seams ((g : Body ≃ₜ Body) '' (chart '' openHoledDisc 2 pantsHoles)) = ∅ :=
    sdiff_eq_empty.2 fun A hA => ⟨hA, by
      obtain ⟨q, hqA, hq⟩ := N.seam_meets A hA
      exact ⟨q, hqA, by rwa [hreg, ← hN]⟩⟩
  exact ⟨⟨_, hM.ge, hcut⟩, ⟨_, hN.ge, hcut⟩, by rw [hM, hN], by rw [hp], (hs hM).trans (hs hN).symm⟩

/-- The image of the standard marking of the torus with one hole under a homeomorphism. -/
def torusMarking (h : homeoGroup eSurface.orientation (∅ : Set Body)) : StandardMarking eSurface :=
  ⟨imageMarking h marking, isStandard_imageMarking h isStandard_marking⟩

/-- Images have the same class if the homeomorphisms act alike on the fundamental group. -/
theorem cls_torusMarking_eq_iff :
    cls (torusMarking h) = cls (torusMarking k) ↔ loopAction h = loopAction k :=
  Subtype.ext_iff.trans toClass_imageMarking_eq_iff

/-- All standard markings are images of the standard one. -/
theorem exists_torusMarking (M : StandardMarking eSurface) : ∃ h, M = torusMarking h := by
  obtain ⟨h, hh⟩ := exists_eq_imageMarking M.2
  exact ⟨h, Subtype.ext hh⟩

/-- All classes are those of images of the standard marking. -/
theorem exists_cls_torusMarking (x : StandardMarkingClass eSurface) :
    ∃ h, cls (torusMarking h) = x := by
  obtain ⟨M, hM, hs⟩ := x.2
  obtain ⟨h, rfl⟩ := exists_eq_imageMarking hs
  exact ⟨h, Subtype.ext hM⟩

/-- The twist about the curve multiplies from the right. -/
theorem leads_twist (ha : IsLeftDehnTwist eSurface.orientation curve (HomeoMod.mk a))
    (e : loopAction k = loopAction (h * a)) :
    (Letter.fwd .twist).Leads (cls (torusMarking h)) (cls (torusMarking k)) :=
  ⟨_, _, rfl, toClass_imageMarking_eq_iff.2 e.symm, isTwistMove ha⟩

/-- The S-move multiplies from the right. -/
theorem leads_sMove (ha : IsLeftDehnTwist eSurface.orientation curve (HomeoMod.mk a))
    (hb : IsLeftDehnTwist eSurface.orientation seam (HomeoMod.mk b))
    (e : loopAction k = loopAction (h * (a * b * a)⁻¹)) :
    (Letter.fwd .sMove).Leads (cls (torusMarking h)) (cls (torusMarking k)) :=
  ⟨_, _, rfl, toClass_imageMarking_eq_iff.2 e.symm, isSMove ha hb⟩

/-- A braiding move undoes two S-moves. -/
theorem leads_braiding (ha : IsLeftDehnTwist eSurface.orientation curve (HomeoMod.mk a))
    (hb : IsLeftDehnTwist eSurface.orientation seam (HomeoMod.mk b))
    (e : loopAction h = loopAction (k * (a * b * a) ^ 2)) :
    (Letter.fwd .braiding).Leads (cls (torusMarking h)) (cls (torusMarking k)) := by
  obtain ⟨u, hu, hu'⟩ := exists_sideBraiding (g := k) ha hb
  exact ⟨_, _, toClass_imageMarking_eq_iff.2 (by rw [e, map_mul, map_mul, hu']), rfl, hu⟩

section Labels

variable {G : Type*} [Group G]
  {θ : StandardMarkingClass eSurface → StandardMarkingClass eSurface → G}

/-- The labels along a relator of the torus with one hole cancel. -/
theorem IsFlat.torus (hθ : IsFlat θ) {w : List Letter} (hw : IsRelator 1 1 w)
    {M : StandardMarking eSurface} {L : List (StandardMarking eSurface)}
    (hs : Spells w ((M :: L).map cls))
    (he : ((M :: L).map cls).getLast (by simp) = cls M) :
    (((M :: L).map cls).zipWith θ (L.map cls)).prod = 1 :=
  hθ.relator (isOfType_body.interior (𝓡∂ 2) (by simp)) hw (fun M' _ N _ =>
    agreeOutside_interior (isConnected_interior eSurface isOfType_body) _ _) hs he

/-- The label of two S-moves. -/
theorem label_square (hθ : IsFlat θ)
    (ha : IsLeftDehnTwist eSurface.orientation curve (HomeoMod.mk a))
    (hb : IsLeftDehnTwist eSurface.orientation seam (HomeoMod.mk b))
    (hk : loopAction k = loopAction (h * (a * b * a)⁻¹))
    (ht : loopAction t = loopAction (k * (a * b * a)⁻¹)) :
    θ (cls (torusMarking h)) (cls (torusMarking t)) =
      θ (cls (torusMarking h)) (cls (torusMarking k)) *
        θ (cls (torusMarking k)) (cls (torusMarking t)) := by
  have h := hθ.torus .torus_square (M := torusMarking h)
    (L := [torusMarking k, torusMarking t, torusMarking h])
    ⟨leads_sMove ha hb hk, leads_sMove ha hb ht, (leads_braiding ha hb (by
      simp only [map_mul, map_inv, map_pow] at hk ht ⊢
      rw [ht, hk, sq]
      group)).symm, trivial⟩ rfl
  exact hθ.eq_mul (by simpa [mul_assoc] using h)

/-- The label of two braiding moves which a twist undoes. -/
theorem label_pants (hθ : IsFlat θ) {A B C : StandardMarking eSurface}
    (h1 : A.1.IsBraidingMove B.1) (h2 : B.1.IsBraidingMove C.1)
    (h3 : (Letter.fwd .twist).Leads (cls C) (cls A)) :
    θ (cls A) (cls C) = θ (cls A) (cls B) * θ (cls B) (cls C) := by
  obtain ⟨g, rfl⟩ := exists_torusMarking C
  obtain ⟨-, -, hc, hp, -⟩ := id h1
  obtain ⟨-, -, hc', hp', -⟩ := id h2
  have hU : IsOfType ↥((g : Body ≃ₜ Body) '' (chart '' openHoledDisc 2 pantsHoles)) 0 0 3 := by
    refine isOfType_image _ ?_
    have h := FurtherTheory.Marking.isOfType_image (by norm_num) (fun z hz => ?_) ?_
      isPieceChart_chart
    · rwa [show pantsHoles.card = 2 from Finset.card_pair (by norm_num)] at h
    · simp only [pantsHoles, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> norm_num
    · intro z hz w hw hzw
      simp only [pantsHoles, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
        mem_singleton_iff] at hz hw
      rcases hz with rfl | rfl <;> rcases hw with rfl | rfl <;>
        simp [dist_eq_norm] at hzw ⊢ <;> norm_num
  have key : ∀ M ∈ [A, B, torusMarking g, A], M.1.curves = (imageMarking g marking).curves ∧
      M.1.points = (imageMarking g marking).points := fun M hM => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
    rcases hM with rfl | rfl | rfl | rfl
    exacts [⟨hc.trans hc', hp.trans hp'⟩, ⟨hc', hp'⟩, ⟨rfl, rfl⟩, ⟨hc.trans hc', hp.trans hp'⟩]
  have h := hθ.relator hU .pants (M := A) (L := [B, torusMarking g, A]) (fun M hM N hN =>
    agreeOutside_of_curves_eq (key M hM).1 (key N hN).1 ((key M hM).2.trans (key N hN).2.symm))
    ⟨⟨_, _, rfl, rfl, h1⟩, ⟨_, _, rfl, rfl, h2⟩, h3, trivial⟩ rfl
  exact hθ.eq_mul (by simpa [mul_assoc] using h)

/-- The square of the product of three twists commutes with the twists. -/
theorem loopAction_sq_comm (ha : IsLeftDehnTwist eSurface.orientation curve (HomeoMod.mk a))
    (hb : IsLeftDehnTwist eSurface.orientation seam (HomeoMod.mk b)) :
    loopAction a * loopAction ((a * b * a) ^ 2) = loopAction ((a * b * a) ^ 2) * loopAction a := by
  obtain ⟨s1, s2⟩ := loopAction_sq ha hb
  obtain ⟨a1, a2⟩ := loopAction_curve ha
  rw [← map_mul, ← map_mul]
  refine loopAction_ext ?_ ?_
  · rw [map_mul, map_mul, MulAut.mul_apply, MulAut.mul_apply, s2, a1, s2, map_mul, map_mul, map_inv,
      map_inv, a1, a2]
    group
  · rw [map_mul, map_mul, MulAut.mul_apply, MulAut.mul_apply, s1, a2]
    simp only [map_mul, map_inv, a1, a2, s1, s2]
    group

/-- **Flat labels are trivial** if they are on the twists about the curve and the S-moves. -/
theorem IsFlat.eq_one (hθ : IsFlat θ)
    (ha : IsLeftDehnTwist eSurface.orientation curve (HomeoMod.mk a))
    (hb : IsLeftDehnTwist eSurface.orientation seam (HomeoMod.mk b))
    (hT : ∀ p q, loopAction q = loopAction (p * a) →
      θ (cls (torusMarking p)) (cls (torusMarking q)) = 1)
    (hS : ∀ p q, loopAction q = loopAction (p * (a * b * a)⁻¹) →
      θ (cls (torusMarking p)) (cls (torusMarking q)) = 1)
    {x y : StandardMarkingClass eSurface} (h : (Surface.legoGraph eSurface).Adj x y) :
    θ x y = 1 := by
  have hsymm {x y} (h : θ x y = 1) : θ y x = 1 := by rw [← hθ.inv_eq, h, inv_one]
  have hB (p q) (e : loopAction p = loopAction (q * (a * b * a) ^ 2)) :
      θ (cls (torusMarking p)) (cls (torusMarking q)) = 1 := by
    have e' : loopAction q = loopAction (p * (a * b * a)⁻¹ * (a * b * a)⁻¹) := by
      simp only [map_mul, map_inv, map_pow] at e ⊢
      rw [e, sq]
      group
    rw [label_square hθ ha hb rfl e', hS _ _ rfl, hS _ _ e', mul_one]
  have hB' {p k} (e : loopAction k = loopAction ((a * b * a) ^ 2)) :
      θ (cls (torusMarking (p * k))) (cls (torusMarking p)) = 1 :=
    hB _ _ (by rw [map_mul, e, ← map_mul])
  have hcls {p q : homeoGroup eSurface.orientation (∅ : Set Body)}
      (e : imageMarking p marking = imageMarking q marking) : loopAction p = loopAction q :=
    toClass_imageMarking_eq_iff.1 (congrArg Marking.toClass e)
  have key {m : MoveKind} {x y : StandardMarkingClass eSurface} (h : (Letter.fwd m).Leads x y) :
      θ x y = 1 := by
    obtain ⟨M, N, hM, hN, h⟩ := h
    obtain ⟨p, rfl⟩ := exists_eq_imageMarking (isStandard_of_toClass_eq hM)
    obtain ⟨q, rfl⟩ := exists_eq_imageMarking (isStandard_of_toClass_eq hN)
    obtain rfl : cls (torusMarking p) = x := Subtype.ext hM
    obtain rfl : cls (torusMarking q) = y := Subtype.ext hN
    cases m with
    | twist =>
      obtain ⟨k, hk, hk' | hk'⟩ := exists_of_isTwistMove ha hb h
      · exact hT _ _ (by rw [hcls hk, map_mul, map_mul, hk'])
      · obtain ⟨k₁, b₁, e₁⟩ := exists_sideBraiding (g := p) ha hb
        obtain ⟨k₂, b₂, e₂⟩ := exists_sideBraiding (g := p * k₁) ha hb
        have e : loopAction (p * k₁ * k₂) = loopAction q := by
          rw [hcls hk, map_mul, map_mul, map_mul, hk', e₁, e₂, mul_assoc, ← map_mul, ← pow_add]
        have h' := label_pants hθ (A := torusMarking (p * k₁ * k₂)) (B := torusMarking (p * k₁))
          (C := torusMarking p) b₂ b₁ ⟨_, _, rfl, toClass_imageMarking_eq_iff.2 e.symm, h⟩
        rw [hB' e₂, hB' e₁, cls_torusMarking_eq_iff.2 e, mul_one] at h'
        exact hsymm h'
    | braiding =>
      obtain ⟨k, hk, hk' | hk'⟩ := exists_of_isBraidingMove ha hb h
      · exact hB _ _ (by rw [hcls hk, map_mul, map_mul, hk'])
      · obtain ⟨k₁, b₁, e₁⟩ := exists_sideBraiding (g := p) ha hb
        have e : loopAction (p * k₁) = loopAction (q * a) := by
          rw [map_mul, hcls hk, map_mul, hk', e₁, map_mul, map_inv, map_mul, mul_assoc, mul_assoc,
            loopAction_sq_comm ha hb, inv_mul_cancel_left]
        have h' := label_pants hθ (A := torusMarking (p * k₁)) (B := torusMarking p)
          (C := torusMarking q) b₁ h (leads_twist ha e)
        rwa [hsymm (hT _ _ e), hB' e₁, one_mul, eq_comm] at h'
    | fusion => exact absurd h not_isFusionMove
    | sMove =>
      obtain ⟨k, hk, hk'⟩ := exists_of_isSMove ha hb h
      exact hS _ _ (by rw [hcls hk, map_mul, map_mul, hk'])
  obtain ⟨l, M, N, hM, hN, hl⟩ := exists_leads_of_adj h
  cases l with
  | fwd m => exact key (m := m) ⟨M, N, hM, hN, hl⟩
  | bwd m => exact hsymm (key (m := m) ⟨N, M, hN, hM, hl⟩)

end Labels

/-- The twist about the curve and the S-move generate the mapping classes. -/
theorem exists_word (ha : IsLeftDehnTwist eSurface.orientation curve (HomeoMod.mk a))
    (hb : IsLeftDehnTwist eSurface.orientation seam (HomeoMod.mk b)) {A : Type*} [Group A]
    {Λ : homeoGroup eSurface.orientation (∅ : Set Body) →* A}
    (hΛ : ∀ h k, Λ h = Λ k ↔ loopAction h = loopAction k)
    (h : homeoGroup eSurface.orientation (∅ : Set Body)) :
    ∃ w : FreeGroup (Fin 2), FreeGroup.lift ![Λ a, Λ (a * b * a)⁻¹] w = Λ h := by
  classical
  let W := (FreeGroup.lift ![Λ a, Λ (a * b * a)⁻¹]).range
  choose c hc using exists_cls_torusMarking
  -- the classes which are reached by words have the value `1`, the others `-1`
  let F : StandardMarkingClass eSurface → ℤˣ := fun x => if Λ (c x) ∈ W then 1 else -1
  have hF (h) : F (cls (torusMarking h)) = if Λ h ∈ W then 1 else -1 := by
    rw [← (hΛ _ _).2 (cls_torusMarking_eq_iff.1 (hc (cls (torusMarking h))))]
  have hadj {x y} (h : (Surface.legoGraph eSurface).Adj x y) : F x = F y := by
    have hW {g} (hg : Λ g ∈ W) (p q) (e : loopAction q = loopAction (p * g)) :
        F (cls (torusMarking p)) * 1 * (F (cls (torusMarking q)))⁻¹ = 1 := by
      rw [mul_one, mul_inv_eq_one, hF, hF, (hΛ _ _).2 e, map_mul,
        Subgroup.mul_mem_cancel_right _ hg]
    have h' := (isFlat_one.gauge F).eq_one ha hb (hW ⟨.of 0, by simp⟩) (hW ⟨.of 1, by simp⟩) h
    rwa [mul_one, mul_inv_eq_one] at h'
  have hw {x y} (w : (Surface.legoGraph eSurface).Walk x y) : F x = F y := by
    induction w with
    | nil => rfl
    | cons h _ ih => exact (hadj h).trans ih
  obtain ⟨w⟩ := (connected_legoGraph eSurface isOfType_body (by norm_num)).preconnected
    (cls (torusMarking 1)) (cls (torusMarking h))
  have e := hw w
  rw [hF, hF, map_one, if_pos (one_mem _)] at e
  change Λ h ∈ W
  by_contra hn
  rw [if_neg hn] at e
  exact absurd e (by decide)

/-- **The torus with one hole** has a simply connected complex of moves. -/
theorem isSimplyConnectedWith_eSurface :
    (Surface.legoGraph eSurface).IsSimplyConnectedWith (relatorCells eSurface) := by
  obtain ⟨a, b, ha, hb⟩ : ∃ a b : homeoGroup eSurface.orientation (∅ : Set Body),
      IsLeftDehnTwist eSurface.orientation curve (HomeoMod.mk a) ∧
        IsLeftDehnTwist eSurface.orientation seam (HomeoMod.mk b) := by
    obtain ⟨a, b, ha, hb, -⟩ := exists_leftTwists
    exact ⟨a, b, ha, hb⟩
  obtain ⟨Λ, hΛ, hΛa, hΛb⟩ := exists_torusAction
  have hs : Λ (a * b * a)⁻¹ = (torusTwistA * torusTwistB * torusTwistA)⁻¹ := by
    rw [map_inv, map_mul, map_mul, hΛa a ha, hΛb b hb]
  have hrel : Λ (a * (a * b * a)⁻¹ * a * (a * b * a)⁻¹ * a * ((a * b * a)⁻¹)⁻¹) = 1 := by
    have e : a * (a * b * a)⁻¹ * a * (a * b * a)⁻¹ * a * ((a * b * a)⁻¹)⁻¹ =
        (b * a * b)⁻¹ * (a * b * a) := by group
    simp only [e, map_mul, map_inv, hΛa a ha, hΛb b hb, ← torusTwist_braid, inv_mul_cancel]
  refine isSimplyConnectedWith_of_potentials isOfType_body (by norm_num) fun G _ θ hθ => ?_
  obtain ⟨F, hT, hS⟩ := exists_function_of_cube (Λ := Λ) (v := fun h => cls (torusMarking h))
    (x := a) (s := (a * b * a)⁻¹) (θ := θ) (fun h k => cls_torusMarking_eq_iff.trans (hΛ h k).symm)
    exists_cls_torusMarking (exists_word ha hb hΛ)
    (fun w hw => mem_normalClosure_of_modular (by rwa [hΛa a ha, hs] at hw)) hrel hθ.mul_symm
    fun q₀ q₁ q₂ q₃ q₄ q₅ q₆ h₁ h₂ h₃ h₄ h₅ h₆ h₀ => by
      have h := hθ.torus .torus_cube (M := torusMarking q₀) (L := [torusMarking q₁,
        torusMarking q₂, torusMarking q₃, torusMarking q₄, torusMarking q₅, torusMarking q₆])
        ⟨leads_twist ha ((hΛ _ _).1 h₁), leads_sMove ha hb ((hΛ _ _).1 h₂),
          leads_twist ha ((hΛ _ _).1 h₃), leads_sMove ha hb ((hΛ _ _).1 h₄),
          leads_twist ha ((hΛ _ _).1 h₅), (leads_sMove ha hb ((hΛ _ _).1 h₆)).symm, trivial⟩
        (cls_torusMarking_eq_iff.2 ((hΛ _ _).1 h₀))
      simpa only [List.map_cons, List.map_nil, List.zipWith_cons_cons, List.zipWith_nil_right,
        List.prod_cons, List.prod_nil, mul_one, ← mul_assoc] using h
  refine ⟨F, fun x y h => ?_⟩
  have h' := (hθ.gauge F).eq_one ha hb (fun p q e => by rw [hT p q ((hΛ _ _).2 e)]; group)
    (fun p q e => by rw [hS p q ((hΛ _ _).2 e)]; group) h
  rw [mul_inv_eq_one] at h'
  rw [← h', inv_mul_cancel_left]

/-- **Type `(1, 1)`**: all tori with one hole have simply connected complexes of moves. -/
theorem isSimplyConnectedType_torus : IsSimplyConnectedType 1 1 :=
  isSimplyConnectedType_one_one isSimplyConnectedWith_eSurface

end AdditionalLemmas.Lego
