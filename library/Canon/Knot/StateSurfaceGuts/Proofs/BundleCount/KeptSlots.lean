/-
The gaps less the pairs of faces of a system without bumps.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.BundleCount.SlotFaces
import Canon.Lemmas.FurtherTheory.UpperPolyhedron.Proofs.CompressedFaces

/-!
# The count without the bumps

A fully compressed system of white faces loses its bumps, which are bigons.  Each of them is one
class of gaps and one pair of lower faces.  So the gaps less the pairs of faces along the strips are
counted by all slots, and give the number of complex discs.

## Main results

* `FurtherTheory.ncard_image_keep_add`: the bigons that are left out.
* `FurtherTheory.ncard_gapEdges_sub`: the gaps less the pairs of faces.
-/

open Set Equiv Equiv.Perm Relation Canon Canon.UnorientedDiagram Diagram
open SkeinStructure.Guts SkeinStructure.Guts.StateMap

noncomputable section

namespace FurtherTheory

/-- A function that separates the points with a property from the others. -/
theorem ncard_image_add_ncard_image_not {S β : Type*} [Finite S] {f : S → β} {p : S → Prop}
    (h : ∀ x y, f x = f y → (p x ↔ p y)) :
    (f '' {x | p x}).ncard + (f '' {x | ¬p x}).ncard = (range f).ncard := by
  rw [← ncard_union_eq ?_ (toFinite _) (toFinite _), ← image_union, ← image_univ]
  · congr 2
    exact eq_univ_of_forall fun x => em _
  · refine disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    exact hy ((h y x hxy).2 hx)

/-- Two functions that separate the same points of a set take equally many values there. -/
theorem ncard_image_eq_of_iff {S β β' : Type*} {f : S → β} {g : S → β'} {s : Set S}
    (h : ∀ x ∈ s, ∀ y ∈ s, f x = f y ↔ g x = g y) : (f '' s).ncard = (g '' s).ncard := by
  rw [← range_domRestrict, ← range_domRestrict]
  exact ncard_range_eq_of_iff fun x y => h x x.2 y y.2

/-- **The bigons that are left out.**  Let a part of the slots be left out whose pieces are bigons.
Each of them is one class of edges up to bigons, and one pair of circles that meet. -/
theorem ncard_image_keep_add {S γ : Type*} [Finite S] {σ₀ σ τ : Perm S} {lo : S → γ}
    {keep : S → Prop} (h : IsPrimed σ₀ σ τ lo) (hne : ∀ x, lo x ≠ lo (τ x))
    (hσ : ∀ x, keep (σ x) ↔ keep x) (hτ : ∀ x, keep (τ x) ↔ keep x)
    (hdrop : ∀ x, ¬keep x → τ x = σ x ∧ σ (σ x) = x) :
    (Quotient.mk (SameCycle.setoid (bigonSwap σ)) '' {x | keep x}).ncard +
        (range fun x => s(lo x, lo (τ x))).ncard =
      ((fun x => s(lo x, lo (τ x))) '' {x | keep x}).ncard +
        Nat.card (Quotient (SameCycle.setoid (bigonSwap σ))) := by
  have hpiece : pieces σ τ ≤ Setoid.ker keep := sup_le
    (sameCycle_setoid_le_of_step _ _ fun x => (propext (hσ x)).symm)
    (sameCycle_setoid_le_of_step _ _ fun x => (propext (hτ x)).symm)
  have hswap : SameCycle.setoid (bigonSwap σ) ≤ Setoid.ker keep :=
    sameCycle_setoid_le_of_step _ _ fun x => by
      by_cases hx : σ (σ x) = x
      · rw [bigonSwap_of_eq hx]
        exact (propext (hσ x)).symm
      · rw [bigonSwap_of_ne hx]
  have h₁ := ncard_image_add_ncard_image_not (f := Quotient.mk (SameCycle.setoid (bigonSwap σ)))
    (p := keep) fun x y hxy => iff_of_eq (hswap (Quotient.exact hxy))
  have h₂ := ncard_image_add_ncard_image_not (f := fun x => s(lo x, lo (τ x)))
    (p := keep) fun x y hxy => iff_of_eq (hpiece (h.pieces_of_same_ends (hne x) hxy))
  have h₃ : (Quotient.mk (SameCycle.setoid (bigonSwap σ)) '' {x | ¬keep x}).ncard =
      ((fun x => s(lo x, lo (τ x))) '' {x | ¬keep x}).ncard := by
    refine ncard_image_eq_of_iff fun x hx y hy => ?_
    obtain ⟨hx₁, hx₂⟩ := hdrop x hx
    have hx₃ : τ (σ x) = x := (hdrop (σ x) fun e => hx ((hσ x).1 e)).1.trans hx₂
    rw [show Quotient.mk (SameCycle.setoid (bigonSwap σ)) x = Quotient.mk _ y ↔ _ from Quotient.eq,
      show (SameCycle.setoid (bigonSwap σ)) x y ↔ _ from
        sameCycle_iff_of_involutive bigonSwap_bigonSwap x y, bigonSwap_of_eq hx₂]
    constructor
    · rintro (rfl | rfl)
      · rfl
      · simp only [hx₃, hx₁]
        exact Sym2.eq_swap
    · intro hxy
      have key : pieces σ τ ≤ Setoid.ker fun u => u = x ∨ u = σ x := by
        refine sup_le (sameCycle_setoid_le_of_step _ _ fun u => propext ?_)
          (sameCycle_setoid_le_of_step _ _ fun u => propext ?_)
        · show u = x ∨ u = σ x ↔ σ u = x ∨ σ u = σ x
          rw [σ.injective.eq_iff, or_comm, ← σ.injective.eq_iff (a := u) (b := σ x), hx₂]
        · show u = x ∨ u = σ x ↔ τ u = x ∨ τ u = σ x
          rw [← hx₁, τ.injective.eq_iff, or_comm, ← τ.injective.eq_iff (a := u) (b := τ x), hx₁,
            hx₃]
      exact (key (h.pieces_of_same_ends (hne x) hxy)).mp (Or.inl rfl)
  rw [range_eq_univ.2 Quotient.mk_surjective, ncard_univ] at h₁
  omega

section Kept

variable {S : Type*} {σ τ : Perm S} {keep : S → Prop}

/-- The pieces of some of the slots are those of all slots. -/
theorem sameBlock_iff_of_injective [Finite S] {S' : Type*} {e : S' → S} (he : Function.Injective e)
    {next : Perm S'} {across : S' → S'} (hnext : ∀ x, e (next x) = σ (e x))
    (hacross : ∀ x, e (across x) = τ (e x)) (hτ : ∀ x, τ (τ x) = x) (x y : S') :
    DiscSystem.SameBlock next across x y ↔ pieces σ τ (e x) (e y) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h with
    | rel u v huv =>
      rcases huv with rfl | rfl
      · exact hnext u ▸ pieces_apply σ τ (e u)
      · exact hacross u ▸ (le_sup_right : _ ≤ pieces σ τ) (sameCycle_apply_right.2 .rfl)
    | refl u => exact Setoid.refl' _ _
    | symm _ _ _ ih => exact Setoid.symm' _ ih
    | trans _ _ _ _ _ i₁ i₂ => exact Setoid.trans' _ i₁ i₂
  · let T : Setoid S := ⟨fun u v => (u ∈ range e ↔ v ∈ range e) ∧ ∀ x y, e x = u → e y = v →
      DiscSystem.SameBlock next across x y,
      fun _ => ⟨.rfl, fun x y hx hy => he (hx.trans hy.symm) ▸ .refl _⟩,
      fun h => ⟨h.1.symm, fun x y hx hy => .symm _ _ (h.2 y x hy hx)⟩,
      fun h h' => ⟨h.1.trans h'.1, fun x y hx hy => by
        obtain ⟨z, hz⟩ := h.1.1 ⟨x, hx⟩
        exact .trans _ _ _ (h.2 x z hx hz) (h'.2 z y hz hy)⟩⟩
    have key : pieces σ τ ≤ T := by
      refine sup_le (sameCycle_setoid_le_of_step _ _ fun u => ⟨⟨?_, ?_⟩, fun x y hx hy => ?_⟩)
        (sameCycle_setoid_le_of_step _ _ fun u => ⟨⟨?_, ?_⟩, fun x y hx hy => ?_⟩)
      · rintro ⟨x, rfl⟩
        exact ⟨_, hnext x⟩
      · rintro ⟨y, hy⟩
        refine ⟨next.symm y, σ.injective ?_⟩
        rw [← hnext, apply_symm_apply, hy]
      · exact .rel _ _ (Or.inl (he (by rw [hy, hnext, hx])))
      · rintro ⟨x, rfl⟩
        exact ⟨_, hacross x⟩
      · rintro ⟨y, hy⟩
        exact ⟨across y, by rw [hacross, hy, hτ]⟩
      · exact .rel _ _ (Or.inr (he (by rw [hy, hacross, hx])))
    exact (key h).2 x y rfl rfl

/-- The edges that are left, up to bigons. -/
theorem card_cycles_bigonSwap_subtypePerm (hσ : ∀ x, keep (σ x) ↔ keep x) :
    Nat.card (Quotient (SameCycle.setoid (bigonSwap (σ.subtypePerm hσ)))) =
      (Quotient.mk (SameCycle.setoid (bigonSwap σ)) '' {x | keep x}).ncard := by
  have hval : ∀ x : {x // keep x}, (bigonSwap (σ.subtypePerm hσ) x : S) = bigonSwap σ x := by
    intro x
    by_cases h : σ (σ x) = x
    · rw [bigonSwap_of_eq h, bigonSwap_of_eq (Subtype.ext h)]
      rfl
    · rw [bigonSwap_of_ne h, bigonSwap_of_ne fun e => h (congrArg Subtype.val e)]
  rw [image_eq_range, ← Nat.card_coe_set_eq]
  refine Nat.card_congr ((Quotient.congrRight fun x y => ?_).trans
    (Setoid.quotientKerEquivRange _))
  refine (sameCycle_iff_of_involutive bigonSwap_bigonSwap x y).trans
    (Iff.trans ?_ (Quotient.eq.trans (sameCycle_iff_of_involutive bigonSwap_bigonSwap _ _)).symm)
  rw [← hval, Subtype.ext_iff, Subtype.ext_iff]

end Kept

/-- **The pairs of upper faces** are met at the slots that are left. -/
theorem ncard_image_facePair {U : Canon.UnorientedDiagram} (hU : U.IsPlanar) (hA : U.IsAAdequate)
    {σ : Perm (Slot U)} (hσ : IsPrimed (faceWalk U) σ (across U) (lo U))
    (htop : SameCycle.setoid σ ⊔ SameCycle.setoid (upperPartner U) = ⊤) {keep : Slot U → Prop}
    (hk : ∀ x, keep (σ x) ↔ keep x) (hdrop : ∀ x, ¬keep x → σ (σ x) = x) {x₀ : Slot U}
    (h₀ : keep x₀) : facePair U '' {x | keep x} = range (facePair U) := by
  refine subset_antisymm (image_subset_range _ _) (range_subset_iff.2 fun x => ?_)
  have hpair : ∀ x, facePair U x = s(upperFace U x, upperFace U (σ x)) := fun x => by
    rw [upperFace_primeWalk hU hA hσ, facePair]
  have key : SameCycle.setoid σ ⊔ SameCycle.setoid (upperPartner U) ≤
      Setoid.ker fun x => facePair U x ∈ facePair U '' {x | keep x} := by
    refine sup_le (sameCycle_setoid_le_of_step _ _ fun u => propext ?_)
      (sameCycle_setoid_le_of_step _ _ fun u => ?_)
    · show _ ∈ _ ↔ _ ∈ _
      by_cases hu : keep u
      · exact iff_of_true ⟨u, hu, rfl⟩ ⟨σ u, (hk u).2 hu, rfl⟩
      · rw [hpair (σ u), hdrop u hu, Sym2.eq_swap, ← hpair]
    · show (_ ∈ _) = (_ ∈ _)
      rw [facePair, facePair, (upperFace_upperPartner u).1, (upperFace_upperPartner u).2,
        Sym2.eq_swap]
  rw [htop] at key
  exact (key (trivial : (⊤ : Setoid _) x₀ x)).mp ⟨x₀, h₀, rfl⟩

section Count

variable {P : PD} {o : P.Orientation} {X : Type*} [TopologicalSpace X] [T2Space X] {A : Set X}
  {m : ℕ} {D : DiscSystem A m} {σ : Perm (Slot (slotCode P o))} {keep : Slot (slotCode P o) → Prop}
  {slot : (Σ i, Fin (D.sides i)) ≃ {x // keep x}} {down : Fin m → Bool}

/-- **The gaps and the pairs of faces along the strips** of a prime system that is labelled by the
slots that are left when the bumps are left out. -/
theorem ncard_gapEdges_sub (hU : (slotCode P o).IsPlanar) (hA : P.IsAAdequate)
    (hcut : ReflTransGen (IsWalkCut (lo _)) (faceWalk _) σ)
    (hinj : ∀ a b, σ.SameCycle a b → lo _ a = lo _ b → a = b)
    (hker : Setoid.ker (upperFace (slotCode P o)) = SameCycle.setoid (σ * upperPartner _))
    (htop : SameCycle.setoid σ ⊔ SameCycle.setoid (upperPartner _) = ⊤)
    (hbig : ∃ x, σ (σ x) ≠ x) (hX : IsPared A) (hD : D.IsPrime) (hm : 0 < m)
    (hσ : ∀ x, keep (σ x) ↔ keep x) (hτ : ∀ x, keep x → keep (across _ x))
    (hL : DiscSystem.IsLabelled D slot down (fun x => lo _ x.1) (σ.subtypePerm hσ)
      (fun x => ⟨across _ x.1, hτ x x.2⟩) fun x y => upperFace _ x.1 = upperFace _ y.1)
    (hface : ∀ x y : {x // keep x}, upperFace _ x.1 = upperFace _ y.1 →
      D.slotFace slot (fun i => !down i) x = D.slotFace slot (fun i => !down i) y)
    (hdrop : ∀ x, ¬keep x → across _ x = σ x ∧ σ (σ x) = x) :
    (D.gapEdges.ncard : ℤ) - (D.stripFaces '' (parabolic A ∩ D.cut)).ncard =
      (P.numCrossings : ℤ) -
          (P.reducedStateGraph fun _ : Fin P.numCrossings => false).edgeSet.ncard +
        complexDiscNumber P := by
  have hA' : (slotCode P o).IsAAdequate := (P.isAAdequate_toLinkDiagram_iff o).2 hA
  have hS := isPrimed_of_cuts (isPrimed hU) hcut
  have hne : ∀ x, lo (slotCode P o) x ≠ lo _ (across _ x) := fun x => by
    rw [← lo_faceWalk]
    exact (lo_faceWalk_ne hA' x).symm
  have hτ' : ∀ x, keep (across _ x) ↔ keep x := fun x =>
    ⟨fun h => across_across x ▸ hτ _ h, hτ x⟩
  have hstep : ∀ x, lo (slotCode P o) (σ x) = lo _ (across _ x) := fun x => by
    rw [hS.lo_next, lo_faceWalk]
  -- the gaps
  have h₁ := ncard_gapEdges hD hL
  rw [card_cycles_bigonSwap_subtypePerm] at h₁
  have h₂ := ncard_image_keep_add hS hne hσ hτ' hdrop
  have h₃ : _ = (P.reducedStateGraph fun _ : Fin P.numCrossings => false).edgeSet.ncard :=
    ncard_range_pair_eq_edgeSet P o hA hS
    (fun x => (lo _ x, Quotient.mk (pieces σ (across _)) x)) fun a b => Prod.ext_iff.trans
      (and_congr_right' Quotient.eq)
  rw [hS.ncard_range_pair hne _ fun a b => Prod.ext_iff.trans (and_congr_right' Quotient.eq)] at h₃
  have h₄ := complexDiscNumber_add_ncard hU hA' hcut hinj hker htop
    (upperFace_faceWalk_ne hU hA' hS hinj) hbig
  have h₅ := ncard_stripFaces hX hD hL
  -- the pairs below
  have h₆ : (range fun y => s(D.slotFace slot down y,
      D.slotFace slot down (σ.subtypePerm hσ y))).ncard =
        ((fun x => s(lo (slotCode P o) x, lo _ (across _ x))) '' {x | keep x}).ncard := by
    rw [image_eq_range]
    have hF : ∀ x y : {x // keep x}, D.slotFace slot down x = D.slotFace slot down y ↔
        lo _ x.1 = lo _ y.1 ∧ pieces σ (across _) x y := fun x y =>
      (hL.lowerFace_eq_iff x y).trans (and_congr_right' (sameBlock_iff_of_injective
        Subtype.val_injective (fun _ => rfl) (fun _ => rfl) across_across x y))
    have hp : ∀ x, pieces σ (across _) x (σ x) := pieces_apply σ _
    refine ncard_range_eq_of_iff fun x y => ⟨fun h => ?_, fun h => ?_⟩
    · show s(_, _) = s(_, _)
      rw [← hstep, ← hstep]
      exact Sym2.eq_iff.2 ((Sym2.eq_iff.1 h).imp (fun e => ⟨((hF _ _).1 e.1).1, ((hF _ _).1 e.2).1⟩)
        fun e => ⟨((hF _ _).1 e.1).1, ((hF _ _).1 e.2).1⟩)
    · have hxy := hS.pieces_of_same_ends (hne x) h
      have h' : s(lo (slotCode P o) x, lo _ (σ x)) = s(lo _ y, lo _ (σ y)) := by
        rw [hstep, hstep]
        exact h
      refine Sym2.eq_iff.2 ((Sym2.eq_iff.1 h').imp (fun e => ⟨(hF _ _).2 ⟨e.1, hxy⟩,
        (hF _ _).2 ⟨e.2, ?_⟩⟩) fun e => ⟨(hF _ _).2 ⟨e.1, ?_⟩, (hF _ _).2 ⟨e.2, ?_⟩⟩)
      exacts [Setoid.trans' _ (Setoid.symm' _ (hp x)) (Setoid.trans' _ hxy (hp y)),
        Setoid.trans' _ hxy (hp y), Setoid.trans' _ (Setoid.symm' _ (hp x)) hxy]
  -- the pairs above
  have h₇ : (range fun y => s(D.slotFace slot (fun i => !down i) y,
      D.slotFace slot (fun i => !down i) (σ.subtypePerm hσ y))).ncard =
        (range (facePair (slotCode P o))).ncard := by
    obtain ⟨x₀⟩ : Nonempty {x // keep x} :=
      ⟨slot ⟨⟨0, hm⟩, ⟨0, two_pos.trans_le (hD.two_le_sides _)⟩⟩⟩
    rw [← ncard_image_facePair hU hA' hS htop hσ (fun x hx => (hdrop x hx).2) x₀.2, image_eq_range]
    have hF : ∀ x y : {x // keep x}, D.slotFace slot (fun i => !down i) x =
        D.slotFace slot (fun i => !down i) y ↔ upperFace _ x.1 = upperFace _ y.1 := fun x y => by
      refine ⟨fun h => ?_, hface x y⟩
      exact Setoid.eqvGen_le (s := Setoid.ker fun x : {x // keep x} => upperFace _ x.1)
        (fun _ _ q => q) (hL.upperFace_eq x y h)
    refine ncard_range_eq_of_iff fun x y => ?_
    rw [facePair, facePair, ← upperFace_primeWalk hU hA' hS, ← upperFace_primeWalk hU hA' hS,
      Sym2.eq_iff, Sym2.eq_iff, hF, hF, hF, hF]
    rfl
  omega

end Count

end FurtherTheory

end
