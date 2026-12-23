import Canon.Lemmas.CobordismProgram.SequentialWeakEquivalence
import Canon.Lemmas.DerivedGeometry.SmoothDescent.ContractibleSections
import Canon.Lemmas.InfinityCat.CompositeTrivialFibration
import Canon.Lemmas.InfinityCat.LeftStraighten.PushforwardRetract
import Canon.Lemmas.SSet.MonoSequences

/-!
# Contractible sections over the colimit of a sequence

If a left fibration has contractible sections over all stages of a sequence, it has contractible
sections over its colimit, and over every base to which the colimit maps by a trivial fibration.

## Main results

* `DerivedGeometry.isLocalAlong_of_rlp`: left fibrations are local along trivial fibrations;
* `DerivedGeometry.hasContractibleSections_of_isColimit`: the colimit of a sequence.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite InfinityCat MonoidalCategory
  CartesianMonoidalCategory
open InfinityCat.LeftLocalization

noncomputable section

namespace DerivedGeometry

variable {B : SSet.{u}} {W : Over B}

/-- A left fibration is local along a trivial fibration over the base. -/
theorem isLocalAlong_of_rlp (hW : SSet.leftFibrations W.hom) {T T' : Over B} (p : T ⟶ T')
    (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p.left) : IsLocalAlong p W := by
  obtain ⟨σ, -, hσ⟩ := exists_lift_of_rlp_mono hp (⊥ : T'.left.Subcomplex).ι
    (Subcomplex.isInitialBot.to T.left) (𝟙 T'.left) (Subcomplex.isInitialBot.hom_ext _ _)
  have hσB : σ ≫ T.hom = T'.hom := by rw [← Over.w p, reassoc_of% hσ]
  obtain ⟨H, hH, hH₀, hH₁, -⟩ := LeftStraighten.exists_contraction_of_section hp hσ
  refine isLocalAlong_of_homotopyInverse hW p (Over.homMk σ hσB) H hH₀ hH₁ ?_ (fst _ _) (ι₀_fst _)
    ((ι₁_fst _).trans hσ.symm) rfl
  rw [← Over.w p, reassoc_of% hH]

/-- Restriction being a trivial fibration, maps lift against the restrictions of powers. -/
theorem hasLiftingProperty_powerMap {T T' : Over B} {j : T ⟶ T'} (h : Restricts j W)
    {P Q : SSet.{u}} (a : P ⟶ Q) [Mono a] : HasLiftingProperty j (powerMap a W) := by
  refine ⟨fun {top bot} sq => ?_⟩
  obtain ⟨w, hw, hwu, hwv⟩ := exists_extension
    (h a (MorphismProperty.monomorphisms.infer_property a)) (ofPower bot) (ofPower top)
    (ofPower_comp bot) (ofPower_comp top) (by rw [← ofPower_comp_left, ← ofPower_powerMap, sq.w])
  exact ⟨⟨⟨toPower w hw, ofPower_injective (by rw [ofPower_comp_left, ofPower_toPower, hwv]),
    ofPower_injective (by rw [ofPower_powerMap, ofPower_toPower, hwu])⟩⟩⟩

/-- Contractible sections over the stages of a sequence of monomorphisms give contractible sections
over its colimit. -/
theorem hasContractibleSections_of_isColimit_of_mono (hW : SSet.leftFibrations W.hom)
    {F : ℕ ⥤ SSet.{u}} (hF : ∀ n : ℕ, Mono (F.map (homOfLE n.le_succ))) {c : Cocone F}
    (hc : IsColimit c) (v : c.pt ⟶ B) (h : ∀ n, HasContractibleSections W (c.ι.app n ≫ v)) :
    HasContractibleSections W v := by
  let bot {T : SSet.{u}} (v : T ⟶ B) : Over.mk ((⊥ : T.Subcomplex).ι ≫ v) ⟶ Over.mk v :=
    Over.homMk (⊥ : T.Subcomplex).ι rfl
  have key {T : SSet.{u}} {v : T ⟶ B} {S : Over B}
      (g : Over.mk ((⊥ : T.Subcomplex).ι ≫ v) ⟶ S) :=
    SatakeTheory.isLocalAlong_iff_trivialFibrations hW g fun ⟨x⟩ => x.2
  refine (key (bot v)).1 (isLocalAlong_of_restricts hW (restricts_of_boundary fun m =>
    hasLiftingProperty_restr _ _ _ fun u w hu hw huw => ?_))
  let i := (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι
  let t : Over.mk v ⟶ power _ W := toPower (Z := Over.mk v) u hu
  let leg (n : ℕ) : Over.mk (c.ι.app n ≫ v) ⟶ Over.mk v := Over.homMk (c.ι.app n) rfl
  let step (n : ℕ) : Over.mk (c.ι.app n ≫ v) ⟶ Over.mk (c.ι.app (n + 1) ≫ v) :=
    Over.homMk (F.map (homOfLE n.le_succ)) (c.w_assoc (homOfLE n.le_succ) v)
  have hstep : ∀ n, step n ≫ leg (n + 1) = leg n := fun n =>
    Over.OverMorphism.ext (c.w (homOfLE n.le_succ))
  let Lift (n : ℕ) := {l : Over.mk (c.ι.app n ≫ v) ⟶ power Δ[m] W // l ≫ powerMap i W = leg n ≫ t}
  have hbase : Nonempty (Lift 0) := by
    let j := bot (c.ι.app 0 ≫ v)
    have : Mono j.left := inferInstanceAs (Mono (⊥ : (F.obj 0).Subcomplex).ι)
    have := hasLiftingProperty_powerMap ((restricts_iff_isLocalAlong hW j).2 ((key j).2 (h 0))) i
    have sq : CommSq (Over.homMk (Subcomplex.isInitialBot.to _)
        (Subcomplex.isInitialBot.hom_ext _ _)) j (powerMap i W) (leg 0 ≫ t) :=
      ⟨Over.OverMorphism.ext (Subcomplex.isInitialBot.hom_ext _ _)⟩
    exact ⟨⟨sq.lift, sq.fac_right⟩⟩
  have hnext : ∀ n (l : Lift n), ∃ l' : Lift (n + 1), step n ≫ l'.1 = l.1 := fun n l => by
    have : Mono (step n).left := hF n
    have := hasLiftingProperty_powerMap ((restricts_iff_isLocalAlong hW (step n)).2
      (((key (bot _)).2 (h n)).of_comp_left ((key (bot _ ≫ step n)).2 (h (n + 1))))) i
    have sq : CommSq l.1 (step n) (powerMap i W) (leg (n + 1) ≫ t) :=
      ⟨by rw [l.2, reassoc_of% (hstep n)]⟩
    exact ⟨⟨sq.lift, sq.fac_right⟩, sq.fac_left⟩
  choose next hnext using hnext
  let l : ∀ n, Lift n := fun n => Nat.rec hbase.some next n
  let e : Cocone F :=
    { pt := (power Δ[m] W).left
      ι := NatTrans.ofSequence (fun n => (l n).1.left) fun n =>
        (congrArg CommaMorphism.left (hnext n (l n))).trans (Category.comp_id _).symm }
  let L : Over.mk v ⟶ power Δ[m] W := Over.homMk (hc.desc e) (hc.hom_ext fun n => by
    rw [← Category.assoc, hc.fac]
    exact Over.w (l n).1)
  have hL : L ≫ powerMap i W = t := Over.OverMorphism.ext (hc.hom_ext fun n => by
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (powerMap i W).left)
      (hc.fac e n))).trans (congrArg CommaMorphism.left (l n).2))
  refine ⟨ofPower L, ofPower_comp L, ?_, ?_⟩
  · rw [← ofPower_toPower (Z := Over.mk v) u hu]
    exact (ofPower_powerMap i L).symm.trans (congrArg ofPower hL)
  · have h₀ : IsInitial (((⊥ : c.pt.Subcomplex) : SSet.{u}) ⊗ Δ[m]) :=
      isInitialOfNotNonempty fun ⟨x⟩ => x.1.2
    exact h₀.hom_ext _ _

/-- **Contractible sections over the stages of a sequence** give contractible sections over every
base to which its colimit maps by a trivial fibration. -/
theorem hasContractibleSections_of_isColimit (hW : SSet.leftFibrations W.hom)
    {F : ℕ ⥤ SSet.{u}} {c : Cocone F} (hc : IsColimit c) {T : SSet.{u}} (v : T ⟶ B)
    (p : c.pt ⟶ T) (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p)
    (h : ∀ n, HasContractibleSections W (c.ι.app n ≫ p ≫ v)) : HasContractibleSections W v := by
  obtain ⟨G, φ, hG, hφ⟩ := exists_mono_replacement F
  let d := colimit.cocone G
  have hd : IsColimit d := colimit.isColimit G
  let m : d.pt ⟶ c.pt := hd.desc ((Cocone.precompose φ).obj c)
  have hm : ∀ n, d.ι.app n ≫ m = φ.app n ≫ c.ι.app n := fun n => hd.fac _ n
  have hmt : (MorphismProperty.monomorphisms SSet.{u}).rlp m := by
    rw [SSet.rlp_monomorphisms]
    exact CobordismProgram.rlp_boundary_of_isColimit φ
      (fun n => by rw [← SSet.rlp_monomorphisms]; exact hφ n) hd hc m hm
  refine HasContractibleSections.of_isLocalAlong hW (Over.homMk (m ≫ p) (Category.assoc _ _ _) :
    Over.mk (m ≫ p ≫ v) ⟶ Over.mk v) (isLocalAlong_of_rlp hW _
      ((MorphismProperty.monomorphisms SSet.{u}).rlp.comp_mem _ _ hmt hp)) ?_
  refine hasContractibleSections_of_isColimit_of_mono hW hG hd _ fun n => ?_
  let ψ : Over.mk (d.ι.app n ≫ m ≫ p ≫ v) ⟶ Over.mk (c.ι.app n ≫ p ≫ v) :=
    Over.homMk (φ.app n) (by rw [reassoc_of% (hm n)]; rfl)
  exact (SatakeTheory.trivialFibrations_toUnit_iff_of_isLocalAlong hW
    (isLocalAlong_of_rlp hW ψ (hφ n))).1 (h n)

end DerivedGeometry

end
