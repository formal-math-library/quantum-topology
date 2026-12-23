import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.CobordismProgram.CobordismCategory.Proofs.CutsResolution.MarkedSimplices
import Canon.CobordismProgram.CobordismCategory.Proofs.Delooping.SqueezeLevels
import Canon.CobordismProgram.Stabilisation.Proofs.LoopInduction
import Canon.Lemmas.CobordismProgram.Bisimplicial.Diagonal

/-!
# Forgetting chains of empty levels

Let a class of confined families be closed under squeezing, and let the families of its members
with some level empty over the unit ball model it.  Then the diagonal of its families with chains
of empty levels models it too: squeezing exchanges empty levels with levels empty over the unit
ball, and a level empty over the ball stays so near each parameter.

## Main definitions

* `CobordismProgram.Delooping.forgetLevels`: forgetting the levels, on the diagonal.

## Main results

* `CobordismProgram.Delooping.isWeakEquivalence_forgetLevels`
* `CobordismProgram.Delooping.isWeakEquivalence_forgetLevels_lower`: the families bounded below.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Filter
open CobordismProgram.Submanifolds CobordismProgram.Bisimplicial
open Canon (TopologicalSimplex)
open scoped Topology

noncomputable section

namespace CobordismProgram.Delooping

variable {N : ℕ} {D : FieldKind (EuclideanSpace ℝ (Fin N))} {i : Fin N} {d : ℕ}
  {G : FamilyClass (Member D)}

variable (G) in
/-- Forgetting the levels on the diagonal. -/
def forgetLevels (C : ℝ → Member D → Prop) : diag.obj (levels G C) ⟶ G.space where
  app _ := ↾fun x : Σ _, _ => ⟨x.2.1, x.2.2.1⟩
  naturality _ _ _ := rfl

/-- A level empty over the unit ball stays so nearby, for families over a compact space. -/
theorem eventually_windowEmptyAt {P : Type} [TopologicalSpace P] [CompactSpace P] [T2Space P]
    {v : P → Member D} (hv : (confinedClass D d ((i : ℕ) + 1)).IsMember v) {a : ℝ} {s₀ : P}
    (h : WindowEmptyAt D i a (v s₀)) : ∀ᶠ s in 𝓝 s₀, WindowEmptyAt D i a (v s) := by
  have hK := hv.2.isCompact_inter hv.1 isCompact_univ isClosed_univ (max 1 |a|)
  let A : Set (EuclideanSpace ℝ (Fin N) × P) := {p | ‖horizontal i p.1‖ ≤ 1 ∧ p.1 i = a}
  have hA : IsClosed A :=
    (isClosed_le ((horizontal i).continuous.comp continuous_fst).norm continuous_const).inter
      (isClosed_eq ((PiLp.continuous_apply 2 _ i).comp continuous_fst) continuous_const)
  have hc : IsClosed (Prod.snd '' (_ ∩ A)) := ((hK.inter_right hA).image continuous_snd).isClosed
  filter_upwards [hc.isOpen_compl.mem_nhds fun ⟨p, ⟨⟨hp, _, _⟩, hn, ha⟩, hps⟩ =>
    h p.1 (hps ▸ hp) hn ha] with s hs e he hn ha
  refine hs ⟨(e, s), ⟨⟨he, trivial, fun l hl => ?_⟩, hn, ha⟩, rfl⟩
  rcases (Nat.lt_succ_iff.1 hl).lt_or_eq with h' | h'
  · have h₁ : ‖horizontal i e ⟨l, h'⟩‖ ≤ ‖horizontal i e‖ := PiLp.norm_apply_le _ _
    rw [horizontal_apply] at h₁
    exact ((Real.norm_eq_abs _).symm.trans_le (h₁.trans hn)).trans (le_max_left _ _)
  · rw [show l = i from Fin.ext h', ha]
    exact le_max_right _ _

variable (G) in
/-- The families with some level empty over the unit ball for which the level `a` is one. -/
def windowAt (i : Fin N) (a : ℝ) : (G.sub (WindowEmpty D i)).space.Subcomplex where
  obj _ := {v | ∀ s, WindowEmptyAt D i a (v.1 s)}
  map _ _ hv _ := hv _

variable (G) in
/-- Chains of levels are chains of marks. -/
def levelsToMarked (i : Fin N) :
    diag.obj (levels G (WindowEmptyAt D i)) ⟶ markedSimplices (windowAt G i) where
  app _ := ↾fun x : Σ _, _ => ⟨(x.1.monotone.functor,
      ⟨x.2.1, x.2.2.1, fun s => ⟨x.1 0, x.2.2.2 s 0⟩⟩), fun k s => x.2.2.2 s k⟩
  naturality _ _ _ := rfl

variable (G) in
/-- Chains of levels are the same as chains of marked levels. -/
theorem isIso_levelsToMarked (i : Fin N) : IsIso (levelsToMarked G i) := by
  have : ∀ L, IsIso ((levelsToMarked G i).app L) := fun L => (isIso_iff_bijective _).2
    ⟨fun (x y : Σ _, _) h => ?_, fun z => ?_⟩
  · exact NatIso.isIso_of_isIso_app _
  · exact sigmaSpace_ext (OrderHom.ext _ _ (congrArg (fun w => w.1.1.obj) h))
      (congrArg (fun w => w.1.2.1) h)
  · refine ⟨⟨⟨z.1.1.obj, fun k l hkl => leOfHom (z.1.1.map (homOfLE hkl))⟩, z.1.2.1, z.1.2.2.1,
      fun s k => z.2 k s⟩, Subtype.ext (Prod.ext ?_ rfl)⟩
    exact CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => Subsingleton.elim _ _

/-- **Forgetting empty levels** is a weak equivalence when the members with a level empty over
the unit ball give all. -/
theorem isWeakEquivalence_forgetLevels (hsq : IsSqueezable i G)
    (hG : ∀ {P : Type} [TopologicalSpace P] (v : P → Member D), G.IsMember v →
      (confinedClass D d ((i : ℕ) + 1)).IsMember v)
    (hW : Canon.IsWeakEquivalence
      (FamilyClass.inclHom (F := G.sub (WindowEmpty D i)) (G := G) fun _ hv => hv.1)) :
    Canon.IsWeakEquivalence (forgetLevels G (EmptyAt (height i))) := by
  have hmarked : Canon.IsWeakEquivalence (forgetMarks (windowAt G i)) := by
    refine isWeakEquivalence_forgetMarks _
      (.ofContinuous (fun u σ ↦ FamilyClass.pull _ u σ) (fun _ _ ↦ rfl) fun _ _ _ ↦ rfl)
      (fun _ _ _ x σ h s ↦ h _) (fun σ a b ha hb ↦ ?_) fun σ z ↦ ?_
    · rcases le_total a b with h | h
      · rwa [inf_eq_left.2 h]
      · rwa [inf_eq_right.2 h]
    · obtain ⟨a, ha⟩ := σ.2.2 z
      obtain ⟨O, hO, hOo, hzO⟩ :=
        eventually_nhds_iff.1 (eventually_windowEmptyAt (hG _ σ.2.1) ha)
      exact ⟨a, O, hOo, hzO, fun x hx s ↦ hO _ (hx ⟨s, rfl⟩)⟩
  have hdiag : Canon.IsWeakEquivalence (diag.map (emptyToWindow i G)) :=
    (HigherCat.Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_diag_map _ fun p =>
      (HigherCat.Bridge.isWeakEquivalence_iff _).1 (isWeakEquivalence_emptyToWindow hsq p))
  have := isIso_levelsToMarked G i
  have e : diag.map (emptyToWindow i G) ≫ levelsToMarked G i ≫ forgetMarks (windowAt G i) ≫
      FamilyClass.inclHom (F := G.sub (WindowEmpty D i)) (G := G) (fun _ hv => hv.1) =
        forgetLevels G (EmptyAt (height i)) := rfl
  exact e ▸ hdiag.comp ((Canon.IsWeakEquivalence.of_isIso _).comp (hmarked.comp hW))

variable (D i d)

/-- The families bounded below with chains of empty levels model all of them. -/
theorem isWeakEquivalence_forgetLevels_lower :
    Canon.IsWeakEquivalence (forgetLevels (lowerClass D i d) (EmptyAt (height i))) := by
  refine isWeakEquivalence_forgetLevels (isSqueezable_lowerClass D i d) (fun _ hv => hv.1) ?_
  have : IsIso (FamilyClass.inclHom (F := (lowerClass D i d).sub (WindowEmpty D i))
      (G := lowerClass D i d) fun _ hv => hv.1) := by
    refine FamilyClass.isIso_pushHom id id _ (fun v hv => ⟨hv, fun s => ?_⟩)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    obtain ⟨c, hc⟩ := hv.2 s 1
    refine ⟨c - 1, fun e he hn ha => ?_⟩
    have := hc.self_of_nhds e he fun l hl => by
      have h₁ : ‖horizontal i e ⟨l, hl⟩‖ ≤ ‖horizontal i e‖ := PiLp.norm_apply_le _ _
      rw [horizontal_apply] at h₁
      exact (Real.norm_eq_abs _).symm.trans_le (h₁.trans hn)
    linarith
  exact .of_isIso _

end CobordismProgram.Delooping
