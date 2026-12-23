/-
An inclusion that is onto on fundamental groupoids and injective on fundamental groups.
-/
import Canon.Lemmas.FloerApplications.FibredDetection.GroupoidEquiv
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# Onto and injective inclusions

An inclusion that is onto on fundamental groupoids and injective on fundamental groups at every
point is an equivalence of fundamental groupoids: a cocycle of the smaller set is carried over by
moving paths into it, which is well defined by injectivity.

## Main results

* `FarFloer.FibredDetection.homotopicIn_of_injective_map`
* `FarFloer.FibredDetection.IsGroupoidOnto.isGroupoidEquiv_of_injective`
-/

open Set Topology unitInterval VanKampen

namespace FarFloer.FibredDetection

variable {X : Type*} [TopologicalSpace X] {A B : Set X}

/-- If the inclusion of `A` in `B` is injective on fundamental groups, paths of `A` that are
homotopic in `B` are homotopic in `A`. -/
theorem homotopicIn_of_injective_map (hAB : A ⊆ B)
    (hinj : ∀ x : A,
      Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion hAB) x))
    {a b : X} {p q : Path a b} (hp : ∀ t, p t ∈ A) (hq : ∀ t, q t ∈ A)
    (h : p.HomotopicIn B q) : p.HomotopicIn A q := by
  have hqB := fun t => hAB (hq t)
  have ha : a ∈ A := by simpa using hp 0
  have hl := Path.trans_mem hp (Path.symm_mem hq)
  have hnull : (p.trans q.symm).HomotopicIn A (Path.refl a) := by
    obtain ⟨h1, h2, hom⟩ :=
      (h.hcomp (.refl (Path.symm_mem hqB))).trans (Path.HomotopicIn.trans_symm' hqB)
    refine ⟨hl, fun _ => ha, Path.Homotopic.Quotient.eq.1 (hinj ⟨a, ha⟩ ?_)⟩
    exact Path.Homotopic.Quotient.eq.2
      (Path.Homotopic.of_forall_eq (fun _ => rfl) (fun _ => rfl) hom)
  exact (Path.HomotopicIn.trans_refl' hp).symm.trans
    (((Path.HomotopicIn.refl hp).hcomp (Path.HomotopicIn.symm_trans' hq).symm).trans
      ((Path.HomotopicIn.assoc hp (Path.symm_mem hq) hq).symm.trans
        ((hnull.hcomp (.refl hq)).trans (Path.HomotopicIn.refl_trans' hq))))

/-- **Equivalences.**  An inclusion that is onto on fundamental groupoids and injective on
fundamental groups is an equivalence of fundamental groupoids. -/
theorem IsGroupoidOnto.isGroupoidEquiv_of_injective (h : IsGroupoidOnto A B)
    (hinj : ∀ x : A,
      Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion h.subset) x)) :
    IsGroupoidEquiv A B := by
  classical
  refine { h with extends' := fun {H} _ Φ hΦ => ?_ }
  have hex : ∀ b : X, b ∈ B → ∃ a, ∃ _ : a ∈ A, ∃ η : Path b a,
      (∀ t, η t ∈ B) ∧ (b ∈ A → ∀ t, η t = b) := fun b hb => by
    by_cases hbA : b ∈ A
    · exact ⟨b, hbA, Path.refl b, fun _ => hb, fun _ _ => rfl⟩
    · obtain ⟨a, ha, η, hη⟩ := h.joined b hb
      exact ⟨a, ha, η, hη, fun h' => absurd h' hbA⟩
  choose f hf η hη hη0 using hex
  -- a path pushed into the smaller set
  have hmem : ∀ {a b : X} (p : Path a b), (∀ t, p t ∈ B) → ∀ (ha : a ∈ B) (hb : b ∈ B) t,
      ((η a ha).symm.trans (p.trans (η b hb))) t ∈ B := fun p hp ha hb =>
    Path.trans_mem (Path.symm_mem (hη _ ha)) (Path.trans_mem hp (hη _ hb))
  have hch : ∀ {a b : X} (p : Path a b) (hp : ∀ t, p t ∈ B) (ha : a ∈ B) (hb : b ∈ B),
      ∃ q : Path (f a ha) (f b hb), (∀ t, q t ∈ A) ∧
        ((η a ha).symm.trans (p.trans (η b hb))).HomotopicIn B q := fun p hp ha hb =>
    h.onto (hf _ ha) (hf _ hb) _ (hmem p hp ha hb)
  let Ψ : ∀ a b : X, Path a b → H := fun a b p =>
    if hp : ∀ t, p t ∈ B then
      Φ _ _ (hch p hp (by simpa using hp 0) (by simpa using hp 1)).choose
    else 1
  have hval : ∀ {a b : X} (p : Path a b) (hp : ∀ t, p t ∈ B) (ha : a ∈ B) (hb : b ∈ B)
      (q : Path (f a ha) (f b hb)), (∀ t, q t ∈ A) →
      ((η a ha).symm.trans (p.trans (η b hb))).HomotopicIn B q → Ψ _ _ p = Φ _ _ q := by
    intro a b p hp ha hb q hq hpq
    obtain ⟨hc, hpc⟩ := (hch p hp ha hb).choose_spec
    simp only [Ψ, dif_pos hp]
    exact (homotopicIn_of_injective_map h.subset hinj hc hq
      (hpc.symm.trans hpq)).cocycle_eq hΦ
  refine ⟨Ψ, ⟨fun {a b c} p q hp hq => ?_, fun {a b} p q hp hq hpq => ?_⟩, fun {a b} p hp => ?_⟩
  · have ha : a ∈ B := by simpa using hp 0
    have hb : b ∈ B := by simpa using hp 1
    have hc : c ∈ B := by simpa using hq 1
    obtain ⟨p', hp', hpp⟩ := hch p hp ha hb
    obtain ⟨q', hq', hqq⟩ := hch q hq hb hc
    rw [hval p hp ha hb p' hp' hpp, hval q hq hb hc q' hq' hqq, ← hΦ.1 p' q' hp' hq']
    refine hval _ (Path.trans_mem hp hq) ha hc _ (Path.trans_mem hp' hq')
      (Path.HomotopicIn.trans ?_ (hpp.hcomp hqq))
    have hs := Path.symm_mem (hη a ha)
    have hs' := Path.symm_mem (hη b hb)
    have hpb := Path.trans_mem hp (hη b hb)
    have hqc := Path.trans_mem hq (hη c hc)
    refine ⟨Path.trans_mem hs (Path.trans_mem (Path.trans_mem hp hq) (hη c hc)),
      Path.trans_mem (hmem p hp ha hb) (hmem q hq hb hc), ?_⟩
    rw [Path.subtypeMk_trans _ _ hs (Path.trans_mem (Path.trans_mem hp hq) (hη c hc)),
      Path.subtypeMk_trans _ _ (Path.trans_mem hp hq) (hη c hc),
      Path.subtypeMk_trans p q hp hq,
      Path.subtypeMk_trans _ _ (hmem p hp ha hb) (hmem q hq hb hc),
      Path.subtypeMk_trans _ _ hs hpb, Path.subtypeMk_trans p _ hp (hη b hb),
      Path.subtypeMk_trans _ _ hs' hqc, Path.subtypeMk_trans q _ hq (hη c hc),
      Path.subtypeMk_symm _ (hη a ha), Path.subtypeMk_symm _ (hη b hb),
      ← Path.Homotopic.Quotient.eq]
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc]
    rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk ((η b hb).subtypeMk _))]
    simp
  · have ha : a ∈ B := by simpa using hp 0
    have hb : b ∈ B := by simpa using hp 1
    obtain ⟨p', hp', hpp⟩ := hch p hp ha hb
    rw [hval p hp ha hb p' hp' hpp]
    refine (hval q hq ha hb p' hp' (Path.HomotopicIn.trans ?_ hpp)).symm
    exact (Path.HomotopicIn.refl (Path.symm_mem (hη a ha))).hcomp
      ((Path.HomotopicIn.symm ⟨hp, hq, hpq⟩).hcomp (Path.HomotopicIn.refl (hη b hb)))
  · have haA : a ∈ A := by simpa using hp 0
    have hbA : b ∈ A := by simpa using hp 1
    have ha := h.subset haA
    have hb := h.subset hbA
    have hpB := fun t => h.subset (hp t)
    have hfa : f a ha = a := (η a ha).target.symm.trans (hη0 a ha haA 1)
    have hfb : f b hb = b := (η b hb).target.symm.trans (hη0 b hb hbA 1)
    have key : ∀ {a' b' : X} (ea : a' = a) (eb : b' = b) (ξ : Path a a') (ζ : Path b b'),
        (∀ t, ξ t = a) → (∀ t, ζ t = b) →
        ∃ q : Path a' b', (∀ t, q t ∈ A) ∧ Φ _ _ q = Φ _ _ p ∧
          (ξ.symm.trans (p.trans ζ)).HomotopicIn B q := by
      intro a' b' ea eb ξ ζ hξ hζ
      subst ea eb
      obtain rfl : ξ = Path.refl _ := Path.ext (funext hξ)
      obtain rfl : ζ = Path.refl _ := Path.ext (funext hζ)
      rw [Path.refl_symm]
      exact ⟨p, hp, rfl, (Path.HomotopicIn.refl_trans'
        (Path.trans_mem hpB fun _ => hb)).trans (Path.HomotopicIn.trans_refl' hpB)⟩
    obtain ⟨q, hq, hΦq, hpq⟩ :=
      key hfa hfb (η a ha) (η b hb) (hη0 a ha haA) (hη0 b hb hbA)
    rw [hval p hpB ha hb q hq hpq, hΦq]

end FarFloer.FibredDetection
