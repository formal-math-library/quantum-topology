import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.Defs

noncomputable section
open CategoryTheory Geometry Geometry.SimplicialComplex Set Topology TensorProduct
open ExtendedSurface ModularFunctor.LabelSet

namespace DijkgraafWitten

variable (n : ℕ) [NeZero n]

namespace AverageGlue

section Gen
variable {A : Type} [AddCommGroup A] {X : Type} [TopologicalSpace X]

lemma mem_gauge {P : Set X} {ρ : Coc A X} :
    ρ ∈ gauge A P ↔ ∃ g : X → A, (∀ x ∈ P, g x = 0) ∧ cob g = ρ := by
  rw [gauge, AddSubgroup.mem_map]; rfl

lemma mem_Gam {P : Set X} {g : X → A} : g ∈ Gam A P ↔ (∀ x ∈ P, g x = 0) ∧ cob g = 0 := by
  rw [Gam, AddSubgroup.mem_inf, AddMonoidHom.mem_ker]; rfl

/-- a function invariant under gauge A P is constant on classes -/
lemma inv_of_eq {P : Set X} {G : Coc A X → ℂ} (hG : ∀ ρ, ∀ g ∈ vanish A P, G (ρ + cob g) = G ρ)
    {ρ ρ' : Coc A X} (h : (ρ : Bun A X P) = ρ') : G ρ = G ρ' := by
  obtain ⟨g, hg, hcob⟩ := mem_gauge.1 (QuotientAddGroup.eq.1 h)
  have : ρ' = ρ + cob g := by rw [hcob]; abel
  rw [this, hG ρ g hg]

lemma inv_out {P : Set X} {G : Coc A X → ℂ} (hG : ∀ ρ, ∀ g ∈ vanish A P, G (ρ + cob g) = G ρ)
    (ρ : Coc A X) : G (Quotient.out (ρ : Bun A X P)) = G ρ :=
  inv_of_eq hG (QuotientAddGroup.out_eq' _)

end Gen

section Glue
variable {A : Type} [AddCommGroup A] {Y : ExtendedSurface} {τ : Equiv.Perm Y.boundaryIndex}
  {Z : ExtendedSurface} (e : Z.carrier ≃ₜ Y.GluedSpace τ)

lemma qmap_apply (y : Y.carrier) : qmap Y τ Z e y = e.symm (Y.gluingMap τ y) := rfl

lemma qmap_surj : Function.Surjective (qmap Y τ Z e) := by
  intro z
  obtain ⟨y, hy⟩ := Quot.exists_rep (e z)
  exact ⟨y, by rw [qmap_apply]; exact e.symm_apply_eq.2 hy⟩

lemma gauge_le : gauge A (qmap Y τ Z e '' marks Y) ≤
    (gauge A (marks Y)).comap (pull (qmap Y τ Z e)) := by
  intro ρ hρ
  obtain ⟨g, hg, rfl⟩ := mem_gauge.1 hρ
  exact mem_gauge.2 ⟨g ∘ qmap Y τ Z e, fun y hy => hg _ ⟨y, hy, rfl⟩, (pull_cob _ _).symm⟩

/-- the map induced by q^* on classes of bundles -/
def jmap : Bun A Z.carrier (qmap Y τ Z e '' marks Y) →+ Bun A Y.carrier (marks Y) :=
  QuotientAddGroup.map _ _ (pull (qmap Y τ Z e)) (gauge_le e)

lemma jmap_mk (ρ : Coc A Z.carrier) :
    jmap e (ρ : Bun A Z.carrier (qmap Y τ Z e '' marks Y)) =
      (pull (qmap Y τ Z e) ρ : Bun A Y.carrier (marks Y)) := rfl

lemma jmap_inj (h3 : GlueExact A) (he : Y.IsGluingVia τ Z e) :
    Function.Injective (jmap (A := A) e) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  induction x using QuotientAddGroup.induction_on with
  | H ρ' =>
  rw [jmap_mk, QuotientAddGroup.eq_zero_iff] at hx
  obtain ⟨g, hg, hcob⟩ := mem_gauge.1 hx
  obtain ⟨g', hρ', hg'⟩ := (h3 Y τ Z e he).2.2 ρ' g hcob.symm fun i _ => by
    rw [hg _ ⟨τ i, rfl⟩, hg _ ⟨i, rfl⟩]
  refine (QuotientAddGroup.eq_zero_iff _).2 (mem_gauge.2 ⟨g', ?_, hρ'.symm⟩)
  rintro _ ⟨y, hy, rfl⟩
  rw [hg', hg y hy]

/-- Gam for q '' marks Y is Gam for marks Y, by composing with q -/
def gamEquiv (h3 : GlueExact A) (he : Y.IsGluingVia τ Z e) :
    Gam A (qmap Y τ Z e '' marks Y) ≃ Gam A (marks Y) :=
  Equiv.ofBijective (fun g => ⟨g.1 ∘ qmap Y τ Z e, mem_Gam.2
    ⟨fun y hy => (mem_Gam.1 g.2).1 _ ⟨y, hy, rfl⟩,
      by rw [← pull_cob, (mem_Gam.1 g.2).2, map_zero]⟩⟩)
    ⟨fun g g' h => Subtype.ext ((qmap_surj e).injective_comp_right
        (congrArg Subtype.val h)),
      fun g => by
        obtain ⟨hg0, hgc⟩ := mem_Gam.1 g.2
        obtain ⟨g', hg'c, hg'⟩ := (h3 Y τ Z e he).2.2 0 g.1 (by rw [map_zero, hgc])
          fun i _ => by rw [hg0 _ ⟨τ i, rfl⟩, hg0 _ ⟨i, rfl⟩]
        refine ⟨⟨g', mem_Gam.2 ⟨?_, hg'c.symm⟩⟩, Subtype.ext (funext hg')⟩
        rintro _ ⟨y, hy, rfl⟩
        rw [hg', hg0 y hy]⟩

end Glue

section Fib
variable {Y : ExtendedSurface} {τ : Equiv.Perm Y.boundaryIndex} {Z : ExtendedSurface}
  (e : Z.carrier ≃ₜ Y.GluedSpace τ)

lemma idx_eq {i j : Y.boundaryIndex} {s t : stdPLCircle} (h : Y.param i s = Y.param j t) :
    i = j := by
  by_contra hij
  exact Set.disjoint_left.1 (Y.param_disjoint hij) ⟨s, rfl⟩ ⟨t, h.symm⟩

lemma q_bp_eq (h6 : Fibre) (he : Y.IsGluingVia τ Z e) {i k : Y.boundaryIndex}
    (h : qmap Y τ Z e (bp Y i) = qmap Y τ Z e (bp Y k)) : i = k ∨ (τ i ≠ i ∧ k = τ i) := by
  rcases (h6 Y τ he.1 _ _).1 (e.symm.injective h) with h' | ⟨i', hi', s, t, _, hs, ht⟩
  · exact Or.inl (idx_eq h')
  · obtain rfl := idx_eq hs
    exact Or.inr ⟨hi'.1, idx_eq ht⟩

lemma q_bp_tau (h6 : Fibre) (he : Y.IsGluingVia τ Z e) {i : Y.boundaryIndex} (hi : τ i ≠ i) :
    qmap Y τ Z e (bp Y (τ i)) = qmap Y τ Z e (bp Y i) := by
  refine congrArg e.symm ((h6 Y τ he.1 _ _).2 (Or.inr ⟨i, ⟨hi, he.1 i⟩, vtx 0, vtx 0, ?_, rfl, rfl⟩)).symm
  show Finsupp.single 0 1 = Finsupp.equivMapDomain _ (Finsupp.single 0 1)
  rw [Finsupp.equivMapDomain_single]
  rfl

lemma bp_fixed {σ : {i // τ i = i} ≃ Z.boundaryIndex}
    (hσ : ∀ i t, e (Z.param (σ i) t) = Y.gluingMap τ (Y.param i.1 t)) (i : {i // τ i = i}) :
    bp Z (σ i) = qmap Y τ Z e (bp Y i.1) := by
  rw [qmap_apply, bp, bp, ← hσ, Homeomorph.symm_apply_apply]

lemma marks_sub (h5 : GlueIdx) (he : Y.IsGluingVia τ Z e) :
    marks Z ⊆ qmap Y τ Z e '' marks Y := by
  obtain ⟨σ, hσ⟩ := h5 Y τ Z e he
  rintro _ ⟨j, rfl⟩
  exact ⟨_, ⟨(σ.symm j).1, rfl⟩, by rw [← bp_fixed e hσ, σ.apply_symm_apply]⟩

lemma not_marks (h5 : GlueIdx) (h6 : Fibre) (he : Y.IsGluingVia τ Z e) {i : Y.boundaryIndex} :
    qmap Y τ Z e (bp Y i) ∉ marks Z ↔ τ i ≠ i := by
  obtain ⟨σ, hσ⟩ := h5 Y τ Z e he
  constructor
  · intro h hi
    exact h ⟨σ ⟨i, hi⟩, bp_fixed e hσ _⟩
  · rintro hi ⟨j, hj⟩
    rw [← σ.apply_symm_apply j, bp_fixed e hσ] at hj
    have hk := (σ.symm j).2
    rcases q_bp_eq e h6 he hj with h | ⟨hne, _⟩
    · exact hi (h ▸ hk)
    · exact hne hk

lemma ncard_diff (h5 : GlueIdx) (h6 : Fibre) (he : Y.IsGluingVia τ Z e)
    (C : Set Y.boundaryIndex) (hC : ∀ i, τ i ≠ i → (i ∈ C ↔ τ i ∉ C)) (hCτ : ∀ i ∈ C, τ i ≠ i) :
    (qmap Y τ Z e '' marks Y \ marks Z).ncard = Nat.card C := by
  rw [← Nat.card_coe_set_eq]
  symm
  refine Nat.card_congr (Equiv.ofBijective (fun i => ⟨qmap Y τ Z e (bp Y i.1),
    ⟨_, ⟨i.1, rfl⟩, rfl⟩, (not_marks e h5 h6 he).2 (hCτ _ i.2)⟩) ⟨?_, ?_⟩)
  · rintro ⟨i, hi⟩ ⟨i', hi'⟩ h
    rcases q_bp_eq e h6 he (congrArg Subtype.val h) with h' | ⟨hne, h'⟩
    · exact Subtype.ext h'
    · exact absurd (h' ▸ hi') ((hC i hne).1 hi)
  · rintro ⟨_, ⟨_, ⟨k, rfl⟩, rfl⟩, hz⟩
    have hk := (not_marks e h5 h6 he).1 hz
    by_cases hkC : k ∈ C
    · exact ⟨⟨k, hkC⟩, rfl⟩
    · have : τ k ∈ C := by
        by_contra h
        exact hkC ((hC k hk).2 h)
      exact ⟨⟨τ k, this⟩, Subtype.ext (q_bp_tau e h6 he hk)⟩

end Fib

end AverageGlue

namespace AverageGlue
theorem avgPull (_h1 : SurfTop) (h2 : BunFinite (ZMod n)) (h3 : GlueExact (ZMod n))
    (_h4 : GlueInj (ZMod n)) : AvgPull n := by
  intro Y τ Z e he
  have := (h2 Y).1
  have hfin : Finite (Bun (ZMod n) Z.carrier (qmap Y τ Z e '' marks Y)) :=
    Finite.of_injective _ (jmap_inj e h3 he)
  refine ⟨hfin, fun F hF hsupp => ?_⟩
  have hF' : ∀ ρ, ∀ g ∈ vanish (ZMod n) (marks Y), F (ρ + cob g) = F ρ :=
    fun ρ g hg => hF ρ g fun i => hg _ ⟨i, rfl⟩
  classical
  let _ := Fintype.ofFinite (Bun (ZMod n) Z.carrier (qmap Y τ Z e '' marks Y))
  let _ := Fintype.ofFinite (Bun (ZMod n) Y.carrier (marks Y))
  rw [avg, avgP, avgP, Nat.card_congr (gamEquiv e h3 he), finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype]
  congr 1
  refine Fintype.sum_of_injective _ (jmap_inj e h3 he) _ _ (fun y hy => ?_) (fun x => ?_)
  · by_contra h0
    obtain ⟨ρ', g, hg, hρ⟩ := (h3 Y τ Z e he).2.1 (Quotient.out y) fun i hi => by
      by_contra hne
      exact h0 (hsupp _ i hi hne)
    refine hy ⟨(ρ' : Bun (ZMod n) Z.carrier _), ?_⟩
    rw [jmap_mk, ← QuotientAddGroup.out_eq' y, hρ]
    exact (QuotientAddGroup.eq.2 (mem_gauge.2 ⟨g, fun x hx => by
      obtain ⟨i, rfl⟩ := hx; exact hg i, by abel⟩))
  · rw [res_apply]
    refine inv_of_eq hF' ?_
    rw [← jmap_mk, QuotientAddGroup.out_eq', QuotientAddGroup.out_eq']
end AverageGlue

namespace AverageGlue
theorem avgGlue (h1 : SurfTop) (h2 : BunFinite (ZMod n)) (h5 : GlueIdx) (h6 : Fibre)
    (h7 : AvgAddMarks n) (h8 : AvgPull n) : AvgGlue n := by
  intro Y τ Z e he C hC hCτ F hF hFZ hsupp
  obtain ⟨hfin, hpull⟩ := h8 Y τ Z e he
  have := (h1 Y).2.2.2.1
  have hdf : (qmap Y τ Z e '' marks Y \ marks Z).Finite :=
    ((Set.finite_range (bp Y)).image _).sdiff
  have hinv : ∀ ρ, ∀ g ∈ vanish (ZMod n) (marks Z),
      res (qmap Y τ Z e) F (ρ + cob g) = res (qmap Y τ Z e) F ρ := fun ρ g hg => by
    rw [res_apply, res_apply, map_add, pull_cob]
    exact hFZ _ g fun j => hg _ ⟨j, rfl⟩
  change avgP (marks Z) (res (qmap Y τ Z e) F) = _
  rw [h7 Z.carrier (marks Z) _ (marks_sub e h5 he) hdf hfin (h2 Z).2 _ hinv,
    hpull F hF hsupp, ncard_diff e h5 h6 he C hC hCτ]

end AverageGlue

end DijkgraafWitten
