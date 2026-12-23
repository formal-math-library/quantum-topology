import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.Defs

noncomputable section
open CategoryTheory Geometry Geometry.SimplicialComplex Set Topology TensorProduct
open ExtendedSurface ModularFunctor.LabelSet

namespace DijkgraafWitten

variable (n : ℕ) [NeZero n]

namespace GlueAssociativity
open Function

section Idx
variable {Y : ExtendedSurface}

lemma param_eq {i k : Y.boundaryIndex} {s s' : stdPLCircle} (h : Y.param i s = Y.param k s') :
    i = k ∧ s = s' := by
  by_cases hik : i = k
  · subst hik; exact ⟨rfl, Y.param_injective i h⟩
  · exact (Set.disjoint_left.1 (Y.param_disjoint hik) ⟨s, rfl⟩ ⟨s', h.symm⟩).elim

lemma gm_rel {τ : Equiv.Perm Y.boundaryIndex} (hτ : Involutive τ) {i : Y.boundaryIndex}
    (hi : τ i ≠ i)
    (s : stdPLCircle) :
    Y.gluingMap τ (Y.param i s) = Y.gluingMap τ (Y.param (τ i) (stdPLCircle.reflect s)) :=
  Quot.sound ⟨i, ⟨hi, hτ i⟩, s, _, stdPLCircle.reflectLinear_apply (s : Fin (2 + 1) →₀ ℝ), rfl, rfl⟩

lemma gm_fib (hF : Fibre) {τ : Equiv.Perm Y.boundaryIndex} (hτ : Involutive τ)
    {i : Y.boundaryIndex} {s : stdPLCircle} {y' : Y.carrier}
    (h : Y.gluingMap τ (Y.param i s) = Y.gluingMap τ y') :
    y' = Y.param i s ∨ (τ i ≠ i ∧ y' = Y.param (τ i) (stdPLCircle.reflect s)) := by
  rcases (hF Y τ hτ _ _).1 h with h | ⟨k, hk, s', t', ht, h1, h2⟩
  · exact Or.inl h.symm
  · obtain ⟨rfl, rfl⟩ := param_eq h1
    refine Or.inr ⟨hk.1, h2.trans (congrArg _ (Subtype.ext ?_))⟩
    exact ht.trans (stdPLCircle.reflectLinear_apply _).symm

end Idx

section Step1
variable (hF : Fibre) {Y Z₁ Z : ExtendedSurface} {τ τ₁ : Equiv.Perm Y.boundaryIndex}
  {τ₂ : Equiv.Perm Z₁.boundaryIndex} {e₁ : Z₁.carrier ≃ₜ Y.GluedSpace τ₁}
  {e₂ : Z.carrier ≃ₜ Z₁.GluedSpace τ₂} {e : Z.carrier ≃ₜ Y.GluedSpace τ}
  (hτ : Involutive τ) (hτ₁ : Involutive τ₁) (hτ₂ : Involutive τ₂)
  (hq : ∀ y, e₂ (e.symm (Y.gluingMap τ y)) = Z₁.gluingMap τ₂ (e₁.symm (Y.gluingMap τ₁ y)))
  {σ₁ : {i // τ₁ i = i} ≃ Z₁.boundaryIndex}
  (hσ : ∀ i t, e₁ (Z₁.param (σ₁ i) t) = Y.gluingMap τ₁ (Y.param i.1 t))

include hq in
lemma key {y y' : Y.carrier} : Y.gluingMap τ y = Y.gluingMap τ y' ↔
    Z₁.gluingMap τ₂ (e₁.symm (Y.gluingMap τ₁ y)) =
      Z₁.gluingMap τ₂ (e₁.symm (Y.gluingMap τ₁ y')) := by
  rw [← hq, ← hq, e₂.injective.eq_iff, e.symm.injective.eq_iff]

include hσ in
lemma qσ (i : Y.boundaryIndex) (hi : τ₁ i = i) (t : stdPLCircle) :
    e₁.symm (Y.gluingMap τ₁ (Y.param i t)) = Z₁.param (σ₁ ⟨i, hi⟩) t := by
  rw [← hσ ⟨i, hi⟩ t, Homeomorph.symm_apply_apply]

include hF hτ hτ₁ hq in
lemma step1a {i : Y.boundaryIndex} (hi : τ₁ i ≠ i) : τ i = τ₁ i := by
  have h := (key hq).2 (congrArg _ (congrArg _ (gm_rel hτ₁ hi (vtx 0))))
  rcases gm_fib hF hτ h with h' | ⟨_, h'⟩
  · exact absurd (param_eq h').1 hi
  · exact (param_eq h').1.symm

include hF hτ hτ₂ hq hσ in
lemma step1b {i : Y.boundaryIndex} (hi : τ₁ i = i) (hj : τ₂ (σ₁ ⟨i, hi⟩) ≠ σ₁ ⟨i, hi⟩) :
    τ i ≠ i ∧ ∃ h : τ₁ (τ i) = τ i, σ₁ ⟨τ i, h⟩ = τ₂ (σ₁ ⟨i, hi⟩) := by
  obtain ⟨⟨i', hi'1⟩, hi'⟩ := σ₁.surjective (τ₂ (σ₁ ⟨i, hi⟩))
  have h0 : Z₁.gluingMap τ₂ (e₁.symm (Y.gluingMap τ₁ (Y.param i (vtx 0)))) =
      Z₁.gluingMap τ₂ (e₁.symm (Y.gluingMap τ₁ (Y.param i' (stdPLCircle.reflect (vtx 0))))) := by
    rw [qσ hσ i hi, qσ hσ i' hi'1, hi']; exact gm_rel hτ₂ hj _
  rcases gm_fib hF hτ ((key hq).2 h0) with h' | ⟨hne, h'⟩
  · obtain rfl := (param_eq h').1
    exact (hj hi'.symm).elim
  · obtain rfl := (param_eq h').1
    exact ⟨hne, hi'1, hi'⟩

include hF hτ hτ₁ hτ₂ hq hσ in
lemma step1c {i : Y.boundaryIndex} (hi : τ₁ i = i) (hj : τ₂ (σ₁ ⟨i, hi⟩) = σ₁ ⟨i, hi⟩) :
    τ i = i := by
  by_contra hne
  have h := (key hq).1 (gm_rel hτ hne (vtx 0))
  rw [qσ hσ i hi] at h
  rcases gm_fib hF hτ₂ h with h' | ⟨h', _⟩
  · rw [← qσ hσ i hi, e₁.symm.injective.eq_iff] at h'
    rcases gm_fib hF hτ₁ h'.symm with h'' | ⟨h'', _⟩
    · exact hne (param_eq h'').1
    · exact h'' hi
  · exact h' hj

end Step1

section Step2
variable {n} (hF : Fibre) {Y Z₁ : ExtendedSurface} {τ τ₁ : Equiv.Perm Y.boundaryIndex}
  {τ₂ : Equiv.Perm Z₁.boundaryIndex} {Z : LES n} {e₁ : Z₁.carrier ≃ₜ Y.GluedSpace τ₁}
  {e₂ : Z.toExtendedSurface.carrier ≃ₜ Z₁.GluedSpace τ₂}
  {e : Z.toExtendedSurface.carrier ≃ₜ Y.GluedSpace τ}
  (hτ : Involutive τ) (hτ₁ : Involutive τ₁) (hτ₂ : Involutive τ₂)
  (hq : ∀ y, e₂ (e.symm (Y.gluingMap τ y)) = Z₁.gluingMap τ₂ (e₁.symm (Y.gluingMap τ₁ y)))
  {σ₁ : {i // τ₁ i = i} ≃ Z₁.boundaryIndex}
  (hσ : ∀ i t, e₁ (Z₁.param (σ₁ i) t) = Y.gluingMap τ₁ (Y.param i.1 t))

/-- the pairs (m₂, m₁) of labelings of the two-step gluing -/
abbrev Pairs (Y Z₁ : ExtendedSurface) (τ₁ : Equiv.Perm Y.boundaryIndex)
    (τ₂ : Equiv.Perm Z₁.boundaryIndex) (Z : LES n) (e₁ : Z₁.carrier ≃ₜ Y.GluedSpace τ₁)
    (e₂ : Z.toExtendedSurface.carrier ≃ₜ Z₁.GluedSpace τ₂) : Type :=
  Σ m₂ : Z₁.GluingLabelings τ₂ Z e₂, Y.GluingLabelings τ₁ (⟨Z₁, m₂.1⟩ : LES n) e₁

omit [NeZero n] in
include hF hτ hτ₁ hτ₂ hq hσ in
lemma fwd_mem (p : Pairs Y Z₁ τ₁ τ₂ Z e₁ e₂) :
    (∀ i, τ i ≠ i → p.2.1 (τ i) = dual (p.2.1 i)) ∧ ∀ j i, τ i = i →
      (∀ t, e (Z.toExtendedSurface.param j t) = Y.gluingMap τ (Y.param i t)) →
        p.2.1 i = Z.label j := by
  obtain ⟨⟨m₂, a2, b2⟩, ⟨m₁, a1, b1⟩⟩ := p
  dsimp only at b1 ⊢
  refine ⟨fun i hi => ?_, fun k i hi hk => ?_⟩
  · by_cases h1 : τ₁ i = i
    · have hj : τ₂ (σ₁ ⟨i, h1⟩) ≠ σ₁ ⟨i, h1⟩ := fun hj => hi (step1c hF hτ hτ₁ hτ₂ hq hσ h1 hj)
      obtain ⟨-, h1', hσ'⟩ := step1b hF hτ hτ₂ hq hσ h1 hj
      rw [b1 _ _ h1' (hσ ⟨τ i, h1'⟩), b1 _ _ h1 (hσ ⟨i, h1⟩), hσ', a2 _ hj]
    · rw [step1a hF hτ hτ₁ hq h1]; exact a1 i h1
  · have h1 : τ₁ i = i := by
      by_contra h1; exact h1 (step1a hF hτ hτ₁ hq h1 ▸ hi)
    rw [b1 _ _ h1 (hσ ⟨i, h1⟩)]
    by_cases hj : τ₂ (σ₁ ⟨i, h1⟩) = σ₁ ⟨i, h1⟩
    · refine b2 _ _ hj fun t => ?_
      rw [← qσ hσ i h1, ← hq, ← hk t, Homeomorph.symm_apply_apply]
    · exact ((step1b hF hτ hτ₂ hq hσ h1 hj).1 hi).elim

omit [NeZero n] in
include hF hτ hτ₁ hτ₂ hq hσ in
lemma bwd_mem₂ (m : Y.GluingLabelings τ Z e) :
    (∀ j, τ₂ j ≠ j → m.1 (σ₁.symm (τ₂ j)).1 = dual (m.1 (σ₁.symm j).1)) ∧ ∀ k j, τ₂ j = j →
      (∀ t, e₂ (Z.toExtendedSurface.param k t) = Z₁.gluingMap τ₂ (Z₁.param j t)) →
        m.1 (σ₁.symm j).1 = Z.label k := by
  obtain ⟨m, a, b⟩ := m
  refine ⟨fun j hj => ?_, fun k j hj hk => ?_⟩
  · obtain ⟨⟨i, hi⟩, rfl⟩ := σ₁.surjective j
    obtain ⟨hne, h', hσ'⟩ := step1b hF hτ hτ₂ hq hσ hi hj
    simp only [← hσ', Equiv.symm_apply_apply]
    exact a i hne
  · obtain ⟨⟨i, hi⟩, rfl⟩ := σ₁.surjective j
    simp only [Equiv.symm_apply_apply]
    refine b k i (step1c hF hτ hτ₁ hτ₂ hq hσ hi hj) fun t => ?_
    have h := hk t
    rw [← qσ hσ i hi, ← hq] at h
    rw [e₂.injective h, e.apply_symm_apply]

omit [NeZero n] in
include hF hτ hτ₁ hq hσ in
lemma bwd_mem₁ (m : Y.GluingLabelings τ Z e) :
    (∀ i, τ₁ i ≠ i → m.1 (τ₁ i) = dual (m.1 i)) ∧ ∀ j i, τ₁ i = i →
      (∀ t, e₁ (Z₁.param j t) = Y.gluingMap τ₁ (Y.param i t)) → m.1 i = m.1 (σ₁.symm j).1 := by
  obtain ⟨m, a, b⟩ := m
  refine ⟨fun i hi => ?_, fun j i hi hj => ?_⟩
  · have h := step1a hF hτ hτ₁ hq hi
    rw [← h]; exact a i (by rwa [h])
  · have h : σ₁ ⟨i, hi⟩ = j :=
      (param_eq (e₁.injective ((hσ ⟨i, hi⟩ (vtx 0)).trans (hj (vtx 0)).symm))).1
    dsimp only
    rw [← h, Equiv.symm_apply_apply]

/-- (m₂, m₁) ↦ m₁ -/
def labEquiv : Pairs Y Z₁ τ₁ τ₂ Z e₁ e₂ ≃ Y.GluingLabelings τ Z e where
  toFun p := ⟨p.2.1, fwd_mem hF hτ hτ₁ hτ₂ hq hσ p⟩
  invFun m := ⟨⟨fun j => m.1 (σ₁.symm j).1, bwd_mem₂ hF hτ hτ₁ hτ₂ hq hσ m⟩,
    ⟨m.1, bwd_mem₁ hF hτ hτ₁ hq hσ m⟩⟩
  left_inv p := by
    obtain ⟨⟨m₂, hm₂⟩, ⟨m₁, a1, b1⟩⟩ := p
    have h : (fun j => m₁ (σ₁.symm j).1) = m₂ := funext fun j =>
      b1 j _ (σ₁.symm j).2 fun t => by rw [← hσ, Equiv.apply_symm_apply]
    subst h
    rfl
  right_inv m := rfl

omit [NeZero n] in
lemma labEquiv_apply (p : Pairs Y Z₁ τ₁ τ₂ Z e₁ e₂) :
    (labEquiv hF hτ hτ₁ hτ₂ hq hσ p).1 = p.2.1 := rfl

end Step2

section Step3

lemma finGL (h1 : SurfTop) (Y : ExtendedSurface) (τ : Equiv.Perm Y.boundaryIndex) (Z : LES n)
    (e : Z.toExtendedSurface.carrier ≃ₜ Y.GluedSpace τ) : Finite (Y.GluingLabelings τ Z e) := by
  have : Finite Y.boundaryIndex := (h1 Y).2.2.2.1
  exact Subtype.finite

variable {n} in
lemma glueBack_val (hm : GlueMem n) {Y : ExtendedSurface} {τ : Equiv.Perm Y.boundaryIndex}
    {Z : LES n} (e : Z.toExtendedSurface.carrier ≃ₜ Y.GluedSpace τ)
    (he : Y.IsGluingVia τ Z.toExtendedSurface e) [Fintype (Y.GluingLabelings τ Z e)]
    (x : DirectSum (Y.GluingLabelings τ Z e) fun m => Vsp n ⟨Y, m.1⟩) :
    (glueBack hm e he x).1 = ∑ m, res (qmap Y τ Z.toExtendedSurface e) (x m).1 := by
  classical
  conv_lhs => rw [← DirectSum.sum_univ_of x]
  rw [map_sum, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← DirectSum.lof_eq_of ℂ]
  unfold glueBack
  erw [DirectSum.toModule_lof]
  rfl

lemma mem_of_eq {Y : ExtendedSurface} {l l' : Y.boundaryIndex → Lab n} (h : l = l')
    {φ : Coc (ZMod n) Y.carrier → ℂ} (hφ : φ ∈ Vsp n ⟨Y, l⟩) : φ ∈ Vsp n ⟨Y, l'⟩ := h ▸ hφ

end Step3

end GlueAssociativity

namespace GlueAssociativity
theorem glueAssoc (h1 : SurfTop) (h2 : Fibre) (h3 : GlueIdx) (hm : GlueMem n)
    (hb : GlueBij n hm) : GlueAssoc n hm := by
  intro Y Z₁ τ τ₁ τ₂ Z e₁ he₁ e₂ he₂ e he hq β γ hβγ m₂ β₁ hβ₁ m₁ m hmm
  classical
  choose σ₁ hσ using h3 Y τ₁ Z₁ e₁ he₁
  choose E hE using (⟨labEquiv h2 he.1 he₁.1 he₂.1 hq hσ,
      labEquiv_apply h2 he.1 he₁.1 he₂.1 hq hσ⟩ :
    ∃ E : Pairs Y Z₁ τ₁ τ₂ Z e₁ e₂ ≃ Y.GluingLabelings τ Z e, ∀ p, (E p).1 = p.2.1)
  have := fun (Y' : ExtendedSurface) τ' (Z' : LES n) e' => finGL n h1 Y' τ' Z' e'
  let _ : ∀ (Y' : ExtendedSurface) (τ' : Equiv.Perm Y'.boundaryIndex) (Z' : LES n)
      (e' : Z'.toExtendedSurface.carrier ≃ₜ Y'.GluedSpace τ'),
      Fintype (Y'.GluingLabelings τ' Z' e') := fun _ _ _ _ => Fintype.ofFinite _
  have hqc : qmap Y τ Z.toExtendedSurface e =
      (qmap Z₁ τ₂ Z.toExtendedSurface e₂).comp (qmap Y τ₁ Z₁ e₁) := ContinuousMap.ext fun y => by
    show e.symm (Y.gluingMap τ y) = e₂.symm (Z₁.gluingMap τ₂ (e₁.symm (Y.gluingMap τ₁ y)))
    rw [← hq y, Homeomorph.symm_apply_apply]
  choose B hB using fun m₂' : Z₁.GluingLabelings τ₂ Z e₂ =>
    (hb Y τ₁ ⟨Z₁, m₂'.1⟩ e₁ he₁).2 (γ m₂')
  have hB₁ : β₁ = B m₂ := (hb Y τ₁ ⟨Z₁, m₂.1⟩ e₁ he₁).1 (hβ₁.trans (hB m₂).symm)
  have hl : ∀ m, ((E.symm m).2).1 = m.1 := fun m => by rw [← hE, E.apply_symm_apply]
  have hmem : ∀ m, (B (E.symm m).1 (E.symm m).2).1 ∈ Vsp n ⟨Y, m.1⟩ := fun m =>
    mem_of_eq n (hl m) (B (E.symm m).1 (E.symm m).2).2
  let β0 : DirectSum (Y.GluingLabelings τ Z e) fun m => Vsp n ⟨Y, m.1⟩ :=
    DFinsupp.equivFunOnFintype.symm fun m => ⟨_, hmem m⟩
  have hβ0m : ∀ m, (β0 m).1 = (B (E.symm m).1 (E.symm m).2).1 := fun m => rfl
  have hstep : ∀ m₂', ∑ m₁', res (qmap Y τ Z.toExtendedSurface e) (B m₂' m₁').1 =
      res (qmap Z₁ τ₂ Z.toExtendedSurface e₂) (γ m₂').1 := fun m₂' => by
    have h := glueBack_val hm (Y := Y) (τ := τ₁) (Z := (⟨Z₁, m₂'.1⟩ : LES n)) e₁ he₁ (B m₂')
    have h' : (glueBack hm (Z := (⟨Z₁, m₂'.1⟩ : LES n)) e₁ he₁ (B m₂')).1 = (γ m₂').1 :=
      congrArg Subtype.val (hB m₂')
    calc ∑ m₁', res (qmap Y τ Z.toExtendedSurface e) (B m₂' m₁').1
        = ∑ m₁', res (qmap Z₁ τ₂ Z.toExtendedSurface e₂)
            (res (qmap Y τ₁ Z₁ e₁) (B m₂' m₁').1) :=
          Finset.sum_congr rfl fun m₁' _ =>
            (congrArg (fun f => res f (B m₂' m₁').1) hqc).trans (res_comp _ _ _)
      _ = res (qmap Z₁ τ₂ Z.toExtendedSurface e₂)
            (∑ m₁', res (qmap Y τ₁ Z₁ e₁) (B m₂' m₁').1) := (map_sum _ _ _).symm
      _ = res (qmap Z₁ τ₂ Z.toExtendedSurface e₂) (γ m₂').1 :=
          congrArg (res (qmap Z₁ τ₂ Z.toExtendedSurface e₂)) (h.symm.trans h')
  have h0 : glueBack hm e he β0 = glueBack hm e he β := by
    apply Subtype.ext
    calc (glueBack hm e he β0).1
        = ∑ m, res (qmap Y τ Z.toExtendedSurface e) (β0 m).1 := glueBack_val hm e he β0
      _ = ∑ p : Pairs Y Z₁ τ₁ τ₂ Z e₁ e₂,
            res (qmap Y τ Z.toExtendedSurface e) (B p.1 p.2).1 :=
          (Finset.sum_congr rfl fun m _ =>
            congrArg (res (qmap Y τ Z.toExtendedSurface e)) (hβ0m m)).trans
            (Equiv.sum_comp E.symm (fun p : Pairs Y Z₁ τ₁ τ₂ Z e₁ e₂ =>
              res (qmap Y τ Z.toExtendedSurface e) (B p.1 p.2).1))
      _ = ∑ m₂', ∑ m₁', res (qmap Y τ Z.toExtendedSurface e) (B m₂' m₁').1 :=
          Fintype.sum_sigma'
            (α := fun m₂' : Z₁.GluingLabelings τ₂ Z e₂ =>
              Y.GluingLabelings τ₁ (⟨Z₁, m₂'.1⟩ : LES n) e₁)
            (fun a b => res (qmap Y τ Z.toExtendedSurface e) (B a b).1)
      _ = ∑ m₂', res (qmap Z₁ τ₂ Z.toExtendedSurface e₂) (γ m₂').1 :=
          Finset.sum_congr rfl fun m₂' _ => hstep m₂'
      _ = (glueBack hm e₂ he₂ γ).1 := (glueBack_val hm e₂ he₂ γ).symm
      _ = (glueBack hm e he β).1 := congrArg Subtype.val hβγ.symm
  have hβ0 : β0 = β := (hb Y τ Z e he).1 h0
  have hEm : E.symm m = ⟨m₂, m₁⟩ := E.symm_apply_eq.2 (Subtype.ext ((hE _).trans hmm).symm)
  calc (β₁ m₁).1 = (B m₂ m₁).1 := congrArg (fun x => (x m₁).1) hB₁
    _ = (B (E.symm m).1 (E.symm m).2).1 := by
        let F : Pairs Y Z₁ τ₁ τ₂ Z e₁ e₂ → Coc (ZMod n) Y.carrier → ℂ := fun p => (B p.1 p.2).1
        exact congrArg F hEm.symm
    _ = (β0 m).1 := (hβ0m m).symm
    _ = (β m).1 := congrArg (fun x => (x m).1) hβ0

end GlueAssociativity

end DijkgraafWitten
