import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.Defs

noncomputable section
open CategoryTheory Geometry Geometry.SimplicialComplex Set Topology TensorProduct
open ExtendedSurface ModularFunctor.LabelSet

namespace DijkgraafWitten

variable (n : ℕ) [NeZero n]

namespace GlueNaturality
open scoped Classical

variable {n}

lemma param_idx {Y : ExtendedSurface} {a b : Y.boundaryIndex} {s t : stdPLCircle}
    (h : Y.param a s = Y.param b t) : a = b := by
  by_contra hab
  exact Set.disjoint_left.1 (Y.param_disjoint hab) ⟨s, rfl⟩ ⟨t, h.symm⟩

lemma vtx0_swap (k : Fin (2 + 1)) :
    (vtx 0 : Fin (2 + 1) →₀ ℝ) (Equiv.swap 1 2 k) = (vtx 0 : Fin (2 + 1) →₀ ℝ) k := by
  show (Finsupp.single (0 : Fin (2 + 1)) (1 : ℝ)) (Equiv.swap 1 2 k) = Finsupp.single 0 1 k
  rw [Finsupp.single_apply, Finsupp.single_apply]
  fin_cases k <;> simp [Equiv.swap_apply_of_ne_of_ne]

/-- the base points of the two circles of a glued pair are identified -/
lemma q_pair {Y : ExtendedSurface} (τ : Equiv.Perm Y.boundaryIndex) {a : Y.boundaryIndex}
    (ha : τ a ≠ a) (hτ : τ (τ a) = a) :
    Y.gluingMap τ (bp Y a) = Y.gluingMap τ (bp Y (τ a)) := by
  show Quot.mk _ _ = Quot.mk _ _
  refine Quot.sound ⟨a, ⟨ha, hτ⟩, vtx 0, vtx 0, ?_, rfl, rfl⟩
  ext k
  rw [Finsupp.equivMapDomain_apply, Equiv.symm_swap, vtx0_swap]

/-- base points of distinct circles are identified only along a glued pair -/
lemma pair_of_q {Y : ExtendedSurface} {τ : Equiv.Perm Y.boundaryIndex} (h3 : Fibre)
    (hτ : Function.Involutive τ) {a b : Y.boundaryIndex} (hab : a ≠ b)
    (h : Y.gluingMap τ (bp Y a) = Y.gluingMap τ (bp Y b)) : τ a = b := by
  rcases (h3 Y τ hτ _ _).1 h with h' | ⟨l, -, s, t, -, hs, ht⟩
  · exact absurd (param_idx h') hab
  · obtain rfl := param_idx hs
    obtain rfl := param_idx ht
    rfl

lemma q_bp_iff {Y : ExtendedSurface} {τ : Equiv.Perm Y.boundaryIndex} (h3 : Fibre)
    (hτ : Function.Involutive τ) {a b : Y.boundaryIndex} (hab : a ≠ b) :
    Y.gluingMap τ (bp Y a) = Y.gluingMap τ (bp Y b) ↔ τ a = b :=
  ⟨pair_of_q h3 hτ hab, by rintro rfl; exact q_pair τ (Ne.symm hab) (hτ a)⟩

section Sig
variable {Y Y' : ExtendedSurface} (h : Y.carrier ≃ₜ Y'.carrier)

/-- the circle of Y' onto which h carries a circle of Y -/
def sig (hp : MapsParam Y Y' h) (i : Y.boundaryIndex) : Y'.boundaryIndex := (hp i).choose

lemma sig_spec (hp : MapsParam Y Y' h) (i : Y.boundaryIndex) (t : stdPLCircle) :
    h (Y.param i t) = Y'.param (sig h hp i) t := (hp i).choose_spec t

/-- the bijection of circles induced by h -/
def sigE (hp : MapsParam Y Y' h) (h2 : HomeoBdry) : Y.boundaryIndex ≃ Y'.boundaryIndex where
  toFun := sig h hp
  invFun := sig h.symm (h2 Y Y' h hp)
  left_inv i := by
    have := sig_spec h.symm (h2 Y Y' h hp) (sig h hp i) (vtx 0)
    rw [← sig_spec h hp, Homeomorph.symm_apply_apply] at this
    exact (param_idx this).symm
  right_inv j := by
    have := sig_spec h hp (sig h.symm (h2 Y Y' h hp) j) (vtx 0)
    rw [← sig_spec h.symm (h2 Y Y' h hp), Homeomorph.apply_symm_apply] at this
    exact (param_idx this).symm

lemma sigE_spec (hp : MapsParam Y Y' h) (h2 : HomeoBdry) (i : Y.boundaryIndex)
    (t : stdPLCircle) : h (Y.param i t) = Y'.param (sigE h hp h2 i) t := sig_spec h hp i t

end Sig

section Nat
variable {Y Y' : ExtendedSurface} {τ : Equiv.Perm Y.boundaryIndex}
  {τ' : Equiv.Perm Y'.boundaryIndex} {Z Z' : LES n}
  {e : Z.toExtendedSurface.carrier ≃ₜ Y.GluedSpace τ}
  {e' : Z'.toExtendedSurface.carrier ≃ₜ Y'.GluedSpace τ'}
  {h : Y.carrier ≃ₜ Y'.carrier}
  {hg : Z.toExtendedSurface.carrier ≃ₜ Z'.toExtendedSurface.carrier}

omit [NeZero n] in
lemma q_iff (hsq : ∀ y, e' (hg (e.symm (Y.gluingMap τ y))) = Y'.gluingMap τ' (h y))
    (y y' : Y.carrier) :
    Y.gluingMap τ y = Y.gluingMap τ y' ↔ Y'.gluingMap τ' (h y) = Y'.gluingMap τ' (h y') := by
  rw [← hsq, ← hsq]
  constructor
  · intro hy; rw [hy]
  · intro hy; exact e.symm.injective (hg.injective (e'.injective hy))

omit [NeZero n] in
lemma tau_iff (h2 : HomeoBdry) (h3 : Fibre) (hp : MapsParam Y Y' h)
    (hτ : Function.Involutive τ) (hτ' : Function.Involutive τ')
    (hsq : ∀ y, e' (hg (e.symm (Y.gluingMap τ y))) = Y'.gluingMap τ' (h y))
    {i k : Y.boundaryIndex} (hik : i ≠ k) :
    τ i = k ↔ τ' (sigE h hp h2 i) = sigE h hp h2 k := by
  rw [← q_bp_iff h3 hτ hik, ← q_bp_iff h3 hτ' ((sigE h hp h2).injective.ne hik),
    q_iff hsq]
  simp only [bp, sigE_spec h hp h2]

omit [NeZero n] in
/-- step 1: σ ∘ τ = τ' ∘ σ -/
lemma sig_tau (h2 : HomeoBdry) (h3 : Fibre) (hp : MapsParam Y Y' h)
    (hτ : Function.Involutive τ) (hτ' : Function.Involutive τ')
    (hsq : ∀ y, e' (hg (e.symm (Y.gluingMap τ y))) = Y'.gluingMap τ' (h y))
    (i : Y.boundaryIndex) : sigE h hp h2 (τ i) = τ' (sigE h hp h2 i) := by
  by_cases hi : τ i = i
  · rw [hi]
    by_contra hne
    have hk : sigE h hp h2 ((sigE h hp h2).symm (τ' (sigE h hp h2 i))) =
        τ' (sigE h hp h2 i) := (sigE h hp h2).apply_symm_apply _
    have hik : i ≠ (sigE h hp h2).symm (τ' (sigE h hp h2 i)) := fun hik =>
      hne (by rw [← hk, ← hik])
    have := (tau_iff h2 h3 hp hτ hτ' hsq hik).2 hk.symm
    rw [hi] at this
    exact hik this
  · exact ((tau_iff h2 h3 hp hτ hτ' hsq (Ne.symm hi)).1 rfl).symm

variable (n) in
/-- step 2: precomposition with σ carries the labelings for Y' to the labelings for Y -/
def Psi (h2 : HomeoBdry) (h3 : Fibre) (hp : MapsParam Y Y' h) (hml : MapsLabels n Z Z' hg)
    (he : Y.IsGluingVia τ Z.toExtendedSurface e) (he' : Y'.IsGluingVia τ' Z'.toExtendedSurface e')
    (hsq : ∀ y, e' (hg (e.symm (Y.gluingMap τ y))) = Y'.gluingMap τ' (h y)) :
    Y'.GluingLabelings τ' Z' e' ≃ Y.GluingLabelings τ Z e where
  toFun m := ⟨m.1 ∘ sigE h hp h2, by
    have hst := sig_tau h2 h3 hp he.1 he'.1 hsq
    refine ⟨fun i hi => ?_, fun j i hi hji => ?_⟩
    · simp only [Function.comp_apply]
      rw [hst]
      exact m.2.1 _ (by rw [← hst]; exact (sigE h hp h2).injective.ne hi)
    · obtain ⟨j', hj', hl⟩ := hml j
      simp only [Function.comp_apply]
      rw [← hl]
      refine m.2.2 j' _ (by rw [← hst, hi]) fun t => ?_
      rw [← hj', (e.eq_symm_apply).2 (hji t), hsq, sigE_spec h hp h2]⟩
  invFun m := ⟨m.1 ∘ (sigE h hp h2).symm, by
    have hst := sig_tau h2 h3 hp he.1 he'.1 hsq
    refine ⟨fun j hj => ?_, fun j' k hk hjk => ?_⟩
    · obtain ⟨i, rfl⟩ := (sigE h hp h2).surjective j
      simp only [Function.comp_apply]
      rw [← hst, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact m.2.1 i fun hi => hj (by rw [← hst, hi])
    · obtain ⟨i, rfl⟩ := (sigE h hp h2).surjective k
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
      have hi : τ i = i := (sigE h hp h2).injective (by rw [hst, hk])
      obtain ⟨j, hj⟩ := h2 _ _ hg (fun j => ⟨(hml j).choose, (hml j).choose_spec.1⟩) j'
      obtain ⟨j'', hj'', hl⟩ := hml j
      have hjj : j' = j'' := param_idx (t := vtx 0) (by
        rw [← hj'', ← hj, Homeomorph.apply_symm_apply])
      rw [hjj, hl]
      refine m.2.2 j i hi fun t => ?_
      apply e.symm.injective
      rw [e.symm_apply_apply]
      apply hg.injective
      apply e'.injective
      rw [hsq, sigE_spec h hp h2, ← hjk t, ← hj t, Homeomorph.apply_symm_apply]⟩
  left_inv m := Subtype.ext (funext fun j => by simp)
  right_inv m := Subtype.ext (funext fun i => by simp)

omit [NeZero n] in
lemma res_sq (hsq : ∀ y, e' (hg (e.symm (Y.gluingMap τ y))) = Y'.gluingMap τ' (h y))
    (φ : Coc (ZMod n) Y.carrier → ℂ) :
    res (homC hg) (res (qmap Y τ Z.toExtendedSurface e) φ) =
      res (qmap Y' τ' Z'.toExtendedSurface e') (res (homC h) φ) := by
  have hcomp : (qmap Y' τ' Z'.toExtendedSurface e').comp (homC h) =
      (homC hg).comp (qmap Y τ Z.toExtendedSurface e) := ContinuousMap.ext fun y => by
    show e'.symm (Y'.gluingMap τ' (h y)) = hg (e.symm (Y.gluingMap τ y))
    rw [← hsq, e'.symm_apply_apply]
  rw [← res_comp, ← res_comp, hcomp]

lemma glueBack_of (hm : GlueMem n) {Y : ExtendedSurface} {τ : Equiv.Perm Y.boundaryIndex}
    {Z : LES n} (e : Z.toExtendedSurface.carrier ≃ₜ Y.GluedSpace τ)
    (he : Y.IsGluingVia τ Z.toExtendedSurface e)
    (m : Y.GluingLabelings τ Z e) (y : Vsp n ⟨Y, m.1⟩) :
    (glueBack hm e he (DirectSum.of _ m y)).1 = res (qmap Y τ Z.toExtendedSurface e) y.1 := by
  rw [glueBack, ← DirectSum.lof_eq_of ℂ, DirectSum.toModule_lof]
  rfl

lemma glueBack_val (hm : GlueMem n) {Y : ExtendedSurface} {τ : Equiv.Perm Y.boundaryIndex}
    {Z : LES n} (e : Z.toExtendedSurface.carrier ≃ₜ Y.GluedSpace τ)
    (he : Y.IsGluingVia τ Z.toExtendedSurface e) [Fintype (Y.GluingLabelings τ Z e)]
    (x : DirectSum (Y.GluingLabelings τ Z e) fun m => Vsp n ⟨Y, m.1⟩) :
    (glueBack hm e he x).1 = ∑ m, res (qmap Y τ Z.toExtendedSurface e) (x m).1 := by
  calc (glueBack hm e he x).1 = (glueBack hm e he (∑ m, DirectSum.of _ m (x m))).1 := by
        rw [DirectSum.sum_univ_of]
    _ = ∑ m, (glueBack hm e he (DirectSum.of _ m (x m))).1 := by
        simp only [map_sum, Submodule.coe_sum]
    _ = _ := Finset.sum_congr rfl fun m _ => glueBack_of hm e he m (x m)

end Nat

end GlueNaturality

namespace GlueNaturality
theorem glueNat (h1 : SurfTop) (h2 : HomeoBdry) (h3 : Fibre) (h4 : MapMem n)
    (hm : GlueMem n) (hb : GlueBij n hm) : GlueNat n hm := by
  intro Y Y' τ τ' Z Z' e he e' he' h hg hp hml hsq β β' hβ m m' hmm
  have : Finite Y.boundaryIndex := (h1 Y).2.2.2.1
  have : Finite Y'.boundaryIndex := (h1 Y').2.2.2.1
  have : Finite (Y.GluingLabelings τ Z e) := Subtype.finite
  have : Finite (Y'.GluingLabelings τ' Z' e') := Subtype.finite
  let : Fintype (Y.GluingLabelings τ Z e) := Fintype.ofFinite _
  let : Fintype (Y'.GluingLabelings τ' Z' e') := Fintype.ofFinite _
  let σ := sigE h hp h2
  let Ψ := Psi n h2 h3 hp hml he he' hsq
  have hmem : ∀ k : Y'.GluingLabelings τ' Z' e',
      res (homC h) (β (Ψ k)).1 ∈ Vsp n ⟨Y', k.1⟩ := fun k =>
    (h4 ⟨Y, (Ψ k).1⟩ ⟨Y', k.1⟩ h fun i => ⟨σ i, sigE_spec h hp h2 i, rfl⟩).1 _ (β (Ψ k)).2
  let β'' : DirectSum (Y'.GluingLabelings τ' Z' e') (fun k => Vsp n ⟨Y', k.1⟩) :=
    DFinsupp.equivFunOnFintype.symm fun k => ⟨_, hmem k⟩
  have hβk : ∀ k, (β'' k).1 = res (homC h) (β (Ψ k)).1 := fun k => by
    rfl
  have hβ'' : β' = β'' := by
    apply (hb Y' τ' Z' e' he').1
    apply Subtype.ext
    rw [hβ, glueBack_val, glueBack_val, map_sum, ← Ψ.sum_comp]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hβk]
    exact res_sq hsq _
  have hΨ : Ψ m' = m := Subtype.ext (funext fun i => by
    obtain ⟨j, hj, hl⟩ := hmm i
    have hji : j = σ i := param_idx ((hj (vtx 0)).symm.trans (sigE_spec h hp h2 i _))
    show m'.1 (σ i) = m.1 i
    rw [← hji]
    exact hl)
  have key : ∀ k, Ψ m' = k → (β' m').1 = res (homC h) (β k).1 := by
    rintro k rfl
    rw [hβ'']
    exact hβk m'
  exact key m hΨ

end GlueNaturality

end DijkgraafWitten
