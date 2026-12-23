import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.Defs

noncomputable section
open CategoryTheory Geometry Geometry.SimplicialComplex Set Topology TensorProduct
open ExtendedSurface ModularFunctor.LabelSet

namespace DijkgraafWitten

variable (n : ℕ) [NeZero n]

namespace Exactness

variable {A : Type} [AddCommGroup A]

lemma ev_sub {X : Type} [TopologicalSpace X] (ρ ρ' : Coc A X) {x y : X} (γ : Path x y) :
    ev (ρ - ρ') γ = ev ρ γ - ev ρ' γ := rfl

lemma reflC_apply (t : stdPLCircle) : reflC t = stdPLCircle.reflect t := rfl

lemma reflC_comp_reflC : reflC.comp reflC = ContinuousMap.id stdPLCircle :=
  ContinuousMap.ext fun t => stdPLCircle.reflect_reflect t

lemma pull_reflC_reflC (σ : Coc A stdPLCircle) : pull reflC (pull reflC σ) = σ := by
  rw [← pull_comp, reflC_comp_reflC]; rfl

/-- the two circles of a glued pair have the same image, up to the reflection -/
lemma qmap_comp_param (hs : SurfTop) {Y : ExtendedSurface} {τ : Equiv.Perm Y.boundaryIndex}
    {Z : ExtendedSurface} (e : Z.carrier ≃ₜ Y.GluedSpace τ) (i : Y.boundaryIndex)
    (hi : τ i ≠ i) (hτ : τ (τ i) = i) :
    (qmap Y τ Z e).comp (paramC Y (τ i)) = ((qmap Y τ Z e).comp (paramC Y i)).comp reflC := by
  ext t
  simp only [ContinuousMap.comp_apply, paramC_apply hs, reflC_apply]
  show e.symm (Quot.mk _ (Y.param (τ i) t)) =
    e.symm (Quot.mk _ (Y.param i (stdPLCircle.reflect t)))
  congr 1
  refine (Quot.sound ⟨i, ⟨hi, hτ⟩, stdPLCircle.reflect t, t, ?_, rfl, rfl⟩).symm
  show (t : Fin (2 + 1) →₀ ℝ) =
    Finsupp.equivMapDomain (Equiv.swap 1 2) (stdPLCircle.reflectLinear (t : Fin (2 + 1) →₀ ℝ))
  rw [← stdPLCircle.reflectLinear_apply, stdPLCircle.reflectLinear_reflectLinear]

lemma pull_param_pair (hs : SurfTop) {Y : ExtendedSurface} {τ : Equiv.Perm Y.boundaryIndex}
    {Z : ExtendedSurface} (e : Z.carrier ≃ₜ Y.GluedSpace τ) (i : Y.boundaryIndex)
    (hi : τ i ≠ i) (hτ : τ (τ i) = i) (ρ' : Coc A Z.carrier) :
    pull (paramC Y (τ i)) (pull (qmap Y τ Z e) ρ') =
      pull reflC (pull (paramC Y i) (pull (qmap Y τ Z e) ρ')) := by
  show pull ((qmap Y τ Z e).comp (paramC Y (τ i))) ρ' =
    pull (((qmap Y τ Z e).comp (paramC Y i)).comp reflC) ρ'
  rw [qmap_comp_param hs e i hi hτ]

lemma qmap_surjective {Y : ExtendedSurface} {τ : Equiv.Perm Y.boundaryIndex}
    {Z : ExtendedSurface} (e : Z.carrier ≃ₜ Y.GluedSpace τ) :
    Function.Surjective (qmap Y τ Z e) := fun z => by
  obtain ⟨y, hy⟩ := Quot.exists_rep (e z)
  refine ⟨y, ?_⟩
  show e.symm (Quot.mk _ y) = z
  rw [hy, e.symm_apply_apply]

/-- a potential of a pulled-back cocycle takes the same values on the two circles of a pair -/
lemma pot_pair (hs : SurfTop) (hc : CircTop) {Y : ExtendedSurface}
    {τ : Equiv.Perm Y.boundaryIndex} {Z : ExtendedSurface} {e : Z.carrier ≃ₜ Y.GluedSpace τ}
    (he : Y.IsGluingVia τ Z e) (ρ' : Coc A Z.carrier) (g : Y.carrier → A)
    (hg : pull (qmap Y τ Z e) ρ' = cob g) (hb : ∀ i, τ i ≠ i → g (bp Y (τ i)) = g (bp Y i))
    (i : Y.boundaryIndex) (hi : τ i ≠ i) (s : stdPLCircle) :
    g (Y.param i s) = g (Y.param (τ i) (stdPLCircle.reflect s)) := by
  have := hc.2.2.1
  have hi' : τ (τ i) ≠ τ i := by rw [he.1 i]; exact Ne.symm hi
  have key := pull_param_pair hs e (τ i) hi' (he.1 (τ i)) ρ'
  rw [he.1 i, hg] at key
  have h := congrArg (fun σ => ev σ (PathConnectedSpace.somePath (vtx 0) s)) key
  simp only [pull_cob, ev_cob, Function.comp_apply, paramC_apply hs, reflC_apply,
    reflect_vtx0] at h
  have hb' := hb i hi
  simp only [bp] at hb'
  rw [hb'] at h
  exact sub_left_inj.mp h

/-- clause 3 of GlueExact -/
lemma descend (hs : SurfTop) (hc : CircTop) (hf : Fibre) (hinj : GlueInj A)
    {Y : ExtendedSurface} {τ : Equiv.Perm Y.boundaryIndex} {Z : ExtendedSurface}
    {e : Z.carrier ≃ₜ Y.GluedSpace τ} (he : Y.IsGluingVia τ Z e) (ρ' : Coc A Z.carrier)
    (g : Y.carrier → A) (hg : pull (qmap Y τ Z e) ρ' = cob g)
    (hb : ∀ i, τ i ≠ i → g (bp Y (τ i)) = g (bp Y i)) :
    ∃ g' : Z.carrier → A, ρ' = cob g' ∧ ∀ y, g' (qmap Y τ Z e y) = g y := by
  have hsurj := qmap_surjective e
  have hg' : ∀ y, g (Function.surjInv hsurj (qmap Y τ Z e y)) = g y := by
    intro y
    have h0 := Function.surjInv_eq hsurj (qmap Y τ Z e y)
    have h1 : Y.gluingMap τ (Function.surjInv hsurj (qmap Y τ Z e y)) = Y.gluingMap τ y :=
      e.symm.injective h0
    rcases (hf Y τ he.1 _ _).1 h1 with h2 | ⟨i, hi, s, t, ht, h2, h3⟩
    · rw [h2]
    · have htr : t = stdPLCircle.reflect s := Subtype.ext (by
        rw [ht]; exact (stdPLCircle.reflectLinear_apply _).symm)
      rw [h2, h3, htr]
      exact pot_pair hs hc he ρ' g hg hb i hi.1 s
  refine ⟨fun z => g (Function.surjInv hsurj z), ?_, hg'⟩
  refine (sub_eq_zero.mp (hinj Y τ Z e he _ ?_))
  rw [map_sub, hg, pull_cob, sub_eq_zero]
  congr 1
  funext y
  exact (hg' y).symm

/-- one circle out of each glued pair -/
lemma exists_half (hs : SurfTop) (Y : ExtendedSurface) (τ : Equiv.Perm Y.boundaryIndex)
    (hτ : Function.Involutive τ) :
    ∃ C : Set Y.boundaryIndex, (∀ i, τ i ≠ i → (i ∈ C ↔ τ i ∉ C)) ∧ ∀ i ∈ C, τ i ≠ i := by
  have := (hs Y).2.2.2.1
  obtain ⟨m, ⟨f⟩⟩ := Finite.exists_equiv_fin Y.boundaryIndex
  refine ⟨{i | f i < f (τ i)}, fun i hi => ?_, fun i hi h => ?_⟩
  · simp only [mem_ofPred_eq, hτ i, not_lt]
    have hne : f i ≠ f (τ i) := fun h => hi (f.injective h).symm
    exact ⟨fun h => h.le, fun h => lt_of_le_of_ne h hne⟩
  · simp only [mem_ofPred_eq, h, lt_irrefl] at hi

/-- clause 2 of GlueExact -/
lemma lift (hs : SurfTop) (hcg : CircleGen A) (hlr : LoopReflect A) (hex : GlueEx A)
    {Y : ExtendedSurface} {τ : Equiv.Perm Y.boundaryIndex} {Z : ExtendedSurface}
    {e : Z.carrier ≃ₜ Y.GluedSpace τ} (he : Y.IsGluingVia τ Z e) (ρ : Coc A Y.carrier)
    (hρ : ∀ i, τ i ≠ i → hol Y (τ i) ρ = - hol Y i ρ) :
    ∃ (ρ' : Coc A Z.carrier) (g : Y.carrier → A), (∀ i, g (bp Y i) = 0) ∧
      ρ = pull (qmap Y τ Z e) ρ' + cob g := by
  obtain ⟨C, hC, hCτ⟩ := exists_half hs Y τ he.1
  have hσ : ∀ i ∈ C, ∃ G : stdPLCircle → A, G (vtx 0) = 0 ∧
      pull (paramC Y i) ρ - pull reflC (pull (paramC Y (τ i)) ρ) = cob G := fun i hi =>
    hcg _ (by
      show hol Y i ρ - ev (pull reflC (pull (paramC Y (τ i)) ρ)) stdLoop = 0
      rw [hlr]
      show hol Y i ρ - - hol Y (τ i) ρ = 0
      rw [hρ i (hCτ i hi)]; abel)
  choose! G hG0 hG using hσ
  classical
  let g : Y.carrier → A := fun y =>
    if h : ∃ p : Y.boundaryIndex × stdPLCircle, p.1 ∈ C ∧ y = Y.param (τ p.1) p.2 then
      G h.choose.1 (stdPLCircle.reflect h.choose.2) else 0
  have uniq : ∀ i j s t, Y.param i s = Y.param j t → i = j ∧ s = t := by
    intro i j s t h
    have hij : i = j := by
      by_contra hne
      exact (Y.param_disjoint hne).ne_of_mem ⟨s, rfl⟩ ⟨t, rfl⟩ h
    subst hij
    exact ⟨rfl, Y.param_injective i h⟩
  have hg1 : ∀ i ∈ C, ∀ t, g (Y.param (τ i) t) = G i (stdPLCircle.reflect t) := by
    intro i hi t
    have h : ∃ p : Y.boundaryIndex × stdPLCircle, p.1 ∈ C ∧
        Y.param (τ i) t = Y.param (τ p.1) p.2 := ⟨(i, t), hi, rfl⟩
    rw [show g (Y.param (τ i) t) = G h.choose.1 (stdPLCircle.reflect h.choose.2) from dif_pos h]
    obtain ⟨h1, h2⟩ := uniq _ _ _ _ h.choose_spec.2
    exact congrArg₂ (fun a b => G a (stdPLCircle.reflect b)) (τ.injective h1).symm h2.symm
  have hg0 : ∀ i ∈ C, ∀ s, g (Y.param i s) = 0 := by
    intro i hi s
    refine dif_neg ?_
    rintro ⟨p, hp, hps⟩
    obtain ⟨h1, -⟩ := uniq _ _ _ _ hps
    exact (hC p.1 (hCτ p.1 hp)).1 hp (h1 ▸ hi)
  have hbp : ∀ j, g (bp Y j) = 0 := by
    intro j
    by_cases h : ∃ p : Y.boundaryIndex × stdPLCircle, p.1 ∈ C ∧ bp Y j = Y.param (τ p.1) p.2
    · obtain ⟨p, hp, hps⟩ := h
      obtain ⟨-, h2⟩ := uniq j _ (vtx 0) _ hps
      rw [hps, hg1 _ hp, ← h2, reflect_vtx0, hG0 _ hp]
    · exact dif_neg h
  have hm : ∀ i ∈ C, pull (paramC Y i) (ρ + cob g) =
      pull reflC (pull (paramC Y (τ i)) (ρ + cob g)) := by
    intro i hi
    have e1 : pull (paramC Y i) (cob g) = 0 := by
      rw [pull_cob, ← map_zero (cob (A := A) (X := stdPLCircle))]
      congr 1
      funext s
      simp only [Function.comp_apply, paramC_apply hs, hg0 i hi, Pi.zero_apply]
    have e2 : pull reflC (pull (paramC Y (τ i)) (cob g)) = cob (G i) := by
      rw [pull_cob, pull_cob]
      congr 1
      funext s
      simp only [Function.comp_apply, paramC_apply hs, reflC_apply, hg1 i hi,
        stdPLCircle.reflect_reflect]
    rw [map_add, map_add, map_add, e1, e2, ← hG i hi]
    abel
  have hM : Matched Y τ (ρ + cob g) := by
    intro i hi
    by_cases hiC : i ∈ C
    · exact hm i hiC
    · have hτC : τ i ∈ C := by
        by_contra h
        exact hiC ((hC i hi).2 h)
      have h := hm (τ i) hτC
      rw [he.1 i] at h
      rw [h, pull_reflC_reflC]
  obtain ⟨ρ', hρ'⟩ := hex Y τ Z e he _ hM
  refine ⟨ρ', -g, fun j => by simp only [Pi.neg_apply, hbp j, neg_zero], ?_⟩
  rw [hρ', map_neg]
  abel

end Exactness

namespace Exactness
/-- exactness, up to gauge, of the pull-back of cocycles along the gluing map q : Y → Z -/
theorem glueExact (A : Type) [AddCommGroup A] (h1 : SurfTop) (h2 : CircTop) (h3 : Fibre)
    (h4 : GlueInj A) (h5 : GlueEx A) (h6 : CircleGen A) (h7 : LoopReflect A) : GlueExact A := by
  intro Y τ Z e he
  refine ⟨fun ρ' i hi => ?_, fun ρ hρ => lift h1 h6 h7 h5 he ρ hρ,
    fun ρ' g hg hb => descend h1 h2 h3 h4 he ρ' g hg hb⟩
  show ev (pull (paramC Y (τ i)) (pull (qmap Y τ Z e) ρ')) stdLoop = _
  rw [pull_param_pair h1 e i hi (he.1 i), h7]
  rfl

end Exactness

end DijkgraafWitten
