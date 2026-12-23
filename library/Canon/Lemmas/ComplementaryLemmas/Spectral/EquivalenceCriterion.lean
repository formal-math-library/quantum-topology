import Canon.AlgebraicGeometry.Spectral.Cospectrum
import Canon.Lemmas.ComplementaryLemmas.Spectral.HomotopyMap
import Canon.Lemmas.Export.Higher.WeakHomotopyEquiv

/-!
# Criteria for equivalences of ring spaces

Let `f : A ⟶ B` be a map of `E∞` ring spaces such that `π₀A` has negatives. Every path component of
`A` is then moved to the component of zero by a translation, so `f` is an equivalence as soon as it
is bijective on path components and on the homotopy groups at zero.

If a ring space `B` is flat over `A`, then its homotopy groups are determined by those of `A` and by
the ring `π₀B`. So a map between flat ring spaces under `A` is an equivalence as soon as it is
bijective on path components.

## Main results

* `ComplementaryLemmas.Spectral.isEquivalence_of_zero`: the criterion by the homotopy groups at zero.
* `ComplementaryLemmas.Spectral.isEquivalence_of_isFlat`: the criterion for flat ring spaces.
* `ComplementaryLemmas.Spectral.isEssentiallyDiscrete_of_isFlat`: flat ring spaces over an essentially
  discrete one are essentially discrete.
-/

universe u

open CategoryTheory TensorProduct GenLoop DeltaGeneratedQuillen
open scoped unitInterval Topology Topology.Homotopy

namespace ComplementaryLemmas.Spectral

/-! ### Translations -/

section Translation

variable {P : Operad.EInfinityPair.{u}} (A : EInfinityRingSpace P)

/-- The translation of a ring space by an element. -/
def translation (c : P.add.ops 2) (a : A.carrier) : C(A.carrier, A.carrier) :=
  ⟨fun x => A.addAct.act c ![a, x], (A.addAct.continuous_act 2).comp
    (continuous_const.prodMk (continuous_vecPair continuous_const continuous_id))⟩

/-- The translations by two elements whose sum lies in the component of zero are inverse to each
other up to homotopy. -/
theorem homotopic_translation_comp (c : P.add.ops 2) {a b : A.carrier}
    (h : Joined (A.addAct.act c ![b, a]) A.zero) :
    ((translation A c b).comp (translation A c a)).Homotopic (.id A.carrier) := by
  have key {k : ℕ} (d d' : P.add.ops k) (v : C(A.carrier, Fin k → A.carrier))
      {p q : C(A.carrier, A.carrier)} (hp : ∀ x, A.addAct.act d (v x) = p x)
      (hq : ∀ x, A.addAct.act d' (v x) = q x) : p.Homotopic q := by
    obtain ⟨γ⟩ := joined_ops P.isEInfinity_add d d'
    refine ⟨⟨⟨fun x => A.addAct.act (γ x.1) (v x.2), (A.addAct.continuous_act k).comp
      ((γ.continuous.comp continuous_fst).prodMk (v.continuous.comp continuous_snd))⟩,
      fun x => ?_, fun x => ?_⟩⟩
    · exact (congrArg (fun d => A.addAct.act d (v x)) γ.source).trans (hp x)
    · exact (congrArg (fun d => A.addAct.act d (v x)) γ.target).trans (hq x)
  obtain ⟨e, he⟩ := exists_act_left A.addAct c c
  obtain ⟨e', he'⟩ := exists_act_right A.addAct c c
  obtain ⟨d, hd⟩ := exists_act_base_left A.addAct c
  obtain ⟨α⟩ := h
  have h₁ : ((translation A c b).comp (translation A c a)).Homotopic
      (translation A c (A.addAct.act c ![b, a])) :=
    key e' e ⟨fun x => ![b, a, x], continuous_const.matrixVecCons
      (continuous_vecPair continuous_const continuous_id)⟩ (fun x => (he' b a x).symm)
      fun x => (he b a x).symm
  have h₂ : (translation A c (A.addAct.act c ![b, a])).Homotopic (translation A c A.zero) :=
    ⟨⟨⟨fun x => A.addAct.act c ![α x.1, x.2], (A.addAct.continuous_act 2).comp
      (continuous_const.prodMk
        (continuous_vecPair (α.continuous.comp continuous_fst) continuous_snd))⟩,
      fun x => congrArg (fun y => A.addAct.act c ![y, x]) α.source,
      fun x => congrArg (fun y => A.addAct.act c ![y, x]) α.target⟩⟩
  have h₃ : (translation A c A.zero).Homotopic (.id A.carrier) :=
    key d P.add.one ⟨fun x _ => x, continuous_pi fun _ => continuous_id⟩
      (fun x => (hd x).symm.trans
        (congrArg (fun y => A.addAct.act c ![y, x]) A.addAct.act_zero.symm))
      fun x => A.addAct.act_one _
  exact (h₁.trans h₂).trans h₃

variable {A}

/-- If `π₀` is a ring, every element has a negative up to homotopy. -/
theorem exists_joined_zero (R : A.Pi0Ring) (a : A.carrier) : ∃ (c : P.add.ops 2) (b : A.carrier),
    Joined (A.addAct.act c ![a, b]) A.zero ∧ Joined (A.addAct.act c ![b, a]) A.zero := by
  obtain ⟨b, hb⟩ : ∃ b, ZerothHomotopy.mk b = R.equiv (-R.equiv.symm (.mk a)) :=
    Quotient.exists_rep _
  have h (x y : R.ring) (hxy : x + y = 0) : A.pi0Add (R.equiv x) (R.equiv y) = .mk A.zero := by
    rw [← R.map_add, hxy, pi0Ring_equiv_zero]
  have h₁ := h _ _ (add_neg_cancel (R.equiv.symm (.mk a)))
  have h₂ := h _ _ (neg_add_cancel (R.equiv.symm (.mk a)))
  rw [Equiv.apply_symm_apply, ← hb] at h₁ h₂
  exact ⟨_, b, Quotient.exact h₁, Quotient.exact h₂⟩

end Translation

/-! ### The criteria -/

variable {P : Operad.EInfinityPair.{u}} {A B C : EInfinityRingSpace P}

/-- A map of ring spaces whose source has negatives is an equivalence if it is bijective on path
components and on the homotopy groups at zero. -/
theorem isEquivalence_of_zero (f : EInfinityRingSpace.Hom A B) (R : A.Pi0Ring)
    (h₀ : Function.Bijective f.toContinuousMap.onPathComponents)
    (h : ∀ n, Function.Bijective (f.toContinuousMap.onHomotopyGroup (Fin (n + 1)) A.zero)) :
    f.IsEquivalence := by
  refine ⟨h₀, fun n a => ?_⟩
  obtain _ | n := n
  · refine (Function.Bijective.of_comp_iff' HomotopyGroup.pi0EquivZerothHomotopy.bijective _).1 ?_
    have e : HomotopyGroup.pi0EquivZerothHomotopy ∘ f.toContinuousMap.onHomotopyGroup (Fin 0) a =
        f.toContinuousMap.onPathComponents ∘ HomotopyGroup.pi0EquivZerothHomotopy :=
      funext fun x => Quotient.inductionOn x fun _ => rfl
    rw [e]
    exact h₀.comp HomotopyGroup.pi0EquivZerothHomotopy.bijective
  obtain ⟨c, b, hab, hba⟩ := exists_joined_zero R a
  have hB {x y : A.carrier} (h : Joined (A.addAct.act c ![x, y]) A.zero) :
      Joined (B.addAct.act c ![f.toContinuousMap x, f.toContinuousMap y]) B.zero := by
    rw [← hom_add, ← hom_zero f]
    exact h.map f.toContinuousMap.continuous
  have hb : Function.Bijective (piMap (translation A c b) (x := a) rfl (n + 1)) :=
    (Export.isWeakHomotopyEquiv_of_homotopic _ _ (homotopic_translation_comp A c hab)
      (homotopic_translation_comp A c hba)).2 (n + 1) a
  have hfb : Function.Bijective (piMap (translation B c (f.toContinuousMap b))
      (x := f.toContinuousMap a) rfl (n + 1)) :=
    (Export.isWeakHomotopyEquiv_of_homotopic _ _ (homotopic_translation_comp B c (hB hab))
      (homotopic_translation_comp B c (hB hba))).2 (n + 1) (f.toContinuousMap a)
  have e : f.toContinuousMap.comp (translation A c b) =
      (translation B c (f.toContinuousMap b)).comp f.toContinuousMap :=
    ContinuousMap.ext fun x => hom_add f c b x
  obtain ⟨γ⟩ := hba
  have h₁ := (bijective_piMap_of_path f.toContinuousMap γ (n + 1) (h n)).comp hb
  have h₂ : Function.Bijective
      (piMap (f.toContinuousMap.comp (translation A c b)) (x := a) rfl (n + 1)) :=
    (piMap_comp_rfl (translation A c b) f.toContinuousMap a (n + 1)).symm ▸ h₁
  rw [e, piMap_comp_rfl] at h₂
  exact (hfb.of_comp_iff' _).1 h₂

/-- A ring space with negatives is essentially discrete if its homotopy groups at zero are
trivial. -/
theorem isEssentiallyDiscrete_of_zero (R : A.Pi0Ring)
    (h : ∀ n : ℕ, Subsingleton (π_ (n + 1) A.carrier A.zero)) : A.IsEssentiallyDiscrete := by
  rintro (_ | n) hn a
  · simp at hn
  obtain ⟨c, b, hab, hba⟩ := exists_joined_zero R a
  have hb : Function.Bijective (piMap (translation A c b) (x := a) rfl (n + 1)) :=
    (Export.isWeakHomotopyEquiv_of_homotopic _ _ (homotopic_translation_comp A c hab)
      (homotopic_translation_comp A c hba)).2 (n + 1) a
  obtain ⟨γ⟩ := hba
  have := h n
  have : Subsingleton (π_ (n + 1) A.carrier (translation A c b a)) :=
    (transportEquiv γ (n + 1)).symm.subsingleton
  exact hb.1.subsingleton

/-- A flat ring space over an essentially discrete one is essentially discrete. -/
theorem isEssentiallyDiscrete_of_isFlat {f : EInfinityRingSpace.Hom A B} (hf : f.IsFlat)
    (hA : A.IsEssentiallyDiscrete) : B.IsEssentiallyDiscrete := by
  obtain ⟨F⟩ := hf
  refine isEssentiallyDiscrete_of_zero F.S fun n => ?_
  let _ := F.φ.hom.toAlgebra
  have := hA (n + 1) n.succ_pos A.zero
  have := (F.M n).equiv.subsingleton
  have : Subsingleton ((F.M n).mod ⊗[F.R.ring] F.S.ring) := inferInstance
  have := (F.bijective n).2.subsingleton
  exact (F.N n).equiv.symm.subsingleton

/-- A map between flat ring spaces under `A` is an equivalence if it is bijective on path
components. -/
theorem isEquivalence_of_isFlat {f : A ⟶ B} {g : B ⟶ C} (hf : EInfinityRingSpace.Hom.IsFlat f)
    (hfg : EInfinityRingSpace.Hom.IsFlat (f ≫ g))
    (h₀ : Function.Bijective (EInfinityRingSpace.Hom.toContinuousMap g).onPathComponents) :
    EInfinityRingSpace.Hom.IsEquivalence g := by
  obtain ⟨F⟩ := hf
  obtain ⟨G⟩ := hfg
  refine isEquivalence_of_zero g F.S h₀ fun n => ?_
  let _ := F.φ.hom.toAlgebra
  let _ := G.φ.hom.toAlgebra
  let e : F.S.ring ≃+* G.S.ring := .ofBijective (pi0Hom g F.S G.S)
    (G.S.equiv.symm.bijective.comp (h₀.comp F.S.equiv.bijective))
  have hφ (r : F.R.ring) : e (F.φ.hom r) = G.φ.hom (pi0RingEquiv F.R G.R r) := by
    obtain ⟨x, rfl⟩ := F.R.equiv.symm.surjective r
    induction x with | mk a => ?_
    refine G.S.equiv.injective ((equiv_pi0Hom g F.S G.S _).trans ?_)
    rw [F.φ_mk]
    exact (G.φ_mk a).symm.trans (congrArg (fun z => G.S.equiv (G.φ.hom (G.R.equiv.symm z)))
      (F.R.equiv.apply_symm_apply _).symm)
  let eS : F.S.ring ≃ₛₗ[(pi0RingEquiv F.R G.R : F.R.ring →+* G.R.ring)] G.S.ring :=
    { e with
      map_smul' := fun r s => (map_mul e (F.φ.hom r) s).trans (congrArg (· * e s) (hφ r)) }
  let g' := piMap (EInfinityRingSpace.Hom.toContinuousMap g) (hom_zero g) (n + 1)
  let ν : (F.N n).mod →+ (G.N n).mod :=
    .mk' (fun x => (G.N n).equiv.symm (g' ((F.N n).equiv x))) fun x y => by
      rw [Equiv.symm_apply_eq, (F.N n).map_add, (G.N n).map_add, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      exact piMap_mul _ _ n _ _
  have hν (s : F.S.ring) (x : (F.N n).mod) : ν (s • x) = e s • ν x := by
    refine (G.N n).equiv.symm_apply_eq.2 ?_
    rw [equiv_smul, equiv_smul]
    exact (piMap_piSMul g _ _).trans (congrArg₂ (piSMul C) (equiv_pi0Hom g F.S G.S s).symm
      ((G.N n).equiv.apply_symm_apply _).symm)
  have key (t : (F.M n).mod ⊗[F.R.ring] F.S.ring) : ν (F.tensorMap n t) =
      G.tensorMap n (TensorProduct.congr (homotopyModuleEquiv (F.M n) (G.M n)) eS t) := by
    induction t with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul m s =>
      obtain ⟨y, rfl⟩ := (F.M n).equiv.symm.surjective m
      induction y using Quotient.inductionOn with | h γ => ?_
      let δ := loopMap (EInfinityRingSpace.Hom.toContinuousMap f) (hom_zero f) (n + 1) γ
      let ε := loopMap (EInfinityRingSpace.Hom.toContinuousMap g) (hom_zero g) (n + 1) δ
      refine (congrArg ν (F.tensorMap_tmul n γ δ s fun _ => rfl)).trans ((hν s _).trans ?_)
      refine Eq.trans (congrArg (fun z => e s • (G.N n).equiv.symm (g' z))
        ((F.N n).equiv.apply_symm_apply ⟦δ⟧)) ?_
      exact (G.tensorMap_tmul n γ ε (e s) fun _ => rfl).symm.trans
        (congrArg (fun z => G.tensorMap n ((G.M n).equiv.symm z ⊗ₜ e s))
          ((F.M n).equiv.apply_symm_apply ⟦γ⟧).symm)
  have hbij : Function.Bijective ν := by
    refine (Function.Bijective.of_comp_iff ν (F.bijective n)).1 ?_
    rw [show ν ∘ F.tensorMap n = G.tensorMap n ∘
      TensorProduct.congr (homotopyModuleEquiv (F.M n) (G.M n)) eS from funext key]
    exact (G.bijective n).comp (LinearEquiv.bijective _)
  have h₁ : Function.Bijective g' :=
    ((G.N n).equiv.symm.bijective.of_comp_iff' g').1
      ((Function.Bijective.of_comp_iff _ (F.N n).equiv.bijective).1 hbij)
  have h₂ (c : C.carrier) (hc : EInfinityRingSpace.Hom.toContinuousMap g B.zero = c)
      (h : Function.Bijective (piMap (EInfinityRingSpace.Hom.toContinuousMap g) hc (n + 1))) :
      Function.Bijective (piMap (EInfinityRingSpace.Hom.toContinuousMap g) (x := B.zero) rfl
        (n + 1)) := by
    subst hc
    exact h
  exact h₂ _ (hom_zero g) h₁

end ComplementaryLemmas.Spectral
