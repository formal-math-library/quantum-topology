/-
From a complex with a height whose first page is the reduced Khovanov complex to the spectral
sequence.
-/
import Canon.Lemmas.FloerAnalysis.ALG.HeightPage
import Canon.Lemmas.FloerAnalysis.ALG.KhovanovPageTwo
import Canon.Lemmas.FloerAnalysis.ALG.RankInequality

/-!
# A cube complex with the reduced Khovanov complex on its first page

Let a differential `d` on the span of finitely many generators not lower a height, and let the
homology of each height be the chain group of that height of the reduced Khovanov complex of a
diagram, the part of `d` that raises the height by one inducing the Khovanov differential.

* `nonempty_pageTwo_equiv`: the second page is the reduced Khovanov homology.
* `spectralSequence`: the filtration by the height has all the algebraic properties of the
  spectral sequence of a branched double cover.
* `finrank_homology_le_of_pageTwo`: a filtration with these pages bounds the dimension of the
  homology.
* `finrank_homology_le`: the dimension of the homology is at most that of reduced Khovanov
  homology.
-/

namespace FloerAnalysis.CubeEndgame

open DirectSum FilteredComplex HeegaardFloer HeightPage KhovanovB Module Diagram

variable {X : Type} {h : X → ℤ} {d : (X →₀ ZMod 2) →ₗ[ZMod 2] (X →₀ ZMod 2)} (hd : d ∘ₗ d = 0)
  (hh : ∀ q, step h q ≤ (step h q).comap d) {D : PD} {p : D.Edge}
  (φ : ∀ q, differentialHomology (block h d q q) ≃ₗ[ZMod 2] reducedChains (ZMod 2) D p q)
  (hφ : ∀ q x, φ (q + 1) (homologyMap (block h d q (q + 1)) (block_succ_comm hd hh q) x) =
    reducedChainDifferential (ZMod 2) D p q (φ q x))

/-- Isomorphisms commuting with two composable maps identify their homologies. -/
theorem nonempty_homology_congr {R A B C A' B' C' : Type*} [Ring R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C] [AddCommGroup A'] [Module R A']
    [AddCommGroup B'] [Module R B'] [AddCommGroup C'] [Module R C'] (f : A →ₗ[R] B)
    (g : B →ₗ[R] C) (f' : A' →ₗ[R] B') (g' : B' →ₗ[R] C') (eA : A ≃ₗ[R] A') (eB : B ≃ₗ[R] B')
    (eC : C ≃ₗ[R] C') (hf : eB.toLinearMap ∘ₗ f = f' ∘ₗ eA.toLinearMap)
    (hg : eC.toLinearMap ∘ₗ g = g' ∘ₗ eB.toLinearMap) :
    Nonempty ((↥(LinearMap.ker g) ⧸ (LinearMap.range f).submoduleOf (LinearMap.ker g)) ≃ₗ[R]
      ↥(LinearMap.ker g') ⧸ (LinearMap.range f').submoduleOf (LinearMap.ker g')) := by
  have hf' : ∀ a, eB (f a) = f' (eA a) := LinearMap.congr_fun hf
  have hg' : ∀ b, eC (g b) = g' (eB b) := LinearMap.congr_fun hg
  have hker : (LinearMap.ker g).map eB.toLinearMap = LinearMap.ker g' := by
    refine Submodule.ext fun y => ⟨?_, fun hy => ⟨eB.symm y, ?_, eB.apply_symm_apply y⟩⟩
    · rintro ⟨x, hx, rfl⟩
      exact ((hg' x).symm.trans ((congrArg eC hx).trans (map_zero eC)) : g' (eB x) = 0)
    · refine eC.map_eq_zero_iff.1 ((hg' _).trans ?_)
      rw [eB.apply_symm_apply]
      exact hy
  let e := (eB.submoduleMap (LinearMap.ker g)).trans (LinearEquiv.ofEq _ _ hker)
  refine ⟨Submodule.Quotient.equiv _ _ e (Submodule.ext fun y => ⟨?_, ?_⟩)⟩
  · rintro ⟨a, ⟨c, hc⟩, rfl⟩
    exact ⟨eA c, (hf' c).symm.trans (congrArg eB hc)⟩
  · rintro ⟨b, hb⟩
    obtain ⟨a, rfl⟩ := e.surjective y
    refine ⟨a, ⟨eA.symm b, eB.injective ((hf' _).trans ?_)⟩, rfl⟩
    rw [eA.apply_symm_apply]
    exact hb

include hh in
/-- The first page as the reduced Khovanov chains. -/
noncomputable def chainsEquiv (q : ℤ) :
    page d d (step h) (step h) (step h) 1 q ≃ₗ[ZMod 2] reducedChains (ZMod 2) D p q :=
  (pageOneEquiv h d hh q).trans (φ q)

include hφ in
/-- The differential of the first page is the Khovanov differential. -/
theorem chainsEquiv_pageDifferential (q : ℤ) :
    (chainsEquiv hh φ (q + 1)).toLinearMap ∘ₗ
        pageDifferential d d d (step h) (step h) (step h) (step h) hd hd 1 q =
      reducedChainDifferential (ZMod 2) D p q ∘ₗ (chainsEquiv hh φ q).toLinearMap :=
  LinearMap.ext fun x => by
    change φ (q + 1) (pageOneEquiv h d hh (q + 1) (pageDifferential d d d _ _ _ _ hd hd 1 q x)) = _
    rw [pageOneEquiv_pageDifferential hd hh q x, hφ]
    rfl

/-- The steps of the height decrease. -/
theorem step_succ_le (h : X → ℤ) (q : ℤ) : step h (q + 1) ≤ step h q :=
  Finsupp.supported_mono fun x (hx : q + 1 ≤ h x) => show q ≤ h x by omega

include hφ in
/-- **The second page is the reduced Khovanov homology.** -/
theorem nonempty_pageTwo_equiv (o : D.Orientation) (q : ℤ) :
    Nonempty (page d d (step h) (step h) (step h) 2 q ≃ₗ[ZMod 2]
      ⨁ j : ℤ, reducedHomology (ZMod 2) D o p
        (q - (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card) j) := by
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by ring⟩
  obtain ⟨e⟩ := nonempty_homology_pageDifferential_equiv d d d d (step h) (step h) (step h)
    (step h) (step h) hd hd hd (step_succ_le h) (step_succ_le h) (step_succ_le h) 1 k
  obtain ⟨f⟩ := KhovanovPage.nonempty_homology_equiv_reducedHomology (ZMod 2) D p o k
  obtain ⟨g⟩ := nonempty_homology_congr _ _ _ _ (chainsEquiv hh φ k) (chainsEquiv hh φ (k + 1))
    (chainsEquiv hh φ (k + 1 + 1)) (chainsEquiv_pageDifferential hd hh φ hφ k)
    (chainsEquiv_pageDifferential hd hh φ hφ (k + 1))
  exact ⟨e.symm.trans (g.trans f)⟩

variable [Finite X]

/-- The heights of finitely many generators lie in an interval. -/
theorem exists_bounds (h : X → ℤ) : ∃ a b : ℤ, ∀ x, a ≤ h x ∧ h x < b := by
  obtain ⟨a, ha⟩ := (Set.finite_range h).bddBelow
  obtain ⟨b, hb⟩ := (Set.finite_range h).bddAbove
  exact ⟨a, b + 1, fun x => ⟨ha ⟨x, rfl⟩, Int.lt_add_one_iff.2 (hb ⟨x, rfl⟩)⟩⟩

/-- A height of finitely many generators gives a filtration from everything to zero. -/
theorem exists_step_eq_top_bot (h : X → ℤ) :
    ∃ a b, step h a = ⊤ ∧ step h b = ⊥ := by
  obtain ⟨a, b, hab⟩ := exists_bounds h
  refine ⟨a, b, ?_, ?_⟩
  · refine eq_top_iff.2 fun z _ => (Finsupp.mem_supported' _ _).2 fun x hx => ?_
    exact absurd (hab x).1 hx
  · refine eq_bot_iff.2 fun z hz => (Submodule.mem_bot _).2 (Finsupp.ext fun x => ?_)
    exact (Finsupp.mem_supported' _ _).1 hz x (not_le.2 (hab x).2)

include hd hh hφ in
/-- **The spectral sequence of the height.**  It decreases from everything to zero, its first
page is the reduced Khovanov complex, its second page reduced Khovanov homology, and it converges
to the homology of `d`. -/
theorem spectralSequence (o : D.Orientation) :
    (∀ q, step h (q + 1) ≤ step h q) ∧ (∀ q, step h q ≤ (step h q).comap d) ∧
      (∃ a b, step h a = ⊤ ∧ step h b = ⊥) ∧
      (∃ e : ∀ q, page d d (step h) (step h) (step h) 1 q ≃ₗ[ZMod 2]
          reducedChains (ZMod 2) D p q,
        ∀ q, (e (q + 1)).toLinearMap ∘ₗ
            pageDifferential d d d (step h) (step h) (step h) (step h) hd hd 1 q =
          reducedChainDifferential (ZMod 2) D p q ∘ₗ (e q).toLinearMap) ∧
      (∀ q, Nonempty (page d d (step h) (step h) (step h) 2 q ≃ₗ[ZMod 2]
        ⨁ j : ℤ, reducedHomology (ZMod 2) D o p
          (q - (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card) j)) ∧
      Converges d d (step h) (step h) (step h) := by
  obtain ⟨a, b, hab⟩ := exists_bounds h
  exact ⟨step_succ_le h, hh, exists_step_eq_top_bot h,
    ⟨chainsEquiv hh φ, chainsEquiv_pageDifferential hd hh φ hφ⟩,
    nonempty_pageTwo_equiv hd hh φ hφ o, converges_height hd hh hab⟩

omit [Finite X] in
/-- A bounded filtration whose first page is a space of reduced Khovanov chains in every degree
and whose second page is reduced Khovanov homology bounds the dimension of the homology. -/
theorem finrank_homology_le_of_pageTwo {C : Type} [AddCommGroup C] [Module (ZMod 2) C]
    {d : C →ₗ[ZMod 2] C} (hd : d ∘ₗ d = 0) {F : ℤ → Submodule (ZMod 2) C}
    (hF : ∀ q, F (q + 1) ≤ F q) {a b : ℤ} (ha : F a = ⊤) (hb : F b = ⊥) (o : D.Orientation)
    (e₁ : ∀ q, page d d F F F 1 q ≃ₗ[ZMod 2] reducedChains (ZMod 2) D p q)
    (e₂ : ∀ q, Nonempty (page d d F F F 2 q ≃ₗ[ZMod 2] ⨁ j : ℤ, reducedHomology (ZMod 2) D o p
      (q - (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card) j)) :
    finrank (ZMod 2) (↥(LinearMap.ker d) ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) ≤
      finrank (ZMod 2) (⨁ ij : ℤ × ℤ, reducedHomology (ZMod 2) D o p ij.1 ij.2) := by
  set m : ℤ := ↑(Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card
  have hfin : ∀ q, Module.Finite (ZMod 2) (⨁ j : ℤ, reducedHomology (ZMod 2) D o p (q - m) j) :=
    fun q => by
      have := KhovanovPage.finite_reducedChains (ZMod 2) D p q
      have := Module.Finite.equiv (e₁ q).symm
      have : Module.Finite (ZMod 2) (page d d F F F 2 q) := (finrank_page_succ_le hd hF 1 q).1
      obtain ⟨f⟩ := e₂ q
      exact Module.Finite.equiv f
  refine (finrank_homology_le_finrank_page_two hd hF ha hb e₂).trans (le_of_eq ?_)
  let e : ℤ × ℤ ≃ Σ _ : ℤ, ℤ :=
    { toFun := fun ij => ⟨ij.1 + m, ij.2⟩
      invFun := fun s => (s.1 - m, s.2)
      left_inv := fun ij => by simp
      right_inv := fun s => by simp }
  exact ((DirectSum.sigmaLcurryEquiv (ZMod 2) (ι := ℤ) (α := fun _ => ℤ)
    (δ := fun q j => reducedHomology (ZMod 2) D o p (q - m) j)).symm.trans
      (DirectSum.lequivCongrLeft (ZMod 2)
        (M := fun s : Σ _ : ℤ, ℤ => reducedHomology (ZMod 2) D o p (s.1 - m) s.2)
        e.symm |>.trans (congrLinearEquiv fun ij => LinearEquiv.cast (R := ZMod 2)
          (M := fun i => reducedHomology (ZMod 2) D o p i ij.2)
          (add_sub_cancel_right ij.1 m)))).finrank_eq

include hd hh hφ in
/-- **The homology is at most as large as reduced Khovanov homology.** -/
theorem finrank_homology_le (o : D.Orientation) :
    finrank (ZMod 2) (differentialHomology d) ≤
      finrank (ZMod 2) (⨁ ij : ℤ × ℤ, reducedHomology (ZMod 2) D o p ij.1 ij.2) := by
  obtain ⟨a, b, ha, hb⟩ := exists_step_eq_top_bot h
  exact finrank_homology_le_of_pageTwo hd (step_succ_le h) ha hb o (chainsEquiv hh φ)
    (nonempty_pageTwo_equiv hd hh φ hφ o)

end FloerAnalysis.CubeEndgame
