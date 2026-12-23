/-
Morphisms between the sheaves of the two components of a crossing.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.CapCrossFunctions
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.CrossingSequences

/-!
# Morphisms between the sheaves of the two components of a crossing

The factor `q` kills the sheaf `Q` of the component over the correspondence of the cap and is
regular on the diagonal, and `s` does the reverse: so there is no morphism either way, whatever the
twist.  An endomorphism of `Q` is given on the trivialisations by a compatible family of functions
on the component, so it is a number.  These are the hypotheses on morphisms in the proofs of the
second and third Reidemeister moves of Cautis and Kamnitzer.

## Main results

* `CautisKamnitzer.hom_capComponentSheaf_diagonalSheaf_eq_zero`,
  `CautisKamnitzer.hom_diagonalSheaf_capComponentSheaf_eq_zero`
* `CautisKamnitzer.exists_eq_smul_id_capComponentSheaf`
* `CautisKamnitzer.isIso_single_capComponentSheaf`: in the derived category.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry GradedRingDiagram Subquotient Matrix

namespace CautisKamnitzer

open Chain

variable {N n : ℕ} (hn : n + 2 ≤ N) (d : ℤ) (w : Fin 2 → ℤ) (i : Fin (n + 1))

/-- Multiplication by `q` is injective on any twist of `O_Δ`. -/
theorem IsCrossingBasis.injective_map_capFactor {U : ChartSet (n + 2) × ChartSet (n + 2)}
    {c e : Fin 2 × Fin N → chartOverlap hn U.1} {c' e' : Fin 2 × Fin N → chartOverlap hn U.2}
    {η η' : ℤ} (h : IsCrossingBasis hn d w i U c e c' e' η η') (m : ℤ) {k l : ℤ}
    (hq : capFactor hn d w U c' e ∈ (crossingProduct hn d w).piece U (l - k)) :
    Function.Injective ((((crossingProduct hn d w).twist m).obj (diagonalSheaf hn d w)).obj.map
      (Site.homMk (A := (⟨U, l⟩ : (crossingProduct hn d w).Site)) le_rfl hq)) :=
  Subquotient.map_injective_of_smul_mem (diagonalData hn d w) (k := k - m) (l := l - m)
    (by rwa [sub_sub_sub_cancel_right]) fun v _ hv =>
      (mem_den_diagonalData_iff hn d w v).2 ((h.isCrossingIdeals hn d w i).mem_diag_of_mul_capFactor
        (by
          have := (mem_den_diagonalData_iff hn d w _).1 hv
          rwa [Pi.smul_apply, smul_eq_mul, mul_comm] at this))

/-- On every open some weight and an arrow of that weight kill `Q` and are regular on any twist of
`O_Δ`. -/
theorem exists_kill_capComponent (m : ℤ) (A : (crossingProduct hn d w).Site) :
    ∃ (B : (crossingProduct hn d w).Site) (s : A ⟶ B),
      (∀ y, (capComponentSheaf hn d w i).obj.map s y = 0) ∧
        Function.Injective
          ((((crossingProduct hn d w).twist m).obj (diagonalSheaf hn d w)).obj.map s) := by
  obtain ⟨U, k⟩ := A
  obtain ⟨c, e, c', e', η, η', h⟩ := exists_isCrossingBasis hn d w i U
  have hq := h.capFactor_mem_piece
  refine ⟨⟨U, k + (η - d - η')⟩, Site.homMk le_rfl (a := capFactor hn d w U c' e)
    (by rwa [add_sub_cancel_left]), fun y => ?_, ?_⟩
  · refine Subquotient.map_eq_zero_of_smul_mem (capComponentData hn d w i) _ (fun v hv => ?_) y
    refine (h.mem_den_capComponentData_iff hn d w i (Submodule.smul_mem _ _ hv)).2 ?_
    rw [dotProduct_smul, smul_eq_mul]
    refine Ideal.mul_mem_right _ _ ((h.isCrossingIdeals hn d w i).mem_cap_iff.2 ⟨1, ?_⟩)
    rw [one_mul]
    exact (sub_self (capFactor hn d w U c' e)).symm ▸ zero_mem _
  · exact h.injective_map_capFactor hn d w i m _

/-- On every open some weight and an arrow of that weight kill any twist of `O_Δ` and are regular
on `Q`. -/
theorem exists_kill_diagonal (m : ℤ) (A : (crossingProduct hn d w).Site) :
    ∃ (B : (crossingProduct hn d w).Site) (s : A ⟶ B),
      (∀ y, (((crossingProduct hn d w).twist m).obj (diagonalSheaf hn d w)).obj.map s y = 0) ∧
        Function.Injective ((capComponentSheaf hn d w i).obj.map s) := by
  obtain ⟨U, k⟩ := A
  obtain ⟨c, e, c', e', η, η', h⟩ := exists_isCrossingBasis hn d w i U
  have hs := h.diagonalFactor_mem_piece
  refine ⟨⟨U, k + (-η + η')⟩, Site.homMk le_rfl (a := diagonalFactor hn d w U c e')
    (by rwa [add_sub_cancel_left]), fun y => ?_, ?_⟩
  · refine Subquotient.map_eq_zero_of_smul_mem (diagonalData hn d w) (k := k - m)
      (l := k + (-η + η') - m)
      (by rwa [show k + (-η + η') - m - (k - m) = -η + η' by ring]) (fun v _ => ?_) y
    refine (mem_den_diagonalData_iff hn d w _).2 ?_
    rw [Pi.smul_apply, smul_eq_mul]
    refine Ideal.mul_mem_right _ _ ((h.isCrossingIdeals hn d w i).mem_diag_iff.2 ⟨1, ?_⟩)
    rw [one_mul]
    exact (sub_self (diagonalFactor hn d w U c e')).symm ▸ zero_mem _
  · refine Subquotient.map_injective_of_smul_mem (capComponentData hn d w i) _ fun v hv hd => ?_
    refine (h.mem_den_capComponentData_iff hn d w i hv).2
      ((h.isCrossingIdeals hn d w i).mem_cap_of_mul_diagonalFactor ?_)
    have := (h.mem_den_capComponentData_iff hn d w i (Submodule.smul_mem _ _ hv)).1 hd
    rw [dotProduct_smul, smul_eq_mul, mul_comm] at this
    exact this

/-- **No morphism from `Q` to a twist of `O_Δ`.** -/
theorem hom_capComponentSheaf_diagonalSheaf_eq_zero (m : ℤ)
    (φ : capComponentSheaf hn d w i ⟶
      ((crossingProduct hn d w).twist m).obj (diagonalSheaf hn d w)) : φ = 0 :=
  hom_eq_zero_of_regular (exists_kill_capComponent hn d w i m) φ

/-- **No morphism from a twist of `O_Δ` to `Q`.** -/
theorem hom_diagonalSheaf_capComponentSheaf_eq_zero (m : ℤ)
    (φ : ((crossingProduct hn d w).twist m).obj (diagonalSheaf hn d w) ⟶
      capComponentSheaf hn d w i) : φ = 0 :=
  hom_eq_zero_of_regular (exists_kill_diagonal hn d w i m) φ

/-- An endomorphism of `Q` multiplies the sections of an open by one function of weight zero. -/
theorem exists_multiplier (φ : capComponentSheaf hn d w i ⟶ capComponentSheaf hn d w i)
    (U : ChartSet (n + 2) × ChartSet (n + 2)) :
    ∃ x ∈ (crossingProduct hn d w).piece U 0, ∀ (k : ℤ)
      (v : (capComponentData hn d w i).weightPart (⟨U, k⟩ : (crossingProduct hn d w).Site))
      (u : (capComponentData hn d w i).weightPart (⟨U, k⟩ : (crossingProduct hn d w).Site)),
      φ.hom.app (⟨U, k⟩ : (crossingProduct hn d w).Site) (Submodule.Quotient.mk v) =
          Submodule.Quotient.mk u →
        u.1 - x • v.1 ∈ (capComponentData hn d w i).den U := by
  obtain ⟨c, e, c', e', η, η', h⟩ := exists_isCrossingBasis hn d w i U
  have ht := h.isTrivialisedBy
  let A₀ : (crossingProduct hn d w).Site := ⟨U, -η + η'⟩
  let gen : (capComponentData hn d w i).weightPart A₀ :=
    ⟨crossingGen hn d w U c e', ht.mem_num, ht.isHomogeneous⟩
  obtain ⟨⟨g, hg⟩, hg'⟩ :=
    Submodule.Quotient.mk_surjective _ (φ.hom.app A₀ (Submodule.Quotient.mk gen))
  refine ⟨crossingGen hn d w U e c' ⬝ᵥ g, by simpa [A₀] using ht.dot_mem_piece hg.2,
    fun k v u huv => ?_⟩
  -- `v` is a multiple of the generator
  have hr := ht.dot_mem_piece v.2.2
  let t : A₀ ⟶ (⟨U, k⟩ : (crossingProduct hn d w).Site) :=
    Site.homMk le_rfl (a := crossingGen hn d w U e c' ⬝ᵥ v.1) hr
  have hact : ∀ z : (Fin 2 × Fin N) × Fin 2 × Fin N → (crossingProduct hn d w).ring U,
      act t z = (crossingGen hn d w U e c' ⬝ᵥ v.1) • z := fun z => act_homMk _ z
  have hv : (capComponentSheaf hn d w i).obj.map t (Submodule.Quotient.mk gen) =
      Submodule.Quotient.mk v := by
    refine (Submodule.Quotient.eq _).2 ?_
    show act t gen.1 - v.1 ∈ (capComponentData hn d w i).den U
    rw [hact, ← neg_sub]
    exact neg_mem (Submodule.mem_sup_left (ht.sub_mem v.1 v.2.1))
  have hgu : (capComponentSheaf hn d w i).obj.map t (Submodule.Quotient.mk ⟨g, hg⟩) =
      Submodule.Quotient.mk u :=
    (congrArg ((capComponentSheaf hn d w i).obj.map t) hg').trans ((app_map φ t _).symm.trans
      ((congrArg (φ.hom.app (⟨U, k⟩ : (crossingProduct hn d w).Site)) hv).trans huv))
  have h1 : act t g - u.1 ∈ (capComponentData hn d w i).den U :=
    (Submodule.Quotient.eq ((capComponentData hn d w i).weightZero
      (⟨U, k⟩ : (crossingProduct hn d w).Site))).1 hgu
  rw [hact] at h1
  have hnum : ∀ z ∈ (twistData hn d w i).num U, ∀ r : (crossingProduct hn d w).ring U,
      r • z ∈ (twistData hn d w i).num U := fun z hz r => Submodule.smul_mem _ r hz
  refine (h.mem_den_capComponentData_iff hn d w i (sub_mem u.2.1 (hnum _ v.2.1 _))).2 ?_
  have h2 := (h.mem_den_capComponentData_iff hn d w i (sub_mem (hnum _ hg.1 _) u.2.1)).1 h1
  rw [dotProduct_sub, dotProduct_smul, smul_eq_mul] at h2 ⊢
  rw [← neg_sub]
  exact neg_mem (by rwa [mul_comm (crossingGen hn d w U e c' ⬝ᵥ g)])

/-- **The endomorphisms of `Q` are numbers.** -/
theorem exists_eq_smul_id_capComponentSheaf
    (φ : capComponentSheaf hn d w i ⟶ capComponentSheaf hn d w i) : ∃ c : ℂ, φ = c • 𝟙 _ := by
  choose x hx hmul using exists_multiplier hn d w i φ
  have hcomp : IsCompatibleFamily hn hn (capCrossRel N (n + 2) i) x := by
    intro U V hUV
    obtain ⟨c, e, c', e', η, η', h⟩ := exists_isCrossingBasis hn d w i U
    have hV := h.res hn d w i hUV
    let A : (crossingProduct hn d w).Site := ⟨U, -η + η'⟩
    let B : (crossingProduct hn d w).Site := ⟨V, -η + η'⟩
    let gen : (capComponentData hn d w i).weightPart A :=
      ⟨crossingGen hn d w U c e', h.isTrivialisedBy.mem_num, h.isTrivialisedBy.isHomogeneous⟩
    obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (φ.hom.app A (Submodule.Quotient.mk gen))
    let ρ : A ⟶ B := Site.homMk (A := B) hUV (a := 1) (by rw [sub_self]; exact one_mem_piece V)
    let res := (crossingProduct hn d w).res hUV
    have hact : ∀ z : (Fin 2 × Fin N) × Fin 2 × Fin N → (crossingProduct hn d w).ring U,
        act ρ z = res ∘ z := fun z => (act_of_le ρ hUV z).trans (one_smul _ _)
    let gen' : (capComponentData hn d w i).weightPart B :=
      ⟨act ρ gen.1, (capComponentData hn d w i).act_mem ρ gen.2⟩
    let y' : (capComponentData hn d w i).weightPart B :=
      ⟨act ρ y.1, (capComponentData hn d w i).act_mem ρ y.2⟩
    have h' : φ.hom.app B (Submodule.Quotient.mk gen') = Submodule.Quotient.mk y' :=
      (app_map φ ρ (Submodule.Quotient.mk gen)).trans
        (congrArg ((capComponentSheaf hn d w i).obj.map ρ) hy.symm)
    have h1 := hmul V _ gen' y' h'
    have h2 := (capComponentData hn d w i).res_den hUV _ (hmul U _ gen y hy.symm)
    have hgen : res ∘ crossingGen hn d w U c e' =
        crossingGen hn d w V (chartRes hn hUV.1 ∘ c) (chartRes hn hUV.2 ∘ e') :=
      funext fun p => (map_mul res _ _).trans
        (congrArg₂ (· * ·) (res_leftFun hn d w hUV _) (res_rightFun hn d w hUV _))
    rw [show y'.1 = res ∘ y.1 from hact _, show gen'.1 = res ∘ gen.1 from hact _] at h1
    rw [show res ∘ (y.1 - x U • gen.1) = res ∘ y.1 - res (x U) • (res ∘ gen.1) from
      funext fun p => (map_sub res _ _).trans (congrArg _ (map_mul res _ _))] at h2
    have h3 : (res (x U) - x V) • (res ∘ gen.1) ∈ (capComponentData hn d w i).den V := by
      convert sub_mem h1 h2 using 1
      rw [sub_smul]
      exact (sub_sub_sub_cancel_left _ _ _).symm
    rw [hgen] at h3
    have h4 := (hV.mem_den_capComponentData_iff hn d w i
      (Submodule.smul_mem _ _ hV.isTrivialisedBy.mem_num)).1 h3
    rw [dotProduct_smul, hV.isTrivialisedBy.dot_eq_one, smul_eq_mul, mul_one] at h4
    exact h4
  obtain ⟨c, hc⟩ := exists_sub_algebraMap_mem_capCross (Nat.le_of_lt_succ i.2) hcomp
  refine ⟨c, ?_⟩
  ext A y
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨u, hu⟩ := Submodule.Quotient.mk_surjective _
    (φ.hom.app A (Submodule.Quotient.mk v))
  refine hu.symm.trans ((Submodule.Quotient.eq _).2 ?_)
  show u.1 - c • v.1 ∈ (capComponentData hn d w i).den A.pos
  obtain ⟨c₀, e, c', e', η, η', h⟩ := exists_isCrossingBasis hn d w i A.pos
  have h1 : (x A.pos - c • 1) • v.1 ∈ (capComponentData hn d w i).den A.pos := by
    refine (h.mem_den_capComponentData_iff hn d w i (Submodule.smul_mem _ _ v.2.1)).2 ?_
    rw [dotProduct_smul, smul_eq_mul]
    exact Ideal.mul_mem_right _ _ (hc A.pos)
  have h2 := add_mem (hmul A.pos A.wt v u hu.symm) h1
  convert h2 using 1
  rw [sub_smul, smul_assoc, one_smul]
  abel

/-- In the derived category a nonzero endomorphism of `Q` is invertible. -/
theorem isIso_single_capComponentSheaf
    (f : (DerivedCategory.singleFunctor _ 0).obj (capComponentSheaf hn d w i) ⟶
      (DerivedCategory.singleFunctor _ 0).obj (capComponentSheaf hn d w i)) (hf : f ≠ 0) :
    IsIso f := by
  refine DerivedCategory.isIso_of_single_end (fun φ hφ => ?_) f hf
  obtain ⟨c, rfl⟩ := exists_eq_smul_id_capComponentSheaf hn d w i φ
  rcases eq_or_ne c 0 with rfl | h0
  · exact absurd (zero_smul ℂ _) hφ
  · exact ⟨c⁻¹ • 𝟙 _, by simp [smul_smul, h0], by simp [smul_smul, h0]⟩

end CautisKamnitzer

end
