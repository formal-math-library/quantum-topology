import Canon.DerivedGeometry.DG.SingularSupport
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.LinearPieces
import Canon.Lemmas.DerivedGeometry.SingularSupport.DerivationExtension
import Canon.Lemmas.DerivedGeometry.SingularSupport.DerivationPairing
import Canon.Lemmas.DerivedGeometry.SingularSupport.DualBasis
import Canon.Lemmas.DerivedGeometry.SingularSupport.PointLinear
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Cycles of degree one and dual derivations at a closed point

Let odd cells kill the maximal ideal at a closed point of a semifree algebra `R`, and let every
functional on the linear complex be given by a class of degree two of `R`.  The first homology of
the linear complex of the extension is then spanned by the linear parts of finitely many cycles,
no more than generators of the classes and cells, with odd derivations dual to them that extend
those of classes of `R`.

* `DerivedGeometry.CellExtension.exists_dual_derivations`.
-/

universe u

open CategoryTheory CommDGAlgCat DerivedGeometry.DG DerivedGeometry.DGModule

namespace DerivedGeometry

attribute [local instance] CellExtension.order FreeGenerators.order

variable {k : Type u} [Field k] [Algebra ℚ k] {R : CommDGAlgCat.{u} k} (G : FreeGenerators R)

omit [Algebra ℚ k] in
/-- The class of the derivation of a multiple of a cycle by a function. -/
theorem FreeGenerators.exists_classZero_smul (a : R.zeroHomology)
    (η : homCycles (differentials R) (DGModule.self R.obj) (-1)) :
    ∃ θ : homCycles (differentials R) (DGModule.self R.obj) (-1),
      homClass θ = a • homClass η ∧ ∀ r,
        G.classZero ((derivationOfCycle θ).1 r) = a * G.classZero ((derivationOfCycle η).1 r) := by
  obtain ⟨z, rfl⟩ := toZeroHomology_surjective a
  refine ⟨⟨(scalarCycle (DGModule.self R.obj) z).1.comp η.1,
    comp_mem_homCycles (add_zero (-1 : ℤ)) (scalarCycle (DGModule.self R.obj) z).2 η.2⟩, rfl,
    fun r => ?_⟩
  rw [← G.classZero_coe z, ← map_mul]
  rfl

variable (E : CellExtension R)

theorem CellExtension.linearComplexMap_apply_functional
    (φ : (E.generators G).LinearModule →ₗ[E.total.zeroHomology] E.total.zeroHomology)
    (w : G.LinearModule) :
    φ (linearComplexMap (E.generators G) G E.incl w) =
      w.sum fun j h => mapZeroHomology E.incl h * φ (Finsupp.single (E.baseIndex G j) 1) := by
  induction w using Finsupp.induction_linear with
  | zero => rw [LinearMap.map_zero, map_zero, Finsupp.sum_zero_index]
  | add x y hx hy =>
    rw [LinearMap.map_add, map_add, hx, hy, Finsupp.sum_add_index' (by simp) (by simp [add_mul])]
  | single i h =>
    rw [linearComplexMap_single, map_smul, ← E.gen_baseIndex G, FreeGenerators.linearPart_gen,
      Finsupp.sum_single_index (by simp), smul_eq_mul]

/-- **Cycles of degree one and dual derivations.** -/
theorem CellExtension.exists_dual_derivations [Fact (IsSemifree R)]
    (hR : ∀ e : ℤ, e < 0 → ∀ a ∈ R.obj.deg e, a = 0) [Fintype E.Index]
    (hone : ∀ l, E.degree l = 1) (g : E.Index → R.obj.carrier) (hg : ∀ l, g l ∈ R.obj.deg 0)
    (hval : ∀ l, E.val l = FreeExtension.monomial R E.degree 0 (g l))
    (hF : IsField E.total.zeroHomology) [Module.Finite k E.total.zeroHomology]
    (hf : Function.Surjective (mapZeroHomology E.incl)) {s : ℕ}
    (ξ : Fin s → homCycles (differentials R) (DGModule.self R.obj) (-1))
    (hξ : ∀ x : DegreeTwoClass R,
      x ∈ Submodule.span R.zeroHomology (Set.range fun t => homClass (ξ t)))
    (hdual : ∀ φ : G.Index → E.total.zeroHomology, (∀ i, G.degree i ≠ 1 → φ i = 0) →
      (∀ i, G.degree i = 2 →
        ((G.linearPart (R.obj.d (G.gen i))).sum fun j h => mapZeroHomology E.incl h * φ j) = 0) →
      ∃ η : homCycles (differentials R) (DGModule.self R.obj) (-1), ∀ i, G.degree i = 1 →
        mapZeroHomology E.incl (G.classZero ((derivationOfCycle η).1 (G.gen i))) = φ i) :
    ∃ (r : ℕ) (e : Fin r → E.total.obj.carrier)
      (φ : Fin r →
        (E.generators G).LinearModule →ₗ[E.total.zeroHomology] E.total.zeroHomology)
      (η : Fin r → homCycles (differentials R) (DGModule.self R.obj) (-1))
      (δ : Fin r → oddDerivations E.total.obj),
      r ≤ s + Fintype.card E.Index ∧
      (∀ l, e l ∈ E.total.obj.deg 1 ∧ E.total.obj.d (e l) = 0) ∧
      (∀ j w, (∀ i, (E.generators G).degree i ≠ 2 → w i = 0) →
        φ j ((E.generators G).linearD w) = 0) ∧
      (∀ j l, φ j ((E.generators G).linearPart (e l)) = if j = l then 1 else 0) ∧
      (∀ z : (E.generators G).LinearModule, (∀ i, (E.generators G).degree i ≠ 1 → z i = 0) →
        (E.generators G).linearD z = 0 →
          ∃ w : (E.generators G).LinearModule, (∀ i, (E.generators G).degree i ≠ 2 → w i = 0) ∧
            z = (∑ l, φ l z • (E.generators G).linearPart (e l)) + (E.generators G).linearD w) ∧
      (∀ j a, (δ j).1 (E.incl.hom.toAlgHom a) =
        E.incl.hom.toAlgHom ((derivationOfCycle (η j)).1 a)) ∧
      ∀ j l, ∃ b ∈ E.total.obj.deg 1,
        (δ j).1 (e l) = (if j = l then 1 else 0) + E.total.obj.d b := by
  classical
  let _ : Field E.total.zeroHomology := hF.toField
  let G₁ := E.generators G
  let f := mapZeroHomology E.incl
  let L := linearComplexMap G₁ G E.incl
  let B : Submodule E.total.zeroHomology G₁.LinearModule := (G₁.linearPiece 2).map G₁.linearD
  let Z : Submodule E.total.zeroHomology G₁.LinearModule :=
    G₁.linearPiece 1 ⊓ LinearMap.ker G₁.linearD
  have hBZ : B ≤ Z := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨G₁.linearD_mem_linearPiece hw, LinearMap.mem_ker.2 (G₁.linearD_linearD w)⟩
  -- the pairing with the derivation of a class, and the coordinates of the cells
  let P : homCycles (differentials R) (DGModule.self R.obj) (-1) →
      (G₁.LinearModule →ₗ[E.total.zeroHomology] E.total.zeroHomology) := fun η =>
    (Finsupp.linearCombination E.total.zeroHomology fun i => (Sum.elim
      (fun j => f (G.classZero ((derivationOfCycle η).1 (G.gen j)))) (fun _ => 0) :
        G.Index ⊕ E.Index → E.total.zeroHomology) (ofLex i))
  let F : Fin s ⊕ E.Index → (G₁.LinearModule →ₗ[E.total.zeroHomology] E.total.zeroHomology) :=
    Sum.elim (fun t => P (ξ t)) fun l => Finsupp.lapply (E.cellIndex G l)
  have hPL : ∀ η w, P η (L w) = f (Finsupp.linearCombination R.zeroHomology
      (fun j => G.classZero ((derivationOfCycle η).1 (G.gen j))) w) := fun η w => by
    rw [E.linearComplexMap_apply_functional G, Finsupp.linearCombination_apply, map_finsuppSum]
    refine Finsupp.sum_congr fun j _ => ?_
    rw [smul_eq_mul, map_mul]
    refine congrArg (_ * ·) ?_
    change Finsupp.linearCombination E.total.zeroHomology _ (Finsupp.single (E.baseIndex G j) 1) = _
    rw [Finsupp.linearCombination_single, one_smul]
    rfl
  have hdet : ∀ z ∈ Z, (∀ t, F t z = 0) → z ∈ B := by
    intro z hz hzero
    obtain ⟨hz1, hzd⟩ := Submodule.mem_inf.1 hz
    rw [G₁.mem_linearPiece] at hz1
    obtain ⟨z₀, rfl, hz₀⟩ := E.exists_linearComplexMap_eq G hf fun l => hzero (Sum.inr l)
    have hz₀1 : ∀ i, G.degree i ≠ 1 → z₀ i = 0 := fun i hi => hz₀ i (hz1 _ hi)
    have hz₀d : ∀ i, f (G.linearD z₀ i) = 0 := fun i => by
      rw [← E.linearComplexMap_baseIndex G, ← linearD_linearComplexMap,
        LinearMap.mem_ker.1 hzd, Finsupp.zero_apply]
    have hinv : ∀ η θ : homCycles (differentials R) (DGModule.self R.obj) (-1),
        homClass η = homClass θ → P η (L z₀) = P θ (L z₀) := fun η θ h => by
      obtain ⟨c, hc⟩ := G.exists_classZero_sub_eq h
      rw [hPL, hPL, ← sub_eq_zero, ← map_sub]
      have e₁ : ∀ w, Finsupp.linearCombination R.zeroHomology
            (fun j => G.classZero ((derivationOfCycle η).1 (G.gen j))) w -
          Finsupp.linearCombination R.zeroHomology
            (fun j => G.classZero ((derivationOfCycle θ).1 (G.gen j))) w =
          Finsupp.linearCombination R.zeroHomology c (G.linearD w) := fun w => by
        induction w using Finsupp.induction_linear with
        | zero => simp
        | add x y hx hy =>
          rw [map_add, map_add, map_add, map_add, ← hx, ← hy]
          abel
        | single j a =>
          rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, ← smul_sub,
            G.linearD_single, map_smul, hc]
      rw [e₁, Finsupp.linearCombination_apply, map_finsuppSum]
      exact Finset.sum_eq_zero fun j _ => by
        change f (G.linearD z₀ j • c j) = 0
        rw [smul_eq_mul, map_mul, hz₀d, zero_mul]
    have hall : ∀ η, P η (L z₀) = 0 := by
      suffices h : ∀ x : DegreeTwoClass R, ∀ η, homClass η = x → P η (L z₀) = 0 from
        fun η => h _ η rfl
      intro x
      induction hξ x using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨t, rfl⟩ := hx
        intro η hη
        rw [hinv η (ξ t) hη]
        exact hzero (Sum.inl t)
      | zero =>
        intro η hη
        have hP : P 0 (L z₀) = 0 := by
          have h0 : (fun j => G.classZero ((derivationOfCycle
              (0 : homCycles (differentials R) (DGModule.self R.obj) (-1))).1 (G.gen j))) = 0 :=
            funext fun j => map_zero G.classZero
          rw [hPL, h0, Finsupp.linearCombination_zero_apply, map_zero]
        exact (hinv η 0 hη).trans hP
      | add x y _ _ hx hy =>
        intro η hη
        obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
        obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective y
        rw [hinv η (a + b) hη]
        have : P (a + b) (L z₀) = P a (L z₀) + P b (L z₀) := by
          have he : (fun j => G.classZero ((derivationOfCycle (a + b)).1 (G.gen j))) =
              (fun j => G.classZero ((derivationOfCycle a).1 (G.gen j))) +
                fun j => G.classZero ((derivationOfCycle b).1 (G.gen j)) :=
            funext fun j => map_add G.classZero _ _
          rw [hPL, hPL, hPL, he, ← map_add, Finsupp.linearCombination_apply,
            Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, ← Finsupp.sum_add]
          simp only [Pi.add_apply, smul_add]
        rw [this, hx a rfl, hy b rfl, add_zero]
      | smul a x _ hx =>
        intro η hη
        obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective x
        obtain ⟨θ, hθ, hθv⟩ := G.exists_classZero_smul a b
        rw [hinv η θ (hη.trans hθ.symm), hPL]
        rw [Finsupp.linearCombination_apply]
        simp only [hθv, smul_eq_mul, mul_left_comm _ a, ← Finsupp.mul_sum, map_mul]
        have := hx b rfl
        rw [hPL, Finsupp.linearCombination_apply] at this
        simp only [smul_eq_mul] at this
        rw [this, mul_zero]
    by_contra hzB
    obtain ⟨φ, hφz, hφB⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hzB inferInstance
    let φ₀ : G.Index → E.total.zeroHomology := fun i =>
      if G.degree i = 1 then φ (Finsupp.single (E.baseIndex G i) 1) else 0
    obtain ⟨η, hη⟩ := hdual φ₀ (fun i hi => if_neg hi) fun i hi => by
      have hmem : L (G.linearPart (R.obj.d (G.gen i))) ∈ B := by
        refine ⟨Finsupp.single (E.baseIndex G i) 1, G₁.mem_linearPiece.2 fun o ho =>
          Finsupp.single_eq_of_ne (by rintro rfl; exact ho hi), ?_⟩
        rw [FreeGenerators.linearD_single, one_smul, E.d_gen_baseIndex G]
        exact linearPart_map G₁ G E.incl _
      have h0 : φ (L (G.linearPart (R.obj.d (G.gen i)))) = 0 :=
        LinearMap.mem_ker.1 (LinearMap.le_ker_iff_map.2 hφB hmem)
      rw [E.linearComplexMap_apply_functional G] at h0
      refine Eq.trans (Finsupp.sum_congr fun j hj => ?_) h0
      have hj1 : G.degree j = 1 := by_contra fun h => Finsupp.mem_support_iff.1 hj
        (G.linearPart_apply_eq_zero (R.obj.d_mem (G.gen_mem i)) (by omega))
      simp only [φ₀, if_pos hj1]
    refine hφz ?_
    rw [E.linearComplexMap_apply_functional G]
    refine Eq.trans ?_ (hall η)
    rw [hPL, Finsupp.linearCombination_apply, map_finsuppSum]
    refine Finsupp.sum_congr fun j hj => ?_
    have hj1 : G.degree j = 1 := by_contra fun h => Finsupp.mem_support_iff.1 hj (hz₀1 j h)
    rw [smul_eq_mul, map_mul, hη j hj1]
    simp only [φ₀, if_pos hj1]
    rfl
  obtain ⟨r, v, φ, hr, hvZ, hφB, hφv, hspan⟩ := Submodule.exists_dual_basis_subquotient hBZ F hdet
  have hv1 : ∀ l i, G₁.degree i ≠ 1 → v l i = 0 := fun l =>
    G₁.mem_linearPiece.1 (Submodule.mem_inf.1 (hvZ l)).1
  choose e he hde hev using fun l => G₁.exists_cycle_linearPart_eq hF (hv1 l)
    (LinearMap.mem_ker.1 (Submodule.mem_inf.1 (hvZ l)).2)
  have hkill : ∀ j w, (∀ i, G₁.degree i ≠ 2 → w i = 0) → φ j (G₁.linearD w) = 0 := fun j w hw =>
    LinearMap.mem_ker.1 (hφB j ⟨w, G₁.mem_linearPiece.2 hw, rfl⟩)
  let φ₀ : Fin r → G.Index → E.total.zeroHomology := fun j i =>
    if G.degree i = 1 then φ j (Finsupp.single (E.baseIndex G i) 1) else 0
  choose η hη using fun j => hdual (φ₀ j) (fun i hi => if_neg hi) fun i hi => by
    have h0 := hkill j (Finsupp.single (E.baseIndex G i) 1) fun o ho =>
      Finsupp.single_eq_of_ne (by rintro rfl; exact ho hi)
    rw [FreeGenerators.linearD_single, one_smul, E.d_gen_baseIndex G,
      linearPart_map G₁ G E.incl, E.linearComplexMap_apply_functional G] at h0
    refine Eq.trans (Finsupp.sum_congr fun o ho => ?_) h0
    have ho1 : G.degree o = 1 := by_contra fun h => Finsupp.mem_support_iff.1 ho
      (G.linearPart_apply_eq_zero (R.obj.d_mem (G.gen_mem i)) (by omega))
    simp only [φ₀, if_pos ho1]
  choose c hc using fun j l => hf (φ j (Finsupp.single (E.cellIndex G l) 1))
  choose y hy hyc using fun j l => G.exists_classZero_eq (c j l)
  choose δ hδB hδgen using fun j => E.exists_oddDerivation_extension hR hone g hg hval
    (derivationOfCycle (η j)) (y j) (hy j)
  refine ⟨r, e, φ, η, δ, ?_, fun l => ⟨he l, hde l⟩, hkill, fun j l => ?_, fun z hz hzd => ?_,
    hδB, fun j l => ?_⟩
  · exact hr.trans (by rw [Fintype.card_sum, Fintype.card_fin])
  · rw [hev]
    exact hφv j l
  · obtain ⟨w, hw, hwz⟩ := hspan z (Submodule.mem_inf.2 ⟨G₁.mem_linearPiece.2 hz, hzd⟩)
    refine ⟨w, G₁.mem_linearPiece.1 hw, ?_⟩
    rw [Finset.sum_congr rfl fun l _ => congrArg (φ l z • ·) (hev l)]
    exact (congrArg (_ + ·) hwz).trans (add_sub_cancel _ _) |>.symm
  · have hcl : G₁.classZero ((δ j).1 (e l)) = φ j (v l) := by
      rw [G₁.classZero_derivation, hev, Finsupp.linearCombination_apply]
      conv_rhs => rw [← (v l).sum_single, map_finsuppSum]
      refine Finsupp.sum_congr fun i hi => ?_
      have hi1 : G₁.degree i = 1 := by_contra fun h => Finsupp.mem_support_iff.1 hi (hv1 l i h)
      rw [← Finsupp.smul_single_one, map_smul]
      refine congrArg (v l i • ·) ?_
      rcases E.generators_cases G i with ⟨o, rfl⟩ | ⟨o, rfl⟩
      · rw [gen_baseIndex, hδB, classZero_map G₁ G, hη j o hi1]
        simp only [φ₀, if_pos (show G.degree o = 1 from hi1)]
      · rw [gen_cellIndex, hδgen, classZero_map G₁ G, hyc, hc]
    have hm : (δ j).1 (e l) ∈ E.total.obj.deg 0 := (δ j).2.1 (n := 1) (he l)
    have hone' : ((if j = l then 1 else 0 : E.total.obj.carrier)) ∈ E.total.obj.deg 0 := by
      split_ifs
      exacts [SetLike.one_mem_graded _, zero_mem _]
    obtain ⟨b, hb, hdb⟩ := (G₁.classZero_eq_zero_iff (sub_mem hm hone')).1 (by
      rw [map_sub, hcl, hφv]
      split_ifs <;> simp)
    exact ⟨b, hb, by rw [hdb, add_sub_cancel]⟩

end DerivedGeometry
