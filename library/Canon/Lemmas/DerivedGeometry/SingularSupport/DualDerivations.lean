/-
Derivations of degree minus one with prescribed values at a closed point.
-/
import Canon.DerivedGeometry.DG.RestrictScalars
import Canon.Lemmas.DerivedGeometry.DGHom.AtiyahDerivation
import Canon.Lemmas.DerivedGeometry.DGHom.FiniteMaps
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Differentials.HomotopyInverse
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Differentials.LinearBaseChange
import Canon.Lemmas.DerivedGeometry.SingularSupport.ResidueExactness

/-!
# Dual derivations

Let `R` be semifree and let its differentials have a semifree resolution with finitely many
generators in each degree whose base changes to the residue fields of `H₀` have no homology in
degrees at least two.  Then a linear form on the generators of degree one over a residue field
that kills the linear boundaries of degree two is the value at that point of a cycle of maps
`Ω → R` of degree `-1`: a lift of the form commutes with the differentials up to a cycle into the
kernel of the residue map, which bounds there.

## Main definitions

* `DerivedGeometry.DG.residueEval`: the residue map, as a map of modules over `R`.

## Main results

* `DerivedGeometry.DGModule.exists_homCycle_comp_eq`: correcting a map to a cycle.
* `DerivedGeometry.SemifreeModule.homClass_eq_zero_of_retract`: maps out of a retract bound.
* `DerivedGeometry.DG.exists_homCycle_of_linearForm`: the cycle.
-/

universe u v

open CategoryTheory DirectSum CommDGAlgCat DerivedGeometry.DGModule DerivedGeometry.SemifreeModule

namespace DerivedGeometry

namespace DGModule

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k} {L M N : DGModule A} (f : homCycles M N 0)

/-- When the cycles of maps into the kernel bound, a map whose differential lands in the kernel
is a cycle up to a map into the kernel. -/
theorem exists_homCycle_comp_eq {n m : ℤ} (hm : n + 1 = m) {g : L.carrier →+ M.carrier}
    (hg : g ∈ gradedHom L M m) (hker : ∀ x, f.1 (homD L M m g x) = 0)
    (hvan : ∀ a : homCycles L (kernel f) n, homClass a = 0) :
    ∃ ξ : homCycles L M m, ∀ x, f.1 (ξ.1 x) = f.1 (g x) := by
  subst hm
  have hD : homD L M (n + 1) g ∈ homCycles L M n := homBoundaries_le_homCycles n ⟨g, hg, rfl⟩
  let a : L.carrier →+ (kernel f).carrier :=
    AddMonoidHom.mk' (fun x => ⟨homD L M (n + 1) g x, hker x⟩) fun x y =>
      Subtype.ext (map_add _ x y)
  have ha : a ∈ homCycles L (kernel f) n :=
    ⟨⟨fun hx => hD.1.1 hx, fun hb x => Subtype.ext (hD.1.2 hb x)⟩, AddMonoidHom.ext fun x =>
      Subtype.ext (DFunLike.congr_fun (show homD L M n (homD L M (n + 1) g) = 0 from hD.2) x)⟩
  obtain ⟨h, hh, hd⟩ := (homClass_eq_zero_iff _).1 (hvan ⟨a, ha⟩)
  refine ⟨⟨g - (kernelIncl f).1.comp h, (gradedHom L M (n + 1)).sub_mem hg
    (by simpa using comp_mem_gradedHom (kernelIncl f).2.1 hh), ?_⟩, fun x => ?_⟩
  · refine AddMonoidHom.ext fun x => ?_
    rw [map_sub, AddMonoidHom.sub_apply, AddMonoidHom.zero_apply, sub_eq_zero]
    exact (congrArg Subtype.val (DFunLike.congr_fun hd x)).symm
  · exact (map_sub f.1 (g x) _).trans ((congrArg (f.1 (g x) - ·) (h x).2).trans (sub_zero _))

end DGModule

namespace SemifreeModule

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} {Q : SemifreeModule R.obj}
  {M W : DGModule R.obj}

/-- A cycle of maps out of a retract up to homotopy of a semifree module, into a connective
module, bounds when the cocycles of the semifree module lift in the degrees where it can differ
from zero. -/
theorem homClass_eq_zero_of_retract (hR : ∀ e < 0, R.obj.deg e = ⊥)
    {p : homCycles Q.toDGModule M 0} {c : homCycles M Q.toDGModule 0}
    (hpc : AddMonoidHom.id _ - p.1.comp c.1 ∈ homBoundaries M M 0)
    (hW : ∀ e < 0, W.deg e = ⊥) {n : ℤ} (hq : ∀ q, -n - 1 < q → Q.LiftsCocycles W n q)
    (a : homCycles M W n) : homClass a = 0 := by
  refine injective_precompClass (i := c) (r := p) hpc n (Eq.trans ?_ (map_zero _).symm)
  have hap : a.1.comp p.1 ∈ homCycles Q.toDGModule W n := comp_mem_homCycles (zero_add n) a.2 p.2
  obtain ⟨h, hh, hd, -⟩ := exists_homD_eq (a := ⟨_, hap⟩) hR hq (h₀ := 0) (zero_mem _)
    fun i hi => by
      rw [map_zero, AddMonoidHom.zero_apply]
      have hm : a.1.comp p.1 (Q.gen i).val ∈ W.deg (Q.degree i + n) := hap.1.1 (Q.gen i).mem
      rw [hW _ (by omega)] at hm
      exact (AddSubgroup.mem_bot.1 hm).symm
  exact (homClass_eq_zero_iff _).2 ⟨h, hh, hd⟩

end SemifreeModule

namespace DG

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k}

/-- The map to a residue field of `H₀`, as a map of modules over the algebra. -/
noncomputable def residueEval (hR : ∀ e : ℤ, e < 0 → ∀ a ∈ R.obj.deg e, a = 0)
    (m : Ideal R.zeroHomology) :
    homCycles (DGModule.self R.obj)
      ((DGModule.self (ofAlgebra k (R.zeroHomology ⧸ m)).obj).restrictScalars
        (residueMap hR m).hom) 0 :=
  let ρ₀ : (DGModule.self R.obj).carrier →+
      ((DGModule.self (ofAlgebra k (R.zeroHomology ⧸ m)).obj).restrictScalars
        (residueMap hR m).hom).carrier :=
    (residueMap hR m).hom.toAlgHom.toRingHom.toAddMonoidHom
  ⟨ρ₀, ⟨fun hx => by rw [add_zero]; exact (residueMap hR m).hom.map_mem hx,
      fun {e b} _ (x : R.obj.carrier) => by
        rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]
        exact map_mul (residueMap hR m).hom.toAlgHom b x⟩,
    AddMonoidHom.ext fun x => by
      rw [homD_apply, Int.negOnePow_zero, Units.val_one, one_smul]
      exact sub_eq_zero.2 ((residueMap hR m).hom.map_d x).symm⟩

variable [Algebra ℚ k] (G : FreeGenerators R) (hR : ∀ e : ℤ, e < 0 → ∀ a ∈ R.obj.deg e, a = 0)
  {m : Ideal R.zeroHomology} {φ : G.Index → R.zeroHomology ⧸ m}

/-- A lift of the form takes the differential of a generator of degree two to the value of the
form on the linear boundary. -/
theorem residueEval_extendDeg_differential {v : G.Index → R.obj.carrier}
    (hv : ∀ j, G.degree j = 1 → Ideal.Quotient.mk m (G.classZero (v j)) = φ j) {i : G.Index}
    (hi : G.degree i = 2) :
    (residueEval hR m).1 (G.differentialsModule.extendDeg (V := DGModule.self R.obj) (-1)
        (fun j => v j) (G.partialD (R.obj.d (G.gen i)))) =
      Finsupp.linearCombination R.zeroHomology φ (G.linearPart (R.obj.d (G.gen i))) := by
  classical
  have hlin : ∀ j, G.classZero (G.partialD (R.obj.d (G.gen i)) j) =
      G.linearPart (R.obj.d (G.gen i)) j := fun j => G.classZero_partialD _ j
  generalize hx : G.partialD (R.obj.d (G.gen i)) = x at hlin ⊢
  let g := G.differentialsModule.extendDeg (V := DGModule.self R.obj) (-1) fun j => v j
  have hgx : g x = x.sum fun j c => g (Finsupp.single j c : G.Index →₀ R.obj.carrier) := by
    conv_lhs => rw [← x.sum_single]
    exact map_sum g _ _
  change (residueEval hR m).1 (g x) = _
  rw [hgx, map_finsuppSum, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum,
    Finset.sum_subset (s₁ := (G.linearPart (R.obj.d (G.gen i))).support) (s₂ := x.support)
      (fun j hj => Finsupp.mem_support_iff.2 fun h => Finsupp.mem_support_iff.1 hj
        (by rw [← hlin, h, map_zero]))
      fun j _ hj => by rw [Finsupp.notMem_support_iff.1 hj, zero_smul]]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine (congrArg (residueEval hR m).1 (extendDeg_single (F := G.differentialsModule)
    (V := DGModule.self R.obj) (-1) (fun j => v j) j (x j))).trans ?_
  change Ideal.Quotient.mk m (G.classZero (Twist.twistPow R.obj (-1) (x j) * v j)) = _
  rw [map_mul, map_mul, G.classZero_twistPow, hlin]
  by_cases hj : G.degree j = 1
  · rw [hv j hj]
    exact (Algebra.smul_def _ _).symm
  · have hne : ((G.degree j : ℕ) : ℤ) ≠ (G.degree i : ℤ) - 1 := by omega
    rw [G.linearPart_apply_eq_zero (R.obj.d_mem (G.gen_mem i)) hne, map_zero, zero_mul, zero_smul]

/-- The differential of a lift of a form killing the linear boundaries vanishes at the point. -/
theorem residueEval_homD_extendDeg {v : G.Index → R.obj.carrier}
    (hmem : ∀ i, v i ∈ R.obj.deg ((G.degree i : ℤ) + -1))
    (hv : ∀ j, G.degree j = 1 → Ideal.Quotient.mk m (G.classZero (v j)) = φ j)
    (hv0 : ∀ j, G.degree j = 2 → v j = 0)
    (hφ : ∀ i, G.degree i = 2 →
      Finsupp.linearCombination R.zeroHomology φ (G.linearPart (R.obj.d (G.gen i))) = 0)
    (x : G.differentialsModule.toDGModule.carrier) :
    (residueEval hR m).1 (homD G.differentialsModule.toDGModule (DGModule.self R.obj) (-1)
      (G.differentialsModule.extendDeg (V := DGModule.self R.obj) (-1) fun j => v j) x) = 0 := by
  let Ω := G.differentialsModule
  let g := Ω.extendDeg (V := DGModule.self R.obj) (-1) fun j => v j
  have hD := homD_mem Ω.toDGModule (DGModule.self R.obj) (extendDeg_mem (F := Ω) (-1) hmem)
  refine (apply_congr (F := Ω) (g := 0) (comp_mem_gradedHom (residueEval hR m).2.1 hD)
    (zero_mem _) x fun i _ => ?_).trans rfl
  change (residueEval hR m).1 (homD Ω.toDGModule (DGModule.self R.obj) (-1) g (Ω.gen i).val) = 0
  by_cases hi : G.degree i = 2
  · change (residueEval hR m).1 ((DGModule.self R.obj).d (g (Ω.gen i).val) -
      ((-1 : ℤ).negOnePow : ℤ) • g (Ω.toDGModule.d (Ω.gen i).val)) = 0
    have h0 : g (Ω.gen i).val = 0 := (extendDeg_gen (F := Ω) _ _ i).trans (hv0 i hi)
    rw [h0, map_zero, zero_sub, map_neg, map_zsmul]
    refine neg_eq_zero.2 ((congrArg (_ • ·) ?_).trans (smul_zero _))
    exact (congrArg (fun y => (residueEval hR m).1 (g y)) (Ω.d_gen i)).trans
      ((residueEval_extendDeg_differential G hR hv hi).trans (hφ i hi))
  · have hm : homD Ω.toDGModule (DGModule.self R.obj) (-1) g (Ω.gen i).val ∈
        R.obj.deg ((G.degree i : ℤ) + (-1 - 1)) := hD.1 (Ω.gen i).mem
    exact eq_zero_of_mem_degreeZeroDeg (k := k) (A := R.zeroHomology ⧸ m) (by omega)
      ((residueMap hR m).hom.map_mem hm)

/-- **Dual derivations**: a linear form on the generators of degree one at a closed point that
kills the linear boundaries comes from a cycle of maps `Ω → R` of degree `-1`. -/
theorem exists_homCycle_of_linearForm {Q : SemifreeModule R.obj}
    (hQ : IsSemifreeResolution Q (differentials R))
    (hfin : ∀ q, {i | Q.degree i = q}.Finite)
    (hvan : ∀ m : Ideal R.zeroHomology, m.IsMaximal → ∀ q, 2 ≤ q →
      (Q.baseChange (residueMap hR m).hom).toDGModule.HomologyVanishes q)
    (φ : G.Index → R.zeroHomology ⧸ m)
    (hφ : ∀ i, G.degree i = 2 →
      Finsupp.linearCombination R.zeroHomology φ (G.linearPart (R.obj.d (G.gen i))) = 0) :
    ∃ ξ : homCycles (differentials R) (DGModule.self R.obj) (-1), ∀ i, G.degree i = 1 →
      Ideal.Quotient.mk m (G.classZero ((derivationOfCycle ξ).1 (G.gen i))) = φ i := by
  classical
  have hlift : ∀ i, ∃ y ∈ R.obj.deg 0, Ideal.Quotient.mk m (G.classZero y) = φ i := fun i => by
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (φ i)
    obtain ⟨y, hy, rfl⟩ := G.exists_classZero_eq x
    exact ⟨y, hy, hx⟩
  choose val hval hval' using hlift
  let v : G.Index → R.obj.carrier := fun i => if G.degree i = 1 then val i else 0
  let Ω := G.differentialsModule
  let g := Ω.extendDeg (V := DGModule.self R.obj) (-1) fun j => v j
  have hv : ∀ i : G.Index, v i ∈ R.obj.deg ((G.degree i : ℤ) + -1) := fun i => by
    by_cases h : G.degree i = 1
    · simpa [v, h] using hval i
    · simp [v, h]
  have hg : g ∈ gradedHom Ω.toDGModule (DGModule.self R.obj) (-1) := extendDeg_mem _ hv
  let ε := residueEval hR m
  obtain ⟨p, hp, c, hc, h₁, hh₁, hd₁⟩ := G.exists_retraction_of_resolution hQ
  obtain ⟨ξ, hξ⟩ := exists_homCycle_comp_eq (n := -2) ε (show (-2 : ℤ) + 1 = -1 by norm_num) hg
    (residueEval_homD_extendDeg G hR hv
      (fun j hj => (congrArg (Ideal.Quotient.mk m <| G.classZero ·) (if_pos hj)).trans (hval' j))
      (fun j hj => if_neg (by omega)) hφ)
    (homClass_eq_zero_of_retract (W := kernel ε) (p := ⟨p, hp⟩) (c := ⟨c, hc⟩)
      (fun e he => eq_bot_iff.2 fun x hx => hR e he x hx)
      ⟨-h₁, by simpa using neg_mem hh₁, by rw [map_neg, zero_add, hd₁, neg_sub]⟩
      (fun e he => (AddSubgroup.eq_bot_iff_forall _).2 fun x hx => Subtype.ext (hR e he x.1 hx))
      fun q hq => liftsCocycles_of_residue_vanishing hR (hfin q)
        fun m' hm' => hvan m' hm' q (by omega))
  refine ⟨⟨ξ.1.comp (toHomCycle G.ofDifferentials).1,
    comp_mem_homCycles (zero_add (-1)) ξ.2 (toHomCycle G.ofDifferentials).2⟩, fun i hi => ?_⟩
  have e : G.ofDifferentials.toLinearMap (universalDerivation R (G.gen i)) = (Ω.gen i).val := by
    refine Eq.trans ?_ (G.coordinates_combineD (Finsupp.single i 1))
    rw [Finsupp.linearCombination_single, one_smul]
    rfl
  rw [derivationOfCycle_apply]
  change ε.1 (ξ.1 (G.ofDifferentials.toLinearMap (universalDerivation R (G.gen i)))) = φ i
  refine ((congrArg (fun y => ε.1 (ξ.1 y)) e).trans (hξ _)).trans ?_
  refine (congrArg ε.1 (extendDeg_gen (F := Ω) (-1) _ i)).trans ?_
  exact (congrArg (Ideal.Quotient.mk m <| G.classZero ·) (if_pos hi)).trans (hval' i)

end DG

end DerivedGeometry
