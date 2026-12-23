/-
A middle class of a winding diagram is a hook, given the counts at one choice of structures.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.WindingCounts
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.WindingDiagCount
import Canon.Lemmas.FloerAnalysis.SURG.WindingMiddle

/-!
# The middle classes of a winding diagram are hooks

Let the counts of a winding triple have their formal properties, let the surgery's diagram have no
periodic domain and let the triangles of index zero in the classes that vanish at the test points
beside each generator be odd in number.  Between different generators of a middle class the
selected triangles are steps, which form no cycle, and from a generator to the one beside it they
are odd in number.  So the class has the rank of the hook of the knot complex at its label.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.middle_class_triangular`: the counts on the class.
* `FloerAnalysis.Surgery.WindingFrame.finrank_middle_class_eq_hook`: its rank.
-/

noncomputable section

open scoped Manifold ContDiff Real
open Set Function Module HeegaardFloer Manifold3 KnotFloer

namespace FloerAnalysis.Surgery.WindingFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} (F : WindingFrame S d) {a b : ℕ} {Hb H : Fin d → ℝ → ℝ} {t : ℤ}

/-- Whether the triangles of index zero in the classes that vanish at the test points beside every
generator with at least, or at most, `a` turns are odd in number, for the basepoint at `r`. -/
def HasOddDiagTriangles (a b : ℕ) {r : ℝ} (hr : |r| ≤ 1 / 4) (hr0 : r ≠ 0)
    (K : (F.tripleAt a b hr hr0).FamilyOn) : Prop :=
  ∀ (σ : Fin d → Circle) (k : ℕ), IsCrossingTuple (range ∘ F.lower) F.core σ → k ≤ a + b →
    ((r = -(1 / 4) ∧ a ≤ k) ∨ (r = 1 / 4 ∧ k ≤ a)) →
    ∀ (x : (F.tripleAt a b hr hr0).Generator 0 1) (y : (F.tripleAt a b hr hr0).Generator 1 2)
      (v : (F.tripleAt a b hr hr0).Generator 0 2),
      x.1 = SymmetricProductSpace.mk (fun j =>
        F.winding a b j (windingTuple (fun _ => id) F.μ (1 / 2) (1 / 4) a b F.s₀ σ k j)) →
      y.1 = F.theta a b → v.1 = SymmetricProductSpace.mk (fun j => F.core j (σ j)) →
      Odd {u | ∃ ψ : (F.tripleAt a b hr hr0).TriClass x y v,
        (∀ p ∈ F.diagTestPoints a b σ k hr hr0,
          IsTriangleMultiplicity (S := (F.tripleAt a b hr hr0).Surface) p ψ 0) ∧
        (∀ μ, IsTriangleIndex (range ∘ (F.tripleAt a b hr hr0).curve 0)
          (range ∘ (F.tripleAt a b hr hr0).curve 1) (range ∘ (F.tripleAt a b hr hr0).curve 2) ψ μ ↔
            μ = 0) ∧
        u ∈ triangleModuli 𝓘(ℝ, Fin (F.tripleAt a b hr hr0).d → ℂ) K ψ}.ncard

variable {F} (Δ : MultiAnalyticData (F.tripleW a b)) (hz : F.zPoint ∈ Δ.marked)
  {J : Fin 3 → Fin 3 → ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {T : ℝ} {K : (F.tripleW a b).FamilyOn}
  (hfam : IsTriangleFamily (range ∘ (F.tripleW a b).curve 0) (range ∘ (F.tripleW a b).curve 1)
    (range ∘ (F.tripleW a b).curve 2) Δ.marked Δ.nearDiagonal Δ.metric (J 0 1) (J 1 2) (J 0 2) T K)
  (hW : IsWindingData (F.band F.μ) F.lower F.core F.longFamily (F.level F.μ) F.μ F.s₀
    (fun _ => id) F.map Hb H)

include hfam hW hz in
/-- **The counts on a middle class are triangular**: one from a generator to the one beside it,
and steps, which form no cycle, between different ones. -/
theorem middle_class_triangular
    (hnull : ∀ f : S → ℤ, IsPeriodicDomain univ (circleSet F.lower)
      (circleSet (F.winding a b)) (range (F.tripleZ a b).w) f →
        ∀ q ∉ circleSet F.lower ∪ circleSet (F.winding a b), f q = 0)
    (hoddW : F.HasOddDiagTriangles a b (r := -(1 / 4)) (by norm_num) (by norm_num) K)
    (hoddZ : F.HasOddDiagTriangles a b (r := 1 / 4) (by norm_num) (by norm_num) K)
    {Q K' : Set S} {circ : S → Fin d} {lo hi : S → ℝ}
    {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S}
    (hfar : HS.IsFarData F.lower F.core Q K' circ lo hi ch q) (hHK : Disjoint F.halfBands K')
    (hwQ : F.band F.μ (F.s₀, -(3 / 4)) ∈ Q) (hzQ : F.band F.μ (F.s₀, 3 / 4) ∈ Q)
    (hadm : IsAdmissibleDiagram univ F.lower F.core {F.band F.μ (F.s₀, -(3 / 4))} ∧
      IsAdmissibleDiagram univ F.lower F.core {F.band F.μ (F.s₀, 3 / 4)})
    {L : Type*} {lab : (F.tripleW a b).Generator 0 1 → L} {l : L}
    (E : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)) ≃ {x // lab x ∈ ({l} : Set L)})
    (hE : ∀ v, ∃ (σ : Fin d → Circle) (k : ℕ), IsCrossingTuple (range ∘ F.lower) F.core σ ∧
      v.1 = SymmetricProductSpace.mk (fun j => F.core j (σ j)) ∧ k ≤ a + b ∧
      t = (k : ℤ) - a - baseTurns F.s₀ F.μ Hb σ ∧
      (E v).1.1 = SymmetricProductSpace.mk fun j => F.winding a b j
        (windingTuple (fun _ => id) F.μ (1 / 2) (1 / 4) a b F.s₀ σ k j)) :
    let N := fun x y : {x // lab x ∈ ({l} : Set L)} => ((if F.coreGrading Hb (E.symm y).1 ≤ t then
        Nat.card ((F.tripleW a b).TrianglePoints
          (F.columnSelection a b (fun v => F.coreGrading Hb v.1) t) 0
          ((F.tripleW a b).ModuliPoints K) x.1 (F.thetaGenerator a b) (E.symm y))
      else Nat.card ((F.tripleZ a b).TrianglePoints
          (F.rowSelection a b (fun v => F.coreGrading Hb v.1) t) 0
          ((F.tripleW a b).ModuliPoints K) x.1 (F.thetaGenerator a b) (E.symm y))) : ZMod 2)
    let R := fun x y : {x // lab x ∈ ({l} : Set L)} =>
      F.JoinsBelow Hb a b t (E.symm x) (E.symm y) ∨ F.JoinsAbove Hb a b t (E.symm x) (E.symm y)
    (∀ x, N x x = 1) ∧ (∀ x y, x ≠ y → N x y ≠ 0 → R x y) ∧
      ∀ x, ¬ Relation.TransGen R x x := by
  classical
  -- the turns of the generator over a generator of the knot's diagram
  have hgen : ∀ x : {x // lab x ∈ ({l} : Set L)}, ∃ k : ℕ,
      IsCrossingTuple (range ∘ F.lower) F.core (torusParam F.core (E.symm x).1) ∧
      (E.symm x).1 = SymmetricProductSpace.mk
        (fun j => F.core j (torusParam F.core (E.symm x).1 j)) ∧
      k ≤ a + b ∧ (k : ℤ) = a + t - F.coreGrading Hb (E.symm x).1 ∧
      x.1.1 = SymmetricProductSpace.mk (fun j => F.winding a b j (windingTuple (fun _ => id)
        F.μ (1 / 2) (1 / 4) a b F.s₀ (torusParam F.core (E.symm x).1) k j)) ∧
      torusParam (F.winding a b) x.1.1 = windingTuple (fun _ => id) F.μ (1 / 2) (1 / 4) a b F.s₀
        (torusParam F.core (E.symm x).1) k := by
    intro x
    obtain ⟨σ, k, hσ, hv, hk, ht, hx⟩ := hE (E.symm x)
    rw [E.apply_symm_apply] at hx
    obtain rfl : torusParam F.core (E.symm x).1 = σ :=
      (isClosedEmbedding_mk_curves F.isCurveFamily_core).injective
        ((mk_torusParam (c := F.core) (E.symm x).2.2).trans hv)
    refine ⟨k, hσ, hv, hk, ?_, hx, (isClosedEmbedding_mk_curves (F.isCurveFamily_winding a b)).injective
      ((mk_torusParam (c := F.winding a b) x.1.2.2).trans hx)⟩
    rw [coreGrading]
    omega
  have hturns : ∀ x : {x // lab x ∈ ({l} : Set L)}, ∀ k : ℕ,
      (k : ℤ) = a + t - F.coreGrading Hb (E.symm x).1 →
        F.classTurns Hb a b t (E.symm x) = k := fun x k hk => by
    show ((a : ℤ) + t - F.coreGrading Hb (E.symm x).1).toNat = k
    omega
  dsimp only
  refine ⟨fun x => ?_, fun x y hxy hne => ?_, fun x hx => ?_⟩
  · obtain ⟨k, hσ, hv, hk, he, hx, -⟩ := hgen x
    split_ifs with hA'
    · refine ZMod.natCast_eq_one_iff_odd.2 ((congrArg Odd (F.natCard_trianglePoints_diag hσ hk hW
        (Or.inl ⟨rfl, by omega⟩) hnull Δ hfam hx rfl hv
        (Sel := F.columnSelection a b (fun v => F.coreGrading Hb v.1) t) ?_)).mpr
        (hoddW _ k hσ hk (Or.inl ⟨rfl, by omega⟩) _ _ _ hx rfl hv))
      intro ψ hψ nw nz hw hz'
      obtain rfl : nw = 0 := (hψ ⟨0, one_pos⟩ nw).1 hw
      have hzoff : F.zPoint ∉ (⋃ i, familySet (F.tripleW a b).curve i) :=
        (F.points_notMem_familySet a b).2
      constructor
      · intro hsel
        have e : nz = t - F.coreGrading Hb (E.symm x).1 :=
          (existsUnique_isTriangleMultiplicity ((F.tripleW a b).notMem_circle hzoff 0)
            ((F.tripleW a b).notMem_circle hzoff 1) ((F.tripleW a b).notMem_circle hzoff 2)
            ψ).unique hz' hsel
        omega
      · intro h
        show IsTriangleMultiplicity (S := (F.tripleW a b).Surface) F.zPoint ψ
          (t - F.coreGrading Hb (E.symm x).1)
        rwa [show t - F.coreGrading Hb (E.symm x).1 = nz by omega]
    · refine ZMod.natCast_eq_one_iff_odd.2 ((congrArg Odd (F.natCard_trianglePoints_diag hσ hk hW
        (Or.inr ⟨rfl, by omega⟩) hnull (F.zData Δ hz) hfam hx rfl hv
        (Sel := F.rowSelection a b (fun v => F.coreGrading Hb v.1) t) ?_)).mpr
        (hoddZ _ k hσ hk (Or.inr ⟨rfl, by omega⟩) _ _ _ hx rfl hv))
      intro ψ hψ nw nz hw hz'
      obtain rfl : nz = 0 := (hψ ⟨0, one_pos⟩ nz).1 hz'
      have hwoff : F.wPoint ∉ (⋃ i, familySet (F.tripleZ a b).curve i) :=
        (F.points_notMem_familySet a b).1
      constructor
      · intro hsel
        have e : nw = F.coreGrading Hb (E.symm x).1 - t :=
          (existsUnique_isTriangleMultiplicity ((F.tripleZ a b).notMem_circle hwoff 0)
            ((F.tripleZ a b).notMem_circle hwoff 1) ((F.tripleZ a b).notMem_circle hwoff 2)
            ψ).unique hw hsel
        omega
      · intro h
        show IsTriangleMultiplicity (S := (F.tripleZ a b).Surface) F.wPoint ψ
          (F.coreGrading Hb (E.symm x).1 - t)
        rwa [show F.coreGrading Hb (E.symm x).1 - t = nw by omega]
  · obtain ⟨k, -, -, hk, he, -, hpar⟩ := hgen x
    rw [← hturns x k he] at hpar
    exact steps_of_natCard_ne_zero hW
      (fun x' v ψ hn => hasPositiveDomain_of_mem_triangleModuli Δ hfam x' _ v ψ hn)
      (E.symm.injective.ne hxy) (by omega) (by omega) hpar hne
  · exact not_transGen_self_of_steps hfar hHK hwQ hzQ hadm.1 hadm.2 (E.symm x)
      (Relation.TransGen.lift E.symm (fun _ _ h => h) x x hx)

include hfam hW hz in
/-- **A middle class is a hook.** -/
theorem finrank_middle_class_eq_hook
    (hcnt : F.HasSelectedCounts a b (fun v => F.coreGrading Hb v.1) t (J 0 1) (J 1 2) (J 0 2)
      ((F.tripleW a b).ModuliPoints K) (F.thetaGenerator a b))
    (hnull : ∀ f : S → ℤ, IsPeriodicDomain univ (circleSet F.lower)
      (circleSet (F.winding a b)) (range (F.tripleZ a b).w) f →
        ∀ q ∉ circleSet F.lower ∪ circleSet (F.winding a b), f q = 0)
    (hoddW : F.HasOddDiagTriangles a b (r := -(1 / 4)) (by norm_num) (by norm_num) K)
    (hoddZ : F.HasOddDiagTriangles a b (r := 1 / 4) (by norm_num) (by norm_num) K)
    {Q K' : Set S} {circ : S → Fin d} {lo hi : S → ℝ}
    {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S}
    (hfar : HS.IsFarData F.lower F.core Q K' circ lo hi ch q) (hHK : Disjoint F.halfBands K')
    (hwQ : F.band F.μ (F.s₀, -(3 / 4)) ∈ Q) (hzQ : F.band F.μ (F.s₀, 3 / 4) ∈ Q)
    (hadm : IsAdmissibleDiagram univ F.lower F.core {F.band F.μ (F.s₀, -(3 / 4))} ∧
      IsAdmissibleDiagram univ F.lower F.core {F.band F.μ (F.s₀, 3 / 4)})
    {L : Type*} {lab : (F.tripleW a b).Generator 0 1 → L} {l : L}
    (hlab : ∀ x y, ((F.tripleW a b).pair 0 1 (by decide)).hatDifferential (J 0 1)
      (Finsupp.single x 1) y ≠ 0 → lab y = lab x)
    (E : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)) ≃ {x // lab x ∈ ({l} : Set L)})
    (hE : ∀ v, ∃ (σ : Fin d → Circle) (k : ℕ), IsCrossingTuple (range ∘ F.lower) F.core σ ∧
      v.1 = SymmetricProductSpace.mk (fun j => F.core j (σ j)) ∧ k ≤ a + b ∧
      t = (k : ℤ) - a - baseTurns F.s₀ F.μ Hb σ ∧
      (E v).1.1 = SymmetricProductSpace.mk fun j => F.winding a b j
        (windingTuple (fun _ => id) F.μ (1 / 2) (1 / 4) a b F.s₀ σ k j))
    (C : KnotComplex ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)))
    (hC : C.differential = minusDifferential (range ∘ F.lower) (range ∘ F.core)
      (fun _ : Fin 1 => F.wPoint) (J 0 2))
    {κ : ℤ} (hA : ∀ v, C.alexander v = F.coreGrading Hb v.1 + κ) :
    finrank (ZMod 2) (differentialHomology (levelComponent lab lab {l}
        (((F.tripleW a b).pair 0 1 (by decide)).hatDifferential (J 0 1)))) =
      finrank (ZMod 2) (hatSurgeryHomology C (t + κ)) := by
  obtain ⟨hdiag, hoff, hacyc⟩ := middle_class_triangular Δ hz hfam hW hnull hoddW hoddZ hfar hHK
    hwQ hzQ hadm E hE
  exact finrank_class_eq_hook hcnt hlab E.symm hdiag hoff hacyc C hC hA

end FloerAnalysis.Surgery.WindingFrame
