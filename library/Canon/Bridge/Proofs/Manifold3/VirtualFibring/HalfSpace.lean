/-
A cycle above a band of simply connected pieces bounds above the band.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Hurewicz
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.SmallChains

/-!
# High cycles bound high

In a space with a height whose band between two levels has only null-homotopic loops, a one-cycle
above the lower level that bounds at all bounds above the lower level: a filling is subdivided
until each triangle lies above the lower or below the upper level, and the common boundary of the
two parts, which lies in the band, bounds there.

* `Canon.exists_boundary_eq_of_loops_null`: in a space whose loops are null-homotopic one-cycles
  bound.
* `Canon.exists_boundary_eq_above`: the filling above the lower level.
-/

noncomputable section

open Set CategoryTheory

namespace Canon

variable {X : Type} [TopologicalSpace X]

/-- In a space whose loops are null-homotopic the one-cycles bound; connectedness is not asked
for. -/
theorem exists_boundary_eq_of_loops_null
    (hnull : ∀ (x : X) (l : Path x x), l.Homotopic (Path.refl x))
    (z : singularChains X 1) (hz : singularBoundary X 0 z = 0) :
    ∃ w, singularBoundary X 1 w = z := by
  classical
  -- a base point for each path component and a path from it to every point
  let b : X → X := fun y => Quotient.out (Quotient.mk (pathSetoid X) y)
  have hb : ∀ y, Joined (b y) y := fun y =>
    Quotient.exact (Quotient.out_eq (Quotient.mk (pathSetoid X) y))
  have hbeq : ∀ {a c : X}, Joined a c → b a = b c := fun {a c} h =>
    congrArg Quotient.out (Quotient.sound (s := pathSetoid X) h)
  let K : X → (singularChainComplex X).opcycles 1 := fun y =>
    Hurewicz.pathClass (hb y).somePath
  let v : Fin 2 → stdSimplex ℝ (Fin 2) := fun i => stdSimplex.vertex i
  have hσ : ∀ σ : SingularSimplex X 1,
      Hurewicz.class' σ = K (σ (v 1)) - K (σ (v 0)) := by
    intro σ
    let p : Path (σ (v 0)) (σ (v 1)) :=
      { toFun := fun t => σ (stdSimplexHomeomorphUnitInterval.symm t)
        source' := congrArg σ (stdSimplexHomeomorphUnitInterval.symm_apply_eq.2 (Subtype.ext
          (by simp [v, stdSimplexHomeomorphUnitInterval, stdSimplexEquivIcc])))
        target' := congrArg σ (stdSimplexHomeomorphUnitInterval.symm_apply_eq.2 (Subtype.ext
          (by simp [v, stdSimplexHomeomorphUnitInterval, stdSimplexEquivIcc]))) }
    have hp : Hurewicz.pathSimplex p = σ := by
      ext s
      exact congrArg σ (stdSimplexHomeomorphUnitInterval.symm_apply_apply s)
    have he : b (σ (v 0)) = b (σ (v 1)) := hbeq ⟨p⟩
    let q : Path (σ (v 0)) (σ (v 1)) :=
      ((hb (σ (v 0))).somePath.symm.cast rfl he.symm).trans (hb (σ (v 1))).somePath
    have hloop : p.Homotopic q := by
      have h := hnull _ (p.trans q.symm)
      rw [← Path.Homotopic.Quotient.eq, Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.mk_refl] at h
      rw [← Path.Homotopic.Quotient.eq]
      have h' := congrArg (fun r => Path.Homotopic.Quotient.trans r (Path.Homotopic.Quotient.mk q)) h
      simpa [Path.Homotopic.Quotient.trans_assoc] using h'
    have hcast : ∀ {a b a' b' : X} (r : Path a b) (h : a' = a) (h' : b' = b),
        Hurewicz.pathClass (r.cast h h') = Hurewicz.pathClass r := fun _ _ _ => rfl
    calc Hurewicz.class' σ = Hurewicz.pathClass p := by rw [Hurewicz.pathClass, hp]
      _ = Hurewicz.pathClass q := Hurewicz.pathClass_homotopic hloop
      _ = _ := by
        rw [Hurewicz.pathClass_trans, hcast, Hurewicz.pathClass_symm]
        exact neg_add_eq_sub _ _
  have hop : ((singularChainComplex X).pOpcycles 1).hom z = 0 := by
    let f : singularChains X 0 →+ (singularChainComplex X).opcycles 1 :=
      evalChain fun τ => K (τ (stdSimplex.vertex 0))
    have key := DFunLike.congr_fun (singularChains_addHom_ext
      (f := ((singularChainComplex X).pOpcycles 1).hom.toAddMonoidHom)
      (g := f.comp (singularBoundary X 0)) fun σ => by
        show Hurewicz.class' σ = f (singularBoundary X 0 σ.toChain)
        rw [hσ σ, singularBoundary_toChain, map_sum, Fin.sum_univ_two]
        simp only [map_zsmul, f, evalChain_toChain, Fin.val_zero, pow_zero, one_smul,
          Fin.val_one, pow_one]
        simp [v, SingularSimplex.face, stdSimplex.map_vertex, Fin.succAbove, sub_eq_add_neg]) z
    simpa [hz] using key
  -- what vanishes among the chains modulo boundaries is a boundary
  have hexact : (ShortComplex.mk ((singularChainComplex X).d 2 1)
      ((singularChainComplex X).pOpcycles 1) ((singularChainComplex X).d_pOpcycles 2 1)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _
      ((singularChainComplex X).opcyclesIsCokernel 2 1 (by simp))
  exact (ShortComplex.moduleCat_exact_iff _).1 hexact z hop

/-- **High cycles bound high.**  If the loops in the band `a < h < b` are null-homotopic in it, a
one-cycle above `a` that bounds bounds above `a`. -/
theorem exists_boundary_eq_above {h : X → ℝ} (hh : Continuous h) {a b : ℝ} (hab : a < b)
    (hnull : ∀ (x : {x : X // a < h x ∧ h x < b}) (l : Path x x), l.Homotopic (Path.refl x))
    {z : singularChains X 1} (hz : z ∈ chainsWithin {x | a < h x} 1)
    (hbd : ∃ w, singularBoundary X 1 w = z) :
    ∃ w ∈ chainsWithin {x | a < h x} 2, singularBoundary X 1 w = z := by
  obtain ⟨c, hc⟩ := hbd
  set A : Set X := {x | a < h x}
  set B : Set X := {x | h x < b}
  have hU : ∀ i : Bool, IsOpen (cond i A B) := fun i => by
    cases i
    exacts [isOpen_lt hh continuous_const, isOpen_lt continuous_const hh]
  have hcover : ∀ x, ∃ i : Bool, x ∈ cond i A B := fun x => by
    by_cases hx : a < h x
    · exact ⟨true, hx⟩
    · exact ⟨false, (not_lt.1 hx).trans_lt hab⟩
  obtain ⟨w, hw, hwz⟩ := exists_smallChains_boundary_eq hU hcover
    (chainsWithin_le_smallChains (fun i : Bool => cond i A B) true hz) hc
  obtain ⟨wA, hwA, wB, hwB, rfl⟩ := mem_smallChains_pair hw
  -- the common boundary lies in the band, so bounds there
  set z' := singularBoundary X 1 wB with hz'
  have hz'A : z' ∈ chainsWithin A 1 := by
    rw [show z' = z - singularBoundary X 1 wA by rw [← hwz, map_add, add_sub_cancel_left]]
    exact sub_mem hz (singularBoundary_mem_chainsWithin hwA)
  have hz'band : z' ∈ chainsWithin {x | a < h x ∧ h x < b} 1 :=
    mem_chainsWithin_inter hz'A (singularBoundary_mem_chainsWithin hwB)
  set z₀ := chainRestriction (A := {x | a < h x ∧ h x < b}) 1 z'
  have hpush : pushChain (subtypeInclusion _) 1 z₀ = z' := pushChain_chainRestriction hz'band
  have hz₀ : singularBoundary _ 0 z₀ = 0 := by
    have h0 : pushChain (subtypeInclusion {x | a < h x ∧ h x < b}) 0
        (singularBoundary _ 0 z₀) = 0 := by
      rw [pushChain_singularBoundary, hpush, hz', singularBoundary_boundary]
    simpa [chainRestriction_pushChain] using
      congrArg (chainRestriction (A := {x | a < h x ∧ h x < b}) 0) h0
  obtain ⟨d, hd⟩ : ∃ d, singularBoundary {x | a < h x ∧ h x < b} 1 d = z₀ :=
    exists_boundary_eq_of_loops_null hnull z₀ hz₀
  refine ⟨wA + pushChain (subtypeInclusion {x | a < h x ∧ h x < b}) 2 d,
    add_mem hwA (pushChain_mem _ (fun x => x.2.1) d), ?_⟩
  rw [map_add, ← pushChain_singularBoundary, hd, hpush, hz', ← map_add]
  exact hwz

end Canon
