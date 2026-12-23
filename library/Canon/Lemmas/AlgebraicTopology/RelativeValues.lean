/-
A class of the first relative cohomology is determined by its values on loops and paths.
-/
import Canon.Lemmas.AlgebraicTopology.CoboundaryClass

/-!
# Classes of `H^1(X, S; A)` are determined by their values

A class of the first relative cohomology `H^1(X, S; A)` which vanishes on every loop of `X` and
on every path between two points of `S` is zero: a relative cocycle `φ` of the class is the
coboundary of the function whose value at `x` is the value of `φ` on a path to `x` from a point
of `S`, or from a fixed point of the path component of `x` when this component does not meet
`S`.  So two classes with the same values on loops and on paths between points of `S` are equal.

## Main results

* `AlgebraicTopology.relativeCohomology.eq_zero_of_evalLoop_of_evalPath`: a class which
  vanishes on loops and on paths between points of `S` is zero.
* `AlgebraicTopology.relativeCohomology.evalPath_symm`,
  `AlgebraicTopology.relativeCohomology.evalPath_eq_evalLoop`: the value on a reversed path,
  and on a path with equal ends.
-/

universe u v w

namespace AlgebraicTopology

variable {R : Type w} [CommRing R] {X : Type u} [TopologicalSpace X] {A : Type v}
  [AddCommGroup A] [Module R A]

namespace relativeCohomology

/-- The value of a relative class on a reversed path is the opposite value. -/
theorem evalPath_symm (S : Set X) {x y : X} (hx : x ∈ S) (hy : y ∈ S) (γ : Path x y)
    (c : relativeCohomology R X A S 1) :
    evalPath R A S hy hx γ.symm c = -evalPath R A S hx hy γ c := by
  induction c using Submodule.Quotient.induction_on with
  | H φ => exact SingularCochain.map_ofPath_symm (relativeCocycles_mem_oneCocycles S φ) γ

/-- The value of a relative class on a path from a point of `S` to itself is its value on the
path as a loop. -/
theorem evalPath_eq_evalLoop (S : Set X) {x : X} (hx : x ∈ S) (γ : Path x x)
    (c : relativeCohomology R X A S 1) :
    evalPath R A S hx hx γ c = evalLoop R A S γ c := by
  induction c using Submodule.Quotient.induction_on with
  | H φ => rfl

/-- A class of `H^1(X, S; A)` which vanishes on every loop and on every path between two points
of `S` is zero. -/
theorem eq_zero_of_evalLoop_of_evalPath (S : Set X) (c : relativeCohomology R X A S 1)
    (hloop : ∀ (x : X) (γ : Path x x), evalLoop R A S γ c = 0)
    (hpath : ∀ (x y : X) (hx : x ∈ S) (hy : y ∈ S) (γ : Path x y),
      evalPath R A S hx hy γ c = 0) :
    c = 0 := by
  classical
  induction c using Submodule.Quotient.induction_on with
  | H φ =>
    have hφ := relativeCocycles_mem_oneCocycles S φ
    have hloop' : ∀ (x : X) (γ : Path x x),
        (φ : singularCochain X A 1) (SingularSimplex.ofPath γ) = 0 := hloop
    have hpath' : ∀ (x y : X), x ∈ S → y ∈ S → ∀ γ : Path x y,
        (φ : singularCochain X A 1) (SingularSimplex.ofPath γ) = 0 :=
      fun x y hx hy γ => hpath x y hx hy γ
    -- the value of the cocycle on a path depends on its ends only
    have hends : ∀ (x y : X) (γ δ : Path x y),
        (φ : singularCochain X A 1) (SingularSimplex.ofPath γ) =
          (φ : singularCochain X A 1) (SingularSimplex.ofPath δ) := by
      intro x y γ δ
      have h := hloop' x (γ.trans δ.symm)
      rw [SingularCochain.map_ofPath_trans hφ, SingularCochain.map_ofPath_symm hφ] at h
      exact add_neg_eq_zero.1 h
    -- a point of each path component
    let rep : X → X := fun x => (Quotient.mk (pathSetoid X) x).out
    have hrep : ∀ x, Joined (rep x) x := fun x =>
      @Quotient.exact X (pathSetoid X) _ _ (Quotient.out_eq (Quotient.mk (pathSetoid X) x))
    have hrep_eq : ∀ x y, Joined x y → rep x = rep y := fun x y h =>
      congrArg Quotient.out (@Quotient.sound X (pathSetoid X) _ _ h)
    -- the potential
    let g : X → A := fun x =>
      if h : ∃ s ∈ S, Joined s x then
        (φ : singularCochain X A 1) (SingularSimplex.ofPath h.choose_spec.2.somePath)
      else (φ : singularCochain X A 1) (SingularSimplex.ofPath (hrep x).somePath)
    have hg1 : ∀ (s x : X), s ∈ S → ∀ p : Path s x,
        g x = (φ : singularCochain X A 1) (SingularSimplex.ofPath p) := by
      intro s x hs p
      have h : ∃ s ∈ S, Joined s x := ⟨s, hs, ⟨p⟩⟩
      have hgx : g x =
          (φ : singularCochain X A 1) (SingularSimplex.ofPath h.choose_spec.2.somePath) :=
        dif_pos h
      have h0 := hpath' _ _ h.choose_spec.1 hs (h.choose_spec.2.somePath.trans p.symm)
      rw [SingularCochain.map_ofPath_trans hφ, SingularCochain.map_ofPath_symm hφ] at h0
      rw [hgx]
      exact add_neg_eq_zero.1 h0
    have hg2 : ∀ (b x : X), (¬ ∃ s ∈ S, Joined s x) → b = rep x → ∀ p : Path b x,
        g x = (φ : singularCochain X A 1) (SingularSimplex.ofPath p) := by
      intro b x h hb p
      subst hb
      have hgx : g x = (φ : singularCochain X A 1) (SingularSimplex.ofPath (hrep x).somePath) :=
        dif_neg h
      rw [hgx]
      exact hends _ _ _ _
    have hgS : ∀ s ∈ S, g s = 0 := fun s hs =>
      (hg1 s s hs (Path.refl s)).trans (SingularCochain.map_ofPath_refl hφ s)
    have hmem : functionCochain A g ∈ relativeCochains R X A S 0 := by
      rw [relativeCochains, LinearMap.mem_ker, singularCochainMap_restrict_eq_zero_iff]
      intro σ hσ
      obtain ⟨a, rfl⟩ := SingularSimplex.exists_vertexAt σ
      rw [functionCochain_vertexAt]
      refine hgS a ?_
      have := hσ default
      rwa [SingularSimplex.vertexAt, SingularSimplex.toMap_ofMap] at this
    have hcob : singularCoboundary R X A 0 (functionCochain A g) =
        (φ : singularCochain X A 1) := by
      funext e
      rw [← SingularSimplex.ofPath_edgePath e, singularCoboundary_zero_ofPath,
        functionCochain_vertexAt, functionCochain_vertexAt]
      set γ := SingularSimplex.edgePath e
      by_cases h : ∃ s ∈ S, Joined s (SingularSimplex.toMap e (stdSimplex.vertex 0))
      · obtain ⟨s, hs, ⟨p⟩⟩ := h
        rw [hg1 s _ hs p, hg1 s _ hs (p.trans γ), SingularCochain.map_ofPath_trans hφ]
        abel
      · have h' : ¬ ∃ s ∈ S, Joined s (SingularSimplex.toMap e (stdSimplex.vertex 1)) := by
          rintro ⟨s, hs, hj⟩
          exact h ⟨s, hs, hj.trans ⟨γ.symm⟩⟩
        have p := (hrep (SingularSimplex.toMap e (stdSimplex.vertex 0))).somePath
        rw [hg2 _ _ h rfl p, hg2 _ _ h' (hrep_eq _ _ ⟨γ⟩) (p.trans γ),
          SingularCochain.map_ofPath_trans hφ]
        abel
    rw [Submodule.Quotient.mk_eq_zero]
    change (φ : singularCochain X A 1) ∈ relativeCoboundaries R X A S 1
    exact ⟨functionCochain A g, hmem, hcob⟩

/-- Two classes of `H^1(X, S; A)` with the same values on every loop and on every path between
two points of `S` are equal. -/
theorem eq_of_evalLoop_of_evalPath (S : Set X) (c c' : relativeCohomology R X A S 1)
    (hloop : ∀ (x : X) (γ : Path x x), evalLoop R A S γ c = evalLoop R A S γ c')
    (hpath : ∀ (x y : X) (hx : x ∈ S) (hy : y ∈ S) (γ : Path x y),
      evalPath R A S hx hy γ c = evalPath R A S hx hy γ c') :
    c = c' := by
  refine sub_eq_zero.1 (eq_zero_of_evalLoop_of_evalPath S _ (fun x γ => ?_)
    fun x y hx hy γ => ?_)
  · rw [map_sub, hloop, sub_self]
  · rw [map_sub, hpath, sub_self]

end relativeCohomology

end AlgebraicTopology
