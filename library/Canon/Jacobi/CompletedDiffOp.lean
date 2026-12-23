import Canon.Jacobi.FullOpenAlgebra
import Canon.Jacobi.Contract
import Canon.Lemmas.Jacobi.GlueInto
import Canon.Lemmas.RingTheory.GradedCompletion

/-!
# Diagrammatic differential operators on the algebra of open Jacobi diagrams

An open Jacobi diagram `C` acts on an open Jacobi diagram `D` by gluing: every leg of `C` is
glued to a leg of `D`, no two legs of `C` to the same leg of `D`, and the results of all ways of
doing so are added. A strut is an edge that joins two legs, and a diagram is strutless when none
of its connected components is a strut. For a strutless `C` no circle arises in a gluing, and
only finitely many terms of two series of diagrams give a result of a fixed degree, so the
action extends to the completed algebra `B`: every strutless element `C` of `B` gives an
operator `∂_C : B → B`.

## Main definitions

* `Jacobi.FullOpenSpace.glueNamed R a b`: the sum of all gluings of the `a` named legs of a first
  graph to the `b` named legs of a second one.
* `Jacobi.FullOpenSpace.diffOp R`: the sum of all gluings, as a bilinear map on the space of all
  open diagrams.
* `Jacobi.FullOpenSpace.degreeTerm R n`: the term of degree `n` of a combination of diagrams.
* `Jacobi.FullOpenSpace.strutlessSpan R`: the combinations of strutless diagrams.
* `Jacobi.FullOpenSpace.strutlessSeries R`: the strutless elements of the completed algebra.
* `Jacobi.FullOpenSpace.completedDiffOp R`: the operator `(C, D) ↦ ∂_C D` on the completed
  algebra, for strutless `C`.
-/

noncomputable section

namespace Jacobi

namespace FullOpenSpace

variable (R : Type*) [CommRing R]

/-- The sum of all ways of gluing every leg of a first graph to a leg of a second graph, as a
bilinear map on the spaces of diagrams with `a` and with `b` named legs: for every injective map
`φ` from the legs of the first graph to the legs of the second, the leg `l` is glued to the leg
`φ l` in the disjoint union of the two graphs; the legs of the second graph outside the image of
`φ` remain and their names are forgotten. A closed circle without vertices, which arises only
when an edge of the first graph joins two of its legs, is deleted. -/
def glueNamed (a b : ℕ) : Space R (Fin a) →ₗ[R] Space R (Fin b) →ₗ[R] FullOpenSpace R :=
  ∑ φ : Fin a ↪ Fin b, (Space.union R).compr₂
    ((ofSpace R {x : Fin a ⊕ Fin b // Diagram.matching φ x = x}).comp
      (Space.contract R 1 (Diagram.matching φ) (Diagram.matching_matching φ)))

variable {R}

theorem glueNamed_of_of (a b n n' : ℕ) (D : Diagram (Fin n) (Fin a))
    (E : Diagram (Fin n') (Fin b)) :
    glueNamed R a b (Space.of R n D) (Space.of R n' E) =
      ∑ φ : Fin a ↪ Fin b, cls R ((D.sum E).glue (Diagram.matching φ)
        ((D.sum E).glueValid_of_involutive (Diagram.matching_matching φ))) := by
  rw [glueNamed, LinearMap.sum_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [LinearMap.compr₂_apply, Space.union_of_of, LinearMap.comp_apply, Space.contract_cls,
    one_pow, one_smul, ofSpace_cls]

/-- The class of a glued graph does not depend on the names of the vertices and of the legs of
the two graphs, when the injection along which the legs are glued is renamed with them. -/
theorem cls_glue_sum_rename {V W L M V' W' L' M' : Type*} [Fintype V] [Fintype W] [Fintype L]
    [Fintype M] [Fintype V'] [Fintype W'] [Fintype L'] [Fintype M'] [DecidableEq V]
    [DecidableEq W] [DecidableEq L] [DecidableEq M] [DecidableEq V'] [DecidableEq W']
    [DecidableEq L'] [DecidableEq M'] (D : Diagram V L) (E : Diagram W M) (f : V ≃ V')
    (g : L ≃ L') (f' : W ≃ W') (g' : M ≃ M') (φ : L ↪ M) (φ' : L' ↪ M')
    (h : ∀ l, φ' (g l) = g' (φ l)) :
    cls R ((((D.relabel f).relabelLegs g).sum ((E.relabel f').relabelLegs g')).glue
        (Diagram.matching φ')
        (Diagram.glueValid_of_involutive _ (Diagram.matching_matching φ'))) =
      cls R ((D.sum E).glue (Diagram.matching φ)
        (Diagram.glueValid_of_involutive _ (Diagram.matching_matching φ))) := by
  have hsum : ((D.relabel f).relabelLegs g).sum ((E.relabel f').relabelLegs g') =
      (D.sum E).map (Equiv.sumCongr (Equiv.prodCongr (Equiv.sumCongr f f') (Equiv.refl (Fin 3)))
        (Equiv.sumCongr g g')) := by
    rw [Diagram.relabelLegs_relabel_eq_map, Diagram.relabelLegs_relabel_eq_map, Diagram.sum_map,
      Diagram.sumMapEquiv_sumCongr]
  rw [Diagram.glue_congr hsum _
      (Diagram.glueValid_of_involutive _ (Diagram.matching_matching φ')),
    Diagram.glue_map_sumCongr (Equiv.sumCongr f f') (Equiv.sumCongr g g')
      (Diagram.matching_sumCongr g g' φ φ' h) (D.sum E)
      (Diagram.glueValid_of_involutive _ (Diagram.matching_matching φ)), cls_map]

theorem glueNamed_relabelLegs_left (a b : ℕ) (σ : Equiv.Perm (Fin a)) (x : Space R (Fin a))
    (y : Space R (Fin b)) :
    glueNamed R a b (Space.relabelLegs R σ x) y = glueNamed R a b x y := by
  induction x using Space.induction_on with
  | h0 => simp
  | hadd x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | hsmul r x hx => simp only [map_smul, LinearMap.smul_apply, hx]
  | hof n D =>
    induction y using Space.induction_on with
    | h0 => simp
    | hadd y y' hy hy' => simp only [map_add, hy, hy']
    | hsmul r y hy => simp only [map_smul, hy]
    | hof n' E =>
      rw [Space.relabelLegs_of, glueNamed_of_of, glueNamed_of_of]
      refine (Fintype.sum_equiv (Equiv.embeddingCongr σ (Equiv.refl (Fin b))) _ _ fun φ => ?_).symm
      have h := cls_glue_sum_rename (R := R) D E (Equiv.refl _) σ (Equiv.refl _) (Equiv.refl _) φ
        (Equiv.embeddingCongr σ (Equiv.refl (Fin b)) φ) (fun l => by simp)
      rw [Diagram.relabel_refl, Diagram.relabel_refl, Diagram.relabelLegs_refl] at h
      exact h.symm

theorem glueNamed_relabelLegs_right (a b : ℕ) (σ : Equiv.Perm (Fin b)) (x : Space R (Fin a))
    (y : Space R (Fin b)) :
    glueNamed R a b x (Space.relabelLegs R σ y) = glueNamed R a b x y := by
  induction x using Space.induction_on with
  | h0 => simp
  | hadd x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | hsmul r x hx => simp only [map_smul, LinearMap.smul_apply, hx]
  | hof n D =>
    induction y using Space.induction_on with
    | h0 => simp
    | hadd y y' hy hy' => simp only [map_add, hy, hy']
    | hsmul r y hy => simp only [map_smul, hy]
    | hof n' E =>
      rw [Space.relabelLegs_of, glueNamed_of_of, glueNamed_of_of]
      refine (Fintype.sum_equiv (Equiv.embeddingCongr (Equiv.refl (Fin a)) σ) _ _ fun φ => ?_).symm
      have h := cls_glue_sum_rename (R := R) D E (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) σ φ
        (Equiv.embeddingCongr (Equiv.refl (Fin a)) σ φ) (fun l => by simp)
      rw [Diagram.relabel_refl, Diagram.relabel_refl, Diagram.relabelLegs_refl] at h
      exact h.symm

variable (R)

/-- The sum of all ways of gluing all the legs of a first open diagram to legs of a second one,
as a bilinear map on the space of all open diagrams: the classes of two graphs `C` and `D` go to
the sum, over the injective maps `φ` from the legs of `C` to the legs of `D`, of the class of
the graph in which every leg `l` of `C` is glued to the leg `φ l` of `D`. Each leg of `D`
receives at most one leg of `C`, the legs of `D` that receive none remain, and the sum is empty,
so the value is zero, when `C` has more legs than `D`. A closed circle without vertices, which
arises only when `C` has a strut, is deleted. -/
def diffOp : FullOpenSpace R →ₗ[R] FullOpenSpace R →ₗ[R] FullOpenSpace R :=
  liftSpace
    (fun a => (liftSpace (fun b => (glueNamed R a b).flip)
      (fun b σ y => LinearMap.ext fun x => glueNamed_relabelLegs_right a b σ x y)).flip)
    (fun a σ x => hom_ext fun n' b E => by
      rw [LinearMap.flip_apply, LinearMap.flip_apply, liftSpace_of, LinearMap.flip_apply,
        LinearMap.flip_apply, glueNamed_relabelLegs_left])

/-- The term of degree `n` of a combination of open diagrams: the linear map of the space of
open diagrams to itself that keeps the class of a graph of degree `n`, one with `2 * n`
vertices, and sends the class of a graph of another degree to zero. -/
def degreeTerm (n : ℕ) : FullOpenSpace R →ₗ[R] FullOpenSpace R :=
  lift (fun a b D => if a + b = 2 * n then of R a b D else 0)
    (fun a b D e g => by
      split_ifs
      · exact of_rename a b D e g
      · rfl)
    (fun a b D v i j hij => by
      split_ifs
      · exact of_swap_slots a b D v hij
      · exact neg_zero.symm)
    (fun a b D v w hvw h => by
      split_ifs
      · exact of_ihx a b D hvw h
      · exact (add_zero 0).symm)

/-- The combinations of strutless open diagrams: the span of the classes of the graphs in which
every leg is joined by its edge to a trivalent vertex, so that no connected component is a
strut. -/
def strutlessSpan : Submodule R (FullOpenSpace R) :=
  Submodule.span R {x | ∃ (n m : ℕ) (D : Diagram (Fin n) (Fin m)),
    D.LegsOnVertices ∧ x = of R n m D}

/-- The strutless elements of the completed algebra `B` of open diagrams: the series whose term
of each degree is a combination of strutless diagrams. -/
def strutlessSeries : Submodule R (Completed R) where
  carrier := {C | ∀ d, GradedCompletion.component (degreePart R) d C ∈ strutlessSpan R}
  add_mem' := fun hC hC' d => by
    rw [map_add]
    exact Submodule.add_mem _ (hC d) (hC' d)
  zero_mem' := fun d => by
    rw [map_zero]
    exact Submodule.zero_mem _
  smul_mem' := fun r _ hC d => by
    rw [map_smul]
    exact Submodule.smul_mem _ r (hC d)

/-- The part of degree `n` of the result of gluing the term of degree `m` of a strutless series
`C` into the term of degree `j` of a series `D`, as a bilinear map in `C` and `D`. -/
def diffOpTerm (n m j : ℕ) : strutlessSeries R →ₗ[R] Completed R →ₗ[R] FullOpenSpace R :=
  ((diffOp R).compr₂ (degreeTerm R n)).compl₁₂
    ((GradedCompletion.component (degreePart R) m).comp (strutlessSeries R).subtype)
    (GradedCompletion.component (degreePart R) j)

/-- The pairs of degrees of the terms of a strutless series and of a series whose gluings can
have degree `n`: both are at most `4 * n`. A gluing keeps all trivalent vertices, so at most
`2 * n` of them are in the first diagram, which, being strutless, has at most three legs for each
of them; the second diagram has the others and at most as many legs as are glued or remain. -/
def termDegrees (n : ℕ) : Finset (ℕ × ℕ) :=
  Finset.range (4 * n + 1) ×ˢ Finset.range (4 * n + 1)

variable {R}

theorem degreeTerm_mem (n : ℕ) (x : FullOpenSpace R) : degreeTerm R n x ∈ degreePart R n := by
  induction x using induction_on with
  | h0 => rw [map_zero]; exact Submodule.zero_mem _
  | hof a b D =>
    rw [degreeTerm, lift_of]
    split_ifs with h
    · exact Submodule.subset_span ⟨a, b, D, h, rfl⟩
    · exact Submodule.zero_mem _
  | hadd x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | hsmul r x hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

theorem sum_diffOpTerm_mem (n : ℕ) (C : strutlessSeries R) (D : Completed R) :
    (∑ p ∈ termDegrees n, diffOpTerm R n p.1 p.2) C D ∈ degreePart R n := by
  rw [LinearMap.sum_apply, LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun _ _ => degreeTerm_mem n _

variable (R)

/-- The diagrammatic differential operator `∂_C : B → B` of a strutless element `C` of the
algebra `B` of open Jacobi diagrams, as the bilinear map `(C, D) ↦ ∂_C D`. Here `B` is the
completion for the degree, half the number of vertices, of the space of all vertex-oriented
uni-trivalent graphs, all of whose legs carry the same label, modulo AS and IHX
(`Jacobi.FullOpenSpace.Completed`). A diagram is strutless when none of its connected components
is a strut, an edge that joins two legs, and the strutless elements of `B` are the series of
combinations of strutless diagrams (`Jacobi.FullOpenSpace.strutlessSeries`).

For a strutless diagram `C` and a diagram `D`, `∂_C D` is the sum of the diagrams obtained by
gluing every leg of `C` to a leg of `D`, over all ways of doing so: each leg of `D` receives at
most one leg of `C`, the legs of `D` that receive none remain, and the sum is zero when `C` has
more legs than `D` (`Jacobi.FullOpenSpace.diffOp`). This is extended linearly in `C` and in `D`
to the series: the term of degree `n` of `∂_C D` is the sum, over the degrees `m` and `j` up to
`4 * n`, of the part of degree `n` of the result of gluing the term of degree `m` of `C` into the
term of degree `j` of `D`. All other pairs of degrees give zero for strutless `C`, so this is the
sum over all degrees: a diagram `C` with `t` trivalent vertices, `k` legs and degree `m` raises
the degree by `m - k`, its vertices remain in every gluing, so `t ≤ 2 * n`, and `k ≤ 3 * t`.

See more: bar-natan-le-thurston-wheels p.10
See more: bar-natan-le-thurston-wheels p.11
See more: bar-natan-le-thurston-wheels p.10 ; bar-natan-le-thurston-wheels p.11
Convention: `C` ranges over the strutless elements only, as in the source: with a strut in `C` circles would arise and the sum over the degrees would not be finite. A diagram may have components without legs, so gluing all legs of `D` is allowed. Any commutative ring of coefficients, a widening that keeps the sum finite: the bound `4 * n` on the two degrees counts vertices and legs and uses no relation. -/
def completedDiffOp : strutlessSeries R →ₗ[R] Completed R →ₗ[R] Completed R :=
  LinearMap.mk₂ R
    (fun C D => ⟨PowerSeries.mk fun n => (∑ p ∈ termDegrees n, diffOpTerm R n p.1 p.2) C D,
      fun n => by
        rw [PowerSeries.coeff_mk]
        exact sum_diffOpTerm_mem n C D⟩)
    (fun C C' D => Subtype.ext <| PowerSeries.ext fun n => by
      simp only [Subalgebra.coe_add, map_add, PowerSeries.coeff_mk, LinearMap.add_apply])
    (fun r C D => Subtype.ext <| PowerSeries.ext fun n => by
      simp only [Subalgebra.coe_smul, map_smul, PowerSeries.coeff_mk, LinearMap.smul_apply,
        PowerSeries.coeff_smul])
    (fun C D D' => Subtype.ext <| PowerSeries.ext fun n => by
      simp only [Subalgebra.coe_add, map_add, PowerSeries.coeff_mk])
    (fun r C D => Subtype.ext <| PowerSeries.ext fun n => by
      simp only [Subalgebra.coe_smul, map_smul, PowerSeries.coeff_mk, PowerSeries.coeff_smul])

end FullOpenSpace

end Jacobi

end
