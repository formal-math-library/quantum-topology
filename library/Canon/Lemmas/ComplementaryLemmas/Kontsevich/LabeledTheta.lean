import Canon.Lemmas.ComplementaryLemmas.Kontsevich.LabelExpansion
import Canon.Lemmas.ComplementaryLemmas.Kontsevich.ThetaLegs

/-!
# The theta graph with a rational function on every edge

The hair map sends the theta graph with the labels `f₀ (t)`, `f₁ (t)`, `f₂ (t)` to the series of the
theta graph with the marks `f₀ (e ^ x)`, `f₁ (e ^ x)`, `f₂ (e ^ x)`.

## Main definitions

* `ComplementaryLemmas.ThetaLegs.graph`: the theta graph.
* `ComplementaryLemmas.ThetaLegs.labeled`: the theta graph with labels.
* `ComplementaryLemmas.ThetaLegs.labeledX A`: the theta graph with the label `t` on one edge.

## Main result

* `ComplementaryLemmas.ThetaLegs.isExpansion_labeled`: it is expanded on the theta graph with marks.
* `ComplementaryLemmas.ThetaLegs.isExpansion_labeledX`: the label `t` is expanded to `e ^ x`.
-/

noncomputable section

namespace ComplementaryLemmas.ThetaLegs

open HairMap JacobiDiagram

/-- The theta graph: the half-edge `k` of the vertex `0` is joined to the half-edge `k` of the
vertex `1`. -/
def graph : JacobiDiagram (.twist 0) Empty where
  ends := {.inner 0 0, .inner 0 1, .inner 0 2, .inner 1 0, .inner 1 1, .inner 1 2}
  pair := fun | .inner 0 k => .inner 1 k | .inner 1 k => .inner 0 k | e => e
  pair_pair e := by rcases e with ⟨_ | _ | v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩ <;> rfl
  pair_eq_self e := by
    rcases e with ⟨_ | _ | v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩
    · fin_cases k <;> simp
    · fin_cases k <;> simp
    · simp
    · exact y.elim
    · exact j.elim (fun i => i.elim0) fun i => i.elim0
  inner_mem v k k' h := by
    simp only [Finset.mem_insert, Finset.mem_singleton, HalfEdge.inner.injEq] at h ⊢
    fin_cases k' <;> omega

/-- The vertices of the theta graph. -/
def vertices : Fin 2 ≃ {v : ℕ // HalfEdge.inner v 0 ∈ graph.ends} where
  toFun v := ⟨v, by fin_cases v <;> simp [graph]⟩
  invFun v := ⟨v.1, by
    have := v.2
    simp only [graph, Finset.mem_insert, Finset.mem_singleton, HalfEdge.inner.injEq] at this
    omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The exchange of `t` and `t⁻¹`, made twice, changes nothing. -/
theorem invert_invert (g : RatFunc ℚ) : RatFunc.invert ℚ (RatFunc.invert ℚ g) = g := by
  have h : (invertHom ℚ).comp (invertHom ℚ) = RingHom.id _ :=
    IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial ℚ))
      (Polynomial.ringHom_ext (fun r => by simp) (by
        simp only [RingHom.comp_apply, RatFunc.algebraMap_X, invertHom_X, map_inv₀, inv_inv,
          RingHom.id_apply]))
  exact RingHom.congr_fun h g

variable {S : Subring (RatFunc ℚ)} {f : Fin 3 → RatFunc ℚ}

/-- The theta graph whose edge `k`, run from the vertex `0` to the vertex `1`, has the label
`f k`. -/
def labeled (hf : ∀ k, f k ∈ S) (hf' : ∀ k, RatFunc.invert ℚ (f k) ∈ S) :
    RatLabeledJacobiDiagram ℚ S where
  toJacobiDiagram := graph
  label := fun | .inner 0 k => f k | .inner _ k => RatFunc.invert ℚ (f k) | _ => 1
  label_mem e _ := by
    rcases e with ⟨_ | _, k⟩ | _ | _
    exacts [hf k, hf' k, one_mem S, one_mem S]
  label_pair e he := by
    simp only [graph, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [graph, invert_invert]

/-- The theta graph with labels is expanded on the theta graph with marks. -/
theorem isExpansion_labeled (hf : ∀ k, f k ∈ S) (hf' : ∀ k, RatFunc.invert ℚ (f k) ∈ S)
    {s : Fin 3 → PowerSeries ℚ} (hs : ∀ k, IsLabelSeries (f k) (s k)) :
    IsExpansion (labeled hf hf') (theta s) :=
  ⟨vertices, fun k => ⟨(0 : Fin 2), k, (1 : Fin 2), k, rfl, rfl, rfl, hs k⟩⟩

/-- The theta graph with the label `t` on the edge `0` and the label `1` on the other edges. -/
def labeledX (A : RatFunc ℚ) : RatLabeledJacobiDiagram ℚ (RatFunc.laurentAdjoinInv A) :=
  labeled (f := ![RatFunc.X, 1, 1])
    (fun k => by
      fin_cases k
      exacts [Algebra.subset_adjoin (Or.inl rfl), one_mem _, one_mem _])
    fun k => by
      fin_cases k
      exacts [Algebra.subset_adjoin (Or.inr (Or.inl (invertHom_X ℚ))),
        (map_one (RatFunc.invert ℚ)).symm ▸ one_mem _, (map_one (RatFunc.invert ℚ)).symm ▸ one_mem _]

theorem isExpansion_labeledX (A : RatFunc ℚ) :
    IsExpansion (labeledX A) (theta ![PowerSeries.exp ℚ, 1, 1]) :=
  isExpansion_labeled _ _ fun k => by
    fin_cases k
    exacts [isLabelSeries_X, isLabelSeries_one, isLabelSeries_one]

/-- The theta graph with all labels `1`. -/
def labeledOne (A : RatFunc ℚ) : RatLabeledJacobiDiagram ℚ (RatFunc.laurentAdjoinInv A) :=
  labeled (f := 1) (fun _ => one_mem _) fun _ => (map_one (RatFunc.invert ℚ)).symm ▸ one_mem _

theorem isExpansion_labeledOne (A : RatFunc ℚ) : IsExpansion (labeledOne A) (theta ![1, 1, 1]) :=
  isExpansion_labeled _ _ fun k => by
    fin_cases k
    exacts [isLabelSeries_one, isLabelSeries_one, isLabelSeries_one]

end ComplementaryLemmas.ThetaLegs
