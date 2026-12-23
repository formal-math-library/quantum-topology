import Canon.Lemmas.ComplementaryLemmas.LinearSphereRing
import Canon.Lemmas.FurtherTheory.StolzTeichner.StableClass

/-!
# Change of coefficients in linear combinations of points

The levels of the Eilenberg-MacLane spectrum `HA` consist of the linear combinations of points of
the spheres with coefficients in `A`. A homomorphism `A → B` applied to the coefficients is a map of
spectra `HA → HB`. It is a map of ring spectra if it comes from a homomorphism of rings. On homotopy
groups the map of a sum of two homomorphisms is the sum of the two maps.

## Main definitions and results

* `ComplementaryLemmas.LinearSphereRing.coefficientMap`: the map of spectra.
* `ComplementaryLemmas.LinearSphereRing.ringMap`: the map of ring spectra.
* `ComplementaryLemmas.LinearSphereRing.naiveClass_sumLoop`: the class of a sum of loops is the sum of
  their classes.
-/

open CategoryTheory OnePoint OrthogonalSpectrum FurtherNotions FurtherTheory

noncomputable section

namespace ComplementaryLemmas.LinearSphereRing

open LinearSphere (combination continuous_combination continuous_prod_iff)

variable {A B : Type} {n m k : ℕ}

section Map

variable [AddCommMonoid A] [AddCommMonoid B] (g : A →+ B)

/-- The homomorphism `g` applied to the coefficients. -/
def mapCoefficients (f : (reducedLinearization A).X n) : (reducedLinearization B).X n :=
  show {f : OnePoint (Fin n → ℝ) →₀ B // f ∞ = 0} from
    ⟨(value f).mapRange g (map_zero g), (congrArg g (value_infty f)).trans (map_zero g)⟩

theorem value_mapCoefficients (f : (reducedLinearization A).X n) (z : Fin n → ℝ) :
    value (mapCoefficients g f) z = g (value f z) :=
  rfl

theorem mapCoefficients_combination {j : ℕ} (a : Fin j → A) (x : Fin j → OnePoint (Fin n → ℝ)) :
    mapCoefficients g (combination a x) = combination (g ∘ a) x := by
  classical
  refine ext_value fun z => ?_
  rw [value_mapCoefficients, value_combination, value_combination, map_sum]
  exact Finset.sum_congr rfl fun i _ => (apply_ite g _ _ _).trans (by rw [map_zero]; rfl)

theorem continuous_mapCoefficients : Continuous (mapCoefficients (n := n) g) :=
  continuous_iSup_dom.2 fun _ => continuous_iSup_dom.2 fun a => continuous_coinduced_dom.2
    ((continuous_combination (g ∘ a)).congr fun x => (mapCoefficients_combination g a x).symm)

/-- The map of spectra that applies a homomorphism to the coefficients. -/
def coefficientMap : MatrixGroupSpectrum.Hom (reducedLinearization A) (reducedLinearization B) where
  f _ := mapCoefficients g
  continuous_f _ := continuous_mapCoefficients g
  f_base _ := ext_value fun _ => map_zero g
  f_act n C f := by
    refine ext_value fun z => ?_
    obtain ⟨w, rfl⟩ : ∃ w, (C : Matrix (Fin n) (Fin n) ℝ).mulVec w = z :=
      ⟨(star C : Matrix (Fin n) (Fin n) ℝ).mulVec z, by
        rw [Matrix.mulVec_mulVec, (Matrix.mem_unitaryGroup_iff).1 C.2, Matrix.one_mulVec]⟩
    rw [value_mapCoefficients, value_act, value_act, value_mapCoefficients]
  f_σ n m k h f v := by
    classical
    refine ext_value fun z => ?_
    rw [value_mapCoefficients, value_σ, value_σ, value_mapCoefficients, apply_ite g, map_zero]

end Map

section Sum

variable [AddCommMonoid A]

/-- The sum of two linear combinations. -/
def sum (f f' : (reducedLinearization A).X n) : (reducedLinearization A).X n :=
  show {f : OnePoint (Fin n → ℝ) →₀ A // f ∞ = 0} from
    ⟨value f + value f', (congrArg₂ (· + ·) (value_infty f) (value_infty f')).trans (add_zero 0)⟩

theorem value_sum (f f' : (reducedLinearization A).X n) (z : Fin n → ℝ) :
    value (sum f f') z = value f z + value f' z :=
  rfl

theorem sum_combination {i j : ℕ} (a : Fin i → A) (x : Fin i → OnePoint (Fin n → ℝ))
    (b : Fin j → A) (y : Fin j → OnePoint (Fin n → ℝ)) :
    sum (combination a x) (combination b y) = combination (Fin.append a b) (Fin.append x y) := by
  classical
  refine ext_value fun z => ?_
  rw [value_sum, value_combination, value_combination, value_combination, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

/-- The sum of two continuous families over a compact Hausdorff space is continuous. -/
theorem continuous_sum {P : Type} [TopologicalSpace P] [CompactSpace P] [T2Space P]
    {f f' : P → (reducedLinearization A).X n} (hf : Continuous f) (hf' : Continuous f') :
    Continuous fun p => sum (f p) (f' p) := by
  have h1 (i : ℕ) (a : Fin i → A) : Continuous fun q : (reducedLinearization A).X n ×
      (Fin i → OnePoint (Fin n → ℝ)) => sum (combination a q.2) q.1 := by
    refine continuous_prod_iff.2 fun j b => ?_
    simp only [sum_combination]
    refine (continuous_combination _).comp (continuous_pi fun l => ?_)
    induction l using Fin.addCases with
    | left l =>
      simp only [Fin.append_left]
      exact (continuous_apply l).comp continuous_snd
    | right l =>
      simp only [Fin.append_right]
      exact (continuous_apply l).comp continuous_fst
  have h2 : Continuous fun q : (reducedLinearization A).X n × P => sum q.1 (f' q.2) := by
    refine continuous_prod_iff.2 fun i a => ?_
    have h3 : Continuous fun q : (Fin i → OnePoint (Fin n → ℝ)) × P => (f' q.2, q.1) :=
      (hf'.comp continuous_snd).prodMk continuous_fst
    have h4 := (h1 i a).comp h3
    exact h4
  have h5 := h2.comp (hf.prodMk continuous_id)
  exact h5

variable {d : ℕ}

/-- The sum of two loops. -/
def sumLoop
    (p q : GenLoop (Fin d) ((reducedLinearization A).X n) ((reducedLinearization A).base n)) :
    GenLoop (Fin d) ((reducedLinearization A).X n) ((reducedLinearization A).base n) :=
  ⟨⟨fun t => sum (p t) (q t), continuous_sum p.1.continuous q.1.continuous⟩, fun t ht =>
    (congrArg₂ sum (p.2 t ht) (q.2 t ht)).trans (ext_value fun _ => add_zero 0)⟩

theorem sumLoop_homotopic
    {p p' q q' : GenLoop (Fin d) ((reducedLinearization A).X n) ((reducedLinearization A).base n)}
    (hp : GenLoop.Homotopic p p') (hq : GenLoop.Homotopic q q') :
    GenLoop.Homotopic (sumLoop p q) (sumLoop p' q') := by
  obtain ⟨H⟩ := hp
  obtain ⟨K⟩ := hq
  exact ⟨{
    toFun := fun z => sum (H z) (K z)
    continuous_toFun := continuous_sum H.continuous K.continuous
    map_zero_left := fun t => congrArg₂ sum (H.apply_zero _) (K.apply_zero _)
    map_one_left := fun t => congrArg₂ sum (H.apply_one _) (K.apply_one _)
    prop' := fun s t ht => congrArg₂ sum (H.eq_fst s ht) (K.eq_fst s ht) }⟩

/-- The class of a sum of loops is the sum of their classes. -/
theorem naiveClass_sumLoop {k : ℤ} (hd : (d : ℤ) = k + n) (hn : (-k).toNat + 2 ≤ n)
    (p q : GenLoop (Fin d) ((reducedLinearization A).X n) ((reducedLinearization A).base n)) :
    (reducedLinearization A).naiveClass k hd hn ⟦sumLoop p q⟧ =
      (reducedLinearization A).naiveClass k hd hn ⟦p⟧ +
        (reducedLinearization A).naiveClass k hd hn ⟦q⟧ := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  let i : Fin d := ⟨0, by omega⟩
  have hp : GenLoop.Homotopic p (GenLoop.transAt i p GenLoop.const) :=
    Quotient.exact ((one_mul (M := HomotopyGroup _ _ _) ⟦p⟧).symm.trans HomotopyGroup.mul_spec)
  have hq : GenLoop.Homotopic q (GenLoop.transAt i GenLoop.const q) :=
    Quotient.exact ((mul_one (M := HomotopyGroup _ _ _) ⟦q⟧).symm.trans HomotopyGroup.mul_spec)
  have h : sumLoop (GenLoop.transAt i p GenLoop.const) (GenLoop.transAt i GenLoop.const q) =
      GenLoop.transAt i p q := GenLoop.ext _ _ fun t => by
    change sum (ite _ _ _) (ite _ _ _) = ite _ _ _
    split_ifs
    · exact ext_value fun _ => add_zero _
    · exact ext_value fun _ => zero_add _
  rw [← naiveClass_transAt hd hn i p q, ← h]
  exact congrArg _ (Quotient.sound (sumLoop_homotopic hp hq))

end Sum

end ComplementaryLemmas.LinearSphereRing
