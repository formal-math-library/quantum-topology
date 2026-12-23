/-
The normalised gradings of the minus complex of a doubly pointed diagram.
-/
import Canon.Lemmas.FloerAnalysis.ALG.TopClass
import Canon.Lemmas.FloerAnalysis.CLS.JuxtaposeClass
import Canon.Lemmas.FloerAnalysis.MINUS.DifferentialLaws

/-!
# Gradings of the minus complex of a doubly pointed diagram

Let any two generators of a doubly pointed diagram be joined by a class of Whitney discs, and let
`μ - 2 n_w` and `n_z - n_w` depend only on the ends of a class.  By juxtaposition these are
differences of functions of the generators, so the minus complex is filtered for any such pair
of gradings.  If moreover the complex at `U = 0` has the homology of the sphere up to a shift and
the bigraded totals of the hat complex are symmetric about some centre, the two shifts give
gradings in the normalised sense.

## Main results

* `FloerAnalysis.MinusLaws.exists_potentials`: the relative gradings.
* `FloerAnalysis.MinusLaws.exists_isGrading_and_isFilteredComplex`: the normalised gradings exist,
  and every such pair makes the filtered complex.
-/

open scoped Manifold ContDiff

open HeegaardFloer Set

noncomputable section

namespace FloerAnalysis.MinusLaws

/-- Shifting both gradings moves the bigraded homology. -/
theorem finrank_bigradedHomology_sub {G : Type*} (δ : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2))
    (M : G → ℤ) (A : G → Fin 1 → ℚ) (a : ℤ) (c : ℚ) (e : ℤ) (s : Fin 1 → ℚ) :
    Module.finrank (ZMod 2)
        (bigradedHomology δ (fun x => M x - a) (fun x j => A x j - c) e s) =
      Module.finrank (ZMod 2) (bigradedHomology δ M A (e + a) fun j => c + s j) := by
  have hpiece : ∀ e, bigradedPiece (fun x => M x - a) (fun x j => A x j - c) e s =
      bigradedPiece M A (e + a) fun j => c + s j := fun e => by
    unfold bigradedPiece
    congr 1
    ext x
    simp only [mem_ofPred_eq, funext_iff, sub_eq_iff_eq_add, add_comm c]
  have key : ∀ {P P' Q Q' : Submodule (ZMod 2) (G →₀ ZMod 2)}, P = P' → Q = Q' →
      Module.finrank (ZMod 2) (↥P ⧸ (Q.comap P.subtype : Submodule (ZMod 2) ↥P)) =
        Module.finrank (ZMod 2) (↥P' ⧸ (Q'.comap P'.subtype : Submodule (ZMod 2) ↥P')) := by
    rintro P P' Q Q' rfl rfl
    rfl
  exact key (by rw [hpiece]) (by rw [hpiece, add_right_comm])

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Circle → S} {w z : S}
  {J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

/-- **The relative gradings.**  When any two generators are joined by a class and
`μ - 2 n_w`, `n_z - n_w` depend only on the ends of a class, they are the differences of two
functions of the generators. -/
theorem exists_potentials (ha : CurveFamily.IsCurveFamily a) (hb : CurveFamily.IsCurveFamily b)
    (hab : CurveFamily.Crosses a b) (hw : w ∈ offCurves (range ∘ a) (range ∘ b))
    (hz : z ∈ offCurves (range ∘ a) (range ∘ b))
    (hjoin : ∀ x y : ↥(torus (range ∘ a) ∩ torus (range ∘ b)),
      Nonempty (WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x.1 y.1))
    (hrigid : ∀ (x y : ↥(torus (range ∘ a) ∩ torus (range ∘ b)))
      (φ φ' : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x.1 y.1) (μ μ' n n' m m' : ℤ),
      IsMaslovIndex (range ∘ a) (range ∘ b) φ μ → IsMaslovIndex (range ∘ a) (range ∘ b) φ' μ' →
      IsClassMultiplicity (range ∘ a) (range ∘ b) w φ n →
      IsClassMultiplicity (range ∘ a) (range ∘ b) w φ' n' →
      IsClassMultiplicity (range ∘ a) (range ∘ b) z φ m →
      IsClassMultiplicity (range ∘ a) (range ∘ b) z φ' m' →
        μ - 2 * n = μ' - 2 * n' ∧ m - n = m' - n') :
    ∃ (M : ↥(torus (range ∘ a) ∩ torus (range ∘ b)) → ℤ)
      (A : ↥(torus (range ∘ a) ∩ torus (range ∘ b)) → Fin 1 → ℚ),
      (∀ (x y : ↥(torus (range ∘ a) ∩ torus (range ∘ b)))
        (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x.1 y.1) (μ : ℤ)
        (nw : Fin 1 → ℤ), HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ a) (range ∘ b) φ μ →
        (∀ i, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ a) (range ∘ b) w φ (nw i)) →
        M x - M y = maslovDifference μ nw) ∧
      ∀ (x y : ↥(torus (range ∘ a) ∩ torus (range ∘ b)))
        (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x.1 y.1) (j : Fin 1)
        (nw nz : Fin 1 → ℤ),
        (∀ i, id i = j →
          HasClassMultiplicity SymmetricProductSpace.mk (range ∘ a) (range ∘ b) w φ (nw i)) →
        (∀ i, id i = j →
          HasClassMultiplicity SymmetricProductSpace.mk (range ∘ a) (range ∘ b) z φ (nz i)) →
        A x j - A y j = alexanderDifference id nw nz j := by
  obtain ⟨hwa, hwb⟩ := notMem_of_mem_offCurves hw
  obtain ⟨hza, hzb⟩ := notMem_of_mem_offCurves hz
  rcases isEmpty_or_nonempty ↥(torus (range ∘ a) ∩ torus (range ∘ b)) with h | ⟨⟨x₀⟩⟩
  · exact ⟨fun _ => 0, fun _ _ => 0, fun x => h.elim x, fun x => h.elim x⟩
  have ψ := fun x => (hjoin x x₀).some
  choose μ₀ hμ₀ using fun x =>
    (DiagramClasses.existsUnique_hasClassMaslovIndex ha hb hab (ψ x)).exists
  choose n₀ hn₀ using fun x => CLS.exists_hasClassMultiplicity hwa hwb (ψ x)
  choose m₀ hm₀ using fun x => CLS.exists_hasClassMultiplicity hza hzb (ψ x)
  have key : ∀ (x y : ↥(torus (range ∘ a) ∩ torus (range ∘ b)))
      (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x.1 y.1) (μ n m : ℤ),
      IsMaslovIndex (range ∘ a) (range ∘ b) φ μ →
      IsClassMultiplicity (range ∘ a) (range ∘ b) w φ n →
      IsClassMultiplicity (range ∘ a) (range ∘ b) z φ m →
      μ₀ x - 2 * n₀ x - (μ₀ y - 2 * n₀ y) = μ - 2 * n ∧
        m₀ x - n₀ x - (m₀ y - n₀ y) = m - n := by
    intro x y φ μ n m hμ hn hm
    obtain ⟨h1, h2⟩ := hrigid x x₀ (ψ x) (juxtapose φ (ψ y)) _ _ _ _ _ _ (hμ₀ x)
      ((isMaslovIndex_juxtapose ha hb hab x.2 y.2 x₀.2 hμ (hμ₀ y) _).2 rfl) (hn₀ x)
      (isClassMultiplicity_juxtapose hw x.2 y.2 x₀.2 hn (hn₀ y)) (hm₀ x)
      (isClassMultiplicity_juxtapose hz x.2 y.2 x₀.2 hm (hm₀ y))
    exact ⟨by linarith, by linarith⟩
  refine ⟨fun x => μ₀ x - 2 * n₀ x, fun x _ => ((m₀ x - n₀ x : ℤ) : ℚ),
    fun x y φ μ nw hμ hnw => ?_, fun x y φ j nw nz hnw hnz => ?_⟩
  · obtain ⟨m, hm⟩ := CLS.exists_hasClassMultiplicity hza hzb φ
    simpa [maslovDifference] using (key x y φ μ (nw 0) m hμ (hnw 0) hm).1
  · obtain ⟨μ, hμ⟩ := (DiagramClasses.existsUnique_hasClassMaslovIndex ha hb hab φ).exists
    obtain rfl : j = 0 := Subsingleton.elim _ _
    have h := (key x y φ μ (nw 0) (nz 0) hμ (hnw 0 rfl) (hnz 0 rfl)).2
    simp only [alexanderDifference, id_eq, Finset.sum_filter, Fin.sum_univ_one, if_true]
    exact_mod_cast h

/-- **The normalised gradings exist**, and every such pair makes the minus complex filtered: the
hypotheses on the complex at `U = 0` and on the symmetry are asked of any pair of relative
gradings. -/
theorem exists_isGrading_and_isFilteredComplex [Finite ↥(torus (range ∘ a) ∩ torus (range ∘ b))]
    (ha : CurveFamily.IsCurveFamily a) (hb : CurveFamily.IsCurveFamily b)
    (hab : CurveFamily.Crosses a b) (hw : w ∈ offCurves (range ∘ a) (range ∘ b))
    (hz : z ∈ offCurves (range ∘ a) (range ∘ b))
    (hjoin : ∀ x y : ↥(torus (range ∘ a) ∩ torus (range ∘ b)),
      Nonempty (WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x.1 y.1))
    (hrigid : ∀ (x y : ↥(torus (range ∘ a) ∩ torus (range ∘ b)))
      (φ φ' : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x.1 y.1) (μ μ' n n' m m' : ℤ),
      IsMaslovIndex (range ∘ a) (range ∘ b) φ μ → IsMaslovIndex (range ∘ a) (range ∘ b) φ' μ' →
      IsClassMultiplicity (range ∘ a) (range ∘ b) w φ n →
      IsClassMultiplicity (range ∘ a) (range ∘ b) w φ' n' →
      IsClassMultiplicity (range ∘ a) (range ∘ b) z φ m →
      IsClassMultiplicity (range ∘ a) (range ∘ b) z φ' m' →
        μ - 2 * n = μ' - 2 * n' ∧ m - n = m' - n')
    (hfin : ∀ x y : ↥(torus (range ∘ a) ∩ torus (range ∘ b)),
      Finite (MinusDifferential.IndexOneDiscs SymmetricProductSpace.mk (range ∘ a) (range ∘ b) J
        x.1 y.1))
    (hpos : ∀ (x y : ↥(torus (range ∘ a) ∩ torus (range ∘ b)))
      (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x.1 y.1),
      (unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus (range ∘ a)) (torus (range ∘ b)) x.1 y.1
        φ).Nonempty →
        ∃ n, 0 ≤ n ∧ HasClassMultiplicity SymmetricProductSpace.mk (range ∘ a) (range ∘ b) z φ n)
    (hsq : minusDifferential (range ∘ a) (range ∘ b) (fun _ : Fin 1 => w) J ∘ₗ
      minusDifferential (range ∘ a) (range ∘ b) (fun _ : Fin 1 => w) J = 0)
    (hsphere : ∀ M : ↥(torus (range ∘ a) ∩ torus (range ∘ b)) → ℤ,
      (∀ x y (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x.1 y.1) (μ : ℤ)
        (nw : Fin 1 → ℤ), HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ a) (range ∘ b) φ μ →
        (∀ i, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ a) (range ∘ b) w φ (nw i)) →
        M x - M y = maslovDifference μ nw) →
      ∃ k : ℤ, IsKnotFilteredComplex.IsSphereHomology
        (constantPart (minusDifferential (range ∘ a) (range ∘ b) (fun _ : Fin 1 => w) J))
        fun x => M x - k)
    (hsymm : ∀ (M : ↥(torus (range ∘ a) ∩ torus (range ∘ b)) → ℤ)
      (A : ↥(torus (range ∘ a) ∩ torus (range ∘ b)) → Fin 1 → ℚ),
      (∀ x y (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x.1 y.1) (μ : ℤ)
        (nw : Fin 1 → ℤ), HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ a) (range ∘ b) φ μ →
        (∀ i, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ a) (range ∘ b) w φ (nw i)) →
        M x - M y = maslovDifference μ nw) →
      (∀ x y (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x.1 y.1) (j : Fin 1)
        (nw nz : Fin 1 → ℤ),
        (∀ i, id i = j →
          HasClassMultiplicity SymmetricProductSpace.mk (range ∘ a) (range ∘ b) w φ (nw i)) →
        (∀ i, id i = j →
          HasClassMultiplicity SymmetricProductSpace.mk (range ∘ a) (range ∘ b) z φ (nz i)) →
        A x j - A y j = alexanderDifference id nw nz j) →
      ∃ c : ℚ, ∀ s : Fin 1 → ℚ,
        ∑ᶠ e : ℤ, Module.finrank (ZMod 2) (hatLinkHomology.model
          SymmetricProductSpace.mk (range ∘ a) (range ∘ b) (fun _ : Fin 1 => w)
          (fun _ : Fin 1 => z) J M A e fun j => c + s j) =
        ∑ᶠ e : ℤ, Module.finrank (ZMod 2) (hatLinkHomology.model
          SymmetricProductSpace.mk (range ∘ a) (range ∘ b) (fun _ : Fin 1 => w)
          (fun _ : Fin 1 => z) J M A e fun j => c - s j)) :
    (∃ M A, IsGrading (range ∘ a) (range ∘ b) (fun _ : Fin 1 => w) (fun _ : Fin 1 => z) J
      (id : Fin 1 → Fin 1) M A) ∧
    ∀ M A, IsGrading (range ∘ a) (range ∘ b) (fun _ : Fin 1 => w) (fun _ : Fin 1 => z) J
      (id : Fin 1 → Fin 1) M A →
      Grid.IsFilteredComplex (fun i : Fin 1 => Pi.single i (1 : ℚ)) (maslovPiece M)
        (alexanderLevel id A) (minusDifferential (range ∘ a) (range ∘ b) (fun _ : Fin 1 => w) J) := by
  have : Finite ↥(torus.model SymmetricProductSpace.mk (range ∘ a) ∩
      torus.model SymmetricProductSpace.mk (range ∘ b)) :=
    ‹Finite ↥(torus (range ∘ a) ∩ torus (range ∘ b))›
  refine ⟨?_, fun M A h => MinusDifferential.isFilteredComplex id M A hfin h.1 h.2.1
    (fun x y φ hne _ => hpos x y φ hne) hsq⟩
  obtain ⟨M, A, hM, hA⟩ := exists_potentials ha hb hab hw hz hjoin hrigid
  obtain ⟨k, hk⟩ := hsphere M hM
  obtain ⟨c, hc⟩ := hsymm M A hM hA
  have hM' : ∀ x y (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x.1 y.1) (μ : ℤ)
      (nw : Fin 1 → ℤ), HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ a) (range ∘ b) φ μ →
      (∀ i, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ a) (range ∘ b) w φ (nw i)) →
      M x - k - (M y - k) = maslovDifference μ nw := fun x y φ μ nw h h' =>
    (sub_sub_sub_cancel_right _ _ _).trans (hM x y φ μ nw h h')
  have hfc := MinusDifferential.isFilteredComplex (w := fun _ : Fin 1 => w)
    (z := fun _ : Fin 1 => z) id (fun x => M x - k) (fun x j => A x j - c) hfin hM'
    (fun x y φ j nw nz h h' => (sub_sub_sub_cancel_right _ _ _).trans (hA x y φ j nw nz h h'))
    (fun x y φ hne _ => hpos x y φ hne) hsq
  refine ⟨fun x => M x - k, fun x j => A x j - c, hM',
    fun x y φ j nw nz h h' => (sub_sub_sub_cancel_right _ _ _).trans (hA x y φ j nw nz h h'),
    exists_topClass_of_isSphereHomology hfc.d_mem_grade hsq hk, fun e he v hv hdv => ?_,
    fun s => ?_⟩
  · obtain ⟨u, -, hu⟩ := exists_eq_of_pos_of_isSphereHomology hfc.d_mem_grade hsq hk he hv hdv
    exact ⟨u, hu⟩
  · set H := fun (t : Fin 1 → ℚ) (e : ℤ) => Module.finrank (ZMod 2) (hatLinkHomology.model
        SymmetricProductSpace.mk (range ∘ a) (range ∘ b) (fun _ : Fin 1 => w)
        (fun _ : Fin 1 => z) J M A e fun j => c + t j) with hH
    have hshift : ∀ t : Fin 1 → ℚ, ∑ᶠ e : ℤ, Module.finrank (ZMod 2)
        (hatLinkHomology.model SymmetricProductSpace.mk (range ∘ a) (range ∘ b)
          (fun _ : Fin 1 => w) (fun _ : Fin 1 => z) J (fun x => M x - k) (fun x j => A x j - c)
          e t) = ∑ᶠ e : ℤ, H t e := fun t =>
      (finsum_congr fun e => finrank_bigradedHomology_sub _ M A k c e t).trans
        (finsum_comp_equiv (Equiv.addRight k) (f := H t))
    refine ((hshift s).trans (hc s)).trans ((finsum_congr fun e => ?_).trans (hshift _).symm)
    have hrefl : (fun j => c - s j) = fun j => c + alexanderReflection id s j := by
      funext j
      obtain rfl : j = 0 := Subsingleton.elim _ _
      simp [alexanderReflection, Finset.filter_singleton, sub_eq_add_neg]
    simp only [hH]
    exact congrArg (fun t => Module.finrank (ZMod 2) (hatLinkHomology.model
      SymmetricProductSpace.mk (range ∘ a) (range ∘ b) (fun _ : Fin 1 => w)
      (fun _ : Fin 1 => z) J M A e t)) hrefl

end FloerAnalysis.MinusLaws
