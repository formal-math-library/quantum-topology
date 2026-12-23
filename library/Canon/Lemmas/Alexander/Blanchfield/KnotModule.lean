/-
The Alexander module of a tame knot is presented by a Seifert matrix.
-/
import Canon.Lemmas.Alexander.TameKnotModule
import Canon.Lemmas.Knot.SeifertAlexanderModule
import Canon.Lemmas.Knot.SeifertMatrixExistence
import Canon.Lemmas.Knot.SeifertUnimodular
import Canon.Lemmas.Knot.SumHomCount

/-!
# The Alexander module of a tame knot and a Seifert matrix

A tame knot is isotopic to a smooth knot, which bounds a Seifert surface.  So, at every base
point and for every surjection of the group onto the integers, the Alexander module of a tame
knot is presented by `T V - Vᵀ` for an integer matrix `V` with `det (V - Vᵀ) = ± 1`.  For the
opposite surjection the transposed matrix serves.

## Main results

* `Alexander.isPresentationMatrix_transpose_of_invert_semilinear`: conjugation of the module.
* `Alexander.Module.exists_seifert_presentation_of_isTameKnot`: the presentation.
-/

open scoped Manifold
open LaurentPolynomial Metric Matrix

namespace Alexander

/-- If `T V - Vᵀ` presents a module, then `T Vᵀ - V` presents its conjugate by `T ↦ T⁻¹`. -/
theorem isPresentationMatrix_transpose_of_invert_semilinear {A B : Type*} [AddCommGroup A]
    [_root_.Module ℤ[T;T⁻¹] A] [AddCommGroup B] [_root_.Module ℤ[T;T⁻¹] B] (g : A ≃+ B)
    (hg : ∀ (f : ℤ[T;T⁻¹]) (a : A), g (f • a) = invert f • g a) {r : ℕ}
    {V : Matrix (Fin r) (Fin r) ℤ}
    (hP : _root_.Module.IsPresentationMatrix ℤ[T;T⁻¹] A
      ((T 1 : ℤ[T;T⁻¹]) • V.map C - V.transpose.map C)) :
    _root_.Module.IsPresentationMatrix ℤ[T;T⁻¹] B
      ((T 1 : ℤ[T;T⁻¹]) • V.transpose.map C - V.map C) := by
  obtain ⟨p, hp, hker⟩ := hP
  have hTT : (T (-1) : ℤ[T;T⁻¹]) * T 1 = 1 := by rw [← T_add]; simp
  have hii : ∀ f : ℤ[T;T⁻¹], invert (invert f) = f := fun f => by ext m; simp
  let p' : (Fin r → ℤ[T;T⁻¹]) →ₗ[ℤ[T;T⁻¹]] B :=
    { toFun := fun w => g (p fun i => invert (w i))
      map_add' := fun w w' => by
        rw [← map_add g, ← map_add p]
        simp [Pi.add_def]
      map_smul' := fun f w => by
        rw [show (fun i => invert ((f • w) i)) = invert f • fun i => invert (w i) from
          funext fun i => map_mul invert _ _, map_smul, hg, hii]
        rfl }
  -- conjugation carries one matrix to a unit multiple of the other
  have key : ∀ z : Fin r → ℤ[T;T⁻¹],
      (fun i => invert ((((T 1 : ℤ[T;T⁻¹]) • V.map C - V.transpose.map C) *ᵥ z) i)) =
        ((T 1 : ℤ[T;T⁻¹]) • V.transpose.map C - V.map C) *ᵥ
          (fun i => -(T (-1)) * invert (z i)) := by
    intro z
    funext i
    simp only [mulVec, dotProduct, map_sum, map_mul, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.map_apply, transpose_apply, smul_eq_mul, map_sub, invert_T, invert_C]
    refine Finset.sum_congr rfl fun j _ => ?_
    linear_combination (C (V j i) * invert (z j)) * hTT
  refine ⟨p', g.surjective.comp fun a => ?_, ?_⟩
  · obtain ⟨w, rfl⟩ := hp a
    exact ⟨fun i => invert (w i), by simp [hii]⟩
  ext w
  rw [LinearMap.mem_ker]
  constructor
  · intro hw
    replace hw : g (p fun i => invert (w i)) = 0 := hw
    rw [← map_zero g] at hw
    replace hw := g.injective hw
    rw [← LinearMap.mem_ker, hker] at hw
    obtain ⟨z, hz⟩ := hw
    rw [mulVecLin_apply] at hz
    refine ⟨fun i => -(T (-1)) * invert (z i), ?_⟩
    rw [mulVecLin_apply, ← key]
    funext i
    rw [hz, hii]
  · rintro ⟨z, rfl⟩
    obtain ⟨y, rfl⟩ : ∃ y : Fin r → ℤ[T;T⁻¹], (fun i => -(T (-1)) * invert (y i)) = z :=
      ⟨fun i => invert (-(T 1) * z i), funext fun i => by
        rw [hii]
        linear_combination z i * hTT⟩
    show g (p fun i => invert ((Matrix.mulVecLin _ _) i)) = 0
    rw [mulVecLin_apply, ← key]
    simp only [hii]
    rw [show p _ = 0 from LinearMap.mem_ker.1 (hker.symm ▸ ⟨y, rfl⟩ :
      ((T 1 : ℤ[T;T⁻¹]) • V.map C - V.transpose.map C) *ᵥ y ∈ LinearMap.ker p), map_zero]

/-- A presentation matrix is carried along a linear equivalence. -/
theorem isPresentationMatrix_of_linearEquiv {R M N : Type*} [CommRing R] [AddCommGroup M]
    [_root_.Module R M] [AddCommGroup N] [_root_.Module R N] {s r : ℕ}
    {P : Matrix (Fin s) (Fin r) R} (hP : _root_.Module.IsPresentationMatrix R M P)
    (e : M ≃ₗ[R] N) : _root_.Module.IsPresentationMatrix R N P := by
  obtain ⟨p, hp, hker⟩ := hP
  exact ⟨e.toLinearMap ∘ₗ p, e.surjective.comp hp, by rw [LinearEquiv.ker_comp, hker]⟩

/-- **The Alexander module of a tame knot is presented by a Seifert matrix**: by `T V - Vᵀ` for
an integer matrix `V` with `det (V - Vᵀ) = ± 1`, at every base point and for every surjection of
the knot group onto the integers. -/
theorem Module.exists_seifert_presentation_of_isTameKnot
    {Z : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hZ : Knot.IsTameKnot Z) (x : ↥Zᶜ)
    (φ : FundamentalGroup ↥Zᶜ x →* Multiplicative ℤ) (hφ : Function.Surjective φ) :
    ∃ (r : ℕ) (V : Matrix (Fin r) (Fin r) ℤ), IsUnit (V - V.transpose).det ∧
      _root_.Module.IsPresentationMatrix ℤ[T;T⁻¹] (Alexander.Module φ hφ)
        ((T 1 : ℤ[T;T⁻¹]) • V.map C - V.transpose.map C) := by
  -- a smooth knot of `ℝ³` with the same complement, and a Seifert matrix of it
  obtain ⟨P, hP, hZP⟩ := hZ
  obtain ⟨L, hL⟩ := hP.exists_link_ambientIsotopic
  obtain ⟨h, hh⟩ := ((hZP.trans hL).symm :
    Knot.AmbientIsotopic L.toSphere.carrier Z).coarseEquivalent
  subst hh
  let hc : ↥L.toSphere.complement ≃ₜ ↥(h '' L.toSphere.carrier)ᶜ :=
    (Homeomorph.setCongr rfl).trans
      (Knot.complHomeomorph h (rfl : h '' L.toSphere.carrier = h '' L.toSphere.carrier))
  obtain ⟨g, S, hS⟩ := Knot.exists_isSeifertMatrix L
  obtain ⟨F, ν, ⟨⟨g', hType⟩, hint, hedge, hν, hunit, ho⟩, hOn⟩ := hS
  have hSeif : Knot.IsSeifertSurface L F := ⟨⟨g', hType⟩, hint, hedge⟩
  have hB := hSeif.isPathConnected_diff
  have hF := hSeif.isCompact
  rw [Knot.carrier_eq_range_of_knot L] at hint hedge hB
  have hK : IsClosed (Set.range (L 0)) := (L.isCompact_range_component 0).isClosed
  have ho' : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Set.Ici 0) 0 → inner ℝ (ν (γ 0)) w = 0 :=
    fun γ w h1 h2 => (ho γ w h1 h2).1
  have hdet : (S - S.transpose).det = 1 := by
    obtain ⟨x₀, a, b, hsm, hb, hSev⟩ := hOn
    exact (Knot.det_seifertMatrix_sub_transpose hK hF hint hedge hν hunit ho' hType
      (fun p => ⟨fun hpl hp => (hedge p hp).not_isPlanarAt hp hpl,
        fun hp => (hint p ⟨p.2, hp⟩).isPlanarAt⟩) a hsm b hb S hSev).2
  obtain ⟨x₀, n, hn, hker, hord⟩ := Knot.exists_isPresentationMatrix_module_of_surface hK
    (Set.range_nonempty _) hF hint hedge hν hunit ho' hType hB
    (Knot.isCyclic_abelianization_fundamentalGroup_compl_range L) hOn hdet
  -- carry the presentation to the base point `x`
  obtain ⟨y, rfl⟩ := hc.surjective x
  obtain ⟨e₀⟩ := Knot.nonempty_mulEquiv_fundamentalGroup_complement_toSphere L x₀ y
  let e : FundamentalGroup ↥(Set.range (L 0))ᶜ x₀ ≃*
      FundamentalGroup ↥(h '' L.toSphere.carrier)ᶜ (hc y) :=
    e₀.symm.trans (FundamentalGroup.mulEquivOfHomotopyEquiv hc.toHomotopyEquiv y)
  suffices key : ∀ (ψ : FundamentalGroup ↥(Set.range (L 0))ᶜ x₀ →* Multiplicative ℤ)
      (hψ : Function.Surjective ψ), n.ker = ψ.ker →
      ∃ (r : ℕ) (V : Matrix (Fin r) (Fin r) ℤ), IsUnit (V - V.transpose).det ∧
        _root_.Module.IsPresentationMatrix ℤ[T;T⁻¹] (Alexander.Module ψ hψ)
          ((T 1 : ℤ[T;T⁻¹]) • V.map C - V.transpose.map C) by
    have hψ : Function.Surjective (φ.comp e.toMonoidHom) := hφ.comp e.surjective
    have := Knot.isCyclic_abelianization_fundamentalGroup_compl_range L x₀
    obtain ⟨r, V, hV, hpres⟩ := key (φ.comp e.toMonoidHom) hψ
      (hker.trans ((φ.comp e.toMonoidHom).ker_eq_commutator_of_isCyclic_abelianization hψ).symm)
    exact ⟨r, V, hV, isPresentationMatrix_of_linearEquiv hpres
      (Module.congr (φ.comp e.toMonoidHom) hψ φ hφ e rfl)⟩
  intro ψ hψ hnψ
  rcases eq_or_eq_inv_of_ker_eq hn hψ hnψ with rfl | rfl
  · exact ⟨_, S, by rw [hdet]; exact isUnit_one, hord⟩
  · refine ⟨_, S.transpose, ?_, ?_⟩
    · rw [transpose_transpose, ← neg_sub, Matrix.det_neg, hdet, mul_one]
      exact isUnit_one.neg.pow _
    rw [transpose_transpose]
    exact isPresentationMatrix_transpose_of_invert_semilinear
      (Module.addEquivOfKerEq n hn hψ (ker_inv n)).symm
      (fun f a => by
        apply (Module.addEquivOfKerEq n hn hψ (ker_inv n)).injective
        rw [AddEquiv.apply_symm_apply, Module.addEquivOfKerEq_inv_smul,
          AddEquiv.apply_symm_apply]
        congr 1
        ext m
        simp) hord

end Alexander
