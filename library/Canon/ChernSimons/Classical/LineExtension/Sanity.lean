/-
Tests of extensions of the Chern–Simons lines.
-/
import Canon.ChernSimons.Classical.BorderedCategory
import Canon.ChernSimons.Classical.Line.Sanity
import Canon.ChernSimons.Classical.LineExtension
import Canon.FiniteGauge.HermitianSpace
import Canon.Lemmas.ComplementaryLemmas.ChernSimons.SurfaceUnion
import Canon.Lemmas.ComplementaryLemmas.ChernSimons.TrivialLineLaws
import Canon.Lemmas.ChernSimons.ClassicalLine
import Canon.Lemmas.ChernSimons.LineOperations
import Canon.Lemmas.ChernSimons.LinePushforward
import Canon.Lemmas.ChernSimons.TrivialFields
import Canon.Lemmas.ChernSimons.TrivialLine
import Canon.Lemmas.ChernSimons.Universal.Existence
import Canon.Lemmas.FurtherTheory.ChernSimons.ExtensionExists
import Canon.Lemmas.FurtherTheory.ChernSimons.TrivialExtension
import Canon.Lemmas.Geometry.Manifold.LieGroup.UnitQuaternionLoop
import Canon.Lemmas.FurtherNotions.ChernSimons.ExtensionUnique
import Canon.Lemmas.FurtherNotions.ChernSimons.InvariantExtension
import Canon.Manifold.Orientation.Sanity
import Canon.Topology.MilnorJoin.Sanity
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Tests of extensions of the Chern–Simons lines

* For the trivial group with the zero cochain the constant line `ℂ` is an extension; a reversal
  that also rotates, and a closed identification that doubles norms, are none.
* The lines of an extension are a functor from bordered fields to Hermitian spaces, and the products
  are isometries from the tensor products of lines.
* In every extension the product of unit vectors is a unit vector, reversal is conjugate-linear,
  the empty surface has the unit `1`, isometries keep norms and automorphisms of closed fields act
  as on the Chern–Simons lines.
* The number by which an automorphism acts is multiplicative on disjoint unions, conjugate for the
  opposite orientation and the same after a cut; the exchange of two copies acts by `1`.
* For a simply connected group a vector is an invariant section whose values have its norm and each
  determine it, and every family of values that changes by the cocycle `c_Y(q^*η, g)` from a section
  `q` to `q · g` is one. The cocycle satisfies the identity (4.2), and gauge transformations act by
  its inverse. The change of a trivialisation to itself by the one is the identity, and smooth
  families of unit vectors differ by a smooth function. Reversal is an involution, and cutting along
  one curve after the other is cutting along both. The lines of invariant sections themselves are an
  extension, and any two extensions have the same lines with the same structure maps and the same
  identifications with the Chern–Simons lines of closed surfaces.
* On closed surfaces the values of the elements of the Chern–Simons lines multiply on disjoint
  unions and are conjugate for the opposite orientation. On the empty surface they are the numbers
  of the vectors, so a change of the identification by a sign is not one.
* For `SU(2)` there are extensions at every level, for the trivial group with every edge cochain.
* For `(ℤ / 4)³` at the level of `ChernSimons.FiniteLevel` the step of the four tori over the
  two-torus acts by `i` in every extension, so no extension has only identities.
-/

namespace ChernSimons.LineExtensionSanity

noncomputable section

open Bundle MulOpposite FurtherTheory FurtherTheory.BorderedField
open scoped Manifold ContDiff ComplexConjugate TensorProduct

open ComplementaryLemmas.ChernSimonsLine ChernSimons.TrivialGroup ChernSimons.UniversalData

section General

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} {D : UniversalData I G ξ lam}
  (L : LineExtension D)

/-- Every line has a unit vector. -/
theorem exists_norm_eq_one (W : BorderedField I G) : ∃ x : L.Line W, ‖x‖ = 1 := by
  obtain ⟨x, hx, -⟩ := finrank_eq_one_iff'.1 (L.finrank_eq_one W)
  exact ⟨(‖x‖⁻¹ : ℂ) • x, by simp [norm_smul, hx]⟩

/-- The product of unit vectors is a unit vector, so it is not zero. -/
theorem product_ne_zero {W₁ W₂ W : BorderedField I G} (u : DisjointUnion W₁ W₂ W) (a : L.Line W₁)
    (b : L.Line W₂) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) : L.product u a b ≠ 0 := fun h => by
  have := L.norm_product u a b
  simp [h, ha, hb] at this

/-- Reversal is conjugate-linear: it takes `i x` to `-i` times the image of `x`. -/
theorem reversal_I_smul (W : BorderedField I G) (x : L.Line W.reverse) :
    L.reversal W (Complex.I • x) = -Complex.I • L.reversal W x := by
  rw [LinearIsometryEquiv.map_smulₛₗ, Complex.conj_I]

/-- An isometry keeps norms. -/
theorem norm_map {W' W : BorderedField I G} (h : W'.Iso W) (x : L.Line W') :
    ‖L.map h x‖ = ‖x‖ :=
  LinearIsometryEquiv.norm_map _ x

/-- A square of an automorphism acts by the square of its map. -/
theorem map_sq {W : BorderedField I G} (h k : W.Iso W) (hk : k.map = h.map ∘ h.map)
    (x : L.Line W) : L.map k x = L.map h (L.map h x) :=
  L.map_comp h h k hk x

/-- If an automorphism fixes the Chern–Simons line then it fixes the line of the extension. -/
theorem map_eq_self {S : SurfaceField I G} (h : S.Iso S)
    (hΨ : IsPushforwardOf D h LinearMap.id) (x : L.Line S.toBordered) :
    L.map h.toBordered x = x :=
  (L.closed S).injective (L.closed_map h LinearMap.id hΨ x)

/-- On a closed surface the isometry of lines keeps the values of a unit vector unimodular. -/
theorem norm_closed_one (S : SurfaceField I G) (x : L.Line S.toBordered) (hx : ‖x‖ = 1) :
    IsUnitVector D (L.closed S x) := fun F y =>
  (L.norm_closed S x F y).trans hx

/-- A cut of the empty surface carries one to one. -/
theorem gluing_symm_one {W : BorderedField I G} [IsEmpty W.carrier] (C : W.Cut)
    [IsEmpty C.cut.carrier] :
    L.gluing C ((L.unit W).symm 1) = (L.unit C.cut).symm 1 :=
  (L.unit C.cut).injective (by rw [L.gluing_unit, LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.apply_symm_apply])

include L in
/-- The Chern–Simons line of a closed surface is a line. -/
theorem finrank_lineOf (S : SurfaceField I G) :
    Module.finrank ℂ (D.line S.surface.orientation S.connection) = 1 :=
  (L.closed S).finrank_eq.symm.trans (L.finrank_eq_one _)

/-- No line of an extension is a plane. -/
theorem isEmpty_plane (W : BorderedField I G) : IsEmpty (L.Line W ≃ₗ[ℂ] ℂ × ℂ) :=
  ⟨fun e => by simpa [L.finrank_eq_one W] using e.finrank_eq⟩

/-- The product is an isometric isomorphism from the tensor product: it is bijective. -/
theorem bijective_lift_product {W₁ W₂ W : BorderedField I G} (u : DisjointUnion W₁ W₂ W) :
    Function.Bijective (TensorProduct.lift (L.product u)) := by
  obtain ⟨a, ha⟩ := exists_norm_eq_one L W₁
  obtain ⟨b, hb⟩ := exists_norm_eq_one L W₂
  have : Module.Finite ℂ (L.Line W₁) := Module.finite_of_finrank_eq_succ (L.finrank_eq_one W₁)
  have : Module.Finite ℂ (L.Line W₂) := Module.finite_of_finrank_eq_succ (L.finrank_eq_one W₂)
  have : Module.Finite ℂ (L.Line W) := Module.finite_of_finrank_eq_succ (L.finrank_eq_one W)
  have hr : Function.Surjective (TensorProduct.lift (L.product u)) := fun z => by
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ (product_ne_zero L u a b ha hb)).1
      (L.finrank_eq_one W) z
    exact ⟨c • a ⊗ₜ b, by simpa using hc⟩
  refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).2 hr, hr⟩
  rw [Module.finrank_tensorProduct, L.finrank_eq_one, L.finrank_eq_one, L.finrank_eq_one]

/-- The product is an isometry from the tensor product of the lines. -/
theorem exists_product_isometry {W₁ W₂ W : BorderedField I G} (u : DisjointUnion W₁ W₂ W) :
    ∃ e : L.Line W₁ ⊗[ℂ] L.Line W₂ ≃ₗᵢ[ℂ] L.Line W, ∀ a b, e (a ⊗ₜ b) = L.product u a b := by
  obtain ⟨a, ha⟩ := exists_norm_eq_one L W₁
  obtain ⟨b, hb⟩ := exists_norm_eq_one L W₂
  have hab : a ⊗ₜ[ℂ] b ≠ 0 := fun h => by
    simpa [ha, hb] using (TensorProduct.norm_tmul (𝕜 := ℂ) a b).symm.trans (congrArg norm h)
  refine ⟨⟨.ofBijective _ (bijective_lift_product L u), fun t => ?_⟩, fun _ _ => rfl⟩
  obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' (K := ℂ) _ hab).1
    (by rw [Module.finrank_tensorProduct, L.finrank_eq_one, L.finrank_eq_one]) t
  rw [map_smul, norm_smul, norm_smul, TensorProduct.norm_tmul]
  exact congrArg _ (L.norm_product u a b)

/-- The lines and their isometries are a functor from bordered fields to Hermitian spaces. -/
theorem exists_functor :
    ∃ F : CategoryTheory.Functor (BorderedField I G) FiniteGauge.HermitianSpace.{0},
      (∀ W, F.obj W = ⟨L.Line W⟩) ∧ ∀ {W' W : BorderedField I G} (h : W'.Iso W),
        HEq (F.map h) (L.map h) :=
  ⟨{  obj := fun W => ⟨L.Line W⟩
      map := fun h => L.map h
      map_id := fun W => LinearIsometryEquiv.ext (L.map_id (CategoryTheory.CategoryStruct.id W) rfl)
      map_comp := fun f g => LinearIsometryEquiv.ext
        (L.map_comp g f (CategoryTheory.CategoryStruct.comp f g) rfl) },
    fun _ => rfl, fun _ => HEq.rfl⟩

/-- Opposite automorphisms act by inverse isometries. -/
theorem map_inverse {W' W : BorderedField I G} (h : W'.Iso W) (h' : W.Iso W') (i : W'.Iso W')
    (hi : i.map = id) (hh : h'.map ∘ h.map = id) (x : L.Line W') :
    L.map h' (L.map h x) = x := by
  rw [← L.map_comp h' h i (hi.trans hh.symm), L.map_id i hi]

/-- Reversal takes the one of the empty surface to the one. -/
theorem reversal_symm_one (W : BorderedField I G) [IsEmpty W.carrier] [IsEmpty W.reverse.carrier] :
    L.reversal W ((L.unit W.reverse).symm 1) = (L.unit W).symm 1 :=
  (L.unit W).injective (by rw [L.reversal_unit, LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.apply_symm_apply, map_one])

/-- On the empty surface reversal is conjugation, so it is not conjugation with a rotation. -/
theorem exists_reversal_ne (W : BorderedField I G) [IsEmpty W.carrier] [IsEmpty W.reverse.carrier] :
    ∃ x, L.unit W (L.reversal W x) ≠ Complex.I * conj (L.unit W.reverse x) :=
  ⟨(L.unit W.reverse).symm 1, fun h => by
    rw [reversal_symm_one, LinearIsometryEquiv.apply_symm_apply,
      LinearIsometryEquiv.apply_symm_apply, map_one, mul_one] at h
    simpa using congrArg Complex.re h⟩

/-- The product with the one of the empty surface is the identification of the fields. -/
theorem product_symm_one {W₁ W₂ W : BorderedField I G} [IsEmpty W₂.carrier]
    (u : DisjointUnion W₁ W₂ W) (g : W₁.Iso W) (hg : g.map = u.mapLeft) (a : L.Line W₁) :
    L.product u a ((L.unit W₂).symm 1) = L.map g a := by
  rw [L.product_unit u g hg, LinearIsometryEquiv.apply_symm_apply, one_smul]

/-- If the map of Chern–Simons lines multiplies the values at one classifying map and cycle by
`c`, the isometry of the extension is multiplication by `c`. -/
theorem map_eq_smul {S : SurfaceField I G} (h : S.Iso S)
    {Ψ : D.line S.surface.orientation S.connection →ₗ[ℂ] D.line S.surface.orientation S.connection}
    (hΨ : IsPushforwardOf D h Ψ) (F : PrincipalBundle.connectionMaps D.connection S.connection)
    (y : Manifold.SmoothFundamentalCycle S.surface.orientation 2) (c : ℂ)
    (hF : ∀ σ, (Ψ σ).1 F y = c * σ.1 F y) (x : L.Line S.toBordered) :
    L.map h.toBordered x = c • x := by
  refine sub_eq_zero.1 (norm_eq_zero.1 ?_)
  rw [← L.norm_closed S _ F y, map_sub, map_smul, L.closed_map h Ψ hΨ x]
  show ‖(Ψ (L.closed S x)).1 F y - c • (L.closed S x).1 F y‖ = 0
  rw [hF, smul_eq_mul, sub_self, norm_zero]

/-- An automorphism of the empty surface acts by one. -/
theorem map_empty {W : BorderedField I G} [IsEmpty W.carrier] (h : W.Iso W) (x : L.Line W) :
    L.map h x = x :=
  (L.unit W).injective (L.unit_map h x)

/-- An automorphism of a disjoint union acts by the product of the numbers by which it acts on the
two parts. -/
theorem map_union {W₁ W₂ W : BorderedField I G} (u : DisjointUnion W₁ W₂ W) {g : W.Iso W}
    {g₁ : W₁.Iso W₁} {g₂ : W₂.Iso W₂} (h₁ : g.map ∘ u.mapLeft = u.mapLeft ∘ g₁.map)
    (h₂ : g.map ∘ u.mapRight = u.mapRight ∘ g₂.map) {c₁ c₂ : ℂ} (hc₁ : ∀ a, L.map g₁ a = c₁ • a)
    (hc₂ : ∀ b, L.map g₂ b = c₂ • b) (x : L.Line W) : L.map g x = (c₁ * c₂) • x := by
  obtain ⟨a, ha⟩ := exists_norm_eq_one L W₁
  obtain ⟨b, hb⟩ := exists_norm_eq_one L W₂
  obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' _ (product_ne_zero L u a b ha hb)).1
    (L.finrank_eq_one W) x
  rw [map_smul, ← L.product_map u u g g₁ g₂ h₁ h₂, hc₁, hc₂, map_smul, map_smul,
    LinearMap.smul_apply, smul_smul c₂, mul_comm c₂, smul_comm c]

/-- On the field with the opposite orientation an automorphism acts by the conjugate number. -/
theorem map_reverse {W : BorderedField I G} {h : W.Iso W} {c : ℂ} (hc : ∀ x, L.map h x = c • x)
    (x : L.Line W.reverse) : L.map h.reverse x = conj c • x :=
  (L.reversal W).injective (by
    rw [L.reversal_map, hc, LinearIsometryEquiv.map_smulₛₗ, Complex.conj_conj])

/-- On the field cut along circles an automorphism that keeps them acts by the same number. -/
theorem map_cut {W : BorderedField I G} (C : W.Cut) {g : W.Iso W} {g' : C.cut.Iso C.cut}
    {k : C.curve.carrier ≃ₘ⟮𝓡 1, 𝓡 1⟯ C.curve.carrier}
    (hk : C.curve.orientation.Preserves C.curve.orientation k)
    (hs : C.curveSection ∘ k = g.map ∘ C.curveSection) (hg : C.glueMap ∘ g'.map = g.map ∘ C.glueMap)
    {c : ℂ} (hc : ∀ x, L.map g x = c • x) (y : L.Line C.cut) : L.map g' y = c • y := by
  obtain ⟨x, rfl⟩ := (L.gluing C).surjective y
  rw [← L.gluing_map g C C g' k hk hs hg, hc, map_smul]

/-- The exchange of two copies of a field acts by one: there is no sign. -/
theorem map_exchange {V W : BorderedField I G} (u u' : DisjointUnion V V W) {i : V.Iso V}
    (hi : i.map = id) {g : W.Iso W} (h₁ : u'.mapLeft = u.mapRight) (h₂ : u'.mapRight = u.mapLeft)
    (hg₁ : g.map ∘ u.mapLeft = u.mapRight) (hg₂ : g.map ∘ u.mapRight = u.mapLeft)
    (x : L.Line W) : L.map g x = x := by
  obtain ⟨a, ha⟩ := exists_norm_eq_one L V
  obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' _ (product_ne_zero L u a a ha ha)).1
    (L.finrank_eq_one W) x
  rw [map_smul, ← L.product_map u' u g i i (by rw [hg₁, hi, h₁]; rfl) (by rw [hg₂, hi, h₂]; rfl),
    L.map_id i hi, ← L.product_comm u u' h₁ h₂]

/-- The values of the elements of the Chern–Simons lines of closed surfaces multiply on disjoint
unions. -/
theorem closed_product_apply {S₁ S₂ S : SurfaceField I G} {h₁ : S₁.Hom S} {h₂ : S₂.Hom S}
    (u : DisjointUnion S₁.toBordered S₂.toBordered S.toBordered) (e₁ : u.mapLeft = h₁.map)
    (e₂ : u.mapRight = h₂.map) (a : L.Line S₁.toBordered) (b : L.Line S₂.toBordered)
    {F : PrincipalBundle.connectionMaps D.connection S.connection}
    {F₁ : PrincipalBundle.connectionMaps D.connection S₁.connection}
    {F₂ : PrincipalBundle.connectionMaps D.connection S₂.connection}
    {y : Manifold.SmoothFundamentalCycle S.surface.orientation 2}
    {y₁ : Manifold.SmoothFundamentalCycle S₁.surface.orientation 2}
    {y₂ : Manifold.SmoothFundamentalCycle S₂.surface.orientation 2} (hF₁ : F₁.1 = F.1 ∘ h₁.map)
    (hF₂ : F₂.1 = F.1 ∘ h₂.map) (hy : y.chain = Manifold.pushChain h₁.contMDiff_base 2 y₁.chain +
      Manifold.pushChain h₂.contMDiff_base 2 y₂.chain) :
    (L.closed S (L.product u a b)).1 F y = (L.closed S₁ a).1 F₁ y₁ * (L.closed S₂ b).1 F₂ y₂ :=
  ComplementaryLemmas.SurfaceUnion.apply_eq_mul (L.closed_product h₁ h₂ u e₁ e₂) a b hF₁ hF₂ hy

/-- On the empty surface the element of the Chern–Simons line is the number of the vector. So the
identification with the Chern–Simons lines cannot be changed by a sign. -/
theorem closed_apply_of_isEmpty (S : SurfaceField I G) [IsEmpty S.toBordered.carrier]
    (x : L.Line S.toBordered) (F : PrincipalBundle.connectionMaps D.connection S.connection)
    (y : Manifold.SmoothFundamentalCycle S.surface.orientation 2) :
    (L.closed S x).1 F y = L.unit S.toBordered x := by
  obtain ⟨i, u, hi, e₁, e₂⟩ := ComplementaryLemmas.SurfaceUnion.exists_of_isEmpty S
  let e : S.toBordered.Iso S.toBordered := CategoryTheory.CategoryStruct.id S.toBordered
  obtain ⟨a, ha⟩ := exists_norm_eq_one L S.toBordered
  have h := closed_product_apply L u e₁ e₂ a x (F := F) (F₁ := F) (F₂ := F) (y := y) (y₁ := y)
    (y₂ := y) (by rw [hi]; rfl) (by rw [hi]; rfl)
    ((Manifold.smoothChain_eq_zero _).trans (Manifold.smoothChain_eq_zero _).symm)
  rw [L.product_unit u e (hi.symm.trans e₁.symm), L.map_id e rfl, map_smul, mul_comm] at h
  refine (mul_right_cancel₀ (fun h0 => ?_) h).symm
  simpa [h0, ha] using L.norm_closed S a F y

/-- The reversal of the orientation conjugates the values of the elements of the Chern–Simons lines
of closed surfaces. -/
theorem closed_reversal_apply (S : SurfaceField I G)
    {h : S.reverse.toBordered.Iso S.toBordered.reverse} (hh : h.map = id)
    (x : L.Line S.reverse.toBordered)
    (F : PrincipalBundle.connectionMaps D.connection S.connection)
    {y : Manifold.SmoothFundamentalCycle S.surface.orientation 2}
    {y' : Manifold.SmoothFundamentalCycle S.reverse.surface.orientation 2}
    (hy : y'.chain = -y.chain) :
    (L.closed S (L.reversal S.toBordered (L.map h x))).1 F y =
      conj ((L.closed S.reverse x).1 F y') := by
  obtain ⟨h', Φ, hh', hΦ, hL⟩ := L.closed_reversal S
  obtain rfl : h' = h := iso_ext (hh'.trans hh.symm)
  rw [hL, hΦ _ F y y' hy]

section SimplyConnected

open FurtherTheory.WessZuminoWitten

variable [T2Space G] [CompactSpace G] [SimplyConnectedSpace G]

/-- The norm of a vector is the modulus of all its values as an invariant section. -/
theorem norm_value_invariant {W : BorderedField I G} (x : L.Line W) {q : Section W}
    (Γ : q.Extension) : ‖(L.invariant W x).value q Γ‖ = ‖x‖ := by
  rw [norm_value, LinearIsometryEquiv.norm_map]

/-- One value determines a vector. -/
theorem eq_of_value_eq {W : BorderedField I G} {x y : L.Line W} {q : Section W} (Γ : q.Extension)
    (h : (L.invariant W x).value q Γ = (L.invariant W y).value q Γ) : x = y :=
  (L.invariant W).injective (invariantLine_ext Γ h)

/-- **The line of invariant sections.** The vectors of the line are the families of elements `v(q)`
of the lines `K_{r⁻¹∂q}`, for the sections `q` of the bundle, with `v(q · g) = v(q) c_Y(q^*η, g)`.
-/
theorem existsUnique_eval_eq {W : BorderedField I G}
    (v : ∀ q : Section W, WessZuminoWitten.line D.form W.orientation W.incl q.quotient)
    (hv : ∀ (q q' : Section W) (g : W.carrier → G) (hg : ContMDiff W.IY I ∞ g),
      (∀ y, q' y = op (g y) • q y) → ∀ κ, IsCocycle D.form q.form hg κ →
        IsProduct D.form (v q) κ (v q')) :
    ∃! x : L.Line W, ∀ q, (L.invariant W x).eval q = v q := by
  obtain ⟨f, hf, hfp, hfi⟩ := exists_section_eq_boundarySection W
  obtain ⟨q₀, Γ₀, -⟩ := FurtherNotions.exists_section_boundary_one W hf hfp hfi
  obtain ⟨e, he⟩ := InvariantLine.exists_value_equiv (P := D.form) Γ₀
  obtain ⟨i⟩ := W.nonempty_index
  let x : L.Line W := (L.invariant W).symm (e.symm ((v q₀).1 Γ₀))
  have hx : ((L.invariant W x).eval q₀).1 Γ₀ = (v q₀).1 Γ₀ := by
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact (he _).symm.trans (e.apply_symm_apply _)
  refine ⟨x, fun q => ?_, fun x' hx' =>
    eq_of_value_eq L Γ₀ ((congrArg (·.1 Γ₀) (hx' q₀)).trans hx.symm)⟩
  choose g hg using fun y => W.bundle.exists_smul_eq
    ((q₀.proj_toFun y).trans (q.proj_toFun y).symm)
  have hgs : ContMDiff W.IY I ∞ g :=
    W.isSmooth.contMDiff_of_smul_eq q₀.contMDiff_toFun q.contMDiff_toFun hg
  obtain ⟨Γ, hΓ⟩ := Section.exists_extension_mul hgs (fun y => (hg y).symm) Γ₀
  obtain ⟨κ, hκ⟩ := exists_line_apply_eq_one D.form
    (⟨g, hgs, rfl⟩ : WessZuminoWitten.Extension I W.IY W.incl (g ∘ W.incl))
  have hc := isCocycle_of_apply (P := D.form) (κ := phase (Manifold.chainIntegral W.IY
    (gaugeForm D.form q₀.form g) i.surface.chain) • κ) q₀.isSmoothForm_form hgs i.surface
    ((congrArg (_ * ·) hκ).trans (mul_one _))
  refine line_ext Γ (((L.invariant_cocycle W x q₀ q g hgs (fun y => (hg y).symm) _ hc).2 Γ₀
    ⟨g, hgs, rfl⟩ Γ i.surface hΓ).trans (Eq.trans ?_ ((hv q₀ q g hgs (fun y => (hg y).symm) _ hc).2
    Γ₀ ⟨g, hgs, rfl⟩ Γ i.surface hΓ).symm))
  rw [hx]

/-- **The lines `L_{η, r}` of invariant sections are an extension.** -/
theorem exists_line_eq_invariantLine (D : UniversalData I G ξ lam) :
    ∃ (L : LineExtension D) (h : ∀ W, L.Line W = InvariantLine W D.form),
      ∀ W x, L.invariant W x = cast (h W) x :=
  FurtherNotions.exists_line_eq_invariantLine D

/-- The line `K_∂g` of a map `g` from the surface to the group. -/
abbrev BoundaryLine (D : UniversalData I G ξ lam) (W : BorderedField I G) (g : W.carrier → G) :
    Type :=
  ↥(WessZuminoWitten.line D.form W.orientation W.incl (g ∘ W.incl))

include L in
/-- **The cocycle identity (4.2)**, which the invariant sections force: the cocycle
`c_Y(q^*η, g₁g₂)` is the product of `c_Y(q^*η, g₁)` and `c_Y((q · g₁)^*η, g₂)`. -/
theorem isProduct_cocycle {W : BorderedField I G} {q q' : Section W} {g₁ g₂ : W.carrier → G}
    (h₁ : ContMDiff W.IY I ∞ g₁) (h₂ : ContMDiff W.IY I ∞ g₂) (hq : ∀ y, q' y = op (g₁ y) • q y)
    {c₁ : BoundaryLine D W g₁} {c₂ : BoundaryLine D W g₂} {c : BoundaryLine D W (g₁ * g₂)}
    (e₁ : IsCocycle D.form q.form h₁ c₁) (e₂ : IsCocycle D.form q'.form h₂ c₂)
    (e : IsCocycle D.form q.form (h₁.mul h₂) c) : IsProduct D.form c₁ c₂ c := by
  obtain ⟨x, hx⟩ := exists_norm_eq_one L W
  obtain ⟨Γ⟩ := q.nonempty_extension
  obtain ⟨i⟩ := W.nonempty_index
  let q'' : Section W :=
    { toFun := fun y => op (g₂ y) • q' y
      contMDiff_toFun := W.isSmooth.contMDiff_smul.comp (q'.contMDiff_toFun.prodMk h₂)
      proj_toFun := fun y => (W.bundle.proj_smul _ _).trans (q'.proj_toFun y)
      quotient := q'.quotient * (g₂ ∘ W.incl)
      toFun_incl := fun x => by rw [q'.toFun_incl, smul_smul]; rfl }
  obtain ⟨Γ', hΓ'⟩ := Section.exists_extension_mul h₁ hq Γ
  obtain ⟨Γ'', hΓ''⟩ := Section.exists_extension_mul (q' := q'') h₂ (fun _ => rfl) Γ'
  have k₁ := (L.invariant_cocycle W x q q' g₁ h₁ hq c₁ e₁).2 Γ ⟨g₁, h₁, rfl⟩ Γ' i.surface hΓ'
  have k₂ := (L.invariant_cocycle W x q' q'' g₂ h₂ (fun _ => rfl) c₂ e₂).2 Γ' ⟨g₂, h₂, rfl⟩ Γ''
    i.surface hΓ''
  have k := (L.invariant_cocycle W x q q'' (g₁ * g₂) (h₁.mul h₂) (fun y => by
    show op (g₂ y) • q' y = _
    rw [hq, smul_smul]
    rfl) c e).2 Γ ⟨g₁ * g₂, h₁.mul h₂, rfl⟩ Γ'' i.surface (by rw [hΓ'', hΓ', mul_assoc])
  have hθ : Manifold.IsSmoothForm I (LieGroup.leftMaurerCartan I (G := G)) :=
    LieGroup.isSmoothForm_maurerCartan
  have key := congrArg (fun μ => Manifold.chainIntegral W.IY μ i.surface.chain)
    (gaugeForm_maurerCartan_mul D.form (Γ.2.1.mdifferentiable (by simp))
      (h₁.mdifferentiable (by simp)) (h₂.mdifferentiable (by simp)))
  rw [Manifold.chainIntegral_add (isSmoothForm_gaugeForm _ (hθ.pullback Γ.2.1) (h₁.mul h₂))
      (isSmoothForm_gaugeForm _ (hθ.pullback h₁) h₂),
    Manifold.chainIntegral_add (isSmoothForm_gaugeForm _ (hθ.pullback Γ.2.1) h₁)
      (isSmoothForm_gaugeForm _ (hθ.pullback (Γ.2.1.mul h₁)) h₂)] at key
  have key' := congrArg (fun s => phase (-s)) key
  have hp : ∀ s, phase s ≠ 0 := fun s => Circle.coe_ne_zero _
  have hv : ((L.invariant W x).eval q).1 Γ ≠ 0 := fun h0 => by
    have h1 := norm_value_invariant L x Γ
    rw [hx, InvariantLine.value, h0, norm_zero] at h1
    exact zero_ne_one h1
  simp only [neg_add, InvariantLine.phase_add] at key'
  refine isProduct_of_apply ⟨g₁, h₁, rfl⟩ ⟨g₂, h₂, rfl⟩ ⟨g₁ * g₂, h₁.mul h₂, rfl⟩ i.surface rfl
    (mul_left_cancel₀ (mul_ne_zero (hp _) hv)
      ((mul_assoc _ _ _).trans (k.symm.trans (k₂.trans ?_))))
  rw [k₁, hΓ']
  dsimp only
  linear_combination
    -((L.invariant W x).eval q).1 Γ * c₁.1 ⟨g₁, h₁, rfl⟩ * c₂.1 ⟨g₂, h₂, rfl⟩ * key'

/-- A gauge transformation that takes a section `q` to `q · g` multiplies the line by the inverse of
the cocycle `c_Y(q^*η, g)`, a number as `g` is one over the boundary. -/
theorem smul_map_eq {W : BorderedField I G} (h : W.Iso W) (hb : ∀ y, h.base y = y) {q : Section W}
    {g : W.carrier → G} (hg : ContMDiff W.IY I ∞ g) (hq : ∀ y, h.map (q y) = op (g y) • q y)
    {κ : WessZuminoWitten.line D.form W.orientation W.incl (g ∘ W.incl)}
    (hκ : IsCocycle D.form q.form hg κ) (Γ₁ : Extension I W.IY W.incl (g ∘ W.incl))
    (hΓ₁ : Γ₁.1 = fun _ => 1) (x : L.Line W) : κ.1 Γ₁ • L.map h x = x := by
  have hg1 : ∀ x, g (W.incl x) = 1 := fun x => by
    rw [← Function.comp_apply (f := g), ← Γ₁.2.2, hΓ₁]
    rfl
  let q' : Section W :=
    { toFun := fun y => op (g y) • q y
      contMDiff_toFun := W.isSmooth.contMDiff_smul.comp (q.contMDiff_toFun.prodMk hg)
      proj_toFun := fun y => by rw [← hq, h.proj_map, q.proj_toFun, hb]
      quotient := q.quotient
      toFun_incl := fun x => by rw [hg1, op_one, one_smul, q.toFun_incl] }
  obtain ⟨Γ⟩ := q.nonempty_extension
  obtain ⟨i⟩ := W.nonempty_index
  have h1 := L.invariant_map h x q q' Γ ⟨Γ.1, Γ.2⟩
    (funext fun y => by rw [Function.comp_apply, hb, Function.comp_apply, hq])
    (funext fun y => by rw [Function.comp_apply, hb])
  have h2 := (L.invariant_cocycle W (L.map h x) q q' g hg (fun _ => rfl) κ hκ).2 Γ Γ₁ ⟨Γ.1, Γ.2⟩
    i.surface (by rw [hΓ₁]; exact (mul_one Γ.1).symm)
  refine eq_of_value_eq L Γ (Eq.trans ?_ h1)
  rw [map_smul]
  refine Eq.trans ?_ h2.symm
  rw [hΓ₁, phase_gaugeForm_const, one_mul]
  exact mul_comm _ _

/-- A section `q` of the bundle identifies the line `L_{η, r}` with `K_{r⁻¹∂q}`. -/
theorem exists_eval_equiv {W : BorderedField I G} (q : Section W) :
    ∃ e : L.Line W ≃ₗᵢ[ℂ] ↥(WessZuminoWitten.line D.form W.orientation W.incl q.quotient),
      ∀ x, e x = (L.invariant W x).eval q := by
  obtain ⟨Γ⟩ := q.nonempty_extension
  obtain ⟨e, he⟩ := InvariantLine.exists_value_equiv (P := D.form) Γ
  let T : L.Line W →ₗᵢ[ℂ] ↥(WessZuminoWitten.line D.form W.orientation W.incl q.quotient) :=
    { toFun := fun x => (L.invariant W x).eval q
      map_add' := fun x y => by rw [map_add]; rfl
      map_smul' := fun c x => by rw [map_smul]; rfl
      norm_map' := fun x =>
        (norm_line_apply _ Γ).symm.trans (norm_value_invariant L x Γ) }
  refine ⟨LinearIsometryEquiv.ofSurjective T fun κ => ⟨(L.invariant W).symm (e.symm (κ.1 Γ)),
    line_ext Γ ?_⟩, fun x => rfl⟩
  refine Eq.trans (b := (L.invariant W ((L.invariant W).symm (e.symm (κ.1 Γ)))).value q Γ) rfl ?_
  rw [LinearIsometryEquiv.apply_symm_apply, ← he, LinearIsometryEquiv.apply_symm_apply]

include L in
/-- On a closed surface the Chern–Simons line is the line of invariant sections. -/
theorem exists_closed_invariant (S : SurfaceField I G) :
    ∃ e : D.line S.surface.orientation S.connection ≃ₗ[ℂ] InvariantLine S.toBordered D.form,
      ∀ σ F y q (Γ : q.Extension), ‖(e σ).value q Γ‖ = ‖σ.1 F y‖ := by
  refine ⟨(L.closed S).symm.trans (L.invariant S.toBordered).toLinearEquiv, fun σ F y q Γ => ?_⟩
  obtain ⟨x, rfl⟩ := (L.closed S).surjective σ
  rw [L.norm_closed, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  exact norm_value_invariant L x Γ

/-- On a closed surface an element of the Chern–Simons line agrees with exactly one invariant
section, and this is a linear isometry of the two lines. -/
theorem exists_agrees_iff (D : UniversalData I G ξ lam) (S : SurfaceField I G) :
    ∃ e : D.line S.surface.orientation S.connection ≃ₗ[ℂ] InvariantLine S.toBordered D.form,
      (∀ σ v, Agrees σ v ↔ v = e σ) ∧
        ∀ σ F y q (Γ : q.Extension), ‖(e σ).value q Γ‖ = ‖σ.1 F y‖ := by
  obtain ⟨L⟩ := D.nonempty_lineExtension
  have hL : ∀ σ, Agrees σ (L.invariant S.toBordered ((L.closed S).symm σ)) := fun σ => by
    have h := L.invariant_closed S ((L.closed S).symm σ)
    rwa [LinearEquiv.apply_symm_apply] at h
  refine ⟨(L.closed S).symm.trans (L.invariant S.toBordered).toLinearEquiv, fun σ v =>
    ⟨fun h => ?_, fun h => h ▸ hL σ⟩, fun σ F y q Γ => ?_⟩
  · obtain ⟨f, hf, hfp, hfi⟩ := exists_section_eq_boundarySection S.toBordered
    obtain ⟨q, Γ, -, hΓ⟩ := FurtherNotions.exists_section_boundary_one S.toBordered hf hfp hfi
    obtain ⟨⟨F⟩, ⟨y⟩⟩ := exists_classifying_cycle D S
    obtain ⟨c, hc⟩ := D.exists_chainBoundary_eq_two
      (c := Manifold.pushChain (F.2.1.comp q.contMDiff_toFun) 2 y.chain) (by
        rw [Manifold.chainBoundary_pushChain, y.chainBoundary_eq_zero, map_zero])
    exact invariantLine_ext Γ (mul_left_cancel₀ (Circle.coe_ne_zero _)
      ((h q Γ F y c hΓ hc).trans (hL σ q Γ F y c hΓ hc).symm))
  · refine (norm_value_invariant L ((L.closed S).symm σ) Γ).trans ?_
    rw [← L.norm_closed S _ F y, LinearEquiv.apply_symm_apply]

/-- The change from a trivialisation to itself by the one of its line is the identity. -/
theorem change_self (W : BorderedField I G) (η : W.bundle.connections I W.IQ W.isSmooth)
    (r : BoundarySection W) (h : ∀ x, r.1 x = op (1 : G) • r.1 x)
    (κ : WessZuminoWitten.line D.form W.orientation W.incl fun _ => (1 : G))
    (hκ : κ.1 ⟨fun _ => 1, contMDiff_const, rfl⟩ = 1) (x : L.Line (withData W η r)) :
    L.change W η r r (fun _ => 1) h κ x = x := by
  obtain ⟨f, hf, hfp, hfi⟩ := exists_section_eq_boundarySection (withData W η r)
  let q : Section (withData W η r) :=
    ⟨f, hf, hfp, fun _ => 1, fun x => by rw [hfi, op_one, one_smul]⟩
  let Γ : q.Extension := ⟨fun _ => 1, contMDiff_const, rfl⟩
  obtain ⟨i⟩ := W.nonempty_index
  refine eq_of_value_eq L Γ (((L.invariant_change W η r r _ h κ x q q rfl).2
    ⟨fun _ => 1, contMDiff_const, rfl⟩ Γ Γ i.surface (mul_one _).symm).trans ?_)
  rw [hκ, one_mul]
  exact (congrArg (· * _) (phase_gaugeForm_const D.form _ 1 _)).trans (one_mul _)

/-- Smooth families of unit vectors along a family differ by a smooth function. -/
theorem exists_contDiff_smul_eq (W : BorderedField I G) {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {η : V → W.bundle.connections I W.IQ W.isSmooth} {r : V → BoundarySection W}
    (h : IsSmoothFamily η r) (x x' : ∀ v, L.Line (withData W (η v) (r v)))
    (hx : ∀ v, ‖x v‖ = 1) (hxs : InvariantLine.IsSmoothFamily fun v => L.invariant _ (x v))
    (hxs' : InvariantLine.IsSmoothFamily fun v => L.invariant _ (x' v)) :
    ∃ f : V → ℂ, ContDiff ℝ ∞ f ∧ ∀ v, x' v = f v • x v := by
  obtain ⟨q, Γ, hq, hΓ⟩ := exists_smooth_section h
  have h0 : ∀ v, (L.invariant _ (x v)).value (q v) (Γ v) ≠ 0 := fun v h0 => by
    simpa [h0, hx] using norm_value_invariant L (x v) (Γ v)
  refine ⟨fun v => (L.invariant _ (x' v)).value (q v) (Γ v) *
    ((L.invariant _ (x v)).value (q v) (Γ v))⁻¹, (hxs' q Γ hq hΓ).mul ((hxs q Γ hq hΓ).inv h0),
      fun v => eq_of_value_eq L (Γ v) ?_⟩
  rw [map_smul]
  exact (inv_mul_cancel_right₀ (h0 v) _).symm

/-- Reversing the orientation twice changes nothing. -/
theorem reversal_reversal {W : BorderedField I G} (h : W.reverse.reverse.Iso W) (hh : h.map = id)
    (x : L.Line W.reverse.reverse) : L.reversal W (L.reversal W.reverse x) = L.map h x := by
  obtain ⟨f, hf, hfp, hfi⟩ := exists_section_eq_boundarySection W
  obtain ⟨q, Γ, hq, hΓ⟩ := FurtherNotions.exists_section_boundary_one W hf hfp hfi
  obtain ⟨q', Γ', hq', hΓ'⟩ := FurtherNotions.exists_section_boundary_one W.reverse hf hfp hfi
  obtain ⟨q'', Γ'', hq'', hΓ''⟩ :=
    FurtherNotions.exists_section_boundary_one W.reverse.reverse hf hfp hfi
  have hb : ∀ y, h.base y = y := fun y => by
    obtain ⟨p, rfl⟩ := W.bundle.surjective_proj y
    exact (h.proj_map p).symm.trans (by rw [hh]; rfl)
  have hc : q ∘ h.base = h.map ∘ q'' := funext fun y => by
    rw [Function.comp_apply, hb, hh]
    exact congrFun (hq.trans hq''.symm) y
  refine eq_of_value_eq L Γ ?_
  rw [L.invariant_reversal W _ q' q Γ' Γ (hq.trans hq'.symm) (hΓ.trans hΓ'.symm),
    L.invariant_reversal W.reverse x q'' q' Γ'' Γ' (hq'.trans hq''.symm) (hΓ'.trans hΓ''.symm),
    L.invariant_map h x q'' q Γ'' Γ hc (by rw [hΓ, hΓ'']; rfl), Complex.conj_conj]

/-- Cutting along one curve after the other is cutting along both. -/
theorem gluing_gluing {W : BorderedField I G} (C : W.Cut) (C' : C.cut.Cut) (B : W.Cut)
    (g : C'.cut.Iso B.cut) (hg : B.glueMap ∘ g.map = C.glueMap ∘ C'.glueMap) (x : L.Line W) :
    L.map g (L.gluing C' (L.gluing C x)) = L.gluing B x := by
  -- a bundle map is injective on the fibres
  have hfib : ∀ {V V' : BorderedField I G} {ψ : V'.bundle.E → V.bundle.E},
      ψ ∈ PrincipalBundle.connectionMaps V.connection V'.connection → ∀ {p p' : V'.bundle.E},
        V'.bundle.proj p = V'.bundle.proj p' → ψ p = ψ p' → p = p' := fun {V V' ψ} hψ p p' h e => by
    obtain ⟨a, rfl⟩ := V'.bundle.exists_smul_eq h
    rw [hψ.2.1] at e
    rw [V.bundle.eq_one_of_smul_eq e.symm, op_one, one_smul]
  have hone : ∀ {V : BorderedField I G} {q : Section V} (Γ : q.Extension), Γ.1 = (fun _ => 1) →
      ∀ x, q (V.incl x) = V.boundarySection x := fun {V q} Γ h x => by
    rw [q.toFun_incl, ← show Γ.1 (V.incl x) = q.quotient x from congrFun Γ.2.2 x, h, op_one,
      one_smul]
  obtain ⟨f, hf, hfp, hfi, hfc, hfc'⟩ := FurtherNotions.exists_section_eq_curveSection_two C C'
  obtain ⟨q, Γ, rfl, hΓ⟩ := FurtherNotions.exists_section_boundary_one W hf hfp hfi
  -- the sections over the surface cut once
  obtain ⟨q₁, Γ₁, hq₁, hΓ₁⟩ := FurtherNotions.exists_section_over C.isCutAlong.2.2.2.2.2.1.1
    C.glueMap_mem C.proj_glueMap hf hfp fun x => by
      rw [← C.cut.proj_boundarySection, ← C.proj_glueMap]
      rcases C.glueMap_boundarySection (Set.mem_range_self x) with ⟨y, hy⟩ | ⟨y, hy⟩
      · rw [← hy, W.proj_boundarySection]
        exact hfi y
      · rw [← hy, C.proj_curveSection]
        exact hfc y
  -- and twice
  obtain ⟨q₂, Γ₂, hq₂, hΓ₂⟩ := FurtherNotions.exists_section_over C'.isCutAlong.2.2.2.2.2.1.1
    C'.glueMap_mem C'.proj_glueMap q₁.contMDiff_toFun q₁.proj_toFun fun x => by
      rw [← C'.cut.proj_boundarySection, ← C'.proj_glueMap]
      rcases C'.glueMap_boundarySection (Set.mem_range_self x) with ⟨y, hy⟩ | ⟨y, hy⟩
      · rw [← hy, C.cut.proj_boundarySection]
        exact hone Γ₁ hΓ₁ y
      · rw [← hy, C'.proj_curveSection]
        exact hfib C.glueMap_mem ((q₁.proj_toFun _).trans (C'.proj_curveSection y).symm)
          ((congrFun hq₁ _).symm.trans (hfc' y))
  have hB : ∀ y, B.glueMap (g.map (q₂ y)) = q (B.glue (g.base y)) := fun y => by
    have h1 : B.glueMap (g.map (q₂ y)) = q (C.glue (C'.glue y)) := (congrFun hg (q₂ y)).trans
      ((congrArg C.glueMap (congrFun hq₂ y).symm).trans (congrFun hq₁ _).symm)
    have h2 := congrArg W.bundle.proj h1
    rw [B.proj_glueMap, g.proj_map, q₂.proj_toFun, q.proj_toFun] at h2
    rw [h1, h2]
  obtain ⟨q₃, Γ₃, hq₃, hΓ₃⟩ := FurtherNotions.exists_section_over B.isCutAlong.2.2.2.2.2.1.1
    B.glueMap_mem B.proj_glueMap hf hfp fun x => by
      obtain ⟨_, ⟨x', rfl⟩, hx'⟩ := g.image_boundarySection.superset (Set.mem_range_self x)
      have h := hB (C'.cut.incl x')
      rw [hone Γ₂ hΓ₂, hx', ← C'.cut.proj_boundarySection, ← g.proj_map, hx',
        B.cut.proj_boundarySection] at h
      exact h.symm
  have hg₃ : q₃ ∘ g.base = g.map ∘ q₂ := funext fun y => hfib B.glueMap_mem
    ((q₃.proj_toFun _).trans ((g.proj_map _).trans (congrArg g.base (q₂.proj_toFun y))).symm)
    ((congrFun hq₃ _).symm.trans (hB y).symm)
  refine eq_of_value_eq L Γ₃ ?_
  rw [L.invariant_map g _ q₂ q₃ Γ₂ Γ₃ hg₃ (by rw [hΓ₂, hΓ₃]; rfl),
    L.invariant_gluing C' _ q₂ q₁ Γ₂ Γ₁ hq₂ (by rw [hΓ₂, hΓ₁]; rfl),
    L.invariant_gluing C x q₁ q Γ₁ Γ hq₁ (by rw [hΓ₁, hΓ]; rfl),
    L.invariant_gluing B x q₃ q Γ₃ Γ hq₃ (by rw [hΓ₃, hΓ]; rfl)]

section Unique

variable (L' : LineExtension D)

/-- Vectors of the lines of two extensions that are the same invariant section. -/
def IsSame {W : BorderedField I G} (x : L.Line W) (x' : L'.Line W) : Prop :=
  L'.invariant W x' = L.invariant W x

omit [T2Space G] [CompactSpace G] in
/-- **Uniqueness.** Two extensions have the same lines, by an isometry. -/
theorem existsUnique_isSame (W : BorderedField I G) :
    ∃! e : L.Line W ≃ₗᵢ[ℂ] L'.Line W, ∀ x, IsSame L L' x (e x) :=
  ⟨(L.invariant W).trans (L'.invariant W).symm, fun _ => (L'.invariant W).apply_symm_apply _,
    fun _ he => LinearIsometryEquiv.ext fun x => (L'.invariant W).injective
      ((he x).trans ((L'.invariant W).apply_symm_apply (L.invariant W x)).symm)⟩

variable {L L'}

/-- They have the same isometries of isomorphisms of fields and of gluing. -/
theorem IsSame.map {W : BorderedField I G} {x : L.Line W} {x' : L'.Line W} (h : IsSame L L' x x') :
    (∀ {V : BorderedField I G} (g : W.Iso V), IsSame L L' (L.map g x) (L'.map g x')) ∧
      ∀ C : W.Cut, IsSame L L' (L.gluing C x) (L'.gluing C x') := by
  obtain ⟨Φ, ⟨hΦ, hm, -, -, -, -, hg, -⟩, -⟩ := FurtherNotions.existsUnique_isometry_lineExtension L L'
  obtain rfl : x' = Φ W x := (L'.invariant W).injective (h.trans (hΦ W x).symm)
  exact ⟨fun g => by rw [← hm]; exact hΦ _ _, fun C => by rw [← hg]; exact hΦ _ _⟩

/-- They have the same reversal. -/
theorem IsSame.reversal {W : BorderedField I G} {x : L.Line W.reverse} {x' : L'.Line W.reverse}
    (h : IsSame L L' x x') : IsSame L L' (L.reversal W x) (L'.reversal W x') := by
  obtain ⟨Φ, ⟨hΦ, -, -, -, -, hr, -⟩, -⟩ := FurtherNotions.existsUnique_isometry_lineExtension L L'
  obtain rfl : x' = Φ W.reverse x := (L'.invariant _).injective (h.trans (hΦ _ x).symm)
  rw [← hr]
  exact hΦ _ _

/-- They have the same products. -/
theorem IsSame.product {W₁ W₂ W : BorderedField I G} (u : DisjointUnion W₁ W₂ W) {a : L.Line W₁}
    {a' : L'.Line W₁} {b : L.Line W₂} {b' : L'.Line W₂} (ha : IsSame L L' a a')
    (hb : IsSame L L' b b') : IsSame L L' (L.product u a b) (L'.product u a' b') := by
  obtain ⟨Φ, ⟨hΦ, -, -, -, hp, -⟩, -⟩ := FurtherNotions.existsUnique_isometry_lineExtension L L'
  obtain rfl : a' = Φ W₁ a := (L'.invariant _).injective (ha.trans (hΦ _ a).symm)
  obtain rfl : b' = Φ W₂ b := (L'.invariant _).injective (hb.trans (hΦ _ b).symm)
  rw [← hp]
  exact hΦ _ _

/-- They have the same values on the empty surface. -/
theorem IsSame.unit {W : BorderedField I G} [IsEmpty W.carrier] {x : L.Line W} {x' : L'.Line W}
    (h : IsSame L L' x x') : L'.unit W x' = L.unit W x := by
  obtain ⟨Φ, ⟨hΦ, -, -, hu, -⟩, -⟩ := FurtherNotions.existsUnique_isometry_lineExtension L L'
  obtain rfl : x' = Φ W x := (L'.invariant _).injective (h.trans (hΦ _ x).symm)
  exact hu W x

/-- They have the same changes of the trivialisation. -/
theorem IsSame.change (W : BorderedField I G) (η : W.bundle.connections I W.IQ W.isSmooth)
    (r r' : BoundarySection W) (δ : W.circles.carrier → G) (h : ∀ x, r.1 x = op (δ x) • r'.1 x)
    (κ) {x : L.Line (withData W η r)} {x' : L'.Line (withData W η r)} (hx : IsSame L L' x x') :
    IsSame L L' (L.change W η r r' δ h κ x) (L'.change W η r r' δ h κ x') := by
  obtain ⟨Φ, ⟨hΦ, -, -, -, -, -, -, hc⟩, -⟩ := FurtherNotions.existsUnique_isometry_lineExtension L L'
  obtain rfl : x' = Φ _ x := (L'.invariant _).injective (hx.trans (hΦ _ x).symm)
  rw [← hc]
  exact hΦ _ _

/-- They have the same identifications with the Chern–Simons lines of closed surfaces. -/
theorem IsSame.closed {S : SurfaceField I G} {x : L.Line S.toBordered} {x' : L'.Line S.toBordered}
    (h : IsSame L L' x x') : L'.closed S x' = L.closed S x := by
  obtain ⟨Φ, ⟨hΦ, -, hc, -⟩, -⟩ := FurtherNotions.existsUnique_isometry_lineExtension L L'
  obtain rfl : x' = Φ _ x := (L'.invariant _).injective (h.trans (hΦ _ x).symm)
  exact hc S x

end Unique

end SimplyConnected

end General

section FiniteGroup

open ChernSimons.FiniteLevel
open Manifold (FlatTorus)

attribute [local instance] FiniteLevel.charts FiniteLevel.lieGroup FiniteLevel.cyclicCharts
  FiniteLevel.isManifold_cyclic

/-- The bundle of four tori over the two-torus, a field of `(ℤ / 4)³`. -/
@[reducible] def slabField : SurfaceField (𝓡 0) Gauge where
  surface := { carrier := FlatTorus 2, orientation := FlatTorus.orientation 2 }
  EQ := EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 2)
  HQ := ModelProd (EuclideanSpace ℝ (Fin 0)) (EuclideanSpace ℝ (Fin 2))
  IQ := (𝓡 0).prod (𝓡 2)
  bundle := slab
  isSmooth := isSmooth_slab
  connection := LineSanity.slabForm
  isConnection := isConnection_slab

/-- In every extension the step acts on the line of the two-torus by `i`: a value. -/
theorem map_deck_eq (L : LineExtension FiniteLevel.data) :
    ∃ h : slabField.Iso slabField, h.map = deck ∧
      ∀ x, L.map h.toBordered x = Complex.I • x := by
  obtain ⟨Ψ, hΨ⟩ := LineSanity.exists_isPushforward_deck
  let h : slabField.Iso slabField :=
    ⟨Diffeomorph.refl (𝓡 2) (FlatTorus 2) ∞, hΨ.2.2.1, deck, hΨ.1, hΨ.2.1⟩
  obtain ⟨F, hF⟩ := LineSanity.isPushforward_deck Ψ hΨ
  exact ⟨h, rfl, map_eq_smul L h hΨ F LineSanity.squareSurface Complex.I hF⟩

/-- **A value, for a finite group.** At some level of `(ℤ / 4)³` a field on a closed surface has an
automorphism over the identity of the surface that acts by `i` in every extension. -/
theorem exists_automorphism_map_eq :
    ∃ (lam : AlgebraicTopology.singularCohomologyB ℤ
        (MilnorJoin.Base (Multiplicative (Fin 3 → ZMod 4))) ℤ 4)
      (D : UniversalData (𝓡 0) _ (MilnorJoin.proj (Multiplicative (Fin 3 → ZMod 4))) lam)
      (S : SurfaceField (𝓡 0) (Multiplicative (Fin 3 → ZMod 4))) (h : S.Iso S),
      (∀ x, h.base x = x) ∧ ∀ (L : LineExtension D) x, L.map h.toBordered x = Complex.I • x := by
  obtain ⟨Ψ, hΨ⟩ := LineSanity.exists_isPushforward_deck
  obtain ⟨F, hF⟩ := LineSanity.isPushforward_deck Ψ hΨ
  exact ⟨_, FiniteLevel.data, slabField,
    ⟨Diffeomorph.refl (𝓡 2) (FlatTorus 2) ∞, hΨ.2.2.1, deck, hΨ.1, hΨ.2.1⟩, fun _ => rfl,
    fun L => map_eq_smul L _ hΨ F LineSanity.squareSurface Complex.I hF⟩

/-- Lines with nothing but identities between them are no extension for this group: a
non-example. -/
theorem not_exists_map_eq_id :
    ¬ ∃ L : LineExtension FiniteLevel.data,
      ∀ (W : BorderedField (𝓡 0) Gauge) (h : W.Iso W) (x : L.Line W), L.map h x = x := by
  rintro ⟨L, hL⟩
  obtain ⟨h, -, hh⟩ := map_deck_eq L
  obtain ⟨x, hx⟩ := exists_norm_eq_one L slabField.toBordered
  have h0 : Complex.I • x = (1 : ℂ) • x := by rw [← hh x, hL _ h.toBordered x, one_smul]
  have h1 : (Complex.I - 1) • x = 0 := by rw [sub_smul, h0, sub_self]
  rcases smul_eq_zero.1 h1 with e | e
  · simpa using congrArg Complex.re e
  · simp [e] at hx

end FiniteGroup

section SUTwo

open UnitQuaternionLoop

attribute [local instance] Manifold.finrank_real_quaternion_fact
  Manifold.lieGroup_unitSphere_quaternion UnitQuaternionLoop.lieGroup_smooth
  UnitQuaternionLoop.isTopologicalGroup_unitQuat

/-- For the simply connected group `SU(2)` there are extensions at every level. -/
theorem exists_lineExtension_suTwo
    (lam : AlgebraicTopology.singularCohomologyB ℤ (MilnorJoin.Base UnitQuat) ℤ 4) :
    ∃ D : UniversalData (𝓡 3) UnitQuat (MilnorJoin.proj UnitQuat) lam,
      Nonempty (LineExtension D) := by
  obtain ⟨D⟩ := Universal.nonempty_universalData (𝓡 3)
    (MilnorJoinSanity.isUniversalPrincipalBundle_proj (G := UnitQuat)) lam
  exact ⟨D, D.nonempty_lineExtension⟩

end SUTwo

attribute [local instance] charts lieGroup

variable [MulAction Unit Unit]

/-- For the trivial group with the zero cochain a number in the one line is the same number in the
other. -/
theorem agrees_lineEquiv (S : SurfaceField (𝓡 0) Unit) (x : ℂ) :
    Agrees (lineEquiv S x) (invariantEquiv (data 0) S.toBordered x) :=
  fun _ Γ _ _ c _ _ => ComplementaryLemmas.TrivialLine.cochainPhase_mul_value S x Γ c

/-- The constant line of the trivial group: an example of an extension. -/
def trivialExtension : LineExtension (data 0) where
  Line _ := ℂ
  map _ := LinearIsometryEquiv.refl ℂ ℂ
  map_id _ _ _ := rfl
  map_comp _ _ _ _ _ := rfl
  finrank_eq_one _ := Module.finrank_self ℂ
  closed := lineEquiv
  norm_closed _ _ _ _ := rfl
  closed_map {S' S} h Ψ hΨ x := Subtype.ext (funext fun F => funext fun y => by
    obtain ⟨y', -, hy⟩ := y.exists_eq_push h.base h.preserves
    exact (hΨ.apply_eq h.mem_connectionMaps (lineEquiv S' x) F hy).symm)
  unit _ _ := LinearIsometryEquiv.refl ℂ ℂ
  unit_map _ _ := rfl
  product _ := LinearMap.mul ℂ ℂ
  norm_product _ a b := norm_mul a b
  product_map := by intros; rfl
  product_assoc _ _ _ _ _ _ _ a b c := mul_assoc a b c
  product_comm _ _ _ _ a b := mul_comm a b
  product_unit _ _ _ a b := mul_comm a b
  closed_product _ _ u e₁ e₂ := ComplementaryLemmas.SurfaceUnion.isUnionProduct_of_forall u e₁ e₂
    fun _ hμ a b => ComplementaryLemmas.TrivialLine.lineEquiv_mul hμ a b
  reversal _ := starₗᵢ ℂ
  reversal_map _ _ := rfl
  reversal_unit _ _ _ _ := rfl
  reversal_product _ _ _ _ a b := map_mul (starRingEnd ℂ) a b
  closed_reversal _ := ComplementaryLemmas.SurfaceUnion.exists_isReversal
    fun _ _ _ hΦ x => ComplementaryLemmas.TrivialLine.lineEquiv_conj hΦ x
  gluing _ := LinearIsometryEquiv.refl ℂ ℂ
  gluing_map := by intros; rfl
  gluing_unit _ _ _ := rfl
  gluing_product := by intros; rfl
  gluing_reversal _ _ := rfl
  invariant W := invariantEquiv (data 0) W
  invariant_map _ x q' q Γ' Γ _ _ :=
    (value_invariantEquiv _ _ x q Γ).trans (value_invariantEquiv _ _ x q' Γ').symm
  invariant_product _ a b q₁ q₂ q Γ₁ Γ₂ Γ _ _ _ _ := (value_invariantEquiv _ _ _ q Γ).trans
    (congrArg₂ (· * ·) (value_invariantEquiv _ _ a q₁ Γ₁) (value_invariantEquiv _ _ b q₂ Γ₂)).symm
  invariant_reversal _ x q' q Γ' Γ _ _ := (value_invariantEquiv _ _ _ q Γ).trans
    (congrArg conj (value_invariantEquiv _ _ x q' Γ')).symm
  invariant_gluing _ x q' q Γ' Γ _ _ :=
    (value_invariantEquiv _ _ x q' Γ').trans (value_invariantEquiv _ _ x q Γ).symm
  invariant_closed S x := agrees_lineEquiv S x
  change _ _ _ _ δ _ := change (data 0) δ
  norm_change _ _ _ _ _ _ := norm_change
  invariant_change _ _ _ _ _ _ κ x q q' _ := isProduct_change κ x q q'
  change_change _ _ _ _ _ _ _ _ _ _ _ _ _ _ x h := change_change h x
  smooth _ _ _ _ _ η r _ :=
    ⟨fun _ => 1, fun _ => norm_one, isSmoothFamily_invariantEquiv _ _ η r 1⟩

/-- Extensions exist for the trivial group. -/
theorem nonempty_lineExtension : Nonempty (LineExtension (data 0)) :=
  ⟨trivialExtension⟩

/-- They exist where the group is trivial and the invariant form and the cochain are zero. -/
theorem exists_lineExtension_zero :
    ∃ D : UniversalData (𝓡 0) Unit (id : Unit → Unit) 0,
      D.form = 0 ∧ D.cochain = 0 ∧ Nonempty (LineExtension D) :=
  ⟨data 0, rfl, AddMonoidHom.ext fun C => by simp [edgeCochain_eq], nonempty_lineExtension⟩

/-- For the trivial group they exist for every edge cochain, where the values at different
classifying maps differ. -/
theorem nonempty_lineExtension_edge (a : ℝ) : Nonempty (LineExtension (data a)) :=
  (data a).nonempty_lineExtension

/-- Reversal followed by a rotation is no reversal of an extension: a non-example. -/
theorem not_exists_rotated_reversal :
    ¬ ∃ L : LineExtension (data 0), ∀ (W : BorderedField (𝓡 0) Unit) [IsEmpty W.carrier]
      [IsEmpty W.reverse.carrier] (x : L.Line W.reverse),
      L.unit W (L.reversal W x) = Complex.I * conj (L.unit W.reverse x) := by
  rintro ⟨L, hL⟩
  let W : BorderedField (𝓡 0) Unit := emptySurfaceField.toBordered
  have : IsEmpty W.carrier := inferInstanceAs (IsEmpty Empty)
  have : IsEmpty W.reverse.carrier := inferInstanceAs (IsEmpty Empty)
  have h := hL W ((L.unit W.reverse).symm 1)
  rw [reversal_symm_one L W, LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.apply_symm_apply, map_one, mul_one] at h
  simpa using congrArg Complex.re h

/-- The constant line read at twice its value is no extension: a second non-example. -/
theorem not_exists_doubled_closed :
    ¬ ∃ L : LineExtension (data 0), ∀ (S : SurfaceField (𝓡 0) Unit) x F y,
      ‖(L.closed S x).1 F y‖ = 2 * ‖x‖ := by
  rintro ⟨L, hL⟩
  let S : SurfaceField (𝓡 0) Unit := emptySurfaceField
  obtain ⟨x, hx⟩ := exists_norm_eq_one L S.toBordered
  obtain ⟨F⟩ := ((data 0).connectionMaps_nonempty S.isConnection).to_subtype
  obtain ⟨y⟩ := Manifold.SmoothFundamentalCycle.nonempty_surface S.surface.orientation
  have h := (L.norm_closed S x F y).symm.trans (hL S x F y)
  rw [hx] at h
  norm_num at h

end

end ChernSimons.LineExtensionSanity
