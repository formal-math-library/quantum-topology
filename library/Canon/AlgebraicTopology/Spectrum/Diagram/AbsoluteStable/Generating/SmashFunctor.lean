import Canon.AlgebraicTopology.Spectrum.Diagram.AbsoluteStable.Generating.FiniteCWSmash
import Mathlib.Topology.TietzeExtension
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Analysis.InnerProductSpace.PiL2

open CategoryTheory Set Topology PointedTop

noncomputable section

universe u

local macro "WT" : term =>
  `(InducedCategory (FiniteCW.{0} ⥤ PointedTop.{0})
    (ContinuousFunctorOn.toFunctor (P := IsFiniteCW)))

namespace PointedTop

/-- A based space admitting a finite CW structure in which the basepoint is a `0`-cell (and which
is Hausdorff). MMSS's `W` asks only for a finite CW structure; the `0`-cell clause is added
here so that the smash of two such spaces is again one (`FiniteCWBased.isFiniteCWBased_smash`).
Every object of MMSS's `W` has this clause, for another CW structure on the same space (by
subdividing a cell at the basepoint): for a basepoint in the `1`-skeleton by the re-centring
(`PointedTop.isFiniteCWBased_of_dim_le_one`, `isFiniteCWBased_of_mem_openCell_le_one`), and in
general by the slit of a cell (`PointedTop.isFiniteCWBased_eq_isFiniteCW`), both proved in later
files; so the clause does not narrow `W`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (p. 13),
where the category `W` of based finite CW complexes is used.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def IsFiniteCWBased : ObjectProperty PointedTop.{u} := fun A =>
  T2Space A ∧ ∃ _ : CWComplex (univ : Set A), RelCWComplex.Finite (univ : Set A) ∧
    ∃ i : RelCWComplex.cell (univ : Set A) 0, RelCWComplex.map 0 i 0 = A.base

/-- A based finite CW complex with a `0`-cell basepoint lies in `W`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem isFiniteCWBased_le : IsFiniteCWBased.{u} ≤ IsFiniteCW.{u} :=
  fun _ ⟨h2, C, hC, _⟩ => ⟨h2, C, hC⟩

/-- The full subcategory `W₀ ⊆ W` of based finite CW complexes whose basepoint is a `0`-cell.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (p. 13),
where the category `W` of based finite CW complexes is used.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
abbrev FiniteCWBased := IsFiniteCWBased.{u}.FullSubcategory

end PointedTop

namespace FiniteCWBased

/-- The inclusion `W₀ ⥤ W` (full and faithful).

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def toFiniteCW : FiniteCWBased.{u} ⥤ FiniteCW.{u} := ObjectProperty.ιOfLE isFiniteCWBased_le

/-- The inclusion `W₀ ⥤ W` is full: `W₀` is a full subcategory.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13: ⸢full subcategory⸣).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
instance full_toFiniteCW : toFiniteCW.{u}.Full := ObjectProperty.full_ιOfLE _

/-- The inclusion `W₀ ⥤ W` is faithful.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
instance faithful_toFiniteCW : toFiniteCW.{u}.Faithful := ObjectProperty.faithful_ιOfLE _

instance _root_.ComplementaryLemmas.compactSpace_finiteCWBased (B : FiniteCWBased.{u}) :
    CompactSpace B.obj :=
  ComplementaryLemmas.compactSpace_finiteCW (toFiniteCW.obj B)

instance _root_.ComplementaryLemmas.t2Space_finiteCWBased (B : FiniteCWBased.{u}) : T2Space B.obj :=
  B.property.1

/-- `W₀` is closed under smash products: for `A`, `B` in `W₀`, `A ∧ B` (the library's
`smashProduct`, with the quotient topology of `Top`) is Hausdorff with a finite CW structure
whose basepoint is a `0`-cell.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (p. 13),
which uses that `W` is closed under smash products.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem isFiniteCWBased_smash (A B : FiniteCWBased.{0}) :
    IsFiniteCWBased (A.obj.smashProduct B.obj) := by
  obtain ⟨h, C, hC, i, hi⟩ :=
    isFiniteCW_smash_of_base_cell (toFiniteCW.obj A) (toFiniteCW.obj B) A.property.2 B.property.2
  exact ⟨h.1, C, hC, i, hi⟩

/-- The smash `A ∧ B` of two objects of `W₀`, as an object of `W₀`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (p. 13),
on smash products in `W`, and §17, unnumbered (p. 49), where smashing with a fixed space of `W`
is used.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def smashW (A B : FiniteCWBased.{0}) : FiniteCWBased.{0} :=
  ⟨A.obj.smashProduct B.obj, isFiniteCWBased_smash A B⟩

/-- The functor `− ∧ B : W₀ ⥤ W₀`, `A ↦ A ∧ B`, `g ↦ g ∧ id` (the standing `smashMap`).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §17, unnumbered
(p. 49), where smashing with a fixed space `B` is used.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def smashRight (B : FiniteCWBased.{0}) : FiniteCWBased.{0} ⥤ FiniteCWBased.{0} where
  obj A := smashW A B
  map g := ObjectProperty.homMk (PointedTop.smashMap g.hom (𝟙 B.obj))
  map_id _ := InducedCategory.hom_ext (Subtype.ext (ContinuousMap.ext (Quot.ind fun _ => rfl)))
  map_comp _ _ :=
    InducedCategory.hom_ext (Subtype.ext (ContinuousMap.ext (Quot.ind fun _ => rfl)))

/-- `− ∧ B` is reduced: it sends the zero map `A → A'` to the zero map `A ∧ B → A' ∧ B`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §17, unnumbered
(printed p. 49, pdf p. 49).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem smashRight_map_const (B A A' : FiniteCWBased.{0}) :
    (smashRight B).map (ObjectProperty.homMk (const A.obj A'.obj)) =
      ObjectProperty.homMk (const (smashW A B).obj (smashW A' B).obj) :=
  InducedCategory.hom_ext (Subtype.ext (ContinuousMap.ext (Quot.ind fun z => by
    show SmashProduct.mk _ _ A'.obj.base z.2 = SmashProduct.base A'.obj.base B.obj.base
    exact Quot.sound ⟨Or.inl rfl, Or.inl rfl⟩)))

/-- The pairing `A × B → A ∧ B`, `(a, b) ↦ a ∧ b`, of two based spaces: MMSS's smash, along
which `σ : X(A) ∧ B → X(A ∧ B)` is formed.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §17, unnumbered
(p. 49), where the map `σ` is formed from this pairing.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def smashPairing (A B : PointedTop.{u}) : Pairing A B (A.smashProduct B) where
  toFun a b := SmashProduct.mk A.base B.base a b
  continuous_toFun := continuous_quot_mk
  base_left _ := Quot.sound ⟨Or.inl rfl, Or.inl rfl⟩
  base_right _ := Quot.sound ⟨Or.inr rfl, Or.inl rfl⟩

/-- The smash pairings are natural in `A` along `− ∧ B`: `(g ∧ id)(a ∧ b) = g(a) ∧ b`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §17, unnumbered
(printed p. 49, pdf p. 49).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem smashPairing_natural (B : FiniteCWBased.{0}) {A A' : FiniteCWBased.{0}} (g : A ⟶ A')
    (a : A.obj) (b : B.obj) :
    ((smashRight B).map g).hom.1 ((smashPairing A.obj B.obj).toFun a b) =
      (smashPairing A'.obj B.obj).toFun (g.hom.1 a) b :=
  rfl

/-- MMSS's map `X ∧ B → X(− ∧ B)` with `B` fixed, on `W₀`: at each `A`, the pairing
`σ : X(A) ∧ B → X(A ∧ B)`, `x ∧ b ↦ X(a ↦ a ∧ b)(x)`, natural in `A`. These are maps of the
underlying functors `W₀ ⥤ T` of `X ∧ B` and `X(− ∧ B)` (restricted along `W₀ ⊆ W`); the joint
continuity of evaluation on `X ∧ B` is not claimed.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §17, unnumbered
(p. 49), where this natural map `X ∧ B → X(− ∧ B)` is introduced.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def smashBasedToShiftBased (X : WT) (B : FiniteCWBased.{0}) :
    toFiniteCW ⋙ WSpace.smashBased X B.obj ⟶ smashRight B ⋙ toFiniteCW ⋙ X.toFunctor where
  app A := WSpace.smashBasedAssembly X (A := toFiniteCW.obj A)
    (M := toFiniteCW.obj (smashW A B)) (smashPairing A.obj B.obj)
  naturality A A' g := Subtype.ext (ContinuousMap.ext (Quot.ind fun z => by
    have e : toFiniteCW.map g ≫
          (ObjectProperty.homMk ((smashPairing A'.obj B.obj).slice z.2) :
            toFiniteCW.obj A' ⟶ toFiniteCW.obj (smashW A' B)) =
        (ObjectProperty.homMk ((smashPairing A.obj B.obj).slice z.2) :
            toFiniteCW.obj A ⟶ toFiniteCW.obj (smashW A B)) ≫
          toFiniteCW.map ((smashRight B).map g) :=
      InducedCategory.hom_ext (Subtype.ext (ContinuousMap.ext fun _ => rfl))
    have h1 := congrArg (fun f => f.1 z.1) (X.map_comp (toFiniteCW.map g)
      (ObjectProperty.homMk ((smashPairing A'.obj B.obj).slice z.2) :
        toFiniteCW.obj A' ⟶ toFiniteCW.obj (smashW A' B)))
    have h2 := congrArg (fun f => f.1 z.1) (X.map_comp
      (ObjectProperty.homMk ((smashPairing A.obj B.obj).slice z.2) :
        toFiniteCW.obj A ⟶ toFiniteCW.obj (smashW A B))
      (toFiniteCW.map ((smashRight B).map g)))
    rw [e] at h1
    exact h1.symm.trans h2))

/-- The map `X ∧ B → X(− ∧ B)` on a point `x ∧ b`: `X(a ↦ a ∧ b)(x)`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §17, unnumbered
(printed p. 49, pdf p. 49).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem smashBasedToShiftBased_apply (X : WT) (B A : FiniteCWBased.{0})
    (x : X.obj (toFiniteCW.obj A)) (b : B.obj) :
    ((smashBasedToShiftBased X B).app A).1 (SmashProduct.mk _ _ x b) =
      (X.map (ObjectProperty.homMk ((smashPairing A.obj B.obj).slice b) :
        toFiniteCW.obj A ⟶ toFiniteCW.obj (smashW A B))).1 x :=
  rfl

end FiniteCWBased

namespace UnboundedOnFamily

variable {M : Type*} [TopologicalSpace M]

/-- In a `T₁` space, any set of points of a locally finite family of singletons is closed.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered
(p. 7; a closedness step in the obstruction in `Top`).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem isClosed_of_subset_range [T1Space M] {a : ℕ × ℕ → M}
    (hlf : LocallyFinite fun p => ({a p} : Set M)) (s : Set M) (hs : s ⊆ range a) :
    IsClosed s := by
  have e : s = ⋃ p : a ⁻¹' s, ({a p.1} : Set M) := by
    ext x
    simp only [mem_iUnion, mem_singleton_iff]
    constructor
    · intro hx
      obtain ⟨p, rfl⟩ := hs hx
      exact ⟨⟨p, hx⟩, rfl⟩
    · rintro ⟨p, rfl⟩
      exact p.2
  rw [e]
  exact (hlf.comp_injective Subtype.val_injective).isClosed_iUnion fun _ => isClosed_singleton

/-- A normal `T₁` space carrying an injective, locally finite double sequence `a (k, j)` of
points has a continuous real function, zero at a given point, unbounded along each row
`j ↦ a (k, j)` (Tietze's extension of `a (k, j) ↦ j`).

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered
(p. 7; the unbounded function used in the obstruction in `Top`).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem exists_continuous_unbounded [NormalSpace M] [T1Space M] (m₀ : M) (a : ℕ × ℕ → M)
    (hlf : LocallyFinite fun p => ({a p} : Set M)) (hinj : Function.Injective a) :
    ∃ g : M → ℝ, Continuous g ∧ g m₀ = 0 ∧ ∀ (k : ℕ) (c : ℝ), ∃ j : ℕ, c ≤ g (a (k, j)) := by
  classical
  have hD : IsClosed (range a) := isClosed_of_subset_range hlf _ subset_rfl
  let f : range a → ℝ := fun x => ((Function.invFun a x.1).2 : ℝ)
  have hf : Continuous f := by
    rw [continuous_iff_isClosed]
    intro C _
    have h1 : IsClosed (((↑) : range a → M) '' (f ⁻¹' C)) :=
      isClosed_of_subset_range hlf _ (by rintro _ ⟨x, -, rfl⟩; exact x.2)
    have h2 := h1.preimage (continuous_subtype_val (p := (· ∈ range a)))
    rwa [Set.preimage_image_eq _ Subtype.val_injective] at h2
  obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq hD ⟨f, hf⟩
  refine ⟨fun x => G x - G m₀, G.continuous.sub continuous_const, sub_self _, fun k c => ?_⟩
  obtain ⟨j, hj⟩ := exists_nat_ge (c + G m₀)
  refine ⟨j, ?_⟩
  have h := DFunLike.congr_fun hG ⟨a (k, j), ⟨(k, j), rfl⟩⟩
  rw [ContinuousMap.restrict_apply] at h
  have hGa : G (a (k, j)) = j := by
    rw [h]
    show ((Function.invFun a (a (k, j))).2 : ℝ) = j
    rw [Function.leftInverse_invFun hinj (k, j)]
  show c ≤ G (a (k, j)) - G m₀
  rw [hGa]
  linarith

/-- The hom spaces `W(A, A')` of `W` (based maps, compact-open topology) are normal: metrizable,
as subspaces of `C(A, A')` with `A` compact and `A'` metrizable. So
`exists_continuous_unbounded` applies to them (the obstruction's analytic input).

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered
(p. 7; the topology on the hom spaces of `W`).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem normalSpace_hom (A A' : FiniteCW.{0}) : NormalSpace (A.obj ⟶ A'.obj) := by
  have := WSpace.KWSpace.metrizableSpace_finiteCW A'
  have := (WSpace.KWSpace.compact_secondCountable_finiteCW A).1
  have : TopologicalSpace.MetrizableSpace (A.obj ⟶ A'.obj) :=
    Topology.IsEmbedding.subtypeVal.metrizableSpace
  let := TopologicalSpace.metrizableSpaceMetric (A.obj ⟶ A'.obj)
  infer_instance

/-- The hom spaces `W(A, A')` of `W` are Hausdorff (metrizable, as in `normalSpace_hom`).

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
p. 7, pdf p. 7).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem t2Space_hom (A A' : FiniteCW.{0}) : T2Space (A.obj ⟶ A'.obj) := by
  have := WSpace.KWSpace.metrizableSpace_finiteCW A'
  have := (WSpace.KWSpace.compact_secondCountable_finiteCW A).1
  have : TopologicalSpace.MetrizableSpace (A.obj ⟶ A'.obj) :=
    Topology.IsEmbedding.subtypeVal.metrizableSpace
  let := TopologicalSpace.metrizableSpaceMetric (A.obj ⟶ A'.obj)
  infer_instance

end UnboundedOnFamily

namespace CircleFamily

open Complex

/-- The wiggle `z ↦ z · exp(i ε Im(zᵐ))` of the unit circle `U ⊆ ℂ`: it fixes `1` and moves each
point by at most `|ε|` (`dist_wiggle_id`); for large `m` it oscillates fast.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered
(p. 7; a construction used in the obstruction in `Top`).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def wiggle (ε : ℝ) (m : ℕ) : C(Circle, Circle) :=
  ⟨fun z => z * Circle.exp (ε * ((z : ℂ) ^ m).im), by fun_prop⟩

/-- The power map `z ↦ zᵏ` of the unit circle (a loop of degree `k`).

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
p. 7, pdf p. 7; the obstruction in `Top`).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def power (k : ℕ) : C(Circle, Circle) := ⟨fun z => z ^ k, continuous_pow k⟩

/-- `|exp(it) − 1| ≤ |t|`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
p. 7, pdf p. 7; the obstruction in `Top`).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem norm_exp_sub_one_le (t : ℝ) : ‖(Circle.exp t : ℂ) - 1‖ ≤ |t| := by
  rw [Circle.coe_exp, mul_comm]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- The distance of the unit circle is that of `ℂ`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
p. 7, pdf p. 7; the obstruction in `Top`).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem dist_circle (z w : Circle) : dist z w = ‖(z : ℂ) - w‖ := by
  rw [← dist_eq_norm]
  rfl

/-- Turning `z` by `exp(it)` moves it by `|exp(it) − 1|`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
p. 7, pdf p. 7; the obstruction in `Top`).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem dist_mul_exp (z : Circle) (t : ℝ) :
    dist (z * Circle.exp t) z = ‖(Circle.exp t : ℂ) - 1‖ := by
  rw [dist_circle, Circle.coe_mul, ← mul_sub_one, norm_mul, Circle.norm_coe, one_mul]

/-- The wiggle lies within `|ε|` of the identity, for the uniform distance.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
p. 7, pdf p. 7; the obstruction in `Top`).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem dist_wiggle_id (ε : ℝ) (m : ℕ) : dist (wiggle ε m) (ContinuousMap.id Circle) ≤ |ε| := by
  rw [ContinuousMap.dist_le (abs_nonneg ε)]
  intro z
  show dist (z * Circle.exp (ε * ((z : ℂ) ^ m).im)) z ≤ |ε|
  rw [dist_mul_exp]
  refine (norm_exp_sub_one_le _).trans ?_
  rw [abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg ε) ?_
  refine (abs_im_le_norm _).trans ?_
  rw [norm_pow, Circle.norm_coe, one_pow]

/-- `exp(it)ⁿ = exp(int)` on the unit circle.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
p. 7, pdf p. 7; the obstruction in `Top`).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem exp_pow (t : ℝ) (n : ℕ) : Circle.exp t ^ n = Circle.exp (n * t) := by
  rw [← Circle.exp_nsmul, nsmul_eq_mul]

/-- `exp(iπ) = −1` on the unit circle.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
p. 7, pdf p. 7; the obstruction in `Top`).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem exp_pi : Circle.exp Real.pi = -1 := by
  ext
  rw [Circle.coe_exp, Complex.exp_pi_mul_I]
  rfl

/-- Power maps of different degrees are `2` apart (at a point where `z^(k' − k) = −1`).

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
p. 7, pdf p. 7; the obstruction in `Top`).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem dist_power (k k' : ℕ) (h : k < k') : 2 ≤ dist (power k) (power k') := by
  set w := Circle.exp (Real.pi / (k' - k : ℕ))
  have hd : (0 : ℝ) < ((k' - k : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt h
  have hw : w ^ (k' - k) = -1 := by
    rw [exp_pow, mul_div_cancel₀ _ hd.ne', exp_pi]
  refine le_trans ?_ (ContinuousMap.dist_apply_le_dist w)
  show 2 ≤ dist (w ^ k) (w ^ k')
  have e : w ^ k' = w ^ k * -1 := by rw [← hw, ← pow_add, Nat.add_sub_cancel' h.le]
  rw [e, dist_comm, dist_circle, Circle.coe_mul, ← mul_sub_one, norm_mul,
    Circle.norm_coe, one_mul]
  show (2 : ℝ) ≤ ‖((-1 : Circle) : ℂ) - 1‖
  norm_num

/-- `Im(exp(it)ⁿ) = sin(nt)`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
p. 7, pdf p. 7; the obstruction in `Top`).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem im_exp_pow (t : ℝ) (n : ℕ) : (((Circle.exp t : ℂ)) ^ n).im = Real.sin (n * t) := by
  rw [← Circle.coe_pow, exp_pow, Circle.coe_exp, exp_ofReal_mul_I_im]

/-- `exp(it) ≠ 1` for `0 < t < 2π`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
p. 7, pdf p. 7; the obstruction in `Top`).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem exp_ne_one {t : ℝ} (h0 : 0 < t) (h1 : t < 2 * Real.pi) : Circle.exp t ≠ 1 := by
  intro h
  have h' : cexp (t * I) = 1 := by rw [← Circle.coe_exp, h, Circle.coe_one]
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h'
  have ht : t = n * (2 * Real.pi) := by
    have := congrArg Complex.im hn
    simpa using this
  have hn0 : (0 : ℝ) < n := by
    by_contra hc
    nlinarith [Real.pi_pos, not_lt.1 hc]
  have hn1 : (n : ℝ) < 1 := by
    by_contra hc
    nlinarith [Real.pi_pos, not_lt.1 hc]
  have a0 : (0 : ℤ) < n := by exact_mod_cast hn0
  have a1 : n < 1 := by exact_mod_cast hn1
  omega

/-- The size `1 / (k + 2)` of the wiggles in row `k`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
p. 7, pdf p. 7; the obstruction in `Top`).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def eps (k : ℕ) : ℝ := 1 / (k + 2)

/-- The wiggle size is positive.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
p. 7, pdf p. 7; the obstruction in `Top`).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem eps_pos (k : ℕ) : 0 < eps k := by
  unfold eps
  positivity

/-- The wiggle size is at most `1 / 2`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
p. 7, pdf p. 7; the obstruction in `Top`).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem eps_le_half (k : ℕ) : eps k ≤ 1 / 2 := by
  unfold eps
  gcongr
  linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

/-- The separation `|exp(i/(k + 2)) − 1|` of the points of row `k`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
p. 7, pdf p. 7; the obstruction in `Top`).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def sep (k : ℕ) : ℝ := ‖(Circle.exp (eps k) : ℂ) - 1‖

/-- The row separation is positive.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
p. 7, pdf p. 7; the obstruction in `Top`).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem sep_pos (k : ℕ) : 0 < sep k := by
  unfold sep
  rw [norm_pos_iff, sub_ne_zero]
  intro h
  refine exp_ne_one (eps_pos k) ?_ (Circle.coe_inj.1 (h.trans Circle.coe_one.symm))
  linarith [eps_le_half k, Real.two_le_pi]

/-- The family `a(k, j) = n_{k, j} ∘ x_k` of based loops of the unit circle: `x_k = z^(k + 1)`,
`n_{k, j}` the wiggle of size `1 / (k + 2)` and frequency `2ʲ`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
p. 7, pdf p. 7; the obstruction in `Top`).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def fam (p : ℕ × ℕ) : C(Circle, Circle) := (wiggle (eps p.1) (2 ^ p.2)).comp (power (p.1 + 1))

/-- Precomposition does not increase the uniform distance.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
p. 7, pdf p. 7; the obstruction in `Top`).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem dist_comp_le (f g x : C(Circle, Circle)) : dist (f.comp x) (g.comp x) ≤ dist f g := by
  rw [ContinuousMap.dist_le dist_nonneg]
  intro z
  exact ContinuousMap.dist_apply_le_dist (x z)

/-- Each loop of row `k` lies within `1 / 2` of `x_k`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
p. 7, pdf p. 7; the obstruction in `Top`).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem dist_fam_power (p : ℕ × ℕ) : dist (fam p) (power (p.1 + 1)) ≤ 1 / 2 := by
  refine (dist_comp_le _ (ContinuousMap.id Circle) _).trans ?_
  refine (dist_wiggle_id _ _).trans ?_
  rw [abs_of_pos (eps_pos _)]
  exact eps_le_half _

/-- Loops of different rows are at least `1` apart.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
p. 7, pdf p. 7; the obstruction in `Top`).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem dist_fam_of_ne {p q : ℕ × ℕ} (h : p.1 ≠ q.1) : 1 ≤ dist (fam p) (fam q) := by
  have h2 : 2 ≤ dist (power (p.1 + 1)) (power (q.1 + 1)) := by
    rcases lt_or_gt_of_ne h with h | h
    · exact dist_power _ _ (by omega)
    · rw [dist_comm]
      exact dist_power _ _ (by omega)
  have := dist_triangle4 (power (p.1 + 1)) (fam p) (fam q) (power (q.1 + 1))
  linarith [dist_fam_power p, dist_fam_power q, dist_comm (power (p.1 + 1)) (fam p)]

/-- Loops of one row `k` are at least `sep k` apart (at a point `w` with `w^(k + 1)` a
`2^(j + 2)`-th root of unity, where one wiggle turns by `1 / (k + 2)` and the other not at all).

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
p. 7, pdf p. 7; the obstruction in `Top`).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem dist_fam_row {k j j' : ℕ} (h : j < j') : sep k ≤ dist (fam (k, j)) (fam (k, j')) := by
  set θ : ℝ := Real.pi / (2 * 2 ^ j * (k + 1))
  set w := Circle.exp θ
  have hu : w ^ (k + 1) = Circle.exp (Real.pi / (2 * 2 ^ j)) := by
    rw [exp_pow]
    congr 1
    simp only [θ]
    push_cast
    field_simp
  refine le_trans ?_ (ContinuousMap.dist_apply_le_dist w)
  show sep k ≤ dist (w ^ (k + 1) * Circle.exp (eps k * (((w ^ (k + 1) : Circle) : ℂ) ^ 2 ^ j).im))
    (w ^ (k + 1) * Circle.exp (eps k * (((w ^ (k + 1) : Circle) : ℂ) ^ 2 ^ j').im))
  rw [hu, im_exp_pow, im_exp_pow]
  have e1 : ((2 ^ j : ℕ) : ℝ) * (Real.pi / (2 * 2 ^ j)) = Real.pi / 2 := by
    push_cast
    field_simp
  have e2 : ((2 ^ j' : ℕ) : ℝ) * (Real.pi / (2 * 2 ^ j)) =
      ((2 ^ (j' - j - 1) : ℕ) : ℝ) * Real.pi := by
    have hj : j' = j + 1 + (j' - j - 1) := by omega
    rw [hj]
    push_cast
    rw [show j + 1 + (j' - j - 1) - j - 1 = j' - j - 1 by omega, pow_add, pow_add]
    field_simp
  rw [e1, e2, Real.sin_pi_div_two, Real.sin_nat_mul_pi, mul_one, mul_zero, Circle.exp_zero,
    mul_one, dist_mul_exp]
  rfl

/-- The family is injective.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
p. 7, pdf p. 7; the obstruction in `Top`).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem fam_injective : Function.Injective fam := by
  intro p q h
  by_cases h1 : p.1 = q.1
  · by_contra hne
    have h2 : p.2 ≠ q.2 := fun h2 => hne (Prod.ext h1 h2)
    obtain ⟨k, j⟩ := p
    obtain ⟨k', j'⟩ := q
    simp only at h1 h2
    subst h1
    rcases lt_or_gt_of_ne h2 with h3 | h3
    · have := dist_fam_row (k := k) h3
      rw [h, dist_self] at this
      exact (sep_pos k).not_ge this
    · have := dist_fam_row (k := k) h3
      rw [h, dist_self] at this
      exact (sep_pos k).not_ge this
  · have := dist_fam_of_ne h1
    rw [h, dist_self] at this
    norm_num at this

/-- The family is locally finite in `C(U, U)` (uniform distance): a ball of radius
`min (1/2) (sep k / 2)` about any map meets at most one of its points.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
p. 7, pdf p. 7; the obstruction in `Top`).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem fam_locallyFinite : LocallyFinite fun p => ({fam p} : Set C(Circle, Circle)) := by
  intro L
  by_cases hL : ∃ p, dist (fam p) L < 1 / 2
  · obtain ⟨p, hp⟩ := hL
    refine ⟨Metric.ball L (min (1 / 2) (sep p.1 / 2)),
      Metric.ball_mem_nhds _ (lt_min (by norm_num) (half_pos (sep_pos _))), ?_⟩
    refine Set.Subsingleton.finite ?_
    have key : ∀ q, ({fam q} ∩ Metric.ball L (min (1 / 2) (sep p.1 / 2))).Nonempty →
        q.1 = p.1 ∧ dist (fam q) L < sep p.1 / 2 := by
      rintro q ⟨_, rfl, hq⟩
      rw [Metric.mem_ball] at hq
      refine ⟨?_, hq.trans_le (min_le_right _ _)⟩
      by_contra hne
      have := dist_fam_of_ne hne
      have := dist_triangle_right (fam q) (fam p) L
      linarith [min_le_left (1 / 2 : ℝ) (sep p.1 / 2)]
    intro q hq q' hq'
    obtain ⟨hq1, hq2⟩ := key q hq
    obtain ⟨hq1', hq2'⟩ := key q' hq'
    have hd : dist (fam q) (fam q') < sep p.1 := by
      have := dist_triangle_right (fam q) (fam q') L
      linarith
    obtain ⟨k, j⟩ := q
    obtain ⟨k', j'⟩ := q'
    simp only at hq1 hq1'
    subst hq1 hq1'
    by_contra hne
    have h2 : j ≠ j' := fun h2 => hne (by rw [h2])
    rcases lt_or_gt_of_ne h2 with h3 | h3
    · exact (dist_fam_row (k := p.1) h3).not_gt hd
    · rw [dist_comm] at hd
      exact (dist_fam_row (k := p.1) h3).not_gt hd
  · refine ⟨Metric.ball L (1 / 2), Metric.ball_mem_nhds _ (by norm_num), ?_⟩
    refine Set.finite_empty.subset ?_
    rintro q ⟨_, rfl, hq⟩
    rw [Metric.mem_ball] at hq
    exact hL ⟨q, hq⟩

/-- The wiggles fix `1`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
p. 7, pdf p. 7; the obstruction in `Top`).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem wiggle_one (ε : ℝ) (m : ℕ) : wiggle ε m 1 = 1 := by
  show 1 * Circle.exp (ε * (((1 : Circle) : ℂ) ^ m).im) = 1
  rw [Circle.coe_one, one_pow, Complex.one_im, mul_zero, Circle.exp_zero, one_mul]

/-- The power maps fix `1`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
p. 7, pdf p. 7; the obstruction in `Top`).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem power_one (k : ℕ) : power k 1 = 1 := one_pow k

/-- The loops of the family fix `1`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
p. 7, pdf p. 7; the obstruction in `Top`).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem fam_one (p : ℕ × ℕ) : fam p 1 = 1 := by
  show wiggle (eps p.1) (2 ^ p.2) (power (p.1 + 1) 1) = 1
  rw [power_one, wiggle_one]

section Transfer

variable {X : Type*} [TopologicalSpace X] (H : X ≃ₜ Circle) (x₀ : X)

/-- A self-map of the unit circle carried to `X` along a homeomorphism `H : X ≃ U`:
`H⁻¹ ∘ f ∘ H`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
p. 7, pdf p. 7; the obstruction in `Top`).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def pull (f : C(Circle, Circle)) : C(X, X) := (H.arrowCongr H).symm f

/-- `pull`, pointwise.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
p. 7, pdf p. 7; the obstruction in `Top`).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem pull_apply (f : C(Circle, Circle)) (x : X) : pull H f x = H.symm (f (H x)) := rfl

/-- `pull` preserves composition.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
p. 7, pdf p. 7; the obstruction in `Top`).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem pull_comp (f g : C(Circle, Circle)) :
    pull H (f.comp g) = (pull H f).comp (pull H g) := by
  ext x
  simp only [pull_apply, ContinuousMap.comp_apply, Homeomorph.apply_symm_apply]

/-- `pull` of a map fixing `1` fixes the point `x₀` over `1`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
p. 7, pdf p. 7; the obstruction in `Top`).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem pull_based (hx₀ : H x₀ = 1) (f : C(Circle, Circle)) (hf : f 1 = 1) :
    pull H f x₀ = x₀ := by
  rw [pull_apply, hx₀, hf, ← hx₀, Homeomorph.symm_apply_apply]

/-- For a based space `(X, x₀)` homeomorphic to the unit circle based at `1`: an injective,
locally finite double sequence `a (k, j)` of based self-maps of `X` such that every neighbourhood
`N` of the identity carries a whole row, `a (k, j) = n ∘ x` with `n ∈ N` (the family `fam`,
carried over). This is the input that `exists_continuous_unbounded` turns into the unbounded
function of the obstruction.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered
(p. 7; the family of maps used in the obstruction in `Top`).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem exists_based_family (hx₀ : H x₀ = 1) :
    ∃ a : ℕ × ℕ → {f : C(X, X) // f x₀ = x₀}, Function.Injective a ∧
      LocallyFinite (fun p => ({a p} : Set {f : C(X, X) // f x₀ = x₀})) ∧
      ∀ N ∈ nhds (⟨ContinuousMap.id X, rfl⟩ : {f : C(X, X) // f x₀ = x₀}),
        ∃ (x : {f : C(X, X) // f x₀ = x₀}) (k : ℕ), ∀ j, ∃ n ∈ N,
          n.1.comp x.1 = (a (k, j)).1 := by
  let g := fun f : {f : C(X, X) // f x₀ = x₀} => H.arrowCongr H f.1
  have hga : ∀ f : C(Circle, Circle), H.arrowCongr H (pull H f) = f :=
    fun f => (H.arrowCongr H).apply_symm_apply f
  refine ⟨fun p => ⟨pull H (fam p), pull_based H x₀ hx₀ _ (fam_one p)⟩, ?_, ?_, ?_⟩
  · intro p q h
    apply fam_injective
    have h' := congrArg (fun f : {f : C(X, X) // f x₀ = x₀} => g f) h
    simp only [g, hga] at h'
    exact h'
  · have hg : Continuous g := (H.arrowCongr H).continuous.comp continuous_subtype_val
    refine (fam_locallyFinite.preimage_continuous hg).subset fun p => ?_
    rintro f rfl
    show g ⟨pull H (fam p), _⟩ = fam p
    exact hga _
  · intro N hN
    have hemb : Topology.IsEmbedding g :=
      (H.arrowCongr H).isEmbedding.comp Topology.IsEmbedding.subtypeVal
    rw [hemb.nhds_eq_comap] at hN
    obtain ⟨U, hU, hUN⟩ := Filter.mem_comap.1 hN
    have hid : g ⟨ContinuousMap.id X, rfl⟩ = ContinuousMap.id Circle := by
      refine ContinuousMap.ext fun z => ?_
      show H (H.symm z) = z
      exact H.apply_symm_apply z
    rw [hid] at hU
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hr
    refine ⟨⟨pull H (power (k + 1)), pull_based H x₀ hx₀ _ (power_one _)⟩, k, fun j =>
      ⟨⟨pull H (wiggle (eps k) (2 ^ j)), pull_based H x₀ hx₀ _ (wiggle_one _ _)⟩, hUN ?_, ?_⟩⟩
    · show g ⟨pull H (wiggle (eps k) (2 ^ j)), _⟩ ∈ U
      apply hball
      rw [Metric.mem_ball]
      show dist (H.arrowCongr H (pull H (wiggle (eps k) (2 ^ j)))) (ContinuousMap.id Circle) < r
      rw [hga]
      refine (dist_wiggle_id _ _).trans_lt ?_
      rw [abs_of_pos (eps_pos k)]
      refine lt_of_le_of_lt ?_ hk
      unfold eps
      gcongr
      linarith
    · show (pull H (wiggle (eps k) (2 ^ j))).comp (pull H (power (k + 1))) = pull H (fam (k, j))
      rw [← pull_comp]
      rfl

end Transfer

/-- The unit sphere of the euclidean plane is the unit circle of `ℂ` (coordinates `(re, im)`).

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
p. 7, pdf p. 7; the obstruction in `Top`).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def sphereToCircle : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ Circle where
  toFun v := ⟨Complex.orthonormalBasisOneI.repr.symm v.1, mem_sphere_zero_iff_norm.2 (by
    rw [LinearIsometryEquiv.norm_map]; exact mem_sphere_zero_iff_norm.1 v.2)⟩
  invFun z := ⟨Complex.orthonormalBasisOneI.repr z, mem_sphere_zero_iff_norm.2 (by
    rw [LinearIsometryEquiv.norm_map]; exact Circle.norm_coe z)⟩
  left_inv v := Subtype.ext (LinearIsometryEquiv.apply_symm_apply _ _)
  right_inv z := Circle.ext (LinearIsometryEquiv.symm_apply_apply _ _)
  continuous_toFun := Continuous.subtype_mk
    ((LinearIsometryEquiv.continuous _).comp continuous_subtype_val) _
  continuous_invFun := Continuous.subtype_mk
    ((LinearIsometryEquiv.continuous _).comp continuous_subtype_val) _

/-- The circle `S¹ = (ℝ¹)⁺` (one-point compactification of the line) is homeomorphic to the
unit circle of `ℂ` (stereographic projection, Mathlib's `onePointEquivSphereOfFinrankEq`).

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
p. 7, pdf p. 7; the obstruction in `Top`).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def onePointCircle : OnePoint (Fin 1 → ℝ) ≃ₜ Circle :=
  (onePointEquivSphereOfFinrankEq (ι := Fin 2) (V := Fin 1 → ℝ) (by simp)).trans sphereToCircle

/-- `onePointCircle` followed by the rotation taking the image of `∞` to `1`: a based
homeomorphism `(S¹, ∞) ≅ (U, 1)`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
p. 7, pdf p. 7; the obstruction in `Top`).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def onePointCircleBased : OnePoint (Fin 1 → ℝ) ≃ₜ Circle :=
  onePointCircle.trans (Homeomorph.mulLeft (onePointCircle OnePoint.infty)⁻¹)

/-- `onePointCircleBased` sends `∞` to `1`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
p. 7, pdf p. 7; the obstruction in `Top`).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem onePointCircleBased_infty : onePointCircleBased OnePoint.infty = 1 :=
  inv_mul_cancel _

end CircleFamily
