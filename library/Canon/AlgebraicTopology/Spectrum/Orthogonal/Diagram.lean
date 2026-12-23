import Canon.AlgebraicTopology.Spectrum.Orthogonal.EmbeddingCat
import Canon.AlgebraicTopology.Spectrum.GammaSpace
import Canon.Lemmas.ComplementaryLemmas.BoxProduct.Embedding
import Canon.Topology.Category.CompactlyGenerated.WeakHausdorff

open ComplementaryLemmas.BoxProduct CategoryTheory KTop MonoidalCategory Topology
open scoped OnePoint

universe u

noncomputable section

variable {V W V' W' : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V'] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']

/-- The multiplication `S^V ∧ S^W → S^{V ⊕ W}` of the sphere orthogonal space `S_I : V ↦ S^V`
(`LinearIsometryEquivCat.sphereFunctor`): `(v, w) ↦ (v, w)`, `∞` absorbing; unit `S⁰ = S^{0}`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, §3, unnumbered (p. 8, prose).
Catalogue: ht-def-sphere-spectrum-orthogonal-space-level. -/
def OnePoint.sphereMul {X Y : Type*} : OnePoint X → OnePoint Y → OnePoint (WithLp 2 (X × Y))
  | OnePoint.some x, OnePoint.some y => OnePoint.some (WithLp.toLp 2 (x, y))
  | _, _ => ∞

/-- The inclusion `I ⊆ J`, identity on objects, `e ↦ (e, 0)` on morphisms.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, §3, unnumbered (p. 8, prose).
Catalogue: ht-def-category-j-of-orthogonal-spectra-regarded-as-diagram-spaces. -/
def LinearIsometryEquivCat.toOrthogonalEmbeddingCat :
    LinearIsometryEquivCat.{u} ⥤ OrthogonalEmbeddingCat.{u} where
  obj V := ⟨V⟩
  map e := OnePoint.some ⟨(e.toContinuousLinearEquiv.toContinuousLinearMap, 0), e.norm_map,
    fun _ => inner_zero_right _⟩
  map_id _ :=
    congrArg OnePoint.some (Subtype.ext (Prod.ext (ContinuousLinearMap.ext fun _ => rfl) rfl))
  map_comp _ _ := congrArg OnePoint.some (Subtype.ext (Prod.ext
    (ContinuousLinearMap.ext fun _ => rfl) ((add_zero _).trans (map_zero _)).symm))

/-- The direct sum `⊕ : O(V, W) ∧ O(V', W') → O(V ⊕ V', W ⊕ W')` on the hom-spaces of `O = J`:
`((φ, w), (φ', w')) ↦ (φ ⊕ φ', (w, w'))`, `∞` absorbing (`V ⊕ V' = WithLp 2 (V × V')`).
See more: Schwede, Global homotopy theory, p. 333, unnumbered.
Catalogue: ht-con-direct-sum-symmetric-monoidal-functor-on-the-indexing-catego. -/
def OrthogonalEmbeddingSpace.lpSum : OrthogonalEmbeddingSpace V W → OrthogonalEmbeddingSpace V' W' →
    OrthogonalEmbeddingSpace (WithLp 2 (V × V')) (WithLp 2 (W × W'))
  | OnePoint.some p, OnePoint.some q => OnePoint.some
      ⟨((WithLp.prodContinuousLinearEquiv 2 ℝ W W').symm.toContinuousLinearMap.comp
          ((p.1.1.prodMap q.1.1).comp
            (WithLp.prodContinuousLinearEquiv 2 ℝ V V').toContinuousLinearMap),
        WithLp.toLp 2 (p.1.2, q.1.2)),
        fun x => by
          show ‖WithLp.toLp 2 (p.1.1 x.fst, q.1.1 x.snd)‖ = ‖x‖
          simp only [WithLp.prod_norm_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd, p.2.1, q.2.1],
        fun x => by
          show inner ℝ (WithLp.toLp 2 (p.1.1 x.fst, q.1.1 x.snd)) (WithLp.toLp 2 (p.1.2, q.1.2)) = 0
          simp only [WithLp.prod_inner_apply, p.2.2, q.2.2, add_zero]⟩
  | _, _ => ∞

/-- The direct sum `⊕ : J × J → J`: `(V, V') ↦ V ⊕ V'` (the tensor of `I`), `lpSum` on homs.
See more: Schwede, Global homotopy theory, p. 333, unnumbered.
Catalogue: ht-con-direct-sum-symmetric-monoidal-functor-on-the-indexing-catego. -/
def OrthogonalEmbeddingCat.lpSumFunctor :
    OrthogonalEmbeddingCat.{u} × OrthogonalEmbeddingCat.{u} ⥤ OrthogonalEmbeddingCat.{u} where
  obj V := ⟨V.1.as ⊗ V.2.as⟩
  map f := OrthogonalEmbeddingSpace.lpSum f.1 f.2
  map_id _ :=
    congrArg OnePoint.some (Subtype.ext (Prod.ext (ContinuousLinearMap.ext fun _ => rfl) rfl))
  map_comp f g := by
    obtain ⟨f, f'⟩ := f
    obtain ⟨g, g'⟩ := g
    induction f using OnePoint.rec <;> induction f' using OnePoint.rec <;>
      induction g using OnePoint.rec <;> induction g' using OnePoint.rec
    all_goals rfl

namespace CoordinateFreeOrthogonalSpectrum

local notation "ℝ^" n => EuclideanSpace ℝ (Fin n)

variable (X Y : CoordinateFreeOrthogonalSpectrum.{0}) (U : OrthogonalEmbeddingCat.{0})

/-- The sum of the spaces `O(ℝᵈ ⊕ ℝᵈ', U) × X(ℝᵈ) × Y(ℝᵈ')` over `(d, d') ∈ ℕ²`. The product
`X(ℝᵈ) × Y(ℝᵈ')` is that of compactly generated spaces.
See more: Schwede, Global homotopy theory, Remark C.6.
Catalogue: ht-con-explicit-coequalizer-formula-for-the-box-product. -/
abbrev BoxTerm : Type := Σ d : ℕ × ℕ, OrthogonalEmbeddingSpace (WithLp 2 ((ℝ^ d.1) × (ℝ^ d.2)))
  U.as.carrier × WithGeneratedByTopology KTest.{0} (X.X ⟨ℝ^ d.1⟩ × Y.X ⟨ℝ^ d.2⟩)

variable {U} in
/-- A point of the sum with a basepoint in one of the three factors. The smash products and the
wedge of based spaces identify all these points.
See more: Schwede, Global homotopy theory, Remark C.6.
Catalogue: ht-con-explicit-coequalizer-formula-for-the-box-product. -/
def IsBoxBase (a : X.BoxTerm Y U) : Prop :=
  a.2.1 = ∞ ∨ (fromK a.2.2).1 = X.base _ ∨ (fromK a.2.2).2 = Y.base _

/-- The relation between the two images `(φ ∘ (τ ⊕ τ'), x, y)` and `(φ, τx, τ'y)` of a point
`(φ, τ, τ', x, y)` under the parallel maps of the coequalizer, and between the points with a
basepoint in one of the factors.
See more: Schwede, Global homotopy theory, Remark C.6.
Catalogue: ht-con-explicit-coequalizer-formula-for-the-box-product. -/
def BoxRel (a b : X.BoxTerm Y U) : Prop :=
  (∃ (d e : ℕ × ℕ)
      (φ : OrthogonalEmbeddingSpace (WithLp 2 ((ℝ^ e.1) × (ℝ^ e.2))) U.as.carrier)
      (τ : OrthogonalEmbeddingSpace (ℝ^ d.1) (ℝ^ e.1))
      (τ' : OrthogonalEmbeddingSpace (ℝ^ d.2) (ℝ^ e.2)) (x : X.X ⟨ℝ^ d.1⟩) (y : Y.X ⟨ℝ^ d.2⟩),
    a = ⟨d, (τ.lpSum τ').comp φ, toK (x, y)⟩ ∧
      b = ⟨e, φ, toK (X.act _ _ x τ, Y.act _ _ y τ')⟩) ∨ X.IsBoxBase Y a ∧ X.IsBoxBase Y b

/-- The quotient of the sum by the relation, a compactly generated space that need not be weak
Hausdorff.
See more: Schwede, Global homotopy theory, Remark C.6.
Catalogue: ht-con-explicit-coequalizer-formula-for-the-box-product. -/
def boxQuotient : CompactlyGenerated.{0, 0} where
  toTop := TopCat.of (Quot (X.BoxRel Y U))
  is_compactly_generated := by
    have (d : ℕ × ℕ) := isGeneratedBy_orthogonalEmbeddingSpace_prod
      (WithLp 2 ((ℝ^ d.1) × (ℝ^ d.2))) U.as.carrier
      (WithGeneratedByTopology KTest.{0} (X.X ⟨ℝ^ d.1⟩ × Y.X ⟨ℝ^ d.2⟩))
    exact (KTop.isGeneratedBy_iff (Quot (X.BoxRel Y U))).1 inferInstance

/-- The box product `(X □ Y)(U)`: the coequalizer of Remark C.6 in the category of compactly
generated weak Hausdorff spaces, that is, the largest weak Hausdorff quotient of the coequalizer in
compactly generated spaces.
See more: Schwede, Global homotopy theory, Remark C.6.
Catalogue: ht-con-explicit-coequalizer-formula-for-the-box-product.

See more: schwede-global-homotopy-theory p.815 -/
def boxProduct : CompactlyGenerated.{0, 0} :=
  CompactlyGenerated.weakHausdorffification.{0, 0}.obj (X.boxQuotient Y U)

variable {U}

/-- The point `[φ, x, y]` of `(X □ Y)(U)`.
See more: Schwede, Global homotopy theory, Remark C.6.
Catalogue: ht-con-explicit-coequalizer-formula-for-the-box-product. -/
def boxPoint (a : X.BoxTerm Y U) : X.boxProduct Y U :=
  CompactlyGenerated.toWeakHausdorffification.{0, 0}.app (X.boxQuotient Y U)
    (Quot.mk (X.BoxRel Y U) a)

theorem boxPoint_eq {a b : X.BoxTerm Y U} (h : X.BoxRel Y U a b) :
    X.boxPoint Y a = X.boxPoint Y b :=
  congrArg (CompactlyGenerated.toWeakHausdorffification.{0, 0}.app (X.boxQuotient Y U))
    (Quot.sound h)

theorem isQuotientMap_boxPoint : IsQuotientMap (X.boxPoint Y (U := U)) :=
  (isQuotientMap_quotient_mk' (s := CompactlyGenerated.weakHausdorffSetoid.{0, 0}
    (X.boxQuotient Y U))).comp (isQuotientMap_quot_mk (r := X.BoxRel Y U))

variable {U' : OrthogonalEmbeddingCat.{0}}

/-- Postcomposition with `f : U → U'` on the factor `O(ℝᵈ ⊕ ℝᵈ', U)`.
See more: Schwede, Global homotopy theory, Remark C.6.
Catalogue: ht-con-explicit-coequalizer-formula-for-the-box-product. -/
def boxTermMap (f : U ⟶ U') (a : X.BoxTerm Y U) : X.BoxTerm Y U' :=
  ⟨a.1, a.2.1.comp f, a.2.2⟩

theorem continuous_boxTermMap : Continuous fun p : X.BoxTerm Y U ×
    OrthogonalEmbeddingSpace U.as.carrier U'.as.carrier => X.boxTermMap Y (U' := U') p.2 p.1 :=
  continuous_sigma_prod_map fun _ => ((continuous_orthogonalEmbeddingSpace_comp _ _ _).comp
    (continuous_fst.fst.prodMk continuous_snd)).prodMk continuous_fst.snd

variable {X Y} in
theorem BoxRel.map (f : U ⟶ U') {a b : X.BoxTerm Y U} (h : X.BoxRel Y U a b) :
    X.BoxRel Y U' (X.boxTermMap Y f a) (X.boxTermMap Y f b) := by
  obtain ⟨d, e, φ, τ, τ', x, y, rfl, rfl⟩ | ⟨ha, hb⟩ := h
  · exact Or.inl ⟨d, e, φ.comp f, τ, τ', x, y,
      congrArg (fun ψ => (⟨d, ψ, toK (x, y)⟩ : X.BoxTerm Y U')) (Category.assoc
        (obj := OrthogonalEmbeddingCat.{0}) (W := ⟨⟨_⟩⟩) (X := ⟨⟨_⟩⟩) _ φ f), rfl⟩
  · exact Or.inr ⟨ha.imp_left (congrArg (OrthogonalEmbeddingSpace.comp · f)),
      hb.imp_left (congrArg (OrthogonalEmbeddingSpace.comp · f))⟩

/-- The functoriality of `X □ Y`: `f : U → U'` postcomposes on the `O(ℝᵈ ⊕ ℝᵈ', U)` factor.
See more: Schwede, Global homotopy theory, Remark C.6.
Catalogue: ht-con-explicit-coequalizer-formula-for-the-box-product. -/
def boxProductMap (f : U ⟶ U') : X.boxProduct Y U ⟶ X.boxProduct Y U' :=
  CompactlyGenerated.weakHausdorffification.{0, 0}.map (X := X.boxQuotient Y U)
    (Y := X.boxQuotient Y U') (ConcreteCategory.ofHom (C := CompactlyGenerated.{0, 0})
      ⟨Quot.lift (fun a => Quot.mk _ (X.boxTermMap Y f a)) fun _ _ h => Quot.sound (h.map f),
        continuous_quot_lift _ (continuous_quot_mk.comp
          ((X.continuous_boxTermMap Y).comp (continuous_id.prodMk continuous_const)))⟩)

theorem continuous_boxProductMap : Continuous fun p : X.boxProduct Y U ×
    OrthogonalEmbeddingSpace U.as.carrier U'.as.carrier => X.boxProductMap Y (U' := U') p.2 p.1 :=
  have := locallyCompactSpace_orthogonalEmbeddingSpace U.as.carrier U'.as.carrier
  (X.isQuotientMap_boxPoint Y).continuous_lift_prod_left
    ((X.isQuotientMap_boxPoint Y).continuous.comp (X.continuous_boxTermMap Y))

variable {X Y} in
/-- The basepoint of `(X □ Y)(U)`, the common class of the points with a basepoint in a factor.
See more: Schwede, Global homotopy theory, Remark C.6.
Catalogue: ht-con-explicit-coequalizer-formula-for-the-box-product. -/
def boxProductBase : X.boxProduct Y U := X.boxPoint Y ⟨(0, 0), ∞, toK (X.base _, Y.base _)⟩

theorem boxPoint_eq_base {a : X.BoxTerm Y U} (h : X.IsBoxBase Y a) :
    X.boxPoint Y a = boxProductBase :=
  X.boxPoint_eq Y (Or.inr ⟨h, Or.inl rfl⟩)

theorem boxProductMap_base (f : U ⟶ U') :
    X.boxProductMap Y f boxProductBase = boxProductBase :=
  X.boxPoint_eq_base Y (Or.inl rfl)

theorem boxProductMap_infty (z : X.boxProduct Y U) :
    X.boxProductMap Y (U' := U') (∞ : OrthogonalEmbeddingSpace U.as.carrier U'.as.carrier) z =
      boxProductBase := by
  obtain ⟨⟨d, φ, p⟩, rfl⟩ := (X.isQuotientMap_boxPoint Y).surjective z
  exact X.boxPoint_eq_base Y (Or.inl (by cases φ <;> rfl))

theorem boxProductMap_id (z : X.boxProduct Y U) : X.boxProductMap Y (𝟙 U) z = z := by
  obtain ⟨a, rfl⟩ := (X.isQuotientMap_boxPoint Y).surjective z
  exact congrArg (fun φ => X.boxPoint Y ⟨a.1, φ, a.2.2⟩)
    (Category.comp_id (obj := OrthogonalEmbeddingCat.{0}) (X := ⟨⟨_⟩⟩) a.2.1)

theorem boxProductMap_comp {U'' : OrthogonalEmbeddingCat.{0}} (z : X.boxProduct Y U) (f : U ⟶ U')
    (g : U' ⟶ U'') :
    X.boxProductMap Y g (X.boxProductMap Y f z) = X.boxProductMap Y (f ≫ g) z := by
  obtain ⟨a, rfl⟩ := (X.isQuotientMap_boxPoint Y).surjective z
  exact congrArg (fun φ => X.boxPoint Y ⟨a.1, φ, a.2.2⟩)
    (Category.assoc (obj := OrthogonalEmbeddingCat.{0}) (W := ⟨⟨_⟩⟩) a.2.1 f g)

/-- The box product `X □ Y` as an orthogonal spectrum: the levels are `(X □ Y)(U)`, and `O(U, U')`
acts by `boxProductMap`.
See more: Schwede, Global homotopy theory, Remark C.6.
Catalogue: ht-con-explicit-coequalizer-formula-for-the-box-product.

See more: schwede-global-homotopy-theory p.815 -/
def boxProductSpectrum : CoordinateFreeOrthogonalSpectrum.{0} where
  X V := X.boxProduct Y ⟨V⟩
  base _ := boxProductBase
  act V W z f := X.boxProductMap Y (U := ⟨V⟩) (U' := ⟨W⟩) f z
  continuous_act _ _ := X.continuous_boxProductMap Y
  act_base _ _ := X.boxProductMap_base Y
  act_infty _ _ := X.boxProductMap_infty Y
  act_id _ := X.boxProductMap_id Y
  act_comp _ _ _ := X.boxProductMap_comp Y

/-- The universal bimorphism `i : (X, Y) → X □ Y` on the spaces `ℝⁿ`, `ℝᵐ`: the maps
`X(ℝⁿ) × Y(ℝᵐ) → (X □ Y)(ℝⁿ ⊕ ℝᵐ)`, `(x, y) ↦ [Id, x, y]`.
See more: Schwede, Global homotopy theory, Definition C.4.
Catalogue: ht-con-explicit-coequalizer-formula-for-the-box-product. -/
def boxPairing {n m : ℕ} (x : X.X ⟨ℝ^ n⟩) (y : Y.X ⟨ℝ^ m⟩) :
    (X.boxProductSpectrum Y).X ⟨WithLp 2 ((ℝ^ n) × (ℝ^ m))⟩ :=
  X.boxPoint Y ⟨(n, m), OrthogonalEmbeddingSpace.id _, toK (x, y)⟩

end CoordinateFreeOrthogonalSpectrum

/-- The action `(φ, w) · v = φ v + w` of `O(V, W)` on spheres, `S^V → S^W`, `∞` absorbing; it makes
`V ↦ S^V` a `J`-space, and `F(S)` is `F` applied to it levelwise.
See more: Schwede, Global homotopy theory, Example 4.5.13, unnumbered.
Catalogue: ht-con-orthogonal-spectrum-f-s-associated-with-a-space. -/
def OrthogonalEmbeddingSpace.toSphereMap (f : OrthogonalEmbeddingSpace V W) :
    OnePoint V → OnePoint W
  | OnePoint.some v => OnePoint.map (fun p => p.1.1 v + p.1.2) f
  | _ => ∞

namespace GammaSpace

open FinBasedSet

variable (X : GammaSpace.{u})

/-- The summands `X(n₊) × Kⁿ` of the coend `X(K) = ∫^{n₊} X(n₊) × Kⁿ` over the skeleton `{n₊}`
(`Kⁿ` the based maps `n₊ → K`): the Γ-space `X` restricted along `FinBasedSet.plus`.
See more: Schwede, Global homotopy theory, Example 4.5.13, unnumbered.
Catalogue: ht-con-orthogonal-spectrum-f-s-associated-with-a-space. -/
abbrev CoendTerm (K : Type u) (b : K) : Type u :=
  Σ n : ℕ, X.obj.obj (plus n) × {f : Option (Fin n) → K // f none = b}

/-- The coend relation `(x, f ∘ α) ~ (X(α) x, f)` for based `α : m₊ → n₊`, `x ∈ X(m₊)`, `f ∈ Kⁿ`.
See more: Schwede, Global homotopy theory, Example 4.5.13, unnumbered.
Catalogue: ht-con-orthogonal-spectrum-f-s-associated-with-a-space. -/
inductive CoendRel {K : Type u} (b : K) : X.CoendTerm K b → X.CoendTerm K b → Prop
  | intro {m n : ℕ} (α : plus m ⟶ plus n) (x : X.obj.obj (plus m))
      (f : {f : Option (Fin n) → K // f none = b}) :
      CoendRel b ⟨m, x, ⟨fun a => f.1 (α.hom.toFun a), (congrArg f.1 α.hom.map_point).trans f.2⟩⟩
        ⟨n, X.obj.map α x, f⟩

/-- See more: Schwede, Global homotopy theory, Example 4.5.13, unnumbered.
Catalogue: ht-con-orthogonal-spectrum-f-s-associated-with-a-space. -/
abbrev prolongModel (K : Type u) (b : K) : Type u := Quot (X.CoendRel b)

/-- The basepoint of `X(K)`: the class of the `n = 0` summand `X(0₊) × K⁰`.
See more: Schwede, Global homotopy theory, Example 4.5.13, unnumbered.
Catalogue: ht-con-orthogonal-spectrum-f-s-associated-with-a-space. -/
def prolongModelBase (K : Type u) (b : K) : X.prolongModel K b :=
  Quot.mk _ ⟨0, X.property.some.default, ⟨fun _ => b, rfl⟩⟩

/-- The effect `X(h) : X(K) → X(L)` of a based map `h`, by composition on `Kⁿ`.
See more: Schwede, Global homotopy theory, Example 4.5.13, unnumbered.
Catalogue: ht-con-orthogonal-spectrum-f-s-associated-with-a-space. -/
def prolongModelMap {K L : Type u} {b : K} {c : L} (h : K → L) (hb : h b = c) :
    X.prolongModel K b → X.prolongModel L c :=
  Quot.lift (fun p => Quot.mk _ ⟨p.1, p.2.1, ⟨h ∘ p.2.2.1, (congrArg h p.2.2.2).trans hb⟩⟩)
    fun _ _ r => by
      cases r with
      | intro α x f => exact Quot.sound (.intro α x ⟨h ∘ f.1, (congrArg h f.2).trans hb⟩)

/-- The level `F(S)(V) = F(S^V)` of the orthogonal spectrum of a Γ-space.
See more: Schwede, Global homotopy theory, Example 4.5.13, unnumbered.
Catalogue: ht-con-orthogonal-spectrum-f-s-associated-with-a-space. -/
abbrev orthogonalLevel (V : Type u) [TopologicalSpace V] : Type u := X.prolongModel (OnePoint V) ∞

/-- The action of `g : V ≅ V'` in `I` (so of `O(V)`): `F` applied to `S^g : S^V → S^{V'}`.
See more: Schwede, Global homotopy theory, Example 4.5.13, unnumbered.
Catalogue: ht-con-orthogonal-spectrum-f-s-associated-with-a-space. -/
def orthogonalMap (g : V ≃ₗᵢ[ℝ] V') : X.orthogonalLevel V → X.orthogonalLevel V' :=
  X.prolongModelMap g.toHomeomorph.onePointCongr rfl

/-- The structure map `σ : S^V ∧ F(S^W) → F(S^{V ⊕ W})`: assembly `a ∧ [x, k] ↦ [x, a ∧ k]`
followed by `S^V ∧ S^W ≅ S^{V ⊕ W}` (`OnePoint.sphereMul`).
See more: Schwede, Global homotopy theory, Example 4.5.13, unnumbered.
Catalogue: ht-con-orthogonal-spectrum-f-s-associated-with-a-space. -/
def orthogonalStructureMap (a : OnePoint V) :
    X.orthogonalLevel W → X.orthogonalLevel (WithLp 2 (V × W)) :=
  X.prolongModelMap (OnePoint.sphereMul a) (by cases a <;> rfl)

/-- The orthogonal spectrum `F(S)` as a `J`-space: levels `F(S^V)`, `O(V, W)` acting through
`(φ, w) · v = φ v + w` on `S^V`, so `σ` and the `O(V)`-action are the restrictions to `(ι, a)` and
`(g, 0)` (continuous: `O(V, W)` is locally compact, so `Quot.mk × id` is a quotient map).
See more: Schwede, Global homotopy theory, Example 4.5.13, unnumbered.
Catalogue: ht-con-orthogonal-spectrum-f-s-associated-with-a-space. -/
def orthogonalSpectrum : CoordinateFreeOrthogonalSpectrum.{u} where
  X V := X.orthogonalLevel V.carrier
  base V := X.prolongModelBase _ ∞
  act _ _ z f := X.prolongModelMap f.toSphereMap rfl z
  continuous_act V W := by
    have := locallyCompactSpace_orthogonalEmbeddingSpace V.carrier W.carrier
    have hs : Continuous fun q : OnePoint V.carrier ×
        OrthogonalEmbeddingSpace V.carrier W.carrier => q.2.toSphereMap q.1 :=
      continuous_onePoint_apply_add (fun _ _ => rfl) (fun _ => rfl)
        (fun x => by cases x <;> rfl)
    refine isQuotientMap_quot_mk.continuous_lift_prod_left (continuous_quot_mk.comp ?_)
    rw [← (Homeomorph.sigmaProdDistrib (ι := ℕ)).symm.comp_continuous_iff']
    refine continuous_sigma fun n => ?_
    show Continuous fun q : (X.obj.obj (plus n) × {f : Option (Fin n) → OnePoint V.carrier //
        f none = ∞}) × OrthogonalEmbeddingSpace V.carrier W.carrier =>
      (⟨n, q.1.1, ⟨q.2.toSphereMap ∘ q.1.2.1, _⟩⟩ : X.CoendTerm (OnePoint W.carrier) ∞)
    refine continuous_sigmaMk.comp (Continuous.prodMk (continuous_fst.comp continuous_fst)
      (Continuous.subtype_mk (continuous_pi fun a => ?_) _))
    refine hs.comp (f := fun q : (X.obj.obj (plus n) ×
      {f : Option (Fin n) → OnePoint V.carrier // f none = ∞}) ×
        OrthogonalEmbeddingSpace V.carrier W.carrier => (q.1.2.1 a, q.2)) ?_
    exact Continuous.prodMk (((continuous_apply a).comp continuous_subtype_val).comp
      (continuous_snd.comp continuous_fst)) continuous_snd
  act_base _ _ _ := rfl
  act_infty _ _ z := by
    induction z using Quot.ind with | mk p => ?_
    obtain ⟨n, x, f⟩ := p
    refine Eq.trans ?_ ((Quot.sound (.intro (ObjectProperty.homMk ⟨fun _ => none, rfl⟩ :
      plus n ⟶ plus 0) x ⟨fun _ => ∞, rfl⟩)).trans ?_)
    · refine congrArg (fun g => Quot.mk (X.CoendRel _) ⟨n, x, g⟩)
        (Subtype.ext (funext fun a => ?_))
      show OrthogonalEmbeddingSpace.toSphereMap ∞ (f.1 a) = ∞
      cases f.1 a <;> rfl
    · exact congrArg (fun y => Quot.mk (X.CoendRel _) ⟨0, y, ⟨fun _ => ∞, rfl⟩⟩)
        (X.property.some.uniq _)
  act_id _ z := by
    induction z using Quot.ind with | mk p => ?_
    obtain ⟨n, x, f⟩ := p
    refine congrArg (fun g => Quot.mk (X.CoendRel _) ⟨n, x, g⟩)
      (Subtype.ext (funext fun a => ?_))
    show OrthogonalEmbeddingSpace.toSphereMap _ (f.1 a) = f.1 a
    cases f.1 a
    · rfl
    · exact congrArg OnePoint.some (add_zero _)
  act_comp _ _ _ z f g := by
    induction z using Quot.ind with | mk p => ?_
    obtain ⟨n, x, k⟩ := p
    refine congrArg (fun g' => Quot.mk (X.CoendRel _) ⟨n, x, g'⟩)
      (Subtype.ext (funext fun a => ?_))
    show g.toSphereMap (f.toSphereMap (k.1 a)) = (f.comp g).toSphereMap (k.1 a)
    obtain _ | p := f <;> obtain _ | q := g <;> cases k.1 a
    all_goals first
      | rfl
      | exact congrArg OnePoint.some ((congrArg (· + _) (map_add _ _ _)).trans
          (add_assoc _ _ _))

end GammaSpace
