import Canon.Geometry.Manifold.Bordism.Haloed
import Canon.Lemmas.Bordism.HalationGermOpen
import Canon.Lemmas.Bordism.HalationPointChain
import Canon.Lemmas.Bordism.HaloedGroupoid
import Canon.Lemmas.Bordism.HaloedUnionCharts
import Canon.Lemmas.Bordism.MovedStrips
import Canon.Lemmas.Bordism.PointPair
import Canon.Lemmas.Manifold.Orientation.Opens
import Mathlib.Analysis.Calculus.Deriv.Mul

open Set Manifold CategoryTheory Module
open scoped ContDiff

noncomputable section

namespace HaloedBordism

variable {n : ℕ} {A B A' B' : HaloedObject n}

/-- The boundary of a haloed 1-bordism `A → B` has exactly `|A| + |B|` points.
Catalogue: qt-def-haloed-1-bordism. -/
theorem encard_boundary (V : HaloedBordism A B) :
    (V.W.I.boundary V.W.M).encard = ENat.card A.X.M + ENat.card B.X.M := by
  rw [← V.range_union, encard_union_eq V.disjoint_range, ← image_univ, ← image_univ,
    V.injective.1.encard_image, V.injective.2.encard_image, encard_univ, encard_univ]

/-- A haloed 1-bordism between empty haloed manifolds is closed (empty boundary).
Catalogue: qt-def-haloed-1-bordism. -/
theorem boundary_eq_empty (V : HaloedBordism A B) [IsEmpty A.X.M] [IsEmpty B.X.M] :
    V.W.I.boundary V.W.M = ∅ := by
  rw [← V.range_union, range_eq_empty V.inclIn, range_eq_empty V.inclOut, union_empty]

/-- The meaning of the signs: at every `a ∈ A` some positive normal of `Âₙ₊₁` is carried by
`f_in` to the velocity of a smooth curve through `ι_in a` that lies in `W` for small positive
time (inward); at every `b ∈ B` the curve of `f_out` lies in `W` for small negative time (it
leaves `W`, outward).
Catalogue: qt-def-haloed-1-bordism. -/
theorem idIn_inward_idOut_outward (V : HaloedBordism A B) :
    (∀ a, ∃ b : Basis (Fin A.halo.low.emb.codim) ℝ (A.halo.low.emb.normalSpace a),
      b.orientation = A.halo.low.coorientation.orientation a ∧ ∀ i,
      ∃ v : TangentSpace A.halo.low.Y.I (A.halo.low.emb.toFun a),
        b i = Submodule.Quotient.mk v ∧ ∃ γ : ℝ → V.halo.low.Y.M,
          γ 0 = V.halo.low.emb.toFun (V.inclIn a) ∧ ContMDiff 𝓘(ℝ, ℝ) V.halo.low.Y.I ∞ γ ∧
          mfderiv 𝓘(ℝ, ℝ) V.halo.low.Y.I γ 0 (1 : ℝ) = mfderiv A.halo.low.Y.I V.halo.low.Y.I
            V.idIn.low.toEmb.toFun ⟨A.halo.low.emb.toFun a, V.idIn.low.nbhd.2.1 ⟨a, rfl⟩⟩ v ∧
          ∃ ε > (0 : ℝ), ∀ t ∈ Ioo 0 ε, γ t ∈ range V.halo.low.emb.toFun) ∧
    ∀ b', ∃ b : Basis (Fin B.halo.low.emb.codim) ℝ (B.halo.low.emb.normalSpace b'),
      b.orientation = B.halo.low.coorientation.orientation b' ∧ ∀ i,
      ∃ v : TangentSpace B.halo.low.Y.I (B.halo.low.emb.toFun b'),
        b i = Submodule.Quotient.mk v ∧ ∃ γ : ℝ → V.halo.low.Y.M,
          γ 0 = V.halo.low.emb.toFun (V.inclOut b') ∧ ContMDiff 𝓘(ℝ, ℝ) V.halo.low.Y.I ∞ γ ∧
          mfderiv 𝓘(ℝ, ℝ) V.halo.low.Y.I γ 0 (1 : ℝ) = mfderiv B.halo.low.Y.I V.halo.low.Y.I
            V.idOut.low.toEmb.toFun ⟨B.halo.low.emb.toFun b', V.idOut.low.nbhd.2.1 ⟨b', rfl⟩⟩ v ∧
          ∃ ε > (0 : ℝ), ∀ t ∈ Ioo 0 ε, γ (-t) ∈ range V.halo.low.emb.toFun := by
  refine ⟨fun a => ?_, fun b' => ?_⟩
  · obtain ⟨b, hb, h⟩ := V.idIn_normal a
    refine ⟨b, hb, fun i => ?_⟩
    obtain ⟨v, hv, γ, h0, hs, hd, ε, hε, hγ⟩ := h i
    exact ⟨v, hv, γ, h0, hs, hd, ε, hε, fun t ht => by simpa only [one_mul] using hγ t ht⟩
  · obtain ⟨b, hb, h⟩ := V.idOut_normal b'
    refine ⟨b, hb, fun i => ?_⟩
    obtain ⟨v, hv, γ, h0, hs, hd, ε, hε, hγ⟩ := h i
    exact ⟨v, hv, γ, h0, hs, hd, ε, hε, fun t ht => by simpa only [neg_one_mul] using hγ t ht⟩

/-- The model space of the manifold under a haloed `n`-manifold has dimension `n`; for a nonempty
manifold this is its dimension. -/
theorem finrank_haloedObject (C : HaloedObject n) : finrank ℝ C.X.E = n :=
  C.finrank_eq

/-- A haloed 1-bordism has one dimension more than its ends.
Catalogue: qt-def-haloed-1-bordism. -/
theorem finrank_W (V : HaloedBordism A B) : finrank ℝ V.W.E = finrank ℝ A.X.E + 1 := by
  rw [V.finrank_eq, A.finrank_eq]

variable {V : HaloedBordism A B} {W : HaloedBordism A' B'} {hA : A.HaloDiffeo A'}
  {hB : B.HaloDiffeo B'}

/-- In a 2-bordism `V ⇒ W` the bottom `fA (a, 0)` of `A × I` is the image of a boundary point of
the source `V`, the top `fA (a, 1)` that of a boundary point of the target `W`.
Catalogue: qt-def-haloed-2-bordism. -/
theorem TwoBordism.fA_mem_image_boundary (α : V.TwoBordism W hA hB) (a : A.X.M) :
    α.fA (a, 0) ∈ α.gV '' V.W.I.boundary V.W.M ∧
      α.fA (a, 1) ∈ α.gW '' W.W.I.boundary W.W.M :=
  ⟨⟨V.inclIn a, V.range_union ▸ Or.inl ⟨a, rfl⟩, (α.corner.1 a).1⟩,
    ⟨W.inclIn (hA.toDiffeo a), W.range_union ▸ Or.inl ⟨hA.toDiffeo a, rfl⟩, (α.corner.1 a).2⟩⟩

/-- `∂∂ₘ ⊆ ∂ₒ`: `gV` maps the boundary of `V` into the vertical faces `fA(A × I) ∪ fB(B × I)`.
Catalogue: qt-def-haloed-2-bordism. -/
theorem TwoBordism.gV_boundary_mem (α : V.TwoBordism W hA hB) {x : V.W.M}
    (hx : x ∈ V.W.I.boundary V.W.M) : α.gV x ∈ range α.fA ∪ range α.fB := by
  have h : α.gV x ∈ (range α.gV ∪ range α.gW) ∩ (range α.fA ∪ range α.fB) := by
    rw [α.inter_eq]
    exact Or.inl ⟨x, hx, rfl⟩
  exact h.2

/-- The meaning of the signs on the horizontal faces: at every point of `V` some positive normal
of `V̂ₙ₊₂` is carried by `germV` to the velocity of a smooth curve lying in `S` for small positive
time (inward); the curve of `germW` lies in `S` for small negative time (outward).
Catalogue: qt-def-haloed-2-bordism. -/
theorem TwoBordism.germV_inward_germW_outward (α : V.TwoBordism W hA hB) :
    (∀ x, ∃ b : Basis (Fin V.halo.top.emb.codim) ℝ (V.halo.top.emb.normalSpace x),
      b.orientation = V.halo.top.coorientation.orientation x ∧ ∀ i,
      ∃ v : TangentSpace V.halo.top.Y.I (V.halo.top.emb.toFun x),
        b i = Submodule.Quotient.mk v ∧ ∃ γ : ℝ → α.halo.Y.M,
          γ 0 = α.halo.emb.toFun (α.gV x) ∧ ContMDiff 𝓘(ℝ, ℝ) α.halo.Y.I ∞ γ ∧
          mfderiv 𝓘(ℝ, ℝ) α.halo.Y.I γ 0 (1 : ℝ) = mfderiv V.halo.top.Y.I α.halo.Y.I
            α.germV.toEmb.toFun ⟨V.halo.top.emb.toFun x, α.germV.nbhd.2.1 ⟨x, rfl⟩⟩ v ∧
          ∃ ε > (0 : ℝ), ∀ t ∈ Ioo 0 ε, γ t ∈ range α.halo.emb.toFun) ∧
    ∀ y, ∃ b : Basis (Fin W.halo.top.emb.codim) ℝ (W.halo.top.emb.normalSpace y),
      b.orientation = W.halo.top.coorientation.orientation y ∧ ∀ i,
      ∃ v : TangentSpace W.halo.top.Y.I (W.halo.top.emb.toFun y),
        b i = Submodule.Quotient.mk v ∧ ∃ γ : ℝ → α.halo.Y.M,
          γ 0 = α.halo.emb.toFun (α.gW y) ∧ ContMDiff 𝓘(ℝ, ℝ) α.halo.Y.I ∞ γ ∧
          mfderiv 𝓘(ℝ, ℝ) α.halo.Y.I γ 0 (1 : ℝ) = mfderiv W.halo.top.Y.I α.halo.Y.I
            α.germW.toEmb.toFun ⟨W.halo.top.emb.toFun y, α.germW.nbhd.2.1 ⟨y, rfl⟩⟩ v ∧
          ∃ ε > (0 : ℝ), ∀ t ∈ Ioo 0 ε, γ (-t) ∈ range α.halo.emb.toFun := by
  refine ⟨fun x => ?_, fun y => ?_⟩
  · obtain ⟨b, hb, h⟩ := α.germV_normal x
    refine ⟨b, hb, fun i => ?_⟩
    obtain ⟨v, hv, γ, h0, hs, hd, ε, hε, hγ⟩ := h i
    exact ⟨v, hv, γ, h0, hs, hd, ε, hε, fun t ht => by simpa only [one_mul] using hγ t ht⟩
  · obtain ⟨b, hb, h⟩ := α.germW_normal y
    refine ⟨b, hb, fun i => ?_⟩
    obtain ⟨v, hv, γ, h0, hs, hd, ε, hε, hγ⟩ := h i
    exact ⟨v, hv, γ, h0, hs, hd, ε, hε, fun t ht => by simpa only [neg_one_mul] using hγ t ht⟩

/-- Between 1-bordisms of empty manifolds a 2-bordism has no vertical boundary: `∂S = V ⊔ W`.
Catalogue: qt-def-haloed-2-bordism. -/
theorem TwoBordism.boundary_eq_of_isEmpty [IsEmpty A.X.M] [IsEmpty B.X.M]
    (α : V.TwoBordism W hA hB) : α.S.I.boundary α.S.M = range α.gV ∪ range α.gW := by
  rw [← α.union_eq, range_eq_empty α.fA, range_eq_empty α.fB]
  simp only [union_empty]

/-- Isomorphism of 2-bordisms is reflexive: the identity diffeomorphism with the identity germ (the
inclusion of the interior of `Ŝ`); the codimension-0 coorientation condition is vacuous.
Catalogue: qt-def-haloed-2-bordism. -/
theorem TwoBordism.isomorphic_refl (α : V.TwoBordism W hA hB) : α.Isomorphic α := by
  let Y := α.halo.Y
  let U : TopologicalSpace.Opens Y.M :=
    ⟨Y.I.interior Y.M, ModelWithCorners.isOpen_interior (n := ∞)
      (by simp only [ne_eq, WithTop.coe_eq_zero, ENat.top_ne_zero, not_false_eq_true])⟩
  let N : α.halo.emb.NbhdIndex := ⟨U, α.halo.emb.range_subset_interior, subset_rfl⟩
  let e : SmoothManifoldCat.InteriorEmbedding (Y.ofOpens N.1) Y :=
    ⟨Subtype.val, (IsSmoothEmbedding.of_opens (I := Y.I) (M := Y.M) (n := ∞) N.1 :),
      fun _ ⟨x, hx⟩ => hx ▸ x.2⟩
  let χ : α.halo.Germ α.halo.Y (α.halo.emb.toFun ∘ Diffeomorph.refl α.S.I α.S.M ∞) :=
    ⟨N, e, fun _ => rfl⟩
  refine ⟨Diffeomorph.refl _ _ _, χ, ?_, rfl, rfl, rfl, rfl⟩
  intro x
  obtain ⟨_, _, v, -, -, h⟩ := α.halo.coorientation.exists_frame x
  obtain ⟨b, -, hb⟩ := h x (mem_of_mem_nhds ‹_›)
  refine ⟨b, b, hb, hb, fun i => ?_⟩
  have hc : α.halo.emb.codim = 0 := by
    rw [SmoothManifoldCat.InteriorEmbedding.codim, α.halo.dim_eq, α.finrank_eq, Nat.sub_self]
  exact (Fin.cast hc i).elim0

/-- In a pushout along the halations the outer ends are those of the pieces and the common end
lies in the interior. -/
theorem IsHaloGluing.ends {C : HaloedObject n} {V : HaloedBordism A B} {V' : HaloedBordism B C}
    {V'' : HaloedBordism A C} {k₁ : V.W.M → V''.W.M} {k₂ : V'.W.M → V''.W.M}
    {H₁ : V.halo.Hom V''.halo k₁} {H₂ : V'.halo.Hom V''.halo k₂}
    (h : V.IsHaloGluing V' V'' H₁ H₂) :
    (∀ a, k₁ (V.inclIn a) = V''.inclIn a) ∧ (∀ c, k₂ (V'.inclOut c) = V''.inclOut c) ∧
      ∀ b, k₁ (V.inclOut b) = k₂ (V'.inclIn b) ∧
        k₁ (V.inclOut b) ∉ V''.W.I.boundary V''.W.M := by
  obtain ⟨hk₁, hk₂, -, -, -, -, hmid, hin, hout, -, -⟩ := h
  refine ⟨fun a => congrFun hin.1 a, fun c => congrFun hout.1 c, fun b => ⟨congrFun hmid.1 b, ?_⟩⟩
  rw [← V''.range_union]
  rintro (⟨a, ha⟩ | ⟨c, hc⟩)
  · have e : k₁ (V.inclIn a) = k₁ (V.inclOut b) := (congrFun hin.1 a).trans ha
    exact disjoint_left.1 V.disjoint_range ⟨a, rfl⟩ ⟨b, (hk₁.2.1.injective e).symm⟩
  · have e : k₂ (V'.inclOut c) = k₂ (V'.inclIn b) :=
      ((congrFun hout.1 c).trans hc).trans (congrFun hmid.1 b)
    exact disjoint_left.1 V'.disjoint_range ⟨b, (hk₂.2.1.injective e).symm⟩ ⟨c, rfl⟩

/-- Representatives of one germ carry the same classes of 2-bordisms, so the representatives
chosen in `Cell.Square` do not matter. -/
theorem TwoBordismClass.nonempty_equiv_of_germRel {hA' : A.HaloDiffeo A'}
    {hB' : B.HaloDiffeo B'} (eA : hA.GermRel hA') (eB : hB.GermRel hB') :
    Nonempty (TwoBordismClass V W hA hB ≃ TwoBordismClass V W hA' hB') := by
  have symm : ∀ {A A' : HaloedObject n} {p q : A.HaloDiffeo A'}, p.GermRel q → q.GermRel p := by
    rintro A A' p q ⟨h, ⟨a, b, O, hO, e⟩, ⟨a', b', O', hO', e'⟩⟩
    exact ⟨h.symm, ⟨b, a, O, hO, fun y hy h₁ h₂ => (e y hy h₂ h₁).symm⟩,
      ⟨b', a', O', hO', fun y hy h₁ h₂ => (e' y hy h₂ h₁).symm⟩⟩
  have chain : ∀ {P Q R R' Z : Type} [TopologicalSpace P] [TopologicalSpace Q]
      [TopologicalSpace R] [TopologicalSpace R'] {K : Set P} {U : TopologicalSpace.Opens P}
      {f : U → Q} {U' : TopologicalSpace.Opens Q} {χ : U' → Z} {O V₁ : TopologicalSpace.Opens P}
      {g : O → R} {g₁ : V₁ → R} {V' : TopologicalSpace.Opens R} {g' : V' → R'}
      {V'' : TopologicalSpace.Opens R'} {ψ : V'' → Z}, SmoothManifoldCat.GermEq K g g₁ →
      SmoothManifoldCat.GermChainEq K f χ g g' ψ →
      SmoothManifoldCat.GermChainEq K f χ g₁ g' ψ := by
    rintro P Q R R' Z _ _ _ _ K U f U' χ O V₁ g g₁ V' g' V'' ψ ⟨hg, -, S, hS, e⟩ ⟨T, hT, e'⟩
    refine ⟨S ∩ T ∩ (O : Set P), Filter.inter_mem (Filter.inter_mem hS hT)
      (O.2.mem_nhdsSet.2 hg), fun y hy h₁ h₂ h₃ h₄ h₅ => ?_⟩
    have he := e y hy.1.1 hy.2 h₃
    have h₄' : g ⟨y, hy.2⟩ ∈ V' := he.symm ▸ h₄
    have hsub : (⟨_, h₄'⟩ : V') = ⟨_, h₄⟩ := Subtype.ext he
    have h₅' : g' ⟨_, h₄'⟩ ∈ V'' := by rw [hsub]; exact h₅
    refine (e' y hy.1.2 h₁ h₂ hy.2 h₄' h₅').trans (congrArg ψ (Subtype.ext ?_))
    exact congrArg g' hsub
  let f {p p' : A.HaloDiffeo A'} {q q' : B.HaloDiffeo B'} (e : p.GermRel p') (e' : q.GermRel q')
      (α : V.TwoBordism W p q) : V.TwoBordism W p' q' :=
    { α with
      corner := ⟨fun a => ⟨(α.corner.1 a).1, e.1 ▸ (α.corner.1 a).2⟩,
        fun b => ⟨(α.corner.2 b).1, e'.1 ▸ (α.corner.2 b).2⟩⟩
      germ_corner_A :=
        let ⟨θ, h₁, h₂⟩ := α.germ_corner_A
        ⟨θ, h₁, chain e.2.2 h₂⟩
      germ_corner_B :=
        let ⟨θ, h₁, h₂⟩ := α.germ_corner_B
        ⟨θ, h₁, chain e'.2.2 h₂⟩ }
  refine ⟨⟨Quot.map (f eA eB) fun _ _ h => h, Quot.map (f (symm eA) (symm eB)) fun _ _ h => h,
    ?_, ?_⟩⟩ <;> rintro ⟨α⟩ <;> rfl

/-- Every 1-cell from the monoidal unit of `Bord_{n+2}` to itself is a closed haloed manifold.
Catalogue: qt-con-bordism-bicategory-general-dimension. -/
theorem BicategoryData.boundary_hom_unit (D : BicategoryData n) :
    letI := D.bicategory
    ∀ f : D.unit.unit ⟶ D.unit.unit, (D.hom f).W.I.boundary (D.hom f).W.M = ∅ := by
  let _ := D.bicategory
  intro f
  have := D.isEmpty_unit
  exact (D.hom f).boundary_eq_empty

/-- In the identity 1-cell of `A`, each `a ∈ A` enters and leaves along a path `t ↦ Φ (a, t)`:
`ι_in a` and `ι_out a` are joined (false for the mapping cylinder of a diffeomorphism moving `a`
to another component).
Catalogue: qt-con-bordism-bicategory-general-dimension. -/
theorem BicategoryData.joined_inclIn_inclOut_id (D : BicategoryData n) (A : HaloedObject n) :
    letI := D.bicategory
    ∀ a, Joined ((D.hom (𝟙 A)).inclIn a) ((D.hom (𝟙 A)).inclOut a) := by
  let _ := D.bicategory
  intro a
  obtain ⟨Φ, h₀, h₁, -⟩ := D.isGluing.1 A
  exact ⟨⟨⟨fun t => Φ (a, t), Φ.continuous.comp (Continuous.prodMk_right a)⟩,
    h₀ a, h₁ a⟩⟩

/-- The 1-cells of `Bord_{n+2}` have one dimension more than the objects.
Catalogue: qt-con-bordism-bicategory-general-dimension. -/
theorem BicategoryData.finrank_hom (D : BicategoryData n) {X Y : HaloedObject n} :
    letI := D.bicategory
    ∀ f : X ⟶ Y, finrank ℝ (D.hom f).W.E = finrank ℝ X.X.E + 1 := by
  let _ := D.bicategory
  intro f
  exact (D.hom f).finrank_W

/-- A composite 1-cell runs from the source of `f` to the target of `g`, glued in its interior.
Catalogue: qt-con-bordism-bicategory-general-dimension. -/
theorem BicategoryData.ends_comp (D : BicategoryData n) {X Y Z : HaloedObject n} :
    letI := D.bicategory
    ∀ (f : X ⟶ Y) (g : Y ⟶ Z),
      (∀ x, D.glueFst f g ((D.hom f).inclIn x) = (D.hom (f ≫ g)).inclIn x) ∧
      (∀ z, D.glueSnd f g ((D.hom g).inclOut z) = (D.hom (f ≫ g)).inclOut z) ∧
      ∀ y, D.glueFst f g ((D.hom f).inclOut y) = D.glueSnd f g ((D.hom g).inclIn y) ∧
        D.glueFst f g ((D.hom f).inclOut y) ∉
          (D.hom (f ≫ g)).W.I.boundary (D.hom (f ≫ g)).W.M := by
  let _ := D.bicategory
  intro f g
  obtain ⟨_, _, h⟩ := D.isGluing.2.1 f g
  exact h.ends

/-- The braiding of `X` and `Y` is the swap: it joins each point of `X` in `X ⊔ Y` to the same
point in `Y ⊔ X`, and so for `Y`.
Catalogue: qt-con-bordism-bicategory-general-dimension. -/
theorem BicategoryData.joined_braiding (D : BicategoryData n) (X Y : HaloedObject n) :
    letI := D.bicategory
    (∀ x, Joined ((D.hom (D.symmetric.braiding.bApp X Y)).inclIn (D.inl X Y x))
        ((D.hom (D.symmetric.braiding.bApp X Y)).inclOut (D.inr Y X x))) ∧
      ∀ y, Joined ((D.hom (D.symmetric.braiding.bApp X Y)).inclIn (D.inr X Y y))
        ((D.hom (D.symmetric.braiding.bApp X Y)).inclOut (D.inl Y X y)) := by
  let _ := D.bicategory
  obtain ⟨σ, hl, hr, Φ, h₀, h₁, -⟩ := D.isCanonical.2.2.2.1 X Y
  refine ⟨fun x => ?_, fun y => ?_⟩
  · have e : σ.toDiffeo (D.inl X Y x) = D.inr Y X x := congrFun hl.1 x
    exact ⟨⟨⟨fun t => Φ (D.inl X Y x, t), Φ.continuous.comp (Continuous.prodMk_right _)⟩, h₀ _,
      (h₁ _).trans (by rw [e])⟩⟩
  · have e : σ.toDiffeo (D.inr X Y y) = D.inl Y X y := congrFun hr.1 y
    exact ⟨⟨⟨fun t => Φ (D.inr X Y y, t), Φ.continuous.comp (Continuous.prodMk_right _)⟩, h₀ _,
      (h₁ _).trans (by rw [e])⟩⟩

end HaloedBordism

namespace HaloedBordism.PointInterval

open SmoothManifoldCat TopologicalSpace

/-- The halo `0 ∈ ℝ ⊆ ℝ²` of the point, cooriented by `e₁` and `(e₁, e₂)`.
Catalogue: qt-def-haloed-1-bordism. -/
def pointHalo : (vecCat (EuclideanSpace ℝ (Fin 0))).HaloPair 0 where
  low := ⟨vecCat ℝ, pointLowEmb, by simp only [InteriorEmbedding.dim, finrank_self, zero_add],
    frameCoorientation pointLowEmb pointLowEmb_codim _ pointLow_frame⟩
  top := ⟨vecCat (ℝ × ℝ), pointTopEmb, by simp only [InteriorEmbedding.dim, finrank_prod,
      finrank_self, Nat.reduceAdd, zero_add],
    frameCoorientation pointTopEmb pointTopEmb_codim _ pointTop_frame⟩
  incl := ⟨topNbhd pointLowEmb, affineGerm (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)) 0,
    fun _ => by simp only [Nat.reduceAdd, pointTopEmb, ContinuousLinearEquiv.uniqueProd_apply,
      Nat.succ_eq_add_one, pointLowEmb, affineGerm, ContinuousLinearEquiv.refl_apply, add_zero,
      Prod.mk_eq_zero, and_self]⟩

/-- The point as a haloed `0`-manifold.
Catalogue: qt-def-haloed-1-bordism. -/
def point : HaloedObject 0 where
  X := vecCat (EuclideanSpace ℝ (Fin 0))
  finrank_eq := by simp only [finrank_euclideanSpace, Fintype.card_eq_zero]
  compactSpace := inferInstance
  boundaryless := inferInstance
  halo := pointHalo

/-- The halo `[0, 1] ⊆ ℝ ⊆ ℝ²` of the interval, cooriented by `e₂` in `ℝ²`.
Catalogue: qt-def-haloed-1-bordism. -/
def intervalHalo : intervalCat.HaloPair 0 where
  low := ⟨vecCat ℝ, intervalLowEmb, by simp only [InteriorEmbedding.dim, finrank_self, zero_add],
    frameCoorientation intervalLowEmb intervalLowEmb_codim _ intervalLow_frame⟩
  top := ⟨vecCat (ℝ × ℝ), intervalTopEmb, by simp only [InteriorEmbedding.dim, finrank_prod,
      finrank_self, Nat.reduceAdd, zero_add],
    frameCoorientation intervalTopEmb intervalTopEmb_codim _ intervalTop_frame⟩
  incl := ⟨topNbhd intervalLowEmb, affineGerm (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)) 0,
    fun _ => by simp only [Nat.reduceAdd, intervalTopEmb, intervalLowEmb, affineGerm,
      ContinuousLinearEquiv.refl_apply, add_zero]⟩

/-- The map of halos of the point onto the end `c` of the interval: translation by `c`.
Catalogue: qt-def-haloed-1-bordism. -/
def endHom (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) :
    pointHalo.Hom intervalHalo (fun _ => (⟨c, hc⟩ : Icc (0 : ℝ) 1)) where
  low := ⟨topNbhd pointLowEmb, affineGerm (ContinuousLinearEquiv.prodUnique ℝ ℝ
      (EuclideanSpace ℝ (Fin 0))) c,
    fun _ => by simp only [Nat.reduceAdd, intervalHalo, intervalLowEmb, affineGerm,
      ContinuousLinearEquiv.refl_apply, pointHalo, pointLowEmb,
      ContinuousLinearEquiv.uniqueProd_apply, Nat.succ_eq_add_one,
      ContinuousLinearEquiv.prodUnique_apply, add_zero, zero_add, Function.comp_apply]⟩
  top := ⟨topNbhd pointTopEmb,
    affineGerm (ContinuousLinearEquiv.prodUnique ℝ (ℝ × ℝ) (EuclideanSpace ℝ (Fin 0))) (c, 0),
    fun _ => by simp only [Nat.reduceAdd, intervalHalo, intervalTopEmb, affineGerm,
      ContinuousLinearEquiv.refl_apply, pointHalo, pointTopEmb,
      ContinuousLinearEquiv.uniqueProd_apply, Nat.succ_eq_add_one,
      ContinuousLinearEquiv.prodUnique_apply, add_zero, zero_add, Function.comp_apply]⟩
  incl_comm _ _ _ _ _ := by
    simp only [Nat.reduceAdd, intervalHalo, affineGerm, ContinuousLinearEquiv.refl_apply,
      pointHalo, Nat.succ_eq_add_one, ContinuousLinearEquiv.prodUnique_apply, add_zero]
    exact Prod.ext rfl (add_zero _)

/-- `endHom c` carries `e₁` into the interval at sign `s` whenever `s t + c ∈ [0, 1]` for small
`t > 0`.
Catalogue: qt-def-haloed-1-bordism. -/
theorem endHom_low_isNormalTo (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) (s : ℝ)
    (hs : ∃ ε > (0 : ℝ), ∀ t ∈ Ioo 0 ε, s * t + c ∈ Icc (0 : ℝ) 1) :
    (endHom c hc).low.IsNormalTo (range intervalHalo.low.emb.toFun) s := by
  obtain ⟨ε, hε, hs⟩ := hs
  intro x
  refine ⟨frameBasis pointLowEmb pointLowEmb_codim _ pointLow_frame x, rfl, fun i => ?_⟩
  refine ⟨(1 : ℝ), (frameBasis_apply pointLowEmb pointLowEmb_codim _ pointLow_frame x i).trans
    (congrArg _ (Matrix.cons_val_fin_one _ _ _)), fun t => t • (1 : ℝ) + c,
    by simp only [zero_smul, zero_add]; rfl, ?_, ?_, ε, hε,
    fun t ht => ⟨⟨_, hs t ht⟩, by simp only [smul_eq_mul, mul_one]; rfl⟩⟩
  · exact contMDiff_iff_contDiff.mpr (by fun_prop)
  · exact (mfderiv_line (1 : ℝ) c).trans (mfderiv_opens_affine ⊤
      (ContinuousLinearEquiv.prodUnique ℝ ℝ
          (EuclideanSpace ℝ (Fin 0))) c ⟨pointLowEmb.toFun x, trivial⟩ (1 : ℝ)).symm

/-- At the other sign the translation of the point onto an end carries its direction out of the
interval. -/
theorem not_endHom_low_isNormalTo {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) {s : ℝ}
    (hs : (c = 0 ∧ s = -1) ∨ (c = 1 ∧ s = 1)) :
    ¬ (endHom c hc).low.IsNormalTo (range intervalHalo.low.emb.toFun) s := by
  intro h
  obtain ⟨b, hb, hi⟩ := h (0 : EuclideanSpace ℝ (Fin 0))
  obtain ⟨v, hv, γ, h0, hγ, hd, ε, hε, hR⟩ := hi ⟨0, by
    rw [show pointHalo.low.emb.codim = 1 from pointLowEmb_codim]; exact one_pos⟩
  change ℝ at v
  change ℝ → ℝ at γ
  change γ 0 = c at h0
  obtain ⟨⟨t, ht, htl⟩, t', ht', htl'⟩ := exists_lt_of_mfderiv hγ (hd.trans
    (mfderiv_opens_affine ⊤ (ContinuousLinearEquiv.prodUnique ℝ ℝ (EuclideanSpace ℝ (Fin 0))) c
      ⟨pointLowEmb.toFun 0, trivial⟩ v)) (l := .id ℝ ℝ) (pos_of_orientation_eq pointLowEmb
      pointLowEmb_codim _ pointLow_frame hb hv (fun u => mfderiv_apply_of_subsingleton _ _ _ u)
      (by simp)) hε
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hs
  · obtain ⟨z, hz⟩ := hR t ht
    rw [neg_one_mul] at hz
    rw [h0, ← hz] at htl
    exact z.2.1.not_gt htl
  · obtain ⟨z, hz⟩ := hR t' ht'
    rw [one_mul] at hz
    rw [h0, ← hz] at htl'
    exact z.2.2.not_gt htl'

/-- `endHom c` carries `e₁` along `ℝ × {0}` into the interval at sign `s` and `e₂` to the
coorientation `e₂` of the interval in `ℝ²`.
Catalogue: qt-def-haloed-1-bordism. -/
theorem endHom_isTopNormalTo (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) (s : ℝ)
    (hs : ∃ ε > (0 : ℝ), ∀ t ∈ Ioo 0 ε, s * t + c ∈ Icc (0 : ℝ) 1) :
    (endHom c hc).IsTopNormalTo s := by
  obtain ⟨ε, hε, hs⟩ := hs
  intro x
  refine ⟨frameBasis pointTopEmb pointTopEmb_codim _ pointTop_frame x, rfl, fun i => ?_⟩
  have hv := frameBasis_apply pointTopEmb pointTopEmb_codim _ pointTop_frame x i
  generalize hj : finCongr pointTopEmb_codim i = j at hv
  have hij : i.val = j.val := by rw [← hj]; rfl
  refine ⟨_, hv, fun hi => ?_, fun hi => ?_⟩
  · obtain rfl : j = 0 := Fin.ext (hij ▸ hi)
    refine ⟨fun t => t • ((1 : ℝ), (0 : ℝ)) + (c, 0), by simp only [Nat.reduceAdd,
        intervalHalo, intervalTopEmb, zero_smul, zero_add],
      contMDiff_iff_contDiff.mpr (by fun_prop), ?_, ε, hε,
      fun t _ => ⟨⟨t + c, trivial⟩, by simp only [Nat.reduceAdd, intervalHalo, affineGerm,
        ContinuousLinearEquiv.refl_apply, add_zero, Prod.smul_mk, smul_eq_mul, mul_one,
        mul_zero, Prod.mk_add_mk]⟩,
      fun t ht => ⟨⟨_, hs t ht⟩, by simp only [Nat.reduceAdd, intervalHalo, intervalTopEmb,
        Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk, add_zero]⟩⟩
    exact (mfderiv_line _ _).trans (mfderiv_opens_affine ⊤
      (ContinuousLinearEquiv.prodUnique ℝ (ℝ × ℝ)
          (EuclideanSpace ℝ (Fin 0))) (c, 0) ⟨pointTopEmb.toFun x, trivial⟩
      ((1 : ℝ), (0 : ℝ))).symm
  · obtain rfl : j = 1 := Fin.ext (hij ▸ hi)
    refine ⟨frameBasis intervalTopEmb intervalTopEmb_codim _ intervalTop_frame _, rfl,
      fun j' => ?_⟩
    refine (frameBasis_apply intervalTopEmb intervalTopEmb_codim _ intervalTop_frame _ j').trans
      (congrArg _ (Eq.trans ?_ (mfderiv_opens_affine ⊤
        (ContinuousLinearEquiv.prodUnique ℝ (ℝ × ℝ)
            (EuclideanSpace ℝ (Fin 0))) (c, 0) ⟨pointTopEmb.toFun x, trivial⟩
        ((0 : ℝ), (1 : ℝ))).symm))
    simp only [Matrix.cons_val_fin_one, ContinuousLinearEquiv.prodUnique_apply]

/-- The interval `[0, 1] ⊆ ℝ ⊆ ℝ²` as a haloed 1-bordism from the point to itself: in-end `0`,
out-end `1`, `f_in` and `f_out` the translations by `0` and `e₁`.
Catalogue: qt-def-haloed-1-bordism. -/
def interval : HaloedBordism point point where
  W := intervalCat
  finrank_eq := by simp only [finrank_euclideanSpace, Fintype.card_unique, zero_add]
  compactSpace := inferInstance
  halo := intervalHalo
  inclIn _ := ⟨0, by simp only [mem_Icc, Std.le_refl, zero_le_one, and_self]⟩
  inclOut _ := ⟨1, by simp only [mem_Icc, zero_le_one, Std.le_refl, and_self]⟩
  injective := ⟨fun _ _ _ => Subsingleton.elim (α := (EuclideanSpace ℝ (Fin 0))) _ _,
    fun _ _ _ => Subsingleton.elim (α := (EuclideanSpace ℝ (Fin 0))) _ _⟩
  disjoint_range := by
    rw [Set.disjoint_iff]
    rintro _ ⟨⟨_, rfl⟩, ⟨_, h⟩⟩
    exact zero_ne_one (congrArg Subtype.val h).symm
  range_union := by
    have : Nonempty point.X.M := ⟨(0 : (EuclideanSpace ℝ (Fin 0)))⟩
    rw [range_const, range_const, boundary_Icc, insert_eq]
    rfl
  idIn := endHom 0 (by simp only [mem_Icc, Std.le_refl, zero_le_one, and_self])
  idIn_normal := endHom_low_isNormalTo 0 _ 1
    ⟨1, one_pos, fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  idIn_top_normal := endHom_isTopNormalTo 0 _ 1
    ⟨1, one_pos, fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  idOut := endHom 1 (by simp only [mem_Icc, zero_le_one, Std.le_refl, and_self])
  idOut_normal := endHom_low_isNormalTo 1 _ (-1)
    ⟨1, one_pos, fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩
  idOut_top_normal := endHom_isTopNormalTo 1 _ (-1)
    ⟨1, one_pos, fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩

end HaloedBordism.PointInterval

namespace HaloedBordism

open PointInterval in
/-- Test (Pstrągowski, Fig. 10): the interval is a haloed 1-bordism from the point to itself,
so `HaloedBordism`, with its coorientation conditions at both levels, is inhabited with nonempty
ends.
Catalogue: qt-def-haloed-1-bordism. -/
theorem exists_interval_point_point : ∃ (P : HaloedObject 0) (V : HaloedBordism P P),
    Nonempty (Unique P.X.M) ∧ Nonempty (V.W.M ≃ₜ unitInterval) :=
  ⟨point, interval, ⟨inferInstanceAs (Unique (EuclideanSpace ℝ (Fin 0)))⟩, ⟨Homeomorph.refl _⟩⟩

end HaloedBordism

namespace HaloedBordism.PointInterval

open SmoothManifoldCat TopologicalSpace

/-- The inclusion `[0, 1] ⊆ ℝ ⊆ ℝ²` of the interval's halo, as a germ of `ℝ` into `ℝ²`.
Catalogue: qt-def-haloed-1-bordism. -/
def intervalInclGerm :
    intervalHalo.low.Germ intervalHalo.top.Y intervalHalo.top.emb.toFun :=
  intervalHalo.incl

/-- The in-end map of halos of the interval: the halo `0 ∈ ℝ ⊆ ℝ²` of the point translated onto
the end `0` of `[0, 1] ⊆ ℝ ⊆ ℝ²` (Pstrągowski Fig. 10, `f_in`).
Catalogue: qt-def-haloed-1-bordism. -/
def inEndHom : pointHalo.Hom intervalHalo
    (fun _ => (⟨0, by simp only [mem_Icc, le_refl, zero_le_one, and_self]⟩ : Icc (0 : ℝ) 1)) :=
  endHom 0 _

/-- The identity isomorphism of the haloed point: the degenerate witness of `HaloDiffeo` (every
structure map is an identity).
Catalogue: qt-con-symmetric-monoidal-pseudo-double-category-data-underlying-bo. -/
def pointHaloDiffeo : point.HaloDiffeo point :=
  HaloedObject.HaloDiffeo.refl point

/-- The doubling `v ↦ 2 v` of `E`, read on `E × (EuclideanSpace ℝ (Fin 0))`.
Catalogue: qt-con-symmetric-monoidal-pseudo-double-category-data-underlying-bo. -/
def doubling (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : (E ×
    (EuclideanSpace ℝ (Fin 0))) ≃L[ℝ] E :=
  (ContinuousLinearEquiv.prodUnique ℝ E (EuclideanSpace ℝ (Fin 0))).trans
    (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 : ℝ) two_ne_zero))

/-- `doubling E` sends `(v, 0)` to `2 v`.
Catalogue: qt-con-symmetric-monoidal-pseudo-double-category-data-underlying-bo. -/
theorem doubling_apply (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) :
    doubling E (v, 0) = (2 : ℝ) • v := rfl

/-- Doubling every vector of a basis preserves its orientation.
Catalogue: qt-con-symmetric-monoidal-pseudo-double-category-data-underlying-bo. -/
theorem orientation_unitsSMul_two {ι M : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup M]
    [Module ℝ M] (e : Basis ι ℝ M) :
    (e.unitsSMul fun _ => Units.mk0 (2 : ℝ) two_ne_zero).orientation = e.orientation :=
  ((e.orientation_eq_iff_det_pos _).2 (by
    rw [e.det_unitsSMul_self]
    exact Finset.prod_pos fun _ _ => two_pos)).symm

/-- The doubled `frameBasis` is the class of the doubled frame.
Catalogue: qt-con-symmetric-monoidal-pseudo-double-category-data-underlying-bo. -/
theorem frameBasis_unitsSMul_two {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {X : SmoothManifoldCat} (e : InteriorEmbedding X (vecCat E'))
    {k : ℕ} (hk : e.codim = k) (w : Fin k → E') (hw : IsNormalFrame e w) (x : X.M)
    (i : Fin e.codim) :
    (frameBasis e hk w hw x).unitsSMul (fun _ => Units.mk0 (2 : ℝ) two_ne_zero) i =
      Submodule.Quotient.mk ((2 : ℝ) • w (finCongr hk i)) := by
  rw [Basis.unitsSMul_apply, frameBasis_apply]
  change (2 : ℝ) • (Submodule.Quotient.mk (w (finCongr hk i)) : e.normalSpace x) = _
  exact (Submodule.Quotient.mk_smul _ _ _).symm

/-- The germ `x ↦ 2 x` of the halation `0 ∈ ℝ` of the point, over the identity.
Catalogue: qt-con-symmetric-monoidal-pseudo-double-category-data-underlying-bo. -/
def doublingLow : pointHalo.low.Germ pointHalo.low.Y (pointHalo.low.emb.toFun ∘ id) :=
  ⟨topNbhd pointLowEmb, affineGerm (doubling ℝ) 0, fun _ => by
    simp only [Nat.reduceAdd, pointHalo, pointLowEmb, ContinuousLinearEquiv.uniqueProd_apply,
      Nat.succ_eq_add_one, affineGerm, ContinuousLinearEquiv.refl_apply, doubling_apply,
      smul_eq_mul, add_zero, mul_zero, Function.comp_apply]⟩

/-- The germ `v ↦ 2 v` of the halation `0 ∈ ℝ²` of the point, over the identity.
Catalogue: qt-con-symmetric-monoidal-pseudo-double-category-data-underlying-bo. -/
def doublingTop : pointHalo.top.Germ pointHalo.top.Y (pointHalo.top.emb.toFun ∘ id) :=
  ⟨topNbhd pointTopEmb, affineGerm (doubling (ℝ × ℝ)) 0, fun _ => by
    simp only [Nat.reduceAdd, pointHalo, pointTopEmb, ContinuousLinearEquiv.uniqueProd_apply,
      Nat.succ_eq_add_one, affineGerm, ContinuousLinearEquiv.refl_apply, doubling_apply,
      add_zero, smul_zero, Function.comp_apply]⟩

/-- The map of halos of the point to itself by the germs `x ↦ 2 x` on `ℝ` and `v ↦ 2 v` on `ℝ²`;
it commutes with the inclusion `x ↦ (x, 0)`.
Catalogue: qt-con-symmetric-monoidal-pseudo-double-category-data-underlying-bo. -/
def doublingHom : pointHalo.Hom pointHalo id where
  low := doublingLow
  top := doublingTop
  incl_comm _ _ _ _ _ := by
    simp only [Nat.reduceAdd, pointHalo, Nat.succ_eq_add_one, affineGerm,
      ContinuousLinearEquiv.refl_apply, Function.comp_id, doublingTop, doubling_apply, add_zero,
      doublingLow, smul_eq_mul]
    exact Prod.ext rfl (mul_zero _)

/-- The doubling germs preserve the coorientations `e₁` of `0 ∈ ℝ` and `(e₁, e₂)` of `0 ∈ ℝ²`.
Catalogue: qt-con-symmetric-monoidal-pseudo-double-category-data-underlying-bo. -/
theorem doublingHom_preservesCoorientation : doublingHom.PreservesCoorientation := by
  constructor
  · intro x
    let e := frameBasis pointLowEmb pointLowEmb_codim _ pointLow_frame x
    refine ⟨e, e.unitsSMul fun _ => Units.mk0 (2 : ℝ) two_ne_zero, rfl,
      orientation_unitsSMul_two e, fun i j hij => ?_⟩
    obtain rfl : i = j := Fin.ext hij
    refine ⟨_, frameBasis_apply pointLowEmb pointLowEmb_codim _ pointLow_frame x i, ?_⟩
    refine (frameBasis_unitsSMul_two pointLowEmb pointLowEmb_codim _ pointLow_frame x i).trans ?_
    exact congrArg _ (mfderiv_opens_affine ⊤ (doubling ℝ) 0 ⟨pointLowEmb.toFun x, trivial⟩ _).symm
  · intro x
    let e := frameBasis pointTopEmb pointTopEmb_codim _ pointTop_frame x
    refine ⟨e, e.unitsSMul fun _ => Units.mk0 (2 : ℝ) two_ne_zero, rfl,
      orientation_unitsSMul_two e, fun i j hij => ?_⟩
    obtain rfl : i = j := Fin.ext hij
    refine ⟨_, frameBasis_apply pointTopEmb pointTopEmb_codim _ pointTop_frame x i, ?_⟩
    refine (frameBasis_unitsSMul_two pointTopEmb pointTopEmb_codim _ pointTop_frame x i).trans ?_
    exact congrArg _
      (mfderiv_opens_affine ⊤ (doubling (ℝ × ℝ)) 0 ⟨pointTopEmb.toFun x, trivial⟩ _).symm

/-- The automorphism of the haloed point by the positive scalings `x ↦ 2 x` on `ℝ` and `v ↦ 2 v`
on `ℝ²` of its halo: a morphism of `(Bord₂)₀` other than the identity (`not_germRel_pointDoubling`).
Catalogue: qt-con-symmetric-monoidal-pseudo-double-category-data-underlying-bo. -/
def pointDoubling : point.HaloDiffeo point :=
  ⟨Diffeomorph.refl _ _ _, doublingHom, doublingHom_preservesCoorientation⟩

/-- The doubling automorphism of the haloed point is not germ-equal to its identity: the germs
`x ↦ 2 x` and `x ↦ x` differ at every `x ≠ 0` near the point.
Catalogue: qt-con-symmetric-monoidal-pseudo-double-category-data-underlying-bo. -/
theorem not_germRel_pointDoubling :
    ¬ pointDoubling.GermRel (HaloedObject.HaloDiffeo.refl point) := by
  rintro ⟨-, ⟨-, -, O, hO, hEq⟩, -⟩
  have hO' : O ∈ nhds (0 : ℝ) := mem_nhdsSet_iff_forall.1 hO _ ⟨(0 : (EuclideanSpace ℝ (Fin 0))), by
    simp only [point, pointHalo, Nat.reduceAdd, pointLowEmb,
      ContinuousLinearEquiv.uniqueProd_apply, Nat.succ_eq_add_one, add_zero]⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hO'
  have hy : ε / 2 ∈ O := hball (by
    rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos (half_pos hε)]
    linarith)
  have := hEq (ε / 2) hy trivial (by
    show ε / 2 ∈ 𝓘(ℝ, ℝ).interior ℝ
    simp only [ModelWithCorners.interior_eq_univ, mem_univ])
  change (2 : ℝ) • (ε / 2) + 0 = ε / 2 at this
  rw [smul_eq_mul, add_zero] at this
  linarith

/-- `(Bord₂)₀` has an automorphism of the haloed point other than the identity: some `HaloDiffeo`
of the point is not germ-equal to `HaloDiffeo.refl point`.
Catalogue: qt-con-symmetric-monoidal-pseudo-double-category-data-underlying-bo. -/
theorem exists_not_germRel_refl :
    ∃ p : point.HaloDiffeo point, ¬ p.GermRel (HaloedObject.HaloDiffeo.refl point) :=
  ⟨pointDoubling, not_germRel_pointDoubling⟩

/-- The haloed interval from the point to itself as a 1-cell of `(Bord₂)₁`: Pstrągowski §4.1,
Figure 10 (pdf p. 47), where the interval is drawn as a bordism from the point to the point.
Catalogue: qt-con-symmetric-monoidal-pseudo-double-category-data-underlying-bo. -/
def intervalCell : Cell 0 := ⟨point, point, interval⟩

/-- The plane `pt × ℝ²` with the product model: the halo of the square `I × I`.
Catalogue: qt-def-haloed-2-bordism. -/
abbrev planeCat : SmoothManifoldCat where
  E := (EuclideanSpace ℝ (Fin 0)) × (ℝ × ℝ)
  H := ModelProd (EuclideanSpace ℝ (Fin 0)) (ℝ × ℝ)
  I := 𝓘(ℝ, (EuclideanSpace ℝ (Fin 0))).prod 𝓘(ℝ, ℝ × ℝ)
  M := (EuclideanSpace ℝ (Fin 0)) × (ℝ × ℝ)

/-- The square `I × I ⊆ pt × ℝ²`, the identity 2-bordism of the haloed interval.
Catalogue: qt-def-haloed-2-bordism. -/
def square : Set planeCat.M := {p | p.2.1 ∈ Icc (0 : ℝ) 1 ∧ p.2.2 ∈ Icc (0 : ℝ) 1}

/-- The vertical germ along the in-side `pt × {0} × I` of the identity 2-bordism `I × I` of the
haloed interval (Schommer-Pries, Definition 3.38, p. 227; the haloed 2-bordisms of Proposition
3.40's proof, p. 229, carry such germs along `Y_in × I`): the germ is the identity of the halo
`pt × ℝ²` of the square, its `+x` coorientation pointing into the square.
Catalogue: qt-def-haloed-2-bordism. -/
def squareInGerm : point.VerticalGerm planeCat (fun p => (p.1, ((0 : ℝ), (p.2 : ℝ)))) square 1 where
  nbhd := ⊤
  mem_nbhd _ _ := trivial
  toEmb := ⟨Subtype.val, IsSmoothEmbedding.of_opens (I := planeCat.I) (M := planeCat.M) (n := ∞) ⊤,
    by simp only [ModelWithCorners.interior_eq_univ, subset_univ]⟩
  apply_zero _ _ := rfl
  mem _ t := ⟨1, one_pos, fun r hr _ =>
    ⟨⟨by simpa only [one_mul] using hr.1.le, by simpa only [one_mul] using hr.2.le⟩, t.2⟩⟩

/-- The inclusion of the plane points into the square along its left side: it is no vertical germ
of the sign `-1` there. -/
theorem verticalGerm_toFun_ne_val (ψ : point.VerticalGerm planeCat
    (fun p => (p.1, ((0 : ℝ), (p.2 : ℝ)))) square (-1)) : ψ.toEmb.toFun ≠ Subtype.val := by
  intro h
  obtain ⟨ε, hε, H⟩ := ψ.mem (0 : EuclideanSpace ℝ (Fin 0)) 0
  have hc : Continuous fun r : ℝ => ((0 : EuclideanSpace ℝ (Fin 0)),
      (-1 * r, ((0 : unitInterval) : ℝ))) := by fun_prop
  have h₀ : ∀ᶠ r in nhdsWithin (0 : ℝ) (Ioi 0), ((0 : EuclideanSpace ℝ (Fin 0)),
      (-1 * r, ((0 : unitInterval) : ℝ))) ∈ ψ.nbhd :=
    nhdsWithin_le_nhds (hc.continuousAt.preimage_mem_nhds (ψ.nbhd.2.mem_nhds (by
      simp only [mul_zero]
      exact ψ.mem_nbhd (0 : EuclideanSpace ℝ (Fin 0)) 0)))
  obtain ⟨r, h₂, h₃⟩ := (h₀.and (Ioo_mem_nhdsGT hε)).exists
  have h₁ := H r h₃ h₂
  rw [h] at h₁
  linarith [h₁.1.1, h₃.1]

end HaloedBordism.PointInterval

namespace HaloedBordism.EmptyBordism

open SmoothManifoldCat TopologicalSpace

/-- A map out of an empty manifold is a smooth closed embedding.
Catalogue: qt-def-haloed-2-bordism. -/
theorem isSmoothClosedEmbedding_of_isEmpty {X Y : SmoothManifoldCat} [IsEmpty X.M]
    (f : X.M → Y.M) : Bordism.IsSmoothClosedEmbedding X.I Y.I f :=
  ⟨fun x => isEmptyElim x, ⟨(isSmoothEmbedding_of_isEmpty f).isEmbedding,
    by rw [range_eq_empty f]; exact isClosed_empty⟩, fun x => isEmptyElim x⟩

/-- The map of empty halos.
Catalogue: qt-def-haloed-2-bordism. -/
def emptyHaloHom {X Y : SmoothManifoldCat} [IsEmpty X.M] {n : ℕ} (hY : Y.HaloPair n)
    (φ : X.M → Y.M) : (emptyHaloPair X n).Hom hY φ :=
  ⟨emptyGerm _ _ _, emptyGerm _ _ _, fun _ h₁ => h₁.elim⟩

/-- The empty haloed `0`-manifold.
Catalogue: qt-def-haloed-2-bordism. -/
def emptyObj : HaloedObject 0 := emptyHaloed 0

instance : IsEmpty emptyObj.X.M := inferInstanceAs (IsEmpty Empty)

/-- The empty haloed 1-bordism from the empty haloed `0`-manifold to itself.
Catalogue: qt-def-haloed-2-bordism. -/
def emptyBord : HaloedBordism emptyObj emptyObj where
  W := emptyCat 1
  finrank_eq := finrank_euclideanSpace_fin
  compactSpace := inferInstanceAs (CompactSpace Empty)
  halo := emptyHaloPair (emptyCat 1) 0
  inclIn := isEmptyElim
  inclOut := isEmptyElim
  injective := ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩
  disjoint_range := Set.disjoint_left.2 fun _ ⟨x, _⟩ => isEmptyElim x
  range_union := by ext x; exact isEmptyElim x
  idIn := emptyHaloHom _ _
  idIn_normal x := isEmptyElim x
  idIn_top_normal x := isEmptyElim x
  idOut := emptyHaloHom _ _
  idOut_normal x := isEmptyElim x
  idOut_top_normal x := isEmptyElim x

instance : IsEmpty emptyBord.W.M := inferInstanceAs (IsEmpty Empty)

/-- The empty vertical germ of the empty haloed `0`-manifold.
Catalogue: qt-def-haloed-2-bordism. -/
def emptyVerticalGerm (Y : SmoothManifoldCat) (f : emptyObj.X.M × unitInterval → Y.M)
    (R : Set Y.M) (s : ℝ) : emptyObj.VerticalGerm Y f R s where
  nbhd := ⊤
  mem_nbhd a := isEmptyElim a
  toEmb := ⟨fun (p : (⊤ : Opens (emptyObj.X.M × (ℝ × ℝ)))) => isEmptyElim p.1.1,
    @isSmoothEmbedding_of_isEmpty _ _
      ⟨fun (p : (⊤ : Opens (emptyObj.X.M × (ℝ × ℝ)))) => isEmptyElim p.1.1⟩ _,
    fun _ ⟨p, _⟩ => isEmptyElim p.1.1⟩
  apply_zero a := isEmptyElim a
  mem a := isEmptyElim a

/-- The empty haloed 2-bordism from the empty haloed 1-bordism to itself, untwisted: the
degenerate witness of `TwoBordism`.
Catalogue: qt-def-haloed-2-bordism. -/
def emptyTwoBordism : emptyBord.TwoBordism emptyBord (HaloedObject.HaloDiffeo.refl emptyObj)
    (HaloedObject.HaloDiffeo.refl emptyObj) where
  S := emptyCat 2
  finrank_eq := finrank_euclideanSpace_fin
  compactSpace := inferInstanceAs (CompactSpace Empty)
  halo := emptyHalation (emptyCat 2) 2
  gV := isEmptyElim
  gW := isEmptyElim
  fA p := isEmptyElim p.1
  fB p := isEmptyElim p.1
  isEmbedding := ⟨isSmoothClosedEmbedding_of_isEmpty _, isSmoothClosedEmbedding_of_isEmpty _,
    @isSmoothClosedEmbedding_of_isEmpty ⟨_, _, _, emptyObj.X.M × unitInterval⟩ _
      ⟨fun p => isEmptyElim p.1⟩ _,
    @isSmoothClosedEmbedding_of_isEmpty ⟨_, _, _, emptyObj.X.M × unitInterval⟩ _
      ⟨fun p => isEmptyElim p.1⟩ _⟩
  disjoint := ⟨Set.disjoint_left.2 fun _ ⟨x, _⟩ => isEmptyElim x,
    Set.disjoint_left.2 fun _ ⟨p, _⟩ => isEmptyElim p.1⟩
  union_eq := by ext x; exact isEmptyElim x
  inter_eq := by ext x; exact isEmptyElim x
  corner := ⟨fun a => isEmptyElim a, fun b => isEmptyElim b⟩
  germV := emptyGerm _ _ _
  germV_normal x := isEmptyElim x
  germW := emptyGerm _ _ _
  germW_normal x := isEmptyElim x
  germA := emptyVerticalGerm _ _ _ _
  germB := emptyVerticalGerm _ _ _ _
  germ_corner_A := ⟨emptyGerm _ _ _, ⟨univ, Filter.univ_mem, fun _ _ h₁ => h₁.elim⟩,
    ⟨univ, Filter.univ_mem, fun _ _ h₁ => h₁.elim⟩⟩
  germ_corner_B := ⟨emptyGerm _ _ _, ⟨univ, Filter.univ_mem, fun _ _ h₁ => h₁.elim⟩,
    ⟨univ, Filter.univ_mem, fun _ _ h₁ => h₁.elim⟩⟩

end HaloedBordism.EmptyBordism

namespace HaloedBordism.IdSquare

open Topology TopologicalSpace SmoothManifoldCat PointInterval

/-- The square `[0, 1]²` as a manifold with corners.
Catalogue: qt-def-haloed-2-bordism. -/
abbrev squareCat : SmoothManifoldCat where
  E := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)
  H := ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace 1)
  I := (𝓡∂ 1).prod (𝓡∂ 1)
  M := Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1

/-- The end `0` of `[0, 1]`.
Catalogue: qt-def-haloed-2-bordism. -/
def i₀ : Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.2 zero_le_one⟩

/-- The end `1` of `[0, 1]`.
Catalogue: qt-def-haloed-2-bordism. -/
def i₁ : Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.2 zero_le_one⟩

/-- `p ↦ p.2 + c` on an open subset of `pt × ℝ²` (product model) is a smooth embedding.
Catalogue: qt-def-haloed-2-bordism. -/
theorem isSmoothEmbedding_snd_add (U : Opens ((EuclideanSpace ℝ (Fin 0)) × (ℝ × ℝ))) (c : ℝ × ℝ) :
    IsSmoothEmbedding (𝓘(ℝ, (EuclideanSpace ℝ (Fin 0))).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun p : U => (p : (EuclideanSpace ℝ (Fin 0)) × (ℝ × ℝ)).2 + c) := by
  have h := isSmoothEmbedding_opens_affine (F := (EuclideanSpace ℝ (Fin 0))) U
    ((ContinuousLinearEquiv.prodUnique ℝ ((EuclideanSpace ℝ (Fin 0)) × (ℝ × ℝ))
        (EuclideanSpace ℝ (Fin 0))).trans
      (ContinuousLinearEquiv.uniqueProd ℝ (ℝ × ℝ) (EuclideanSpace ℝ (Fin 0)))) c
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod (H :=
      (EuclideanSpace ℝ (Fin 0))) (H' := ℝ × ℝ)] at h
  exact h

/-- `y ↦ (0, y)` from an open subset of `ℝ²` into `pt × ℝ²` (product model) is a smooth
embedding.
Catalogue: qt-def-haloed-2-bordism. -/
theorem isSmoothEmbedding_zero_prod (U : Opens (ℝ × ℝ)) :
    IsSmoothEmbedding 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, (EuclideanSpace ℝ (Fin 0))).prod 𝓘(ℝ, ℝ × ℝ)) ∞
      (fun y : U => ((0 : (EuclideanSpace ℝ (Fin 0))), (y : ℝ × ℝ))) := by
  have h := isSmoothEmbedding_opens_affine (F := (EuclideanSpace ℝ (Fin 0))) U
    ((ContinuousLinearEquiv.prodUnique ℝ (ℝ × ℝ) (EuclideanSpace ℝ (Fin 0))).trans
      (ContinuousLinearEquiv.uniqueProd ℝ (ℝ × ℝ) (EuclideanSpace ℝ (Fin 0))).symm) 0
  rw [modelWithCornersSelf_prod (E := (EuclideanSpace ℝ (Fin 0))) (F := ℝ × ℝ),
    ← chartedSpaceSelf_prod (H := (EuclideanSpace ℝ (Fin 0))) (H' := ℝ × ℝ)] at h
  have hfun : (fun y : U => ((0 : (EuclideanSpace ℝ (Fin 0))), (y : ℝ × ℝ))) = fun y : U =>
      ((ContinuousLinearEquiv.prodUnique ℝ (ℝ × ℝ) (EuclideanSpace ℝ (Fin 0))).trans
        (ContinuousLinearEquiv.uniqueProd ℝ (ℝ × ℝ) (EuclideanSpace ℝ (Fin 0))).symm)
          ((y : ℝ × ℝ), (0 : (EuclideanSpace ℝ (Fin 0)))) + 0 := by
    funext y
    refine Prod.ext (Subsingleton.elim _ _) ?_
    simp
  rw [hfun]
  exact h

/-- The inclusion `[0, 1]² ⊆ ℝ²` is a smooth embedding.
Catalogue: qt-def-haloed-2-bordism. -/
theorem isSmoothEmbedding_square :
    IsSmoothEmbedding ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 => ((p.1 : ℝ), (p.2 : ℝ))) := by
  have h := (isSmoothEmbedding_subtypeVal_Icc (x := (0 : ℝ)) (y := 1) (n := ∞)).prodMap
    (isSmoothEmbedding_subtypeVal_Icc (x := (0 : ℝ)) (y := 1) (n := ∞))
  rw [← modelWithCornersSelf_prod (E := ℝ) (F := ℝ),
    chartedSpaceSelf_prod (H := ℝ) (H' := ℝ)] at h
  exact h

/-- A horizontal edge `z ↦ (z, c)` of the square is a smooth closed embedding.
Catalogue: qt-def-haloed-2-bordism. -/
theorem isSmoothClosedEmbedding_horizontal (c : Icc (0 : ℝ) 1) :
    Bordism.IsSmoothClosedEmbedding (𝓡∂ 1) ((𝓡∂ 1).prod (𝓡∂ 1))
      (fun z : Icc (0 : ℝ) 1 => (z, c)) := by
  refine ⟨contMDiff_id.prodMk contMDiff_const,
    (continuous_id.prodMk continuous_const).isClosedEmbedding
      (fun _ _ h => congrArg Prod.fst h), fun z => ?_⟩
  rw [show (fun z : Icc (0 : ℝ) 1 => (z, c)) = fun y => (id y, c) from rfl,
    ((hasMFDerivAt_id (I := 𝓡∂ 1) z).prodMk
    (hasMFDerivAt_const (I := 𝓡∂ 1) (I' := 𝓡∂ 1) c z)).mfderiv]
  intro u w h
  exact (Prod.ext_iff.1 h).1

/-- A vertical edge `(a, t) ↦ (c, t)` of the square is a smooth closed embedding.
Catalogue: qt-def-haloed-2-bordism. -/
theorem isSmoothClosedEmbedding_vertical (c : Icc (0 : ℝ) 1) :
    Bordism.IsSmoothClosedEmbedding (𝓘(ℝ,
        (EuclideanSpace ℝ (Fin 0))).prod (𝓡∂ 1)) ((𝓡∂ 1).prod (𝓡∂ 1))
      (fun p : (EuclideanSpace ℝ (Fin 0)) × unitInterval => (c, p.2)) := by
  refine ⟨contMDiff_const.prodMk contMDiff_snd,
    (continuous_const.prodMk continuous_snd).isClosedEmbedding
      (fun _ _ h => Prod.ext (Subsingleton.elim _ _) (Prod.ext_iff.1 h).2), fun p => ?_⟩
  rw [mfderiv_prodMk mdifferentiableAt_const mdifferentiableAt_snd, mfderiv_snd]
  intro u w h
  exact Prod.ext (Subsingleton.elim (α := (EuclideanSpace ℝ (Fin 0))) _ _) (Prod.ext_iff.1 h).2

/-- The four edges of the square cover its boundary.
Catalogue: qt-def-haloed-2-bordism. -/
theorem square_union_eq :
    range (fun z : Icc (0 : ℝ) 1 => (z, i₀)) ∪ range (fun z : Icc (0 : ℝ) 1 => (z, i₁)) ∪
      (range (fun p : (EuclideanSpace ℝ (Fin 0)) × unitInterval => (i₀, p.2)) ∪
        range (fun p : (EuclideanSpace ℝ (Fin 0)) × unitInterval => (i₁, p.2))) =
      squareCat.I.boundary squareCat.M := by
  have hb : squareCat.I.boundary squareCat.M = univ ×ˢ {i₀, i₁} ∪ {i₀, i₁} ×ˢ univ := by
    rw [ModelWithCorners.boundary_prod, boundary_Icc]
    rfl
  rw [hb]
  ext ⟨u, t⟩
  simp only [mem_union, mem_range, Prod.mk.injEq, mem_prod, mem_univ, mem_insert_iff,
    mem_singleton_iff, true_and, and_true, Prod.exists, exists_eq_left, exists_const]
  aesop

/-- The horizontal and vertical edges of the square meet in its corners.
Catalogue: qt-def-haloed-2-bordism. -/
theorem square_inter_eq :
    (range (fun z : Icc (0 : ℝ) 1 => (z, i₀)) ∪ range (fun z : Icc (0 : ℝ) 1 => (z, i₁))) ∩
      (range (fun p : (EuclideanSpace ℝ (Fin 0)) × unitInterval => (i₀, p.2)) ∪
        range (fun p : (EuclideanSpace ℝ (Fin 0)) × unitInterval => (i₁, p.2))) =
      (fun z : Icc (0 : ℝ) 1 => (z, i₀)) '' (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) ∪
        (fun z : Icc (0 : ℝ) 1 => (z, i₁)) '' (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) := by
  rw [boundary_Icc]
  ext ⟨u, t⟩
  simp only [mem_union, mem_inter_iff, mem_range, mem_image, Prod.mk.injEq, mem_insert_iff,
    mem_singleton_iff, Prod.exists, exists_eq_left, exists_const, exists_eq_right]
  have h₀ : (⊥ : Icc (0 : ℝ) 1) = i₀ := rfl
  have h₁ : (⊤ : Icc (0 : ℝ) 1) = i₁ := rfl
  rw [h₀, h₁]
  aesop

/-- The inclusion `[0, 1]² ⊆ ℝ²`.
Catalogue: qt-def-haloed-2-bordism. -/
def squareEmb : InteriorEmbedding squareCat (vecCat (ℝ × ℝ)) :=
  ⟨fun p => ((p.1 : ℝ), (p.2 : ℝ)), isSmoothEmbedding_square,
    by simp only [ModelWithCorners.interior_eq_univ, subset_univ]⟩

/-- The square has codimension `0` in `ℝ²`.
Catalogue: qt-def-haloed-2-bordism. -/
theorem squareEmb_codim : squareEmb.codim = 0 := by
  simp only [InteriorEmbedding.codim, InteriorEmbedding.dim, finrank_prod, finrank_self,
    finrank_euclideanSpace, Fintype.card_unique, Nat.reduceAdd, tsub_self]

/-- The empty frame is a normal frame of `[0, 1]² ⊆ ℝ²`: its differential is onto, also at the
corners.
Catalogue: qt-def-haloed-2-bordism. -/
theorem square_frame : IsNormalFrame squareEmb (Fin.elim0 : Fin 0 → ℝ × ℝ) := by
  refine isNormalFrame_of _ _ (fun x c u hu => Subsingleton.elim _ _)
    (fun p v => ⟨Fin.elim0, (v.1 • (1 : TangentSpace (𝓡∂ 1) p.1),
      v.2 • (1 : TangentSpace (𝓡∂ 1) p.2)), ?_⟩)
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  have hd : ∀ z : Icc (0 : ℝ) 1, MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) Subtype.val z := fun z =>
    (contMDiff_subtypeVal_Icc (n := ∞)).mdifferentiableAt
      (by simp only [ne_eq, WithTop.coe_eq_zero, ENat.top_ne_zero, not_false_eq_true])
  have hf := (hd p.1).hasMFDerivAt.comp p (hasMFDerivAt_fst (I := 𝓡∂ 1) (I' := 𝓡∂ 1) p)
  have hg := (hd p.2).hasMFDerivAt.comp p (hasMFDerivAt_snd (I := 𝓡∂ 1) (I' := 𝓡∂ 1) p)
  have hD : HasMFDerivAt ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℝ) squareEmb.toFun p
      (((mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) Subtype.val p.1).comp
          (ContinuousLinearMap.fst ℝ (TangentSpace (𝓡∂ 1) p.1) (TangentSpace (𝓡∂ 1) p.2))).prod
        ((mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) Subtype.val p.2).comp
          (ContinuousLinearMap.snd ℝ (TangentSpace (𝓡∂ 1) p.1) (TangentSpace (𝓡∂ 1) p.2)))) :=
    ⟨hf.1.prodMk hg.1, hf.2.prodMk hg.2⟩
  rw [hD.mfderiv]
  have h₁ := mfderiv_subtypeVal_Icc_smul_one p.1 v.1
  have h₂ := mfderiv_subtypeVal_Icc_smul_one p.2 v.2
  exact Prod.ext h₁.symm h₂.symm

/-- The halo `[0, 1]² ⊆ ℝ²` of the square (codimension `0`).
Catalogue: qt-def-haloed-2-bordism. -/
def squareHalo : squareCat.CoorientedHalation 2 :=
  ⟨vecCat (ℝ × ℝ), squareEmb, by simp only [InteriorEmbedding.dim, finrank_prod, finrank_self,
      Nat.reduceAdd],
    frameCoorientation squareEmb squareEmb_codim _ square_frame⟩

/-- The germ of the halo `ℝ²` of the interval along the edge `I × {c}` of the square: the
translation by `(0, c)`.
Catalogue: qt-def-haloed-2-bordism. -/
def edgeGerm (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) :
    intervalHalo.top.Germ squareHalo.Y
      (squareHalo.emb.toFun ∘ fun z => (z, (⟨c, hc⟩ : Icc (0 : ℝ) 1))) :=
  ⟨topNbhd intervalTopEmb, affineGerm (ContinuousLinearEquiv.prodUnique ℝ (ℝ × ℝ)
      (EuclideanSpace ℝ (Fin 0))) (0, c),
    fun _ => by
      simp [affineGerm, intervalHalo, intervalTopEmb, squareHalo, squareEmb]⟩

/-- `edgeGerm c` carries the coorientation `e₂` of the interval into the square at sign `s`
whenever `s t + c ∈ [0, 1]` for small `t > 0`.
Catalogue: qt-def-haloed-2-bordism. -/
theorem edgeGerm_isNormalTo (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) (s : ℝ)
    (hs : ∃ ε > (0 : ℝ), ∀ t ∈ Ioo 0 ε, s * t + c ∈ Icc (0 : ℝ) 1) :
    (edgeGerm c hc).IsNormalTo (range squareHalo.emb.toFun) s := by
  obtain ⟨ε, hε, hs⟩ := hs
  intro x
  refine ⟨frameBasis intervalTopEmb intervalTopEmb_codim _ intervalTop_frame x, rfl, fun i => ?_⟩
  refine ⟨((0 : ℝ), (1 : ℝ)),
    (frameBasis_apply intervalTopEmb intervalTopEmb_codim _ intervalTop_frame x i).trans
      (congrArg _ (Matrix.cons_val_fin_one _ _ _)),
    fun t => t • ((0 : ℝ), (1 : ℝ)) + ((x : ℝ), c), ?_,
    contMDiff_iff_contDiff.mpr (by fun_prop), ?_, ε, hε,
    fun t ht => ⟨(x, ⟨_, hs t ht⟩), ?_⟩⟩
  · simp [squareHalo, squareEmb]
  · exact (mfderiv_line _ _).trans (mfderiv_opens_affine ⊤
      (ContinuousLinearEquiv.prodUnique ℝ (ℝ × ℝ)
          (EuclideanSpace ℝ (Fin 0))) (0, c) ⟨intervalTopEmb.toFun x, trivial⟩
      ((0 : ℝ), (1 : ℝ))).symm
  · simp [squareHalo, squareEmb]

/-- At the other sign the translation of the interval onto an edge carries its normal out of the
square. -/
theorem not_edgeGerm_isNormalTo {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) {s : ℝ}
    (hs : (c = 0 ∧ s = -1) ∨ (c = 1 ∧ s = 1)) :
    ¬ (edgeGerm c hc).IsNormalTo (range squareHalo.emb.toFun) s := by
  intro h
  obtain ⟨b, hb, hi⟩ := h i₀
  obtain ⟨v, hv, γ, h0, hγ, hd, ε, hε, hR⟩ := hi ⟨0, by
    rw [show intervalHalo.top.emb.codim = 1 from intervalTopEmb_codim]; exact one_pos⟩
  change ℝ × ℝ at v
  change ℝ → ℝ × ℝ at γ
  have h0' : (γ 0).2 = c := congrArg Prod.snd h0
  obtain ⟨⟨t, ht, htl⟩, t', ht', htl'⟩ := exists_lt_of_mfderiv hγ (hd.trans (mfderiv_opens_affine ⊤
    (ContinuousLinearEquiv.prodUnique ℝ (ℝ × ℝ) (EuclideanSpace ℝ (Fin 0))) (0, c)
      ⟨intervalTopEmb.toFun i₀, trivial⟩ v)) (l := .snd ℝ ℝ ℝ) (pos_of_orientation_eq intervalTopEmb
      intervalTopEmb_codim _ intervalTop_frame hb hv (fun u => by
        rw [(hasMFDerivAt_intervalTopEmb _).mfderiv]; rfl) (by simp)) hε
  change (γ (-t)).2 < (γ 0).2 at htl
  change (γ 0).2 < (γ t').2 at htl'
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hs
  · obtain ⟨z, hz⟩ := hR t ht
    rw [neg_one_mul] at hz
    rw [h0', ← hz] at htl
    exact z.2.2.1.not_gt htl
  · obtain ⟨z, hz⟩ := hR t' ht'
    rw [one_mul] at hz
    rw [h0', ← hz] at htl'
    exact z.2.2.2.not_gt htl'

/-- The vertical germ of the haloed point along the side `{c} × I` of the square: `pt × ℝ² → ℝ²`,
`(a, v) ↦ v + (c, 0)`, its `+x` coorientation pointing into the square at sign `s`.
Catalogue: qt-def-haloed-2-bordism. -/
def sideGerm (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) (s : ℝ)
    (hs : ∃ ε > (0 : ℝ), ∀ r ∈ Ioo 0 ε, s * r + c ∈ Icc (0 : ℝ) 1) :
    point.VerticalGerm squareHalo.Y
      (squareHalo.emb.toFun ∘ fun p :
          (EuclideanSpace ℝ (Fin 0)) × unitInterval => ((⟨c, hc⟩ : Icc (0 : ℝ) 1), p.2))
      (range squareHalo.emb.toFun) s where
  nbhd := ⊤
  mem_nbhd _ _ := trivial
  toEmb := ⟨fun p => p.1.2 + (c, 0), isSmoothEmbedding_snd_add ⊤ _,
    fun x _ => (Set.ext_iff.1 (ModelWithCorners.interior_eq_univ (I := 𝓘(ℝ, ℝ × ℝ))
      (M := ℝ × ℝ)) x).2 trivial⟩
  apply_zero a t := by simp [squareHalo, squareEmb]; rfl
  mem a t := by
    obtain ⟨ε, hε, hs⟩ := hs
    exact ⟨ε, hε, fun r hr _ => ⟨(⟨_, hs r hr⟩, t), by simp [squareHalo, squareEmb]⟩⟩

/-- The germ `v ↦ (pt, v)` of the halo `0 ∈ ℝ²` of the point into `pt × ℝ²`, over `a ↦ (a, 0)`.
Catalogue: qt-def-haloed-2-bordism. -/
def cornerGerm : pointHalo.top.Germ ⟨_, _, 𝓘(ℝ,
    (EuclideanSpace ℝ (Fin 0))).prod 𝓘(ℝ, ℝ × ℝ), (EuclideanSpace ℝ (Fin 0)) × (ℝ × ℝ)⟩
    (fun a => (a, ((0 : ℝ), (0 : ℝ)))) where
  nbhd := topNbhd pointTopEmb
  toEmb := ⟨fun y => ((0 : (EuclideanSpace ℝ (Fin 0))), y.1), isSmoothEmbedding_zero_prod ⊤,
    by simp only [ModelWithCorners.interior_eq_univ, subset_univ]⟩
  apply_emb x := Prod.ext (Subsingleton.elim _ _) (by simp [pointHalo, pointTopEmb]; rfl)

/-- The identity haloed 2-bordism `I × I` of the haloed interval, untwisted: the square
`[0, 1]²` with halo `[0, 1]² ⊆ ℝ²`, `V = I × {0}`, `W = I × {1}`, `pt × I = {0} × I` and
`{1} × I`; the germs along the edges are translations of `ℝ²`. It lifts the identity 2-bordism
`W × I` of Cob₂ (Schommer-Pries, p. 209) through the forgetful functor, full on 2-morphisms
(Schommer-Pries, Proposition 3.40, proof, pdf p. 229). A genuine (non-empty, 2-dimensional,
four-edged) 2-bordism with corners.
Catalogue: qt-def-haloed-2-bordism. -/
def idSquareBord_prepWitness : interval.TwoBordism interval
    (HaloedObject.HaloDiffeo.refl point) (HaloedObject.HaloDiffeo.refl point) where
  S := squareCat
  finrank_eq := by simp only [finrank_prod, finrank_euclideanSpace, Fintype.card_unique,
    Nat.reduceAdd]
  compactSpace := inferInstance
  halo := squareHalo
  gV z := (z, i₀)
  gW z := (z, i₁)
  fA p := (i₀, p.2)
  fB p := (i₁, p.2)
  isEmbedding := ⟨isSmoothClosedEmbedding_horizontal i₀, isSmoothClosedEmbedding_horizontal i₁,
    isSmoothClosedEmbedding_vertical i₀, isSmoothClosedEmbedding_vertical i₁⟩
  disjoint := by
    constructor
    · rw [Set.disjoint_iff]
      rintro _ ⟨⟨z, rfl⟩, ⟨w, hw⟩⟩
      exact one_ne_zero (congrArg Subtype.val (Prod.ext_iff.1 hw).2)
    · rw [Set.disjoint_iff]
      rintro _ ⟨⟨p, rfl⟩, ⟨q, hq⟩⟩
      exact one_ne_zero (congrArg Subtype.val (Prod.ext_iff.1 hq).1)
  union_eq := square_union_eq
  inter_eq := square_inter_eq
  corner := ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩
  germV := edgeGerm 0 (left_mem_Icc.2 zero_le_one)
  germV_normal := edgeGerm_isNormalTo 0 _ 1
    ⟨1, one_pos, fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  germW := edgeGerm 1 (right_mem_Icc.2 zero_le_one)
  germW_normal := edgeGerm_isNormalTo 1 _ (-1)
    ⟨1, one_pos, fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩
  germA := sideGerm 0 (left_mem_Icc.2 zero_le_one) 1
    ⟨1, one_pos, fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  germB := sideGerm 1 (right_mem_Icc.2 zero_le_one) (-1)
    ⟨1, one_pos, fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩
  germ_corner_A := ⟨cornerGerm,
    ⟨univ, Filter.univ_mem, fun (y : ℝ × ℝ) _ _ _ _ _ _ => by
      show y + ((0 : ℝ), (0 : ℝ)) = y + ((0 : ℝ), (0 : ℝ)) + ((0 : ℝ), (0 : ℝ))
      simp⟩,
    ⟨univ, Filter.univ_mem, fun (y : ℝ × ℝ) _ _ _ _ _ _ => by
      show (y.1, y.2 + 1) + ((0 : ℝ), (0 : ℝ)) = y + ((0 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ))
      refine Prod.ext ?_ ?_ <;> simp⟩⟩
  germ_corner_B := ⟨cornerGerm,
    ⟨univ, Filter.univ_mem, fun (y : ℝ × ℝ) _ _ _ _ _ _ => by
      show y + ((1 : ℝ), (0 : ℝ)) = y + ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (0 : ℝ))
      simp⟩,
    ⟨univ, Filter.univ_mem, fun (y : ℝ × ℝ) _ _ _ _ _ _ => by
      show (y.1, y.2 + 1) + ((1 : ℝ), (0 : ℝ)) = y + ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ))
      refine Prod.ext ?_ ?_ <;> simp⟩⟩

end HaloedBordism.IdSquare

namespace HaloedBordism

/-- The sides count at the ends: there is a bordism whose in-end is not directed outwards and whose
out-end is not directed inwards. -/
theorem exists_not_isNormalTo : ∃ (A B : HaloedObject 0) (V : HaloedBordism A B),
    ¬ V.idIn.low.IsNormalTo (range V.halo.low.emb.toFun) (-1) ∧
      ¬ V.idOut.low.IsNormalTo (range V.halo.low.emb.toFun) 1 :=
  ⟨_, _, PointInterval.interval, PointInterval.not_endHom_low_isNormalTo _ (.inl ⟨rfl, rfl⟩),
    PointInterval.not_endHom_low_isNormalTo _ (.inr ⟨rfl, rfl⟩)⟩

/-- The sides count at the faces: there is a 2-bordism whose source is not directed outwards and
whose target is not directed inwards. -/
theorem TwoBordism.exists_not_isNormalTo : ∃ (A B : HaloedObject 0) (V W : HaloedBordism A B)
    (α : V.TwoBordism W (.refl A) (.refl B)),
    ¬ α.germV.IsNormalTo (range α.halo.emb.toFun) (-1) ∧
      ¬ α.germW.IsNormalTo (range α.halo.emb.toFun) 1 :=
  ⟨_, _, _, _, IdSquare.idSquareBord_prepWitness,
    IdSquare.not_edgeGerm_isNormalTo _ (.inl ⟨rfl, rfl⟩),
    IdSquare.not_edgeGerm_isNormalTo _ (.inr ⟨rfl, rfl⟩)⟩

/-- There is a 2-bordism with corners: its 1-bordisms have ends. -/
theorem TwoBordism.exists_nonempty_ends : ∃ (A B : HaloedObject 0) (V W : HaloedBordism A B),
    Nonempty A.X.M ∧ Nonempty (V.TwoBordism W (.refl A) (.refl B)) :=
  ⟨_, _, _, _, ⟨(0 : EuclideanSpace ℝ (Fin 0))⟩, ⟨IdSquare.idSquareBord_prepWitness⟩⟩

/-- Agreement (A12 iii) for the objects of `Bord₂`, which are 0-manifolds: a space is
(homeomorphic to the carrier of) a `Bordism.ZeroManifold` — a compact Hausdorff smooth manifold
modelled on `ℝ⁰` — exactly when it is a finite discrete space, i.e. a compact 0-manifold.
Catalogue: qt-def-bordism-bicategory. -/
theorem zeroManifold_agreement (X : Type) [TopologicalSpace X] :
    (∃ Z : Bordism.ZeroManifold.{0}, Nonempty (Z.carrier ≃ₜ X)) ↔
      Finite X ∧ DiscreteTopology X := by
  constructor
  · rintro ⟨Z, ⟨e⟩⟩
    have : DiscreteTopology Z.carrier :=
      ChartedSpace.discreteTopology (H := EuclideanSpace ℝ (Fin 0)) (M := Z.carrier)
    have : Finite Z.carrier := finite_of_compact_of_discrete
    exact ⟨Finite.of_equiv _ e.toEquiv, e.discreteTopology⟩
  · rintro ⟨hf, hd⟩
    let : Unique (EuclideanSpace ℝ (Fin 0)) := ⟨⟨0⟩, fun _ => Subsingleton.elim _ _⟩
    let : ChartedSpace (EuclideanSpace ℝ (Fin 0)) X := ChartedSpace.ofDiscreteTopology
    have : IsManifold (𝓡 0) ∞ X := IsManifold.of_discreteTopology ∞
    exact ⟨{ carrier := X }, ⟨Homeomorph.refl X⟩⟩

end HaloedBordism

open Set Topology Manifold CategoryTheory Module TopologicalSpace SmoothManifoldCat
open HaloedBordism HaloedBordism.PointInterval
open scoped ContDiff

namespace HaloTwist

open Set Topology TopologicalSpace SmoothManifoldCat HaloedObject

variable {n : ℕ}

/-- A chain `χ ∘ f = ψ ∘ g₁' ∘ g₁` along `K` stays true with `g' ∘ g` in place of `g₁' ∘ g₁`
when, near `K`, wherever `g' ∘ g` is defined so is `g₁' ∘ g₁`, and the two agree.
Catalogue: qt-def-haloed-2-bordism. -/
theorem germChainEq_of_agree {P Q R R₁ R' Z : Type} [TopologicalSpace P] [TopologicalSpace Q]
    [TopologicalSpace R] [TopologicalSpace R₁] [TopologicalSpace R'] {K : Set P} {U : Opens P}
    {f : U → Q} {U' : Opens Q} {χ : U' → Z} {V : Opens P} {g : V → R} {V' : Opens R}
    {g' : V' → R'} {V₁ : Opens P} {g₁ : V₁ → R₁} {V₁' : Opens R₁} {g₁' : V₁' → R'}
    {V'' : Opens R'} {ψ : V'' → Z} (hc : GermChainEq K f χ g₁ g₁' ψ)
    (ha : ∃ O ∈ 𝓝ˢ K, ∀ y ∈ O, ∀ (h₃ : y ∈ V) (h₄ : g ⟨y, h₃⟩ ∈ V'),
      ∃ (k₃ : y ∈ V₁) (k₄ : g₁ ⟨y, k₃⟩ ∈ V₁'), g₁' ⟨_, k₄⟩ = g' ⟨_, h₄⟩) :
    GermChainEq K f χ g g' ψ := by
  obtain ⟨O₁, hO₁, hc⟩ := hc
  obtain ⟨O₂, hO₂, ha⟩ := ha
  refine ⟨O₁ ∩ O₂, Filter.inter_mem hO₁ hO₂, fun y hy h₁ h₂ h₃ h₄ h₅ => ?_⟩
  obtain ⟨k₃, k₄, hk⟩ := ha y hy.2 h₃ h₄
  rw [hc y hy.1 h₁ h₂ k₃ k₄ (by rw [hk]; exact h₅)]
  exact congrArg ψ (Subtype.ext hk)

/-- The domain of a germ of a halation is a neighbourhood of the embedded manifold.
Catalogue: qt-def-haloed-2-bordism. -/
theorem germ_nbhd_mem {X Y : SmoothManifoldCat} {k : ℕ} {h : X.CoorientedHalation k}
    {f : X.M → Y.M} (G : h.Germ Y f) : (G.nbhd.1 : Set h.Y.M) ∈ 𝓝ˢ (range h.emb.toFun) :=
  G.nbhd.1.isOpen.mem_nhdsSet.2 G.nbhd.2.1

/-- `H` after the twist `h` is `H₀` near `A`, on both halations: `H ∘ h = H₀` as germs. With
`h : A ≅ A'`, `H` a map of halos out of `A'` and `H₀` one out of `A`.
Catalogue: qt-def-haloed-2-bordism. -/
def EndsUntwist {A A' : HaloedObject n} {Y : SmoothManifoldCat} {hY : Y.HaloPair n}
    {φ : A'.X.M → Y.M} {φ₀ : A.X.M → Y.M} (h : A.HaloDiffeo A') (H : A'.halo.Hom hY φ)
    (H₀ : A.halo.Hom hY φ₀) : Prop :=
  GermCompEq (range A.halo.low.emb.toFun) h.hom.low.toEmb.toFun H.low.toEmb.toFun
      H₀.low.toEmb.toFun ∧
    GermCompEq (range A.halo.top.emb.toFun) h.hom.top.toEmb.toFun H.top.toEmb.toFun
      H₀.top.toEmb.toFun

/-- Every map of halos untwists the identity against itself.
Catalogue: qt-def-haloed-2-bordism. -/
theorem endsUntwist_refl {A : HaloedObject n} {Y : SmoothManifoldCat} {hY : Y.HaloPair n}
    {φ : A.X.M → Y.M} (H : A.halo.Hom hY φ) : EndsUntwist (HaloDiffeo.refl A) H H :=
  ⟨⟨univ, Filter.univ_mem, fun _ _ _ _ _ => rfl⟩, ⟨univ, Filter.univ_mem, fun _ _ _ _ _ => rfl⟩⟩

/-- `χ ∘ f = g` along `K` stays true with a germ `f₁` equal to `f` along `K` in place of `f`,
when the domain of `f` is a neighbourhood of `K`.
Catalogue: qt-def-haloed-2-bordism. -/
theorem germCompEq_of_germEq {P Q Z : Type} [TopologicalSpace P] [TopologicalSpace Q]
    {K : Set P} {U : Opens P} {f : U → Q} {U₁ : Opens P} {f₁ : U₁ → Q} {U' : Opens Q}
    {χ : U' → Z} {U'' : Opens P} {g : U'' → Z} (hU : (U : Set P) ∈ 𝓝ˢ K) (hf : GermEq K f f₁)
    (he : GermCompEq K f χ g) : GermCompEq K f₁ χ g := by
  obtain ⟨-, -, O₁, hO₁, hf⟩ := hf
  obtain ⟨O₂, hO₂, he⟩ := he
  refine ⟨O₁ ∩ O₂ ∩ U, Filter.inter_mem (Filter.inter_mem hO₁ hO₂) hU,
    fun y hy h₁ h₂ h₃ => ?_⟩
  have hq := hf y hy.1.1 hy.2 h₁
  rw [← he y hy.1.2 hy.2 (by rw [hq]; exact h₂) h₃]
  exact congrArg χ (Subtype.ext hq.symm)

/-- `EndsUntwist` depends on the twist only through its class up to germ equality: it holds for
`h'` when it holds for a twist `h` germ-equal to `h'`.
Catalogue: qt-def-haloed-2-bordism. -/
theorem EndsUntwist.of_germRel {A A' : HaloedObject n} {Y : SmoothManifoldCat}
    {hY : Y.HaloPair n} {φ : A'.X.M → Y.M} {φ₀ : A.X.M → Y.M} {h h' : A.HaloDiffeo A'}
    {H : A'.halo.Hom hY φ} {H₀ : A.halo.Hom hY φ₀} (hr : h.GermRel h')
    (e : EndsUntwist h H H₀) : EndsUntwist h' H H₀ :=
  ⟨germCompEq_of_germEq (germ_nbhd_mem h.hom.low) hr.2.1 e.1,
    germCompEq_of_germEq (germ_nbhd_mem h.hom.top) hr.2.2 e.2⟩

/-- The top clause of `EndsUntwist h H H₀`, read as agreement of `H ∘ h` with `H₀ ∘ id` in the
form that `germChainEq_of_agree` takes.
Catalogue: qt-def-haloed-2-bordism. -/
theorem agree_of_endsUntwist {A A' : HaloedObject n} {Y : SmoothManifoldCat} {hY : Y.HaloPair n}
    {φ : A'.X.M → Y.M} {φ₀ : A.X.M → Y.M} {h : A.HaloDiffeo A'} {H : A'.halo.Hom hY φ}
    {H₀ : A.halo.Hom hY φ₀} (e : EndsUntwist h H H₀) :
    ∃ O ∈ 𝓝ˢ (range A.halo.top.emb.toFun), ∀ y ∈ O, ∀ (h₃ : y ∈ h.hom.top.nbhd.1)
      (h₄ : h.hom.top.toEmb.toFun ⟨y, h₃⟩ ∈ H.top.nbhd.1),
      ∃ (k₃ : y ∈ (HaloDiffeo.refl A).hom.top.nbhd.1)
        (k₄ : (HaloDiffeo.refl A).hom.top.toEmb.toFun ⟨y, k₃⟩ ∈ H₀.top.nbhd.1),
        H₀.top.toEmb.toFun ⟨_, k₄⟩ = H.top.toEmb.toFun ⟨_, h₄⟩ := by
  obtain ⟨O, hO, he⟩ := e.2
  refine ⟨O ∩ (HaloDiffeo.refl A).hom.top.nbhd.1 ∩ H₀.top.nbhd.1,
    Filter.inter_mem (Filter.inter_mem hO (germ_nbhd_mem _)) (germ_nbhd_mem _),
    fun y hy h₃ h₄ => ⟨hy.1.2, hy.2, (he y hy.1.1 h₃ h₄ hy.2).symm⟩⟩

/-- The haloed 1-bordism `W` with its end maps of halos replaced by `Hin`, `Hout` (the same
manifold, halo and ends).
Catalogue: qt-def-haloed-2-bordism. -/
def retwist {A B : HaloedObject n} (W : HaloedBordism A B) (Hin : A.halo.Hom W.halo W.inclIn)
    (hin : Hin.low.IsNormalTo (range W.halo.low.emb.toFun) 1) (hin' : Hin.IsTopNormalTo 1)
    (Hout : B.halo.Hom W.halo W.inclOut)
    (hout : Hout.low.IsNormalTo (range W.halo.low.emb.toFun) (-1))
    (hout' : Hout.IsTopNormalTo (-1)) : HaloedBordism A B :=
  { W with
    idIn := Hin
    idIn_normal := hin
    idIn_top_normal := hin'
    idOut := Hout
    idOut_normal := hout
    idOut_top_normal := hout' }

/-- `W` retwisted by its own end maps is `W`.
Catalogue: qt-def-haloed-2-bordism. -/
theorem retwist_self {A B : HaloedObject n} (W : HaloedBordism A B) :
    retwist W W.idIn W.idIn_normal W.idIn_top_normal W.idOut W.idOut_normal
      W.idOut_top_normal = W := rfl

/-- The square kept, the ends retwisted: an untwisted 2-bordism `α : V ⇒ W` gives a 2-bordism
`V ⇒ retwist W Hin … Hout …` twisted by `hA`, `hB`, when `Hin`, `Hout` untwist `hA`, `hB`
against the end maps of `W` and the twists fix the ends of `W` pointwise.
Catalogue: qt-def-haloed-2-bordism. -/
def retwistSquare {A B : HaloedObject n} {V W : HaloedBordism A B}
    (α : V.TwoBordism W (HaloDiffeo.refl A) (HaloDiffeo.refl B)) (hA : A.HaloDiffeo A)
    (hB : B.HaloDiffeo B) (Hin : A.halo.Hom W.halo W.inclIn)
    (hin : Hin.low.IsNormalTo (range W.halo.low.emb.toFun) 1) (hin' : Hin.IsTopNormalTo 1)
    (Hout : B.halo.Hom W.halo W.inclOut)
    (hout : Hout.low.IsNormalTo (range W.halo.low.emb.toFun) (-1))
    (hout' : Hout.IsTopNormalTo (-1)) (hcA : ∀ a, W.inclIn (hA.toDiffeo a) = W.inclIn a)
    (hcB : ∀ b, W.inclOut (hB.toDiffeo b) = W.inclOut b) (e₁ : EndsUntwist hA Hin W.idIn)
    (e₂ : EndsUntwist hB Hout W.idOut) :
    V.TwoBordism (retwist W Hin hin hin' Hout hout hout') hA hB :=
  { α with
    corner := ⟨fun a => ⟨(α.corner.1 a).1, (congrArg α.gW (hcA a)).trans (α.corner.1 a).2⟩,
      fun b => ⟨(α.corner.2 b).1, (congrArg α.gW (hcB b)).trans (α.corner.2 b).2⟩⟩
    germ_corner_A := by
      obtain ⟨θ, h₁, h₂⟩ := α.germ_corner_A
      exact ⟨θ, h₁, germChainEq_of_agree h₂ (agree_of_endsUntwist e₁)⟩
    germ_corner_B := by
      obtain ⟨θ, h₁, h₂⟩ := α.germ_corner_B
      exact ⟨θ, h₁, germChainEq_of_agree h₂ (agree_of_endsUntwist e₂)⟩ }

end HaloTwist

namespace HaloTwist

open Set Topology TopologicalSpace SmoothManifoldCat HaloedObject HaloedBordism
open HaloedBordism.PointInterval

/-- The scaling `v ↦ r v` of `E`, read on `E × (EuclideanSpace ℝ (Fin 0))`.
Catalogue: qt-def-haloed-2-bordism. -/
def scaling (r : ℝˣ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : (E ×
    (EuclideanSpace ℝ (Fin 0))) ≃L[ℝ] E :=
  (ContinuousLinearEquiv.prodUnique ℝ E
      (EuclideanSpace ℝ (Fin 0))).trans (ContinuousLinearEquiv.smulLeft r)

/-- `scaling r E` sends `(v, 0)` to `r v`.
Catalogue: qt-def-haloed-2-bordism. -/
theorem scaling_apply (r : ℝˣ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) :
    scaling r E (v, 0) = (r : ℝ) • v := rfl

/-- The map of halos of the point onto the end `c` of the interval by the scaling `r` followed
by translation by `c`: `x ↦ r x + c` on `ℝ` and `v ↦ r v + (c, 0)` on `ℝ²`.
Catalogue: qt-def-haloed-2-bordism. -/
def scaledEndHom (r : ℝˣ) (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) :
    pointHalo.Hom intervalHalo (fun _ => (⟨c, hc⟩ : Icc (0 : ℝ) 1)) where
  low := ⟨topNbhd pointLowEmb, affineGerm (scaling r ℝ) c,
    fun _ => by simp [intervalHalo, intervalLowEmb, affineGerm, pointHalo, pointLowEmb, scaling]⟩
  top := ⟨topNbhd pointTopEmb, affineGerm (scaling r (ℝ × ℝ)) (c, 0),
    fun _ => by simp [intervalHalo, intervalTopEmb, affineGerm, pointHalo, pointTopEmb, scaling]⟩
  incl_comm _ _ _ _ _ := by
    simp only [intervalHalo, affineGerm, pointHalo, scaling, Nat.reduceAdd,
      ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.prodUnique_apply,
      ContinuousLinearEquiv.refl_apply, add_zero]
    exact Prod.ext (by simp; rfl) (by simp)

/-- The unit `1 / 2`.
Catalogue: qt-def-haloed-2-bordism. -/
def half : ℝˣ := Units.mk0 2⁻¹ (inv_ne_zero two_ne_zero)

/-- The halving end map `x ↦ x / 2 + c` of halos of the point onto the end `c` of the interval.
Catalogue: qt-def-haloed-2-bordism. -/
def halvedEndHom (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) :
    pointHalo.Hom intervalHalo (fun _ => (⟨c, hc⟩ : Icc (0 : ℝ) 1)) :=
  scaledEndHom half c hc

/-- `halvedEndHom c` carries the doubled frame `2 e₁` to `e₁`, pointing into the interval at
sign `s` whenever `s t + c ∈ [0, 1]` for small `t > 0`.
Catalogue: qt-def-haloed-2-bordism. -/
theorem halvedEndHom_low_isNormalTo (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) (s : ℝ)
    (hs : ∃ ε > (0 : ℝ), ∀ t ∈ Ioo 0 ε, s * t + c ∈ Icc (0 : ℝ) 1) :
    (halvedEndHom c hc).low.IsNormalTo (range intervalHalo.low.emb.toFun) s := by
  obtain ⟨ε, hε, hs⟩ := hs
  intro x
  let e := frameBasis pointLowEmb pointLowEmb_codim _ pointLow_frame x
  have hX : (1 : ℝ) = scaling half ℝ ((2 : ℝ) • (1 : ℝ), 0) := by
    rw [scaling_apply]
    norm_num [half]
  refine ⟨e.unitsSMul fun _ => Units.mk0 (2 : ℝ) two_ne_zero, orientation_unitsSMul_two e,
    fun i => ?_⟩
  refine ⟨(2 : ℝ) • (1 : ℝ),
    (frameBasis_unitsSMul_two pointLowEmb pointLowEmb_codim _ pointLow_frame x i).trans
      (congrArg _ (congrArg _ (Matrix.cons_val_fin_one _ _ _))),
    fun t => t • (1 : ℝ) + c, by simp only [zero_smul, zero_add]; rfl, ?_, ?_, ε, hε,
    fun t ht => ⟨⟨_, hs t ht⟩, by simp only [smul_eq_mul, mul_one]; rfl⟩⟩
  · exact contMDiff_iff_contDiff.mpr (by fun_prop)
  · exact (mfderiv_line (1 : ℝ) c).trans (hX.trans (mfderiv_opens_affine ⊤ (scaling half ℝ) c
      ⟨pointLowEmb.toFun x, trivial⟩ ((2 : ℝ) • (1 : ℝ))).symm)

/-- `halvedEndHom c` carries `2 e₁` to `e₁` along `ℝ × {0}` into the interval at sign `s`, and
`2 e₂` to the coorientation `e₂` of the interval in `ℝ²`.
Catalogue: qt-def-haloed-2-bordism. -/
theorem halvedEndHom_isTopNormalTo (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) (s : ℝ)
    (hs : ∃ ε > (0 : ℝ), ∀ t ∈ Ioo 0 ε, s * t + c ∈ Icc (0 : ℝ) 1) :
    (halvedEndHom c hc).IsTopNormalTo s := by
  obtain ⟨ε, hε, hs⟩ := hs
  intro x
  let e := frameBasis pointTopEmb pointTopEmb_codim _ pointTop_frame x
  refine ⟨e.unitsSMul fun _ => Units.mk0 (2 : ℝ) two_ne_zero, orientation_unitsSMul_two e,
    fun i => ?_⟩
  have hv := frameBasis_unitsSMul_two pointTopEmb pointTopEmb_codim _ pointTop_frame x i
  generalize hj : finCongr pointTopEmb_codim i = j at hv
  have hij : i.val = j.val := by rw [← hj]; rfl
  refine ⟨_, hv, fun hi => ?_, fun hi => ?_⟩
  · obtain rfl : j = 0 := Fin.ext (hij ▸ hi)
    have hX : ((1 : ℝ), (0 : ℝ)) = scaling half (ℝ × ℝ)
        ((2 : ℝ) • ![((1 : ℝ), (0 : ℝ)), (0, 1)] 0, 0) := by
      rw [scaling_apply]
      norm_num [half]
    refine ⟨fun t => t • ((1 : ℝ), (0 : ℝ)) + (c, 0), by simp only [Nat.reduceAdd,
        intervalHalo, intervalTopEmb, zero_smul, zero_add],
      contMDiff_iff_contDiff.mpr (by fun_prop), ?_, ε, hε,
      fun t _ => ⟨⟨t + c, trivial⟩, by simp only [Nat.reduceAdd, intervalHalo, affineGerm,
        ContinuousLinearEquiv.refl_apply, add_zero, Prod.smul_mk, smul_eq_mul, mul_one,
        mul_zero, Prod.mk_add_mk]⟩,
      fun t ht => ⟨⟨_, hs t ht⟩, by simp only [Nat.reduceAdd, intervalHalo, intervalTopEmb,
        Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk, add_zero]⟩⟩
    exact (mfderiv_line _ _).trans (hX.trans (mfderiv_opens_affine ⊤ (scaling half (ℝ × ℝ))
      (c, 0) ⟨pointTopEmb.toFun x, trivial⟩ _).symm)
  · obtain rfl : j = 1 := Fin.ext (hij ▸ hi)
    refine ⟨frameBasis intervalTopEmb intervalTopEmb_codim _ intervalTop_frame _, rfl,
      fun j' => ?_⟩
    refine (frameBasis_apply intervalTopEmb intervalTopEmb_codim _ intervalTop_frame _ j').trans
      (congrArg _ (Eq.trans ?_ (mfderiv_opens_affine ⊤ (scaling half (ℝ × ℝ)) (c, 0)
        ⟨pointTopEmb.toFun x, trivial⟩ _).symm))
    rw [scaling_apply]
    norm_num [half]

/-- The in-end `0` of the interval.
Catalogue: qt-def-haloed-2-bordism. -/
theorem zero_mem_Icc : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one

/-- The out-end `1` of the interval.
Catalogue: qt-def-haloed-2-bordism. -/
theorem one_mem_Icc : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one

/-- The halving in-end map is inward normal at the low level.
Catalogue: qt-def-haloed-2-bordism. -/
theorem halvedIn_normal :
    (halvedEndHom 0 zero_mem_Icc).low.IsNormalTo (range intervalHalo.low.emb.toFun) 1 :=
  halvedEndHom_low_isNormalTo 0 _ 1
    ⟨1, one_pos, fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩

/-- The halving in-end map is inward normal at the top level.
Catalogue: qt-def-haloed-2-bordism. -/
theorem halvedIn_top_normal : (halvedEndHom 0 zero_mem_Icc).IsTopNormalTo 1 :=
  halvedEndHom_isTopNormalTo 0 _ 1
    ⟨1, one_pos, fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩

/-- The halving out-end map is outward normal at the low level.
Catalogue: qt-def-haloed-2-bordism. -/
theorem halvedOut_normal :
    (halvedEndHom 1 one_mem_Icc).low.IsNormalTo (range intervalHalo.low.emb.toFun) (-1) :=
  halvedEndHom_low_isNormalTo 1 _ (-1)
    ⟨1, one_pos, fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩

/-- The halving out-end map is outward normal at the top level.
Catalogue: qt-def-haloed-2-bordism. -/
theorem halvedOut_top_normal : (halvedEndHom 1 one_mem_Icc).IsTopNormalTo (-1) :=
  halvedEndHom_isTopNormalTo 1 _ (-1)
    ⟨1, one_pos, fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩

/-- The halving in-end map untwists the doubling against the interval's in-end map:
`(2 y) / 2 = y` near the point, on `ℝ` and on `ℝ²`.
Catalogue: qt-def-haloed-2-bordism. -/
theorem endsUntwist_halvedIn :
    EndsUntwist pointDoubling (halvedEndHom 0 zero_mem_Icc) interval.idIn := by
  refine ⟨⟨univ, Filter.univ_mem, fun (y : ℝ) _ _ _ _ => ?_⟩,
    ⟨univ, Filter.univ_mem, fun (y : ℝ × ℝ) _ _ _ _ => ?_⟩⟩
  · show scaling half ℝ (doubling ℝ (y, 0) + 0, 0) + 0 =
      ContinuousLinearEquiv.prodUnique ℝ ℝ (EuclideanSpace ℝ (Fin 0)) (y, 0) + 0
    rw [add_zero, doubling_apply, scaling_apply]
    simp [half]
  · show scaling half (ℝ × ℝ) (doubling (ℝ × ℝ) (y, 0) + 0, 0) + (0, 0) =
      ContinuousLinearEquiv.prodUnique ℝ (ℝ × ℝ) (EuclideanSpace ℝ (Fin 0)) (y, 0) + (0, 0)
    rw [add_zero, doubling_apply, scaling_apply]
    simp [half]

/-- The halving out-end map untwists the doubling against the interval's out-end map:
`(2 y) / 2 + 1 = y + 1` near the point, on `ℝ` and on `ℝ²`.
Catalogue: qt-def-haloed-2-bordism. -/
theorem endsUntwist_halvedOut :
    EndsUntwist pointDoubling (halvedEndHom 1 one_mem_Icc) interval.idOut := by
  refine ⟨⟨univ, Filter.univ_mem, fun (y : ℝ) _ _ _ _ => ?_⟩,
    ⟨univ, Filter.univ_mem, fun (y : ℝ × ℝ) _ _ _ _ => ?_⟩⟩
  · show scaling half ℝ (doubling ℝ (y, 0) + 0, 0) + 1 =
      ContinuousLinearEquiv.prodUnique ℝ ℝ (EuclideanSpace ℝ (Fin 0)) (y, 0) + 1
    rw [add_zero, doubling_apply, scaling_apply]
    simp [half]
  · show scaling half (ℝ × ℝ) (doubling (ℝ × ℝ) (y, 0) + 0, 0) + (1, 0) =
      ContinuousLinearEquiv.prodUnique ℝ (ℝ × ℝ) (EuclideanSpace ℝ (Fin 0)) (y, 0) + (1, 0)
    rw [add_zero, doubling_apply, scaling_apply]
    simp [half]

/-- The haloed interval with the halving end maps: the same manifold, halo and ends as
`interval`, with `f_in`, `f_out` the maps `x ↦ x / 2` and `x ↦ x / 2 + 1`.
Catalogue: qt-def-haloed-2-bordism. -/
def halvedInterval : HaloedBordism point point :=
  retwist interval (halvedEndHom 0 zero_mem_Icc) halvedIn_normal halvedIn_top_normal
    (halvedEndHom 1 one_mem_Icc) halvedOut_normal halvedOut_top_normal

/-- The haloed interval with the halving in-end map and its own out-end map.
Catalogue: qt-def-haloed-2-bordism. -/
def inHalvedInterval : HaloedBordism point point :=
  retwist interval (halvedEndHom 0 zero_mem_Icc) halvedIn_normal halvedIn_top_normal
    interval.idOut interval.idOut_normal interval.idOut_top_normal

/-- The twisted instance: the identity square of the haloed interval as a haloed 2-bordism
`interval ⇒ halvedInterval` twisted by the doubling of the point on both vertical sides.
Catalogue: qt-def-haloed-2-bordism. -/
def twistedSquare : interval.TwoBordism halvedInterval pointDoubling pointDoubling :=
  retwistSquare IdSquare.idSquareBord_prepWitness pointDoubling pointDoubling _ _ _ _ _ _
    (fun _ => rfl) (fun _ => rfl) endsUntwist_halvedIn endsUntwist_halvedOut

/-- The square twisted apart: by the doubling on the in-side, by the identity on the out-side.
Catalogue: qt-def-haloed-2-bordism. -/
def inTwistedSquare :
    interval.TwoBordism inHalvedInterval pointDoubling (HaloDiffeo.refl point) :=
  retwistSquare IdSquare.idSquareBord_prepWitness pointDoubling (HaloDiffeo.refl point) _ _ _ _
    _ _ (fun _ => rfl) (fun _ => rfl) endsUntwist_halvedIn (endsUntwist_refl _)

end HaloTwist

namespace HaloTwist.Tests

open Set Topology TopologicalSpace SmoothManifoldCat HaloedObject HaloedBordism
open HaloedBordism.PointInterval HaloTwist

/-- Every neighbourhood of the point in its top halation `ℝ²` holds some `(t, 0)` with `t > 0`.
Catalogue: qt-def-haloed-2-bordism. -/
theorem exists_pos_mem_top {O : Set (ℝ × ℝ)} (hO : O ∈ 𝓝ˢ (range point.halo.top.emb.toFun)) :
    ∃ t > (0 : ℝ), (t, (0 : ℝ)) ∈ O := by
  have h₀ : O ∈ 𝓝 ((0 : ℝ), (0 : ℝ)) := mem_nhdsSet_iff_forall.1 hO _ ⟨(0 :
      (EuclideanSpace ℝ (Fin 0))), by
    simp [point, pointHalo, pointTopEmb]; rfl⟩
  have h₁ : (fun t : ℝ => (t, (0 : ℝ))) ⁻¹' O ∈ 𝓝 (0 : ℝ) :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds h₀
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 h₁
  exact ⟨ε / 2, half_pos hε, hb (by
    rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos (half_pos hε)]
    linarith)⟩

/-- Refusal: the interval's own in-end map does not untwist the doubling (`2 t ≠ t`).
Catalogue: qt-def-haloed-2-bordism. -/
theorem not_endsUntwist_interval_idIn :
    ¬ EndsUntwist pointDoubling interval.idIn interval.idIn := by
  rintro ⟨-, O, hO, he⟩
  obtain ⟨t, ht, hm⟩ := exists_pos_mem_top hO
  have h := congrArg Prod.fst (he (t, 0) hm trivial trivial trivial)
  simp [interval, endHom, affineGerm, pointDoubling, doublingHom, doublingTop, doubling_apply] at h
  linarith

/-- Refusal: the doubling in-end map `x ↦ 2 x` does not untwist the doubling (`4 t ≠ t`).
Catalogue: qt-def-haloed-2-bordism. -/
theorem not_endsUntwist_doubled :
    ¬ EndsUntwist pointDoubling (scaledEndHom (Units.mk0 2 two_ne_zero) 0 zero_mem_Icc)
      interval.idIn := by
  rintro ⟨-, O, hO, he⟩
  obtain ⟨t, ht, hm⟩ := exists_pos_mem_top hO
  have h := congrArg Prod.fst (he (t, 0) hm trivial trivial trivial)
  simp [interval, endHom, scaledEndHom, scaling, affineGerm, pointDoubling, doublingHom,
    doublingTop, doubling_apply] at h
  linarith

/-- Refusal of the other variance: `f_in(W) ∘ h = H` is false for the halving map `H`
(`2 t ≠ t / 2`), while `H ∘ h = f_in(W)` holds (`endsUntwist_halvedIn`).
Catalogue: qt-def-haloed-2-bordism. -/
theorem not_endsUntwist_flipped :
    ¬ EndsUntwist pointDoubling interval.idIn (halvedEndHom 0 zero_mem_Icc) := by
  rintro ⟨-, O, hO, he⟩
  obtain ⟨t, ht, hm⟩ := exists_pos_mem_top hO
  have h := congrArg Prod.fst (he (t, 0) hm trivial trivial trivial)
  simp [interval, endHom, halvedEndHom, scaledEndHom, scaling, half, affineGerm, pointDoubling,
    doublingHom, doublingTop, doubling_apply] at h
  rcases h with h | h
  · norm_num at h
  · linarith

/-- Refusal: the in-end map of `halvedInterval` is not germ-equal to that of `interval`
(`t / 2 ≠ t`), so the target 1-bordism is not the interval.
Catalogue: qt-def-haloed-2-bordism. -/
theorem not_germEq_halvedInterval_idIn :
    ¬ GermEq (range point.halo.top.emb.toFun) halvedInterval.idIn.top.toEmb.toFun
      interval.idIn.top.toEmb.toFun := by
  rintro ⟨-, -, O, hO, he⟩
  obtain ⟨t, ht, hm⟩ := exists_pos_mem_top hO
  have h := congrArg Prod.fst (he (t, 0) hm trivial trivial)
  simp [halvedInterval, retwist, interval, endHom, halvedEndHom, scaledEndHom, scaling, half,
    affineGerm] at h
  linarith

/-- `halvedInterval` has the interval's manifold.
Catalogue: qt-def-haloed-2-bordism. -/
theorem halvedInterval_W : halvedInterval.W = interval.W := rfl

/-- `halvedInterval` has the interval's halo.
Catalogue: qt-def-haloed-2-bordism. -/
theorem halvedInterval_halo : halvedInterval.halo = interval.halo := rfl

/-- `halvedInterval` has the interval's ends.
Catalogue: qt-def-haloed-2-bordism. -/
theorem halvedInterval_incl :
    halvedInterval.inclIn = interval.inclIn ∧ halvedInterval.inclOut = interval.inclOut :=
  ⟨rfl, rfl⟩

/-- The twist of the target is not germ-equal to the identity.
Catalogue: qt-def-haloed-2-bordism. -/
theorem twist_not_refl : ¬ pointDoubling.GermRel (HaloDiffeo.refl point) :=
  not_germRel_pointDoubling

/-- The twisted square has the square as total space and the square's faces.
Catalogue: qt-def-haloed-2-bordism. -/
theorem twistedSquare_faces :
    twistedSquare.S = IdSquare.squareCat ∧
      twistedSquare.gW = IdSquare.idSquareBord_prepWitness.gW ∧
      twistedSquare.fA = IdSquare.idSquareBord_prepWitness.fA :=
  ⟨rfl, rfl, rfl⟩

/-- The empty case: at the empty haloed `0`-manifold every twist is germ-equal to the identity,
so the point is the smallest object that carries a twisted instance.
Catalogue: qt-def-haloed-2-bordism. -/
theorem empty_twist_germRel
    (h : EmptyBordism.emptyObj.HaloDiffeo EmptyBordism.emptyObj) :
    h.GermRel (HaloDiffeo.refl EmptyBordism.emptyObj) := by
  refine ⟨Diffeomorph.ext fun x => isEmptyElim x,
    ⟨h.hom.low.nbhd.2.1, (HaloDiffeo.refl _).hom.low.nbhd.2.1, ∅, ?_, fun _ hy => hy.elim⟩,
    ⟨h.hom.top.nbhd.2.1, (HaloDiffeo.refl _).hom.top.nbhd.2.1, ∅, ?_, fun _ hy => hy.elim⟩⟩ <;>
  · rw [range_eq_empty, nhdsSet_empty]; exact Filter.mem_bot

/-- The empty case: every pair of maps of halos out of the empty object untwists every twist.
Catalogue: qt-def-haloed-2-bordism. -/
theorem endsUntwist_empty {Y : SmoothManifoldCat} {hY : Y.HaloPair 0}
    {φ φ₀ : EmptyBordism.emptyObj.X.M → Y.M}
    (h : EmptyBordism.emptyObj.HaloDiffeo EmptyBordism.emptyObj)
    (H : EmptyBordism.emptyObj.halo.Hom hY φ) (H₀ : EmptyBordism.emptyObj.halo.Hom hY φ₀) :
    EndsUntwist h H H₀ := by
  refine ⟨⟨∅, ?_, fun _ hy => hy.elim⟩, ⟨∅, ?_, fun _ hy => hy.elim⟩⟩ <;>
  · rw [range_eq_empty, nhdsSet_empty]; exact Filter.mem_bot

/-- The empty case of the construction: the empty 2-bordism, retwisted, for any two twists of
the empty object.
Catalogue: qt-def-haloed-2-bordism. -/
def emptyRetwisted (hA hB : EmptyBordism.emptyObj.HaloDiffeo EmptyBordism.emptyObj) :
    EmptyBordism.emptyBord.TwoBordism
      (retwist EmptyBordism.emptyBord EmptyBordism.emptyBord.idIn
        EmptyBordism.emptyBord.idIn_normal EmptyBordism.emptyBord.idIn_top_normal
        EmptyBordism.emptyBord.idOut EmptyBordism.emptyBord.idOut_normal
        EmptyBordism.emptyBord.idOut_top_normal) hA hB :=
  retwistSquare EmptyBordism.emptyTwoBordism hA hB _ _ _ _ _ _ (fun a => isEmptyElim a)
    (fun b => isEmptyElim b) (endsUntwist_empty _ _ _) (endsUntwist_empty _ _ _)

/-- The smallest case: at the identity twist with the interval's own end maps, the construction
returns the identity square itself.
Catalogue: qt-def-haloed-2-bordism. -/
theorem retwistSquare_refl :
    (retwistSquare IdSquare.idSquareBord_prepWitness (HaloDiffeo.refl point)
      (HaloDiffeo.refl point) _ _ _ _ _ _ (fun _ => rfl) (fun _ => rfl)
      (endsUntwist_refl interval.idIn) (endsUntwist_refl interval.idOut) :
      interval.TwoBordism interval (HaloDiffeo.refl point) (HaloDiffeo.refl point)) =
      IdSquare.idSquareBord_prepWitness := rfl

/-- The in-side-only twist is a 2-bordism twisted by the doubling and by the identity. -/
example : interval.TwoBordism inHalvedInterval pointDoubling (HaloDiffeo.refl point) :=
  inTwistedSquare

end HaloTwist.Tests

namespace HaloTwist

open Set Topology TopologicalSpace SmoothManifoldCat HaloedObject HaloedBordism
open HaloedBordism.PointInterval

/-- The germ of the side `{0} × I` of the square, defined above the height `-1/2` alone. -/
def narrowGerm : point.VerticalGerm IdSquare.squareHalo.Y
    (IdSquare.squareHalo.emb.toFun ∘ IdSquare.idSquareBord_prepWitness.fA)
    (range IdSquare.squareHalo.emb.toFun) 1 :=
  let ψ := IdSquare.idSquareBord_prepWitness.germA
  { nbhd := ⟨{p | -2⁻¹ < p.2.2}, isOpen_lt continuous_const (continuous_snd.comp continuous_snd)⟩
    mem_nbhd := fun _ t => (neg_lt_zero.2 (inv_pos.2 two_pos)).trans_le t.2.1
    toEmb := ⟨fun p => p.1.2 + (0, 0), IdSquare.isSmoothEmbedding_snd_add _ _,
      fun x _ => (Set.ext_iff.1 (ModelWithCorners.interior_eq_univ (I := 𝓘(ℝ, ℝ × ℝ))
        (M := ℝ × ℝ)) x).2 trivial⟩
    apply_zero := ψ.apply_zero
    mem := fun a t => (ψ.mem a t).imp fun _ h => ⟨h.1, fun r hr _ => h.2 r hr trivial⟩ }

/-- The identity square of the interval, with the germ of its first side known near it alone. -/
def narrowSquare :
    interval.TwoBordism interval (HaloDiffeo.refl point) (HaloDiffeo.refl point) where
  __ := IdSquare.idSquareBord_prepWitness
  germA := narrowGerm
  germ_corner_A := IdSquare.idSquareBord_prepWitness.germ_corner_A.imp fun _ h =>
    ⟨h.1.imp fun _ h => ⟨h.1, fun y hy m₁ _ m₃ m₄ m₅ => h.2 y hy m₁ trivial m₃ m₄ m₅⟩,
      h.2.imp fun _ h => ⟨h.1, fun y hy m₁ _ m₃ m₄ m₅ => h.2 y hy m₁ trivial m₃ m₄ m₅⟩⟩

/-- A 2-bordism twisted by `hA` does not in general stay a 2-bordism, with the same total space,
halo, faces and germs, when `hA` is replaced by a twist `hA'` over the same diffeomorphism. For this
it is enough that the germ of the first side is given near that side. The identity square of the
interval and the doubling of the point show it. -/
theorem not_forall_retwist :
    ¬ ∀ {A B A' B' : HaloedObject 0} {V : HaloedBordism A B} {W : HaloedBordism A' B'}
        {hA hA' : A.HaloDiffeo A'} {hB : B.HaloDiffeo B'} (α : V.TwoBordism W hA hB),
        hA'.toDiffeo = hA.toDiffeo → (∀ p ∈ α.germA.nbhd, -2⁻¹ < p.2.2) →
        ∃ β : V.TwoBordism W hA' hB, β.S = α.S ∧ HEq β.halo α.halo ∧ HEq β.gV α.gV ∧
          HEq β.gW α.gW ∧ HEq β.fA α.fA ∧ HEq β.germV α.germV ∧ HEq β.germW α.germW ∧
          HEq β.germA α.germA := by
  intro H
  obtain ⟨β, hS, hh, hgV, hgW, hfA, hV, hW, hA⟩ :=
    H (hA' := pointDoubling) narrowSquare rfl fun _ h => h
  cases β with
  | mk S _ _ halo gV gW fA fB _ _ _ _ _ germV _ germW _ germA _ hc _ => ?_
  dsimp only at hS hh hgV hgW hfA hV hW hA
  subst hS
  obtain rfl := eq_of_heq hh
  obtain rfl := eq_of_heq hgV
  obtain rfl := eq_of_heq hgW
  obtain rfl := eq_of_heq hfA
  obtain rfl := eq_of_heq hV
  obtain rfl := eq_of_heq hW
  obtain rfl := eq_of_heq hA
  obtain ⟨θ, ⟨O₁, hO₁, h₁⟩, ⟨O₂, hO₂, h₂⟩⟩ := hc
  have hθ : {y | ∀ hy : y ∈ θ.nbhd.1, -2⁻¹ < (θ.toEmb.toFun ⟨y, hy⟩).2.2} ∈
      𝓝ˢ (range point.halo.top.emb.toFun) :=
    mem_nhdsSet_iff_forall.2 (forall_mem_range.2 fun _ => AdditionalLemmas.eventually_toEmb θ
      ((isOpen_lt continuous_const (continuous_snd.comp continuous_snd)).mem_nhds
        (neg_lt_zero.2 (inv_pos.2 (two_pos (α := ℝ))))))
  obtain ⟨t, ht, hm⟩ := Tests.exists_pos_mem_top
    (Filter.inter_mem (Filter.inter_mem hO₁ hO₂) (Filter.inter_mem hθ (germ_nbhd_mem θ)))
  have hx := hm.2.1 hm.2.2
  have e₁ := h₁ (t, 0) hm.1.1 hm.2.2 hx trivial trivial trivial
  have e₂ := h₂ (t, 0) hm.1.2 hm.2.2 (hx.trans (lt_add_one _)) trivial trivial trivial
  simp [narrowSquare, narrowGerm, IdSquare.idSquareBord_prepWitness, IdSquare.edgeGerm, affineGerm,
    interval, endHom, pointDoubling, doublingHom, doublingTop, doubling_apply] at e₁ e₂
  generalize (θ.toEmb.toFun ⟨(t, 0), hm.2.2⟩).2 = x at e₁ e₂
  change x + ((0 : ℝ), (0 : ℝ)) = (t, (0 : ℝ)) at e₁
  change (x.1, x.2 + 1) + ((0 : ℝ), (0 : ℝ)) = (2 * t, (1 : ℝ)) at e₂
  simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add] at e₁ e₂
  linarith [e₁.1, e₂.1]

end HaloTwist

section GermTests

open TopologicalSpace SmoothManifoldCat HaloedBordism.PointInterval HaloTwist

/-- A map that is not defined at a point has no common germ there with another map. -/
theorem SmoothManifoldCat.not_germEq_of_notMem {P Z : Type} [TopologicalSpace P] {K : Set P}
    {U U' : Opens P} (f : U → Z) (g : U' → Z) {x : P} (hx : x ∈ K) (hU : x ∉ U) :
    ¬ SmoothManifoldCat.GermEq K f g :=
  fun h => hU (h.1 hx)

/-- A map and its restriction to a smaller open set around the point have the same germ. -/
theorem SmoothManifoldCat.germEq_restrict {P Z : Type} [TopologicalSpace P] {K : Set P}
    (f : P → Z) (U U' : Opens P) (hU : K ⊆ U) (hU' : K ⊆ U') :
    SmoothManifoldCat.GermEq K (fun y : U => f y) (fun y : U' => f y) :=
  ⟨hU, hU', univ, Filter.univ_mem, fun _ _ _ _ => rfl⟩

/-- A map defined around `K` has its own germ along `K`. -/
theorem SmoothManifoldCat.germEq_refl {P Z : Type} [TopologicalSpace P] {K : Set P}
    {U : Opens P} (f : U → Z) (hU : K ⊆ U) : SmoothManifoldCat.GermEq K f f :=
  ⟨hU, hU, univ, Filter.univ_mem, fun _ _ _ _ => rfl⟩

/-- Equality of germs along `K` is symmetric. -/
theorem SmoothManifoldCat.germEq_symm {P Z : Type} [TopologicalSpace P] {K : Set P}
    {U U' : Opens P} {f : U → Z} {g : U' → Z} (h : SmoothManifoldCat.GermEq K f g) :
    SmoothManifoldCat.GermEq K g f :=
  ⟨h.2.1, h.1, h.2.2.elim fun O hO => ⟨O, hO.1, fun y hy h₁ h₂ => (hO.2 y hy h₂ h₁).symm⟩⟩

/-- Equality of germs along `K` is transitive: the middle map lives on a whole neighbourhood of
`K`, so near `K` the outer maps agree. -/
theorem SmoothManifoldCat.germEq_trans {P Z : Type} [TopologicalSpace P] {K : Set P}
    {U U' U'' : Opens P} {f : U → Z} {g : U' → Z} {k : U'' → Z}
    (h : SmoothManifoldCat.GermEq K f g) (h' : SmoothManifoldCat.GermEq K g k) :
    SmoothManifoldCat.GermEq K f k := by
  obtain ⟨hU, hU', O, hO, e⟩ := h
  obtain ⟨-, hU'', O', hO', e'⟩ := h'
  exact ⟨hU, hU'', O ∩ O' ∩ U',
    Filter.inter_mem (Filter.inter_mem hO hO') (U'.isOpen.mem_nhdsSet.2 hU'),
    fun y hy h₁ h₂ => (e y hy.1.1 h₁ hy.2).trans (e' y hy.1.2 hy.2 h₂)⟩

/-- A germ determines the map that it lies over: germs with the same germ along `X` lie over the
same map. -/
theorem SmoothManifoldCat.CoorientedHalation.Germ.eq_of_germEq {X Y : SmoothManifoldCat} {k : ℕ}
    {h : X.CoorientedHalation k} {f g : X.M → Y.M} (ψ : h.Germ Y f) (χ : h.Germ Y g)
    (e : SmoothManifoldCat.GermEq (range h.emb.toFun) ψ.toEmb.toFun χ.toEmb.toFun) : f = g := by
  obtain ⟨-, -, O, hO, hE⟩ := e
  funext x
  rw [← ψ.apply_emb x, ← χ.apply_emb x]
  exact hE _ (subset_of_mem_nhdsSet hO ⟨x, rfl⟩) _ _

/-- On the line, the maps `x` and `2 x` have different germs at the origin. -/
theorem SmoothManifoldCat.not_germEq_two_mul :
    ¬ SmoothManifoldCat.GermEq ({0} : Set ℝ) (fun y : (⊤ : Opens ℝ) => (y : ℝ))
      (fun y : (⊤ : Opens ℝ) => 2 * (y : ℝ)) := by
  rintro ⟨-, -, O, hO, h⟩
  rw [nhdsSet_singleton] at hO
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hO
  have := h (ε / 2) (hball (by
    rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos (half_pos hε)]
    linarith)) trivial trivial
  linarith

/-- A multiple of a vector has the multiple class in the normal space. -/
theorem HaloedBordism.PointInterval.mk_smul_normalSpace {E' : Type} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {X : SmoothManifoldCat}
    (e : InteriorEmbedding X (vecCat E')) (x : X.M) (r : ℝ) (v : E') :
    (Submodule.Quotient.mk (r • v) : e.normalSpace x) =
      r • (Submodule.Quotient.mk v : e.normalSpace x) :=
  rfl

/-- The germ `x ↦ -x` of the halation of the point in the line. -/
def HaloedBordism.PointInterval.reflectionLow :
    pointHalo.low.Germ pointHalo.low.Y (pointHalo.low.emb.toFun ∘ id) :=
  ⟨topNbhd pointLowEmb, affineGerm (scaling (-1) ℝ) 0, fun _ => by
    simp [pointHalo, pointLowEmb, affineGerm, scaling]⟩

/-- The reflection of the line does not preserve the coorientation of the point, and the doubling
does. -/
theorem SmoothManifoldCat.not_preservesCoorientation_reflection :
    doublingLow.PreservesCoorientation ∧ ¬ reflectionLow.PreservesCoorientation := by
  refine ⟨doublingHom_preservesCoorientation.1, fun h => ?_⟩
  obtain ⟨b, c, hb, hc, hbc⟩ := h (0 : EuclideanSpace ℝ (Fin 0))
  have he : c = b.unitsSMul fun _ => (-1 : ℝˣ) := by
    refine Module.Basis.eq_of_apply_eq fun i => ?_
    obtain ⟨v, hv, hw⟩ := hbc i i rfl
    rw [hw, Module.Basis.unitsSMul_apply, hv]
    refine (congrArg _ ((mfderiv_opens_affine ⊤ (scaling (-1) ℝ) 0
      ⟨pointLowEmb.toFun _, trivial⟩ v).trans (scaling_apply (-1) ℝ v))).trans ?_
    exact mk_smul_normalSpace pointLowEmb 0 (-1 : ℝ) v
  have hdet : b.det c < 0 := by
    rw [he, b.det_unitsSMul_self, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [show pointHalo.low.emb.codim = 1 from pointLowEmb_codim]
    norm_num
  exact absurd ((b.orientation_eq_iff_det_pos c).1 (hb.trans hc.symm)) hdet.le.not_gt

/-- The identity germ preserves coorientations exactly when the two coorientations are equal: the
coorientation of the target is felt as much as that of the source. -/
theorem SmoothManifoldCat.CoorientedHalation.Germ.preservesCoorientation_refl_iff
    {X : SmoothManifoldCat} {k : ℕ} (h : X.CoorientedHalation k) (c : h.emb.Coorientation) :
    (SmoothManifoldCat.CoorientedHalation.Germ.refl h).PreservesCoorientation
      (h' := ⟨h.Y, h.emb, h.dim_eq, c⟩) (f := id) ↔ c = h.coorientation := by
  have key : ∀ (x : X.M) (hx : h.emb.toFun x ∈ (CoorientedHalation.Germ.refl h).nbhd.1)
      (v : TangentSpace h.Y.I (h.emb.toFun x)),
      mfderiv h.Y.I h.Y.I (CoorientedHalation.Germ.refl h).toEmb.toFun ⟨h.emb.toFun x, hx⟩ v = v :=
    fun x hx v => DFunLike.congr_fun (Manifold.mfderiv_opens_subtype_val
      (CoorientedHalation.Germ.refl h).nbhd.1 ⟨h.emb.toFun x, hx⟩) v
  constructor
  · intro hp
    refine InteriorEmbedding.Coorientation.ext (funext fun x => ?_)
    obtain ⟨b, d, hb, hd, hbd⟩ := hp x
    have e : d = b := by
      refine Module.Basis.eq_of_apply_eq fun i => ?_
      obtain ⟨v, hv, hw⟩ := hbd i i rfl
      rw [hv]
      exact hw.trans (congrArg Submodule.Quotient.mk (key x _ v))
    exact hd.symm.trans ((congrArg _ e).trans hb)
  · rintro rfl x
    obtain ⟨_, hU, _, -, -, hb⟩ := h.coorientation.exists_frame x
    obtain ⟨b, -, hbo⟩ := hb x (mem_of_mem_nhds hU)
    refine ⟨b, b, hbo, hbo, fun i j hij => ?_⟩
    obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective _ (b i)
    obtain rfl : i = j := Fin.ext hij
    exact ⟨v, hv.symm, hv.symm.trans (congrArg Submodule.Quotient.mk (key x _ v).symm)⟩

/-- A map on an open set, continued outside by its value at a point of that set, has at that point
the differential of the map. -/
theorem SmoothManifoldCat.exists_extension_mfderiv {P Q : SmoothManifoldCat} {U : Opens P.M}
    {F : U → Q.M} (hF : ContMDiff P.I Q.I ∞ F) (y : U) :
    ∃ G : P.M → Q.M, (∀ z : U, G z = F z) ∧ MDifferentiableAt P.I Q.I G y ∧
      ∀ v : TangentSpace P.I (y : P.M), mfderiv P.I Q.I G y v = mfderiv P.I Q.I F y v := by
  classical
  let G : P.M → Q.M := fun z => if hz : z ∈ U then F ⟨z, hz⟩ else F y
  have hG : (fun z : U => G z) = F := funext fun z => dif_pos z.2
  have hd : MDifferentiableAt P.I Q.I G (y : P.M) :=
    (contMDiffAt_subtype_iff.1 (hG ▸ hF.contMDiffAt : ContMDiffAt P.I Q.I ∞ (fun z : U => G z) y)
      ).mdifferentiableAt (by simp)
  refine ⟨G, fun z => dif_pos z.2, hd, fun v => ?_⟩
  have hc := mfderiv_comp (I' := P.I) y hd
    ((contMDiff_subtype_val (U := U) (I := P.I) (n := ∞)).contMDiffAt.mdifferentiableAt (by simp))
  rw [Manifold.mfderiv_opens_subtype_val, show (G ∘ Subtype.val : U → Q.M) = F from hG] at hc
  exact (DFunLike.congr_fun hc v).symm

/-- A linear map taking a frame to a frame takes every frame of the same orientation to a frame of
the same orientation. -/
theorem SmoothManifoldCat.exists_frame_image {N N' : Type} [AddCommGroup N] [Module ℝ N]
    [AddCommGroup N'] [Module ℝ N'] {a b : ℕ} (hab : a = b) (L : N →ₗ[ℝ] N')
    (c c' : Basis (Fin a) ℝ N) (d : Basis (Fin b) ℝ N') (ho : c.orientation = c'.orientation)
    (hL : ∀ i, L (c' i) = d (Fin.cast hab i)) :
    ∃ d' : Basis (Fin b) ℝ N', d'.orientation = d.orientation ∧
      ∀ i, L (c i) = d' (Fin.cast hab i) := by
  subst hab
  let e : N ≃ₗ[ℝ] N' := c'.equiv d (Equiv.refl _)
  have he : L = e := c'.ext fun i => (hL i).trans (by simp [e])
  refine ⟨c.map e, ?_, fun i => by simp [he]⟩
  rw [Basis.orientation_map, ho, ← Basis.orientation_map]
  simp [e]

/-- Germs that preserve coorientations compose: a germ agreeing near `X` with the composite of two
coorientation-preserving germs preserves coorientations. -/
theorem SmoothManifoldCat.CoorientedHalation.Germ.preservesCoorientation_comp
    {X Y Z : SmoothManifoldCat} {k : ℕ} {h : X.CoorientedHalation k}
    {h' : Y.CoorientedHalation k} {h'' : Z.CoorientedHalation k} {f : X.M → Y.M}
    {g : Y.M → Z.M} {ψ : h.Germ h'.Y (h'.emb.toFun ∘ f)}
    {ψ' : h'.Germ h''.Y (h''.emb.toFun ∘ g)} {χ : h.Germ h''.Y (h''.emb.toFun ∘ (g ∘ f))}
    (hψ : ψ.PreservesCoorientation) (hψ' : ψ'.PreservesCoorientation)
    (hg : ContMDiff Y.I Z.I ∞ g) (hXY : finrank ℝ X.E = finrank ℝ Y.E)
    (hYZ : finrank ℝ Y.E = finrank ℝ Z.E)
    (hc : SmoothManifoldCat.GermCompEq (range h.emb.toFun) ψ.toEmb.toFun ψ'.toEmb.toFun
      χ.toEmb.toFun) :
    χ.PreservesCoorientation := by
  intro x
  obtain ⟨O, hO, hE⟩ := hc
  obtain ⟨b, c, hb, hco, hbc⟩ := hψ x
  obtain ⟨c', d, hc', hd, hcd⟩ := hψ' (f x)
  obtain ⟨F, hF, hFd, hFv⟩ := exists_extension_mfderiv (P := h.Y) (Q := h'.Y) (U := ψ.nbhd.1)
    (IsSmoothEmbedding.contMDiff
      (ψ.toEmb.isSmoothEmbedding : IsSmoothEmbedding h.Y.I h'.Y.I ∞
        (ψ.toEmb.toFun : ψ.nbhd.1 → h'.Y.M)))
    ⟨h.emb.toFun x, ψ.nbhd.2.1 ⟨x, rfl⟩⟩
  obtain ⟨G, hG, hGd, hGv⟩ := exists_extension_mfderiv (P := h'.Y) (Q := h''.Y) (U := ψ'.nbhd.1)
    (IsSmoothEmbedding.contMDiff
      (ψ'.toEmb.isSmoothEmbedding : IsSmoothEmbedding h'.Y.I h''.Y.I ∞
        (ψ'.toEmb.toFun : ψ'.nbhd.1 → h''.Y.M)))
    ⟨h'.emb.toFun (f x), ψ'.nbhd.2.1 ⟨f x, rfl⟩⟩
  obtain ⟨H, hH, -, hHv⟩ := exists_extension_mfderiv (P := h.Y) (Q := h''.Y) (U := χ.nbhd.1)
    (IsSmoothEmbedding.contMDiff
      (χ.toEmb.isSmoothEmbedding : IsSmoothEmbedding h.Y.I h''.Y.I ∞
        (χ.toEmb.toFun : χ.nbhd.1 → h''.Y.M)))
    ⟨h.emb.toFun x, χ.nbhd.2.1 ⟨x, rfl⟩⟩
  have hFx : F (h.emb.toFun x) = h'.emb.toFun (f x) :=
    (hF ⟨_, ψ.nbhd.2.1 ⟨x, rfl⟩⟩).trans (ψ.apply_emb x)
  have hpre : F ⁻¹' (ψ'.nbhd.1 : Set h'.Y.M) ∈ 𝓝 (h.emb.toFun x) :=
    hFd.continuousAt (ψ'.nbhd.1.isOpen.mem_nhds (hFx ▸ ψ'.nbhd.2.1 ⟨f x, rfl⟩))
  have hev : H =ᶠ[𝓝 (h.emb.toFun x)] G ∘ F := by
    filter_upwards [mem_nhdsSet_iff_forall.1 hO _ ⟨x, rfl⟩, hpre,
      ψ.nbhd.1.isOpen.mem_nhds (ψ.nbhd.2.1 ⟨x, rfl⟩),
      χ.nbhd.1.isOpen.mem_nhds (χ.nbhd.2.1 ⟨x, rfl⟩)] with y hyO hy' hy hy''
    have h₂ : ψ.toEmb.toFun ⟨y, hy⟩ ∈ ψ'.nbhd.1 := hF ⟨y, hy⟩ ▸ hy'
    rw [Function.comp_apply, hF ⟨y, hy⟩, hH ⟨y, hy''⟩, hG ⟨_, h₂⟩]
    exact (hE y hyO hy h₂ hy'').symm
  have hGe : G ∘ h'.emb.toFun = h''.emb.toFun ∘ g :=
    funext fun y => (hG ⟨_, ψ'.nbhd.2.1 ⟨y, rfl⟩⟩).trans (ψ'.apply_emb y)
  let L₀ : TangentSpace h'.Y.I (h'.emb.toFun (f x)) →ₗ[ℝ]
      TangentSpace h''.Y.I (h''.emb.toFun (g (f x))) :=
    (mfderiv h'.Y.I h''.Y.I G (h'.emb.toFun (f x))).toLinearMap
  have hrange : LinearMap.range (mfderiv Y.I h'.Y.I h'.emb.toFun (f x)).toLinearMap ≤
      (LinearMap.range (mfderiv Z.I h''.Y.I h''.emb.toFun (g (f x))).toLinearMap).comap L₀ := by
    rintro _ ⟨u, rfl⟩
    refine ⟨mfderiv Y.I Z.I g (f x) u, ?_⟩
    have e₁ := mfderiv_comp (f x) hGd
      (h'.emb.isSmoothEmbedding.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
    have e₂ := mfderiv_comp (f x)
      (h''.emb.isSmoothEmbedding.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
      (hg.contMDiffAt.mdifferentiableAt (by simp))
    rw [hGe] at e₁
    exact DFunLike.congr_fun (e₂.symm.trans e₁) u
  let L := Submodule.mapQ _ _ L₀ hrange
  have hcod₁ : h.emb.codim = h'.emb.codim := by
    simp [InteriorEmbedding.codim, h.dim_eq, h'.dim_eq, hXY]
  have hcod₂ : h'.emb.codim = h''.emb.codim := by
    simp [InteriorEmbedding.codim, h'.dim_eq, h''.dim_eq, hYZ]
  have hL : ∀ j, L (c' j) = d (Fin.cast hcod₂ j) := by
    intro j
    obtain ⟨v, hv, hw⟩ := hcd j (Fin.cast hcod₂ j) rfl
    rw [hw, hv]
    exact congrArg Submodule.Quotient.mk (hGv v)
  obtain ⟨d', hd', hLd⟩ := exists_frame_image hcod₂ L c c' d (hco.trans hc'.symm) hL
  refine ⟨b, d', hb, hd'.trans hd, fun i j hij => ?_⟩
  obtain ⟨v, hv, hw⟩ := hbc i (Fin.cast hcod₁ i) rfl
  refine ⟨v, hv, ?_⟩
  have hj : j = Fin.cast hcod₂ (Fin.cast hcod₁ i) := Fin.ext hij.symm
  rw [hj, ← hLd, hw]
  refine congrArg Submodule.Quotient.mk ?_
  have e := mfderiv_comp_of_eq hGd hFd hFx
  rw [← hHv v, hev.mfderiv_eq, e, ← hFv v]
  have key : ∀ z₁ z₂, z₁ = z₂ → ∀ w : h'.Y.E, @id h''.Y.E (mfderiv h'.Y.I h''.Y.I G z₁ w) =
      @id h''.Y.E (mfderiv h'.Y.I h''.Y.I G z₂ w) := by rintro z _ rfl w; rfl
  exact key _ _ hFx.symm _

/-- The identity of a haloed manifold, read into the same haloes with the top halation cooriented
by `c`, preserves coorientations exactly when `c` is the coorientation it had. -/
theorem SmoothManifoldCat.HaloPair.Hom.preservesCoorientation_refl_iff {X : SmoothManifoldCat}
    {n : ℕ} (hX : X.HaloPair n) (c : hX.top.emb.Coorientation) :
    (⟨CoorientedHalation.Germ.refl hX.low, CoorientedHalation.Germ.refl hX.top,
        fun _ _ _ _ _ => rfl⟩ :
      hX.Hom ⟨hX.low, ⟨hX.top.Y, hX.top.emb, hX.top.dim_eq, c⟩, hX.incl⟩
        id).PreservesCoorientation ↔ c = hX.top.coorientation :=
  ⟨fun h => (CoorientedHalation.Germ.preservesCoorientation_refl_iff hX.top c).1 h.2,
    fun h => ⟨(CoorientedHalation.Germ.preservesCoorientation_refl_iff hX.low _).2 rfl,
      (CoorientedHalation.Germ.preservesCoorientation_refl_iff hX.top c).2 h⟩⟩

/-- The point in the axis in the plane, with the standard orientations. -/
def HalationModels.chainPair : HalationModels.point.HaloPair 0 :=
  ⟨⟨HalationModels.line, HalationModels.origin, HalationModels.dim_origin,
    HalationModels.originCoorientation 1 one_ne_zero⟩,
    ⟨HalationModels.plane, HalationModels.originPlane, HalationModels.dim_originPlane,
    HalationModels.originPlaneCoorientation 1 one_ne_zero⟩,
    ⟨HalationModels.origin.interiorNbhd, HalationModels.xAxisEmbedding, fun _ => rfl⟩⟩

/-- The point in the axis in the plane, and the same haloes with the plane oriented the other way:
the identity keeps the coorientation in the line and not that in the plane, so it is no map of
haloed manifolds. -/
theorem SmoothManifoldCat.HaloPair.Hom.exists_low_not_preservesCoorientation :
    ∃ (hX hY : HalationModels.point.HaloPair 0) (H : hX.Hom hY id),
      H.low.PreservesCoorientation ∧ ¬ H.PreservesCoorientation := by
  suffices key : ∀ (P : HalationModels.point.HaloPair 0) (c : P.top.emb.Coorientation),
      c ≠ P.top.coorientation →
      ∃ (hX hY : HalationModels.point.HaloPair 0) (H : hX.Hom hY id),
        H.low.PreservesCoorientation ∧ ¬ H.PreservesCoorientation from
    key HalationModels.chainPair
      (HalationModels.originPlaneCoorientation (-1) (neg_ne_zero.2 one_ne_zero))
      HalationModels.originPlaneCoorientation_one_ne_neg_one.symm
  intro P c hc
  exact ⟨P, ⟨P.low, ⟨P.top.Y, P.top.emb, P.top.dim_eq, c⟩, P.incl⟩,
    ⟨CoorientedHalation.Germ.refl P.low, CoorientedHalation.Germ.refl P.top,
      fun _ _ _ _ _ => rfl⟩,
    (CoorientedHalation.Germ.preservesCoorientation_refl_iff P.low P.low.coorientation).2 rfl,
    fun h => hc ((SmoothManifoldCat.HaloPair.Hom.preservesCoorientation_refl_iff P c).1 h)⟩

/-- No isomorphism has the germ of the inclusion on the top halation and changes its coorientation:
the object with `c` in place of its coorientation is reached that way only for the same `c`. -/
theorem HaloedObject.HaloDiffeo.coorientation_eq_of_germEq_subtypeVal {n : ℕ} {A : HaloedObject n}
    {c : A.halo.top.emb.Coorientation}
    (p : A.HaloDiffeo { A with halo :=
      ⟨A.halo.low, ⟨A.halo.top.Y, A.halo.top.emb, A.halo.top.dim_eq, c⟩, A.halo.incl⟩ })
    (hp : SmoothManifoldCat.GermEq (range A.halo.top.emb.toFun) p.hom.top.toEmb.toFun
      (Subtype.val : (⊤ : Opens A.halo.top.Y.M) → A.halo.top.Y.M)) :
    c = A.halo.top.coorientation := by
  obtain ⟨-, -, O, hO, hE⟩ := hp
  refine InteriorEmbedding.Coorientation.ext (funext fun x => ?_)
  obtain ⟨b, d, hb, hd, hbd⟩ := p.preservesCoorientation.2 x
  have hmem := p.hom.top.nbhd.2.1 ⟨x, rfl⟩
  obtain ⟨F, hF, -, hFv⟩ := exists_extension_mfderiv (P := A.halo.top.Y) (Q := A.halo.top.Y)
    (U := p.hom.top.nbhd.1) (F := p.hom.top.toEmb.toFun)
    (IsSmoothEmbedding.contMDiff
      (p.hom.top.toEmb.isSmoothEmbedding : IsSmoothEmbedding A.halo.top.Y.I A.halo.top.Y.I ∞
        (p.hom.top.toEmb.toFun : p.hom.top.nbhd.1 → A.halo.top.Y.M))) ⟨A.halo.top.emb.toFun x, hmem⟩
  have hev : F =ᶠ[𝓝 (A.halo.top.emb.toFun x)] id := by
    filter_upwards [mem_nhdsSet_iff_forall.1 hO _ ⟨x, rfl⟩, p.hom.top.nbhd.1.isOpen.mem_nhds hmem]
      with y hy hy'
    exact (hF ⟨y, hy'⟩).trans (hE y hy hy' trivial)
  have hfix : p.toDiffeo x = x := A.halo.top.emb.isSmoothEmbedding.isEmbedding.injective
    ((p.hom.top.apply_emb x).symm.trans ((hF ⟨_, hmem⟩).symm.trans hev.self_of_nhds))
  have key : ∀ (y : A.X.M), y = x → ∀ d : Basis (Fin A.halo.top.emb.codim) ℝ
      (A.halo.top.emb.normalSpace y), d.orientation = c.orientation y →
      (∀ i, ∃ v : A.halo.top.Y.E, b i = Submodule.Quotient.mk v ∧ d i = Submodule.Quotient.mk v) →
      c.orientation x = A.halo.top.coorientation.orientation x := by
    rintro y rfl d hd h
    rw [← hd, ← hb]
    refine congrArg _ (Module.Basis.eq_of_apply_eq fun i => ?_)
    obtain ⟨v, hv, hw⟩ := h i
    exact hw.trans hv.symm
  refine key _ hfix d hd fun i => ?_
  obtain ⟨v, hv, hw⟩ := hbd i i rfl
  refine ⟨v, hv, hw.trans (congrArg Submodule.Quotient.mk ?_)⟩
  rw [← hFv v, hev.mfderiv_eq, mfderiv_id]
  rfl

/-- Composites of isomorphisms are unique up to equality of germs, so composition of the classes
`HaloedObject.HaloIso` is well defined. -/
theorem HaloedObject.HaloDiffeo.isComp_unique {n : ℕ} {A B C : HaloedObject n}
    {p : A.HaloDiffeo B} {q : B.HaloDiffeo C} {r r' : A.HaloDiffeo C} (h : p.IsComp q r)
    (h' : p.IsComp q r') : r.GermRel r' := by
  have key : ∀ {X Y Z : SmoothManifoldCat} {k : ℕ} {a : X.CoorientedHalation k}
      {b : Y.CoorientedHalation k} {f : X.M → Y.M} {g g' : X.M → Z.M} {j : Y.M → Z.M}
      (ψ : a.Germ b.Y (b.emb.toFun ∘ f)) (ψ' : b.Germ Z j) (χ : a.Germ Z g) (χ' : a.Germ Z g'),
      GermCompEq (range a.emb.toFun) ψ.toEmb.toFun ψ'.toEmb.toFun χ.toEmb.toFun →
      GermCompEq (range a.emb.toFun) ψ.toEmb.toFun ψ'.toEmb.toFun χ'.toEmb.toFun →
      GermEq (range a.emb.toFun) χ.toEmb.toFun χ'.toEmb.toFun := by
    intro X Y Z k a b f g g' j ψ ψ' χ χ' e e'
    obtain ⟨O, hO, hE⟩ := e
    obtain ⟨O', hO', hE'⟩ := e'
    have hψ : IsSmoothEmbedding a.Y.I b.Y.I ∞ (ψ.toEmb.toFun : ψ.nbhd.1 → b.Y.M) :=
      ψ.toEmb.isSmoothEmbedding
    let V : Opens a.Y.M := ⟨Subtype.val '' (ψ.toEmb.toFun ⁻¹' ψ'.nbhd.1),
      ψ.nbhd.1.isOpen.isOpenMap_subtype_val _
        (ψ'.nbhd.1.isOpen.preimage hψ.isEmbedding.continuous)⟩
    have hV : range a.emb.toFun ⊆ V := by
      rintro _ ⟨x, rfl⟩
      exact ⟨⟨_, ψ.nbhd.2.1 ⟨x, rfl⟩⟩, by
        rw [mem_preimage, ψ.apply_emb]; exact ψ'.nbhd.2.1 ⟨f x, rfl⟩, rfl⟩
    refine ⟨χ.nbhd.2.1, χ'.nbhd.2.1, O ∩ O' ∩ V,
      Filter.inter_mem (Filter.inter_mem hO hO') (V.isOpen.mem_nhdsSet.2 hV),
      fun y hy h₁ h₂ => ?_⟩
    obtain ⟨⟨z, hz⟩, hz', rfl⟩ := hy.2
    exact ((hE z hy.1.1 hz hz' h₁).symm.trans (hE' z hy.1.2 hz hz' h₂))
  exact ⟨h.1.trans h'.1.symm, key _ _ _ _ h.2.1 h'.2.1, key _ _ _ _ h.2.2 h'.2.2⟩

/-- The identity is a unit for composition of isomorphisms on either side. -/
theorem HaloedObject.HaloDiffeo.isComp_refl {n : ℕ} {A B : HaloedObject n}
    (p : A.HaloDiffeo B) :
    (HaloedObject.HaloDiffeo.refl A).IsComp p p ∧ p.IsComp (HaloedObject.HaloDiffeo.refl B) p :=
  ⟨⟨Diffeomorph.ext fun _ => rfl, ⟨univ, Filter.univ_mem, fun _ _ _ _ _ => rfl⟩,
      ⟨univ, Filter.univ_mem, fun _ _ _ _ _ => rfl⟩⟩,
    ⟨Diffeomorph.ext fun _ => rfl, ⟨univ, Filter.univ_mem, fun _ _ _ _ _ => rfl⟩,
      ⟨univ, Filter.univ_mem, fun _ _ _ _ _ => rfl⟩⟩⟩

/-- Equality of germs is an equivalence relation on isomorphisms, so `HaloedObject.HaloIso` is the
set of its classes. -/
theorem HaloedObject.HaloDiffeo.germRel_equivalence {n : ℕ} (A B : HaloedObject n) :
    Equivalence (HaloedObject.HaloDiffeo.GermRel (A := A) (B := B)) :=
  ⟨fun p => ⟨rfl, germEq_refl _ p.hom.low.nbhd.2.1, germEq_refl _ p.hom.top.nbhd.2.1⟩,
    fun h => ⟨h.1.symm, germEq_symm h.2.1, germEq_symm h.2.2⟩,
    fun h h' => ⟨h.1.trans h'.1, germEq_trans h.2.1 h'.2.1, germEq_trans h.2.2 h'.2.2⟩⟩

/-- Isomorphic 2-bordisms have one class. -/
theorem HaloedBordism.TwoBordism.toClass_eq_of_isomorphic {n : ℕ} {A B A' B' : HaloedObject n}
    {V : HaloedBordism A B} {W : HaloedBordism A' B'} {hA : A.HaloDiffeo A'}
    {hB : B.HaloDiffeo B'} {α β : V.TwoBordism W hA hB} (h : α.Isomorphic β) :
    α.toClass = β.toClass :=
  Quot.sound h

/-- The dimension of a 2-bordism is one more than that of the 1-bordism that it starts from. -/
theorem HaloedBordism.TwoBordism.finrank_S {n : ℕ} {A B A' B' : HaloedObject n}
    {V : HaloedBordism A B} {W : HaloedBordism A' B'} {hA : A.HaloDiffeo A'}
    {hB : B.HaloDiffeo B'} (α : V.TwoBordism W hA hB) :
    finrank ℝ α.S.E = finrank ℝ V.W.E + 1 := by
  rw [α.finrank_eq, V.finrank_eq]

end GermTests

namespace HaloTwist

open Set Topology TopologicalSpace SmoothManifoldCat HaloedBordism HaloedBordism.PointInterval

/-- The two halvings `t ↦ t / 2 + c` of the interval. -/
def halfMap (c : ℝ) (t : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 :=
  projIcc (0 : ℝ) 1 zero_le_one ((t : ℝ) / 2 + c)

/-- The value of a halving. -/
theorem coe_halfMap {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 2⁻¹) (t : Icc (0 : ℝ) 1) :
    (halfMap c t : ℝ) = (t : ℝ) / 2 + c :=
  congrArg Subtype.val (projIcc_of_mem _
    (by constructor <;> linarith [t.2.1, t.2.2, hc.1, hc.2]))

/-- A halving is a smooth closed embedding of the interval in itself. -/
theorem isSmoothClosedEmbedding_halfMap {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 2⁻¹) :
    Bordism.IsSmoothClosedEmbedding (𝓡∂ 1) (𝓡∂ 1) (halfMap c) := by
  have hg : ContDiff ℝ ∞ (fun x : ℝ => x / 2 + c) := by fun_prop
  have hs : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ (halfMap c) :=
    (contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1) (n := ∞)).comp_contMDiff
      (hg.contMDiff.comp contMDiff_subtypeVal_Icc)
      fun t => by constructor <;> linarith [t.2.1, t.2.2, hc.1, hc.2]
  have hinj : Function.Injective (halfMap c) := fun t u h => Subtype.ext (by
    have := congrArg Subtype.val h
    rw [coe_halfMap hc, coe_halfMap hc] at this
    linarith)
  refine ⟨hs, hs.continuous.isClosedEmbedding hinj, fun t => ?_⟩
  let G : Icc (0 : ℝ) 1 → ℝ := fun s => 2 * ((s : ℝ) - c)
  have hG : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ G :=
    ((by fun_prop : ContDiff ℝ ∞ fun x : ℝ => 2 * (x - c)).contMDiff).comp
      (contMDiff_subtypeVal_Icc (x := 0) (y := 1))
  have e : G ∘ halfMap c = Subtype.val := funext fun s => by
    show 2 * ((halfMap c s : ℝ) - c) = s
    rw [coe_halfMap hc]
    ring
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) t
  let u : EuclideanSpace ℝ (Fin 1) := (1 : TangentSpace (𝓡∂ 1) t)
  have hsur : Function.Surjective L.toLinearMap := fun r =>
    ⟨r • u, by
      have hu : L u = 1 := mfderiv_subtypeVal_Icc_one t
      simp [hu]⟩
  have hv : Function.Injective
      (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) t) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap) (by simp)).2
      hsur
  rw [← e, mfderiv_comp t (hG.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp)),
    ContinuousLinearMap.coe_comp] at hv
  exact hv.of_comp

/-- The halving of the interval as a map of its halos. -/
def halfHom (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 2⁻¹) :
    intervalHalo.Hom intervalHalo (halfMap c) where
  low := ⟨topNbhd intervalLowEmb, affineGerm (scaling half ℝ) c, fun t => by
    show scaling half ℝ ((t : ℝ), 0) + c = (halfMap c t : ℝ)
    rw [coe_halfMap hc, scaling_apply]
    simp [half]
    ring⟩
  top := ⟨topNbhd intervalTopEmb, affineGerm (scaling half (ℝ × ℝ)) (c, 0), fun t => by
    show scaling half (ℝ × ℝ) (((t : ℝ), (0 : ℝ)), 0) + (c, 0) = ((halfMap c t : ℝ), (0 : ℝ))
    rw [coe_halfMap hc, scaling_apply]
    refine Prod.ext ?_ ?_ <;> simp [half]
    ring⟩
  incl_comm _ _ _ _ _ := by
    simp only [intervalHalo, affineGerm, scaling, Nat.reduceAdd,
      ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.prodUnique_apply,
      ContinuousLinearEquiv.refl_apply, add_zero]
    exact Prod.ext (by simp; rfl) (by simp)

/-- A scaled `frameBasis` is the class of the scaled frame. -/
theorem frameBasis_unitsSMul (r : ℝˣ) {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {X : SmoothManifoldCat} (e : InteriorEmbedding X (vecCat E'))
    {k : ℕ} (hk : e.codim = k) (w : Fin k → E') (hw : IsNormalFrame e w) (x : X.M)
    (i : Fin e.codim) :
    (frameBasis e hk w hw x).unitsSMul (fun _ => r) i =
      Submodule.Quotient.mk ((r : ℝ) • w (finCongr hk i)) := by
  rw [Basis.unitsSMul_apply, frameBasis_apply]
  exact (mk_smul_normalSpace e x (r : ℝ) _).symm

/-- Halving keeps the coorientations of the interval in the line and in the plane. -/
theorem halfHom_preservesCoorientation (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 2⁻¹) :
    (halfHom c hc).PreservesCoorientation := by
  constructor
  · intro x
    refine ⟨frameBasis intervalLowEmb intervalLowEmb_codim _ intervalLow_frame x,
      frameBasis intervalLowEmb intervalLowEmb_codim _ intervalLow_frame (halfMap c x), rfl, rfl,
      fun i => (Fin.cast intervalLowEmb_codim i).elim0⟩
  · intro x
    let e := frameBasis intervalTopEmb intervalTopEmb_codim _ intervalTop_frame (halfMap c x)
    refine ⟨frameBasis intervalTopEmb intervalTopEmb_codim _ intervalTop_frame x,
      e.unitsSMul fun _ => half, rfl,
      ((e.orientation_eq_iff_det_pos _).2 (by
        rw [e.det_unitsSMul_self]
        exact Finset.prod_pos fun _ _ => by simp [half])).symm, fun i j hij => ?_⟩
    obtain rfl : i = j := Fin.ext hij
    refine ⟨_, frameBasis_apply intervalTopEmb intervalTopEmb_codim _ intervalTop_frame x i, ?_⟩
    have key : (e.unitsSMul fun _ => half) i = Submodule.Quotient.mk
        ((half : ℝ) • ![((0 : ℝ), (1 : ℝ))] (finCongr intervalTopEmb_codim i)) :=
      frameBasis_unitsSMul half intervalTopEmb intervalTopEmb_codim _ intervalTop_frame
        (halfMap c x) i
    refine key.trans ?_
    exact congrArg _ ((mfderiv_opens_affine ⊤ (scaling half (ℝ × ℝ)) (c, 0)
      ⟨intervalTopEmb.toFun x, trivial⟩ _).trans (scaling_apply half (ℝ × ℝ) _)).symm

/-- Two intervals glued along their halations at the common point form the interval with halved
end maps: a composite of haloed 1-bordisms with its smooth structure. -/
theorem isHaloGluing_interval :
    interval.IsHaloGluing interval halvedInterval
      (halfHom 0 ⟨le_rfl, by norm_num⟩) (halfHom 2⁻¹ ⟨by norm_num, le_rfl⟩) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 2⁻¹ := ⟨le_rfl, by norm_num⟩
  have h1 : (2 : ℝ)⁻¹ ∈ Icc (0 : ℝ) 2⁻¹ := ⟨by norm_num, le_rfl⟩
  refine ⟨isSmoothClosedEmbedding_halfMap h0, isSmoothClosedEmbedding_halfMap h1, ?_, ?_,
    halfHom_preservesCoorientation 0 h0, halfHom_preservesCoorientation _ h1,
    ⟨?_, ⟨univ, Filter.univ_mem, fun (y : ℝ) _ _ _ _ _ _ => ?_⟩,
      ⟨univ, Filter.univ_mem, fun (y : ℝ × ℝ) _ _ _ _ _ _ => ?_⟩⟩,
    ⟨?_, ⟨univ, Filter.univ_mem, fun (y : ℝ) _ _ _ _ _ _ => ?_⟩,
      ⟨univ, Filter.univ_mem, fun (y : ℝ × ℝ) _ _ _ _ _ _ => ?_⟩⟩,
    ⟨?_, ⟨univ, Filter.univ_mem, fun (y : ℝ) _ _ _ _ _ _ => ?_⟩,
      ⟨univ, Filter.univ_mem, fun (y : ℝ × ℝ) _ _ _ _ _ _ => ?_⟩⟩, ?_, ?_⟩
  · refine eq_univ_of_forall fun (t : Icc (0 : ℝ) 1) => ?_
    have ht := t.2
    rcases le_total (t : ℝ) 2⁻¹ with h | h
    · exact Or.inl ⟨⟨2 * (t : ℝ), by linarith [ht.1], by linarith⟩,
        Subtype.ext (by rw [coe_halfMap h0]; ring)⟩
    · exact Or.inr ⟨⟨2 * (t : ℝ) - 1, by linarith, by linarith [ht.2]⟩,
        Subtype.ext (by rw [coe_halfMap h1]; ring)⟩
  · ext (t : Icc (0 : ℝ) 1)
    constructor
    · rintro ⟨⟨(u : Icc (0 : ℝ) 1), rfl⟩, ⟨(v : Icc (0 : ℝ) 1), hv⟩⟩
      have h := congrArg Subtype.val hv
      rw [coe_halfMap h0, coe_halfMap h1] at h
      exact ⟨(0 : (EuclideanSpace ℝ (Fin 0))), congrArg (halfMap 0) (Subtype.ext (by
        show (1 : ℝ) = u
        linarith [u.2.2, v.2.1]))⟩
    · rintro ⟨x, rfl⟩
      exact ⟨⟨_, rfl⟩, interval.inclIn x, Subtype.ext (by
        show (halfMap 2⁻¹ ⟨0, zero_mem_Icc⟩ : ℝ) = (halfMap 0 ⟨1, one_mem_Icc⟩ : ℝ)
        rw [coe_halfMap h1, coe_halfMap h0]
        ring)⟩
  · funext x
    refine Subtype.ext ?_
    show (halfMap 0 ⟨1, one_mem_Icc⟩ : ℝ) = (halfMap 2⁻¹ ⟨0, zero_mem_Icc⟩ : ℝ)
    rw [coe_halfMap h0, coe_halfMap h1]
    ring
  · show scaling half ℝ (ContinuousLinearEquiv.prodUnique ℝ ℝ
      (EuclideanSpace ℝ (Fin 0)) (y, 0) + 1, 0) + 0 =
      scaling half ℝ (ContinuousLinearEquiv.prodUnique ℝ ℝ
          (EuclideanSpace ℝ (Fin 0)) (y, 0) + 0, 0) + 2⁻¹
    rw [scaling_apply, scaling_apply]
    simp [half]
    ring
  · show scaling half (ℝ × ℝ) (ContinuousLinearEquiv.prodUnique ℝ (ℝ × ℝ)
      (EuclideanSpace ℝ (Fin 0)) (y, 0) + (1, 0), 0) + (0, 0) =
      scaling half (ℝ × ℝ) (ContinuousLinearEquiv.prodUnique ℝ (ℝ × ℝ)
          (EuclideanSpace ℝ (Fin 0)) (y, 0) + (0, 0), 0) + (2⁻¹, 0)
    rw [scaling_apply, scaling_apply]
    refine Prod.ext ?_ ?_
    · change (2 : ℝ)⁻¹ * (y.1 + 1) + 0 = (2 : ℝ)⁻¹ * (y.1 + 0) + 2⁻¹
      ring
    · change (2 : ℝ)⁻¹ * (y.2 + 0) + 0 = (2 : ℝ)⁻¹ * (y.2 + 0) + 0
      rfl
  · funext x
    refine Subtype.ext ?_
    show (halfMap 0 ⟨0, zero_mem_Icc⟩ : ℝ) = (0 : ℝ)
    rw [coe_halfMap h0]
    ring
  · show scaling half ℝ (ContinuousLinearEquiv.prodUnique ℝ ℝ
      (EuclideanSpace ℝ (Fin 0)) (y, 0) + 0, 0) + 0 = scaling half ℝ (y, 0) + 0
    rw [scaling_apply, scaling_apply]
    simp [half]
  · show scaling half (ℝ × ℝ) (ContinuousLinearEquiv.prodUnique ℝ (ℝ × ℝ)
      (EuclideanSpace ℝ (Fin 0)) (y, 0) + (0, 0), 0) + (0, 0) =
      scaling half (ℝ × ℝ) (y, 0) + (0, 0)
    rw [scaling_apply, scaling_apply]
    refine Prod.ext ?_ ?_
    · change (2 : ℝ)⁻¹ * (y.1 + 0) + 0 = (2 : ℝ)⁻¹ * y.1 + 0
      rw [add_zero y.1]
    · change (2 : ℝ)⁻¹ * (y.2 + 0) + 0 = (2 : ℝ)⁻¹ * y.2 + 0
      rw [add_zero y.2]
  · funext x
    refine Subtype.ext ?_
    show (halfMap 2⁻¹ ⟨1, one_mem_Icc⟩ : ℝ) = (1 : ℝ)
    rw [coe_halfMap h1]
    ring
  · show scaling half ℝ (ContinuousLinearEquiv.prodUnique ℝ ℝ
      (EuclideanSpace ℝ (Fin 0)) (y, 0) + 1, 0) + 2⁻¹ = scaling half ℝ (y, 0) + 1
    rw [scaling_apply, scaling_apply]
    simp [half]
    ring
  · show scaling half (ℝ × ℝ) (ContinuousLinearEquiv.prodUnique ℝ (ℝ × ℝ)
      (EuclideanSpace ℝ (Fin 0)) (y, 0) + (1, 0), 0) + (2⁻¹, 0) =
      scaling half (ℝ × ℝ) (y, 0) + (1, 0)
    rw [scaling_apply, scaling_apply]
    refine Prod.ext ?_ ?_
    · change (2 : ℝ)⁻¹ * (y.1 + 1) + 2⁻¹ = (2 : ℝ)⁻¹ * y.1 + 1
      ring
    · change (2 : ℝ)⁻¹ * (y.2 + 0) + 0 = (2 : ℝ)⁻¹ * y.2 + 0
      rw [add_zero y.2]
  · refine Filter.mem_of_superset Filter.univ_mem fun (y : ℝ) _ => Or.inl ⟨⟨2 * y, trivial⟩, ?_⟩
    show scaling half ℝ (2 * y, 0) + 0 = y
    rw [scaling_apply]
    simp [half]
  · refine Filter.mem_of_superset Filter.univ_mem fun (y : ℝ × ℝ) _ =>
      Or.inl ⟨⟨(2 : ℝ) • y, trivial⟩, ?_⟩
    show scaling half (ℝ × ℝ) ((2 : ℝ) • y, 0) + (0, 0) = y
    rw [scaling_apply]
    simp [half]

/-- An interval is not the composite of two intervals by the identity: the pieces meet in more
than the common end. -/
theorem not_isHaloGluing_refl :
    ¬ interval.IsHaloGluing interval interval (HaloPair.Hom.refl interval.halo)
      (HaloPair.Hom.refl interval.halo) := by
  rintro ⟨-, -, -, h, -⟩
  obtain ⟨x, hx⟩ : (interval.inclIn (0 :
      (EuclideanSpace ℝ (Fin 0)))) ∈ range (id ∘ interval.inclOut) :=
    h ▸ ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
  exact one_ne_zero (congrArg Subtype.val hx)

end HaloTwist

namespace HaloTwist

open Set Topology TopologicalSpace SmoothManifoldCat HaloedBordism HaloedBordism.PointInterval
open HaloedBordism.IdSquare

/-- The swap of the two coordinates of the plane. -/
def swapPlane : ((ℝ × ℝ) × EuclideanSpace ℝ (Fin 0)) ≃L[ℝ] EuclideanSpace ℝ (Fin 0) × (ℝ × ℝ) :=
  ((ContinuousLinearEquiv.prodUnique ℝ (ℝ × ℝ) (EuclideanSpace ℝ (Fin 0))).trans
    (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ)).trans
    (ContinuousLinearEquiv.uniqueProd ℝ (ℝ × ℝ) (EuclideanSpace ℝ (Fin 0))).symm

/-- The interval is the product of the point with the interval. -/
def intervalProduct : Diffeomorph (𝓘(ℝ, EuclideanSpace ℝ (Fin 0)).prod (𝓡∂ 1)) (𝓡∂ 1)
    (EuclideanSpace ℝ (Fin 0) × unitInterval) (Icc (0 : ℝ) 1) ∞ where
  toFun p := p.2
  invFun t := ((0 : EuclideanSpace ℝ (Fin 0)), t)
  left_inv _ := Prod.ext (Subsingleton.elim _ _) rfl
  right_inv _ := rfl
  contMDiff_toFun := contMDiff_snd
  contMDiff_invFun := contMDiff_const.prodMk contMDiff_id

/-- The identity bordism of the point is the interval: the cylinder, with the plane around it read
as `{pt} × ℝ²` through the swap of its coordinates. -/
theorem isCylinderAlong_interval :
    interval.IsCylinderAlong (HaloedObject.HaloDiffeo.refl point) intervalProduct := by
  have hψ : Manifold.IsSmoothEmbedding ((𝓘(ℝ, EuclideanSpace ℝ (Fin 0))).prod 𝓘(ℝ, ℝ × ℝ))
      𝓘(ℝ, ℝ × ℝ) ∞
      (fun p : (⊤ : Opens (EuclideanSpace ℝ (Fin 0) × (ℝ × ℝ))) =>
        ((p : EuclideanSpace ℝ (Fin 0) × (ℝ × ℝ)).2.2,
          (p : EuclideanSpace ℝ (Fin 0) × (ℝ × ℝ)).2.1)) := by
    have h := isSmoothEmbedding_opens_affine (F := EuclideanSpace ℝ (Fin 0))
      (⊤ : Opens (EuclideanSpace ℝ (Fin 0) × (ℝ × ℝ)))
      ((ContinuousLinearEquiv.prodUnique ℝ (EuclideanSpace ℝ (Fin 0) × (ℝ × ℝ))
        (EuclideanSpace ℝ (Fin 0))).trans
        ((ContinuousLinearEquiv.uniqueProd ℝ (ℝ × ℝ) (EuclideanSpace ℝ (Fin 0))).trans
          (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ))) 0
    rw [modelWithCornersSelf_prod (E := EuclideanSpace ℝ (Fin 0)) (F := ℝ × ℝ),
      ← chartedSpaceSelf_prod (H := EuclideanSpace ℝ (Fin 0)) (H' := ℝ × ℝ)] at h
    simp only [add_zero] at h
    exact h
  have hθ : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℝ × ℝ)
      ((𝓘(ℝ, EuclideanSpace ℝ (Fin 0))).prod 𝓘(ℝ, ℝ × ℝ)) ∞
      (fun y : (⊤ : Opens (ℝ × ℝ)) =>
        ((0 : EuclideanSpace ℝ (Fin 0)), ((y : ℝ × ℝ).2, (y : ℝ × ℝ).1))) := by
    have h := isSmoothEmbedding_opens_affine (F := EuclideanSpace ℝ (Fin 0))
      (⊤ : Opens (ℝ × ℝ)) swapPlane 0
    rw [modelWithCornersSelf_prod (E := EuclideanSpace ℝ (Fin 0)) (F := ℝ × ℝ),
      ← chartedSpaceSelf_prod (H := EuclideanSpace ℝ (Fin 0)) (H' := ℝ × ℝ)] at h
    have e : (fun y : (⊤ : Opens (ℝ × ℝ)) =>
        ((0 : EuclideanSpace ℝ (Fin 0)), ((y : ℝ × ℝ).2, (y : ℝ × ℝ).1))) =
        fun y : (⊤ : Opens (ℝ × ℝ)) => swapPlane ((y : ℝ × ℝ), 0) + 0 := by
      funext y
      refine Prod.ext (Subsingleton.elim _ _) ?_
      simp [swapPlane, Prod.swap]
    rw [e]
    exact h
  refine ⟨fun _ => rfl, fun _ => rfl, ⟨⊤, fun _ _ => trivial,
      ⟨fun p => (p.1.2.2, p.1.2.1), hψ,
        fun x _ => (Set.ext_iff.1 (ModelWithCorners.interior_eq_univ (I := 𝓘(ℝ, ℝ × ℝ))
          (M := ℝ × ℝ)) x).2 trivial⟩,
      fun _ _ => rfl, fun _ _ => ⟨1, one_pos, fun _ _ _ => trivial⟩⟩,
    ⟨topNbhd pointTopEmb, ⟨fun y => ((0 : EuclideanSpace ℝ (Fin 0)), (y.1.2, y.1.1)), hθ,
      fun x _ => (Set.ext_iff.1 (ModelWithCorners.interior_eq_univ
        (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)).prod 𝓘(ℝ, ℝ × ℝ))
        (M := EuclideanSpace ℝ (Fin 0) × (ℝ × ℝ))) x).2 trivial⟩,
      fun x => Prod.ext (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _)
        (by simp [point, pointHalo, pointTopEmb])⟩,
    ⟨univ, Filter.univ_mem, fun (y : ℝ × ℝ) _ _ _ _ _ _ => ?_⟩,
    ⟨univ, Filter.univ_mem, fun (y : ℝ × ℝ) _ _ _ _ _ _ => ?_⟩⟩
  · show (y.1, y.2) = ContinuousLinearEquiv.prodUnique ℝ (ℝ × ℝ)
      (EuclideanSpace ℝ (Fin 0)) (y, 0) + ((0 : ℝ), (0 : ℝ))
    simp
  · show (y.1 + 1, y.2) = ContinuousLinearEquiv.prodUnique ℝ (ℝ × ℝ)
      (EuclideanSpace ℝ (Fin 0)) (y, 0) + ((1 : ℝ), (0 : ℝ))
    refine Prod.ext ?_ ?_ <;> simp

/-- The interval is not the cylinder of the doubling of the point, with the same map from the
product: its ends would have to be joined to it at different speeds. -/
theorem not_isCylinderAlong_pointDoubling :
    ¬ interval.IsCylinderAlong pointDoubling intervalProduct := by
  rintro ⟨-, -, ψ, θ, ⟨O₁, hO₁, h₁⟩, ⟨O₂, hO₂, h₂⟩⟩
  let a : point.X.M := (0 : EuclideanSpace ℝ (Fin 0))
  have ha : point.halo.top.emb.toFun a = ((0 : ℝ), (0 : ℝ)) := by
    simp [point, pointHalo, pointTopEmb]; rfl
  have m₀ : ((0 : ℝ), (0 : ℝ)) ∈ θ.nbhd.1 := θ.nbhd.2.1 ⟨a, ha⟩
  obtain ⟨G, hG, hGd, -⟩ := exists_extension_mfderiv (P := point.halo.top.Y)
    (Q := ⟨_, _, point.X.I.prod 𝓘(ℝ, ℝ × ℝ), point.X.M × (ℝ × ℝ)⟩) (U := θ.nbhd.1)
    (IsSmoothEmbedding.contMDiff θ.isSmoothEmbedding_toEmb) ⟨_, m₀⟩
  let F : ℝ × ℝ → EuclideanSpace ℝ (Fin 0) × (ℝ × ℝ) := G
  have hF : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, EuclideanSpace ℝ (Fin 0)).prod 𝓘(ℝ, ℝ × ℝ)) F
    ((0 : ℝ), (0 : ℝ)) := hGd
  have hψ (t : unitInterval) : ψ.toEmb.toFun ⟨_, ψ.mem_nbhd a t⟩ = ((t : ℝ), (0 : ℝ)) :=
    ψ.apply_zero a t
  have hinj := ψ.toEmb.isSmoothEmbedding.isEmbedding.injective
  have hline : Continuous fun s : ℝ => (s, (0 : ℝ)) := by fun_prop
  have hθ {Q : EuclideanSpace ℝ (Fin 0) × (ℝ × ℝ) → Prop} (hQ : ∀ᶠ z in 𝓝 (a, (0, 0)), Q z) :
      ∀ᶠ s in 𝓝 (0 : ℝ), ∀ h : (s, 0) ∈ θ.nbhd.1, Q (θ.toEmb.toFun ⟨(s, 0), h⟩) :=
    hline.continuousAt.eventually (ha ▸ AdditionalLemmas.eventually_toEmb θ (x := a) hQ)
  have hmem : ∀ᶠ s in 𝓝 (0 : ℝ), (s, (0 : ℝ)) ∈ θ.nbhd.1 :=
    hline.continuousAt.eventually (θ.nbhd.1.isOpen.mem_nhds m₀)
  have hγ : DifferentiableAt ℝ (fun s : ℝ => (F (s, 0)).2.2) 0 := by
    have h := mdifferentiableAt_iff_differentiableAt.1 (mdifferentiableAt_snd.comp _ hF)
    exact (differentiableAt_snd.comp _ h).comp (f := fun s : ℝ => (s, (0 : ℝ))) _ (by fun_prop)
  have hO {O : Set (ℝ × ℝ)} (hO : O ∈ 𝓝ˢ (range point.halo.top.emb.toFun)) :
      ∀ᶠ s in 𝓝 (0 : ℝ), (s, (0 : ℝ)) ∈ O :=
    hline.continuousAt.eventually (mem_nhdsSet_iff_forall.1 hO _ ⟨a, ha⟩)
  have hp : ∀ᶠ z in 𝓝 (a, ((0 : ℝ), (0 : ℝ))), z ∈ ψ.nbhd :=
    ψ.nbhd.isOpen.mem_nhds (ψ.mem_nbhd a 0)
  have hq : ∀ᶠ z in 𝓝 (a, ((0 : ℝ), (0 : ℝ))), (z.1, (z.2.1, z.2.2 + 1)) ∈ ψ.nbhd := by
    refine (Continuous.continuousAt (f := fun z : EuclideanSpace ℝ (Fin 0) × (ℝ × ℝ) =>
      (z.1, (z.2.1, z.2.2 + 1))) (by fun_prop)).eventually (ψ.nbhd.isOpen.mem_nhds ?_)
    exact mem_of_eq_of_mem (congrArg (fun r : ℝ => (a, ((0 : ℝ), r))) (zero_add 1))
      (ψ.mem_nbhd a 1)
  have hin : ∀ᶠ s in 𝓝[≥] (0 : ℝ), (F (s, 0)).2.2 = s := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hO hO₁), nhdsWithin_le_nhds hmem,
      nhdsWithin_le_nhds (hθ hp), nhdsWithin_le_nhds (Iic_mem_nhds one_pos)] with s hs ho hm ht h1
    have h₃ := h₁ (s, 0) ho hm (ht hm) trivial trivial trivial
    have h₄ := hinj (h₃.trans (Eq.trans ?_ (hψ ⟨s, hs, h1⟩).symm))
    · exact (congrArg (fun z => z.2.2) (hG ⟨_, hm⟩)).trans (congrArg (fun z => z.1.2.2) h₄)
    · simp [interval, endHom, affineGerm]
      rfl
  have hout : ∀ᶠ s in 𝓝[≤] (0 : ℝ), (F (s, 0)).2.2 = 2 * s := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hO hO₂), nhdsWithin_le_nhds hmem,
      nhdsWithin_le_nhds (hθ hq), nhdsWithin_le_nhds (Ici_mem_nhds (neg_lt_zero.2 one_half_pos))]
      with s hs ho hm ht h1
    have h₃ := h₂ (s, 0) ho hm (ht hm) trivial trivial trivial
    have h₄ := hinj (h₃.trans (Eq.trans ?_ (hψ ⟨1 + 2 * s, by
      constructor <;> linarith [mem_Iic.1 hs, mem_Ici.1 h1]⟩).symm))
    · have h₅ : (θ.toEmb.toFun ⟨(s, 0), hm⟩).2.2 + 1 = 1 + 2 * s := congrArg (fun z => z.1.2.2) h₄
      have h₆ : (θ.toEmb.toFun ⟨(s, 0), hm⟩).2.2 = 2 * s := by linarith
      exact (congrArg (fun z => z.2.2) (hG ⟨_, hm⟩)).trans h₆
    · simp [interval, endHom, affineGerm, pointDoubling, doublingHom, doublingTop, doubling_apply]
      exact Prod.ext (add_comm _ _) rfl
  have d₁ := (hγ.hasDerivAt.hasDerivWithinAt (s := Ici 0)).congr_of_eventuallyEq
    (hin.mono fun _ h => h.symm) (hin.self_of_nhdsWithin self_mem_Ici).symm
  have d₂ := (hγ.hasDerivAt.hasDerivWithinAt (s := Iic 0)).congr_of_eventuallyEq
    (hout.mono fun _ h => h.symm) (hout.self_of_nhdsWithin self_mem_Iic).symm
  have e₁ := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ d₁ (hasDerivWithinAt_id _ _)
  have e₂ := (uniqueDiffWithinAt_Iic (0 : ℝ)).eq_deriv _ d₂ 
    ((hasDerivAt_id (0 : ℝ)).const_mul 2).hasDerivWithinAt
  linarith

/-- A cylinder starts and ends at different points, so no map that puts both ends of the point at
one end of the interval shows a cylinder. -/
theorem IsCylinderAlong.ne {n : ℕ} {A B : HaloedObject n} {V : HaloedBordism A B}
    {f : A.HaloDiffeo B} {Φ : Diffeomorph (A.X.I.prod (𝓡∂ 1)) V.W.I (A.X.M × unitInterval) V.W.M ∞}
    (h : V.IsCylinderAlong f Φ) (a : A.X.M) : Φ (a, 0) ≠ V.inclOut (f.toDiffeo a) := fun e =>
  disjoint_left.1 V.disjoint_range ⟨a, rfl⟩ ⟨f.toDiffeo a, ((h.1 a).symm.trans e).symm⟩

/-- The linear squeeze `(x, y) ↦ (a x, b y)` of the plane, read on `ℝ² × pt`. -/
def planeSqueeze (a b : ℝˣ) : ((ℝ × ℝ) × EuclideanSpace ℝ (Fin 0)) ≃L[ℝ] ℝ × ℝ :=
  (ContinuousLinearEquiv.prodUnique ℝ (ℝ × ℝ) (EuclideanSpace ℝ (Fin 0))).trans
    ((ContinuousLinearEquiv.smulLeft a).prodCongr (ContinuousLinearEquiv.smulLeft b))

/-- The value of a squeeze. -/
theorem planeSqueeze_apply (a b : ℝˣ) (x y : ℝ) :
    planeSqueeze a b ((x, y), 0) = ((a : ℝ) * x, (b : ℝ) * y) := rfl

/-- A product of two smooth closed embeddings of the interval is one of the square. -/
theorem isSmoothClosedEmbedding_prodMap {σ τ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1}
    (hσ : Bordism.IsSmoothClosedEmbedding (𝓡∂ 1) (𝓡∂ 1) σ)
    (hτ : Bordism.IsSmoothClosedEmbedding (𝓡∂ 1) (𝓡∂ 1) τ) :
    Bordism.IsSmoothClosedEmbedding squareCat.I squareCat.I (Prod.map σ τ) := by
  refine ⟨hσ.1.prodMap hτ.1, (hσ.1.prodMap hτ.1).continuous.isClosedEmbedding
    (hσ.2.1.injective.prodMap hτ.2.1.injective), fun p => ?_⟩
  rw [mfderiv_prodMap (hσ.1.mdifferentiableAt (by simp)) (hτ.1.mdifferentiableAt (by simp))]
  exact (hσ.2.2 _).prodMap (hτ.2.2 _)

/-- The identity of the interval is a smooth closed embedding. -/
theorem isSmoothClosedEmbedding_id :
    Bordism.IsSmoothClosedEmbedding (𝓡∂ 1) (𝓡∂ 1) (id : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) :=
  ⟨contMDiff_id, Topology.IsClosedEmbedding.id, fun x => by
    rw [mfderiv_id]
    exact Function.injective_id⟩

/-- Squeezes preserve the empty coorientation of the square. -/
theorem preservesCoorientation_square {f : squareCat.M → squareCat.M}
    (χ : squareHalo.Germ squareHalo.Y (squareHalo.emb.toFun ∘ f)) : χ.PreservesCoorientation :=
  fun x => ⟨frameBasis squareEmb squareEmb_codim _ square_frame x,
    frameBasis squareEmb squareEmb_codim _ square_frame (f x), rfl, rfl,
    fun i => (Fin.cast squareEmb_codim i).elim0⟩

/-- Two squares stacked are the square: the halves `[0, 1/2]` and `[1/2, 1]` of the height. -/
theorem isVerticalGluing_square :
    IdSquare.idSquareBord_prepWitness.IsVerticalGluing IdSquare.idSquareBord_prepWitness
      IdSquare.idSquareBord_prepWitness := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 2⁻¹ := ⟨le_rfl, by norm_num⟩
  have h1 : (2 : ℝ)⁻¹ ∈ Icc (0 : ℝ) 2⁻¹ := ⟨by norm_num, le_rfl⟩
  have e10 : halfMap 0 1 = halfMap 2⁻¹ 0 := Subtype.ext (by
    rw [coe_halfMap h0, coe_halfMap h1]
    show (1 : ℝ) / 2 + 0 = 0 / 2 + 2⁻¹
    ring)
  have mono : ∀ {c : ℝ}, c ∈ Icc (0 : ℝ) 2⁻¹ → StrictMono (halfMap c) := fun hc t u h =>
    Subtype.coe_lt_coe.1 (by
      rw [coe_halfMap hc, coe_halfMap hc]
      linarith [Subtype.coe_lt_coe.2 h])
  have hz : halfMap 0 0 = 0 := Subtype.ext (by
    rw [coe_halfMap h0]
    show (0 : ℝ) / 2 + 0 = 0
    ring)
  have ho : halfMap 2⁻¹ 1 = 1 := Subtype.ext (by
    rw [coe_halfMap h1]
    show (1 : ℝ) / 2 + 2⁻¹ = 1
    ring)
  refine ⟨⟨rfl, ⟨univ, Filter.univ_mem, fun _ _ _ _ _ => rfl⟩,
      ⟨univ, Filter.univ_mem, fun _ _ _ _ _ => rfl⟩⟩,
    ⟨rfl, ⟨univ, Filter.univ_mem, fun _ _ _ _ _ => rfl⟩,
      ⟨univ, Filter.univ_mem, fun _ _ _ _ _ => rfl⟩⟩,
    Prod.map id (halfMap 0), Prod.map id (halfMap 2⁻¹),
    isSmoothClosedEmbedding_prodMap isSmoothClosedEmbedding_id
      (isSmoothClosedEmbedding_halfMap h0),
    isSmoothClosedEmbedding_prodMap isSmoothClosedEmbedding_id
      (isSmoothClosedEmbedding_halfMap h1), ?_, ?_, ?_, ?_, ?_,
    ⟨halfMap 0, halfMap 2⁻¹, (isSmoothClosedEmbedding_halfMap h0).1.continuous,
      (isSmoothClosedEmbedding_halfMap h1).1.continuous, mono h0, mono h1, hz, e10, ho,
      fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩,
    ⟨topNbhd squareEmb, affineGerm (planeSqueeze 1 half) (0, 0), fun p => ?_⟩,
    ⟨topNbhd squareEmb, affineGerm (planeSqueeze 1 half) (0, 2⁻¹), fun p => ?_⟩,
    preservesCoorientation_square _, preservesCoorientation_square _, ?_⟩
  · refine eq_univ_of_forall fun (q : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) => ?_
    have ht := q.2.2
    rcases le_total (q.2 : ℝ) 2⁻¹ with h | h
    · exact Or.inl ⟨(q.1, ⟨2 * (q.2 : ℝ), by linarith [ht.1], by linarith⟩),
        Prod.ext rfl (Subtype.ext (by
          show (halfMap 0 _ : ℝ) = _
          rw [coe_halfMap h0]; ring))⟩
    · exact Or.inr ⟨(q.1, ⟨2 * (q.2 : ℝ) - 1, by linarith, by linarith [ht.2]⟩),
        Prod.ext rfl (Subtype.ext (by
          show (halfMap 2⁻¹ _ : ℝ) = _
          rw [coe_halfMap h1]; ring))⟩
  · ext (q : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1)
    constructor
    · rintro ⟨⟨(u : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1), rfl⟩,
        ⟨(v : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1), hv⟩⟩
      have h : (halfMap 2⁻¹ v.2 : ℝ) = halfMap 0 u.2 :=
        congrArg Subtype.val (congrArg Prod.snd hv)
      rw [coe_halfMap h0, coe_halfMap h1] at h
      refine ⟨u.1, Prod.ext rfl (congrArg (halfMap 0) (Subtype.ext ?_))⟩
      show (1 : ℝ) = u.2
      linarith [u.2.2.2, v.2.2.1]
    · rintro ⟨x, rfl⟩
      exact ⟨⟨_, rfl⟩, (x, i₀), Prod.ext rfl e10.symm⟩
  · funext x
    exact Prod.ext rfl e10
  · funext x
    exact Prod.ext rfl hz
  · funext x
    exact Prod.ext rfl ho
  · show planeSqueeze 1 half (((p.1 : ℝ), (p.2 : ℝ)), 0) + (0, 0) =
      ((p.1 : ℝ), (halfMap 0 p.2 : ℝ))
    rw [planeSqueeze_apply, coe_halfMap h0]
    refine Prod.ext ?_ ?_
    · show (1 : ℝ) * (p.1 : ℝ) + 0 = p.1
      ring
    · show (2 : ℝ)⁻¹ * (p.2 : ℝ) + 0 = (p.2 : ℝ) / 2 + 0
      ring
  · show planeSqueeze 1 half (((p.1 : ℝ), (p.2 : ℝ)), 0) + (0, 2⁻¹) =
      ((p.1 : ℝ), (halfMap 2⁻¹ p.2 : ℝ))
    rw [planeSqueeze_apply, coe_halfMap h1]
    refine Prod.ext ?_ ?_
    · show (1 : ℝ) * (p.1 : ℝ) + 0 = p.1
      ring
    · show (2 : ℝ)⁻¹ * (p.2 : ℝ) + 2⁻¹ = (p.2 : ℝ) / 2 + 2⁻¹
      ring
  · refine Filter.mem_of_superset Filter.univ_mem fun (y : ℝ × ℝ) _ =>
      Or.inl ⟨⟨(y.1, 2 * y.2), trivial⟩, ?_⟩
    show planeSqueeze 1 half ((y.1, 2 * y.2), 0) + (0, 0) = y
    rw [planeSqueeze_apply]
    refine Prod.ext ?_ ?_
    · show (1 : ℝ) * y.1 + 0 = y.1
      ring
    · show (2 : ℝ)⁻¹ * (2 * y.2) + 0 = y.2
      ring

/-- Two squares side by side are the square: the halves `[0, 1/2]` and `[1/2, 1]` of the width. -/
theorem isSideGluing_square :
    IdSquare.idSquareBord_prepWitness.IsSideGluing IdSquare.idSquareBord_prepWitness
      IdSquare.idSquareBord_prepWitness (halfMap 0) (halfMap 2⁻¹) (halfMap 0) (halfMap 2⁻¹) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 2⁻¹ := ⟨le_rfl, by norm_num⟩
  have h1 : (2 : ℝ)⁻¹ ∈ Icc (0 : ℝ) 2⁻¹ := ⟨by norm_num, le_rfl⟩
  have e10 : halfMap 0 1 = halfMap 2⁻¹ 0 := Subtype.ext (by
    rw [coe_halfMap h0, coe_halfMap h1]
    show (1 : ℝ) / 2 + 0 = 0 / 2 + 2⁻¹
    ring)
  have hz : halfMap 0 0 = 0 := Subtype.ext (by
    rw [coe_halfMap h0]
    show (0 : ℝ) / 2 + 0 = 0
    ring)
  have ho : halfMap 2⁻¹ 1 = 1 := Subtype.ext (by
    rw [coe_halfMap h1]
    show (1 : ℝ) / 2 + 2⁻¹ = 1
    ring)
  refine ⟨Prod.map (halfMap 0) id, Prod.map (halfMap 2⁻¹) id,
    isSmoothClosedEmbedding_prodMap (isSmoothClosedEmbedding_halfMap h0)
      isSmoothClosedEmbedding_id,
    isSmoothClosedEmbedding_prodMap (isSmoothClosedEmbedding_halfMap h1)
      isSmoothClosedEmbedding_id, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl,
    ⟨topNbhd squareEmb, affineGerm (planeSqueeze half 1) (0, 0), fun p => ?_⟩,
    ⟨topNbhd squareEmb, affineGerm (planeSqueeze half 1) (2⁻¹, 0), fun p => ?_⟩,
    preservesCoorientation_square _, preservesCoorientation_square _, ?_⟩
  · refine eq_univ_of_forall fun (q : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) => ?_
    have ht := q.1.2
    rcases le_total (q.1 : ℝ) 2⁻¹ with h | h
    · exact Or.inl ⟨(⟨2 * (q.1 : ℝ), by linarith [ht.1], by linarith⟩, q.2),
        Prod.ext (Subtype.ext (by
          show (halfMap 0 _ : ℝ) = _
          rw [coe_halfMap h0]; ring)) rfl⟩
    · exact Or.inr ⟨(⟨2 * (q.1 : ℝ) - 1, by linarith, by linarith [ht.2]⟩, q.2),
        Prod.ext (Subtype.ext (by
          show (halfMap 2⁻¹ _ : ℝ) = _
          rw [coe_halfMap h1]; ring)) rfl⟩
  · ext (q : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1)
    constructor
    · rintro ⟨⟨(u : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1), rfl⟩,
        ⟨(v : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1), hv⟩⟩
      have h : (halfMap 2⁻¹ v.1 : ℝ) = halfMap 0 u.1 :=
        congrArg Subtype.val (congrArg Prod.fst hv)
      rw [coe_halfMap h0, coe_halfMap h1] at h
      refine ⟨((0 : EuclideanSpace ℝ (Fin 0)), u.2),
        Prod.ext (congrArg (halfMap 0) (Subtype.ext ?_)) rfl⟩
      show (1 : ℝ) = u.1
      linarith [u.1.2.2, v.1.2.1]
    · rintro ⟨x, rfl⟩
      exact ⟨⟨_, rfl⟩, (i₀, x.2), Prod.ext e10.symm rfl⟩
  · funext x
    exact Prod.ext e10 rfl
  · funext x
    exact Prod.ext hz rfl
  · funext x
    exact Prod.ext ho rfl
  · show planeSqueeze half 1 (((p.1 : ℝ), (p.2 : ℝ)), 0) + (0, 0) =
      ((halfMap 0 p.1 : ℝ), (p.2 : ℝ))
    rw [planeSqueeze_apply, coe_halfMap h0]
    refine Prod.ext ?_ ?_
    · show (2 : ℝ)⁻¹ * (p.1 : ℝ) + 0 = (p.1 : ℝ) / 2 + 0
      ring
    · show (1 : ℝ) * (p.2 : ℝ) + 0 = p.2
      ring
  · show planeSqueeze half 1 (((p.1 : ℝ), (p.2 : ℝ)), 0) + (2⁻¹, 0) =
      ((halfMap 2⁻¹ p.1 : ℝ), (p.2 : ℝ))
    rw [planeSqueeze_apply, coe_halfMap h1]
    refine Prod.ext ?_ ?_
    · show (2 : ℝ)⁻¹ * (p.1 : ℝ) + 2⁻¹ = (p.1 : ℝ) / 2 + 2⁻¹
      ring
    · show (1 : ℝ) * (p.2 : ℝ) + 0 = p.2
      ring
  · refine Filter.mem_of_superset Filter.univ_mem fun (y : ℝ × ℝ) _ =>
      Or.inl ⟨⟨(2 * y.1, y.2), trivial⟩, ?_⟩
    show planeSqueeze half 1 ((2 * y.1, y.2), 0) + (0, 0) = y
    rw [planeSqueeze_apply]
    refine Prod.ext ?_ ?_
    · show (2 : ℝ)⁻¹ * (2 * y.1) + 0 = y.1
      ring
    · show (1 : ℝ) * y.2 + 0 = y.2
      ring

/-- A square is not itself side by side with itself: the pieces would meet in more than their
common side. -/
theorem not_isSideGluing_id :
    ¬ IdSquare.idSquareBord_prepWitness.IsSideGluing IdSquare.idSquareBord_prepWitness
      IdSquare.idSquareBord_prepWitness id id id id := by
  rintro ⟨j₁, j₂, hj₁, -, -, h, -, -, -, hV₁, hV₂, -⟩
  obtain ⟨x, hx⟩ : j₁ ((i₀, i₀) : squareCat.M) ∈
      range (j₁ ∘ IdSquare.idSquareBord_prepWitness.fB) :=
    h ▸ ⟨⟨_, rfl⟩, ⟨(i₀, i₀), (congrFun hV₂ i₀).symm.trans (congrFun hV₁ i₀)⟩⟩
  exact one_ne_zero (congrArg Subtype.val (congrArg Prod.fst (hj₁.2.1.injective hx)))

/-- The disjoint union of two empty 2-bordisms is the empty one. -/
theorem isDisjointUnionAlong_empty :
    EmptyBordism.emptyTwoBordism.IsDisjointUnionAlong EmptyBordism.emptyTwoBordism
      EmptyBordism.emptyTwoBordism id id id id id id id id := by
  have : IsEmpty EmptyBordism.emptyTwoBordism.S.M := inferInstanceAs (IsEmpty Empty)
  have : IsEmpty EmptyBordism.emptyBord.W.M := inferInstanceAs (IsEmpty Empty)
  have : IsEmpty EmptyBordism.emptyObj.X.M := inferInstanceAs (IsEmpty Empty)
  refine ⟨isEmptyElim, isEmptyElim, EmptyBordism.isSmoothClosedEmbedding_of_isEmpty _,
    EmptyBordism.isSmoothClosedEmbedding_of_isEmpty _,
    isCompl_iff.2 ⟨disjoint_left.2 fun _ ⟨x, _⟩ => isEmptyElim x,
      codisjoint_iff.2 (eq_univ_of_forall fun x => isEmptyElim x)⟩,
    funext fun x => isEmptyElim x, funext fun x => isEmptyElim x, funext fun x => isEmptyElim x,
    funext fun x => isEmptyElim x, fun a => isEmptyElim a, fun a => isEmptyElim a,
    fun a => isEmptyElim a, fun a => isEmptyElim a, ⟨EmptyBordism.emptyGerm _ _ _, ?_⟩,
    ⟨EmptyBordism.emptyGerm _ _ _, ?_⟩⟩ <;> exact fun x => isEmptyElim x

/-- A square is not the disjoint union of itself with itself. -/
theorem not_isDisjointUnionAlong_square :
    ¬ IdSquare.idSquareBord_prepWitness.IsDisjointUnionAlong IdSquare.idSquareBord_prepWitness
      IdSquare.idSquareBord_prepWitness id id id id id id id id := by
  rintro ⟨m, m', -, -, h, hV, hV', -⟩
  exact disjoint_left.1 h.disjoint ⟨_, congrFun hV i₀⟩ ⟨_, congrFun hV' i₀⟩

end HaloTwist

namespace HaloedBordism

/-- In a stack the sides run from the bottom of the lower piece to the top of the upper one. -/
theorem TwoBordism.IsVerticalGluing.ends {n : ℕ} {A B A' B' A'' B'' : HaloedObject n}
    {V : HaloedBordism A B} {W : HaloedBordism A' B'} {U : HaloedBordism A'' B''}
    {hA : A.HaloDiffeo A'} {hB : B.HaloDiffeo B'} {hA' : A'.HaloDiffeo A''}
    {hB' : B'.HaloDiffeo B''} {hA'' : A.HaloDiffeo A''} {hB'' : B.HaloDiffeo B''}
    {α : V.TwoBordism W hA hB} {β : W.TwoBordism U hA' hB'} {T : V.TwoBordism U hA'' hB''}
    (h : α.IsVerticalGluing β T) :
    ∃ (j₁ : α.S.M → T.S.M) (j₂ : β.S.M → T.S.M), (∀ a, T.fA (a, 0) = j₁ (α.fA (a, 0))) ∧
      (∀ a, T.fA (a, 1) = j₂ (β.fA (hA.toDiffeo a, 1))) ∧
      ∀ b, T.fB (b, 1) = j₂ (β.fB (hB.toDiffeo b, 1)) := by
  obtain ⟨-, -, j₁, j₂, -, -, -, -, -, -, -, ⟨σ₁, σ₂, -, -, -, -, h0, -, h1, hA₁, hA₂, -, hB₂⟩,
    -⟩ := h
  exact ⟨j₁, j₂, fun a => by rw [hA₁ a 0, h0], fun a => by rw [hA₂ a 1, h1],
    fun b => by rw [hB₂ b 1, h1]⟩

end HaloedBordism

namespace HaloedBordism.Elbow

open SmoothManifoldCat TopologicalSpace PointInterval EmptyBordism

attribute [local instance] pairCharts pairSmooth

/-- The two points, each cooriented into the interval that joins them: the object `pt₊ ⊔ pt₋`
without orientation. -/
def pair : HaloedObject 0 where
  X := pairCat
  finrank_eq := by simp
  compactSpace := inferInstanceAs (CompactSpace (Fin 2))
  boundaryless := inferInstance
  halo :=
    { low := ⟨vecCat ℝ, pairLowEmb, by simp [InteriorEmbedding.dim],
        pairCoorientation pairLowEmb pairLowEmb_codim _ fun i => pairLow_frame (dir i)⟩
      top := ⟨vecCat (ℝ × ℝ), pairTopEmb, by simp [InteriorEmbedding.dim, finrank_prod],
        pairCoorientation pairTopEmb pairTopEmb_codim _ fun i => pairTop_frame (dir i)⟩
      incl := ⟨topNbhd pairLowEmb, affineGerm (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)) 0,
        fun i => by simp [pairTopEmb, pairLowEmb, affineGerm]⟩ }

/-- The two points onto the two ends of the interval. -/
def pairHom : pair.halo.Hom intervalHalo posIcc where
  low := ⟨topNbhd pairLowEmb, affineGerm (ContinuousLinearEquiv.prodUnique ℝ ℝ
      (EuclideanSpace ℝ (Fin 0))) 0, fun i => by
    simp [pair, intervalHalo, intervalLowEmb, pairLowEmb, affineGerm]
    rfl⟩
  top := ⟨topNbhd pairTopEmb, affineGerm (ContinuousLinearEquiv.prodUnique ℝ (ℝ × ℝ)
      (EuclideanSpace ℝ (Fin 0))) 0, fun i => by
    simp [pair, intervalHalo, intervalTopEmb, pairTopEmb, affineGerm]
    rfl⟩
  incl_comm _ _ _ _ _ := by
    simp [pair, intervalHalo, affineGerm]

/-- Close to each end, the direction into the interval stays in it. -/
theorem pos_add_mem (i : Fin 2) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    t * (dir i : ℝ) + pos i ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h₀, h₁⟩ := ht
  fin_cases i <;> simp [dir, pos] <;> constructor <;> linarith

/-- Both ends are incoming: the directions point into the interval. -/
theorem pairHom_low_isNormalTo :
    pairHom.low.IsNormalTo (range intervalHalo.low.emb.toFun) 1 := by
  intro i
  refine ⟨frameBasis pairLowEmb pairLowEmb_codim _ (pairLow_frame (dir i)) i, rfl, fun j => ?_⟩
  refine ⟨(dir i : ℝ), (frameBasis_apply pairLowEmb pairLowEmb_codim _ (pairLow_frame (dir i))
    i j).trans (congrArg _ (Matrix.cons_val_fin_one _ _ _)),
    fun t => t • (dir i : ℝ) + pos i, by simp [intervalHalo, intervalLowEmb]; rfl,
    contMDiff_iff_contDiff.mpr (by fun_prop), ?_, 1, one_pos,
    fun t ht => ⟨⟨_, pos_add_mem i ht⟩, by simp [intervalHalo, intervalLowEmb]⟩⟩
  exact (mfderiv_line (dir i : ℝ) (pos i)).trans (mfderiv_opens_affine ⊤
    (ContinuousLinearEquiv.prodUnique ℝ ℝ (EuclideanSpace ℝ (Fin 0))) 0
    ⟨pairLowEmb.toFun i, trivial⟩ (dir i : ℝ)).symm

/-- At both ends the second vector of the frame is the coorientation `e₂` of the interval. -/
theorem pairHom_isTopNormalTo : pairHom.IsTopNormalTo 1 := by
  intro i
  refine ⟨frameBasis pairTopEmb pairTopEmb_codim _ (pairTop_frame (dir i)) i, rfl, fun j => ?_⟩
  have hv := frameBasis_apply pairTopEmb pairTopEmb_codim _ (pairTop_frame (dir i)) i j
  generalize hk : finCongr pairTopEmb_codim j = k at hv
  have hjk : j.val = k.val := by rw [← hk]; rfl
  refine ⟨_, hv, fun hj => ?_, fun hj => ?_⟩
  · obtain rfl : k = 0 := Fin.ext (hjk ▸ hj)
    refine ⟨fun t => t • ((dir i : ℝ), (0 : ℝ)) + (pos i, 0),
      by simp [intervalHalo, intervalTopEmb, posIcc], contMDiff_iff_contDiff.mpr (by fun_prop), ?_,
      1, one_pos, fun t _ => ⟨⟨t * (dir i : ℝ) + pos i, trivial⟩,
        by simp [intervalHalo, affineGerm]⟩,
      fun t ht => ⟨⟨_, pos_add_mem i ht⟩, by simp [intervalHalo, intervalTopEmb]⟩⟩
    exact (mfderiv_line _ _).trans (mfderiv_opens_affine ⊤
      (ContinuousLinearEquiv.prodUnique ℝ (ℝ × ℝ) (EuclideanSpace ℝ (Fin 0))) 0
      ⟨pairTopEmb.toFun i, trivial⟩ ((dir i : ℝ), (0 : ℝ))).symm
  · obtain rfl : k = 1 := Fin.ext (hjk ▸ hj)
    refine ⟨frameBasis intervalTopEmb intervalTopEmb_codim _ intervalTop_frame _, rfl,
      fun j' => ?_⟩
    refine (frameBasis_apply intervalTopEmb intervalTopEmb_codim _ intervalTop_frame _ j').trans
      (congrArg _ (Eq.trans ?_ (mfderiv_opens_affine ⊤
        (ContinuousLinearEquiv.prodUnique ℝ (ℝ × ℝ) (EuclideanSpace ℝ (Fin 0))) 0
        ⟨pairTopEmb.toFun i, trivial⟩ ((0 : ℝ), (1 : ℝ))).symm))
    simp

/-- The elbow `e` as a haloed 1-bordism from the two points to the empty object. -/
def elbow : HaloedBordism pair emptyObj where
  W := intervalCat
  finrank_eq := by simp
  compactSpace := inferInstance
  halo := intervalHalo
  inclIn := posIcc
  inclOut := isEmptyElim
  injective := ⟨fun _ _ h => pos_injective (congrArg Subtype.val h), fun x => isEmptyElim x⟩
  disjoint_range := Set.disjoint_left.2 fun _ _ ⟨x, _⟩ => isEmptyElim x
  range_union := by
    rw [range_eq_empty (isEmptyElim : emptyObj.X.M → intervalCat.M), union_empty, boundary_Icc]
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      change Fin 2 at i
      fin_cases i
      · exact Or.inl (Subtype.ext (by simp [posIcc, pos]))
      · exact Or.inr (Subtype.ext (by simp [posIcc, pos]))
    · rintro (rfl | rfl)
      · exact ⟨(0 : Fin 2), Subtype.ext (by simp [posIcc, pos])⟩
      · exact ⟨(1 : Fin 2), Subtype.ext (by simp [posIcc, pos])⟩
  idIn := pairHom
  idIn_normal := pairHom_low_isNormalTo
  idIn_top_normal := pairHom_isTopNormalTo
  idOut := emptyHaloHom _ _
  idOut_normal x := isEmptyElim x
  idOut_top_normal x := isEmptyElim x

/-- The elbow as an object of `(Bord₂)₁`. -/
def elbowCell : Cell 0 := ⟨pair, emptyObj, elbow⟩

end HaloedBordism.Elbow

namespace HaloedObject

/-- A strip with a vertical germ over it lies in the closure of the side that the germ meets. -/
theorem VerticalGerm.apply_mem_closure {n : ℕ} {A : HaloedObject n} {Y : SmoothManifoldCat}
    {f : A.X.M × unitInterval → Y.M} {R : Set Y.M} {s : ℝ} (ψ : A.VerticalGerm Y f R s)
    (p : A.X.M × unitInterval) : f p ∈ closure R := by
  obtain ⟨a, t⟩ := p
  obtain ⟨ε, hε, H⟩ := ψ.mem a t
  rw [← ψ.apply_zero a t, mem_closure_iff_nhds]
  intro V hV
  obtain ⟨W, hW, hWV⟩ := (mem_nhds_subtype _ _ _).1
    (ψ.toEmb.isSmoothEmbedding.isEmbedding.continuous.continuousAt.preimage_mem_nhds hV)
  have hc : Continuous fun r : ℝ => (a, (s * r, (t : ℝ))) := by fun_prop
  have h : ∀ U ∈ 𝓝 (a, ((0 : ℝ), (t : ℝ))), ∀ᶠ r in 𝓝[>] (0 : ℝ), (a, (s * r, (t : ℝ))) ∈ U :=
    fun U hU => nhdsWithin_le_nhds (hc.continuousAt.preimage_mem_nhds (by simpa using hU))
  obtain ⟨r, ⟨h₁, h₂⟩, h₃⟩ := (((h W hW).and (h _ (ψ.nbhd.2.mem_nhds (ψ.mem_nbhd a t)))).and
    (Ioo_mem_nhdsGT hε)).exists
  exact ⟨_, hWV (a := ⟨_, h₂⟩) h₁, H r h₃ h₂⟩

/-- A strip with a vertical germ over it is embedded. -/
theorem VerticalGerm.isEmbedding {n : ℕ} {A : HaloedObject n} {Y : SmoothManifoldCat}
    {f : A.X.M × unitInterval → Y.M} {R : Set Y.M} {s : ℝ} (ψ : A.VerticalGerm Y f R s) :
    IsEmbedding f := by
  have hf : f = ψ.toEmb.toFun ∘ fun p => ⟨_, ψ.mem_nbhd p.1 p.2⟩ :=
    funext fun p => (ψ.apply_zero p.1 p.2).symm
  rw [hf]
  refine ψ.toEmb.isSmoothEmbedding.isEmbedding.comp (.codRestrict ?_ _ _)
  exact IsEmbedding.id.prodMap ((isEmbedding_prodMkRight (0 : ℝ)).comp .subtypeVal)

end HaloedObject

namespace HaloedBordism

/-- The germs of an isomorphism matter for its cylinder: a cylinder of one isomorphism need not be
one of another isomorphism over the same diffeomorphism, with the same map from the product. -/
theorem exists_not_isCylinderAlong :
    ∃ (A B : HaloedObject 0) (V : HaloedBordism A B) (f g : A.HaloDiffeo B)
      (Φ : Diffeomorph (A.X.I.prod (𝓡∂ 1)) V.W.I (A.X.M × unitInterval) V.W.M ∞),
      g.toDiffeo = f.toDiffeo ∧ V.IsCylinderAlong f Φ ∧ ¬ V.IsCylinderAlong g Φ :=
  ⟨_, _, _, .refl _, PointInterval.pointDoubling, _, rfl, HaloTwist.isCylinderAlong_interval,
    HaloTwist.not_isCylinderAlong_pointDoubling⟩

/-- In an object of `(Bord_d)₁` the boundary of the bordism is made up of its source and its
target. -/
theorem Cell.encard_boundary {n : ℕ} (c : HaloedBordism.Cell n) :
    (c.bord.W.I.boundary c.bord.W.M).encard = ENat.card c.src.X.M + ENat.card c.tgt.X.M :=
  c.bord.encard_boundary

/-- There is an elbow: a bordism with two points at its source and none at its target, both on
the boundary. -/
theorem Cell.exists_elbow : ∃ c : HaloedBordism.Cell 0,
    ENat.card c.src.X.M = 2 ∧ IsEmpty c.tgt.X.M ∧
      range c.bord.inclIn = c.bord.W.I.boundary _ :=
  ⟨Elbow.elbowCell, show ENat.card (Fin 2) = 2 by simp,
    inferInstanceAs (IsEmpty Empty), by
      have : IsEmpty Elbow.elbowCell.tgt.X.M := inferInstanceAs (IsEmpty Empty)
      rw [← Elbow.elbowCell.bord.range_union, range_eq_empty Elbow.elbowCell.bord.inclOut,
        union_empty]⟩

/-- In a pushout along the halations the glued halations are covered near the glued manifold by
those of the pieces: this follows from the covering of the manifold alone. -/
theorem IsHaloGluing.nhds_of_cover {n : ℕ} {A B C : HaloedObject n}
    {V : HaloedBordism A B} {V' : HaloedBordism B C} {V'' : HaloedBordism A C}
    {k₁ : V.W.M → V''.W.M} {k₂ : V'.W.M → V''.W.M}
    (H₁ : V.halo.Hom V''.halo k₁) (H₂ : V'.halo.Hom V''.halo k₂)
    (hc : range k₁ ∪ range k₂ = univ) :
    range H₁.low.toEmb.toFun ∪ range H₂.low.toEmb.toFun ∈
        𝓝ˢ (range V''.halo.low.emb.toFun) ∧
      range H₁.top.toEmb.toFun ∪ range H₂.top.toEmb.toFun ∈
        𝓝ˢ (range V''.halo.top.emb.toFun) :=
  range_union_mem_nhdsSet_of_cover H₁ H₂ hc

/-- The local model does not matter for 2-bordisms either: one that is isomorphic to `α` relative to
the boundary, in whatever charts, has the disjoint unions of `α`. -/
theorem TwoBordism.isDisjointUnionAlong_of_isomorphic {n : ℕ} {A B A' B' : HaloedObject n}
    {V : HaloedBordism A B} {W : HaloedBordism A' B'} {hA : A.HaloDiffeo A'} {hB : B.HaloDiffeo B'}
    {α α' : V.TwoBordism W hA hB} (e : α'.Isomorphic α) {A₁ B₁ A₁' B₁' A₂ B₂ A₂' B₂' : HaloedObject n}
    {V₁ : HaloedBordism A₁ B₁} {W₁ : HaloedBordism A₁' B₁'} {V₂ : HaloedBordism A₂ B₂}
    {W₂ : HaloedBordism A₂' B₂'} {hA₁ : A₁.HaloDiffeo A₁'} {hB₁ : B₁.HaloDiffeo B₁'}
    {hA₂ : A₂.HaloDiffeo A₂'} {hB₂ : B₂.HaloDiffeo B₂'} (β : V₁.TwoBordism W₁ hA₁ hB₁)
    (T : V₂.TwoBordism W₂ hA₂ hB₂) {k : V.W.M → V₂.W.M} {k' : V₁.W.M → V₂.W.M} {l : W.W.M → W₂.W.M}
    {l' : W₁.W.M → W₂.W.M} {i : A.X.M → A₂.X.M} {i' : A₁.X.M → A₂.X.M} {j : B.X.M → B₂.X.M}
    {j' : B₁.X.M → B₂.X.M} (h : α.IsDisjointUnionAlong β T k k' l l' i i' j j') :
    α'.IsDisjointUnionAlong β T k k' l l' i i' j j' :=
  h.of_isomorphic e

end HaloedBordism

namespace AdditionalLemmas.HaloedStrips

open Topology TopologicalSpace SmoothManifoldCat HaloedBordism HaloedBordism.PointInterval

attribute [local instance] finCharts finSmooth

section Line

variable {X Y : SmoothManifoldCat}

/-- A manifold embedded in the line `ℝ × {0}` of the plane, with its neighbourhoods in both. -/
def lineHalo (e : InteriorEmbedding X (vecCat ℝ)) (e' : InteriorEmbedding X (vecCat (ℝ × ℝ)))
    (o : e.Coorientation) (o' : e'.Coorientation) (h : ∀ x, e'.toFun x = (e.toFun x, 0)) :
    X.HaloPair 0 where
  low := ⟨vecCat ℝ, e, by simp only [InteriorEmbedding.dim, finrank_self, zero_add], o⟩
  top := ⟨vecCat (ℝ × ℝ), e', by simp only [InteriorEmbedding.dim, finrank_prod,
      finrank_self, Nat.reduceAdd, zero_add], o'⟩
  incl := ⟨topNbhd e, affineGerm (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)) 0, fun x => by
    rw [h]
    exact add_zero _⟩

variable {e : InteriorEmbedding X (vecCat ℝ)} {e' : InteriorEmbedding X (vecCat (ℝ × ℝ))}
  {o : e.Coorientation} {o' : e'.Coorientation} {h : ∀ x, e'.toFun x = (e.toFun x, 0)}
  {d : InteriorEmbedding Y (vecCat ℝ)} {d' : InteriorEmbedding Y (vecCat (ℝ × ℝ))}
  {q : d.Coorientation} {q' : d'.Coorientation} {k : ∀ y, d'.toFun y = (d.toFun y, 0)}

/-- A translation of the line as a map between the neighbourhoods of two manifolds in it. -/
def shift (a : ℝ) {φ : X.M → Y.M} (hφ : ∀ x, d.toFun (φ x) = e.toFun x + a) :
    (lineHalo e e' o o' h).Hom (lineHalo d d' q q' k) φ where
  low := ⟨topNbhd e, affineGerm (ContinuousLinearEquiv.prodUnique ℝ ℝ
      (EuclideanSpace ℝ (Fin 0))) a, fun x => (hφ x).symm⟩
  top := ⟨topNbhd e', affineGerm (ContinuousLinearEquiv.prodUnique ℝ (ℝ × ℝ)
      (EuclideanSpace ℝ (Fin 0))) (a, 0), fun x => by
    refine Eq.trans ?_ ((k (φ x)).trans (congrArg (·, (0 : ℝ)) (hφ x))).symm
    show e'.toFun x + (a, 0) = _
    rw [h]
    exact Prod.ext rfl (add_zero _)⟩
  incl_comm := fun (y : ℝ) _ _ _ _ => by
    show ((y, 0) : ℝ × ℝ) + 0 + (a, 0) = (y + a, 0) + 0
    simp

/-- A translation carries the direction `1` of the line into `Y` at sign `s` if it does so near
each point. -/
theorem shift_low_isNormalTo {he : e.codim = 1} {w : IsNormalFrame e ![(1 : ℝ)]} {a : ℝ}
    {φ : X.M → Y.M} (hφ : ∀ x, d.toFun (φ x) = e.toFun x + a) {s : ℝ}
    (hs : ∀ x, ∃ ε > (0 : ℝ), ∀ t ∈ Ioo 0 ε, s * t + d.toFun (φ x) ∈ range d.toFun) :
    (shift (o := frameCoorientation e he _ w) (o' := o') (h := h) (q := q) (q' := q') (k := k)
      a hφ).low.IsNormalTo (range d.toFun) s := by
  intro x
  obtain ⟨ε, hε, hs⟩ := hs x
  refine ⟨frameBasis e he _ w x, rfl, fun i => ⟨(1 : ℝ), (frameBasis_apply e he _ w x i).trans
    (congrArg _ (Matrix.cons_val_fin_one _ _ _)), fun t => t • (1 : ℝ) + d.toFun (φ x), ?_, ?_, ?_,
    ε, hε, fun t ht => ?_⟩⟩
  · show (0 : ℝ) • (1 : ℝ) + d.toFun (φ x) = d.toFun (φ x)
    simp
  · exact contMDiff_iff_contDiff.mpr (by fun_prop)
  · exact (mfderiv_line (1 : ℝ) _).trans (mfderiv_opens_affine ⊤
      (ContinuousLinearEquiv.prodUnique ℝ ℝ (EuclideanSpace ℝ (Fin 0))) a
      ⟨e.toFun x, trivial⟩ (1 : ℝ)).symm
  · show s * t * 1 + d.toFun (φ x) ∈ range d.toFun
    rw [mul_one]
    exact hs t ht

/-- A translation carries the frame `(e₁, e₂)` of a point of the line into `Y` at sign `s`, and to
the coorientation `e₂` of `Y`, if it carries `e₁` into `Y` at that sign. -/
theorem shift_isTopNormalTo {he : e'.codim = 2} {w : IsNormalFrame e' ![((1 : ℝ), (0 : ℝ)), (0, 1)]}
    {hd : d'.codim = 1} {v : IsNormalFrame d' ![((0 : ℝ), (1 : ℝ))]} {a : ℝ}
    {φ : X.M → Y.M} (hφ : ∀ x, d.toFun (φ x) = e.toFun x + a) {s : ℝ}
    (hs : ∀ x, ∃ ε > (0 : ℝ), ∀ t ∈ Ioo 0 ε, s * t + d.toFun (φ x) ∈ range d.toFun) :
    (shift (o := o) (o' := frameCoorientation e' he _ w) (h := h) (q := q)
      (q' := frameCoorientation d' hd _ v) (k := k) a hφ).IsTopNormalTo s := by
  intro x
  obtain ⟨ε, hε, hs⟩ := hs x
  refine ⟨frameBasis e' he _ w x, rfl, fun i => ?_⟩
  have hv := frameBasis_apply e' he _ w x i
  generalize hj : finCongr he i = j at hv
  have hij : i.val = j.val := by rw [← hj]; rfl
  refine ⟨_, hv, fun hi => ?_, fun hi => ?_⟩
  · obtain rfl : j = 0 := Fin.ext (hij ▸ hi)
    refine ⟨fun t => t • ((1 : ℝ), (0 : ℝ)) + (d.toFun (φ x), 0), ?_,
      contMDiff_iff_contDiff.mpr (by fun_prop), ?_, ε, hε,
      fun t _ => ⟨⟨t + d.toFun (φ x), trivial⟩, ?_⟩, fun t ht => ?_⟩
    · show (0 : ℝ) • ((1 : ℝ), (0 : ℝ)) + (d.toFun (φ x), 0) = d'.toFun (φ x)
      rw [k, zero_smul, zero_add]
    · exact (mfderiv_line _ _).trans (mfderiv_opens_affine ⊤
        (ContinuousLinearEquiv.prodUnique ℝ (ℝ × ℝ) (EuclideanSpace ℝ (Fin 0))) (a, 0)
        ⟨e'.toFun x, trivial⟩ ((1 : ℝ), (0 : ℝ))).symm
    · refine Prod.ext ?_ ?_
      · show t + d.toFun (φ x) + 0 = t * 1 + d.toFun (φ x)
        ring
      · show (0 : ℝ) + 0 = t * 0 + 0
        ring
    · obtain ⟨y, hy⟩ := hs t ht
      refine ⟨y, ?_⟩
      show d'.toFun y = (s * t) • ((1 : ℝ), (0 : ℝ)) + (d.toFun (φ x), 0)
      rw [k, hy]
      simp
  · obtain rfl : j = 1 := Fin.ext (hij ▸ hi)
    refine ⟨frameBasis d' hd _ v _, rfl, fun j' => ?_⟩
    refine (frameBasis_apply d' hd _ v _ j').trans (congrArg _ (Eq.trans ?_ (mfderiv_opens_affine ⊤
      (ContinuousLinearEquiv.prodUnique ℝ (ℝ × ℝ) (EuclideanSpace ℝ (Fin 0))) (a, 0)
      ⟨e'.toFun x, trivial⟩ ((0 : ℝ), (1 : ℝ))).symm))
    simp only [Matrix.cons_val_fin_one, ContinuousLinearEquiv.prodUnique_apply]

/-- A translation keeps constant coorientations. -/
theorem shift_preservesCoorientation {m m' : ℕ} {he : e.codim = m} {u : Fin m → ℝ}
    {w : IsNormalFrame e u} {he' : e'.codim = m'} {u' : Fin m' → ℝ × ℝ} {w' : IsNormalFrame e' u'}
    {hd : d.codim = m} {v : IsNormalFrame d u} {hd' : d'.codim = m'} {v' : IsNormalFrame d' u'}
    {a : ℝ} {φ : X.M → Y.M} (hφ : ∀ x, d.toFun (φ x) = e.toFun x + a) :
    (shift (o := frameCoorientation e he _ w) (o' := frameCoorientation e' he' _ w') (h := h)
      (q := frameCoorientation d hd _ v) (q' := frameCoorientation d' hd' _ v') (k := k)
      a hφ).PreservesCoorientation := by
  constructor
  · intro x
    refine ⟨frameBasis e he _ w x, frameBasis d hd _ v (φ x), rfl, rfl, fun i j hij => ⟨_,
      frameBasis_apply e he _ w x i, (frameBasis_apply d hd _ v (φ x) j).trans ?_⟩⟩
    rw [show finCongr hd j = finCongr he i from Fin.ext hij.symm]
    exact congrArg _ (mfderiv_opens_affine ⊤ (ContinuousLinearEquiv.prodUnique ℝ ℝ
      (EuclideanSpace ℝ (Fin 0))) a ⟨e.toFun x, trivial⟩ _).symm
  · intro x
    refine ⟨frameBasis e' he' _ w' x, frameBasis d' hd' _ v' (φ x), rfl, rfl, fun i j hij => ⟨_,
      frameBasis_apply e' he' _ w' x i, (frameBasis_apply d' hd' _ v' (φ x) j).trans ?_⟩⟩
    rw [show finCongr hd' j = finCongr he' i from Fin.ext hij.symm]
    exact congrArg _ (mfderiv_opens_affine ⊤ (ContinuousLinearEquiv.prodUnique ℝ (ℝ × ℝ)
      (EuclideanSpace ℝ (Fin 0))) (a, 0) ⟨e'.toFun x, trivial⟩ _).symm

end Line

variable {m m' : ℕ}

/-- `m` points in the line and the plane, all cooriented by `e₁` and `e₂`. -/
def points (m : ℕ) : HaloedObject 0 where
  X := pointsCat m
  finrank_eq := by simp
  compactSpace := inferInstanceAs (CompactSpace (Fin m))
  boundaryless := inferInstance
  halo := lineHalo (pointsLowEmb m) (pointsTopEmb m)
    (frameCoorientation _ pointsLowEmb_codim _ pointsLow_frame)
    (frameCoorientation _ pointsTopEmb_codim _ pointsTop_frame) pointsTopEmb_eq

/-- The halo of `m` strips in the line and the plane, cooriented by `e₂`. -/
def stripsHalo (m : ℕ) : (stripsCat m).HaloPair 0 :=
  lineHalo (stripsLowEmb m) (stripsTopEmb m)
    (frameCoorientation _ stripsLowEmb_codim _ stripsLow_frame)
    (frameCoorientation _ stripsTopEmb_codim _ stripsTop_frame) stripsTopEmb_eq

/-- The point at `c` on the `i`-th strip. -/
def onStrip (c : Icc (0 : ℝ) 1) (i : Fin m) : (stripsCat m).M := (c, i)

/-- The points onto the points at `c` of the strips. -/
def stripsEnd (c : Icc (0 : ℝ) 1) : (points m).halo.Hom (stripsHalo m) (onStrip c) :=
  shift (h := pointsTopEmb_eq) (k := stripsTopEmb_eq) (c : ℝ) fun _ => add_comm _ _

/-- The ends at `c` are normal to the strips at sign `s` if `c` is an end of the interval and `s`
the direction into it. -/
theorem stripsEnd_isNormalTo {c : Icc (0 : ℝ) 1} {s : ℝ}
    (hs : ∀ t ∈ Ioo (0 : ℝ) 1, s * t + c ∈ Icc (0 : ℝ) 1) :
    (stripsEnd (m := m) c).low.IsNormalTo (range (stripsHalo m).low.emb.toFun) s ∧
      (stripsEnd (m := m) c).IsTopNormalTo s := by
  have h : ∀ i : Fin m, ∃ ε > (0 : ℝ), ∀ t ∈ Ioo 0 ε,
      s * t + (stripsLowEmb m).toFun (onStrip c i) ∈ range (stripsLowEmb m).toFun := fun i =>
    ⟨1, one_pos, fun t ht => ⟨(⟨_, hs t ht⟩, i), add_assoc _ _ _⟩⟩
  exact ⟨shift_low_isNormalTo (w := pointsLow_frame) (h := pointsTopEmb_eq) (k := stripsTopEmb_eq)
      _ h,
    shift_isTopNormalTo (w := pointsTop_frame) (v := stripsTop_frame) (h := pointsTopEmb_eq)
      (k := stripsTopEmb_eq) _ h⟩

/-- **`m` parallel intervals** as a haloed bordism from `m` points to themselves. -/
def strips (m : ℕ) : HaloedBordism (points m) (points m) where
  W := stripsCat m
  finrank_eq := by simp
  compactSpace := inferInstance
  halo := stripsHalo m
  inclIn := onStrip 0
  inclOut := onStrip 1
  injective := ⟨fun _ _ h => congrArg Prod.snd h, fun _ _ h => congrArg Prod.snd h⟩
  disjoint_range := by
    rw [Set.disjoint_iff]
    rintro _ ⟨⟨i, rfl⟩, ⟨j, h⟩⟩
    exact one_ne_zero (congrArg Subtype.val (congrArg Prod.fst h))
  range_union := by
    rw [show (stripsCat m).I.boundary (stripsCat m).M = _ from
      ModelWithCorners.boundary_of_boundaryless_right, boundary_Icc]
    ext ⟨t, i⟩
    constructor
    · rintro (⟨j, h⟩ | ⟨j, h⟩)
      · exact ⟨Or.inl (congrArg Prod.fst h).symm, trivial⟩
      · exact ⟨Or.inr (congrArg Prod.fst h).symm, trivial⟩
    · rintro ⟨h | h, -⟩
      · exact Or.inl ⟨i, Prod.ext h.symm rfl⟩
      · exact Or.inr ⟨i, Prod.ext h.symm rfl⟩
  idIn := stripsEnd 0
  idIn_normal := (stripsEnd_isNormalTo fun t ht => by
    constructor <;> simp <;> linarith [ht.1, ht.2]).1
  idIn_top_normal := (stripsEnd_isNormalTo fun t ht => by
    constructor <;> simp <;> linarith [ht.1, ht.2]).2
  idOut := stripsEnd 1
  idOut_normal := (stripsEnd_isNormalTo fun t ht => by
    constructor <;> simp <;> linarith [ht.1, ht.2]).1
  idOut_top_normal := (stripsEnd_isNormalTo fun t ht => by
    constructor <;> simp <;> linarith [ht.1, ht.2]).2

/-- A block of consecutive points, from the `a`-th on. -/
def pointsIn {f : Fin m → Fin m'} {a : ℕ} (hf : ∀ i, (f i : ℕ) = i + a) :
    (points m).halo.Hom (points m').halo f :=
  shift (h := pointsTopEmb_eq) (k := pointsTopEmb_eq) (2 * a : ℝ) fun (i : Fin m) => by
    show 2 * ((f i : ℕ) : ℝ) = 2 * ((i : ℕ) : ℝ) + 2 * a
    rw [hf, Nat.cast_add, mul_add]

/-- A block of consecutive strips, from the `a`-th on. -/
def stripsIn {f : Fin m → Fin m'} {a : ℕ} (hf : ∀ i, (f i : ℕ) = i + a) :
    (strips m).halo.Hom (strips m').halo (Prod.map id f) :=
  shift (h := stripsTopEmb_eq) (k := stripsTopEmb_eq) (2 * a : ℝ) fun (p : (stripsCat m).M) => by
    show (p.1 : ℝ) + 2 * ((f p.2 : ℕ) : ℝ) = p.1 + 2 * ((p.2 : ℕ) : ℝ) + 2 * a
    rw [hf, Nat.cast_add, mul_add, add_assoc]

/-- The inclusion of a block of strips keeps the coorientations. -/
theorem stripsIn_preservesCoorientation {f : Fin m → Fin m'} {a : ℕ}
    (hf : ∀ i, (f i : ℕ) = i + a) : (stripsIn hf).PreservesCoorientation :=
  shift_preservesCoorientation (w := stripsLow_frame) (w' := stripsTop_frame)
    (v := stripsLow_frame) (v' := stripsTop_frame) (h := stripsTopEmb_eq) (k := stripsTopEmb_eq) _

/-- The inclusions of a block of strips and of its ends agree. -/
theorem commutes_stripsEnd {f : Fin m → Fin m'} {a : ℕ} (hf : ∀ i, (f i : ℕ) = i + a)
    (c : Icc (0 : ℝ) 1) :
    (stripsEnd c).Commutes (stripsIn hf) (pointsIn hf) (stripsEnd c) := by
  refine ⟨rfl, ⟨univ, Filter.univ_mem, fun (y : ℝ) _ _ _ _ _ _ => ?_⟩,
      ⟨univ, Filter.univ_mem, fun (y : ℝ × ℝ) _ _ _ _ _ _ => ?_⟩⟩
  · show y + c + 2 * a = y + 2 * a + c
    ring
  · show y + ((c : ℝ), (0 : ℝ)) + (2 * (a : ℝ), 0) = y + (2 * (a : ℝ), 0) + ((c : ℝ), (0 : ℝ))
    exact add_right_comm _ _ _

/-- **`m + m'` strips are the disjoint union of `m` and `m'` strips**, over the inclusions of the
first `m` and of the last `m'` points at both ends. -/
theorem isDisjointUnionAlong_strips (m m' : ℕ) :
    (strips m).IsDisjointUnionAlong (strips m') (strips (m + m'))
      (pointsIn (f := Fin.castAdd m') (a := 0) fun _ => rfl)
      (pointsIn (f := Fin.natAdd m) (a := m) fun _ => add_comm _ _)
      (pointsIn (f := Fin.castAdd m') (a := 0) fun _ => rfl)
      (pointsIn (f := Fin.natAdd m) (a := m) fun _ => add_comm _ _)
      (stripsIn (f := Fin.castAdd m') (a := 0) fun _ => rfl)
      (stripsIn (f := Fin.natAdd m) (a := m) fun _ => add_comm _ _) := by
  refine ⟨isSmoothClosedEmbedding_strips (Fin.castAdd_injective m m'),
    isSmoothClosedEmbedding_strips (Fin.natAdd_injective m' m), ?_,
    stripsIn_preservesCoorientation _, stripsIn_preservesCoorientation _,
    commutes_stripsEnd _ 0, commutes_stripsEnd _ 0, commutes_stripsEnd _ 1,
    commutes_stripsEnd _ 1⟩
  have h (l : ℕ) (f : Fin l → Fin (m + m')) : range (Prod.map (id : Icc (0 : ℝ) 1 → _) f) =
      Prod.snd ⁻¹' range f := by
    rw [range_prodMap, range_id, univ_prod]
  exact (h m _).symm ▸ (h m' _).symm ▸ (isCompl_range_fin m m').preimage Prod.snd

/-- A connected piece of a disjoint union joins those ends of the union that its labels name. -/
theorem joined {n : ℕ} {A B A' B' A'' B'' : HaloedObject n} {V : HaloedBordism A B}
    {V' : HaloedBordism A' B'} {V'' : HaloedBordism A'' B''} {i : A.X.M → A''.X.M}
    {i' : A'.X.M → A''.X.M} {j : B.X.M → B''.X.M} {j' : B'.X.M → B''.X.M}
    {a : A.halo.Hom A''.halo i} {a' : A'.halo.Hom A''.halo i'} {b : B.halo.Hom B''.halo j}
    {b' : B'.halo.Hom B''.halo j'} {k : V.W.M → V''.W.M} {k' : V'.W.M → V''.W.M}
    {K : V.halo.Hom V''.halo k} {K' : V'.halo.Hom V''.halo k'} [PreconnectedSpace V.W.M]
    (h : V.IsDisjointUnionAlong V' V'' a a' b b' K K') (x : A.X.M) (y : B.X.M) :
    V''.inclOut (j y) ∈ connectedComponent (V''.inclIn (i x)) := by
  obtain ⟨hk, -, -, -, -, hi, -, hj, -⟩ := h
  exact (isPreconnected_range hk.2.1.continuous).subset_connectedComponent
    ⟨_, congrFun hi.1 x⟩ ⟨_, congrFun hj.1 y⟩

/-- Two strips are not the disjoint union of two intervals whose labels are crossed at one end: the
union is over the given inclusions of the ends, not over some. -/
theorem not_isDisjointUnionAlong_crossed {k k' : (strips 1).W.M → (strips 2).W.M}
    (K : (strips 1).halo.Hom (strips 2).halo k) (K' : (strips 1).halo.Hom (strips 2).halo k') :
    ¬ (strips 1).IsDisjointUnionAlong (strips 1) (strips 2)
      (pointsIn (f := Fin.castAdd 1) (a := 0) fun _ => rfl)
      (pointsIn (f := Fin.natAdd 1) (a := 1) fun _ => add_comm _ _)
      (pointsIn (f := Fin.natAdd 1) (a := 1) fun _ => add_comm _ _)
      (pointsIn (f := Fin.castAdd 1) (a := 0) fun _ => rfl) K K' := by
  intro h
  have : PreconnectedSpace (strips 1).W.M :=
    inferInstanceAs (PreconnectedSpace (Icc (0 : ℝ) 1 × Fin 1))
  have hc := (isPreconnected_connectedComponent (x := (strips 2).inclIn (0 : Fin 2))).image
    (Prod.snd : Icc (0 : ℝ) 1 × Fin 2 → Fin 2) continuous_snd.continuousOn
  exact zero_ne_one (α := Fin 2) (hc.subsingleton ⟨_, mem_connectedComponent, rfl⟩
    ⟨_, joined h (0 : Fin 1) (0 : Fin 1), rfl⟩)

/-- `V''` is a disjoint union of `V` and `V'` over some inclusions of their ends, which make up the
ends of `V''`. -/
def IsUnion {n : ℕ} {A B A' B' A'' B'' : HaloedObject n} (V : HaloedBordism A B)
    (V' : HaloedBordism A' B') (V'' : HaloedBordism A'' B'') : Prop :=
  ∃ (i : A.X.M → A''.X.M) (i' : A'.X.M → A''.X.M) (j : B.X.M → B''.X.M) (j' : B'.X.M → B''.X.M)
    (a : A.halo.Hom A''.halo i) (a' : A'.halo.Hom A''.halo i') (b : B.halo.Hom B''.halo j)
    (b' : B'.halo.Hom B''.halo j') (k : V.W.M → V''.W.M) (k' : V'.W.M → V''.W.M)
    (K : V.halo.Hom V''.halo k) (K' : V'.halo.Hom V''.halo k'),
    IsCompl (range i) (range i') ∧ IsCompl (range j) (range j') ∧
      V.IsDisjointUnionAlong V' V'' a a' b b' K K'

/-- `m + m'` strips are a disjoint union of `m` and `m'` strips. -/
theorem isDisjointUnion_strips (m m' : ℕ) :
    IsUnion (strips m) (strips m') (strips (m + m')) :=
  ⟨_, _, _, _, _, _, _, _, _, _, _, _, isCompl_range_fin m m', isCompl_range_fin m m',
    isDisjointUnionAlong_strips m m'⟩

section Moved

variable (m) (v : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 0))

/-- The halo of `m` strips charted in the model moved by `v`. -/
def movedHalo : (movedCat m v).HaloPair 0 :=
  lineHalo (movedEmb v (stripsLowEmb m)) (movedEmb v (stripsTopEmb m))
    (frameCoorientation _ (movedEmb_codim v stripsLowEmb_codim) _
      (movedEmb_frame v stripsLow_frame))
    (frameCoorientation _ (movedEmb_codim v stripsTopEmb_codim) _
      (movedEmb_frame v stripsTop_frame)) (movedTopEmb_eq v)

/-- The points onto the points at `c` of the strips. -/
def movedEnd (c : Icc (0 : ℝ) 1) : (points m).halo.Hom (movedHalo m v) (onStrip c) :=
  shift (h := pointsTopEmb_eq) (k := movedTopEmb_eq v) (c : ℝ) fun _ => add_comm _ _

/-- The ends at `c` are normal to the strips in the moved model as in the old one. -/
theorem movedEnd_isNormalTo {c : Icc (0 : ℝ) 1} {s : ℝ}
    (hs : ∀ t ∈ Ioo (0 : ℝ) 1, s * t + c ∈ Icc (0 : ℝ) 1) :
    (movedEnd m v c).low.IsNormalTo (range (movedHalo m v).low.emb.toFun) s ∧
      (movedEnd m v c).IsTopNormalTo s := by
  have h : ∀ i : Fin m, ∃ ε > (0 : ℝ), ∀ t ∈ Ioo 0 ε,
      s * t + (movedEmb v (stripsLowEmb m)).toFun (onStrip c i) ∈
        range (movedEmb v (stripsLowEmb m)).toFun := fun i =>
    ⟨1, one_pos, fun t ht => ⟨(⟨_, hs t ht⟩, i), add_assoc _ _ _⟩⟩
  exact ⟨shift_low_isNormalTo (w := pointsLow_frame) (h := pointsTopEmb_eq)
      (k := movedTopEmb_eq v) _ h,
    shift_isTopNormalTo (w := pointsTop_frame) (hd := movedEmb_codim v stripsTopEmb_codim)
      (v := movedEmb_frame v stripsTop_frame) (h := pointsTopEmb_eq) (k := movedTopEmb_eq v) _ h⟩

/-- `m` parallel intervals, charted in the half-line that begins at `v` and not at `0`. -/
def movedStrips : HaloedBordism (points m) (points m) where
  W := movedCat m v
  finrank_eq := (strips m).finrank_eq
  compactSpace := (strips m).compactSpace
  halo := movedHalo m v
  inclIn := onStrip 0
  inclOut := onStrip 1
  injective := (strips m).injective
  disjoint_range := (strips m).disjoint_range
  range_union := (strips m).range_union.trans (boundary_movedModel _ v).symm
  idIn := movedEnd m v 0
  idIn_normal := (movedEnd_isNormalTo m v fun t ht => by
    constructor <;> simp <;> linarith [ht.1, ht.2]).1
  idIn_top_normal := (movedEnd_isNormalTo m v fun t ht => by
    constructor <;> simp <;> linarith [ht.1, ht.2]).2
  idOut := movedEnd m v 1
  idOut_normal := (movedEnd_isNormalTo m v fun t ht => by
    constructor <;> simp <;> linarith [ht.1, ht.2]).1
  idOut_top_normal := (movedEnd_isNormalTo m v fun t ht => by
    constructor <;> simp <;> linarith [ht.1, ht.2]).2

/-- The identity carries the halo of the strips in the moved model to that in the old one. -/
def rechartingHom : (movedStrips m v).halo.Hom (strips m).halo (recharting v) :=
  shift (h := movedTopEmb_eq v) (k := stripsTopEmb_eq) (φ := recharting v) 0
    fun _ => (add_zero _).symm

/-- **The local model does not matter for disjoint unions**: `m` strips charted in the half-line that
begins at `v` and `m'` strips charted in the one that begins at `0` have the disjoint union that they
have when both are charted in the latter. -/
theorem isDisjointUnion_movedStrips (m' : ℕ) :
    IsUnion (movedStrips m v) (strips m') (strips (m + m')) := by
  have hc (c : Icc (0 : ℝ) 1) : (movedEnd m v c).IsComp (rechartingHom m v) (stripsEnd c) := by
    refine ⟨rfl, ⟨univ, Filter.univ_mem, fun (y : ℝ) _ _ _ _ _ _ => ?_⟩,
      ⟨univ, Filter.univ_mem, fun (y : ℝ × ℝ) _ _ _ _ _ _ => ?_⟩⟩
    · change y + (c : ℝ) + 0 = y + (c : ℝ)
      rw [add_zero]
    · change y + ((c : ℝ), (0 : ℝ)) + (0, 0) = y + ((c : ℝ), (0 : ℝ))
      exact add_zero _
  have hp : (rechartingHom m v).PreservesCoorientation := shift_preservesCoorientation
    (he := movedEmb_codim v stripsLowEmb_codim) (he' := movedEmb_codim v stripsTopEmb_codim)
    (w := movedEmb_frame v stripsLow_frame) (w' := movedEmb_frame v stripsTop_frame)
    (v := stripsLow_frame) (v' := stripsTop_frame) (h := movedTopEmb_eq v) (k := stripsTopEmb_eq) _
  obtain ⟨K, hK⟩ := (isDisjointUnionAlong_strips m m').of_iso (V₁ := movedStrips m v)
    (recharting v) hp (hc 0) (hc 1)
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, isCompl_range_fin m m', isCompl_range_fin m m', hK⟩

end Moved

end AdditionalLemmas.HaloedStrips

namespace HaloedBordism.ObjectGroupoid

open SmoothManifoldCat HaloedObject MonoidalCategory AdditionalLemmas AdditionalLemmas.HaloCat

variable {n : ℕ}

/-- Haloed manifolds and their isomorphisms form a symmetric monoidal groupoid under disjoint union,
in every dimension. -/
theorem nonempty_objectGroupoid (n : ℕ) : Nonempty (ObjectGroupoid n) :=
  ⟨objectGroupoid n⟩

/-- The tensor product of two haloed manifolds is determined by the inclusions of the factors, up to
an isomorphism that commutes with them. -/
theorem exists_haloDiffeo_tensorObj (G G' : ObjectGroupoid n) (A B : HaloedObject n) :
    ∃ r : (G.monoidal₀.tensorObj A B).HaloDiffeo (G'.monoidal₀.tensorObj A B),
      (G.inlHom A B).IsComp r.hom (G'.inlHom A B) ∧
      (G.inrHom A B).IsComp r.hom (G'.inrHom A B) := by
  obtain ⟨m, hm⟩ := exists_iso_iff (G.isDisjointUnion_tensorObj A B)
    (G'.isDisjointUnion_tensorObj A B) (Iso.refl _) (Iso.refl _)
  obtain ⟨r, hr⟩ := exists_homOf_eq m
  exact ⟨r, (hm ((represents_homOf (HaloDiffeo.refl A)).eq (represents_refl A))
    ((represents_homOf (HaloDiffeo.refl B)).eq (represents_refl B))).1 hr⟩

/-- The disjoint union `f ⊗ g` is the only isomorphism whose germs along the two summands are those
of `f` and of `g`, so no other way to combine the halations of `f` and `g` is allowed. -/
theorem eq_tensorHom (G : ObjectGroupoid n) :
    letI := G.category₀
    letI := G.monoidal₀
    ∀ {A A' B B' : HaloedObject n} (f : A ⟶ A') (g : B ⟶ B') (h : A ⊗ B ⟶ A' ⊗ B')
      {p : A.HaloDiffeo A'} {q : B.HaloDiffeo B'} {r : (A ⊗ B).HaloDiffeo (A' ⊗ B')},
      G.hom₀ f = Quot.mk _ p → G.hom₀ g = Quot.mk _ q → G.hom₀ h = Quot.mk _ r →
      (G.inlHom A B).Commutes r.hom p.hom (G.inlHom A' B') →
      (G.inrHom A B).Commutes r.hom q.hom (G.inrHom A' B') → h = f ⊗ₘ g := by
  intro A A' B B' f g h p q r hp hq hr e₁ e₂
  obtain ⟨p', q', r', hp', hq', hr', e'⟩ := G.tensorHom₀ f g
  exact G.hom₀.injective (hr.trans ((eq_of_commutes (G.isDisjointUnion_tensorObj A B)
    (G.isDisjointUnion_tensorObj A' B') (hp.symm.trans hp') (hq.symm.trans hq') ⟨e₁, e₂⟩ e').trans
    hr'.symm))

end HaloedBordism.ObjectGroupoid

/-! ### The two maps of a map of halos -/

namespace SmoothManifoldCat

open Topology TopologicalSpace

private theorem isEmbedding_toFun {X Y : SmoothManifoldCat} (e : InteriorEmbedding X Y) :
    IsEmbedding e.toFun :=
  e.isSmoothEmbedding.isEmbedding

private theorem eventually_mem {P Z : Type} [TopologicalSpace P] [TopologicalSpace Z] {U : Opens P}
    {f : U → Z} (hf : Continuous f) {z : P} (hz : z ∈ U) {N : Set Z} (hN : N ∈ 𝓝 (f ⟨z, hz⟩)) :
    ∀ᶠ y in 𝓝 z, ∃ h : y ∈ U, f ⟨y, h⟩ ∈ N := by
  filter_upwards [U.isOpen.isOpenMap_subtype_val.image_mem_nhds
    (hf.continuousAt.preimage_mem_nhds hN)] with y ⟨u, hu, e⟩
  subst e
  exact ⟨u.2, hu⟩

/-- Two maps of halos over the same map that agree on the second halation near the manifold agree
on the first halation near it, because they commute with the inclusions. -/
theorem HaloPair.Hom.germEq_low {X Y : SmoothManifoldCat} {n : ℕ} {hX : X.HaloPair n}
    {hY : Y.HaloPair n} {φ : X.M → Y.M} (H H' : hX.Hom hY φ)
    (h : GermEq (range hX.top.emb.toFun) H.top.toEmb.toFun H'.top.toEmb.toFun) :
    GermEq (range hX.low.emb.toFun) H.low.toEmb.toFun H'.low.toEmb.toFun := by
  obtain ⟨-, -, O, hO, hEq⟩ := h
  refine ⟨H.low.nbhd.2.1, H'.low.nbhd.2.1,
    Filter.eventually_iff_exists_mem.1 (eventually_nhdsSet_iff_forall.2 ?_)⟩
  rintro _ ⟨x, rfl⟩
  have hi := (isEmbedding_toFun hX.incl.toEmb).continuous
  have hl := (isEmbedding_toFun H.low.toEmb).continuous
  have hl' := (isEmbedding_toFun H'.low.toEmb).continuous
  have hN : O ∩ (H.top.nbhd.1 ∩ H'.top.nbhd.1) ∈
      𝓝 (hX.incl.toEmb.toFun ⟨hX.low.emb.toFun x, hX.incl.nbhd.2.1 ⟨x, rfl⟩⟩) := by
    rw [hX.incl.apply_emb]
    exact Filter.inter_mem (mem_nhdsSet_iff_forall.1 hO _ ⟨x, rfl⟩) (Filter.inter_mem
      (H.top.nbhd.1.isOpen.mem_nhds (H.top.nbhd.2.1 ⟨x, rfl⟩))
      (H'.top.nbhd.1.isOpen.mem_nhds (H'.top.nbhd.2.1 ⟨x, rfl⟩)))
  have hM : (hY.incl.nbhd.1 : Set hY.low.Y.M) ∈
      𝓝 (H.low.toEmb.toFun ⟨hX.low.emb.toFun x, H.low.nbhd.2.1 ⟨x, rfl⟩⟩) := by
    rw [H.low.apply_emb]
    exact hY.incl.nbhd.1.isOpen.mem_nhds (hY.incl.nbhd.2.1 ⟨φ x, rfl⟩)
  have hM' : (hY.incl.nbhd.1 : Set hY.low.Y.M) ∈
      𝓝 (H'.low.toEmb.toFun ⟨hX.low.emb.toFun x, H'.low.nbhd.2.1 ⟨x, rfl⟩⟩) := by
    rw [H'.low.apply_emb]
    exact hY.incl.nbhd.1.isOpen.mem_nhds (hY.incl.nbhd.2.1 ⟨φ x, rfl⟩)
  filter_upwards [eventually_mem hi _ hN, eventually_mem hl _ hM, eventually_mem hl' _ hM'] with
    y ⟨h₁, hO, ht, ht'⟩ ⟨_, h₄⟩ ⟨_, h₄'⟩ h₃ h₃'
  exact congrArg Subtype.val ((isEmbedding_toFun hY.incl.toEmb).injective
    ((H.incl_comm y h₁ ht h₃ h₄).symm.trans
      ((hEq _ hO ht ht').trans (H'.incl_comm y h₁ ht' h₃' h₄'))))

end SmoothManifoldCat

section Codimension

/-- A closed haloed manifold has codimension one in its first halation and codimension two in its
second one. -/
theorem HaloedObject.codim_halo {n : ℕ} (A : HaloedObject n) :
    A.halo.low.emb.codim = 1 ∧ A.halo.top.emb.codim = 2 := by
  have h₁ := A.halo.low.dim_eq
  have h₂ := A.halo.top.dim_eq
  have h := A.finrank_eq
  constructor <;> simp only [SmoothManifoldCat.InteriorEmbedding.codim] <;> omega

end Codimension
