import Canon.AlgebraicTopology.Quasicategory.Square
import Canon.AlgebraicTopology.Quasicategory.Cocartesian
/-!
# Right and left fibrations over a simplicial set

The right and the left fibrations over a simplicial set, fibrewise equivalences, the pairing of a
right with a left fibration with its derived functor, and derived fibres.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite

namespace SSet

variable {C : SSet.{u}}

/-- The right fibrant objects over `C`: the objects `p_F : F → C` of `sSet/C` that are right
fibrations.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.1.4.
See more: Stevenson, Covariant model structures and simplicial localization, arXiv:1512.04815, Theorem
2.2 (dual form); R(B) before Theorem 2.7; Lurie, Higher Topos Theory, arXiv:math/0608040; Nguyen,
Covariant & Contravariant Homotopy Theories, arXiv:1908.06879, Theorem 4.5.
Catalogue: ht-def-right-fibrant-objects-over-c-and-the-category-p-c. -/
def rightFibrantObjects (C : SSet.{u}) : ObjectProperty (Over C) := fun F ↦ IsRightFibration F.hom

/-- `P(C)`: the part of `sSet/C` on the right fibrations `F → C`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.1.4.
See more: Stevenson, Covariant model structures and simplicial localization, arXiv:1512.04815, Theorem
2.2 (dual form); R(B) before Theorem 2.7; Lurie, Higher Topos Theory, arXiv:math/0608040; Nguyen,
Covariant & Contravariant Homotopy Theories, arXiv:1908.06879, Theorem 4.5.
Catalogue: ht-def-right-fibrant-objects-over-c-and-the-category-p-c. -/
abbrev RightFibrantOver (C : SSet.{u}) : Type (u + 1) := (rightFibrantObjects C).FullSubcategory

/-- The left fibrant objects over `C` (fibrant for the covariant model structure): the objects of
`sSet/C` that are left fibrations.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.29.
See more: Nguyen, Covariant & Contravariant Homotopy Theories, arXiv:1908.06879, Definition 2.38.
Catalogue: ht-con-pairing-of-objects-over-a-and-its-total-right-derived-functo. -/
def leftFibrantObjects (C : SSet.{u}) : ObjectProperty (Over C) := fun F ↦ IsLeftFibration F.hom

/-- The part of `sSet/C` on the left fibrations `F → C`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.29.
See more: Nguyen, Covariant & Contravariant Homotopy Theories, arXiv:1908.06879, Definition 2.38.
Catalogue: ht-con-pairing-of-objects-over-a-and-its-total-right-derived-functo. -/
abbrev LeftFibrantOver (C : SSet.{u}) : Type (u + 1) := (leftFibrantObjects C).FullSubcategory

/-- The map of fibres `F_c → G_c` induced by a map `f : F → G` over `C`, where `F_c` is the
pull-back of `p_F` along `c : Δ⁰ → C`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.1.4.
See more: Stevenson, Covariant model structures and simplicial localization, arXiv:1512.04815, Theorem
2.2 (dual form); R(B) before Theorem 2.7; Lurie, Higher Topos Theory, arXiv:math/0608040; Nguyen,
Covariant & Contravariant Homotopy Theories, arXiv:1908.06879, Theorem 4.5.
Catalogue: ht-def-fibrewise-equivalence. -/
noncomputable def overFiberMap {F G : Over C} (f : F ⟶ G) (c : C _⦋0⦌) :
    fiber F.hom c ⟶ fiber G.hom c :=
  pullback.map _ _ _ _ f.left (𝟙 _) (𝟙 C) (by simp only [Category.comp_id, Over.w])
    (by simp only [Category.comp_id, Category.id_comp])

/-- A map `F → G` between right fibrations over `C` is a fibrewise equivalence if, for every object
`c` of `C`, the map of fibres `F_c → G_c` (Kan complexes) is an equivalence of ∞-groupoids.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.1.4.
See more: Stevenson, Covariant model structures and simplicial localization, arXiv:1512.04815, Theorem
2.2 (dual form); R(B) before Theorem 2.7; Lurie, Higher Topos Theory, arXiv:math/0608040; Nguyen,
Covariant & Contravariant Homotopy Theories, arXiv:1908.06879, Theorem 4.5.
Catalogue: ht-def-fibrewise-equivalence. -/
def IsRightFibrewiseEquivalence {F G : RightFibrantOver C} (f : F ⟶ G) : Prop :=
  ∀ c : C _⦋0⦌, IsWeakEquivalence (overFiberMap f.hom c)

/-- The pairing `⟨E, F⟩ = X ×_A Y` of `E = (X, p)` and `F = (Y, q)` in `sSet/A`, a functor
`sSet/A × sSet/A → sSet`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.29.
See more: Nguyen, Covariant & Contravariant Homotopy Theories, arXiv:1908.06879, Definition 2.38.
Catalogue: ht-con-pairing-of-objects-over-a-and-its-total-right-derived-functo. -/
noncomputable def pairing (A : SSet.{u}) : Over A × Over A ⥤ SSet.{u} where
  obj EF := pullback EF.1.hom EF.2.hom
  map φ := pullback.map _ _ _ _ φ.1.left φ.2.left (𝟙 A) (by simp only [Category.comp_id, Over.w])
    (by simp only [Category.comp_id, Over.w])
  map_id _ := by
    ext <;> simp only [prod_id_fst, Over.id_left, prod_id_snd, pullback.map_id, Category.id_comp]
  map_comp _ _ := by rw [pullback.map_comp]; congr 1

/-- The total right derived pairing `R⟨−,−⟩ : RFib(A) × LFib(A) → ho(sSet)` on fibrant objects
(right fibrations in the first factor, left fibrations in the second), where it is `⟨−,−⟩`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.29.
See more: Nguyen, Covariant & Contravariant Homotopy Theories, arXiv:1908.06879, Definition 2.38.
Catalogue: ht-con-pairing-of-objects-over-a-and-its-total-right-derived-functo. -/
noncomputable def derivedPairing (A : SSet.{u}) :
    RightFibrantOver A × LeftFibrantOver A ⥤ ClassicalHomotopyCategory.{u} :=
  (rightFibrantObjects A).ι.prod (leftFibrantObjects A).ι ⋙ pairing A ⋙
    toClassicalHomotopyCategory

/-- A fibrant replacement of `a : Δ⁰ → A` for the fibrations `P` (right fibrations: the
contravariant structure; left fibrations: the covariant one): `Δ⁰ → Ã → A` with `Ã → A` in `P`
and `ã : Δ⁰ → Ã` lifting against every map in `P`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.29.
See more: Stevenson, Covariant model structures and simplicial localization, arXiv:1512.04815, Theorem
2.7 (3).
Catalogue: ht-con-fibre-of-a-left-or-right-fibration-over-an-object-derived. -/
structure VertexReplacement (P : MorphismProperty SSet.{u}) {A : SSet.{u}} (a : A _⦋0⦌) where
  /-- The replacement `Ã → A`. -/
  obj : Over A
  fibration : P obj.hom
  /-- The vertex `ã` of `Ã` over `a`. -/
  pt : obj.left _⦋0⦌
  hom_pt : obj.hom.app _ pt = a
  anodyne : ∀ ⦃X Y : SSet.{u}⦄ (q : X ⟶ Y), P q →
    HasLiftingProperty (const pt : Δ[0] ⟶ obj.left) q

/-- The derived fibre `F/a = R⟨(Δ⁰, a), F⟩` of a left fibration `F = (Y, q)` over `A`, computed as
`Ã/a ×_A Y` from a contravariant fibrant replacement `Ã/a → A` of `a`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.29.
See more: Stevenson, Covariant model structures and simplicial localization, arXiv:1512.04815, Theorem
2.7 (3).
Catalogue: ht-con-fibre-of-a-left-or-right-fibration-over-an-object-derived. -/
noncomputable def derivedFiberOver {A : SSet.{u}} {a : A _⦋0⦌}
    (R : VertexReplacement (fun _ _ p ↦ IsRightFibration p) a) (F : LeftFibrantOver A) :
    SSet.{u} :=
  (pairing A).obj (R.obj, F.obj)

/-- The derived fibre `E^{a/} = R⟨E, (Δ⁰, a)⟩` of a right fibration `E = (X, p)` over `A`,
computed as `X ×_A Ã_{a/}` from a covariant fibrant replacement `Ã_{a/} → A` of `a`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.29.
See more: Stevenson, Covariant model structures and simplicial localization, arXiv:1512.04815, Theorem
2.7 (3).
Catalogue: ht-con-fibre-of-a-left-or-right-fibration-over-an-object-derived. -/
noncomputable def derivedFiberUnder {A : SSet.{u}} {a : A _⦋0⦌} (E : RightFibrantOver A)
    (L : VertexReplacement (fun _ _ p ↦ IsLeftFibration p) a) : SSet.{u} :=
  (pairing A).obj (E.obj, L.obj)

/-- The relative mapping space `Map_C(F, G)`: the fibre of `(p_G)_* : Hom(F, G) → Hom(F, C)` over
the vertex `p_F` (the Cartesian square (4.1.12.1)).
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.1.12.
See more: Stevenson, Covariant model structures and simplicial localization, arXiv:1512.04815, §2.1.
Catalogue: ht-con-the-relative-mapping-space-map-c-f-g. -/
noncomputable def relativeMappingSpaceOver (F G : Over C) : SSet.{u} :=
  pullback ((ihom F.left).map G.hom) (curry (fst F.left (𝟙_ _) ≫ F.hom))

/-- Restriction `Map_C(F, G) → Map_C(F′, G)` along a map `i : F′ → F` over `C`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.1.12.
See more: Stevenson, Covariant model structures and simplicial localization, arXiv:1512.04815, §2.1.
Catalogue: ht-con-the-relative-mapping-space-map-c-f-g. -/
noncomputable def relativeMappingSpaceOver.precomp {F F' : Over C} (i : F' ⟶ F) (G : Over C) :
    relativeMappingSpaceOver F G ⟶ relativeMappingSpaceOver F' G :=
  pullback.map _ _ _ _ ((pre i.left).app G.left) (𝟙 _) ((pre i.left).app C)
    ((pre i.left).naturality G.hom)
    (by rw [curry_pre_app, Category.id_comp, whiskerRight_fst_assoc, Over.w])

/-- For a right fibration `X → A` and an edge `u : a → b` of `A`, a section of the restriction
`Map_A((Δ¹, u), X) → Map_A(h_b, X) ≃ X_b` to the target vertex `{1} ⊂ Δ¹` (a trivial fibration).
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Remark 4.5.3.
See more: Lurie, Kerodon, Definition 5.2.2.14 (Tag 01VN); Proposition 5.2.2.16 (Tag 019X).
Catalogue: ht-con-restriction-maps-on-the-derived-fibre-of-a-right-fibration-a. -/
structure RestrictionSection {A : SSet.{u}} (X : RightFibrantOver A) (u : Δ[1] ⟶ A) where
  /-- The section. -/
  sec : relativeMappingSpaceOver (Over.mk (stdSimplex.δ 0 ≫ u)) X.obj ⟶
    relativeMappingSpaceOver (Over.mk u) X.obj
  sec_comp : sec ≫ relativeMappingSpaceOver.precomp
    (Over.homMk (stdSimplex.δ 0) : Over.mk (stdSimplex.δ 0 ≫ u) ⟶ Over.mk u) X.obj = 𝟙 _

/-- The restriction map `u^* : Rb^*(F) ≃ Map_A(h_b, X) → Map_A(h_a, X) ≃ Ra^*(F)`: the section
followed by restriction to the source vertex `{0} ⊂ Δ¹`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Remark 4.5.3.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, §2.1.1, Lemma 2.1.1.4.
Catalogue: ht-con-restriction-maps-on-the-derived-fibre-of-a-right-fibration-a. -/
noncomputable def RestrictionSection.map {A : SSet.{u}} {X : RightFibrantOver A}
    {u : Δ[1] ⟶ A} (s : RestrictionSection X u) :
    relativeMappingSpaceOver (Over.mk (stdSimplex.δ 0 ≫ u)) X.obj ⟶
      relativeMappingSpaceOver (Over.mk (stdSimplex.δ 1 ≫ u)) X.obj :=
  s.sec ≫ relativeMappingSpaceOver.precomp
    (Over.homMk (stdSimplex.δ 1) : Over.mk (stdSimplex.δ 1 ≫ u) ⟶ Over.mk u) X.obj

/-- For `p : A → B` and an edge `v : b₀ → b₁` of `B`, the fibre `A_{b₁} ⟶ A′ = Δ¹ ×_B A` of
`A′ → Δ¹` over the target vertex `1`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.35.
See more: Heuts, Moerdijk, Left fibrations and homotopy colimits, arXiv:1308.0704, Proposition H;
Ayala, Francis, Fibrations of ∞-categories, arXiv:1702.02681, Theorem 5.16.
Catalogue: ht-con-comparison-square-between-a-fibre-and-a-comma-category-attac. -/
noncomputable def targetFiberι {A B : SSet.{u}} (p : A ⟶ B) (v : Δ[1] ⟶ B) :
    fiber (pullback.fst v p) (stdSimplex.obj₀Equiv.symm 1) ⟶ pullback v p :=
  pullback.fst _ _

/-- The shape of the square (4.4.35.2): a map `u : A′ → S` out of `A′ = Δ¹ ×_B A`, objects over
`A′` and over `S`, and a map between them over `u`. The usual square, with `S = A/b₁`,
`u`, `a′\A′ → A′` and `(v, a₀)\(A/b₁) → A/b₁`, is `cosliceComparisonData p v a₀ h`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.35.
See more: Heuts, Moerdijk, Left fibrations and homotopy colimits, arXiv:1308.0704, Proposition H;
Ayala, Francis, Fibrations of ∞-categories, arXiv:1702.02681, Theorem 5.16.
Catalogue: ht-con-comparison-square-between-a-fibre-and-a-comma-category-attac. -/
structure CosliceComparisonData {A B : SSet.{u}} (p : A ⟶ B) (v : Δ[1] ⟶ B) where
  /-- `A/b₁ = B/b₁ ×_B A`. -/
  slice : SSet.{u}
  /-- `u : A′ → A/b₁`. -/
  toSlice : pullback v p ⟶ slice
  /-- `a′\A′` over `A′`. -/
  src : Over (pullback v p)
  /-- `(v, a₀)\(A/b₁)` over `A/b₁`. -/
  tgt : Over slice
  /-- The top edge `a′\A′ → (v, a₀)\(A/b₁)`. -/
  map : src.left ⟶ tgt.left
  comm : map ≫ tgt.hom = src.hom ≫ toSlice

/-- The map of fibre products `A_{b₁} ×_{A′} src → A_{b₁} ×_S tgt` induced by a square of shape
(4.4.35.2); at `cosliceComparisonData p v a₀ h` it is (4.4.35.5), `cosliceComparison p v a₀ h`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.35.
See more: Heuts, Moerdijk, Left fibrations and homotopy colimits, arXiv:1308.0704, Proposition H;
Ayala, Francis, Fibrations of ∞-categories, arXiv:1702.02681, Theorem 5.16.
Catalogue: ht-con-comparison-square-between-a-fibre-and-a-comma-category-attac. -/
noncomputable def CosliceComparisonData.comparison {A B : SSet.{u}} {p : A ⟶ B} {v : Δ[1] ⟶ B}
    (D : CosliceComparisonData p v) :
    pullback (targetFiberι p v) D.src.hom ⟶ pullback (targetFiberι p v ≫ D.toSlice) D.tgt.hom :=
  pullback.map _ _ _ _ (𝟙 _) D.map D.toSlice (by simp only [Category.id_comp]) D.comm.symm

/-- The map `[0] ⋆ f : [m + 1] → [n + 1]` of `f : [m] → [n]`, fixing the cone point `0`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.35.
See more: Lurie, Kerodon, Variant 4.3.5.3 (Tag 017Y); Notation 4.3.5.6 (Tag 0181) (the coslice `x\X`);
Riehl, Complicial sets, an overture, arXiv:1610.06801, Definition 3.2.3; Ozornova, Rovelli, Model
structures for (∞,n)-categories, arXiv:1809.10621.
Catalogue: ht-con-comparison-square-between-a-fibre-and-a-comma-category-attac. -/
def vertexCoslice.coneHom {m n : SimplexCategory} (f : m ⟶ n) : ⦋m.len + 1⦌ ⟶ ⦋n.len + 1⦌ :=
  SimplexCategory.mkHom ⟨fun i => Fin.cases 0 (fun j => (f.toOrderHom j).succ) i, by
    intro a b h
    induction a using Fin.cases with
    | zero => exact Fin.zero_le _
    | succ a =>
      induction b using Fin.cases with
      | zero =>
        exact absurd h (by simp only [nonpos_iff_eq_zero, Fin.succ_ne_zero, not_false_eq_true])
      | succ b =>
        simpa only [Fin.cases_succ, Fin.succ_le_succ_iff] using
          f.toOrderHom.monotone (Fin.succ_le_succ_iff.1 h)⟩

/-- The coslice `x\X` of a simplicial set at a vertex: its `n`-simplices are the
`(n + 1)`-simplices of `X` with first vertex `x` (the right adjoint of `Δ⁰ ⋆ −` at `x`).
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.35.
See more: Heuts, Moerdijk, Left fibrations and homotopy colimits, arXiv:1308.0704, Proposition H;
Ayala, Francis, Fibrations of ∞-categories, arXiv:1702.02681, Theorem 5.16.
Catalogue: ht-con-comparison-square-between-a-fibre-and-a-comma-category-attac. -/
def vertexCoslice (X : SSet.{u}) (x : X _⦋0⦌) : SSet.{u} where
  obj n := {σ : X.obj (op ⦋n.unop.len + 1⦌) //
    X.map (SimplexCategory.const ⦋0⦌ _ 0).op σ = x}
  map f := ↾fun σ => ⟨X.map (vertexCoslice.coneHom f.unop).op σ.1, by
    rw [← Functor.map_comp_apply, ← op_comp,
      show SimplexCategory.const ⦋0⦌ _ 0 ≫ vertexCoslice.coneHom f.unop =
        SimplexCategory.const ⦋0⦌ _ 0 from SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)]
    exact σ.2⟩
  map_id n := by
    ext σ
    change X.map (vertexCoslice.coneHom (𝟙 n.unop)).op σ.1 = σ.1
    rw [show vertexCoslice.coneHom (𝟙 n.unop) = 𝟙 _ from SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun i => by induction i using Fin.cases <;> rfl)),
      op_id, Functor.map_id_apply]
  map_comp f g := by
    ext σ
    change X.map (vertexCoslice.coneHom (g.unop ≫ f.unop)).op σ.1 = _
    rw [show vertexCoslice.coneHom (g.unop ≫ f.unop) =
      vertexCoslice.coneHom g.unop ≫ vertexCoslice.coneHom f.unop from
      SimplexCategory.Hom.ext _ _
        (OrderHom.ext _ _ (funext fun i => by induction i using Fin.cases <;> rfl)),
      op_comp, Functor.map_comp_apply]
    rfl

/-- The projection `x\X → X`, restriction to the face opposite the cone point.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.35.
See more: Heuts, Moerdijk, Left fibrations and homotopy colimits, arXiv:1308.0704, Proposition H;
Ayala, Francis, Fibrations of ∞-categories, arXiv:1702.02681, Theorem 5.16.
Catalogue: ht-con-comparison-square-between-a-fibre-and-a-comma-category-attac. -/
def vertexCoslice.π (X : SSet.{u}) (x : X _⦋0⦌) : vertexCoslice X x ⟶ X where
  app n := ↾fun σ => X.map (SimplexCategory.mkHom ⟨Fin.succ, Fin.strictMono_succ.monotone⟩ :
    n.unop ⟶ ⦋n.unop.len + 1⦌).op σ.1
  naturality m n f := by
    ext σ
    change X.map _ (X.map (vertexCoslice.coneHom f.unop).op σ.1) = X.map f (X.map _ σ.1)
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp]
    rfl

/-- The map of coslices `x\X → f(x)\Y` induced by `f : X → Y`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.35.
See more: Heuts, Moerdijk, Left fibrations and homotopy colimits, arXiv:1308.0704, Proposition H;
Ayala, Francis, Fibrations of ∞-categories, arXiv:1702.02681, Theorem 5.16.
Catalogue: ht-con-comparison-square-between-a-fibre-and-a-comma-category-attac. -/
def vertexCoslice.map {X Y : SSet.{u}} (f : X ⟶ Y) (x : X _⦋0⦌) :
    vertexCoslice X x ⟶ vertexCoslice Y (f.app _ x) where
  app n := ↾fun σ => ⟨f.app _ σ.1, by rw [← NatTrans.naturality_apply, σ.2]⟩
  naturality m n g := by
    ext σ
    apply Subtype.ext
    exact NatTrans.naturality_apply f (vertexCoslice.coneHom g.unop).op _

/-- The function underlying `f ⋆ [0] : [m + 1] → [n + 1]`, fixing the last vertex.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.35.
See more: Lurie, Kerodon, Construction 4.3.5.1 (Tag 017W); Notation 4.3.5.6 (Tag 0181) (the slice
`X/b`); Loregian, Coend calculus, arXiv:1501.02503, Example A.4.22; Riehl, Complicial sets, an
overture, arXiv:1610.06801, Definition 3.2.3.
Catalogue: ht-con-comparison-square-between-a-fibre-and-a-comma-category-attac. -/
def vertexSlice.coneFun {m n : SimplexCategory} (f : m ⟶ n) (i : Fin (m.len + 2)) :
    Fin (n.len + 2) :=
  Fin.lastCases (Fin.last _) (fun j => (f.toOrderHom j).castSucc) i

/-- `f ⋆ [0]` fixes the last vertex.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.35.
See more: Heuts, Moerdijk, Left fibrations and homotopy colimits, arXiv:1308.0704, Proposition H;
Ayala, Francis, Fibrations of ∞-categories, arXiv:1702.02681, Theorem 5.16.
Catalogue: ht-con-comparison-square-between-a-fibre-and-a-comma-category-attac. -/
@[simp] lemma vertexSlice.coneFun_last {m n : SimplexCategory} (f : m ⟶ n) :
    vertexSlice.coneFun f (Fin.last _) = Fin.last _ := by
  simp only [vertexSlice.coneFun, Fin.lastCases_last]

/-- `f ⋆ [0]` restricts to `f` away from the last vertex.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.35.
See more: Heuts, Moerdijk, Left fibrations and homotopy colimits, arXiv:1308.0704, Proposition H;
Ayala, Francis, Fibrations of ∞-categories, arXiv:1702.02681, Theorem 5.16.
Catalogue: ht-con-comparison-square-between-a-fibre-and-a-comma-category-attac. -/
@[simp] lemma vertexSlice.coneFun_castSucc {m n : SimplexCategory} (f : m ⟶ n)
    (i : Fin (m.len + 1)) : vertexSlice.coneFun f i.castSucc = (f.toOrderHom i).castSucc := by
  simp only [vertexSlice.coneFun, Fin.lastCases_castSucc]

/-- The map `f ⋆ [0] : [m + 1] → [n + 1]` of `f : [m] → [n]`, fixing the last vertex.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.35.
See more: Lurie, Kerodon, Construction 4.3.5.1 (Tag 017W); Notation 4.3.5.6 (Tag 0181) (the slice
`X/b`); Loregian, Coend calculus, arXiv:1501.02503, Example A.4.22; Riehl, Complicial sets, an
overture, arXiv:1610.06801, Definition 3.2.3.
Catalogue: ht-con-comparison-square-between-a-fibre-and-a-comma-category-attac. -/
def vertexSlice.coneHom {m n : SimplexCategory} (f : m ⟶ n) : ⦋m.len + 1⦌ ⟶ ⦋n.len + 1⦌ :=
  SimplexCategory.mkHom ⟨vertexSlice.coneFun f, by
    intro a b h
    induction b using Fin.lastCases with
    | last => rw [vertexSlice.coneFun_last]; exact Fin.le_last _
    | cast b =>
      induction a using Fin.lastCases with
      | last =>
        exact absurd h (by simp only [Fin.last_le_iff, Fin.castSucc_ne_last, not_false_eq_true])
      | cast a =>
        rw [vertexSlice.coneFun_castSucc, vertexSlice.coneFun_castSucc,
          Fin.castSucc_le_castSucc_iff]
        exact f.toOrderHom.monotone (Fin.castSucc_le_castSucc_iff.1 h)⟩

/-- Evaluation of `f ⋆ [0]`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.35.
See more: Heuts, Moerdijk, Left fibrations and homotopy colimits, arXiv:1308.0704, Proposition H;
Ayala, Francis, Fibrations of ∞-categories, arXiv:1702.02681, Theorem 5.16.
Catalogue: ht-con-comparison-square-between-a-fibre-and-a-comma-category-attac. -/
lemma vertexSlice.coneHom_apply {m n : SimplexCategory} (f : m ⟶ n) (i : Fin (m.len + 2)) :
    (vertexSlice.coneHom f).toOrderHom i = vertexSlice.coneFun f i := rfl

/-- The slice `X/b` of a simplicial set at a vertex: its `n`-simplices are the
`(n + 1)`-simplices of `X` with last vertex `b`; functoriality by `f ↦ f ⋆ [0]`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.35.
See more: Heuts, Moerdijk, Left fibrations and homotopy colimits, arXiv:1308.0704, Proposition H;
Ayala, Francis, Fibrations of ∞-categories, arXiv:1702.02681, Theorem 5.16.
Catalogue: ht-con-comparison-square-between-a-fibre-and-a-comma-category-attac. -/
def vertexSlice (X : SSet.{u}) (b : X _⦋0⦌) : SSet.{u} where
  obj n := {σ : X.obj (op ⦋n.unop.len + 1⦌) //
    X.map (SimplexCategory.const ⦋0⦌ _ (Fin.last _)).op σ = b}
  map f := ↾fun σ => ⟨X.map (vertexSlice.coneHom f.unop).op σ.1, by
    rw [← Functor.map_comp_apply, ← op_comp,
      show SimplexCategory.const ⦋0⦌ _ (Fin.last _) ≫ vertexSlice.coneHom f.unop =
        SimplexCategory.const ⦋0⦌ _ (Fin.last _) from SimplexCategory.Hom.ext _ _
          (OrderHom.ext _ _ (funext fun _ => by
            simp only [SimplexCategory.const_comp, vertexSlice.coneHom_apply,
              vertexSlice.coneFun_last, SimplexCategory.const_apply]))]
    exact σ.2⟩
  map_id n := by
    ext σ
    change X.map (vertexSlice.coneHom (𝟙 n.unop)).op σ.1 = σ.1
    rw [show vertexSlice.coneHom (𝟙 n.unop) = 𝟙 _ from SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun i => by
        induction i using Fin.lastCases <;>
          simp only [vertexSlice.coneHom_apply, vertexSlice.coneFun_last,
            vertexSlice.coneFun_castSucc, SimplexCategory.id_toOrderHom, OrderHom.id_coe,
            _root_.id_eq])),
      op_id, Functor.map_id_apply]
  map_comp f g := by
    ext σ
    change X.map (vertexSlice.coneHom (g.unop ≫ f.unop)).op σ.1 = _
    rw [show vertexSlice.coneHom (g.unop ≫ f.unop) =
      vertexSlice.coneHom g.unop ≫ vertexSlice.coneHom f.unop from
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by
        induction i using Fin.lastCases <;>
          simp only [vertexSlice.coneHom_apply, vertexSlice.coneFun_last,
            vertexSlice.coneFun_castSucc, SimplexCategory.comp_toOrderHom, OrderHom.comp_coe,
            Function.comp_apply])),
      op_comp, Functor.map_comp_apply]
    rfl

/-- The projection `X/b → X`, restriction to the face opposite the last vertex.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.35.
See more: Heuts, Moerdijk, Left fibrations and homotopy colimits, arXiv:1308.0704, Proposition H;
Ayala, Francis, Fibrations of ∞-categories, arXiv:1702.02681, Theorem 5.16.
Catalogue: ht-con-comparison-square-between-a-fibre-and-a-comma-category-attac. -/
def vertexSlice.π (X : SSet.{u}) (b : X _⦋0⦌) : vertexSlice X b ⟶ X where
  app n := ↾fun σ => X.map (SimplexCategory.mkHom ⟨Fin.castSucc, Fin.strictMono_castSucc.monotone⟩ :
    n.unop ⟶ ⦋n.unop.len + 1⦌).op σ.1
  naturality m n f := by
    ext σ
    change X.map _ (X.map (vertexSlice.coneHom f.unop).op σ.1) = X.map f (X.map _ σ.1)
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp,
      show (SimplexCategory.mkHom ⟨Fin.castSucc, Fin.strictMono_castSucc.monotone⟩ :
          n.unop ⟶ ⦋n.unop.len + 1⦌) ≫ vertexSlice.coneHom f.unop =
        f.unop ≫ SimplexCategory.mkHom ⟨Fin.castSucc, Fin.strictMono_castSucc.monotone⟩ from
        SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i =>
          vertexSlice.coneFun_castSucc f.unop i))]
    rfl

/-- The `1`-simplex `s₁ v` of `B/b₁`, `b₁ = v(1)`: the edge `v` seen as a map from `(v, b₀)` to
`1_{b₁}` in `B/b₁`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.35.
See more: Heuts, Moerdijk, Left fibrations and homotopy colimits, arXiv:1308.0704, Proposition H;
Ayala, Francis, Fibrations of ∞-categories, arXiv:1702.02681, Theorem 5.16.
Catalogue: ht-con-comparison-square-between-a-fibre-and-a-comma-category-attac. -/
noncomputable def sliceEdgeSimplex {B : SSet.{u}} (v : Δ[1] ⟶ B) :
    (vertexSlice B (v.app _ (stdSimplex.obj₀Equiv.symm 1))) _⦋1⦌ :=
  ⟨B.map (SimplexCategory.σ 1).op (yonedaEquiv v), by
    rw [← Functor.map_comp_apply, ← op_comp,
      show SimplexCategory.const ⦋0⦌ _ (Fin.last _) ≫ SimplexCategory.σ 1 =
        SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 from
          SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by fin_cases i; rfl)),
      yonedaEquiv_naturality, yonedaEquiv_comp]
    rfl⟩

/-- The edge `v : Δ¹ → B/b₁` of (4.4.35), `b₁ = v(1)`, classifying `s₁ v`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.35.
See more: Heuts, Moerdijk, Left fibrations and homotopy colimits, arXiv:1308.0704, Proposition H;
Ayala, Francis, Fibrations of ∞-categories, arXiv:1702.02681, Theorem 5.16.
Catalogue: ht-con-comparison-square-between-a-fibre-and-a-comma-category-attac. -/
noncomputable def sliceEdge {B : SSet.{u}} (v : Δ[1] ⟶ B) :
    Δ[1] ⟶ vertexSlice B (v.app _ (stdSimplex.obj₀Equiv.symm 1)) :=
  yonedaEquiv.symm (sliceEdgeSimplex v)

/-- `u : A′ = Δ¹ ×_B A → A/b₁ = B/b₁ ×_B A`, induced by the edge `v : Δ¹ → B/b₁` of `B/b₁`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.35.
See more: Heuts, Moerdijk, Left fibrations and homotopy colimits, arXiv:1308.0704, Proposition H;
Ayala, Francis, Fibrations of ∞-categories, arXiv:1702.02681, Theorem 5.16.
Catalogue: ht-con-comparison-square-between-a-fibre-and-a-comma-category-attac. -/
noncomputable def toSliceMap {A B : SSet.{u}} (p : A ⟶ B) (v : Δ[1] ⟶ B) :
    pullback v p ⟶ pullback (vertexSlice.π B (v.app _ (stdSimplex.obj₀Equiv.symm 1))) p :=
  pullback.map _ _ _ _ (sliceEdge v) (𝟙 A) (𝟙 B)
    (by
      rw [Category.comp_id]
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, sliceEdge, Equiv.apply_symm_apply]
      change _ = B.map _ (B.map _ _)
      rw [← Functor.map_comp_apply, ← op_comp,
        show (SimplexCategory.mkHom ⟨Fin.castSucc, Fin.strictMono_castSucc.monotone⟩ :
          ⦋1⦌ ⟶ ⦋1 + 1⦌) ≫ SimplexCategory.σ 1 = 𝟙 _ from
          SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by fin_cases i <;> rfl)),
        op_id, Functor.map_id_apply])
    (by simp only [Category.comp_id, Category.id_comp])

/-- The vertex `a′ = (0, a₀)` of `A′ = Δ¹ ×_B A`, for `a₀` over `v(0)`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.35.
See more: Heuts, Moerdijk, Left fibrations and homotopy colimits, arXiv:1308.0704, Proposition H;
Ayala, Francis, Fibrations of ∞-categories, arXiv:1702.02681, Theorem 5.16.
Catalogue: ht-con-comparison-square-between-a-fibre-and-a-comma-category-attac. -/
noncomputable def pullbackBaseVertex {A B : SSet.{u}} (p : A ⟶ B) (v : Δ[1] ⟶ B) (a₀ : A _⦋0⦌)
    (h : p.app _ a₀ = v.app _ (stdSimplex.obj₀Equiv.symm 0)) : (pullback v p) _⦋0⦌ :=
  yonedaEquiv (pullback.lift (yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm 0)) (yonedaEquiv.symm a₀)
    (yonedaEquiv.injective (by
      rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact h.symm)))

/-- The square (4.4.35.2) for `p : A → B`, an edge `v : b₀ → b₁` of `B` and `a₀` with
`p(a₀) = b₀`: `A/b₁ = B/b₁ ×_B A`, `u : A′ → A/b₁`, the coslices `a′\A′ → A′` and
`u(a′)\(A/b₁) = (v, a₀)\(A/b₁) → A/b₁`, and the map of coslices induced by `u`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.35.
See more: Heuts, Moerdijk, Left fibrations and homotopy colimits, arXiv:1308.0704, Proposition H;
Ayala, Francis, Fibrations of ∞-categories, arXiv:1702.02681, Theorem 5.16.
Catalogue: ht-con-comparison-square-between-a-fibre-and-a-comma-category-attac. -/
noncomputable def cosliceComparisonData {A B : SSet.{u}} (p : A ⟶ B) (v : Δ[1] ⟶ B)
    (a₀ : A _⦋0⦌) (h : p.app _ a₀ = v.app _ (stdSimplex.obj₀Equiv.symm 0)) :
    CosliceComparisonData p v where
  slice := pullback (vertexSlice.π B (v.app _ (stdSimplex.obj₀Equiv.symm 1))) p
  toSlice := toSliceMap p v
  src := Over.mk (vertexCoslice.π _ (pullbackBaseVertex p v a₀ h))
  tgt := Over.mk (vertexCoslice.π _ ((toSliceMap p v).app _ (pullbackBaseVertex p v a₀ h)))
  map := vertexCoslice.map (toSliceMap p v) (pullbackBaseVertex p v a₀ h)
  comm := (fun {X Y : SSet.{u}} (f : X ⟶ Y) (x : X _⦋0⦌) => (by
    ext n σ
    exact (NatTrans.naturality_apply f _ σ.1).symm :
      vertexCoslice.map f x ≫ vertexCoslice.π Y _ = vertexCoslice.π X x ≫ f))
    (toSliceMap p v) (pullbackBaseVertex p v a₀ h)

/-- The comparison (4.4.35.5) `a′\A_{b₁} = A_{b₁} ×_{A′} a′\A′ → A_{b₁} ×_{A/b₁} (v, a₀)\(A/b₁) =
(v, a₀)\A_{b₁}`, for `p : A → B`, an edge `v : b₀ → b₁` of `B` and `a₀` with `p(a₀) = b₀`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.35.
See more: Heuts, Moerdijk, Left fibrations and homotopy colimits, arXiv:1308.0704, Proposition H;
Ayala, Francis, Fibrations of ∞-categories, arXiv:1702.02681, Theorem 5.16.
Catalogue: ht-con-comparison-square-between-a-fibre-and-a-comma-category-attac. -/
noncomputable def cosliceComparison {A B : SSet.{u}} (p : A ⟶ B) (v : Δ[1] ⟶ B) (a₀ : A _⦋0⦌)
    (h : p.app _ a₀ = v.app _ (stdSimplex.obj₀Equiv.symm 0)) :
    pullback (targetFiberι p v) (vertexCoslice.π _ (pullbackBaseVertex p v a₀ h)) ⟶
      pullback (targetFiberι p v ≫ toSliceMap p v)
        (vertexCoslice.π _ ((toSliceMap p v).app _ (pullbackBaseVertex p v a₀ h))) :=
  (cosliceComparisonData p v a₀ h).comparison

end SSet
