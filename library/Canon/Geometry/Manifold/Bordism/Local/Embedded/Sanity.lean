import Canon.Geometry.Manifold.Bordism.Local.Embedded
import Canon.Geometry.Manifold.Bordism.Structured.Embedding.Sanity
import Canon.Geometry.Manifold.Bordism.Structured.Germy.Sanity
import Canon.AlgebraicTopology.SimplicialSpace.SmoothDCategory.Globular.Sanity
import Canon.Geometry.Manifold.StructuredManifold.EnrichedFamilySite
import Canon.Lemmas.SimplicialPresheaf.StrictInitial
import Canon.Lemmas.Manifold.EmbeddedBordismExtension

/-!
# Tests for embedded bordisms

Restricting a representative along a cut-respecting embedding does not change its class. The map
to the base and the core inside the reduction of the total space are invariants of the class. The
plane over the point cut along lines parallel to both axes represents an embedded bordism exactly
when its horizontal lines coincide: its vertical lines may differ, and a compact bordism with two
horizontal lines is embedded in the plane but not globular. The plane cut along the axes, and along
the parallel lines at height one, give two different embedded bordisms. In dimension zero the labels of the points of an
embedded bordism give a map to a local object other than the constant empty one: the embedded
bordisms in the point are not weakly equivalent to the initial object, and a functor of
geometric structures that extends them need not preserve weak equivalences.
-/

noncomputable section

open CategoryTheory Limits Opposite Set Simplicial
open scoped Manifold ContDiff


namespace StructuredManifoldSite.EmbeddedBordismSanity

open Manifold StructuredSite EmbeddedBordism

variable {S : StructuredManifoldSite} {d : ℕ} {p q : S.FEmb d}
  {U U' : S.toStructuredSite.StCart} {l l' : ℕ} {m m' : Multisimplex d}

/-- A representative and its restriction along an embedding that reaches the core give one
embedded bordism: only the germ along the core matters. -/
theorem mk_eq_of_embedding (a b : Rep p U l m) (φ : a.bordism ⟶ b.bordism)
    (h : φ.map ≫ b.hom = a.hom) : EmbeddedBordism.mk a = EmbeddedBordism.mk b :=
  Quot.sound ⟨a.bordism, 𝟙 _, φ, (Category.id_comp _).trans h.symm⟩

/-- Condition (5): the map of bases is an invariant of the class. -/
theorem base_eq {a b : Rep p U l m} (h : EmbeddedBordism.mk a = EmbeddedBordism.mk b) :
    a.hom.base = b.hom.base := by
  refine congrArg (Quot.lift (β := U.obj ⟶ p.obj.obj.right) (fun a : Rep p U l m => a.hom.base) ?_) h
  rintro a b ⟨c, φ, ψ, e⟩
  have := congrArg StructuredSite.FEmb.Hom.base e
  change φ.map.base ≫ a.hom.base = ψ.map.base ≫ b.hom.base at this
  rw [φ.base_eq, ψ.base_eq] at this
  exact (cancel_epi (𝟙 U.obj)).1 this

/-- The core of a representative inside the reduction of the total space of `p`. -/
def coreImage (a : Rep p U l m) : Set (S.reduction.obj p.obj.obj.left) :=
  S.reduction.map a.hom.total '' a.bordism.bordism.core

/-- Definition 5.2.4: the core does not depend on the representative. -/
theorem coreImage_eq {a b : Rep p U l m} (h : EmbeddedBordism.mk a = EmbeddedBordism.mk b) :
    coreImage a = coreImage b := by
  refine congrArg (Quot.lift (coreImage (p := p)) ?_) h
  rintro a b ⟨c, φ, ψ, e⟩
  have key : ∀ (r : Rep p U l m) (χ : c ⟶ r.bordism),
      coreImage r = S.reduction.map (χ.map ≫ r.hom).total '' c.bordism.core := by
    intro r χ
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, rfl⟩ := CompactBordism.Hom.core_range χ hx
      exact ⟨y, χ.mem_core hx, map_comp_apply (S := S.toStructuredSite) χ.map.total r.hom.total y⟩
    · rintro _ ⟨y, hy, rfl⟩
      refine ⟨_, ?_, (map_comp_apply (S := S.toStructuredSite) χ.map.total r.hom.total y).symm⟩
      exact ((CompactBordism.toSpan χ).mem_core_iff y).1
        (show S.toStructuredSite.reduction.map (𝟙 c.bordism.total) y ∈ c.bordism.core by
          rw [map_id_apply]; exact hy)
  rw [key a φ, key b ψ, e]

/-- Value: pushing forward composes the embedding and keeps the bordism. -/
theorem map_mk (φ : p ⟶ q) (x : BordismIndex S.toStructuredSite d)
    (a : Rep p x.1.1.unop x.1.2 x.2.unop) :
    ((embeddedBordismPresheaf S d).map φ).app x (EmbeddedBordism.mk a) =
      EmbeddedBordism.mk ⟨a.bordism, a.isGlobular, a.hom ≫ toFamilyHom φ⟩ :=
  rfl

/-- Value: a change of base, labels and multisimplex pulls the bordism back and composes the
embedding with the base change. -/
theorem map_index_mk (g : U' ⟶ U) (F : FinPointed.of l ⟶ FinPointed.of l') (f : m' ⟶ m)
    (a : Rep p U l m) :
    ((embeddedBordismPresheaf S d).obj p).map (X := ((op U, FinPointed.of l), op m))
        (Y := ((op U', FinPointed.of l'), op m')) ((g.op, F), f.op) (EmbeddedBordism.mk a) =
      EmbeddedBordism.mk (Rep.transform g F f a) :=
  rfl

/-- The simplicial sets of `E_d^p` are discrete: they are constant in the simplicial degree. -/
theorem embeddedBordisms_discrete (p : S.FEmb d) (x : BordismIndex S.toStructuredSite d)
    {n n' : SimplexCategoryᵒᵖ} (θ : n ⟶ n') : (((embeddedBordisms S d).obj p).obj x).map θ = 𝟙 _ :=
  rfl

/-! ### The plane -/

open BordismTest EmbeddingTest FEmb CutTest GermyTest SmallSmoothManifoldCat.Sanity
open StructuredManifoldSite.Sanity

/-- The plane over the point, as an object of `FEmb_2` over the site of manifolds. -/
def planeFamily : StructuredManifoldSite.ofMan.FEmb 2 :=
  ⟨⟨Arrow.mk planeTrivial.proj, (isSubmersion_iff_toStructuredSite _).2 planeTrivial.isSubmersion,
    planeTrivial.cartesian_base⟩⟩

/-- The plane cut along the lines at height `c`, embedded in itself. -/
def cross (c : ℝ) : Rep planeFamily pointCart 1 (fun _ => ⦋0⦌) where
  bordism := boxCompact (fun _ => ⦋0⦌) fun _ => ⟨fun _ => c, fun _ _ _ => le_rfl⟩
  isGlobular _ _ := ⟨univ, isOpen_univ, subset_univ _, fun k _ l => by
    obtain rfl : l = 0 := Fin.ext (Nat.lt_one_iff.1 l.isLt)
    exact ⟨rfl, rfl, rfl⟩⟩
  hom := 𝟙 planeTrivial

/-- The example and the non-example: in the plane there are embedded bordisms, and the crosses at
heights zero and one are not identified. -/
theorem mk_cross_ne : EmbeddedBordism.mk (cross 0) ≠ EmbeddedBordism.mk (cross 1) := by
  intro h
  obtain ⟨x, hx⟩ := planeOf_surjective (planePoint 0 0)
  have hc : ∀ i, planeCoord i (planeOf x) = 0 := by
    intro i
    rw [hx]
    fin_cases i <;> simp [planeCoord_planePoint_zero, planeCoord_planePoint_one]
  have hmem : x ∈ (cross 0).bordism.bordism.core := by
    refine ⟨mem_iInter.2 fun i => ⟨Or.inr (hc i), Or.inr (hc i)⟩, Option.some_ne_none _⟩
  have hin : manifolds.reduction.map (cross 0).hom.total x ∈ coreImage (cross 0) :=
    ⟨x, hmem, rfl⟩
  rw [coreImage_eq h] at hin
  obtain ⟨y, hy, hyx⟩ := hin
  have hy' : y = x := hyx
  subst hy'
  have h1 := mem_iInter.1 hy.1 0
  rcases h1.1 with h2 | h2
  · exact absurd (show (1 : ℝ) < planeCoord 0 (planeOf y) from h2) (by rw [hc 0]; norm_num)
  · exact absurd (show planeCoord 0 (planeOf y) = 1 from h2) (by rw [hc 0]; norm_num)

/-- The classes are not all one. -/
theorem exists_mk_ne :
    ∃ (S : StructuredManifoldSite) (d : ℕ) (p : S.FEmb d) (U : S.toStructuredSite.StCart) (l : ℕ)
      (m : Multisimplex d) (a b : Rep p U l m), EmbeddedBordism.mk a ≠ EmbeddedBordism.mk b :=
  ⟨_, _, _, _, _, _, _, _, mk_cross_ne⟩

/-- A single point of degree has nothing to compare, so every bordism of degree `[0]` is
globular. -/
theorem isGlobular_zero {X : S.toStructuredSite.FEmb d} (C : X.CutGrid fun _ => ⦋0⦌) :
    C.IsGlobular := fun _ _ => ⟨univ, isOpen_univ, subset_univ _, fun k _ l => by
  obtain rfl : l = 0 := Fin.ext (Nat.lt_one_iff.1 l.isLt)
  exact ⟨rfl, rfl, rfl⟩⟩

/-- Value.  The plane cut along lines parallel to both axes and embedded in itself is a
representative exactly when its horizontal lines coincide. -/
theorem exists_rep_box_iff (m : Multisimplex 2) (c : ∀ i, Fin ((m i).len + 1) →o ℝ) :
    (∃ a : Rep planeFamily pointCart 1 m, a.bordism = boxCompact m c) ↔ ∀ j, c 1 j = c 1 0 := by
  rw [← boxBordism_germy_iff]
  constructor
  · rintro ⟨a, ha⟩
    have h := a.isGlobular
    rw [ha] at h
    exact ⟨isCompact_of_all_labelled _ fun _ => Option.some_ne_none _, h⟩
  · exact fun h => ⟨⟨boxCompact m c, h.2, 𝟙 planeTrivial⟩, rfl⟩

/-- Example: a representative with two different cuts in one direction, the plane between two
vertical lines and with one horizontal line. -/
theorem exists_rep_tuple_ne :
    ∃ (S : StructuredManifoldSite) (d : ℕ) (p : S.FEmb d) (U : S.toStructuredSite.StCart) (l : ℕ)
      (m : Multisimplex d) (a : Rep p U l m) (i : Fin d) (j : Fin ((m i).len + 1)),
        a.bordism.bordism.grid.tuple i j ≠ a.bordism.bordism.grid.tuple i 0 := by
  let m : Multisimplex 2 := fun _ => ⦋1⦌
  let c : ∀ i, Fin ((m i).len + 1) →o ℝ := fun i => if i = 0 then
    ⟨fun j => ((j : ℕ) : ℝ), fun _ _ h => Nat.cast_le.2 h⟩ else ⟨fun _ => 0, fun _ _ _ => le_rfl⟩
  obtain ⟨a, ha⟩ := (exists_rep_box_iff m c).2 fun _ => rfl
  refine ⟨_, 2, _, _, _, m, a, 0, Fin.last _, fun h => ?_⟩
  rw [ha] at h
  obtain ⟨x, hx⟩ := planeOf_surjective (planePoint 0 0)
  have h0 : planeCoord 0 (planeOf x) = ((0 : ℕ) : ℝ) := by
    rw [hx, planeCoord_planePoint_zero, Nat.cast_zero]
  have key : ∀ A B : planeTrivial.Cut, A = B → x ∈ B.eq → x ∈ A.eq := fun _ _ e hB => e ▸ hB
  have h1 : planeCoord 0 (planeOf x) = ((1 : ℕ) : ℝ) := key _ _ h h0
  rw [hx, planeCoord_planePoint_zero] at h1
  norm_num at h1

/-- Non-example: a compact bordism embedded in a family that is not globular is no
representative. -/
theorem exists_compactBordism_ne :
    ∃ (S : StructuredManifoldSite) (d : ℕ) (p : S.FEmb d) (U : S.toStructuredSite.StCart) (l : ℕ)
      (m : Multisimplex d) (A : CompactBordism S.toStructuredSite U l m)
      (_ : A.bordism.family ⟶ toFamily p.obj), ∀ a : Rep p U l m, a.bordism ≠ A := by
  let m : Multisimplex 2 := fun _ => ⦋1⦌
  let c : ∀ i, Fin ((m i).len + 1) →o ℝ := fun _ =>
    ⟨fun j => ((j : ℕ) : ℝ), fun _ _ h => Nat.cast_le.2 h⟩
  refine ⟨_, 2, planeFamily, _, _, m, boxCompact m c, 𝟙 planeTrivial, fun a ha => ?_⟩
  have h1 : ((1 : ℕ) : ℝ) = ((0 : ℕ) : ℝ) := (exists_rep_box_iff m c).1 ⟨a, ha⟩ (Fin.last _)
  norm_num at h1

/-- Restriction to a neighbourhood of the core changes the representative and keeps the class. -/
theorem exists_restriction :
    ∃ (S : StructuredManifoldSite) (d : ℕ) (p : S.FEmb d) (U : S.toStructuredSite.StCart) (l : ℕ)
      (m : Multisimplex d) (a b : Rep p U l m),
        a ≠ b ∧ EmbeddedBordism.mk a = EmbeddedBordism.mk b := by
  obtain ⟨A, B, φ, hsurj, -, -⟩ := exists_hom_not_isIso
  let p : StructuredManifoldSite.ofMan.FEmb 2 :=
    ⟨⟨Arrow.mk B.bordism.family.proj,
      (isSubmersion_iff_toStructuredSite _).2 B.bordism.family.isSubmersion,
      B.bordism.family.cartesian_base⟩⟩
  let a : Rep p pointCart 1 (fun _ => ⦋0⦌) := ⟨A, isGlobular_zero _, φ.map⟩
  let b : Rep p pointCart 1 (fun _ => ⦋0⦌) := ⟨B, isGlobular_zero _, 𝟙 _⟩
  refine ⟨_, 2, p, _, _, _, a, b, fun h => ?_, mk_eq_of_embedding a b φ (Category.comp_id _)⟩
  obtain rfl : A = B := congrArg Rep.bordism h
  have hφ : φ.map = 𝟙 _ := eq_of_heq (Rep.ext_iff.1 h).2
  exact hsurj fun x => ⟨x, by rw [hφ]; exact map_id_apply x⟩

/-- The dilation of the plane, as a morphism of the trivial family to itself. -/
def doubleHom : planeTrivial ⟶ planeTrivial :=
  have := isIso_planeDouble
  have : IsIso (manifolds.embedding.map planeDouble) := Functor.map_isIso _ _
  have hD : IsIso (prod.map (manifolds.embedding.map planeDouble) (𝟙 pointCart.obj)) := inferInstance
  trivialHom (prod.map (manifolds.embedding.map planeDouble) (𝟙 _))
    (prod.map_snd _ _ |>.trans (Category.comp_id _))
    (@isStructuredOpenEmbedding_of_iso _ _ manifolds.reduction _ _ _ hD)

/-- One bordism embedded in two ways gives two embedded bordisms: the crossing at height one and
its double. -/
theorem exists_mk_ne_same_bordism :
    ∃ (S : StructuredManifoldSite) (d : ℕ) (p : S.FEmb d) (U : S.toStructuredSite.StCart) (l : ℕ)
      (m : Multisimplex d) (a b : Rep p U l m),
        a.bordism = b.bordism ∧ EmbeddedBordism.mk a ≠ EmbeddedBordism.mk b := by
  let b : Rep planeFamily pointCart 1 (fun _ => ⦋0⦌) :=
    { cross 1 with hom := doubleHom }
  refine ⟨_, _, _, _, _, _, cross 1, b, rfl, fun h => ?_⟩
  obtain ⟨x, hx⟩ := planeOf_surjective (planePoint 1 1)
  have hc : ∀ i, planeCoord i (planeOf x) = 1 := by
    intro i
    rw [hx]
    fin_cases i <;> simp [planeCoord_planePoint_zero, planeCoord_planePoint_one]
  have hin : manifolds.reduction.map (cross 1).hom.total x ∈ coreImage (cross 1) :=
    ⟨x, ⟨mem_iInter.2 fun i => ⟨Or.inr (hc i), Or.inr (hc i)⟩, Option.some_ne_none _⟩, rfl⟩
  rw [coreImage_eq h] at hin
  obtain ⟨y, hy, hyx⟩ := hin
  have hcoord : planeCoord 0 (planeOf x) = 2 * planeCoord 0 (planeOf y) := by
    have hD : planeOf (manifolds.reduction.map doubleHom.total y) = planeDouble (planeOf y) :=
      congrArg (fun k : planeTrivial.total ⟶ manifolds.embedding.obj planeMan =>
        manifolds.reduction.map k y)
        (prod.map_fst (manifolds.embedding.map planeDouble) (𝟙 pointCart.obj))
    rw [← planeCoord_planeDouble, ← hD]
    exact congrArg (fun z => planeCoord 0 (planeOf z)) (hyx.trans (map_id_apply x)).symm
  have h1 := mem_iInter.1 hy.1 0
  rw [hc 0] at hcoord
  rcases h1.1 with h2 | h2
  · linarith [show (1 : ℝ) < planeCoord 0 (planeOf y) from h2]
  · linarith [show planeCoord 0 (planeOf y) = 1 from h2]

end StructuredManifoldSite.EmbeddedBordismSanity

namespace StructuredManifoldSite.EmbeddedBordismSanity

open Manifold StructuredSite EmbeddedBordism SmallSmoothManifoldCat.Sanity SimplicialPresheaf
  SmoothDCategoryGlobularSanity DiscretePresheaf
open SmoothMultisimplicialPresheaf (globularWeakEquivalences)

/-! ### The embedded bordisms in the point -/

/-- The cartesian spaces inside the site of manifolds. -/
def manEmbedding : StructuredManifoldSite.ofMan.CartesianEmbedding :=
  { CartesianSpace.toManifolds with
    realise := CartesianSpace.toManifolds
    iso := Iso.refl _
    diffeo := CartesianSpace.toManifoldDiffeo
    diffeo_map := fun {_ L'} a x =>
      L'.toManifoldDiffeo.apply_symm_apply (a (CartesianSpace.toManifoldDiffeo _ x)) }

/-- `ℝ⁰` as a cartesian space of the site of manifolds. -/
abbrev base : StructuredManifoldSite.ofMan.toStructuredSite.StCart :=
  manEmbedding.toStCart.obj (ExtendedSimplex.cartesianSpace 0)

/-- The point over `ℝ⁰`, in the other presentation of families. -/
abbrev pointTrivial : StructuredManifoldSite.ofMan.toStructuredSite.FEmb 0 :=
  FEmb.trivial _ point rfl base

/-- The point over `ℝ⁰`, as an object of `FEmb_0`. -/
def pointFamily : StructuredManifoldSite.ofMan.FEmb 0 :=
  ⟨⟨Arrow.mk pointTrivial.proj, (isSubmersion_iff_toStructuredSite _).2 pointTrivial.isSubmersion,
    pointTrivial.cartesian_base⟩⟩

variable {p : StructuredManifoldSite.ofMan.FEmb 0} {L : CartesianSpace} {l : ℕ}
  {m : Multisimplex 0}

/-- Over manifolds a point of `M × V` and a point of `V'` over one point of `V` come from one
point of `M × V'`. -/
theorem exists_prod_map_eq {M V V' : SmallSmoothManifoldCat} (g : V' ⟶ V)
    (y : (M ⨯ V : SmallSmoothManifoldCat)) (v : V')
    (h : (prod.snd : M ⨯ V ⟶ V) y = g v) :
    ∃ x : (M ⨯ V' : SmallSmoothManifoldCat),
      prod.map (𝟙 M) g x = y ∧ (prod.snd : M ⨯ V' ⟶ V') x = v := by
  refine ⟨prod.lift (pt y ≫ prod.fst) (pt v) default, ?_, ?_⟩
  · refine congrArg (fun k : point ⟶ M ⨯ V => k default)
      (show prod.lift (pt y ≫ prod.fst) (pt v) ≫ prod.map (𝟙 M) g = pt y from ?_)
    apply prod.hom_ext
    · rw [Category.assoc, prod.map_fst, Category.comp_id, prod.lift_fst]
    · rw [Category.assoc, prod.map_snd, prod.lift_snd_assoc, pt_comp, pt_comp, h]
  · exact congrArg (fun k : point ⟶ V' => k default) (prod.lift_snd _ _)

/-- Over manifolds the projection of `point × V` is proper on closed sets and surjective. -/
theorem point_prod_snd (V : SmallSmoothManifoldCat) :
    (∀ s : Set (point ⨯ V : SmallSmoothManifoldCat), IsClosed s →
      IsProperMap fun x : s => (prod.snd : point ⨯ V ⟶ V) x) ∧
      Function.Surjective (prod.snd : point ⨯ V ⟶ V) := by
  let σ : V ⟶ point ⨯ V := prod.lift (isTerminalPoint.from V) (𝟙 V)
  have hinv : prod.snd ≫ σ = 𝟙 (point ⨯ V : SmallSmoothManifoldCat) :=
    prod.hom_ext (isTerminalPoint.hom_ext _ _)
      (by rw [Category.assoc, prod.lift_snd, Category.comp_id, Category.id_comp])
  let e : (point ⨯ V : SmallSmoothManifoldCat) ≃ₜ V :=
    { toFun := (prod.snd : point ⨯ V ⟶ V)
      invFun := σ
      left_inv := fun x => congrArg (fun h : point ⨯ V ⟶ point ⨯ V => h x) hinv
      right_inv := fun u => congrArg (fun h : V ⟶ V => h u) (prod.lift_snd _ _)
      continuous_toFun := (ContMDiffMap.contMDiff (prod.snd : point ⨯ V ⟶ V)).continuous
      continuous_invFun := (ContMDiffMap.contMDiff σ).continuous }
  exact ⟨fun s hs => e.isProperMap.comp hs.isClosedEmbedding_subtypeVal.isProperMap,
    e.surjective⟩

/-- The labels of the points of a bordism over each point of the base. -/
def labels (a : Rep p (manEmbedding.toStCart.obj L) l m) : L.carrier → Set (Fin l) := fun v =>
  {i | ∃ x : a.bordism.bordism.family.Tot,
    CartesianSpace.toManifoldDiffeo L (a.bordism.bordism.family.redProj x) = v ∧
      a.bordism.bordism.partition x = some i}

/-- Without directions every labelled point lies in the core, so that related representatives
have the same labels. -/
theorem labels_eq_of_hom {a b : Rep p (manEmbedding.toStCart.obj L) l m}
    (φ : a.bordism ⟶ b.bordism) : labels a = labels b := by
  funext v
  ext i
  have hproj : ∀ x, b.bordism.bordism.family.redProj
      (StructuredManifoldSite.ofMan.reduction.map φ.map.total x) =
        a.bordism.bordism.family.redProj x :=
    fun x => (map_comp_apply φ.map.total prod.snd x).symm.trans
      (congrArg (fun h => StructuredManifoldSite.ofMan.toStructuredSite.reduction.map h x) φ.total_snd)
  constructor
  · rintro ⟨x, hx, hi⟩
    exact ⟨_, (congrArg _ (hproj x)).trans hx, (φ.partition_eq x).trans hi⟩
  · rintro ⟨y, hy, hi⟩
    have hmem : y ∈ b.bordism.bordism.core :=
      ⟨Set.mem_iInter.2 fun k => k.elim0,
        fun h => Option.some_ne_none i (hi.symm.trans h)⟩
    obtain ⟨x, rfl⟩ := φ.core_subset hmem
    exact ⟨x, (congrArg _ (hproj x).symm).trans hy, (φ.partition_eq x).symm.trans hi⟩

/-- The labels are an invariant of the embedded bordism. -/
def labelsClass : EmbeddedBordism p (manEmbedding.toStCart.obj L) l m → L.carrier → Set (Fin l) :=
  Quot.lift labels fun a b ⟨c, φ, ψ, _⟩ =>
    ((labels_eq_of_hom (a := ⟨c, fun i => i.elim0, φ.map ≫ a.hom⟩) (b := a) φ).symm).trans
      (labels_eq_of_hom (a := ⟨c, fun i => i.elim0, φ.map ≫ a.hom⟩) (b := b) ψ)

/-- The labels commute with base change and with pointed maps of labels. -/
theorem labels_transform {L' : CartesianSpace} {l' : ℕ} {m' : Multisimplex 0} (g : L' ⟶ L)
    (F : FinPointed.of l ⟶ FinPointed.of l') (f : m' ⟶ m)
    (a : Rep p (manEmbedding.toStCart.obj L) l m) :
    labels (a.transform (manEmbedding.toStCart.map g) F f) =
      fun w => subsetPush F (labels a (g w)) := by
  funext w
  ext k
  let A := a.bordism.bordism
  let A' := (a.transform (manEmbedding.toStCart.map g) F f).bordism.bordism
  let T := StructuredManifoldSite.ofMan.toStructuredSite.reduction.map
    (A.totalMap (manEmbedding.toStCart.map g))
  have hsnd : ∀ x, A.family.redProj (T x) =
      CartesianSpace.toManifolds.map g (A'.family.redProj x) := fun x =>
    ((map_comp_apply (A.totalMap (manEmbedding.toStCart.map g)) prod.snd x).symm.trans
      (congrArg (fun h => StructuredManifoldSite.ofMan.toStructuredSite.reduction.map h x)
        (prod.map_snd _ _))).trans (map_comp_apply _ _ _)
  constructor
  · rintro ⟨x, hx, hk⟩
    have hk' : F.hom.toFun (A.partition (T x)) = some k := hk
    rcases hlab : A.partition (T x) with - | i
    · rw [hlab] at hk'
      exact absurd (hk'.symm.trans F.hom.map_point) (Option.some_ne_none k)
    · rw [hlab] at hk'
      refine ⟨i, ⟨T x, ?_, hlab⟩, hk'⟩
      exact (congrArg (CartesianSpace.toManifoldDiffeo L) (hsnd x)).trans
        ((L.toManifoldDiffeo.apply_symm_apply _).trans (congrArg g hx))
  · rintro ⟨i, ⟨y, hy, hi⟩, hk⟩
    obtain ⟨x, hx, hx'⟩ := exists_prod_map_eq (M := A.manifold) (CartesianSpace.toManifolds.map g)
      y (L'.toManifoldDiffeo.symm w) (L.toManifoldDiffeo.injective (hy.trans
        ((L.toManifoldDiffeo.apply_symm_apply _).trans
          (congrArg g (L'.toManifoldDiffeo.apply_symm_apply w))).symm))
    refine ⟨x, (congrArg _ hx').trans (L'.toManifoldDiffeo.apply_symm_apply w), ?_⟩
    exact (congrArg (fun z => F.hom.toFun (A.partition z)) hx).trans
      ((congrArg F.hom.toFun hi).trans hk)

/-- The embedded bordisms in dimension zero over the cartesian spaces, as sets. -/
abbrev embeddedSets (p : StructuredManifoldSite.ofMan.FEmb 0) :
    SmoothMultisimplicialIndex (Fin 0) ⥤ Type :=
  manEmbedding.bordismIndex 0 ⋙ (embeddedBordismPresheaf _ 0).obj p

/-- The map from the embedded bordisms in dimension zero to the local object of subset-valued
functions. -/
def toSubsetFunctions (p : StructuredManifoldSite.ofMan.FEmb 0) :
    (manEmbedding.embeddedBordisms 0).obj p ⟶ subsetFunctionsSmooth (Fin 0) :=
  Functor.whiskerRight (G := embeddedSets p)
    (H := CategoryTheory.Prod.fst _ _ ⋙ subsetFunctions)
    { app := fun x => ↾(labelsClass : EmbeddedBordism p
        (manEmbedding.toStCart.obj x.1.1.unop) x.1.2 x.2.unop → _)
      naturality := fun x y φ => ConcreteCategory.hom_ext _ _ fun e => by
        induction e using Quot.ind with | _ a => ?_
        exact labels_transform φ.1.1.unop φ.1.2 φ.2.unop a }
    (Functor.const SimplexCategoryᵒᵖ)

/-- The labels do not see the embedding. -/
theorem toSubsetFunctions_naturality {p q : StructuredManifoldSite.ofMan.FEmb 0} (φ : p ⟶ q) :
    (manEmbedding.embeddedBordisms 0).map φ ≫ toSubsetFunctions q =
      toSubsetFunctions p := by
  refine NatTrans.ext (funext fun x => NatTrans.ext (funext fun n =>
    ConcreteCategory.hom_ext _ _ fun e => ?_))
  induction e using Quot.ind with | _ a => rfl

/-- The constant empty labelling. -/
def toEmpty (X : SmoothMultisimplicialIndex (Fin 0) ⥤ Type) :
    X ⋙ Functor.const SimplexCategoryᵒᵖ ⟶ subsetFunctionsSmooth (Fin 0) :=
  Functor.whiskerRight
    { app := fun _ => ↾fun _ _ => (∅ : Set _)
      naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun _ => funext fun _ =>
        (Set.eq_empty_of_forall_notMem fun _ (h : ∃ i ∈ (∅ : Set _), _) => h.choose_spec.1).symm }
    (Functor.const SimplexCategoryᵒᵖ)

/-- A family of points has no cuts to choose, so that every family has one grid. -/
def emptyGrid (X : StructuredManifoldSite.ofMan.toStructuredSite.FEmb 0) (m : Multisimplex 0) :
    X.CutGrid m where
  tuple i := i.elim0
  transversal s _ := by
    have : IsEmpty ↥s := ⟨fun i => i.1.elim0⟩
    have reg : ∀ t u, X.IsFiberwiseRegularValueAt (fun _ _ => (0 : ℝ) : X.Tot → ↥s → ℝ) t u :=
      fun t u x _ _ w => ⟨0, map_zero _, funext fun i => isEmptyElim i⟩
    refine ⟨fun _ _ => 0, ⟨contMDiff_const, ?_, ?_, reg 0⟩, fun i => isEmptyElim i⟩
    · convert isOpen_univ
      exact Set.eq_univ_of_forall fun t u => reg t u
    · convert isOpen_univ
      exact Set.eq_univ_of_forall fun q => reg q.1 q.2

/-- The point, labelled `1`, embedded in itself. -/
def labelledPoint : Rep pointFamily base 1 (fun i => i.elim0) where
  bordism :=
    { bordism :=
        { manifold := point
          dim_eq := rfl
          grid := emptyGrid _ _
          partition := fun _ => some 0
          isLocallyConstant := IsLocallyConstant.const _
          isProperMap_core := fun _ _ _ => by
            refine (point_prod_snd _).1 _ (IsClosed.sdiff ?_ ?_)
            · exact isClosed_iInter fun i => i.elim0
            · exact (IsLocallyConstant.const (some 0)).isOpen_fiber none }
      isCompact := fun _ _ _ => (point_prod_snd _).1 _ (isClosed_iInter fun i => i.elim0) }
  isGlobular i := i.elim0
  hom := 𝟙 pointTrivial

/-- The labelled point does not have the empty labelling, so the embedded bordisms in the point
have two different maps to the local object of subset-valued functions. -/
theorem labels_labelledPoint_ne : labels labelledPoint ≠ fun _ => ∅ := by
  intro h
  obtain ⟨φ⟩ := (ExtendedSimplex.cartesianSpace 0).diffeomorphic
  let v := φ.symm 0
  have hv := congrFun h v
  obtain ⟨x, hx⟩ := (point_prod_snd (ExtendedSimplex.cartesianSpace 0).toManifold).2
    ((CartesianSpace.toManifoldDiffeo _).symm v)
  exact (Set.eq_empty_iff_forall_notMem.1 hv 0)
    ⟨x, (congrArg _ hx).trans (Diffeomorph.apply_symm_apply _ _), rfl⟩

/-- The labels and the empty labelling are different maps from the embedded bordisms in the
point. -/
theorem toSubsetFunctions_ne_toEmpty :
    toSubsetFunctions pointFamily ≠ toEmpty (embeddedSets _) := fun h =>
  labels_labelledPoint_ne (congrArg (fun f : (manEmbedding.embeddedBordisms 0).obj pointFamily ⟶
      subsetFunctionsSmooth (Fin 0) =>
    ((f.app ((op (ExtendedSimplex.cartesianSpace 0), FinPointed.of 1), op fun i => i.elim0)).app
      (op ⦋0⦌)) (EmbeddedBordism.mk labelledPoint)) h)

/-- In the homotopy category the embedded bordisms are not the constant initial functor. -/
theorem isEmpty_iso_const_initial :
    IsEmpty (((globularWeakEquivalences 0).functorCategory
        (StructuredManifoldSite.ofMan.FEmb 0)).Q.obj ((Functor.const _).obj (⊥_ _)) ≅
      ((globularWeakEquivalences 0).functorCategory
        (StructuredManifoldSite.ofMan.FEmb 0)).Q.obj
          (manEmbedding.embeddedBordisms 0)) := by
  refine ⟨fun i => ?_⟩
  let Z := subsetFunctionsSmooth (Fin 0)
  let G : (StructuredManifoldSite.ofMan.FEmb 0 ⥤ SmoothMultisimplicialPresheaf (Fin 0)) ⥤ Typeᵒᵖ :=
    (evaluation _ _).obj pointFamily ⋙ (yoneda.obj Z).rightOp
  have hG : ((globularWeakEquivalences 0).functorCategory
      (StructuredManifoldSite.ofMan.FEmb 0)).IsInvertedBy G := fun F F' η hη => by
    have : IsIso ((yoneda.obj Z).map (η.app pointFamily).op) :=
      (isIso_iff_bijective _).2 ((weakEquivalences_mappingSpacePrecomp_iff _ _).1
        (hη pointFamily _ (isLocal_globular_subsetFunctionsSmooth 0)))
    change IsIso ((yoneda.obj Z).map (η.app pointFamily).op).op
    infer_instance
  let fac := eqToIso (Localization.Construction.fac G hG)
  let k : G.obj ((Functor.const _).obj (⊥_ _)) ≅
      G.obj (manEmbedding.embeddedBordisms 0) :=
    (fac.app _).symm ≪≫ (Localization.Construction.lift G hG).mapIso i ≪≫ fac.app _
  exact toSubsetFunctions_ne_toEmpty
    (((isIso_iff_bijective k.hom.unop).1 inferInstance).1 (initial.hom_ext _ _))

/-- The interval as a constant structure, collapsed to the point. -/
def collapse : ((Functor.const _).obj Δ[1] : StructuredManifoldSite.ofMan.GeometricStructure 0) ⟶
    (Functor.const _).obj Δ[0] :=
  (Functor.const _).map (SSet.stdSimplex.isTerminalObj₀.from _)

/-- The collapse is a weak equivalence of structures. -/
theorem injectiveWeakEquivalences_collapse : injectiveWeakEquivalences _ collapse :=
  fun _ => SSet.weakEquivalences_test_stdSimplex_one.1

/-- Non-example: the extension does not preserve weak equivalences. The two vertices of the
interval would give one map to the local object, and they give the labels and the empty
labelling. -/
theorem not_weakEquivalences_vertexExtension_collapse :
    ¬ globularWeakEquivalences 0
      ((vertexExtension StructuredManifoldSite.ofMan 0 manEmbedding).map collapse) := by
  intro h
  let E := manEmbedding.embeddedBordisms 0
  let Z := subsetFunctionsSmooth (Fin 0)
  let adj := Presheaf.uliftYonedaAdjunction.{0} (uliftYoneda.{0}.leftKanExtension E)
    (uliftYoneda.{0}.leftKanExtensionUnit E)
  have hbij := (weakEquivalences_mappingSpacePrecomp_iff _ _).1
    (h _ (isLocal_globular_subsetFunctionsSmooth 0))
  let v : ULift.{0} (Δ[1] _⦋0⦌) → Bool := fun x => SSet.stdSimplex.obj₀Equiv x.down == 1
  let g : ((Functor.const _).obj (ULift.{0} (Δ[1] _⦋0⦌)) :
      (StructuredManifoldSite.ofMan.FEmb 0)ᵒᵖ ⥤ Type) ⟶
        (Presheaf.restrictedULiftYoneda.{0} E).obj Z :=
    { app := fun p => ↾fun (x : ULift.{0} (Δ[1] _⦋0⦌)) => (ULift.up
        (cond (v x) (toSubsetFunctions p.unop) (toEmpty (embeddedSets _))) :
          ULift.{0} (E.obj p.unop ⟶ Z))
      naturality := fun p q f => by
        refine ConcreteCategory.hom_ext _ _ fun (x : ULift.{0} (Δ[1] _⦋0⦌)) => ?_
        refine congrArg ULift.up (?_ :
          cond (v x) (toSubsetFunctions q.unop) (toEmpty (embeddedSets _)) =
          CategoryStruct.comp (E.map f.unop)
            (cond (v x) (toSubsetFunctions p.unop) (toEmpty (embeddedSets _)) : E.obj p.unop ⟶ Z))
        cases v x
        · rfl
        · exact (toSubsetFunctions_naturality f.unop).symm }
  obtain ⟨ψ, hψ⟩ := hbij.2 ((adj.homEquiv _ Z).symm g)
  let θ := adj.homEquiv _ Z ψ
  have hg := (congrArg (adj.homEquiv _ Z) hψ).trans (Equiv.apply_symm_apply _ g)
  have hg' := (adj.homEquiv_naturality_left (((Functor.whiskeringRight _ _ _).obj
    ((evaluation _ _).obj (op ⦋0⦌) ⋙ uliftFunctor.{0})).map collapse) ψ).symm.trans hg
  have hval : ∀ x : ULift.{0} (Δ[1] _⦋0⦌), g.app (op pointFamily) x =
      θ.app (op pointFamily) ⟨SSet.stdSimplex.obj₀Equiv.symm 0⟩ := fun x => by
    rw [← hg']
    exact congrArg (θ.app (op pointFamily)) (ULift.ext _ _
      (SSet.stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)))
  have h01 := congrArg ULift.down ((hval ⟨SSet.stdSimplex.obj₀Equiv.symm 1⟩).trans
    (hval ⟨SSet.stdSimplex.obj₀Equiv.symm 0⟩).symm)
  exact toSubsetFunctions_ne_toEmpty h01

end StructuredManifoldSite.EmbeddedBordismSanity

end
