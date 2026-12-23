/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.BeilinsonDrinfeld.Sanity
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.Factor
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.LineWitness

/-!
# Tests for the factorisation of Beilinson–Drinfeld Grassmannians

A single block is always separated, a repeated point is not, and the origin and the point `1` of
the line are.  Tuples are families of tuples on the blocks.  A separated point has one part near
each block, units have units as parts, and a twisted point over a single block has a twisted part,
so that there is a factorisation isomorphism and it is not the projection to units.  With one block
it relabels coordinates; following it by the inversion of `𝔾_m` keeps all coordinates and is no
factorisation.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite

namespace AlgebraicGeometry.BeilinsonDrinfeldFactorisationTests

open BeilinsonDrinfeld BeilinsonDrinfeldTests

section General

variable {k : CommRingCat.{u}} {X : Over (Spec k)} {I J : Type u}
  [Finite J] (φ : J → I) {T : Over (Spec k)}

/-- A single block is always separated. -/
theorem isBlockSeparated_of_subsingleton [Subsingleton I] (x : T ⟶ power X J) :
    IsBlockSeparated φ x :=
  fun _ _ hne => absurd (Subsingleton.elim _ _) hne

/-- A repeated coordinate is never separated from itself. -/
theorem not_isBlockSeparated_diagonal [Nonempty T.left] {j j' : J} (hne : φ j ≠ φ j')
    (y : T ⟶ X) : ¬ IsBlockSeparated φ (tuple fun _ => y) := fun h => by
  obtain ⟨t⟩ := ‹Nonempty T.left›
  exact Set.disjoint_left.1 (h j j' hne) ⟨t, rfl⟩
    ⟨t, by rw [coord_tuple, coord_tuple]⟩

/-- Tuples are the same as families of tuples on the blocks. -/
def blocksEquiv : (T ⟶ power X J) ≃ ∀ i, T ⟶ power X {j // φ j = i} where
  toFun x i := blockCoords φ x i
  invFun := joinBlocks φ
  left_inv x := BeilinsonDrinfeldGrassmannian.joinBlocks_blockCoords φ x
  right_inv x := funext (BeilinsonDrinfeldGrassmannian.blockCoords_joinBlocks φ x)

variable [IsSeparated X.hom] {G : Over (Spec k)} [GrpObj G] [Flat G.hom]
  [LocallyOfFinitePresentation G.hom]

/-- A separated point has exactly one part near each block. -/
theorem existsUnique_part (a : Point X G J T) (h : IsBlockSeparated φ a.x) (i : I) :
    ∃! b, IsBlockPart φ i a b :=
  BeilinsonDrinfeldGrassmannian.existsUnique_isBlockPart a h i

/-- The parts of a unit are units. -/
theorem part_unit (x : T ⟶ power X J) (h : IsBlockSeparated φ x) (i : I)
    (b : Point X G {j // φ j = i} T)
    (hb : IsBlockPart φ i ⟨x, TrivialisedTorsor.Class.unit G _⟩ b) :
    b = ⟨blockCoords φ x i, TrivialisedTorsor.Class.unit G _⟩ :=
  BeilinsonDrinfeldGrassmannian.eq_of_isBlockPart_of_isBlockPart X G
    (a := (⟨x, TrivialisedTorsor.Class.unit G _⟩ : Point X G J T)) h hb
    (BeilinsonDrinfeldGrassmannian.isBlockPart_trivial x i)

omit [Flat G.hom] [LocallyOfFinitePresentation G.hom] in
/-- The part of a point has the coordinates of its block. -/
theorem coord_part (a : Point X G J T) (i : I) (b : Point X G {j // φ j = i} T)
    (hb : IsBlockPart φ i a b) (j : J) (hj : φ j = i) : coord b.x ⟨j, hj⟩ = coord a.x j := by
  rw [hb.1, BeilinsonDrinfeldGrassmannian.coord_blockCoords]

/-- There is exactly one factorisation isomorphism. -/
theorem existsUnique_factorisation [Finite I] [Nonempty I] :
    ∃! c : separatedGrassmannian X G φ ≅ blockProduct X G φ, IsFactorisation c :=
  BeilinsonDrinfeldGrassmannian.existsUnique_isFactorisation X G φ

/-- The factorisation isomorphism takes units to units, the compatibility of `c_φ` with `e`. -/
theorem factorisation_unit [Finite I] {c : separatedGrassmannian X G φ ≅ blockProduct X G φ}
    (hc : IsFactorisation c) (R : CommAlgCat.{u} k)
    (x : ((algSpec k).rightOp.obj R).unop ⟶ power X J) (hx : IsBlockSeparated φ x) (i : I) :
    (c.hom.app R ⟨(unit X G J).app R ⟨x⟩, hx⟩).1 i =
      (unit X G {j // φ j = i}).app R ⟨x ≫ powerMap X Subtype.val⟩ :=
  BeilinsonDrinfeldGrassmannian.isFactorisation_unit X G hc R x hx i

omit [IsSeparated X.hom] in
/-- Repeated coordinates keep their blocks separated: `Δ_ψ` maps `U_φ` into `U_{φ ∘ ψ}`. -/
theorem isBlockSeparated_repeat {K : Type u} [Finite K] (ψ : K → J) {x : T ⟶ power X J}
    (h : IsBlockSeparated φ x) : IsBlockSeparated (φ ∘ ψ) (x ≫ powerMap X ψ) :=
  BeilinsonDrinfeldGrassmannian.isBlockSeparated_powerMap ψ h

/-- The compatibility of the factorisations with the diagonals: the parts of a point with repeated
coordinates are the parts with repeated coordinates. -/
theorem factorisation_diagonal [Finite I] {K : Type u} [Finite K] {ψ : K → J}
    (hψ : Function.Surjective ψ) {c : separatedGrassmannian X G φ ≅ blockProduct X G φ}
    {c' : separatedGrassmannian X G (φ ∘ ψ) ≅ blockProduct X G (φ ∘ ψ)}
    (hc : IsFactorisation c) (hc' : IsFactorisation c') (R : CommAlgCat.{u} k)
    (a : (separatedGrassmannian X G φ).obj R) (i : I)
    (hψi : Function.Surjective (Subtype.map ψ (fun _ hl => hl) :
      {l // (φ ∘ ψ) l = i} → {j // φ j = i})) :
    (c'.hom.app R ⟨a.1.repeatCoordinates hψ, isBlockSeparated_repeat φ ψ a.2⟩).1 i =
      ((c.hom.app R a).1 i).repeatCoordinates hψi := by
  obtain ⟨_, h⟩ := BeilinsonDrinfeldGrassmannian.isFactorisation_diagonal X G hψ hc hc' R a
  exact h i

end General

section AffineLine

/-- The point `1` of the line. -/
def one : point ⟶ line :=
  (algSpec ground).map (CommAlgCat.ofHom (Polynomial.aeval (R := ℚ) (1 : ℚ))).op

/-- The origin and the point `1` have disjoint graphs. -/
theorem isBlockSeparated_origin_one :
    IsBlockSeparated (id : Bool → Bool) (tuple fun b => bif b then one else origin) := by
  have key : ∀ t t' : point.left, (graph origin).left t ≠ (graph one).left t' := fun t t' h => by
    have h1 : origin.left t = one.left t' := by
      have e := congrArg (fun z => (fst line point).left z) h
      rw [← congrArg (fun f : point ⟶ line => f.left t) (lift_fst origin (𝟙 point)),
        ← congrArg (fun f : point ⟶ line => f.left t') (lift_fst one (𝟙 point))]
      exact e
    let p : PrimeSpectrum ℚ := t
    let q : PrimeSpectrum ℚ := t'
    have h2 : PrimeSpectrum.comap (Polynomial.aeval (R := ℚ) (0 : ℚ)).toRingHom p =
        PrimeSpectrum.comap (Polynomial.aeval (R := ℚ) (1 : ℚ)).toRingHom q := h1
    have h0 : Polynomial.aeval (R := ℚ) (0 : ℚ) (Polynomial.X : Polynomial ℚ) ∈ p.asIdeal := by
      rw [Polynomial.aeval_X]
      exact p.asIdeal.zero_mem
    have hq : Polynomial.aeval (R := ℚ) (1 : ℚ) (Polynomial.X : Polynomial ℚ) ∈ q.asIdeal :=
      (SetLike.ext_iff.1 (congrArg PrimeSpectrum.asIdeal h2) Polynomial.X).1 h0
    rw [Polynomial.aeval_X] at hq
    exact q.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 hq)
  intro j j' hne
  rw [coord_tuple, coord_tuple, Set.disjoint_left]
  cases j <;> cases j' <;> simp only [ne_eq, not_true_eq_false] at hne
  · rintro _ ⟨t, rfl⟩ ⟨t', ht'⟩
    exact key t t' ht'.symm
  · rintro _ ⟨t, rfl⟩ ⟨t', ht'⟩
    exact key t' t ht'

/-- Over a single block the part of the twisted point is not the unit. -/
theorem part_twistedPoint_ne_unit (b : Point line gm {j : PUnit.{1} // id j = PUnit.unit.{1}} point)
    (hb : IsBlockPart id PUnit.unit.{1} twistedPoint b) :
    b ≠ ⟨blockCoords id originTuple PUnit.unit.{1}, TrivialisedTorsor.Class.unit gm _⟩ := by
  rintro rfl
  refine twistedPoint_ne_unit (BeilinsonDrinfeldGrassmannian.eq_of_isBlockPart
    (b := fun i => ⟨blockCoords id originTuple i, TrivialisedTorsor.Class.unit gm _⟩)
    (isBlockSeparated_of_subsingleton id _) (fun i => ?_)
    fun i => BeilinsonDrinfeldGrassmannian.isBlockPart_trivial originTuple i)
  cases i
  exact hb

/-- A factorisation isomorphism does not send every point to units. -/
theorem isFactorisation_twisted
    (c : separatedGrassmannian line gm (id : PUnit.{1} → PUnit.{1}) ≅ blockProduct line gm id)
    (hc : IsFactorisation c) :
    (c.hom.app (CommAlgCat.of ℚ ℚ) ⟨twistedPoint, isBlockSeparated_of_subsingleton id _⟩).1
        PUnit.unit.{1} ≠
      ⟨blockCoords id originTuple PUnit.unit.{1}, TrivialisedTorsor.Class.unit gm _⟩ :=
  part_twistedPoint_ne_unit _ (hc _ _ _)

end AffineLine

end AlgebraicGeometry.BeilinsonDrinfeldFactorisationTests

namespace AlgebraicGeometry.BeilinsonDrinfeldFactorisationLineTests

open BeilinsonDrinfeld BeilinsonDrinfeldLineWitness

section Separated

variable {k : CommRingCat.{0}} {X : Over (Spec k)} {I I' J : Type} [Finite J] {φ : J → I}
  {T T' : Over (Spec k)}

/-- Coordinates of two blocks that agree at some point are not separated. -/
theorem not_isBlockSeparated_of_meet (x : T ⟶ power X J) {j j' : J} (hne : φ j ≠ φ j')
    (f : T' ⟶ T) [Nonempty T'.left] (h : f ≫ coord x j = f ≫ coord x j') :
    ¬ IsBlockSeparated φ x := fun hs => by
  obtain ⟨t⟩ : Nonempty T'.left := inferInstance
  have e : f ≫ graph (coord x j) = f ≫ graph (coord x j') := by
    simp [graph, comp_lift, h]
  exact Set.disjoint_left.1 (hs j j' hne) ⟨f.left t, rfl⟩
    ⟨f.left t, (congrArg (fun g : T' ⟶ X ⊗ T => g.left t) e).symm⟩

/-- Merging blocks keeps them separated. -/
theorem isBlockSeparated_coarsen {x : T ⟶ power X J} (h : IsBlockSeparated φ x) (g : I → I') :
    IsBlockSeparated (g ∘ φ) x :=
  fun j j' hne => h j j' fun e => hne (congrArg g e)

end Separated

section Pairs

/-- The points `0` and `1` lie in the open set of pairs of distinct points. -/
theorem isBlockSeparated_zeroOne : IsBlockSeparated id zeroOne := by
  intro b b' hne
  rw [coord_tuple, coord_tuple]
  cases b <;> cases b'
  exacts [absurd rfl hne, disjoint_graph_evalPoint zero_ne_one,
    disjoint_graph_evalPoint one_ne_zero, absurd rfl hne]

/-- The repeated origin is on the diagonal. -/
theorem not_isBlockSeparated_zeroZero :
    ¬ IsBlockSeparated id (tuple fun _ : Bool => evalPoint 0) :=
  not_isBlockSeparated_of_meet _ (j := true) (j' := false) Bool.true_eq_false.mp (𝟙 _) (by simp)

/-- Two different points of the line over the line which meet over the origin are not
separated. -/
theorem not_isBlockSeparated_movingPair :
    coord movingPair true ≠ coord movingPair false ∧ ¬ IsBlockSeparated id movingPair :=
  ⟨coord_movingPair_ne, not_isBlockSeparated_of_meet _ (j := true) (j' := false)
    Bool.true_eq_false.mp (evalPoint 0)
    ((evalPoint_comp_movingPair true).trans (evalPoint_comp_movingPair false).symm)⟩

/-- The blocks `0` and `1` make the pair `0, 1`. -/
theorem joinBlocks_zeroOne :
    joinBlocks id (fun i : Bool => tuple fun _ : {j // id j = i} => evalPoint (cond i 1 0)) =
      zeroOne :=
  power_hom_ext fun b => by cases b <;> simp [joinBlocks]

end Pairs

section Functors

variable {k : CommRingCat.{0}} {X : Over (Spec k)} [IsSeparated X.hom] {G : Over (Spec k)}
  [GrpObj G] {I J : Type} [Finite I] [Finite J] {φ : J → I} {R S : CommAlgCat.{0} k}

omit [Finite I] in
/-- The points over the open set are those whose coordinates lie in it. -/
theorem exists_separatedGrassmannian_iff (a : (grassmannian X G J).obj R) :
    (∃ b : (separatedGrassmannian X G φ).obj R, b.1 = a) ↔ IsBlockSeparated φ a.x :=
  ⟨fun ⟨b, hb⟩ => hb ▸ b.2, fun h => ⟨⟨a, h⟩, rfl⟩⟩

omit [Finite I] in
/-- With one block the restriction is the whole Grassmannian. -/
theorem bijective_separatedGrassmannian_val [Subsingleton I] :
    Function.Bijective fun a : (separatedGrassmannian X G φ).obj R => a.1 :=
  ⟨fun _ _ h => Subtype.ext h,
    fun a => ⟨⟨a, fun _ _ h => absurd (Subsingleton.elim _ _) h⟩, rfl⟩⟩

omit [Finite I] in
/-- No point over the open set has equal coordinates in two blocks. -/
theorem separatedGrassmannian_coord_ne [Nonempty ((algSpec k).rightOp.obj R).unop.left]
    (a : (separatedGrassmannian X G φ).obj R) {j j' : J} (hne : φ j ≠ φ j') :
    coord a.1.x j ≠ coord a.1.x j' :=
  fun h => not_isBlockSeparated_of_meet a.1.x hne (𝟙 _) (by rw [h]) a.2

omit [Finite I] in
/-- The restriction is a subfunctor. -/
theorem separatedGrassmannian_map (f : R ⟶ S) (a : (separatedGrassmannian X G φ).obj R) :
    ((separatedGrassmannian X G φ).map f a).1 = (grassmannian X G J).map f a.1 :=
  rfl

omit [Finite I] in
/-- With one block every family lies in the product. -/
theorem bijective_blockProduct_val [Subsingleton I] :
    Function.Bijective fun b : (blockProduct X G φ).obj R => b.1 :=
  ⟨fun _ _ h => Subtype.ext h,
    fun b => ⟨⟨b, fun _ _ h => absurd (Subsingleton.elim _ _) h⟩, rfl⟩⟩

omit [Finite I] in
/-- In the restricted product the coordinates of two blocks never coincide. -/
theorem blockProduct_coord_ne [Nonempty ((algSpec k).rightOp.obj R).unop.left]
    (b : (blockProduct X G φ).obj R) {j j' : J} (hne : φ j ≠ φ j') :
    coord (b.1 (φ j)).x ⟨j, rfl⟩ ≠ coord (b.1 (φ j')).x ⟨j', rfl⟩ := fun h =>
  not_isBlockSeparated_of_meet (joinBlocks φ fun i => (b.1 i).x) hne (𝟙 _)
    (by simp [joinBlocks, h]) b.2

omit [Finite I] in
/-- Inverse images in the product are taken in each factor. -/
theorem blockProduct_map (f : R ⟶ S) (b : (blockProduct X G φ).obj R) (i : I) :
    ((blockProduct X G φ).map f b).1 i =
      (grassmannian X G {j // φ j = i}).map f (b.1 i) :=
  rfl

end Functors

section Parts

variable {k : CommRingCat.{0}} {X : Over (Spec k)} [IsSeparated X.hom] {G : Over (Spec k)}
  [GrpObj G] {I J : Type} [Finite J] {φ : J → I} {T : Over (Spec k)}

omit [IsSeparated X.hom] in
/-- Inverse image on everything, written as an open subscheme, is injective. -/
theorem pullbackOpen_inclusion_injective {Y : Over (Spec k)} {U V W : Y.left.Opens}
    (hV : V = ⊤) (hW : W ≤ U) (hUW : U ≤ W) :
    Function.Injective fun c : TrivialisedTorsor.Class G (openInclusion U) =>
      c.pullbackOpen (openInclusion V) (V.ι.preimage_mono hW : V.ι ⁻¹ᵁ W ≤ V.ι ⁻¹ᵁ U) := by
  subst hV
  let e : Y ⟶ Over.mk ((⊤ : Y.left.Opens).ι ≫ Y.hom) :=
    Over.homMk (Scheme.topIso Y.left).inv
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ Y.hom) (Scheme.topIso Y.left).inv_hom_id).trans (Category.id_comp _)))
  have he : e ≫ openInclusion ⊤ = 𝟙 Y :=
    Over.OverMorphism.ext (Scheme.topIso Y.left).inv_hom_id
  have hU : U ≤ e.left ⁻¹ᵁ ((⊤ : Y.left.Opens).ι ⁻¹ᵁ W) := fun z hz => by
    show (e ≫ openInclusion ⊤).left z ∈ W
    rw [he]
    exact hUW hz
  intro c d h
  have back (c : TrivialisedTorsor.Class G (openInclusion U)) :
      (c.pullbackOpen (openInclusion ⊤) ((⊤ : Y.left.Opens).ι.preimage_mono hW)).pullbackOpen e
        hU = c :=
    (TrivialisedTorsor.Class.pullbackOpen_pullbackOpen _ _ _ _ _).trans
      ((TrivialisedTorsor.Class.pullbackOpen_congr _ he _).trans
        (TrivialisedTorsor.Class.pullbackOpen_id _ _))
  exact (back c).symm.trans
    ((congrArg (fun t => TrivialisedTorsor.Class.pullbackOpen t e hU) h).trans (back d))

/-- When all coordinates are in one block, the part is the point itself. -/
theorem isBlockPart_iff_of_forall_eq {i : I} (h : ∀ j, φ j = i)
    (hv : Function.Surjective (Subtype.val : {j // φ j = i} → J)) (a : Point X G J T)
    (b : Point X G {j // φ j = i} T) :
    IsBlockPart φ i a b ↔ b = a.repeatCoordinates hv := by
  have hV : offGraphs (a.x ≫ powerMap X (Subtype.val : {j // φ j ≠ i} → J)) = ⊤ :=
    eq_top_iff.2 fun z _ => mem_offGraphs.2 fun j => absurd (h j.1) j.2
  have hrep : (a.repeatCoordinates hv).cls.pullbackOpen
      (openInclusion (offGraphs (a.x ≫ powerMap X (Subtype.val : {j // φ j ≠ i} → J))))
      (Scheme.Hom.preimage_mono _ (offGraphs_le_powerMap Subtype.val a.x)) =
      a.cls.pullbackOpen
        (openInclusion (offGraphs (a.x ≫ powerMap X (Subtype.val : {j // φ j ≠ i} → J))))
        le_rfl :=
    (TrivialisedTorsor.Class.pullbackOpen_pullbackOpen _ _ _ _ _).trans
      (TrivialisedTorsor.Class.pullbackOpen_congr _ (Category.comp_id _) _)
  constructor
  · obtain ⟨x, c⟩ := b
    rintro ⟨hx, hc⟩
    obtain rfl : x = a.x ≫ powerMap X Subtype.val := hx
    exact congrArg (Point.mk _) (pullbackOpen_inclusion_injective hV
      (offGraphs_le_powerMap Subtype.val a.x) (offGraphs_powerMap_le hv a.x)
      (hc.symm.trans hrep.symm))
  · rintro rfl
    exact ⟨rfl, hrep.symm⟩

end Parts

section OneBlock

variable {k : CommRingCat.{0}} {X : Over (Spec k)} [IsSeparated X.hom] {G : Over (Spec k)}
  [GrpObj G] {I J : Type} [Finite I] [Finite J] {φ : J → I}

omit [Finite I] [Finite J] in
/-- With one block every coordinate is in it. -/
theorem surjective_val [Subsingleton I] (i : I) :
    Function.Surjective (Subtype.val : {j // φ j = i} → J) :=
  fun j => ⟨⟨j, Subsingleton.elim _ _⟩, rfl⟩

omit [Finite I] in
/-- Repeating coordinates twice. -/
theorem repeatCoordinates_repeatCoordinates {K L : Type} [Finite K] [Finite L] {f : K → J}
    (hf : Function.Surjective f) {g : L → K} (hg : Function.Surjective g) {T : Over (Spec k)}
    (a : Point X G J T) :
    (a.repeatCoordinates hf).repeatCoordinates hg = a.repeatCoordinates (hf.comp hg) := by
  refine Point.ext_of_pullbackOpen ((Category.assoc _ _ _).trans
    (congrArg (a.x ≫ ·) (powerMap_comp f g))) ?_
  refine (TrivialisedTorsor.Class.pullbackOpen_pullbackOpen _ _ _ _ _).trans
    ((TrivialisedTorsor.Class.pullbackOpen_pullbackOpen _ _ _ _ _).trans ?_)
  exact TrivialisedTorsor.Class.pullbackOpen_congr _ (by simp) _

omit [Finite I] in
/-- Repeating along the identity does nothing. -/
theorem repeatCoordinates_eq_self {f : J → J} (hf : Function.Surjective f) (e : f = id)
    {T : Over (Spec k)} (a : Point X G J T) : a.repeatCoordinates hf = a := by
  subst e
  refine Point.ext_of_pullbackOpen (power_hom_ext fun j => coord_comp_powerMap _ _ _) ?_
  exact (TrivialisedTorsor.Class.pullbackOpen_pullbackOpen _ _ _ _ _).trans
    ((TrivialisedTorsor.Class.pullbackOpen_congr _ (Category.comp_id _) _).trans
      (TrivialisedTorsor.Class.pullbackOpen_id _ _))

omit [Finite I] [Finite J] in
/-- With one block, the block is everything. -/
theorem surjective_toBlock [Unique I] :
    Function.Surjective fun j : J => (⟨j, Subsingleton.elim _ _⟩ : {j // φ j = default}) :=
  fun j => ⟨j.1, rfl⟩

/-- With one block, relabelling the coordinates identifies the two sides. -/
def oneBlockIso [Unique I] : separatedGrassmannian X G φ ≅ blockProduct X G φ :=
  NatIso.ofComponents (fun R => Equiv.toIso
    { toFun := fun a => ⟨fun i => a.1.repeatCoordinates (surjective_val i),
        fun _ _ h => absurd (Subsingleton.elim _ _) h⟩
      invFun := fun b => ⟨(b.1 default).repeatCoordinates surjective_toBlock,
        fun _ _ h => absurd (Subsingleton.elim _ _) h⟩
      left_inv := fun a => Subtype.ext <| by
        dsimp only
        rw [repeatCoordinates_repeatCoordinates]
        exact repeatCoordinates_eq_self _ rfl _
      right_inv := fun b => Subtype.ext <| funext fun i => by
        obtain rfl := Unique.default_eq i
        dsimp only
        rw [repeatCoordinates_repeatCoordinates]
        exact repeatCoordinates_eq_self _ (funext fun j => Subtype.ext rfl) _ })
    fun f => by
      ext a
      exact Subtype.ext (funext fun i => a.1.map_repeatCoordinates (surjective_val i) _)

omit [Finite I] in
/-- Relabelling the coordinates is the factorisation when there is one block. -/
theorem isFactorisation_oneBlockIso [Unique I] :
    IsFactorisation (oneBlockIso : separatedGrassmannian X G φ ≅ blockProduct X G φ) :=
  fun _ a i => (isBlockPart_iff_of_forall_eq (fun _ => Subsingleton.elim _ _) (surjective_val i)
    a.1 _).2 rfl

omit [Finite I] in
/-- When all coordinates are in one block, the factorisation relabels them. -/
theorem isFactorisation_hom_of_forall_eq {c : separatedGrassmannian X G φ ≅ blockProduct X G φ}
    (hc : IsFactorisation c) {i : I} (h : ∀ j, φ j = i)
    (hv : Function.Surjective (Subtype.val : {j // φ j = i} → J)) (R : CommAlgCat.{0} k)
    (a : (separatedGrassmannian X G φ).obj R) :
    (c.hom.app R a).1 i = a.1.repeatCoordinates hv :=
  (isBlockPart_iff_of_forall_eq h hv a.1 _).1 (hc R a i)

end OneBlock

section Examples

/-- The unit points over `0` and `1` form a point of the product. -/
theorem exists_blockProduct_zeroOne :
    ∃ b : (blockProduct line mult (id : Bool → Bool)).obj (CommAlgCat.of ℚ ℚ),
      ∀ i, b.1 i = ⟨blockCoords id zeroOne i, TrivialisedTorsor.Class.unit mult _⟩ :=
  ⟨⟨fun _ => ⟨_, TrivialisedTorsor.Class.unit mult _⟩,
    (BeilinsonDrinfeldGrassmannian.joinBlocks_blockCoords id zeroOne).symm ▸ isBlockSeparated_zeroOne⟩, fun _ => rfl⟩

/-- The unit point over `0, 1` lies over the open set. -/
theorem exists_separatedGrassmannian_zeroOne :
    ∃ a : (separatedGrassmannian line mult (id : Bool → Bool)).obj (CommAlgCat.of ℚ ℚ),
      a.1 = ⟨zeroOne, TrivialisedTorsor.Class.unit mult _⟩ :=
  ⟨⟨⟨zeroOne, TrivialisedTorsor.Class.unit mult _⟩, isBlockSeparated_zeroOne⟩, rfl⟩

/-- The torsor twisted by the inverse coordinate is not the part of the one twisted by the
coordinate. -/
theorem not_isBlockPart_flip
    (hv : Function.Surjective (Subtype.val : {j : PUnit // id j = PUnit.unit} → PUnit)) :
    ¬ IsBlockPart id PUnit.unit twistedOrigin ((flipPoint twistedOrigin).repeatCoordinates hv) :=
  fun h => by
    have h1 := (isBlockPart_iff_of_forall_eq (φ := (id : PUnit → PUnit)) (fun _ => rfl) hv _ _).1 h
    have h2 := congrArg (Point.repeatCoordinates (show Function.Surjective fun j : PUnit =>
      (⟨j, rfl⟩ : {j : PUnit // id j = PUnit.unit}) from fun j => ⟨j.1, Subtype.ext rfl⟩)) h1
    rw [repeatCoordinates_repeatCoordinates, repeatCoordinates_repeatCoordinates,
      repeatCoordinates_eq_self _ rfl, repeatCoordinates_eq_self _ rfl] at h2
    exact flipPoint_twistedOrigin_ne h2

/-- Prescribed parts near `0` and `1`: the twisted torsor and the unit come from a point which is
not a unit. -/
theorem exists_point_with_twisted_part :
    ∃ a : Point line mult Bool point, IsBlockSeparated id a.x ∧
      IsBlockPart id false a
        (twistedOrigin.repeatCoordinates
          (show Function.Surjective fun _ : {j // id j = false} => PUnit.unit from
            fun _ => ⟨⟨false, rfl⟩, rfl⟩)) ∧
      IsBlockPart id true a
        ⟨blockCoords id zeroOne true, TrivialisedTorsor.Class.unit mult _⟩ := by
  let b : ∀ i : Bool, Point line mult {j // id j = i} point := fun i => match i with
    | false => twistedOrigin.repeatCoordinates
        (show Function.Surjective fun _ : {j // id j = false} => PUnit.unit from
          fun _ => ⟨⟨false, rfl⟩, rfl⟩)
    | true => ⟨blockCoords id zeroOne true, TrivialisedTorsor.Class.unit mult _⟩
  have hb : joinBlocks id (fun i => (b i).x) = zeroOne := power_hom_ext fun j => by
    cases j <;>
      simp only [joinBlocks, coord_tuple, b, Point.repeatCoordinates, twistedOrigin, blockCoords,
        coord_comp_powerMap, id_eq, cond]
  obtain ⟨a, hs, ha⟩ := BeilinsonDrinfeldGrassmannian.exists_forall_isBlockPart b
    (hb.symm ▸ isBlockSeparated_zeroOne)
  exact ⟨a, hs, ha false, ha true⟩

/-- The factorisation sends units to units. -/
theorem isFactorisation_unit_pair
    {c : separatedGrassmannian line mult (id : Bool → Bool) ≅ blockProduct line mult id}
    (hc : IsFactorisation c) (i : Bool) :
    (c.hom.app (CommAlgCat.of ℚ ℚ)
        ⟨⟨zeroOne, TrivialisedTorsor.Class.unit mult _⟩, isBlockSeparated_zeroOne⟩).1 i =
      ⟨blockCoords id zeroOne i, TrivialisedTorsor.Class.unit mult _⟩ :=
  BeilinsonDrinfeldGrassmannian.isFactorisation_unit line mult hc (CommAlgCat.of ℚ ℚ) zeroOne
    isBlockSeparated_zeroOne i

/-- Inversion in the one factor of a product with one block. -/
def flipProduct :
    blockProduct line mult (id : PUnit → PUnit) ≅ blockProduct line mult (id : PUnit → PUnit) :=
  NatIso.ofComponents (fun R => Equiv.toIso
    { toFun := fun b => ⟨fun i => flipPoint (b.1 i), b.2⟩
      invFun := fun b => ⟨fun i => flipPoint (b.1 i), b.2⟩
      left_inv := fun b => Subtype.ext (funext fun i => flipPoint_flipPoint (b.1 i))
      right_inv := fun b => Subtype.ext (funext fun i => flipPoint_flipPoint (b.1 i)) })
    fun f => by
      ext b
      exact Subtype.ext (funext fun i => (map_flipPoint _ (b.1 i)).symm)

/-- Composed with inversion, the factorisation keeps all coordinates but is no longer one. -/
theorem not_isFactorisation_flip :
    ¬ IsFactorisation (oneBlockIso ≪≫ flipProduct :
      separatedGrassmannian line mult (id : PUnit → PUnit) ≅ blockProduct line mult id) :=
  fun hc => not_isBlockPart_flip (surjective_val PUnit.unit) <|
    (repeatCoordinates_flipPoint (surjective_val (φ := (id : PUnit → PUnit)) PUnit.unit)
      twistedOrigin).symm ▸ hc (CommAlgCat.of ℚ ℚ)
        ⟨twistedOrigin, fun _ _ h => absurd (Subsingleton.elim _ _) h⟩ PUnit.unit

end Examples

section SmallExamples

/-- Coinciding coordinates in one block are separated. -/
theorem isBlockSeparated_origins_oneBlock :
    IsBlockSeparated (fun _ : Bool => PUnit.unit.{1}) (tuple fun _ : Bool => evalPoint 0) :=
  fun _ _ h => absurd rfl h

/-- Two points in one block are cut out and put together unchanged. -/
theorem joinBlocks_blockCoords_zeroOne :
    joinBlocks (fun _ : Bool => PUnit.unit.{1})
      (blockCoords (fun _ : Bool => PUnit.unit.{1}) zeroOne) = zeroOne :=
  BeilinsonDrinfeldGrassmannian.joinBlocks_blockCoords _ _

/-- For `X = Spec ℚ` a single block of two coordinates still has points over it. -/
theorem nonempty_separatedGrassmannian_point :
    Nonempty ((separatedGrassmannian point mult (fun _ : Bool => PUnit.unit.{1})).obj
      (CommAlgCat.of ℚ ℚ)) :=
  ⟨⟨⟨tuple fun _ => 𝟙 point, TrivialisedTorsor.Class.unit mult _⟩,
    fun _ _ h => absurd rfl h⟩⟩

/-- For `X = Spec ℚ` two blocks always meet, so the product over the open set is empty. -/
theorem isEmpty_blockProduct_point :
    IsEmpty ((blockProduct point mult (id : Bool → Bool)).obj (CommAlgCat.of ℚ ℚ)) :=
  ⟨fun b => not_isBlockSeparated_of_meet (T := point) (T' := point)
    (joinBlocks id fun i => (b.1 i).x) (j := true) (j' := false) Bool.true_eq_false.mp (𝟙 _)
    (Subsingleton.elim _ _) b.2⟩

/-- For `X = Spec ℚ` nothing lies over the set of separated pairs. -/
theorem isEmpty_separatedGrassmannian_point :
    IsEmpty ((separatedGrassmannian point mult (id : Bool → Bool)).obj (CommAlgCat.of ℚ ℚ)) :=
  ⟨fun a => not_isBlockSeparated_of_meet (T := point) (T' := point) a.1.x (j := true)
    (j' := false) Bool.true_eq_false.mp (𝟙 _) (Subsingleton.elim _ _) a.2⟩

/-- A factorisation does not invert the trivialisation. -/
theorem isFactorisation_ne_flip
    (c : separatedGrassmannian line mult (id : PUnit.{1} → PUnit.{1}) ≅
      blockProduct line mult (id : PUnit.{1} → PUnit.{1}))
    (hc : IsFactorisation c) (hs : IsBlockSeparated id twistedOrigin.x)
    (hv : Function.Surjective (Subtype.val : {j : PUnit // id j = PUnit.unit} → PUnit)) :
    (c.hom.app (CommAlgCat.of ℚ ℚ) ⟨twistedOrigin, hs⟩).1 PUnit.unit ≠
      (flipPoint twistedOrigin).repeatCoordinates hv :=
  fun e => not_isBlockPart_flip hv (e ▸ hc (CommAlgCat.of ℚ ℚ) ⟨twistedOrigin, hs⟩ PUnit.unit)

end SmallExamples

end AlgebraicGeometry.BeilinsonDrinfeldFactorisationLineTests

end
