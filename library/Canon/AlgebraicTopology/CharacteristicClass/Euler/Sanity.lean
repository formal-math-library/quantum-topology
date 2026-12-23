import Canon.AlgebraicTopology.CharacteristicClass.Euler
import Canon.Lemmas.RelativeCohomology.LineBundle
import Canon.Models.FurtherNotions.CylinderCup
import Canon.Models.FurtherNotions.SingularWithCup
import Mathlib.Topology.VectorBundle.Constructions

/-!
# Tests for the Thom pair of a bundle and for ordinary cohomology with cup products

* `Bundle.nonzeroVectors`: the deleted total space is the complement of the zero section; it
  is empty when the fibres are zero, is carried into itself by the nonzero scalars, is
  `B × (F ∖ {0})` in the trivial bundle and is open in the total space of a vector bundle; its
  projection is onto the base when no fibre is zero.
* `Bundle.nonzeroVectorsFiber`: the nonzero vectors of one fibre; these sets are pairwise
  disjoint and cover the deleted total space.
* `Bundle.thomPair`: the pair of the total space and the deleted total space; the zero section
  misses its subspace, which is open for a vector bundle, and for the real line over a point it
  is the line without its origin.
* `Bundle.fiberPair` and `Bundle.fiberPairIncl`: the pair of a fibre and its nonzero vectors,
  and its inclusion into the Thom pair, the only map of pairs over the inclusion of the fibre.
* `OrdinaryCohomologyWithCup`: singular cohomology with the product of cochains, which does not
  vanish on the cylinder over the circle; the coefficients form a commutative ring, so that `ℚ/ℤ`
  has no such theory; the product with the fundamental class of an interval is an isomorphism.
-/

namespace Bundle

universe u

open CategoryTheory Set Topology

/-! ### The deleted total space -/

section NonzeroVectors

variable {B : Type u} (F : Type u) (E : B → Type u) [∀ b, Zero (E b)]

/-- The zero vector of a fibre does not lie in the deleted total space. -/
theorem zeroSection_notMem_nonzeroVectors (b : B) :
    zeroSection F E b ∉ nonzeroVectors F E := fun h => h rfl

/-- The complement of the deleted total space is the image of the zero section. -/
theorem compl_nonzeroVectors : (nonzeroVectors F E)ᶜ = range (zeroSection F E) := by
  ext ⟨b, v⟩
  constructor
  · intro h
    have hv : v = 0 := not_not.1 h
    exact ⟨b, by rw [hv]; rfl⟩
  · rintro ⟨b', h⟩
    rw [← h]
    exact fun h' => zeroSection_notMem_nonzeroVectors F E b' h'

/-- A bundle whose fibres are zero has an empty deleted total space. -/
theorem nonzeroVectors_eq_empty [∀ b, Subsingleton (E b)] : nonzeroVectors F E = ∅ :=
  eq_empty_of_forall_notMem fun _ h => h (Subsingleton.elim _ _)

/-- The projection of the deleted total space, the restriction of the bundle projection, reaches
exactly the points of the base whose fibre is not zero. -/
theorem proj_image_nonzeroVectors :
    TotalSpace.proj '' nonzeroVectors F E = {b | ∃ v : E b, v ≠ 0} := by
  ext b
  constructor
  · rintro ⟨⟨b', v⟩, hv, rfl⟩
    exact ⟨v, hv⟩
  · rintro ⟨v, hv⟩
    exact ⟨⟨b, v⟩, hv, rfl⟩

/-- When no fibre is zero the projection of the deleted total space is onto the base. -/
theorem surjOn_proj_nonzeroVectors [∀ b, Nontrivial (E b)] :
    SurjOn TotalSpace.proj (nonzeroVectors F E) univ := fun b _ => by
  rw [proj_image_nonzeroVectors]
  exact exists_ne (0 : E b)

end NonzeroVectors

/-- A nonzero scalar multiple of a vector of the deleted total space lies in the deleted total
space. -/
theorem smul_mem_nonzeroVectors {𝕜 : Type*} [DivisionRing 𝕜] {B : Type u} (F : Type u)
    (E : B → Type u) [∀ b, AddCommGroup (E b)] [∀ b, Module 𝕜 (E b)] {c : 𝕜} (hc : c ≠ 0)
    {b : B} {v : E b} (hv : (⟨b, v⟩ : TotalSpace F E) ∈ nonzeroVectors F E) :
    (⟨b, c • v⟩ : TotalSpace F E) ∈ nonzeroVectors F E := fun h =>
  hv ((smul_eq_zero.1 h).resolve_left hc)

/-- In the trivial bundle `B × F` the deleted total space is `B × (F ∖ {0})`. -/
theorem nonzeroVectors_trivial (B : Type u) (F : Type u) [Zero F] :
    nonzeroVectors F (Trivial B F) = TotalSpace.toProd B F ⁻¹' univ ×ˢ ({0} : Set F)ᶜ := by
  ext ⟨b, v⟩
  constructor
  · intro h
    exact ⟨mem_univ _, h⟩
  · rintro ⟨-, h⟩
    exact h

/-- In the trivial line bundle over the real line the vectors `1` and `-1` over `0` lie in the
deleted total space and the zero vector over `0` does not. -/
theorem mk_mem_nonzeroVectors_real :
    (⟨0, 1⟩ : TotalSpace ℝ (Trivial ℝ ℝ)) ∈ nonzeroVectors ℝ (Trivial ℝ ℝ) ∧
      (⟨0, -1⟩ : TotalSpace ℝ (Trivial ℝ ℝ)) ∈ nonzeroVectors ℝ (Trivial ℝ ℝ) ∧
      (⟨0, 0⟩ : TotalSpace ℝ (Trivial ℝ ℝ)) ∉ nonzeroVectors ℝ (Trivial ℝ ℝ) :=
  ⟨one_ne_zero, neg_ne_zero.2 one_ne_zero, fun h => h rfl⟩

/-- The deleted total space of a vector bundle is open in the total space. -/
theorem isOpen_nonzeroVectors (𝕜 : Type*) [NontriviallyNormedField 𝕜] {B : Type u} (F : Type u)
    (E : B → Type u) [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommGroup (E b)] [∀ b, Module 𝕜 (E b)]
    [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle 𝕜 F E] :
    IsOpen (nonzeroVectors F E) := by
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  have hxs : x ∈ (trivializationAt F E x.proj).source :=
    FiberBundle.mem_trivializationAt_proj_source
  have hz : ∀ y ∈ (trivializationAt F E x.proj).source,
      (trivializationAt F E x.proj y).2 = 0 ↔ y.2 = 0 := fun y hy => by
    rw [← (trivializationAt F E x.proj).continuousLinearEquivAt_apply' (R := 𝕜) y hy]
    exact ContinuousLinearEquiv.map_eq_zero_iff _
  have ho : IsOpen ((trivializationAt F E x.proj).source ∩
      trivializationAt F E x.proj ⁻¹' univ ×ˢ ({0} : Set F)ᶜ) :=
    (trivializationAt F E x.proj).continuousOn.isOpen_inter_preimage
      (trivializationAt F E x.proj).open_source (isOpen_univ.prod isOpen_compl_singleton)
  refine Filter.mem_of_superset (ho.mem_nhds ⟨hxs, mem_univ _, fun h => hx ((hz x hxs).1 h)⟩) ?_
  rintro y ⟨hy, -, hy2⟩ h0
  exact hy2 ((hz y hy).2 h0)

/-! ### The nonzero vectors of a fibre -/

section NonzeroVectorsFiber

variable {B : Type u} (F : Type u) (E : B → Type u) [∀ b, Zero (E b)]

/-- The nonzero vectors of the fibre over `b` are the images of the nonzero elements of that
fibre. -/
theorem nonzeroVectorsFiber_eq_image (b : B) :
    nonzeroVectorsFiber F E b = TotalSpace.mk b '' ({0} : Set (E b))ᶜ := by
  ext x
  constructor
  · rintro ⟨rfl, hx⟩
    exact ⟨x.2, hx, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨rfl, hv⟩

/-- The deleted total space is the union of the sets of nonzero vectors of the fibres. -/
theorem iUnion_nonzeroVectorsFiber : ⋃ b, nonzeroVectorsFiber F E b = nonzeroVectors F E := by
  ext x
  constructor
  · rintro ⟨_, ⟨b, rfl⟩, hx⟩
    exact hx.2
  · intro hx
    exact mem_iUnion.2 ⟨x.proj, rfl, hx⟩

/-- The nonzero vectors of two different fibres are disjoint. -/
theorem disjoint_nonzeroVectorsFiber {b b' : B} (h : b ≠ b') :
    Disjoint (nonzeroVectorsFiber F E b) (nonzeroVectorsFiber F E b') :=
  disjoint_left.2 fun _ hx hx' => h (hx.1.symm.trans hx'.1)

/-- The zero vector of the fibre over `b` is not one of its nonzero vectors. -/
theorem zeroSection_notMem_nonzeroVectorsFiber (b : B) :
    zeroSection F E b ∉ nonzeroVectorsFiber F E b := fun h =>
  zeroSection_notMem_nonzeroVectors F E b h.2

end NonzeroVectorsFiber

/-- In the trivial line bundle over the real line the vector `1` over `0` is a nonzero vector of
the fibre over `0` and not of the fibre over `1`. -/
theorem mk_mem_nonzeroVectorsFiber_real :
    (⟨0, 1⟩ : TotalSpace ℝ (Trivial ℝ ℝ)) ∈ nonzeroVectorsFiber ℝ (Trivial ℝ ℝ) 0 ∧
      (⟨0, 1⟩ : TotalSpace ℝ (Trivial ℝ ℝ)) ∉ nonzeroVectorsFiber ℝ (Trivial ℝ ℝ) 1 :=
  ⟨⟨rfl, one_ne_zero⟩, fun h => zero_ne_one (α := ℝ) h.1⟩

/-! ### The Thom pair -/

section ThomPair

variable {B : Type u} (F : Type u) (E : B → Type u) [∀ b, Zero (E b)]
  [TopologicalSpace (TotalSpace F E)]

/-- The subspace of the Thom pair is the deleted total space: the image of its inclusion into
the total space is the set of vectors that are not zero. -/
theorem range_thomPair_map : range (thomPair F E).map = nonzeroVectors F E :=
  Subtype.range_coe

/-- A vector lies in the subspace of the Thom pair exactly when it lies in the deleted total
space. -/
theorem mem_range_thomPair_map_iff (x : TotalSpace F E) :
    x ∈ range (thomPair F E).map ↔ x ∈ nonzeroVectors F E :=
  ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun h => ⟨⟨x, h⟩, rfl⟩⟩

/-- The zero section misses the subspace of the Thom pair. -/
theorem zeroSection_notMem_range_thomPair_map (b : B) :
    zeroSection F E b ∉ range (thomPair F E).map := fun h =>
  zeroSection_notMem_nonzeroVectors F E b ((mem_range_thomPair_map_iff F E _).1 h)

/-- The space of the Thom pair is covered by the zero section and the subspace of the pair. -/
theorem range_zeroSection_union_range_thomPair_map :
    range (zeroSection F E) ∪ range (thomPair F E).map = univ := by
  refine eq_univ_of_forall fun x => ?_
  by_cases hx : x ∈ nonzeroVectors F E
  · exact Or.inr ((mem_range_thomPair_map_iff F E x).2 hx)
  · refine Or.inl ?_
    rw [← compl_nonzeroVectors]
    exact hx

end ThomPair

/-- For a vector bundle the subspace of the Thom pair is open in the total space. -/
theorem isOpenEmbedding_thomPair_map (𝕜 : Type*) [NontriviallyNormedField 𝕜] {B : Type u}
    (F : Type u) (E : B → Type u) [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommGroup (E b)] [∀ b, Module 𝕜 (E b)]
    [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle 𝕜 F E] :
    IsOpenEmbedding (thomPair F E).map :=
  (isOpen_nonzeroVectors 𝕜 F E).isOpenEmbedding_subtypeVal

/-- In the trivial bundle `B × F` the subspace of the Thom pair is `B × (F ∖ {0})`: there is a
homeomorphism between them that keeps the point of the base and the vector. -/
theorem exists_homeomorph_thomPair_trivial (B : Type u) (F : Type u) [TopologicalSpace B]
    [TopologicalSpace F] [Zero F] :
    ∃ h : (thomPair F (Trivial B F)).snd ≃ₜ B × ↥(({0} : Set F)ᶜ),
      ∀ x, (h x).1 = ((thomPair F (Trivial B F)).map x).proj ∧
        ((h x).2 : F) = ((thomPair F (Trivial B F)).map x).2 := by
  refine ⟨((Trivial.homeomorphProd B F).subtype (p := fun x => x ∈ nonzeroVectors F (Trivial B F))
      (q := fun p => p ∈ (univ : Set B) ×ˢ ({0} : Set F)ᶜ)
      fun x => ⟨fun h => ⟨mem_univ _, h⟩, fun h => h.2⟩).trans
    ((Homeomorph.Set.prod univ ({0} : Set F)ᶜ).trans
      ((Homeomorph.Set.univ B).prodCongr (Homeomorph.refl _))), fun x => ⟨rfl, rfl⟩⟩

/-- In the trivial line bundle over the real line the vector `1` over `0` lies in the subspace
of the Thom pair and the zero vector over `0` does not. -/
theorem mk_mem_range_thomPair_map_real :
    (⟨0, 1⟩ : TotalSpace ℝ (Trivial ℝ ℝ)) ∈ range (thomPair ℝ (Trivial ℝ ℝ)).map ∧
      (⟨0, 0⟩ : TotalSpace ℝ (Trivial ℝ ℝ)) ∉ range (thomPair ℝ (Trivial ℝ ℝ)).map :=
  ⟨(mem_range_thomPair_map_iff ℝ (Trivial ℝ ℝ) _).2 mk_mem_nonzeroVectors_real.1,
    fun h => mk_mem_nonzeroVectors_real.2.2 ((mem_range_thomPair_map_iff ℝ (Trivial ℝ ℝ) _).1 h)⟩

/-! ### The pair of a fibre and its inclusion into the Thom pair -/

section FiberPair

variable {B : Type u} (F : Type u) (E : B → Type u) [∀ b, Zero (E b)]
  [TopologicalSpace (TotalSpace F E)] (b : B)

/-- The space of the fibre pair over `b` is the fibre over `b`: seen in the total space through
the inclusion of the fibre pair into the Thom pair, its points project to `b`. -/
theorem proj_fiberPairIncl_fst (x : (fiberPair F E b).fst) :
    (TopPair.Hom.fst (fiberPairIncl F E b) x).proj = b :=
  x.2

/-- Seen in the total space, the subspace of the fibre pair over `b` is the set of nonzero
vectors of the fibre over `b`. -/
theorem image_range_fiberPair_map :
    Subtype.val '' range (fiberPair F E b).map = nonzeroVectorsFiber F E b := by
  ext x
  constructor
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨((fiberPair F E b).map y).2, (mem_range_thomPair_map_iff F E _).1 y.2⟩
  · rintro ⟨hx, hx'⟩
    exact ⟨⟨x, hx⟩, ⟨⟨⟨x, hx⟩, (mem_range_thomPair_map_iff F E x).2 hx'⟩, rfl⟩, rfl⟩

/-- The zero vector of the fibre over `b` is not in the subspace of the fibre pair. -/
theorem zeroSection_notMem_range_fiberPair_map :
    (⟨zeroSection F E b, rfl⟩ : (fiberPair F E b).fst) ∉ range (fiberPair F E b).map := by
  rintro ⟨y, hy⟩
  have h : ((fiberPair F E b).map y).1 ∈ nonzeroVectors F E :=
    (mem_range_thomPair_map_iff F E _).1 y.2
  have e : ((fiberPair F E b).map y).1 = zeroSection F E b := congrArg Subtype.val hy
  rw [e] at h
  exact zeroSection_notMem_nonzeroVectors F E b h

/-- On the fibre, the inclusion of the fibre pair into the Thom pair is the inclusion of the
fibre into the total space. -/
theorem fiberPairIncl_fst_apply (x : (fiberPair F E b).fst) :
    TopPair.Hom.fst (fiberPairIncl F E b) x = x.1 :=
  rfl

/-- On the subspaces, the inclusion of the fibre pair into the Thom pair sends a nonzero vector
of the fibre to the same vector of the total space. -/
theorem thomPair_map_fiberPairIncl_snd (y : (fiberPair F E b).snd) :
    (thomPair F E).map (TopPair.Hom.snd (fiberPairIncl F E b) y) =
      ((fiberPair F E b).map y).1 :=
  rfl

/-- The image of the inclusion of the fibre pair over `b` into the Thom pair is the fibre over
`b`. -/
theorem range_fiberPairIncl_fst :
    range (TopPair.Hom.fst (fiberPairIncl F E b)) = TotalSpace.proj ⁻¹' {b} :=
  Subtype.range_coe

/-- The inclusion of the fibre pair into the Thom pair is injective. -/
theorem injective_fiberPairIncl_fst :
    Function.Injective (TopPair.Hom.fst (fiberPairIncl F E b)) :=
  Subtype.val_injective

/-- The inclusion of the fibre pair is an embedding of the fibre into the total space. -/
theorem isEmbedding_fiberPairIncl_fst :
    IsEmbedding (TopPair.Hom.fst (fiberPairIncl F E b)) :=
  IsEmbedding.subtypeVal

/-- On the subspaces, the inclusion of the fibre pair reaches exactly the nonzero vectors of the
fibre over `b`. -/
theorem range_thomPair_map_comp_fiberPairIncl_snd :
    range (fun y : (fiberPair F E b).snd =>
      (thomPair F E).map (TopPair.Hom.snd (fiberPairIncl F E b) y)) =
      nonzeroVectorsFiber F E b := by
  rw [← image_range_fiberPair_map F E b]
  exact (range_comp Subtype.val (fiberPair F E b).map).trans rfl

/-- A point of the fibre pair lies in its subspace exactly when its image under the inclusion
lies in the subspace of the Thom pair. -/
theorem preimage_range_thomPair_map :
    TopPair.Hom.fst (fiberPairIncl F E b) ⁻¹' range (thomPair F E).map =
      range (fiberPair F E b).map := by
  ext x
  constructor
  · intro hx
    exact ⟨⟨x, hx⟩, rfl⟩
  · rintro ⟨y, rfl⟩
    exact y.2

/-- The inclusion of the fibre pair is the only map of pairs that is the inclusion on the fibre. -/
theorem eq_fiberPairIncl (f : fiberPair F E b ⟶ thomPair F E)
    (h : ∀ x, TopPair.Hom.fst f x = x.1) : f = fiberPairIncl F E b := by
  refine MorphismProperty.Arrow.Hom.ext ?_ (TopCat.hom_ext (ContinuousMap.ext h))
  refine TopCat.hom_ext (ContinuousMap.ext fun y => Subtype.ext ?_)
  exact (ConcreteCategory.congr_hom (TopPair.Hom.w f) y).trans (h _)

end FiberPair

/-- In the trivial line bundle over the real line the inclusion of the pair of the fibre over `0`
reaches the vectors `1` and `0` over `0` and no vector over `1`. -/
theorem mk_mem_range_fiberPairIncl_fst_real :
    (⟨0, 1⟩ : TotalSpace ℝ (Trivial ℝ ℝ)) ∈
        range (TopPair.Hom.fst (fiberPairIncl ℝ (Trivial ℝ ℝ) 0)) ∧
      (⟨0, 0⟩ : TotalSpace ℝ (Trivial ℝ ℝ)) ∈
        range (TopPair.Hom.fst (fiberPairIncl ℝ (Trivial ℝ ℝ) 0)) ∧
      (⟨1, 1⟩ : TotalSpace ℝ (Trivial ℝ ℝ)) ∉
        range (TopPair.Hom.fst (fiberPairIncl ℝ (Trivial ℝ ℝ) 0)) := by
  rw [range_fiberPairIncl_fst]
  exact ⟨rfl, rfl, fun h => one_ne_zero (α := ℝ) h⟩

/-- The deleted total space is the deleted space used by the Thom isomorphism of singular
cohomology (`Bundle.IsModTwoThomMap`). -/
theorem nonzeroVectors_eq_deletedSpace {B : Type u} (F : Type u) (E : B → Type u)
    [∀ b, Zero (E b)] : nonzeroVectors F E = deletedSpace F E :=
  rfl

/-- The inclusion of the pair of a fibre lies over the inclusion of the fibre used there. -/
theorem range_fiberInclusion_eq_range_fiberPairIncl_fst {B : Type u} (F : Type u) (E : B → Type u)
    [∀ b, Zero (E b)] [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [TopologicalSpace B] [TopologicalSpace F] [FiberBundle F E] (b : B) :
    range (fiberInclusion F E b) = range (TopPair.Hom.fst (fiberPairIncl F E b)) := by
  rw [range_fiberPairIncl_fst]
  ext x
  exact ⟨fun ⟨v, hv⟩ => hv ▸ rfl, fun hx => by obtain ⟨c, v⟩ := x; cases hx; exact ⟨v, rfl⟩⟩

end Bundle

/-! ### Ordinary cohomology with cup products -/

namespace OrdinaryCohomologyWithCup

universe u

open CategoryTheory Opposite TopPair

/-- **Example.**  For every commutative ring `R` singular cohomology with coefficients in `R` is a
theory, with the product whose value on a simplex is the product of the values on its front face
and on its back face. -/
theorem relCup_singular (R : Type u) [CommRing R] (P : TopPair.{u}) (p q : ℕ)
    (h : Int.ofNat p + Int.ofNat q = Int.ofNat (p + q))
    (x : (incl.op ⋙ (SingularCup.ordinaryWithCup R).A (Int.ofNat p)).obj (op P.fst))
    (y : ((SingularCup.ordinaryWithCup R).A (Int.ofNat q)).obj (op P)) :
    SingularCup.pairEquiv R P (p + q) ((SingularCup.ordinaryWithCup R).relCup P h x y) =
      SingularCup.cupRel R P.fst (SingularCup.absSet P.fst) (Set.range P.map) p q
        (SingularCup.absEquiv R P.fst p x) (SingularCup.pairEquiv R P q y) :=
  SingularCup.ordinaryWithCup_relCup R P p q h x y

/-- In some theory a class of degree one of a space and a relative class of degree one have a
product that is not zero: on the cylinder over the circle, relative to its ends. -/
theorem exists_relCup_ne_zero (R : Type) [CommRing R] [Nontrivial R] :
    ∃ (T : OrdinaryCohomologyWithCup.{0} R) (P : TopPair.{0})
      (x : (incl.op ⋙ T.A 1).obj (op P.fst)) (y : (T.A (0 + 1)).obj (op P)),
      T.relCup P (rfl : (1 : ℤ) + (0 + 1) = 1 + (0 + 1)) x y ≠ 0 := by
  obtain ⟨x, y, h⟩ := SingularCup.exists_ordinaryWithCup_relCup_ne_zero R
  exact ⟨SingularCup.ordinaryWithCup R, CupNonzero.P (TopCat.of Circle), x, y, h⟩

/-- The coefficient group of an ordinary theory with cup products is the additive group of a
commutative ring. -/
theorem exists_commRing {M : Type u} [i : AddCommGroup M] (T : OrdinaryCohomologyWithCup.{u} M) :
    ∃ r : CommRing M, r.toAddCommGroup = i := by
  let P : TopCat.{u} := TopCat.of PUnit.{u + 1}
  let e := T.coeffEquiv
  let m : M → M → M := fun a b => e (T.mul P (add_zero 0) (e.symm a) (e.symm b))
  refine ⟨{ i with
    mul := m
    one := e (T.one P)
    mul_assoc := fun a b c => by
      change e (T.mul P _ (e.symm (e (T.mul P _ (e.symm a) (e.symm b)))) (e.symm c)) =
        e (T.mul P _ (e.symm a) (e.symm (e (T.mul P _ (e.symm b) (e.symm c)))))
      rw [e.symm_apply_apply, e.symm_apply_apply]
      exact congrArg e (T.mul_assoc P _ _ _ _ _ _ _)
    one_mul := fun a => by
      change e (T.mul P _ (e.symm (e (T.one P))) (e.symm a)) = a
      rw [e.symm_apply_apply, T.one_mul, e.apply_symm_apply]
    mul_one := fun a => by
      change e (T.mul P _ (e.symm a) (e.symm (e (T.one P)))) = a
      rw [e.symm_apply_apply, T.mul_one, e.apply_symm_apply]
    left_distrib := fun a b c => by
      change e (T.mul P _ (e.symm a) (e.symm (b + c))) =
        e (T.mul P _ (e.symm a) (e.symm b)) + e (T.mul P _ (e.symm a) (e.symm c))
      rw [map_add, map_add, map_add]
    right_distrib := fun a b c => by
      change e (T.mul P _ (e.symm (a + b)) (e.symm c)) =
        e (T.mul P _ (e.symm a) (e.symm c)) + e (T.mul P _ (e.symm b) (e.symm c))
      rw [map_add, map_add, AddMonoidHom.add_apply, map_add]
    zero_mul := fun a => by
      change e (T.mul P _ (e.symm 0) (e.symm a)) = 0
      rw [map_zero, map_zero, AddMonoidHom.zero_apply, map_zero]
    mul_zero := fun a => by
      change e (T.mul P _ (e.symm a) (e.symm 0)) = 0
      rw [map_zero, map_zero, map_zero]
    mul_comm := fun a b => by
      change e (T.mul P _ (e.symm a) (e.symm b)) = e (T.mul P _ (e.symm b) (e.symm a))
      rw [T.mul_comm P _ (add_zero 0)]
      simp }, rfl⟩

/-- A multiple that kills the unit of a point kills all groups. -/
theorem nsmul_eq_zero_of_nsmul_one {M : Type u} [AddCommGroup M]
    (T : OrdinaryCohomologyWithCup.{u} M) (k : ℕ)
    (hk : k • T.one (TopCat.of PUnit.{u + 1}) = 0) (P : TopPair.{u}) (n : ℤ)
    (y : (T.A n).obj (op P)) : k • y = 0 := by
  have h₁ : k • T.one P.fst = 0 := by
    rw [← T.map_one (TopCat.ofHom ⟨fun _ => PUnit.unit, continuous_const⟩ :
      P.fst ⟶ TopCat.of PUnit.{u + 1}), ← map_nsmul, hk, map_zero]
  rw [← T.one_relCup P (zero_add n) y, ← AddMonoidHom.nsmul_apply, ← map_nsmul, h₁, map_zero,
    AddMonoidHom.zero_apply]

/-- A multiple that kills the coefficients kills all groups. -/
theorem nsmul_eq_zero {M : Type u} [AddCommGroup M] (T : OrdinaryCohomologyWithCup.{u} M) (k : ℕ)
    (hk : ∀ m : M, k • m = 0) (P : TopPair.{u}) (n : ℤ) (y : (T.A n).obj (op P)) : k • y = 0 :=
  nsmul_eq_zero_of_nsmul_one T k
    (T.coeffEquiv.injective (by rw [map_nsmul, hk, map_zero])) P n y

/-- **Non-example.**  No ordinary theory with coefficient group `ℚ/ℤ` has cup products: all
elements of this group have finite order, so a multiple of the unit would vanish and kill the whole
group. -/
theorem isEmpty_rat_quotient :
    IsEmpty (OrdinaryCohomologyWithCup.{0} (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ))) := by
  refine ⟨fun T => ?_⟩
  obtain ⟨q, hq⟩ := QuotientAddGroup.mk_surjective (T.coeffEquiv (T.one (TopCat.of PUnit)))
  have h₀ : q.den • T.one (TopCat.of PUnit) = 0 := by
    refine T.coeffEquiv.injective ?_
    rw [map_nsmul, map_zero, ← hq, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff,
      nsmul_eq_mul, Rat.den_mul_eq_num]
    exact AddSubgroup.mem_zmultiples_iff.2 ⟨q.num, by simp⟩
  let m : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ) := ((1 / (q.den + 1) : ℚ) : ℚ ⧸ _)
  have h₁ : q.den • m = 0 := by
    rw [← T.coeffEquiv.apply_symm_apply m, ← map_nsmul,
      nsmul_eq_zero_of_nsmul_one T q.den h₀ (incl.obj (TopCat.of PUnit)) 0, map_zero]
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at h₁
  obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.1 h₁
  have hd : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
  have e : (z : ℚ) * (q.den + 1) = q.den := by
    rw [zsmul_eq_mul, _root_.mul_one, nsmul_eq_mul] at hz
    rw [hz]
    field_simp
  have e' : z * ((q.den : ℤ) + 1) = q.den := by exact_mod_cast e
  have hd' : (0 : ℤ) < q.den := by exact_mod_cast q.den_pos
  have h2 : 0 < z := by
    by_contra h
    nlinarith
  nlinarith

/-- In some theory the connecting homomorphism on classes of degree one has a value that `2` does
not kill: singular cohomology with coefficients `ℤ/3`, on the two ends of a cylinder over the
circle. -/
theorem exists_two_nsmul_δ_ne_zero :
    ∃ (T : OrdinaryCohomologyWithCup.{0} (ZMod 3)) (P : TopPair.{0})
      (y : (incl.op ⋙ T.A 1).obj (op P.snd)), 2 • ((T.δ 1).app (op P)).hom y ≠ 0 := by
  obtain ⟨x, hx⟩ := CircleCohomology.exists_ne_zero (ZMod 3)
  let T := SingularCup.ordinaryWithCup (ZMod 3)
  refine ⟨T, Cylinder.pair (TopCat.of Circle),
    Cylinder.pairClass T.toCohomologyTheory 1 fun b => if b then x else 0, fun h => hx ?_⟩
  have h3 : ∀ {n : ℤ} {P : TopPair.{0}} (y : (T.A n).obj (op P)), 3 • y = 0 := fun y =>
    nsmul_eq_zero T 3 (fun m => by revert m; decide) _ _ y
  have h1 : Cylinder.step T.toCohomologyTheory 1 x = 0 := by
    have h4 : (2 + 1) • Cylinder.step T.toCohomologyTheory 1 x = 0 := h3 _
    rw [add_nsmul, one_nsmul] at h4
    have h' : 2 • Cylinder.step T.toCohomologyTheory 1 x = 0 := h
    rwa [h', zero_add] at h4
  exact (Cylinder.bijective_step T.toCohomologyTheory 1).1
    (h1.trans (Cylinder.step_zero T.toCohomologyTheory 1).symm)

/-- The connecting homomorphism does not commute with products from the left: in some theory there
are a class `x` of degree one of a space and a class `y` of degree zero of a subspace for which
`x ∪ δ y` is not `δ(i* x ∪ y)`.  The theory is singular cohomology with coefficients `ℤ/3`, the
space a cylinder over the circle and `y` the class that is `1` on one of its ends and `0` on the
other. -/
theorem exists_relCup_δ_ne :
    ∃ (T : OrdinaryCohomologyWithCup.{0} (ZMod 3)) (P : TopPair.{0})
      (x : (incl.op ⋙ T.A 1).obj (op P.fst)) (y : (incl.op ⋙ T.A 0).obj (op P.snd)),
      T.relCup P (rfl : (1 : ℤ) + (0 + 1) = 1 + 1) x (((T.δ 0).app (op P)).hom y) ≠
        ((T.δ 1).app (op P)).hom
          (T.mul P.snd (add_zero 1) (((incl.op ⋙ T.A 1).map P.map.op).hom x) y) := by
  obtain ⟨x, hx⟩ := CircleCohomology.exists_ne_zero (ZMod 3)
  let T := SingularCup.ordinaryWithCup (ZMod 3)
  refine ⟨T, Cylinder.pair (TopCat.of Circle),
    ((incl.op ⋙ T.A 1).map (Cylinder.proj (TopCat.of Circle)).op).hom x,
    Cylinder.pairClass T.toCohomologyTheory 0 fun b => if b then T.one (TopCat.of Circle) else 0,
    fun h => hx ?_⟩
  have h0 : ∀ {n : ℤ} {P : TopPair.{0}} (z : (T.A n).obj (op P)), z = -z → z = 0 := fun z hz => by
    have h3 : (2 + 1) • z = 0 := nsmul_eq_zero T 3 (fun m => by revert m; decide) _ _ z
    rwa [add_nsmul, one_nsmul, two_nsmul, eq_neg_iff_add_eq_zero.1 hz, zero_add] at h3
  have h1 := Cylinder.relCup_step T 1 x
  have h2 := T.relCup_δ (Cylinder.pair (TopCat.of Circle)) (add_zero 1) rfl
    (((incl.op ⋙ T.A 1).map (Cylinder.proj (TopCat.of Circle)).op).hom x)
    (Cylinder.pairClass T.toCohomologyTheory 0 fun b => if b then T.one (TopCat.of Circle) else 0)
  rw [Int.negOnePow_one, Units.val_neg, Units.val_one, neg_one_zsmul] at h1 h2
  have h3 := h.trans (h0 _ (h.symm.trans h2))
  exact (Cylinder.bijective_step T.toCohomologyTheory 1).1
    ((neg_eq_zero.1 (h1.symm.trans h3)).trans (Cylinder.step_zero T.toCohomologyTheory 1).symm)

/-- **The Thom isomorphism of a trivial line bundle**, with the interval in place of the line: the
pullback to the cylinder `X × [0, 1]` followed by the product with a class `θ` of degree one
relative to the two ends is an isomorphism `Aᵏ(X) → Aᵏ⁺¹(X × [0, 1], X × {0, 1})`. -/
theorem exists_bijective_relCup {M : Type} [AddCommGroup M] (T : OrdinaryCohomologyWithCup.{0} M)
    (X : TopCat.{0}) :
    ∃ θ : (T.A 1).obj (op (Cylinder.pair X)), ∀ k : ℤ, Function.Bijective
      fun x : (incl.op ⋙ T.A k).obj (op X) => T.relCup (Cylinder.pair X) rfl
        (((incl.op ⋙ T.A k).map (Cylinder.proj X).op).hom x) θ := by
  refine ⟨Cylinder.step T.toCohomologyTheory 0 (T.one X), fun k => ?_⟩
  have e : (fun x : (incl.op ⋙ T.A k).obj (op X) => T.relCup (Cylinder.pair X) rfl
        (((incl.op ⋙ T.A k).map (Cylinder.proj X).op).hom x)
        (Cylinder.step T.toCohomologyTheory 0 (T.one X))) =
      fun x => (k.negOnePow : ℤ) • Cylinder.step T.toCohomologyTheory k x :=
    funext fun x => Cylinder.relCup_step T k x
  rw [e]
  exact (MulAction.bijective k.negOnePow).comp
    (Cylinder.bijective_step T.toCohomologyTheory k)

end OrdinaryCohomologyWithCup
