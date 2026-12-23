import Canon.LanglandsStatement.Satake.LoopPoint.Sanity
import Canon.LanglandsStatement.Satake.SchubertVariety
import Canon.Lemmas.AffineGroup.MatrixEmbedding
import Canon.Lemmas.ClassicalLanglands.BunBorel.MultiplicativeGroup
import Canon.Lemmas.ClassicalLanglands.Convolution.Twisted.Points
import Canon.Lemmas.LanglandsSatake.Weight.ComponentTopology
import Canon.Lemmas.LanglandsStatement.GLTwoSchubertBoundary
import Canon.Lemmas.LanglandsStatement.Satake.BoundaryBound
import Canon.Lemmas.LanglandsStatement.Satake.CellDimension
import Canon.Lemmas.LanglandsStatement.Satake.CellIntersectionCohomology
import Canon.Lemmas.LanglandsStatement.Satake.IntersectionCohomologyInclusion
import Canon.Lemmas.FurtherNotions.SchubertVariety.RelativePosition

/-!
# Tests of Schubert varieties

The base point is the orbit of zero and of level zero; the point of `t^l` is in the orbit at every
level that it has; the orbits are stable under arcs and the variety is closed.  For the
multiplicative group the point `t` is not on the Schubert variety of zero, and for `GL₂` the base
point is on the variety of `(1, -1)`, outside the orbit.

For a connected reductive group the definitions agree with the affine Grassmannian: from some
level on the points of `Gr^l` at a level correspond to the classes in `L⁺G t^l`, the closed points
of the variety of a dominant `m` are the classes of relative position at most `m`, the inclusions
of levels carry orbit to orbit and variety to variety, and any `l` has the orbit of one dominant
cocharacter.  The cells of dominant cocharacters decompose the points of a level, and the variety
of a dominant `m` is irreducible of dimension `⟨2ρ, m⟩`.  Its points over fields are the pairs of a
torsor on the disc and a trivialisation on the punctured disc of relative position at most `m`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace LanglandsStatement.Satake.SchubertVarietyTests

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (ρ : MatrixRealisation k H) (P : HopfAlgebra.BorelTorus k H X)

/-- The point of `t^l` lies in its orbit. -/
theorem loopClosedPoint_mem {N : ℕ} {l : X →+ ℤ} (h : ρ.IsBounded N (P.loopPoint l)) :
    ρ.loopClosedPoint N (P.loopPoint l) ∈ ρ.schubertPoints P N l :=
  ⟨P.loopPoint l, ⟨h, 1, by simp⟩, rfl⟩

/-- The orbit contains the translates of `t^l` by arcs. -/
theorem loopClosedPoint_arc_mul_mem {N : ℕ} {l : X →+ ℤ} (g : ArcGroup k H k)
    (h : ρ.IsBounded N (ArcGroup.toLoopGroup k H k g * P.loopPoint l)) :
    ρ.loopClosedPoint N (ArcGroup.toLoopGroup k H k g * P.loopPoint l) ∈
      ρ.schubertVariety P N l :=
  subset_closure ⟨_, ⟨h, g, rfl⟩, rfl⟩

/-- The Schubert variety is closed. -/
theorem isClosed_schubertVariety (N : ℕ) (l : X →+ ℤ) :
    IsClosed (ρ.schubertVariety P N l) :=
  isClosed_closure

/-- The loop of the zero cocharacter is the identity. -/
theorem loopPoint_zero : P.loopPoint 0 = 1 := by
  refine Units.ext (WithConv.ofConv_injective (AlgHom.ext fun a => ?_))
  have h : (AddMonoidAlgebra.mapDomainBialgHom k (0 : X →+ ℤ) : AddMonoidAlgebra k X →ₐ[k]
      LaurentPolynomial k) = (Algebra.ofId k _).comp (Bialgebra.counitAlgHom k _) :=
    AddMonoidAlgebra.algHom_ext (fun x => by simp) (Subsingleton.elim _ _)
  have e : (P.cocharacterHom 0 : H →ₐ[k] LaurentPolynomial k) a =
      algebraMap k _ (Coalgebra.counit (R := k) a) := by
    change (AddMonoidAlgebra.mapDomainBialgHom k (0 : X →+ ℤ) :
      AddMonoidAlgebra k X →ₐ[k] LaurentPolynomial k) (P.torus a) = _
    rw [h]
    simp
  change LaurentPolynomial.toLaurentSeriesAlgHom k ((P.cocharacterHom 0 : H →ₐ[k] _) a) = _
  rw [e, AlgHom.commutes]
  rfl

/-- The base point is of level zero and lies in `Gr^0`. -/
theorem base_mem (N : ℕ) :
    ρ.loopClosedPoint N (1 : LoopGroup k H k) ∈ ρ.schubertVariety P N 0 := by
  refine subset_closure ⟨1, ⟨?_, 1, ?_⟩, rfl⟩
  · intro j a b n hn
    rw [← map_one (ArcGroup.toLoopGroup k H k)]
    have : n < 0 := by omega
    constructor <;>
      exact (PowerSeries.coeff_coe _ n).trans (if_pos this)
  · simp [loopPoint_zero]

section MultiplicativeGroup

open Limits LoopPointTests ClassicalLanglands

/-- Arcs have the window of the identity, so the orbit of zero gives only the base point. -/
theorem schubertPoints_zero_subset (N : ℕ) :
    ρ.schubertPoints P N 0 ⊆ {ρ.loopClosedPoint N (1 : LoopGroup k H k)} := by
  rintro _ ⟨g, ⟨-, a, ha⟩, rfl⟩
  dsimp only at ha
  rw [loopPoint_zero, mul_one, loopQuotientPoint_ground_eq_iff] at ha
  obtain ⟨b, hb⟩ := ha
  rw [eq_inv_mul_iff_mul_eq, ← map_mul] at hb
  subst hb
  have h : ∀ j, ρ.window N (ArcGroup.toLoopGroup k H k (a * b)) j =
      ρ.window N (1 : LoopGroup k H k) j := fun j => le_antisymm
    (by
      have := window_mul_arc_le ρ N 1 (by simpa using isBounded_arc ρ N (1 : ArcGroup k H k))
        (a * b) j
      rwa [one_mul] at this)
    (by
      have := window_mul_arc_le ρ N _ (isBounded_arc ρ N (a * b)) (a * b)⁻¹ j
      rwa [← map_mul, mul_inv_cancel, map_one] at this)
  refine Set.mem_singleton_iff.2 (congrArg (fun p : Over.mk (Spec.map (CommRingCat.ofHom
    (algebraMap k k))) ⟶ ρ.latticeAmbient N k => p.left.base (IsLocalRing.closedPoint k)) ?_)
  refine Pi.hom_ext _ _ fun j => ?_
  simp only [MatrixRealisation.loopPoint, Pi.lift_π]
  congr 1
  exact h j

/-- The open part of the ambient of level `N` where the `j`-th lattice has index `d`. -/
def indexPart (N : ℕ) (j : Fin ρ.count) (d : Fin (Fintype.card (ρ.Slots j N) + 1)) :
    (ρ.latticeAmbient N k).left.Opens :=
  (Pi.π (fun j => latticeFactor k (ρ.Slots j N)) j).left ⁻¹ᵁ
    (Sigma.ι (fun d : Fin (Fintype.card (ρ.Slots j N) + 1) =>
      (grassmannianScheme k (ρ.Slots j N) d).left) d).opensRange

omit [IsAlgClosed k] in
/-- The point of a loop lies in the part of the rank of its window. -/
theorem loopClosedPoint_mem_indexPart (N : ℕ) (g : LoopGroup k H k) (j : Fin ρ.count) :
    ρ.loopClosedPoint N g ∈ indexPart ρ N j ⟨_, ρ.finrank_window_lt N g j⟩ := by
  let x : Spec (CommRingCat.of k) := IsLocalRing.closedPoint k
  have hp : (ρ.loopPoint N g).left ≫ (Pi.π (fun j => latticeFactor k (ρ.Slots j N)) j).left =
      (MatrixRealisation.subspacePoint (ρ.window N g j) (ρ.finrank_window_lt N g j)).left :=
    (Over.comp_left _ _ _ _ _).symm.trans (congrArg CommaMorphism.left (Pi.lift_π _ j))
  have he := congrArg (fun q : Spec (CommRingCat.of k) ⟶ (latticeFactor k (ρ.Slots j N)).left =>
    q.base x) hp
  let O := (Sigma.ι (fun d : Fin (Fintype.card (ρ.Slots j N) + 1) =>
    (grassmannianScheme k (ρ.Slots j N) d).left) ⟨_, ρ.finrank_window_lt N g j⟩).opensRange
  have hm : (MatrixRealisation.subspacePoint (ρ.window N g j)
      (ρ.finrank_window_lt N g j)).left.base x ∈ O := ⟨_, rfl⟩
  exact Eq.mpr (congrArg (fun y => y ∈ O) ((Scheme.Hom.comp_apply _ _ x).symm.trans he)) hm

end MultiplicativeGroup

section UniverseZero

open Limits LoopPointTests ClassicalLanglands

variable {k : Type} [Field k] [IsAlgClosed k] {H : Type} [CommRing H] [HopfAlgebra k H]
  {X : Type} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (ρ : MatrixRealisation k H) (P : HopfAlgebra.BorelTorus k H X)

/-- An orbit without a loop of level `N` is empty there. -/
theorem schubertPoints_eq_empty {N : ℕ} {l : X →+ ℤ}
    (h : ∀ g : LoopGroup k H k, loopQuotientPoint k H (CommAlgCat.of k k) g ∈ P.arcOrbit l →
      ¬ ρ.IsBounded N g) :
    ρ.schubertVariety P N l = ∅ := by
  rw [MatrixRealisation.schubertVariety, closure_empty_iff]
  exact Set.image_eq_empty.2 (Set.eq_empty_of_forall_notMem fun g hg => h g hg.2 hg.1)

/-- A loop whose lattice has another index than the standard one is not on `Gr^{≤0}`. -/
theorem loopClosedPoint_notMem_zero (N : ℕ) (g : LoopGroup k H k) (j : Fin ρ.count)
    (h : Module.finrank k (ρ.window N g j) ≠
      Module.finrank k (ρ.window N (1 : LoopGroup k H k) j)) :
    ρ.loopClosedPoint N g ∉ ρ.schubertVariety P N 0 := by
  intro hg
  obtain ⟨x, hx, hx'⟩ := mem_closure_iff.1 hg _ (indexPart ρ N j _).isOpen
    (loopClosedPoint_mem_indexPart ρ N g j)
  obtain rfl := schubertPoints_zero_subset ρ P N hx'
  refine Set.disjoint_left.1 (TopologicalSpace.Opens.coe_disjoint.2 (disjoint_opensRange_sigmaι
    (fun d : Fin (Fintype.card (ρ.Slots j N) + 1) =>
      (grassmannianScheme k (ρ.Slots j N) d).left) _ _ ?_))
    (loopClosedPoint_mem_indexPart ρ N 1 j) hx
  simp [Fin.ext_iff, Ne.symm h]

variable (k) in
/-- For the multiplicative group the point `t` of level one is not on `Gr^{≤0}`. -/
theorem loopClosedPoint_loopT_notMem :
    (standard k).loopClosedPoint 1 (loopT k) ∉
      (standard k).schubertVariety (MultiplicativeGroup.borelTorus k) 1 0 := by
  refine loopClosedPoint_notMem_zero _ _ 1 _ (0 : Fin 1) ?_
  rw [window_one_loopT, finrank_bot, ne_comm, ne_eq, Submodule.finrank_eq_zero]
  exact fun e' => by
    have e := (window_one (standard k) (K := k) 1 (0 : Fin 1)).symm.trans e'
    have := Submodule.span_eq_bot.1 e (Pi.single ⟨((0 : Fin 1), ⟨1, by norm_num⟩)⟩ 1)
      ⟨⟨((0 : Fin 1), ⟨1, by norm_num⟩)⟩, le_refl 1, rfl⟩
    simpa using congrFun this ⟨((0 : Fin 1), ⟨1, by norm_num⟩)⟩

end UniverseZero

section Reductive

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (ρ : MatrixRealisation k H) {N : ℕ}

/-- For a connected reductive group two loops of level `N` give one point of the ambient exactly
when they have one class in the affine Grassmannian. -/
theorem loopClosedPoint_eq_iff (P : HopfAlgebra.BorelTorus k H X) (hG : HopfAlgebra.IsReductive k H)
    {g g' : LoopGroup k H k}
    (hg : ρ.IsBounded N g) (hg' : ρ.IsBounded N g') :
    ρ.loopClosedPoint N g = ρ.loopClosedPoint N g' ↔
      loopQuotientPoint k H (CommAlgCat.of k k) g = loopQuotientPoint k H (CommAlgCat.of k k) g' :=
  ρ.loopClosedPoint_eq_iff_class hG P hg hg'

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- An orbit has a point of level `N` exactly when `t^l` has level `N`. -/
theorem nonempty_iff_isBounded (P : HopfAlgebra.BorelTorus k H X) (l : X →+ ℤ) :
    (ρ.schubertPoints P N l).Nonempty ↔ ρ.IsBounded N (P.loopPoint l) :=
  MatrixRealisation.schubertPoints_nonempty_iff P ρ

end Reductive

section Grassmannian

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H) {N : ℕ}

attribute [local instance] zariskiTopologyPoints

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- Each orbit has points from some level on. -/
theorem eventually_nonempty (l : X →+ ℤ) :
    ∃ n₀, ∀ n, n₀ ≤ n → (ρ.schubertPoints P n l).Nonempty := by
  obtain ⟨n₀, h⟩ := ρ.exists_isBounded (P.loopPoint l)
  exact ⟨n₀, fun n hn => (ρ.schubertPoints_nonempty_iff P).2 (h.mono hn)⟩

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- The orbit at a level is the set of points of that level of `Gr^l`. -/
theorem schubertPoints_eq_levelPoints (N : ℕ) (l : X →+ ℤ) :
    ρ.schubertPoints P N l = ρ.levelPoints N (P.arcOrbit l) :=
  rfl

include hG

/-- At a level of `t^l` the points of the orbit are the classes of `L⁺G t^l` in the affine
Grassmannian, one point for each class. -/
theorem exists_equiv_arcOrbit {l : X →+ ℤ} (hl : ρ.IsBounded N (P.loopPoint l)) :
    ∃ e : ↥(P.arcOrbit l) ≃ ↥(ρ.schubertPoints P N l),
      ∀ (g : LoopGroup k H k) (hz : loopQuotientPoint k H (CommAlgCat.of k k) g ∈ P.arcOrbit l),
        ρ.IsBounded N g →
          (e ⟨_, hz⟩ : (ρ.latticeAmbient N k).left) = ρ.loopClosedPoint N g := by
  choose f hf hfe using fun z : ↥(P.arcOrbit l) =>
    ρ.exists_isBounded_of_mem_closure hG P ((ρ.schubertPoints_nonempty_iff P).2 hl)
      (subset_closure z.2)
  refine ⟨Equiv.ofBijective
    (fun z => ⟨ρ.loopClosedPoint N (f z), ⟨f z, ⟨hf z, (hfe z).symm ▸ z.2⟩, rfl⟩⟩)
    ⟨fun z w h => Subtype.ext ?_, ?_⟩, fun g hz hg => ?_⟩
  · rw [← hfe z, ← hfe w]
    exact (loopClosedPoint_eq_iff ρ P hG (hf z) (hf w)).1 (congrArg Subtype.val h)
  · rintro ⟨_, g, ⟨hg, hgz⟩, rfl⟩
    exact ⟨⟨_, hgz⟩, Subtype.ext ((loopClosedPoint_eq_iff ρ P hG (hf _) hg).2 (hfe _))⟩
  · exact (loopClosedPoint_eq_iff ρ P hG (hf _) hg).2 (hfe _)

/-- The closed points of the Schubert variety of a dominant `m` of level `N` are the classes of
relative position at most `m`: those in the orbits of the dominant `ν ≤ m`. -/
theorem schubertVariety_inter_closedPoints_eq {m : X →+ ℤ} (hm : P.IsDominant m)
    (hb : ρ.IsBounded N (P.loopPoint m)) :
    ρ.schubertVariety P N m ∩ closedPoints (ρ.latticeAmbient N k).left =
      {x | ∃ ν g, P.IsDominant ν ∧ P.DominanceLE ν m ∧ ρ.IsBounded N g ∧
        loopQuotientPoint k H (CommAlgCat.of k k) g ∈ P.arcOrbit ν ∧
        ρ.loopClosedPoint N g = x} := by
  rw [ρ.schubertVariety_inter_closedPoints hG P ((ρ.schubertPoints_nonempty_iff P).2 hb),
    P.closure_arcOrbit_eq hG hm]
  ext x
  constructor
  · rintro ⟨g, ⟨hg, hgs⟩, rfl⟩
    obtain ⟨ν, ⟨h1, h2⟩, h3⟩ := Set.mem_iUnion₂.1 hgs
    exact ⟨ν, g, h1, h2, hg, h3, rfl⟩
  · rintro ⟨ν, g, h1, h2, hg, h3, rfl⟩
    exact ⟨g, ⟨hg, Set.mem_iUnion₂.2 ⟨ν, ⟨h1, h2⟩, h3⟩⟩, rfl⟩

open FurtherNotions.SchubertVariety in
/-- **The source's description of `Gr^{≤m}`.** The points of the Schubert variety of a dominant `m`
of level `N` are those of the pairs `(E, β)` over fields `L` with `Inv(β) ≤ m`: here `E` is a torsor
on the disc over `L`, and `β` trivialises it on the punctured disc. -/
theorem schubertVariety_eq_setOf_relativePosition_le {m : X →+ ℤ} (hm : P.IsDominant m)
    (hb : ρ.IsBounded N (P.loopPoint m)) :
    ρ.schubertVariety P N m = {x | ∃ (L : Type u) (_ : Field L) (_ : Algebra k L)
      (E : DiscTorsor.{u} k H L) (β : (trivialTorsor k H L).GenTriv →[LoopGroup k H L] E.GenTriv)
      (φ : E.Triv), P.DominanceLE (relativePosition hG P β) m ∧
        (ρ.loopPoint N (β 1 /ₛ E.restrict φ)).left (IsLocalRing.closedPoint L) = x} :=
  FurtherNotions.SchubertVariety.schubertVariety_eq_setOf_relativePosition_le hG P ρ hm hb

/-- The inclusion of a level of `t^l` in the next carries the orbit onto the orbit. -/
theorem schubertPoints_succ {l : X →+ ℤ} (hl : ρ.IsBounded N (P.loopPoint l)) :
    ρ.schubertPoints P (N + 1) l = (ρ.ambientInclusion N k).left '' ρ.schubertPoints P N l :=
  ρ.levelPoints_succ hG P hl subset_closure

/-- The inclusion of a level of `t^l` in the next carries the variety onto the variety. -/
theorem schubertVariety_succ {l : X →+ ℤ} (hl : ρ.IsBounded N (P.loopPoint l)) :
    ρ.schubertVariety P (N + 1) l = (ρ.ambientInclusion N k).left '' ρ.schubertVariety P N l := by
  have := ρ.isClosedImmersion_ambientInclusion N k
  rw [MatrixRealisation.schubertVariety, schubertPoints_succ hG P ρ hl]
  exact (ρ.ambientInclusion N k).left.isClosedEmbedding.closure_image_eq _

/-- A cocharacter that is not dominant gives the orbit and the variety of the dominant one in
its orbit, at every level. -/
theorem exists_dominant_schubertVariety_eq (l : X →+ ℤ) :
    ∃ m, P.IsDominant m ∧ ∀ n, ρ.schubertPoints P n l = ρ.schubertPoints P n m ∧
      ρ.schubertVariety P n l = ρ.schubertVariety P n m := by
  obtain ⟨m, ⟨hm, a, ha⟩, -⟩ := P.existsUnique_mem_arcOrbit hG (P.grassmannianPoint l)
  obtain ⟨b, hb⟩ := loopQuotientPoint_ground_eq_iff.1 ha
  have hO : P.arcOrbit l = P.arcOrbit m := by
    ext z
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨c * a, loopQuotientPoint_ground_eq_iff.2 ⟨b, ?_⟩⟩
      rw [hb, map_mul]
      group
    · rintro ⟨c, rfl⟩
      refine ⟨c * a⁻¹, loopQuotientPoint_ground_eq_iff.2 ⟨b⁻¹, ?_⟩⟩
      rw [map_inv, hb, map_mul, map_inv]
      group
  refine ⟨m, hm, fun n => ⟨?_, ?_⟩⟩ <;>
    simp only [MatrixRealisation.schubertVariety, MatrixRealisation.schubertPoints, hO]

/-- Cartan decomposition: the point of a loop of level `N` is on the cell of exactly one dominant
cocharacter. -/
theorem existsUnique_dominant_mem {g : LoopGroup k H k} (hg : ρ.IsBounded N g) :
    ∃! m, P.IsDominant m ∧ ρ.loopClosedPoint N g ∈ ρ.schubertPoints P N m := by
  obtain ⟨m, ⟨hm, hgm⟩, hu⟩ :=
    P.existsUnique_mem_arcOrbit hG (loopQuotientPoint k H (CommAlgCat.of k k) g)
  refine ⟨m, ⟨hm, g, ⟨hg, hgm⟩, rfl⟩, fun m' ⟨hm', g', ⟨hg', hgm'⟩, he⟩ => hu m' ⟨hm', ?_⟩⟩
  rwa [← (loopClosedPoint_eq_iff ρ P hG hg' hg).1 he]

/-- The variety of a dominant `m` of level `N` is irreducible. -/
theorem isIrreducible_schubertVariety {m : X →+ ℤ} (hm : P.IsDominant m)
    (hb : ρ.IsBounded N (P.loopPoint m)) : IsIrreducible (ρ.schubertVariety P N m) := by
  rw [← ρ.closure_schubertCell hG P hm]
  exact (ρ.isIrreducible_schubertCell hG P hm hb).closure

/-- The variety of a dominant `m` of level `N` has dimension `⟨2ρ, m⟩`. -/
theorem exists_topologicalKrullDim_schubertVariety_eq {m : X →+ ℤ} (hm : P.IsDominant m)
    (hb : ρ.IsBounded N (P.loopPoint m)) :
    ∃ d : ℕ, (d : ℤ) = m P.twoRho ∧
      topologicalKrullDim ↥(ρ.schubertVariety P N m) = (d : WithBot ℕ∞) := by
  have hne := (ρ.schubertPoints_nonempty_iff P).2 hb
  obtain ⟨d, hd, hle⟩ := LanglandsSatake.exists_le_topologicalKrullDim_schubertCell hG P ρ hne hm
  refine ⟨d, hd, le_antisymm (ρ.topologicalKrullDim_schubertVariety_le hG P hm hne hd) ?_⟩
  exact hle.trans (Topology.IsEmbedding.inclusion
    (Set.sdiff_subset : ρ.schubertCell P N m ⊆ _)).isInducing.topologicalKrullDim_le

end Grassmannian

section GLTwo

open GLTwoSchubert HopfAlgebra.GLTwoBorelTorus

variable (k : Type) [Field k] [IsAlgClosed k]

/-- For `GL₂` the base point lies on the Schubert variety of `(1, -1)`, and its class is outside
the orbit. -/
theorem basePoint_mem_boundary :
    (standard k).loopClosedPoint 1 1 ∈ (standard k).schubertVariety (glTwo k) 1 cochar ∧
      loopQuotientPoint k (G k) (CommAlgCat.of k k) 1 ∉ (glTwo k).arcOrbit cochar :=
  ⟨basePoint_mem_schubertVariety k, base_notMem_arcOrbit k⟩

/-- The window of `diag(t, t⁻¹)` at level one lies off the slot `t⁰ e₀`. -/
theorem window_one_cochar :
    (standard k).window 1 ((glTwo k).loopPoint cochar) (0 : Fin 1) ≤
      LinearMap.ker (LinearMap.proj (slot 0 1) : (Slot → k) →ₗ[k] k) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨⟨b, i⟩, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.proj_apply]
  refine (congrArg (fun x : LaurentSeries k => x.coeff (((1 : Fin 2) : ℕ) - ((1 : ℕ) : ℤ) - i))
    (loopPoint_matrix k cochar (0 : Fin 2) b)).trans ?_
  split_ifs
  · rw [HahnSeries.coeff_single_of_ne]
    subst b
    simp [cochar, e]
    omega
  · simp

/-- For `GL₂` at level one the base point is no point of the orbit of `(1, -1)`, so the variety is
larger than the orbit. -/
theorem basePoint_notMem_schubertPoints :
    (standard k).loopClosedPoint 1 1 ∉ (standard k).schubertPoints (glTwo k) 1 cochar := by
  rintro ⟨g, ⟨hg, h, hh⟩, hy⟩
  obtain ⟨h', hh'⟩ := loopQuotientPoint_ground_eq_iff.1 hh
  rw [eq_inv_mul_iff_mul_eq] at hh'
  let L := ArcGroup.toLoopGroup k (G k) k
  have heq : L h⁻¹ * g * L h'⁻¹ = (glTwo k).loopPoint cochar := by
    simp only [L, ← hh', map_inv]
    group
  have hg' : ∀ j, (standard k).HasNoPolesBelow 1 j g := fun j =>
    (((standard k).isBounded_iff 1).1 hg j).1
  have h1 : ∀ j, (standard k).HasNoPolesBelow 1 j (1 : LoopGroup k (G k) k) := fun j =>
    (((standard k).isBounded_iff 1).1 (GLTwoSchubert.isBounded_one k) j).1
  have ht := congrArg ((standard k).jetTranslation 1 (ArcGroup.jetPoint h⁻¹ (2 * 1))).hom.left hy
  rw [(standard k).jetTranslation_loopClosedPoint 1 _ hg',
    (standard k).jetTranslation_loopClosedPoint 1 _ h1, mul_one,
    (standard k).loopClosedPoint_eq_iff_window_eq] at ht
  have key : (standard k).window 1 ((glTwo k).loopPoint cochar) (0 : Fin 1) =
      (standard k).window 1 (1 : LoopGroup k (G k) k) (0 : Fin 1) := by
    rw [← heq, (standard k).window_mul_arc 1 _ ((hg' _).arc_mul _), ht]
    simpa using (standard k).window_mul_arc 1 _ (h1 (0 : Fin 1)) h⁻¹
  have hm : (Pi.single (slot 0 1) 1 : Slot → k) ∈
      (standard k).window 1 ((glTwo k).loopPoint cochar) (0 : Fin 1) := by
    rw [key, LoopPointTests.window_one]
    exact Submodule.subset_span ⟨slot 0 1, le_refl 1, rfl⟩
  simpa [Pi.single_apply] using window_one_cochar k hm

end GLTwo

end LanglandsStatement.Satake.SchubertVarietyTests

end
